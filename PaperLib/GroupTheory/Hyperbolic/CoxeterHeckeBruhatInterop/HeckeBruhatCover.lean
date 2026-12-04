module

public import PaperLib.Geometry.Building.ZeroHecke
public import PaperLib.GroupTheory.Coxeter.BruhatCover
public import TauCeti.GroupTheory.Coxeter.Hecke.Matrix

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Iwahori–Hecke Operators, Regular Matrices, and Bruhat Covering Interoperability

This module bridges the regular Iwahori–Hecke left and right multiplication operators
(`CoxeterSystem.heckeLeftMul`, `CoxeterSystem.heckeRightMul`) and rescaled regular Hecke matrices
(`CoxeterSystem.heckeLeftMatrix`, `CoxeterSystem.heckeRightMatrix`) with the strong Bruhat covering
relation (`CoxeterSystem.BruhatCovBy`) and Demazure product (`CoxeterSystem.demazureProd`,
`CoxeterSystem.demazureMul`) on an arbitrary Coxeter system `cs : CoxeterSystem M W`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external
axioms or `sorry`.

## Main definitions

* `GroupTheory.CoxeterHeckeBruhatInterop.heckeLeftOp`: the left regular Hecke basis operator `T_u`
  associated to a group element `u : W` via Matsumoto invariance of reduced words.
* `GroupTheory.CoxeterHeckeBruhatInterop.heckeRightOp`: the right regular Hecke basis operator
  associated to `u : W` via reversed reduced words.

## Main results

1. **Left–right bimodule commutativity & word-product extension**:
   * `heckeLeftRight_comm_bimodule`, `heckeLeftRight_comm_subalgebra`,
     `heckeLeftOp_wordProd`, `heckeLeftOp_mul_of_length_add`,
     `heckeLeftMul_mul_heckeLeftOp_of_not_isLeftDescent`,
     `heckeLeftMul_mul_heckeLeftOp_of_isLeftDescent`,
     `prod_map_heckeRightMul_braidWord`, `commute_heckeLeftOp_heckeRightOp`,
     `heckeLeftMatrix_commute_heckeRightMatrix_wordProd`,
     `heckeLeftMatrix_wordProd_eq_toMatrix_heckeLeftOp`.
2. **Quadratic relations and rescalings**:
   * `heckeLeftMul_quadratic_relation`, `heckeRightMul_quadratic_relation`,
     `heckeLeftMul_quadratic_factor_of_sq`, `heckeLeftMul_rescaled_quadratic_relation`,
     `heckeLeftMatrix_quadratic_relation`, `heckeRightMatrix_quadratic_relation`,
     `isUnit_heckeLeftMul`, `isUnit_heckeLeftOp`.
3. **Bruhat covering equivalence and exact support of `T_s T_w`**:
   * `bruhatCovBy_simple_mul_iff_isLeftDescent`,
     `bruhatCovBy_self_simple_mul_iff_not_isLeftDescent`,
     `bruhatCovBy_mul_simple_iff_isRightDescent`,
     `bruhatCovBy_self_mul_simple_iff_not_isRightDescent`,
     `heckeLeftMul_support_bruhatCover`, `heckeRightMul_support_bruhatCover`,
     `heckeLeftMatrix_ne_zero_bruhatCover`.
4. **Bruhat-interval support triangularity of `T_u T_v` and regular matrices**:
   * `heckeLeftMul_wordProd_apply_single_support_sublist`,
     `heckeLeftMul_wordProd_apply_single_bruhatLE`,
     `heckeLeftOp_mul_heckeLeftOp_support_bruhatInterval`,
     `heckeMatrix_upperTriangular_bruhat`,
     `heckeMatrix_wordProd_apply_one_bruhatLE`,
     `heckeMatrix_reduced_apply_one_bruhatLE`,
     `heckeMatrix_single_upperTriangular_of_isLeftDescent`,
     `heckeMatrix_zero_diagonal_bruhatLE`.
5. **Specialization `q = 1` (`c = 0`)**:
   * `heckeLeftMul_qOne_eq_groupMul`, `heckeRightMul_qOne_eq_groupMul`,
     `heckeLeftOp_qOne_eq_groupMul`, `heckeLeftMatrix_qOne_apply`,
     `heckeLeftMatrix_qOne_wordProd_apply`.
6. **Non-degenerate witness on `S₃`**:
   * `witness_heckeOperatorBruhatCover_permThree`.
-/

public section

namespace GroupTheory.CoxeterHeckeBruhatInterop

open Finsupp

/-! ### Section 1: Left–right bimodule commutativity and word-product operators -/

section Bimodule

variable {B W R : Type*} [Group W] {M : CoxeterMatrix B} [CommSemiring R]

private lemma isReduced_nil {cs : CoxeterSystem M W} : cs.IsReduced [] := by
  simp [CoxeterSystem.IsReduced]

private lemma isReduced_singleton {cs : CoxeterSystem M W} (i : B) : cs.IsReduced [i] := by
  simp [CoxeterSystem.IsReduced, cs.length_simple]

private lemma isReduced_reverse {cs : CoxeterSystem M W} {ω : List B}
    (hω : cs.IsReduced ω) : cs.IsReduced ω.reverse := by
  rw [CoxeterSystem.IsReduced, cs.wordProd_reverse, cs.length_inv, List.length_reverse]
  exact hω.eq

private lemma isReduced_append_of_length_add {cs : CoxeterSystem M W} {ω τ : List B}
    (hω : cs.IsReduced ω) (hτ : cs.IsReduced τ)
    (hlen : cs.length (cs.wordProd ω * cs.wordProd τ) =
      cs.length (cs.wordProd ω) + cs.length (cs.wordProd τ)) :
    cs.IsReduced (ω ++ τ) := by
  rw [CoxeterSystem.IsReduced, cs.wordProd_append, hlen, hω.eq, hτ.eq, List.length_append]

/-- Products of left regular Hecke operators along any word `ω` commute with products of right
regular Hecke operators along any word `τ`. -/
theorem heckeLeftRight_comm_bimodule (cs : CoxeterSystem M W) (c : R) (ω τ : List B) :
    Commute ((ω.map (cs.heckeLeftMul c)).prod) ((τ.map (cs.heckeRightMul c)).prod) := by
  refine Commute.list_prod_left _ _ fun f hf ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
  refine Commute.list_prod_right _ _ fun g hg ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
  exact cs.commute_heckeLeftMul_heckeRightMul c i j

/-- Every element in the `R`-subalgebra generated by the left regular Hecke operators commutes with
every element in the `R`-subalgebra generated by the right regular Hecke operators. -/
theorem heckeLeftRight_comm_subalgebra (cs : CoxeterSystem M W) (c : R)
    {x y : Module.End R (W →₀ R)}
    (hx : x ∈ Algebra.adjoin R (Set.range (cs.heckeLeftMul c)))
    (hy : y ∈ Algebra.adjoin R (Set.range (cs.heckeRightMul c))) :
    Commute x y := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact cs.commute_heckeLeftMul_heckeRightMul c i j
    | algebraMap r => exact Algebra.commute_algebraMap_right r _
    | add _ _ _ _ ih1 ih2 => exact ih1.add_right ih2
    | mul _ _ _ _ ih1 ih2 => exact ih1.mul_right ih2
  | algebraMap r => exact Algebra.commute_algebraMap_left r y
  | add _ _ _ _ ih1 ih2 => exact ih1.add_left ih2
  | mul _ _ _ _ ih1 ih2 => exact ih1.mul_left ih2

/-- The left regular Iwahori–Hecke operator `T_u` associated to a Coxeter group element `u : W`,
defined as the product of simple left operators along a chosen reduced word for `u`. -/
noncomputable def heckeLeftOp (cs : CoxeterSystem M W) (c : R) (u : W) :
    Module.End R (W →₀ R) :=
  ((cs.exists_isReduced u).choose.map (cs.heckeLeftMul c)).prod

/-- Unfolding identity for `heckeLeftOp`. -/
theorem heckeLeftOp_def (cs : CoxeterSystem M W) (c : R) (u : W) :
    heckeLeftOp cs c u = ((cs.exists_isReduced u).choose.map (cs.heckeLeftMul c)).prod :=
  (rfl)

/-- By Matsumoto's theorem, `heckeLeftOp cs c (cs.wordProd ω)` equals the product of the simple
left regular operators along any reduced word `ω`. -/
@[simp]
theorem heckeLeftOp_wordProd (cs : CoxeterSystem M W) (c : R) {ω : List B}
    (hω : cs.IsReduced ω) :
    heckeLeftOp cs c (cs.wordProd ω) = (ω.map (cs.heckeLeftMul c)).prod := by
  rw [heckeLeftOp_def]
  have hspec := (cs.exists_isReduced (cs.wordProd ω)).choose_spec
  exact TauCeti.matsumoto cs (cs.heckeLeftMul c)
    (cs.prod_map_heckeLeftMul_braidWord c) hspec.1 hω hspec.2.symm

/-- The left regular Hecke operator at the identity element is the identity endomorphism. -/
@[simp]
theorem heckeLeftOp_one (cs : CoxeterSystem M W) (c : R) :
    heckeLeftOp cs c 1 = 1 := by
  have h := heckeLeftOp_wordProd cs c (ω := []) isReduced_nil
  simpa only [cs.wordProd_nil, List.map_nil, List.prod_nil] using h

/-- The left regular Hecke operator at a simple reflection `cs.simple i` is
`cs.heckeLeftMul c i`. -/
@[simp]
theorem heckeLeftOp_simple (cs : CoxeterSystem M W) (c : R) (i : B) :
    heckeLeftOp cs c (cs.simple i) = cs.heckeLeftMul c i := by
  have h := heckeLeftOp_wordProd cs c (ω := [i]) (isReduced_singleton i)
  simpa only [cs.wordProd_singleton, List.map_singleton, List.prod_singleton] using h

/-- Applying `heckeLeftOp cs c u` to the identity basis vector yields the basis vector of `u`. -/
@[simp]
theorem heckeLeftOp_apply_single_one (cs : CoxeterSystem M W) (c : R) (u : W) :
    heckeLeftOp cs c u (Finsupp.single 1 1) = Finsupp.single u 1 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  rw [heckeLeftOp_wordProd cs c hω, cs.prod_map_heckeLeftMul_apply_single_one c hω]

/-- Length-additive multiplicativity of the left regular Hecke operators: if
`ℓ(u * v) = ℓ(u) + ℓ(v)`, then `T_{u * v} = T_u * T_v`. -/
theorem heckeLeftOp_mul_of_length_add (cs : CoxeterSystem M W) (c : R) {u v : W}
    (hlen : cs.length (u * v) = cs.length u + cs.length v) :
    heckeLeftOp cs c (u * v) = heckeLeftOp cs c u * heckeLeftOp cs c v := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  obtain ⟨τ, hτ, rfl⟩ := cs.exists_isReduced v
  have hωτ : cs.IsReduced (ω ++ τ) := isReduced_append_of_length_add hω hτ hlen
  rw [← cs.wordProd_append, heckeLeftOp_wordProd cs c hωτ, heckeLeftOp_wordProd cs c hω,
    heckeLeftOp_wordProd cs c hτ, List.map_append, List.prod_append]

/-- Multiplying `T_u` on the left by `T_{s_i}` when `i` is not a left descent of `u`. -/
theorem heckeLeftMul_mul_heckeLeftOp_of_not_isLeftDescent (cs : CoxeterSystem M W) (c : R)
    {i : B} {u : W} (h : ¬ cs.IsLeftDescent u i) :
    cs.heckeLeftMul c i * heckeLeftOp cs c u = heckeLeftOp cs c (cs.simple i * u) := by
  have hlen : cs.length (cs.simple i * u) = cs.length (cs.simple i) + cs.length u := by
    rw [cs.not_isLeftDescent_iff.mp h, cs.length_simple, add_comm]
  rw [heckeLeftOp_mul_of_length_add cs c hlen, heckeLeftOp_simple]

/-- Multiplying `T_u` on the left by `T_{s_i}` when `i` is a left descent of `u`. -/
theorem heckeLeftMul_mul_heckeLeftOp_of_isLeftDescent (cs : CoxeterSystem M W) (c : R)
    {i : B} {u : W} (h : cs.IsLeftDescent u i) :
    cs.heckeLeftMul c i * heckeLeftOp cs c u =
      c • heckeLeftOp cs c u + heckeLeftOp cs c (cs.simple i * u) := by
  have hnd : ¬ cs.IsLeftDescent (cs.simple i * u) i :=
    cs.isLeftDescent_iff_not_isLeftDescent_mul.mp h
  have hu : heckeLeftOp cs c u =
      cs.heckeLeftMul c i * heckeLeftOp cs c (cs.simple i * u) := by
    rw [heckeLeftMul_mul_heckeLeftOp_of_not_isLeftDescent cs c hnd,
      cs.simple_mul_simple_cancel_left]
  calc
    cs.heckeLeftMul c i * heckeLeftOp cs c u
      = (cs.heckeLeftMul c i * cs.heckeLeftMul c i) *
          heckeLeftOp cs c (cs.simple i * u) := by rw [hu, mul_assoc]
    _ = (c • cs.heckeLeftMul c i + 1) * heckeLeftOp cs c (cs.simple i * u) := by
        rw [cs.heckeLeftMul_mul_self]
    _ = c • (cs.heckeLeftMul c i * heckeLeftOp cs c (cs.simple i * u)) +
          heckeLeftOp cs c (cs.simple i * u) := by
        rw [add_mul, smul_mul_assoc, one_mul]
    _ = c • heckeLeftOp cs c u + heckeLeftOp cs c (cs.simple i * u) := by rw [← hu]

/-- Every left regular Hecke operator `T_u` commutes with every simple right regular operator. -/
theorem heckeLeftOp_commute_heckeRightMul (cs : CoxeterSystem M W) (c : R) (u : W) (j : B) :
    Commute (heckeLeftOp cs c u) (cs.heckeRightMul c j) := by
  rw [heckeLeftOp_def]
  have h := heckeLeftRight_comm_bimodule cs c (cs.exists_isReduced u).choose [j]
  simpa only [List.map_singleton, List.prod_singleton] using h

/-- Right regular operators along the reverse of a reduced word `ω` send the identity basis vector
to the basis vector of `cs.wordProd ω`. -/
theorem prod_map_heckeRightMul_apply_single_one (cs : CoxeterSystem M W) (c : R) {ω : List B}
    (hω : cs.IsReduced ω) :
    (ω.reverse.map (cs.heckeRightMul c)).prod (Finsupp.single 1 1) =
      Finsupp.single (cs.wordProd ω) 1 := by
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω i ih =>
    have hω' : cs.IsReduced ω := by
      have htake := hω.take ω.length
      simpa only [List.take_left] using htake
    have hi : ¬ cs.IsRightDescent (cs.wordProd ω) i := by
      rw [cs.not_isRightDescent_iff, ← cs.wordProd_singleton, ← cs.wordProd_append,
        hω.eq, hω'.eq, List.length_append, List.length_singleton]
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, mul_apply_eq_comp, ih hω',
      cs.heckeRightMul_single_of_not_isRightDescent hi, cs.wordProd_append, cs.wordProd_singleton]

/-- An endomorphism commuting with all left regular Hecke operators is uniquely determined by its
value on the identity basis vector `Finsupp.single 1 1`. -/
theorem ext_of_commute_heckeLeftMul (cs : CoxeterSystem M W) {c : R}
    {f g : Module.End R (W →₀ R)}
    (hf : ∀ i, Commute f (cs.heckeLeftMul c i))
    (hg : ∀ i, Commute g (cs.heckeLeftMul c i))
    (h : f (Finsupp.single 1 1) = g (Finsupp.single 1 1)) : f = g := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  induction hn : cs.length w using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hw : w = 1
    · rw [hw, h]
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
    have hi' : ¬ cs.IsLeftDescent (cs.simple i * w) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
    have hsingle : Finsupp.single w (1 : R) =
        cs.heckeLeftMul c i (Finsupp.single (cs.simple i * w) 1) := by
      rw [cs.heckeLeftMul_single_of_not_isLeftDescent hi', cs.simple_mul_simple_cancel_left]
    have hlt : cs.length (cs.simple i * w) < n := hn ▸ hi
    rw [hsingle, ← mul_apply_eq_comp, (hf i).eq, mul_apply_eq_comp, ih _ hlt _ rfl,
      ← mul_apply_eq_comp, ← (hg i).eq, mul_apply_eq_comp]

/-- The right regular Hecke operators satisfy all Coxeter braid relations. -/
theorem prod_map_heckeRightMul_braidWord (cs : CoxeterSystem M W) (c : R) (i i' : B) :
    ((CoxeterSystem.braidWord M i i').map (cs.heckeRightMul c)).prod =
      ((CoxeterSystem.braidWord M i' i).map (cs.heckeRightMul c)).prod := by
  have hcomm (ω : List B) (k : B) :
      Commute ((ω.map (cs.heckeRightMul c)).prod) (cs.heckeLeftMul c k) := by
    have h := (heckeLeftRight_comm_bimodule cs c [k] ω).symm
    simpa only [List.map_singleton, List.prod_singleton] using h
  refine ext_of_commute_heckeLeftMul cs (hcomm _) (hcomm _) ?_
  have h1 : cs.IsReduced (CoxeterSystem.braidWord M i i').reverse :=
    isReduced_reverse (cs.isReduced_braidWord i i')
  have h2 : cs.IsReduced (CoxeterSystem.braidWord M i' i).reverse :=
    isReduced_reverse (cs.isReduced_braidWord i' i)
  have heq1 := prod_map_heckeRightMul_apply_single_one cs c h1
  have heq2 := prod_map_heckeRightMul_apply_single_one cs c h2
  rw [List.reverse_reverse] at heq1 heq2
  rw [heq1, heq2, cs.wordProd_reverse, cs.wordProd_reverse, cs.wordProd_braidWord_eq]

/-- The right regular Iwahori–Hecke operator associated to `u : W`, defined as the product of
simple right operators along the reverse of a chosen reduced word for `u`. -/
noncomputable def heckeRightOp (cs : CoxeterSystem M W) (c : R) (u : W) :
    Module.End R (W →₀ R) :=
  ((cs.exists_isReduced u).choose.reverse.map (cs.heckeRightMul c)).prod

/-- Unfolding identity for `heckeRightOp`. -/
theorem heckeRightOp_def (cs : CoxeterSystem M W) (c : R) (u : W) :
    heckeRightOp cs c u =
      ((cs.exists_isReduced u).choose.reverse.map (cs.heckeRightMul c)).prod :=
  (rfl)

/-- By Matsumoto's theorem for right operators, `heckeRightOp cs c (cs.wordProd ω)` equals the
product of the simple right regular operators along `ω.reverse` for any reduced word `ω`. -/
@[simp]
theorem heckeRightOp_wordProd (cs : CoxeterSystem M W) (c : R) {ω : List B}
    (hω : cs.IsReduced ω) :
    heckeRightOp cs c (cs.wordProd ω) = (ω.reverse.map (cs.heckeRightMul c)).prod := by
  rw [heckeRightOp_def]
  have hspec := (cs.exists_isReduced (cs.wordProd ω)).choose_spec
  refine TauCeti.matsumoto cs (cs.heckeRightMul c)
    (prod_map_heckeRightMul_braidWord cs c)
    (isReduced_reverse hspec.1) (isReduced_reverse hω) ?_
  rw [cs.wordProd_reverse, cs.wordProd_reverse, ← hspec.2]

/-- The right regular Hecke operator at the identity element is the identity endomorphism. -/
@[simp]
theorem heckeRightOp_one (cs : CoxeterSystem M W) (c : R) :
    heckeRightOp cs c 1 = 1 := by
  have h := heckeRightOp_wordProd cs c (ω := []) isReduced_nil
  simpa only [cs.wordProd_nil, List.reverse_nil, List.map_nil, List.prod_nil] using h

/-- The right regular Hecke operator at a simple reflection `cs.simple i` is
`cs.heckeRightMul c i`. -/
@[simp]
theorem heckeRightOp_simple (cs : CoxeterSystem M W) (c : R) (i : B) :
    heckeRightOp cs c (cs.simple i) = cs.heckeRightMul c i := by
  have h := heckeRightOp_wordProd cs c (ω := [i]) (isReduced_singleton i)
  simpa only [cs.wordProd_singleton, List.reverse_singleton, List.map_singleton,
    List.prod_singleton] using h

/-- Applying `heckeRightOp cs c u` to the identity basis vector yields the basis vector of `u`. -/
@[simp]
theorem heckeRightOp_apply_single_one (cs : CoxeterSystem M W) (c : R) (u : W) :
    heckeRightOp cs c u (Finsupp.single 1 1) = Finsupp.single u 1 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  rw [heckeRightOp_wordProd cs c hω, prod_map_heckeRightMul_apply_single_one cs c hω]

/-- Length-additive anti-multiplicativity of the right regular Hecke operators: if
`ℓ(u * v) = ℓ(u) + ℓ(v)`, then `R_{u * v} = R_v * R_u`. -/
theorem heckeRightOp_mul_of_length_add (cs : CoxeterSystem M W) (c : R) {u v : W}
    (hlen : cs.length (u * v) = cs.length u + cs.length v) :
    heckeRightOp cs c (u * v) = heckeRightOp cs c v * heckeRightOp cs c u := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  obtain ⟨τ, hτ, rfl⟩ := cs.exists_isReduced v
  have hωτ : cs.IsReduced (ω ++ τ) := isReduced_append_of_length_add hω hτ hlen
  rw [← cs.wordProd_append, heckeRightOp_wordProd cs c hωτ, heckeRightOp_wordProd cs c hω,
    heckeRightOp_wordProd cs c hτ, List.reverse_append, List.map_append, List.prod_append]

/-- Multiplying `R_u` on the left by `R_{s_i}` when `i` is not a right descent of `u`. -/
theorem heckeRightMul_mul_heckeRightOp_of_not_isRightDescent (cs : CoxeterSystem M W) (c : R)
    {i : B} {u : W} (h : ¬ cs.IsRightDescent u i) :
    cs.heckeRightMul c i * heckeRightOp cs c u = heckeRightOp cs c (u * cs.simple i) := by
  have hlen : cs.length (u * cs.simple i) = cs.length u + cs.length (cs.simple i) := by
    rw [cs.not_isRightDescent_iff.mp h, cs.length_simple]
  rw [heckeRightOp_mul_of_length_add cs c hlen, heckeRightOp_simple]

/-- Multiplying `R_u` on the left by `R_{s_i}` when `i` is a right descent of `u`. -/
theorem heckeRightMul_mul_heckeRightOp_of_isRightDescent (cs : CoxeterSystem M W) (c : R)
    {i : B} {u : W} (h : cs.IsRightDescent u i) :
    cs.heckeRightMul c i * heckeRightOp cs c u =
      c • heckeRightOp cs c u + heckeRightOp cs c (u * cs.simple i) := by
  have hnd : ¬ cs.IsRightDescent (u * cs.simple i) i :=
    cs.isRightDescent_iff_not_isRightDescent_mul.mp h
  have hu : heckeRightOp cs c u =
      cs.heckeRightMul c i * heckeRightOp cs c (u * cs.simple i) := by
    rw [heckeRightMul_mul_heckeRightOp_of_not_isRightDescent cs c hnd,
      cs.simple_mul_simple_cancel_right]
  calc
    cs.heckeRightMul c i * heckeRightOp cs c u
      = (cs.heckeRightMul c i * cs.heckeRightMul c i) *
          heckeRightOp cs c (u * cs.simple i) := by rw [hu, mul_assoc]
    _ = (c • cs.heckeRightMul c i + 1) * heckeRightOp cs c (u * cs.simple i) := by
        rw [cs.heckeRightMul_mul_self]
    _ = c • (cs.heckeRightMul c i * heckeRightOp cs c (u * cs.simple i)) +
          heckeRightOp cs c (u * cs.simple i) := by
        rw [add_mul, smul_mul_assoc, one_mul]
    _ = c • heckeRightOp cs c u + heckeRightOp cs c (u * cs.simple i) := by rw [← hu]

/-- Every right regular Hecke operator commutes with every simple left regular operator. -/
theorem heckeRightOp_commute_heckeLeftMul (cs : CoxeterSystem M W) (c : R) (u : W) (i : B) :
    Commute (heckeRightOp cs c u) (cs.heckeLeftMul c i) := by
  rw [heckeRightOp_def]
  have h := (heckeLeftRight_comm_bimodule cs c [i] (cs.exists_isReduced u).choose.reverse).symm
  simpa only [List.map_singleton, List.prod_singleton] using h

/-- Every left regular Hecke basis operator `T_u` commutes with every right regular Hecke basis
operator `R_v`. -/
theorem commute_heckeLeftOp_heckeRightOp (cs : CoxeterSystem M W) (c : R) (u v : W) :
    Commute (heckeLeftOp cs c u) (heckeRightOp cs c v) := by
  rw [heckeLeftOp_def, heckeRightOp_def]
  exact heckeLeftRight_comm_bimodule cs c _ _

end Bimodule

section MatrixBimodule

variable {B W R : Type*} [Group W] {M : CoxeterMatrix B} [CommRing R]

/-- Products of left regular Hecke matrices along any word `ω` commute with products of right
regular Hecke matrices along any word `τ`, at any ring parameter `s : R`. -/
theorem heckeLeftMatrix_commute_heckeRightMatrix_wordProd [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (s : R) (ω τ : List B) :
    Commute ((ω.map (cs.heckeLeftMatrix s)).prod) ((τ.map (cs.heckeRightMatrix s)).prod) := by
  refine Commute.list_prod_left _ _ fun A hA ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hA
  refine Commute.list_prod_right _ _ fun B hB ↦ ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hB
  exact cs.commute_heckeLeftMatrix_heckeRightMatrix s i j

private lemma heckeLeftMatrix_wordProd_eq_toMatrix_aux [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (q : Rˣ) (ω : List B) :
    (ω.map (cs.heckeLeftMatrix (q : R))).prod =
      LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        ((q : R) ^ ω.length • (ω.map (cs.heckeLeftMul ((q : R) - (↑q⁻¹ : R)))).prod) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih,
      cs.heckeLeftMatrix_eq_toMatrix_heckeLeftMul q i, ← LinearMap.toMatrix_mul,
      smul_mul_smul_comm, pow_succ']

/-- Along any reduced word `ω`, the product of left regular Hecke matrices at a unit parameter `q`
is the PBW-basis matrix of `q ^ ω.length • heckeLeftOp cs (q - q⁻¹) (cs.wordProd ω)`. -/
theorem heckeLeftMatrix_wordProd_eq_toMatrix_heckeLeftOp [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (q : Rˣ) {ω : List B} (hω : cs.IsReduced ω) :
    (ω.map (cs.heckeLeftMatrix (q : R))).prod =
      LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        ((q : R) ^ ω.length • heckeLeftOp cs ((q : R) - (↑q⁻¹ : R)) (cs.wordProd ω)) := by
  rw [heckeLeftOp_wordProd cs _ hω]
  exact heckeLeftMatrix_wordProd_eq_toMatrix_aux cs q ω

private lemma heckeRightMatrix_wordProd_eq_toMatrix_aux [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (q : Rˣ) (ω : List B) :
    (ω.map (cs.heckeRightMatrix (q : R))).prod =
      LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        ((q : R) ^ ω.length • (ω.map (cs.heckeRightMul ((q : R) - (↑q⁻¹ : R)))).prod) := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih,
      cs.heckeRightMatrix_eq_toMatrix_heckeRightMul q i, ← LinearMap.toMatrix_mul,
      smul_mul_smul_comm, pow_succ']

/-- Along the reverse of any reduced word `ω`, the product of right regular Hecke matrices at a
unit parameter `q` is the PBW-basis matrix of
`q ^ ω.length • heckeRightOp cs (q - q⁻¹) (cs.wordProd ω)`. -/
theorem heckeRightMatrix_wordProd_eq_toMatrix_heckeRightOp [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (q : Rˣ) {ω : List B} (hω : cs.IsReduced ω) :
    (ω.reverse.map (cs.heckeRightMatrix (q : R))).prod =
      LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        ((q : R) ^ ω.length • heckeRightOp cs ((q : R) - (↑q⁻¹ : R)) (cs.wordProd ω)) := by
  rw [heckeRightOp_wordProd cs _ hω]
  simpa only [List.length_reverse] using
    heckeRightMatrix_wordProd_eq_toMatrix_aux cs q ω.reverse

end MatrixBimodule

/-! ### Section 2: Quadratic relations and rescalings -/

section Quadratic

variable {B W R : Type*} [Group W] {M : CoxeterMatrix B} [CommRing R]

private lemma quadratic_factor_of_mul_self {A : Type*} [Ring A] [Algebra R A]
    {T : A} {c u : R} (hsq : T * T = c • T + 1) (hu : u * u = c * u + 1) :
    (T - u • 1) * (T + (u - c) • 1) = 0 := by
  have huc : u * (u - c) = 1 := by
    calc
      u * (u - c) = u * u - u * c := mul_sub u u c
      _ = c * u + 1 - u * c := by rw [hu]
      _ = 1 := by ring
  calc
    (T - u • 1) * (T + (u - c) • 1)
      = (T - u • 1) * T + (T - u • 1) * ((u - c) • 1) := mul_add _ _ _
    _ = (T * T - u • T) + ((u - c) • T - ((u - c) * u) • (1 : A)) := by
          rw [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_sub, smul_smul]
    _ = (c • T + 1) + (u - c) • T - u • T - (1 : A) := by
          rw [hsq, mul_comm (u - c) u, huc, one_smul]; abel
    _ = ((c + (u - c) - u) • T) + ((1 : A) - 1) := by
          simp only [add_smul, sub_smul]; abel_nf
    _ = 0 := by
          have hc : c + (u - c) - u = 0 := by ring
          rw [hc, zero_smul, sub_self, add_zero]

/-- Factored quadratic relation `(T_i - u)(T_i + (u - c)) = 0` for the left regular Hecke
operator whenever `u² = c u + 1`. -/
theorem heckeLeftMul_quadratic_factor_of_sq (cs : CoxeterSystem M W) (c u : R)
    (hu : u * u = c * u + 1) (i : B) :
    (cs.heckeLeftMul c i - u • 1) * (cs.heckeLeftMul c i + (u - c) • 1) = 0 :=
  quadratic_factor_of_mul_self (cs.heckeLeftMul_mul_self c i) hu

/-- Factored quadratic relation `(R_i - u)(R_i + (u - c)) = 0` for the right regular Hecke
operator whenever `u² = c u + 1`. -/
theorem heckeRightMul_quadratic_factor_of_sq (cs : CoxeterSystem M W) (c u : R)
    (hu : u * u = c * u + 1) (i : B) :
    (cs.heckeRightMul c i - u • 1) * (cs.heckeRightMul c i + (u - c) • 1) = 0 :=
  quadratic_factor_of_mul_self (cs.heckeRightMul_mul_self c i) hu

/-- Factored quadratic relation `(T_i - q)(T_i + q⁻¹) = 0` for the normalized left regular Hecke
operator at parameter `c = q - q⁻¹`. -/
theorem heckeLeftMul_quadratic_relation (cs : CoxeterSystem M W) (q : Rˣ) (i : B) :
    (cs.heckeLeftMul ((q : R) - (↑q⁻¹ : R)) i - (q : R) • 1) *
      (cs.heckeLeftMul ((q : R) - (↑q⁻¹ : R)) i + (↑q⁻¹ : R) • 1) = 0 := by
  have hu : (q : R) * (q : R) = ((q : R) - (↑q⁻¹ : R)) * (q : R) + 1 := by
    rw [sub_mul, Units.inv_mul]; ring
  have hsub : (q : R) - ((q : R) - (↑q⁻¹ : R)) = (↑q⁻¹ : R) := by ring
  simpa only [hsub] using heckeLeftMul_quadratic_factor_of_sq cs ((q : R) - (↑q⁻¹ : R)) (q : R) hu i

/-- Factored quadratic relation `(R_i - q)(R_i + q⁻¹) = 0` for the normalized right regular Hecke
operator at parameter `c = q - q⁻¹`. -/
theorem heckeRightMul_quadratic_relation (cs : CoxeterSystem M W) (q : Rˣ) (i : B) :
    (cs.heckeRightMul ((q : R) - (↑q⁻¹ : R)) i - (q : R) • 1) *
      (cs.heckeRightMul ((q : R) - (↑q⁻¹ : R)) i + (↑q⁻¹ : R) • 1) = 0 := by
  have hu : (q : R) * (q : R) = ((q : R) - (↑q⁻¹ : R)) * (q : R) + 1 := by
    rw [sub_mul, Units.inv_mul]; ring
  have hsub : (q : R) - ((q : R) - (↑q⁻¹ : R)) = (↑q⁻¹ : R) := by ring
  simpa only [hsub] using
    heckeRightMul_quadratic_factor_of_sq cs ((q : R) - (↑q⁻¹ : R)) (q : R) hu i

/-- Classical Iwahori–Hecke quadratic relation `(T_i - s²)(T_i + 1) = 0` for the rescaled left
regular operator `T_i = s • heckeLeftMul cs (s - s⁻¹) i`. -/
theorem heckeLeftMul_rescaled_quadratic_relation (cs : CoxeterSystem M W) (s : Rˣ) (i : B) :
    ((s : R) • cs.heckeLeftMul ((s : R) - (↑s⁻¹ : R)) i - ((s : R) ^ 2) • 1) *
      ((s : R) • cs.heckeLeftMul ((s : R) - (↑s⁻¹ : R)) i + 1) = 0 := by
  have hq := heckeLeftMul_quadratic_relation cs s i
  have hscale :
      ((s : R) • cs.heckeLeftMul ((s : R) - (↑s⁻¹ : R)) i - ((s : R) ^ 2) • 1) *
        ((s : R) • cs.heckeLeftMul ((s : R) - (↑s⁻¹ : R)) i + 1) =
      ((s : R) * (s : R)) •
        ((cs.heckeLeftMul ((s : R) - (↑s⁻¹ : R)) i - (s : R) • 1) *
          (cs.heckeLeftMul ((s : R) - (↑s⁻¹ : R)) i + (↑s⁻¹ : R) • 1)) := by
    rw [← smul_mul_smul_comm, smul_sub, smul_smul, ← sq, smul_add, smul_smul, Units.mul_inv,
      one_smul]
  rw [hscale, hq, smul_zero]

/-- Classical Iwahori–Hecke quadratic relation `(R_i - s²)(R_i + 1) = 0` for the rescaled right
regular operator `R_i = s • heckeRightMul cs (s - s⁻¹) i`. -/
theorem heckeRightMul_rescaled_quadratic_relation (cs : CoxeterSystem M W) (s : Rˣ) (i : B) :
    ((s : R) • cs.heckeRightMul ((s : R) - (↑s⁻¹ : R)) i - ((s : R) ^ 2) • 1) *
      ((s : R) • cs.heckeRightMul ((s : R) - (↑s⁻¹ : R)) i + 1) = 0 := by
  have hq := heckeRightMul_quadratic_relation cs s i
  have hscale :
      ((s : R) • cs.heckeRightMul ((s : R) - (↑s⁻¹ : R)) i - ((s : R) ^ 2) • 1) *
        ((s : R) • cs.heckeRightMul ((s : R) - (↑s⁻¹ : R)) i + 1) =
      ((s : R) * (s : R)) •
        ((cs.heckeRightMul ((s : R) - (↑s⁻¹ : R)) i - (s : R) • 1) *
          (cs.heckeRightMul ((s : R) - (↑s⁻¹ : R)) i + (↑s⁻¹ : R) • 1)) := by
    rw [← smul_mul_smul_comm, smul_sub, smul_smul, ← sq, smul_add, smul_smul, Units.mul_inv,
      one_smul]
  rw [hscale, hq, smul_zero]

/-- Factored quadratic relation `(M_i - s² I)(M_i + I) = 0` for the left regular Hecke matrix at
any ring parameter `s : R` (including non-units). -/
theorem heckeLeftMatrix_quadratic_relation [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (s : R) (i : B) :
    (cs.heckeLeftMatrix s i - (s ^ 2) • 1) * (cs.heckeLeftMatrix s i + 1) = 0 := by
  calc
    (cs.heckeLeftMatrix s i - (s ^ 2) • 1) * (cs.heckeLeftMatrix s i + 1)
      = cs.heckeLeftMatrix s i * cs.heckeLeftMatrix s i +
          cs.heckeLeftMatrix s i - (s ^ 2) • cs.heckeLeftMatrix s i - (s ^ 2) • 1 := by
          simp only [sub_mul, mul_add, smul_mul_assoc, mul_one, one_mul]; abel
    _ = ((s ^ 2 - 1) • cs.heckeLeftMatrix s i + (s ^ 2) • 1) +
          cs.heckeLeftMatrix s i - (s ^ 2) • cs.heckeLeftMatrix s i - (s ^ 2) • 1 := by
          rw [cs.heckeLeftMatrix_mul_self s i]
    _ = 0 := by rw [sub_smul, one_smul]; abel

/-- Factored quadratic relation `(M_i - s² I)(M_i + I) = 0` for the right regular Hecke matrix at
any ring parameter `s : R` (including non-units). -/
theorem heckeRightMatrix_quadratic_relation [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (s : R) (i : B) :
    (cs.heckeRightMatrix s i - (s ^ 2) • 1) * (cs.heckeRightMatrix s i + 1) = 0 := by
  calc
    (cs.heckeRightMatrix s i - (s ^ 2) • 1) * (cs.heckeRightMatrix s i + 1)
      = cs.heckeRightMatrix s i * cs.heckeRightMatrix s i +
          cs.heckeRightMatrix s i - (s ^ 2) • cs.heckeRightMatrix s i - (s ^ 2) • 1 := by
          simp only [sub_mul, mul_add, smul_mul_assoc, mul_one, one_mul]; abel
    _ = ((s ^ 2 - 1) • cs.heckeRightMatrix s i + (s ^ 2) • 1) +
          cs.heckeRightMatrix s i - (s ^ 2) • cs.heckeRightMatrix s i - (s ^ 2) • 1 := by
          rw [cs.heckeRightMatrix_mul_self s i]
    _ = 0 := by rw [sub_smul, one_smul]; abel

private lemma heckeLeftMul_mul_sub_smul_one (cs : CoxeterSystem M W) (c : R) (i : B) :
    cs.heckeLeftMul c i * (cs.heckeLeftMul c i - c • 1) = 1 := by
  rw [mul_sub, mul_smul_comm, mul_one, cs.heckeLeftMul_mul_self, add_sub_cancel_left]

private lemma sub_smul_one_mul_heckeLeftMul (cs : CoxeterSystem M W) (c : R) (i : B) :
    (cs.heckeLeftMul c i - c • 1) * cs.heckeLeftMul c i = 1 := by
  rw [sub_mul, smul_mul_assoc, one_mul, cs.heckeLeftMul_mul_self, add_sub_cancel_left]

/-- Every simple left regular Hecke operator `cs.heckeLeftMul c i` is a unit in the endomorphism
ring over any commutative ring `R`, with inverse `cs.heckeLeftMul c i - c • 1`. -/
theorem isUnit_heckeLeftMul (cs : CoxeterSystem M W) (c : R) (i : B) :
    IsUnit (cs.heckeLeftMul c i) :=
  ⟨⟨cs.heckeLeftMul c i, cs.heckeLeftMul c i - c • 1,
    heckeLeftMul_mul_sub_smul_one cs c i, sub_smul_one_mul_heckeLeftMul cs c i⟩, rfl⟩

private lemma heckeRightMul_mul_sub_smul_one (cs : CoxeterSystem M W) (c : R) (i : B) :
    cs.heckeRightMul c i * (cs.heckeRightMul c i - c • 1) = 1 := by
  rw [mul_sub, mul_smul_comm, mul_one, cs.heckeRightMul_mul_self, add_sub_cancel_left]

/-- Every simple right regular Hecke operator `cs.heckeRightMul c i` is a unit in the endomorphism
ring over any commutative ring `R`. -/
theorem isUnit_heckeRightMul (cs : CoxeterSystem M W) (c : R) (i : B) :
    IsUnit (cs.heckeRightMul c i) :=
  ⟨⟨cs.heckeRightMul c i, cs.heckeRightMul c i - c • 1,
    heckeRightMul_mul_sub_smul_one cs c i, by
      rw [sub_mul, smul_mul_assoc, one_mul, cs.heckeRightMul_mul_self, add_sub_cancel_left]⟩, rfl⟩

/-- Every left regular Hecke basis operator `heckeLeftOp cs c u` is a unit over any commutative
ring `R`. -/
theorem isUnit_heckeLeftOp (cs : CoxeterSystem M W) (c : R) (u : W) :
    IsUnit (heckeLeftOp cs c u) := by
  rw [heckeLeftOp_def]
  refine List.prod_isUnit fun f hf ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
  exact isUnit_heckeLeftMul cs c i

/-- Every right regular Hecke basis operator `heckeRightOp cs c u` is a unit over any commutative
ring `R`. -/
theorem isUnit_heckeRightOp (cs : CoxeterSystem M W) (c : R) (u : W) :
    IsUnit (heckeRightOp cs c u) := by
  rw [heckeRightOp_def]
  refine List.prod_isUnit fun f hf ↦ ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hf
  exact isUnit_heckeRightMul cs c i

end Quadratic

/-! ### Section 3: Bruhat covering equivalence and exact support of `T_s T_w` -/

section BruhatCoverSupport

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private lemma simple_mul_ne_self (cs : CoxeterSystem M W) (i : B) (w : W) :
    cs.simple i * w ≠ w := by
  intro h
  have h1 : cs.simple i = 1 := mul_right_cancel (h.trans (one_mul w).symm)
  have hlen := congrArg cs.length h1
  rw [cs.length_simple, cs.length_one] at hlen
  exact Nat.one_ne_zero hlen

private lemma mul_simple_ne_self (cs : CoxeterSystem M W) (w : W) (i : B) :
    w * cs.simple i ≠ w := by
  intro h
  have h1 : cs.simple i = 1 := mul_left_cancel (h.trans (mul_one w).symm)
  have hlen := congrArg cs.length h1
  rw [cs.length_simple, cs.length_one] at hlen
  exact Nat.one_ne_zero hlen

/-- `w` covers `cs.simple i * w` in the Bruhat order if and only if `i` is a left descent of
`w`. -/
theorem bruhatCovBy_simple_mul_iff_isLeftDescent (cs : CoxeterSystem M W) (i : B) (w : W) :
    cs.BruhatCovBy (cs.simple i * w) w ↔ cs.IsLeftDescent w i := by
  refine ⟨fun h ↦ ?_, cs.bruhatCovBy_simple_mul_of_isLeftDescent⟩
  rw [cs.isLeftDescent_iff]
  have hlen := h.length_add_one_eq
  omega

/-- `cs.simple i * w` covers `w` in the Bruhat order if and only if `i` is not a left descent of
`w`. -/
theorem bruhatCovBy_self_simple_mul_iff_not_isLeftDescent (cs : CoxeterSystem M W) (i : B)
    (w : W) :
    cs.BruhatCovBy w (cs.simple i * w) ↔ ¬ cs.IsLeftDescent w i := by
  have h := bruhatCovBy_simple_mul_iff_isLeftDescent cs i (cs.simple i * w)
  rw [cs.simple_mul_simple_cancel_left] at h
  rw [h]
  have hd := cs.isLeftDescent_iff_not_isLeftDescent_mul (w := w) (i := i)
  exact ⟨fun h1 h2 ↦ hd.mp h2 h1, fun h1 ↦ Classical.byContradiction fun h2 ↦ h1 (hd.mpr h2)⟩

/-- `w` covers `w * cs.simple i` in the Bruhat order if and only if `i` is a right descent of
`w`. -/
theorem bruhatCovBy_mul_simple_iff_isRightDescent (cs : CoxeterSystem M W) (w : W) (i : B) :
    cs.BruhatCovBy (w * cs.simple i) w ↔ cs.IsRightDescent w i := by
  refine ⟨fun h ↦ ?_, cs.bruhatCovBy_mul_simple_of_isRightDescent⟩
  rw [cs.isRightDescent_iff]
  have hlen := h.length_add_one_eq
  omega

/-- `w * cs.simple i` covers `w` in the Bruhat order if and only if `i` is not a right descent of
`w`. -/
theorem bruhatCovBy_self_mul_simple_iff_not_isRightDescent (cs : CoxeterSystem M W) (w : W)
    (i : B) :
    cs.BruhatCovBy w (w * cs.simple i) ↔ ¬ cs.IsRightDescent w i := by
  have h := bruhatCovBy_mul_simple_iff_isRightDescent cs (w * cs.simple i) i
  rw [cs.simple_mul_simple_cancel_right] at h
  rw [h]
  have hd := cs.isRightDescent_iff_not_isRightDescent_mul (w := w) (i := i)
  exact ⟨fun h1 h2 ↦ hd.mp h2 h1, fun h1 ↦ Classical.byContradiction fun h2 ↦ h1 (hd.mpr h2)⟩

section SemiringSupport

variable {R : Type*} [CommSemiring R]

/-- Left Hecke action on a basis vector when `cs.simple i * w ⋖ w` in Bruhat order. -/
theorem heckeLeftMul_single_of_bruhatCovBy_left (cs : CoxeterSystem M W) (c : R)
    {i : B} {w : W} (h : cs.BruhatCovBy (cs.simple i * w) w) (r : R) :
    cs.heckeLeftMul c i (Finsupp.single w r) =
      c • Finsupp.single w r + Finsupp.single (cs.simple i * w) r :=
  cs.heckeLeftMul_single_of_isLeftDescent
    ((bruhatCovBy_simple_mul_iff_isLeftDescent cs i w).mp h) r

/-- Left Hecke action on a basis vector when `w ⋖ cs.simple i * w` in Bruhat order. -/
theorem heckeLeftMul_single_of_bruhatCovBy_right (cs : CoxeterSystem M W) (c : R)
    {i : B} {w : W} (h : cs.BruhatCovBy w (cs.simple i * w)) (r : R) :
    cs.heckeLeftMul c i (Finsupp.single w r) = Finsupp.single (cs.simple i * w) r :=
  cs.heckeLeftMul_single_of_not_isLeftDescent
    ((bruhatCovBy_self_simple_mul_iff_not_isLeftDescent cs i w).mp h) r

/-- Right Hecke action on a basis vector when `w * cs.simple i ⋖ w` in Bruhat order. -/
theorem heckeRightMul_single_of_bruhatCovBy_left (cs : CoxeterSystem M W) (c : R)
    {w : W} {i : B} (h : cs.BruhatCovBy (w * cs.simple i) w) (r : R) :
    cs.heckeRightMul c i (Finsupp.single w r) =
      c • Finsupp.single w r + Finsupp.single (w * cs.simple i) r :=
  cs.heckeRightMul_single_of_isRightDescent
    ((bruhatCovBy_mul_simple_iff_isRightDescent cs w i).mp h) r

/-- Right Hecke action on a basis vector when `w ⋖ w * cs.simple i` in Bruhat order. -/
theorem heckeRightMul_single_of_bruhatCovBy_right (cs : CoxeterSystem M W) (c : R)
    {w : W} {i : B} (h : cs.BruhatCovBy w (w * cs.simple i)) (r : R) :
    cs.heckeRightMul c i (Finsupp.single w r) = Finsupp.single (w * cs.simple i) r :=
  cs.heckeRightMul_single_of_not_isRightDescent
    ((bruhatCovBy_self_mul_simple_iff_not_isRightDescent cs w i).mp h) r

/-- The support of `cs.heckeLeftMul c i (Finsupp.single w r)` is always contained in
`{w, cs.simple i * w}`. -/
theorem heckeLeftMul_single_support_subset [DecidableEq W]
    (cs : CoxeterSystem M W) (c : R) (i : B) (w : W) (r : R) :
    (cs.heckeLeftMul c i (Finsupp.single w r)).support ⊆ {w, cs.simple i * w} := by
  intro x hx
  rw [Finsupp.mem_support_iff] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hd : cs.IsLeftDescent w i
  · rw [cs.heckeLeftMul_single_of_isLeftDescent hd, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply] at hx
    by_cases hwx : w = x
    · exact Or.inl hwx.symm
    · by_cases hswx : cs.simple i * w = x
      · exact Or.inr hswx.symm
      · simp only [hwx, hswx, ↓reduceIte, smul_zero, add_zero, ne_eq, not_true_eq_false] at hx
  · rw [cs.heckeLeftMul_single_of_not_isLeftDescent hd, Finsupp.single_apply] at hx
    by_cases hswx : cs.simple i * w = x
    · exact Or.inr hswx.symm
    · simp only [hswx, ↓reduceIte, ne_eq, not_true_eq_false] at hx

/-- The support of `cs.heckeRightMul c i (Finsupp.single w r)` is always contained in
`{w, w * cs.simple i}`. -/
theorem heckeRightMul_single_support_subset [DecidableEq W]
    (cs : CoxeterSystem M W) (c : R) (i : B) (w : W) (r : R) :
    (cs.heckeRightMul c i (Finsupp.single w r)).support ⊆ {w, w * cs.simple i} := by
  intro x hx
  rw [Finsupp.mem_support_iff] at hx
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_cases hd : cs.IsRightDescent w i
  · rw [cs.heckeRightMul_single_of_isRightDescent hd, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply] at hx
    by_cases hwx : w = x
    · exact Or.inl hwx.symm
    · by_cases hwsx : w * cs.simple i = x
      · exact Or.inr hwsx.symm
      · simp only [hwx, hwsx, ↓reduceIte, smul_zero, add_zero, ne_eq, not_true_eq_false] at hx
  · rw [cs.heckeRightMul_single_of_not_isRightDescent hd, Finsupp.single_apply] at hx
    by_cases hwsx : w * cs.simple i = x
    · exact Or.inr hwsx.symm
    · simp only [hwsx, ↓reduceIte, ne_eq, not_true_eq_false] at hx

/-- Exact membership characterization for the support of `T_{s_i}(e_w)` in terms of the Bruhat
covering relation `cs.simple i * w ⋖ w`. -/
theorem mem_support_heckeLeftMul_single_iff [Nontrivial R]
    (cs : CoxeterSystem M W) (c : R) (i : B) (w x : W) :
    x ∈ (cs.heckeLeftMul c i (Finsupp.single w (1 : R))).support ↔
      x = cs.simple i * w ∨ (x = w ∧ cs.BruhatCovBy (cs.simple i * w) w ∧ c ≠ 0) := by
  classical
  have hne : cs.simple i * w ≠ w := simple_mul_ne_self cs i w
  rw [Finsupp.mem_support_iff, bruhatCovBy_simple_mul_iff_isLeftDescent]
  by_cases hd : cs.IsLeftDescent w i
  · rw [cs.heckeLeftMul_single_of_isLeftDescent hd, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hx1 : x = cs.simple i * w
    · subst hx1
      simp only [hne.symm, ↓reduceIte, smul_zero, zero_add, ne_eq, one_ne_zero, not_false_eq_true,
        true_or]
    · by_cases hx2 : x = w
      · subst hx2
        simp only [↓reduceIte, smul_eq_mul, mul_one, hne, add_zero, ne_eq, hx1, hd, true_and,
          false_or]
      · simp only [Ne.symm hx2, Ne.symm hx1, ↓reduceIte, smul_zero, add_zero, ne_eq,
          not_true_eq_false, hx1, hx2, false_and, or_self]
  · rw [cs.heckeLeftMul_single_of_not_isLeftDescent hd, Finsupp.single_apply]
    by_cases hx1 : x = cs.simple i * w
    · subst hx1
      simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_or]
    · simp only [Ne.symm hx1, ↓reduceIte, ne_eq, not_true_eq_false, hx1, hd, false_and, and_false,
        or_self]

/-- Exact membership characterization for the support of `R_{s_i}(e_w)` in terms of the Bruhat
covering relation `w * cs.simple i ⋖ w`. -/
theorem mem_support_heckeRightMul_single_iff [Nontrivial R]
    (cs : CoxeterSystem M W) (c : R) (i : B) (w x : W) :
    x ∈ (cs.heckeRightMul c i (Finsupp.single w (1 : R))).support ↔
      x = w * cs.simple i ∨ (x = w ∧ cs.BruhatCovBy (w * cs.simple i) w ∧ c ≠ 0) := by
  classical
  have hne : w * cs.simple i ≠ w := mul_simple_ne_self cs w i
  rw [Finsupp.mem_support_iff, bruhatCovBy_mul_simple_iff_isRightDescent]
  by_cases hd : cs.IsRightDescent w i
  · rw [cs.heckeRightMul_single_of_isRightDescent hd, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hx1 : x = w * cs.simple i
    · subst hx1
      simp only [hne.symm, ↓reduceIte, smul_zero, zero_add, ne_eq, one_ne_zero, not_false_eq_true,
        true_or]
    · by_cases hx2 : x = w
      · subst hx2
        simp only [↓reduceIte, smul_eq_mul, mul_one, hne, add_zero, ne_eq, hx1, hd, true_and,
          false_or]
      · simp only [Ne.symm hx2, Ne.symm hx1, ↓reduceIte, smul_zero, add_zero, ne_eq,
          not_true_eq_false, hx1, hx2, false_and, or_self]
  · rw [cs.heckeRightMul_single_of_not_isRightDescent hd, Finsupp.single_apply]
    by_cases hx1 : x = w * cs.simple i
    · subst hx1
      simp only [↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, true_or]
    · simp only [Ne.symm hx1, ↓reduceIte, ne_eq, not_true_eq_false, hx1, hd, false_and, and_false,
        or_self]

/-- Exact finite support of `T_{s_i}(e_w)` governed by the Bruhat covering relation
`cs.simple i * w ⋖ w` and whether `c ≠ 0`. -/
theorem heckeLeftMul_support_bruhatCover [Nontrivial R] [DecidableEq W]
    (cs : CoxeterSystem M W) (c : R) (i : B) (w : W) :
    (cs.heckeLeftMul c i (Finsupp.single w (1 : R))).support =
      @ite (Finset W) (cs.BruhatCovBy (cs.simple i * w) w ∧ c ≠ 0)
        (Classical.propDecidable _) {w, cs.simple i * w} {cs.simple i * w} := by
  classical
  ext x
  rw [mem_support_heckeLeftMul_single_iff]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ hx.elim Or.inr (fun hx' ↦ Or.inl hx'.1),
      fun hx ↦ hx.elim (fun hx' ↦ Or.inr ⟨hx', h⟩) Or.inl⟩
  · simp only [Finset.mem_singleton, or_iff_left_iff_imp]
    rintro ⟨-, hcov, hc⟩
    exact absurd ⟨hcov, hc⟩ h

/-- Exact finite support of `R_{s_i}(e_w)` governed by the Bruhat covering relation
`w * cs.simple i ⋖ w` and whether `c ≠ 0`. -/
theorem heckeRightMul_support_bruhatCover [Nontrivial R] [DecidableEq W]
    (cs : CoxeterSystem M W) (c : R) (i : B) (w : W) :
    (cs.heckeRightMul c i (Finsupp.single w (1 : R))).support =
      @ite (Finset W) (cs.BruhatCovBy (w * cs.simple i) w ∧ c ≠ 0)
        (Classical.propDecidable _) {w, w * cs.simple i} {w * cs.simple i} := by
  classical
  ext x
  rw [mem_support_heckeRightMul_single_iff]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hx ↦ hx.elim Or.inr (fun hx' ↦ Or.inl hx'.1),
      fun hx ↦ hx.elim (fun hx' ↦ Or.inr ⟨hx', h⟩) Or.inl⟩
  · simp only [Finset.mem_singleton, or_iff_left_iff_imp]
    rintro ⟨-, hcov, hc⟩
    exact absurd ⟨hcov, hc⟩ h

end SemiringSupport

section MatrixSupport

variable {R : Type*} [CommRing R]

/-- Exact characterization of nonzero entries of the left regular Hecke matrix in terms of the
Bruhat covering relation `cs.simple i * w ⋖ w`. -/
theorem heckeLeftMatrix_ne_zero_bruhatCover (cs : CoxeterSystem M W) (s : R) (i : B) (v w : W) :
    cs.heckeLeftMatrix s i v w ≠ 0 ↔
      (v = cs.simple i * w ∧ s ≠ 0) ∨
        (v = w ∧ cs.BruhatCovBy (cs.simple i * w) w ∧ s ^ 2 - 1 ≠ 0) := by
  classical
  have hne : cs.simple i * w ≠ w := simple_mul_ne_self cs i w
  rw [cs.heckeLeftMatrix_apply, bruhatCovBy_simple_mul_iff_isLeftDescent]
  by_cases hv1 : v = cs.simple i * w
  · subst hv1
    simp only [↓reduceIte, hne, false_and, add_zero, ne_eq, true_and, or_false]
  · by_cases hv2 : v = w
    · subst hv2
      by_cases hd : cs.IsLeftDescent v i
      · simp only [hv1, ↓reduceIte, hd, and_self, zero_add, ne_eq, false_and, true_and, false_or]
      · simp only [hv1, ↓reduceIte, hd, and_false, add_zero, ne_eq, not_true_eq_false, false_and,
          or_self]
    · simp only [hv1, ↓reduceIte, hv2, false_and, add_zero, ne_eq, not_true_eq_false, or_self]

/-- Exact characterization of nonzero entries of the right regular Hecke matrix in terms of the
Bruhat covering relation `w * cs.simple i ⋖ w`. -/
theorem heckeRightMatrix_ne_zero_bruhatCover (cs : CoxeterSystem M W) (s : R) (i : B) (v w : W) :
    cs.heckeRightMatrix s i v w ≠ 0 ↔
      (v = w * cs.simple i ∧ s ≠ 0) ∨
        (v = w ∧ cs.BruhatCovBy (w * cs.simple i) w ∧ s ^ 2 - 1 ≠ 0) := by
  classical
  have hne : w * cs.simple i ≠ w := mul_simple_ne_self cs w i
  rw [cs.heckeRightMatrix_apply, bruhatCovBy_mul_simple_iff_isRightDescent]
  by_cases hv1 : v = w * cs.simple i
  · subst hv1
    simp only [↓reduceIte, hne, false_and, add_zero, ne_eq, true_and, or_false]
  · by_cases hv2 : v = w
    · subst hv2
      by_cases hd : cs.IsRightDescent v i
      · simp only [hv1, ↓reduceIte, hd, and_self, zero_add, ne_eq, false_and, true_and, false_or]
      · simp only [hv1, ↓reduceIte, hd, and_false, add_zero, ne_eq, not_true_eq_false, false_and,
          or_self]
    · simp only [hv1, ↓reduceIte, hv2, false_and, add_zero, ne_eq, not_true_eq_false, or_self]

end MatrixSupport

end BruhatCoverSupport

/-! ### Section 4: Bruhat-interval support triangularity of `T_u T_v` and matrices -/

section Triangularity

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

private lemma bruhatLE_demazureMul_of_sublist_mul_left (cs : CoxeterSystem M W)
    {ω σ : List B} (hσ : σ.Sublist ω) (v : W) :
    cs.BruhatLE (cs.wordProd σ * v) (cs.demazureMul (cs.demazureProd ω) v) := by
  obtain ⟨τ, hτ, rfl⟩ := cs.exists_isReduced v
  have hsub : (σ ++ τ).Sublist (ω ++ τ) := hσ.append_right τ
  have hle : cs.BruhatLE (cs.wordProd (σ ++ τ)) (cs.demazureProd (ω ++ τ)) :=
    cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mpr ⟨σ ++ τ, hsub, rfl⟩
  rw [cs.wordProd_append, cs.demazureProd_append,
    cs.demazureProd_eq_wordProd_of_isReduced hτ] at hle
  exact hle

private lemma bruhatLE_demazureMul_of_sublist_mul_right (cs : CoxeterSystem M W)
    {ω σ : List B} (hσ : σ.Sublist ω) (v : W) :
    cs.BruhatLE (v * cs.wordProd σ) (cs.demazureMul v (cs.demazureProd ω)) := by
  obtain ⟨τ, hτ, rfl⟩ := cs.exists_isReduced v
  have hsub : (τ ++ σ).Sublist (τ ++ ω) := hσ.append_left τ
  have hle : cs.BruhatLE (cs.wordProd (τ ++ σ)) (cs.demazureProd (τ ++ ω)) :=
    cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq.mpr ⟨τ ++ σ, hsub, rfl⟩
  rw [cs.wordProd_append, cs.demazureProd_append,
    cs.demazureProd_eq_wordProd_of_isReduced hτ] at hle
  exact hle

section OperatorTriangularity

variable {R : Type*} [CommSemiring R]

/-- Every element in the support of `(ω.map (cs.heckeLeftMul c)).prod (Finsupp.single v r)` is of
the form `cs.wordProd σ * v` for some sublist `σ` of `ω`. -/
theorem heckeLeftMul_wordProd_apply_single_support_sublist (cs : CoxeterSystem M W) (c : R)
    (ω : List B) (v : W) (r : R) {y : W}
    (hy : y ∈ ((ω.map (cs.heckeLeftMul c)).prod (Finsupp.single v r)).support) :
    ∃ σ : List B, σ.Sublist ω ∧ y = cs.wordProd σ * v := by
  classical
  induction ω generalizing y with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self] at hy
    have hyv : y = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
    exact ⟨[], List.Sublist.slnil, by simp [hyv]⟩
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp] at hy
    set f := (ω.map (cs.heckeLeftMul c)).prod (Finsupp.single v r)
    have hf_sum : cs.heckeLeftMul c i f =
        ∑ x ∈ f.support, cs.heckeLeftMul c i (Finsupp.single x (f x)) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      rw [Finsupp.sum, map_sum]
    rw [hf_sum, Finsupp.mem_support_iff, Finset.sum_apply'] at hy
    obtain ⟨x, hx, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hxy_mem : y ∈ (cs.heckeLeftMul c i (Finsupp.single x (f x))).support :=
      Finsupp.mem_support_iff.mpr hxy
    have hsub := heckeLeftMul_single_support_subset cs c i x (f x) hxy_mem
    obtain ⟨σ, hσω, rfl⟩ := ih hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with rfl | rfl
    · exact ⟨σ, hσω.cons i, rfl⟩
    · exact ⟨i :: σ, hσω.cons_cons i, by rw [cs.wordProd_cons, mul_assoc]⟩

/-- Every element in the support of `(ω.map (cs.heckeLeftMul c)).prod (Finsupp.single v r)` lies
below `cs.demazureMul (cs.demazureProd ω) v` in the Bruhat order. -/
theorem heckeLeftMul_wordProd_apply_single_bruhatLE (cs : CoxeterSystem M W) (c : R)
    (ω : List B) (v : W) (r : R) {y : W}
    (hy : y ∈ ((ω.map (cs.heckeLeftMul c)).prod (Finsupp.single v r)).support) :
    cs.BruhatLE y (cs.demazureMul (cs.demazureProd ω) v) := by
  obtain ⟨σ, hσ, rfl⟩ := heckeLeftMul_wordProd_apply_single_support_sublist cs c ω v r hy
  exact bruhatLE_demazureMul_of_sublist_mul_left cs hσ v

/-- **Bruhat-interval support triangularity of `T_u T_v`**: every element in the support of
`(heckeLeftOp cs c u * heckeLeftOp cs c v) (Finsupp.single 1 1)` lies in the Bruhat interval
`[1, u ★ v]` determined by the Demazure product `cs.demazureMul u v`. -/
theorem heckeLeftOp_mul_heckeLeftOp_support_bruhatInterval (cs : CoxeterSystem M W) (c : R)
    (u v : W) {y : W}
    (hy : y ∈ ((heckeLeftOp cs c u * heckeLeftOp cs c v) (Finsupp.single 1 (1 : R))).support) :
    cs.BruhatLE 1 y ∧ cs.BruhatLE y (cs.demazureMul u v) := by
  refine ⟨cs.one_bruhatLE y, ?_⟩
  rw [mul_apply_eq_comp, heckeLeftOp_apply_single_one, heckeLeftOp_def] at hy
  have hspec := (cs.exists_isReduced u).choose_spec
  have hle :=
    heckeLeftMul_wordProd_apply_single_bruhatLE cs c (cs.exists_isReduced u).choose v 1 hy
  rwa [cs.demazureProd_eq_wordProd_of_isReduced hspec.1, ← hspec.2] at hle

/-- Every element in the support of `(ω.reverse.map (cs.heckeRightMul c)).prod (Finsupp.single v r)`
is of the form `v * cs.wordProd σ` for some sublist `σ` of `ω`. -/
theorem heckeRightMul_wordProd_apply_single_support_sublist (cs : CoxeterSystem M W) (c : R)
    (ω : List B) (v : W) (r : R) {y : W}
    (hy : y ∈ ((ω.reverse.map (cs.heckeRightMul c)).prod (Finsupp.single v r)).support) :
    ∃ σ : List B, σ.Sublist ω ∧ y = v * cs.wordProd σ := by
  classical
  induction ω using List.reverseRecOn generalizing y with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, List.prod_nil, one_apply_eq_self] at hy
    have hyv : y = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hy)
    exact ⟨[], List.Sublist.slnil, by simp [hyv]⟩
  | append_singleton ω i ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, mul_apply_eq_comp] at hy
    set f := (ω.reverse.map (cs.heckeRightMul c)).prod (Finsupp.single v r)
    have hf_sum : cs.heckeRightMul c i f =
        ∑ x ∈ f.support, cs.heckeRightMul c i (Finsupp.single x (f x)) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      rw [Finsupp.sum, map_sum]
    rw [hf_sum, Finsupp.mem_support_iff, Finset.sum_apply'] at hy
    obtain ⟨x, hx, hxy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hxy_mem : y ∈ (cs.heckeRightMul c i (Finsupp.single x (f x))).support :=
      Finsupp.mem_support_iff.mpr hxy
    have hsub := heckeRightMul_single_support_subset cs c i x (f x) hxy_mem
    obtain ⟨σ, hσω, rfl⟩ := ih hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsub
    rcases hsub with rfl | rfl
    · exact ⟨σ, hσω.trans (List.sublist_append_left ω [i]), rfl⟩
    · refine ⟨σ ++ [i], hσω.append (List.Sublist.refl [i]), ?_⟩
      rw [cs.wordProd_append, cs.wordProd_singleton, mul_assoc]

/-- Every element in the support of `(ω.reverse.map (cs.heckeRightMul c)).prod (Finsupp.single v r)`
lies below `cs.demazureMul v (cs.demazureProd ω)` in the Bruhat order. -/
theorem heckeRightMul_wordProd_apply_single_bruhatLE (cs : CoxeterSystem M W) (c : R)
    (ω : List B) (v : W) (r : R) {y : W}
    (hy : y ∈ ((ω.reverse.map (cs.heckeRightMul c)).prod (Finsupp.single v r)).support) :
    cs.BruhatLE y (cs.demazureMul v (cs.demazureProd ω)) := by
  obtain ⟨σ, hσ, rfl⟩ := heckeRightMul_wordProd_apply_single_support_sublist cs c ω v r hy
  exact bruhatLE_demazureMul_of_sublist_mul_right cs hσ v

end OperatorTriangularity

section MatrixTriangularity

variable {R : Type*} [CommRing R]

/-- Any nonzero `(v, w)`-entry of a word product of left regular Hecke matrices forces `v` to be
`cs.wordProd σ * w` for some sublist `σ` of `ω`, over any commutative ring `R` and any parameter
`s : R`. -/
theorem heckeMatrix_wordProd_ne_zero_sublist [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (s : R) (ω : List B) {v w : W}
    (h : ((ω.map (cs.heckeLeftMatrix s)).prod) v w ≠ 0) :
    ∃ σ : List B, σ.Sublist ω ∧ v = cs.wordProd σ * w := by
  induction ω generalizing v with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply] at h
    have hvw : v = w := by
      by_contra hne
      simp only [hne, ↓reduceIte, ne_eq, not_true_eq_false] at h
    exact ⟨[], List.Sublist.slnil, by simp [hvw]⟩
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply] at h
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hx1 : cs.heckeLeftMatrix s i v x ≠ 0 := left_ne_zero_of_mul hx
    have hx2 : ((ω.map (cs.heckeLeftMatrix s)).prod) x w ≠ 0 := right_ne_zero_of_mul hx
    obtain ⟨σ, hσω, rfl⟩ := ih hx2
    rcases (heckeLeftMatrix_ne_zero_bruhatCover cs s i v (cs.wordProd σ * w)).mp hx1 with
      ⟨rfl, -⟩ | ⟨rfl, -, -⟩
    · exact ⟨i :: σ, hσω.cons_cons i, by rw [cs.wordProd_cons, mul_assoc]⟩
    · exact ⟨σ, hσω.cons i, rfl⟩

/-- **Bruhat upper-triangularity of regular Hecke matrix products**: any nonzero `(v, w)`-entry of
`(ω.map (cs.heckeLeftMatrix s)).prod` satisfies `v ≤ cs.demazureMul (cs.demazureProd ω) w` in the
Bruhat order, valid at all parameters `s : R` including non-units. -/
theorem heckeMatrix_upperTriangular_bruhat [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (s : R) (ω : List B) {v w : W}
    (h : ((ω.map (cs.heckeLeftMatrix s)).prod) v w ≠ 0) :
    cs.BruhatLE v (cs.demazureMul (cs.demazureProd ω) w) := by
  obtain ⟨σ, hσ, rfl⟩ := heckeMatrix_wordProd_ne_zero_sublist cs s ω h
  exact bruhatLE_demazureMul_of_sublist_mul_left cs hσ w

/-- Column `1` of a word product of left regular Hecke matrices is supported on the Bruhat interval
below `cs.demazureProd ω`. -/
theorem heckeMatrix_wordProd_apply_one_bruhatLE [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (s : R) (ω : List B) {v : W}
    (h : ((ω.map (cs.heckeLeftMatrix s)).prod) v 1 ≠ 0) :
    cs.BruhatLE v (cs.demazureProd ω) := by
  simpa only [cs.demazureMul_one] using heckeMatrix_upperTriangular_bruhat cs s ω h

/-- Column `1` of a reduced-word product of left regular Hecke matrices is supported on the Bruhat
interval below `cs.wordProd ω`. -/
theorem heckeMatrix_reduced_apply_one_bruhatLE [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (s : R) {ω : List B} (hω : cs.IsReduced ω) {v : W}
    (h : ((ω.map (cs.heckeLeftMatrix s)).prod) v 1 ≠ 0) :
    cs.BruhatLE v (cs.wordProd ω) := by
  rw [← cs.demazureProd_eq_wordProd_of_isReduced hω]
  exact heckeMatrix_wordProd_apply_one_bruhatLE cs s ω h

/-- At a left descent `i` of `w`, every nonzero entry in column `w` of `cs.heckeLeftMatrix s i`
lies at or below `w` in the Bruhat order. -/
theorem heckeMatrix_single_upperTriangular_of_isLeftDescent
    (cs : CoxeterSystem M W) (s : R) (i : B) {v w : W}
    (hd : cs.IsLeftDescent w i) (h : cs.heckeLeftMatrix s i v w ≠ 0) :
    cs.BruhatLE v w := by
  rcases (heckeLeftMatrix_ne_zero_bruhatCover cs s i v w).mp h with ⟨rfl, -⟩ | ⟨rfl, -, -⟩
  · exact (cs.bruhatCovBy_simple_mul_of_isLeftDescent hd).bruhatLE
  · exact cs.bruhatLE_refl v

/-- At the `0`-Hecke specialization `s = 0`, the left regular Hecke matrix is diagonal and
supported precisely on left descents of `i`. -/
theorem heckeMatrix_zero_diagonal_bruhatLE (cs : CoxeterSystem M W) (i : B) {v w : W}
    (h : cs.heckeLeftMatrix (0 : R) i v w ≠ 0) :
    v = w ∧ cs.IsLeftDescent w i := by
  rcases (heckeLeftMatrix_ne_zero_bruhatCover cs (0 : R) i v w).mp h with
    ⟨-, h0⟩ | ⟨rfl, hcov, -⟩
  · exact absurd rfl h0
  · exact ⟨rfl, (bruhatCovBy_simple_mul_iff_isLeftDescent cs i v).mp hcov⟩

end MatrixTriangularity

end Triangularity

/-! ### Section 5: Specialization at `q = 1` (`c = 0`) -/

section SpecializationQOne

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

section SemiringQOne

variable {R : Type*} [CommSemiring R]

/-- At `c = 0` (`q = 1`), the left regular Hecke operator `cs.heckeLeftMul 0 i` reduces to left
group multiplication by `cs.simple i`. -/
theorem heckeLeftMul_qOne_eq_groupMul (cs : CoxeterSystem M W) (i : B) :
    cs.heckeLeftMul (0 : R) i = Finsupp.lmapDomain R R (cs.simple i * ·) := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  by_cases hd : cs.IsLeftDescent w i
  · simp [cs.heckeLeftMul_single_of_isLeftDescent hd]
  · simp [cs.heckeLeftMul_single_of_not_isLeftDescent hd]

/-- At `c = 0` (`q = 1`), the right regular Hecke operator `cs.heckeRightMul 0 i` reduces to right
group multiplication by `cs.simple i`. -/
theorem heckeRightMul_qOne_eq_groupMul (cs : CoxeterSystem M W) (i : B) :
    cs.heckeRightMul (0 : R) i = Finsupp.lmapDomain R R (· * cs.simple i) := by
  refine Finsupp.lhom_ext fun w r ↦ ?_
  by_cases hd : cs.IsRightDescent w i
  · simp [cs.heckeRightMul_single_of_isRightDescent hd]
  · simp [cs.heckeRightMul_single_of_not_isRightDescent hd]

private lemma prod_map_heckeLeftMul_qOne (cs : CoxeterSystem M W) (ω : List B) :
    (ω.map (cs.heckeLeftMul (0 : R))).prod = Finsupp.lmapDomain R R (cs.wordProd ω * ·) := by
  induction ω with
  | nil => exact Finsupp.lhom_ext fun w r ↦ by simp
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, ih, heckeLeftMul_qOne_eq_groupMul]
    exact Finsupp.lhom_ext fun w r ↦ by simp [cs.wordProd_cons, mul_assoc]

/-- At `c = 0` (`q = 1`), the left regular Hecke basis operator `heckeLeftOp cs 0 u` reduces to
left group multiplication by `u`. -/
theorem heckeLeftOp_qOne_eq_groupMul (cs : CoxeterSystem M W) (u : W) :
    heckeLeftOp cs (0 : R) u = Finsupp.lmapDomain R R (u * ·) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  rw [heckeLeftOp_wordProd cs 0 hω, prod_map_heckeLeftMul_qOne]

private lemma prod_map_heckeRightMul_qOne (cs : CoxeterSystem M W) (ω : List B) :
    (ω.reverse.map (cs.heckeRightMul (0 : R))).prod =
      Finsupp.lmapDomain R R (· * cs.wordProd ω) := by
  induction ω using List.reverseRecOn with
  | nil => exact Finsupp.lhom_ext fun w r ↦ by simp
  | append_singleton ω i ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, ih, heckeRightMul_qOne_eq_groupMul]
    exact Finsupp.lhom_ext fun w r ↦ by simp [cs.wordProd_append, cs.wordProd_singleton, mul_assoc]

/-- At `c = 0` (`q = 1`), the right regular Hecke basis operator `heckeRightOp cs 0 u` reduces to
right group multiplication by `u`. -/
theorem heckeRightOp_qOne_eq_groupMul (cs : CoxeterSystem M W) (u : W) :
    heckeRightOp cs (0 : R) u = Finsupp.lmapDomain R R (· * u) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced u
  rw [heckeRightOp_wordProd cs 0 hω, prod_map_heckeRightMul_qOne]

end SemiringQOne

section MatrixQOne

variable {R : Type*} [CommRing R]

/-- At `s = 1`, the left regular Hecke matrix is the permutation matrix of left multiplication by
`cs.simple i`. -/
theorem heckeLeftMatrix_qOne_apply [DecidableEq W]
    (cs : CoxeterSystem M W) (i : B) (v w : W) :
    cs.heckeLeftMatrix (1 : R) i v w = if v = cs.simple i * w then 1 else 0 := by
  classical
  simp only [cs.heckeLeftMatrix_apply, one_pow, sub_self, ite_self, add_zero]
  split_ifs <;> rfl

/-- At `s = 1`, the word product of left regular Hecke matrices is the permutation matrix of left
multiplication by `cs.wordProd ω`. -/
theorem heckeLeftMatrix_qOne_wordProd_apply [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (ω : List B) (v w : W) :
    ((ω.map (cs.heckeLeftMatrix (1 : R))).prod) v w =
      if v = cs.wordProd ω * w then 1 else 0 := by
  induction ω generalizing v with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, cs.wordProd_nil, one_mul]
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    have hsum :
        ∑ x : W, cs.heckeLeftMatrix (1 : R) i v x *
          ((ω.map (cs.heckeLeftMatrix (1 : R))).prod) x w =
        ∑ x : W, (if v = cs.simple i * x then (1 : R) else 0) *
          (if x = cs.wordProd ω * w then 1 else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [heckeLeftMatrix_qOne_apply, ih]
    rw [hsum, Finset.sum_eq_single (cs.wordProd ω * w)]
    · simp only [↓reduceIte, mul_one, cs.wordProd_cons, mul_assoc]
    · intro x _ hx
      simp only [hx, ↓reduceIte, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- At `s = 1`, the right regular Hecke matrix is the permutation matrix of right multiplication by
`cs.simple i`. -/
theorem heckeRightMatrix_qOne_apply [DecidableEq W]
    (cs : CoxeterSystem M W) (i : B) (v w : W) :
    cs.heckeRightMatrix (1 : R) i v w = if v = w * cs.simple i then 1 else 0 := by
  classical
  simp only [cs.heckeRightMatrix_apply, one_pow, sub_self, ite_self, add_zero]
  split_ifs <;> rfl

/-- At `s = 1`, the reversed word product of right regular Hecke matrices is the permutation matrix
of right multiplication by `cs.wordProd ω`. -/
theorem heckeRightMatrix_qOne_wordProd_apply [Fintype W] [DecidableEq W]
    (cs : CoxeterSystem M W) (ω : List B) (v w : W) :
    ((ω.reverse.map (cs.heckeRightMatrix (1 : R))).prod) v w =
      if v = w * cs.wordProd ω then 1 else 0 := by
  induction ω using List.reverseRecOn generalizing v with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, List.prod_nil, Matrix.one_apply,
      cs.wordProd_nil, mul_one]
  | append_singleton ω i ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      List.prod_cons, Matrix.mul_apply]
    have hsum :
        ∑ x : W, cs.heckeRightMatrix (1 : R) i v x *
          ((ω.reverse.map (cs.heckeRightMatrix (1 : R))).prod) x w =
        ∑ x : W, (if v = x * cs.simple i then (1 : R) else 0) *
          (if x = w * cs.wordProd ω then 1 else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [heckeRightMatrix_qOne_apply, ih]
    rw [hsum, Finset.sum_eq_single (w * cs.wordProd ω)]
    · simp only [↓reduceIte, mul_one, cs.wordProd_append, cs.wordProd_singleton, mul_assoc]
    · intro x _ hx
      simp only [hx, ↓reduceIte, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

end MatrixQOne

end SpecializationQOne

/-! ### Section 6: Non-degenerate joint witness on `S₃` -/

section Witness

private lemma length_s0_mul_s1_permThree :
    (TauCeti.permCoxeterSystem 3).length
      ((TauCeti.permCoxeterSystem 3).simple ⟨0, by decide⟩ *
        (TauCeti.permCoxeterSystem 3).simple ⟨1, by decide⟩) = 2 := by
  let cs := TauCeti.permCoxeterSystem 3
  let i0 : Fin (3 - 1) := ⟨0, by decide⟩
  let i1 : Fin (3 - 1) := ⟨1, by decide⟩
  have hnd : ¬ cs.IsRightDescent (cs.simple i0) i1 := by
    intro hd
    have h0 : cs.length (cs.simple i0 * cs.simple i1) = 0 := by
      have := cs.isRightDescent_iff.mp hd
      rw [cs.length_simple] at this
      omega
    have h1 := cs.length_eq_zero_iff.mp h0
    rw [mul_eq_one_iff_eq_inv, cs.inv_simple, TauCeti.permCoxeterSystem_simple,
      TauCeti.permCoxeterSystem_simple] at h1
    exact absurd (TauCeti.BraidGroup.transposition_injective h1) (by decide)
  rw [cs.not_isRightDescent_iff.mp hnd, cs.length_simple]

/-- Concrete non-degenerate joint witness on `S₃ = Equiv.Perm (Fin 3)`
(`TauCeti.permCoxeterSystem 3`) certifying:
1. the nontrivial Bruhat cover `s₁ ⋖ s₀ * s₁` (`s₁ ≠ s₀ * s₁`),
2. exact two-element support `{s₀ * s₁, s₁}` of `T_{s₀}(e_{s₀ * s₁})` at `c = 1 : ℤ` versus
   singleton supports `{s₁}` (on `e_{s₀ * s₁}`) and `{s₀ * s₁}` (on `e_{s₁}`) at `c = 0 : ℤ`,
3. the factored quadratic relation `(T_{s₀} - q)(T_{s₀} + q⁻¹) = 0` at `q = 2 : ℚˣ`, and
4. nonzero entry and Bruhat upper-triangularity for the reduced-word matrix product along `[0, 1]`
   at `s = 2 : ℤ`. -/
theorem witness_heckeOperatorBruhatCover_permThree :
    let cs := TauCeti.permCoxeterSystem 3
    let i0 : Fin (3 - 1) := ⟨0, by decide⟩
    let i1 : Fin (3 - 1) := ⟨1, by decide⟩
    let s0 := cs.simple i0
    let s1 := cs.simple i1
    let q : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    cs.BruhatCovBy s1 (s0 * s1) ∧
    s1 ≠ s0 * s1 ∧
    (cs.heckeLeftMul (1 : ℤ) i0 (Finsupp.single (s0 * s1) (1 : ℤ))).support = {s0 * s1, s1} ∧
    (cs.heckeLeftMul (0 : ℤ) i0 (Finsupp.single (s0 * s1) (1 : ℤ))).support = {s1} ∧
    (cs.heckeLeftMul (0 : ℤ) i0 (Finsupp.single s1 (1 : ℤ))).support = {s0 * s1} ∧
    (cs.heckeLeftMul ((q : ℚ) - (↑q⁻¹ : ℚ)) i0 - (q : ℚ) • 1) *
      (cs.heckeLeftMul ((q : ℚ) - (↑q⁻¹ : ℚ)) i0 + (↑q⁻¹ : ℚ) • 1) = 0 ∧
    ((([i0, i1].map (cs.heckeLeftMatrix (2 : ℤ))).prod) (s0 * s1) 1 ≠ 0) ∧
    (∀ v : Equiv.Perm (Fin 3),
      ((([i0, i1].map (cs.heckeLeftMatrix (2 : ℤ))).prod) v 1 ≠ 0) →
        cs.BruhatLE v (s0 * s1)) := by
  intro cs i0 i1 s0 s1 q
  have hlen : cs.length (s0 * s1) = 2 := length_s0_mul_s1_permThree
  have hd : cs.IsLeftDescent (s0 * s1) i0 := by
    rw [cs.isLeftDescent_iff, cs.simple_mul_simple_cancel_left, cs.length_simple, hlen]
  have hcov : cs.BruhatCovBy s1 (s0 * s1) := by
    simpa only [s0, s1, cs.simple_mul_simple_cancel_left] using
      cs.bruhatCovBy_simple_mul_of_isLeftDescent hd
  have hred : cs.IsReduced [i0, i1] := by
    rw [CoxeterSystem.IsReduced, cs.wordProd_cons, cs.wordProd_singleton]
    exact hlen
  have hnd1 : ¬ cs.IsLeftDescent 1 i1 := by
    rw [cs.isLeftDescent_iff, mul_one, cs.length_simple, cs.length_one]
    omega
  have hnd_s1 : ¬ cs.IsLeftDescent s1 i0 := by
    rw [cs.isLeftDescent_iff, cs.length_simple, hlen]
    omega
  have hcov_s0 : cs.BruhatCovBy (cs.simple i0 * (s0 * s1)) (s0 * s1) := by
    simpa only [s0, cs.simple_mul_simple_cancel_left] using hcov
  have hsupp1 :
      (cs.heckeLeftMul (1 : ℤ) i0 (Finsupp.single (s0 * s1) (1 : ℤ))).support = {s0 * s1, s1} := by
    rw [heckeLeftMul_support_bruhatCover]
    split_ifs with h
    · dsimp only [s0]; rw [cs.simple_mul_simple_cancel_left]
    · exact absurd ⟨hcov_s0, one_ne_zero⟩ h
  have hsupp0 :
      (cs.heckeLeftMul (0 : ℤ) i0 (Finsupp.single (s0 * s1) (1 : ℤ))).support = {s1} := by
    rw [heckeLeftMul_support_bruhatCover]
    split_ifs with h
    · exact absurd h.2 (not_not.mpr rfl)
    · dsimp only [s0]; rw [cs.simple_mul_simple_cancel_left]
  have hsupp0_s1 :
      (cs.heckeLeftMul (0 : ℤ) i0 (Finsupp.single s1 (1 : ℤ))).support = {s0 * s1} := by
    rw [heckeLeftMul_support_bruhatCover]
    split_ifs with h <;> [exact absurd h.2 (not_not.mpr rfl); rfl]
  have hmat_ne :
      ((([i0, i1].map (cs.heckeLeftMatrix (2 : ℤ))).prod) (s0 * s1) 1 ≠ 0) := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.mul_apply]
    have hsum :
        ∑ x : Equiv.Perm (Fin 3),
          cs.heckeLeftMatrix (2 : ℤ) i0 (s0 * s1) x * cs.heckeLeftMatrix (2 : ℤ) i1 x 1 =
        cs.heckeLeftMatrix (2 : ℤ) i0 (s0 * s1) s1 * cs.heckeLeftMatrix (2 : ℤ) i1 s1 1 := by
      refine Finset.sum_eq_single s1 ?_ (fun h ↦ absurd (Finset.mem_univ _) h)
      intro x _ hxs1
      have h0 : cs.heckeLeftMatrix (2 : ℤ) i1 x 1 = 0 := by
        rw [cs.heckeLeftMatrix_apply, mul_one]
        simp only [hnd1, and_false, ↓reduceIte, add_zero]
        split_ifs with h1 <;> [exact absurd h1 hxs1; rfl]
      rw [h0, mul_zero]
    rw [hsum, cs.heckeLeftMatrix_apply, cs.heckeLeftMatrix_apply]
    have hne_s0s1_s1 : s0 * s1 ≠ s1 := hcov.ne.symm
    have hne_s1_1 : s1 ≠ 1 := by
      intro h1
      have := congrArg cs.length h1
      rw [cs.length_simple, cs.length_one] at this
      exact Nat.one_ne_zero this
    simp only [s0, s1, mul_one, ↓reduceIte, hne_s0s1_s1, hnd_s1, hnd1, and_false, add_zero]
    norm_num
  refine ⟨hcov, hcov.ne, hsupp1, hsupp0, hsupp0_s1,
    heckeLeftMul_quadratic_relation cs q i0, hmat_ne, fun v hv ↦ ?_⟩
  have hle := heckeMatrix_reduced_apply_one_bruhatLE cs (2 : ℤ) hred hv
  rwa [cs.wordProd_cons, cs.wordProd_singleton] at hle

end Witness

end GroupTheory.CoxeterHeckeBruhatInterop
