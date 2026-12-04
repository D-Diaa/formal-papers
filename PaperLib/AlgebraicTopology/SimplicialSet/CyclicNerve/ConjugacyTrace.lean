module

public import PaperLib.AlgebraicTopology.SimplicialSet.CyclicNerve.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Basic

import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Ordered Holonomy, Conjugacy Classification, Character Traces, and Twisted Fixed Points

For a monoid `M` and degree `n ≥ 0`, multiplying the coordinates of `a : Fin (n + 1) → M` in
forward order defines the ordered holonomy `PaperLib.Monoid.cyclicHolonomy a = (List.ofFn a).prod`
and its conjugacy class projection `PaperLib.Monoid.cyclicConjHolonomy a : ConjClasses M`. This
module establishes:

1. **Ordered and conjugacy holonomy invariants**: invariance of `PaperLib.Monoid.cyclicHolonomy`
   under interior Hochschild faces `TauCeti.hochschildFace j.castSucc` and identity insertions
   `Fin.insertNth j 1`, full face and cyclic-rotation invariance on commutative monoids, conjugation
   transformation under `(finRotate (n + 1)).symm` and reversal on groups, full simplicial and
   cyclic invariance of `PaperLib.Monoid.cyclicConjHolonomy` on groups, and the canonical
   equivalence `PaperLib.Monoid.cyclicEdgeQuotEquivConjClasses` identifying the cyclic `1`-simplex
   quotient of `G` with `ConjClasses G`.
2. **Representation character trace functional**: for any representation
   `ρ : Representation k M V` on a finite free `k`-module `V`, the cyclic character trace
   `PaperLib.Representation.cyclicTrace` is invariant under all Hochschild faces, identity
   insertions, cyclic rotations, and unit conjugations, evaluates at `(1) : Fin 1 → M` to
   `Module.finrank k V`, and satisfies contragredient duality with `ρ.dual` under origin-anchored
   group inversion.
3. **Commuting cyclic-automorphism actions and twisted fixed-point formulas**: coordinatewise action
   `PaperLib.MulAut.tuplePerm` of `MulAut M` commutes with cyclic coordinate rotation and induces
   commuting `k`-linear permutation operators on `MonoidAlgebra k (Fin (n + 1) → M)` over any
   semiring `k`, evaluation at coordinate `0` gives an explicit bijection
   `PaperLib.MulAut.fixedPointsTwistedRotateEquiv`, cycle-index residue decomposition gives
   `PaperLib.MulAut.fixedPointsTwistedRotatePowEquiv` and the exact greatest-common-divisor
   fixed-point count `PaperLib.MulAut.card_fixedPoints_twisted_rotate_pow`, and on any group `G`
   twisted unit-holonomy elements are automatically `(n + 1)`-periodic, yielding
   `PaperLib.MulAut.fixedPointsUnitHolonomyEquiv`.

## Main definitions

* `PaperLib.Monoid.cyclicHolonomy`, `PaperLib.Monoid.cyclicConjHolonomy`: ordered product
  `a₀ a₁ ⋯ aₙ ∈ M` and its conjugacy class in `ConjClasses M`.
* `PaperLib.Monoid.cyclicEdgeQuotEquivConjClasses`: bijection between the cyclic `1`-simplex edge
  quotient of a group `G` and `ConjClasses G`.
* `PaperLib.Representation.cyclicTrace`: cyclic character trace functional.
* `PaperLib.MulAut.tuplePerm`: coordinatewise `MulAut M` permutation action on `Fin (n + 1) → M`.
* `PaperLib.MulAut.fixedPointsTwistedRotateEquiv`,
  `PaperLib.MulAut.fixedPointsTwistedRotatePowEquiv`,
  `PaperLib.MulAut.fixedPointsUnitHolonomyEquiv`: explicit bijections for `φ`-twisted rotation
  fixed points and the unit-holonomy fiber.

## Main results

* `PaperLib.Monoid.cyclicHolonomy_hochschildFace_castSucc`,
  `PaperLib.Monoid.cyclicHolonomy_insertNth_one`,
  `PaperLib.Monoid.cyclicHolonomy_comp_finRotate_symm`,
  `PaperLib.Monoid.cyclicHolonomy_hochschildFace`: interior face, degeneracy, and commutative
  monoid holonomy invariance.
* `PaperLib.Monoid.cyclicHolonomy_comp_finRotate_symm_group`,
  `PaperLib.Monoid.cyclicConjHolonomy_comp_finRotate_symm`,
  `PaperLib.Monoid.cyclicConjHolonomy_hochschildFace`,
  `PaperLib.Monoid.cyclicConjHolonomy_insertNth_one`,
  `PaperLib.Monoid.cyclicHolonomy_cons_inv_rev`: group rotation, conjugacy holonomy invariance,
  and origin-anchored reversal holonomy formula.
* `PaperLib.Monoid.exists_hochschildFace_eq_iff_isConj`: equivalence between the cyclic `1`-simplex
  edge relation on a group `G` and `IsConj`.
* `PaperLib.Representation.cyclicTrace_comp_finRotate_symm`,
  `PaperLib.Representation.cyclicTrace_hochschildFace`,
  `PaperLib.Representation.cyclicTrace_insertNth_one`,
  `PaperLib.Representation.cyclicTrace_conj_units`,
  `PaperLib.Representation.cyclicTrace_zero_const_one`,
  `PaperLib.Representation.cyclicTrace_cons_inv_rev`: full symmetry invariance, rank normalization,
  and contragredient duality of the cyclic character trace.
* `PaperLib.MulAut.commute_tuplePerm_finRotate`,
  `PaperLib.MulAut.commute_ofMulAction_tuplePerm_finRotate`,
  `PaperLib.MulAut.commute_ofMulAction_finRotate`,
  `PaperLib.MulAut.commute_ofMulAction_cyclicRotate`: commutation of linearized permutation
  representations on `MonoidAlgebra k (Fin (n + 1) → M)`.
* `PaperLib.MulAut.card_fixedPoints_twisted_rotate_pow`,
  `PaperLib.MulAut.pow_apply_eq_self_of_cyclicHolonomy_eq_one`: finite cardinality formula for
  `φ`-twisted rotation fixed points and automatic `(n + 1)`-periodicity of twisted unit-holonomy
  group elements.

## References

* D. Burghelea, *The cyclic homology of the group rings*, Comment. Math. Helv. 60 (1985), 354–365.
  DOI: 10.1007/bf02567420.
* J.-L. Loday, *Cyclic Homology*, Grundlehren der mathematischen Wissenschaften, vol. 301,
  Springer-Verlag, Berlin, 1992. DOI: 10.1007/978-3-662-21739-9.
* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics, vol. 42,
  Springer-Verlag, New York, 1977. DOI: 10.1007/978-1-4684-9458-7.
-/

public section

/-! ### Ordered holonomy and conjugacy holonomy -/

namespace PaperLib.Monoid

section GeneralMonoid

variable {M N F : Type*} [Monoid M] [Monoid N]

/-- The ordered holonomy `a₀ a₁ ⋯ aₙ ∈ M` of an `(n + 1)`-tuple `a : Fin (n + 1) → M` in the
cyclic nerve of a monoid `M`. -/
def cyclicHolonomy {n : ℕ} (a : Fin (n + 1) → M) : M := (List.ofFn a).prod

/-- The conjugacy holonomy `[a₀ a₁ ⋯ aₙ] ∈ ConjClasses M` of an `(n + 1)`-tuple
`a : Fin (n + 1) → M`. -/
def cyclicConjHolonomy {n : ℕ} (a : Fin (n + 1) → M) : ConjClasses M :=
  ConjClasses.mk (cyclicHolonomy a)

/-- Definitional equation for `Monoid.cyclicHolonomy a` as `(List.ofFn a).prod`. -/
theorem cyclicHolonomy_def {n : ℕ} (a : Fin (n + 1) → M) :
    cyclicHolonomy a = (List.ofFn a).prod := by rfl

/-- Definitional equation for `Monoid.cyclicConjHolonomy a` as `ConjClasses.mk (cyclicHolonomy a)`.
-/
theorem cyclicConjHolonomy_def {n : ℕ} (a : Fin (n + 1) → M) :
    cyclicConjHolonomy a = ConjClasses.mk (cyclicHolonomy a) := by rfl

/-- In degree `0`, `Monoid.cyclicHolonomy a` equals `a 0`. -/
@[simp, grind =]
theorem cyclicHolonomy_zero (a : Fin 1 → M) : cyclicHolonomy a = a 0 := by
  simp [cyclicHolonomy, List.ofFn_succ]

/-- In degree `0`, `Monoid.cyclicConjHolonomy a` equals `ConjClasses.mk (a 0)`. -/
@[simp, grind =]
theorem cyclicConjHolonomy_zero (a : Fin 1 → M) :
    cyclicConjHolonomy a = ConjClasses.mk (a 0) := by
  rw [cyclicConjHolonomy_def, cyclicHolonomy_zero]

/-- Prepending `x` to `a` multiplies `Monoid.cyclicHolonomy` on the left by `x`. -/
@[simp]
theorem cyclicHolonomy_cons {n : ℕ} (x : M) (a : Fin (n + 1) → M) :
    cyclicHolonomy (Fin.cons x a) = x * cyclicHolonomy a := by
  rw [cyclicHolonomy, List.ofFn_succ, List.prod_cons, Fin.cons_zero]; rfl

/-- Appending `x` to `a` multiplies `Monoid.cyclicHolonomy` on the right by `x`. -/
@[simp]
theorem cyclicHolonomy_snoc {n : ℕ} (a : Fin (n + 1) → M) (x : M) :
    cyclicHolonomy (Fin.snoc a x) = cyclicHolonomy a * x := by
  rw [cyclicHolonomy, List.ofFn_succ', List.prod_concat]
  have hlast : (Fin.snoc a x : Fin (n + 2) → M) (Fin.last (n + 1)) = x := by simp
  have hinit : (fun i : Fin (n + 1) ↦ (Fin.snoc a x : Fin (n + 2) → M) i.castSucc) = a := by
    funext i; simp
  rw [hlast, hinit, ← cyclicHolonomy]

/-- The ordered holonomy of the constant `1` tuple is `1`. -/
@[simp]
theorem cyclicHolonomy_const_one {n : ℕ} :
    cyclicHolonomy (fun _ : Fin (n + 1) ↦ (1 : M)) = 1 := by simp [cyclicHolonomy]

/-- The conjugacy holonomy of the constant `1` tuple is `1`. -/
@[simp]
theorem cyclicConjHolonomy_const_one {n : ℕ} :
    cyclicConjHolonomy (fun _ : Fin (n + 1) ↦ (1 : M)) = 1 := by
  rw [cyclicConjHolonomy_def, cyclicHolonomy_const_one, ConjClasses.one_eq_mk_one]

/-- Every monoid homomorphism commutes with `Monoid.cyclicHolonomy`. -/
theorem map_cyclicHolonomy [FunLike F M N] [MonoidHomClass F M N] (f : F) {n : ℕ}
    (a : Fin (n + 1) → M) : f (cyclicHolonomy a) = cyclicHolonomy (f ∘ a) := by
  rw [cyclicHolonomy, map_list_prod, List.map_ofFn, ← cyclicHolonomy]

/-- Conjugating every entry of `b : Fin (n + 1) → M` by a unit `u : Mˣ` conjugates
`Monoid.cyclicHolonomy b` by `u`. -/
theorem cyclicHolonomy_conj_units {n : ℕ} (u : Mˣ) (b : Fin (n + 1) → M) :
    cyclicHolonomy (fun k ↦ (u : M) * b k * ↑u⁻¹) = (u : M) * cyclicHolonomy b * ↑u⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcons : (fun k : Fin (n + 2) ↦ (u : M) * b k * ↑u⁻¹) =
        Fin.cons ((u : M) * b 0 * ↑u⁻¹) (fun k : Fin (n + 1) ↦ (u : M) * b k.succ * ↑u⁻¹) := by
      funext k; cases k using Fin.cases <;> rfl
    rw [hcons, cyclicHolonomy_cons, ih (fun k ↦ b k.succ)]
    conv_rhs => rw [← Fin.cons_self_tail b, cyclicHolonomy_cons]
    simp [Fin.tail_def, mul_assoc]

/-- Conjugating every coordinate of `b` by a unit `u : Mˣ` preserves `Monoid.cyclicConjHolonomy`. -/
@[simp]
theorem cyclicConjHolonomy_conj_units {n : ℕ} (u : Mˣ) (b : Fin (n + 1) → M) :
    cyclicConjHolonomy (fun k ↦ (u : M) * b k * ↑u⁻¹) = cyclicConjHolonomy b := by
  rw [cyclicConjHolonomy_def, cyclicConjHolonomy_def, cyclicHolonomy_conj_units,
    ConjClasses.mk_eq_mk_iff_isConj]
  exact ⟨u⁻¹, by simp [SemiconjBy, mul_assoc]⟩

/-- Contracting adjacent entries at `j.castSucc` preserves `Monoid.cyclicHolonomy` in any
monoid `M`. -/
@[simp]
theorem cyclicHolonomy_contractNth_castSucc {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 2) → M) :
    cyclicHolonomy (Fin.contractNth j.castSucc (· * ·) a) = cyclicHolonomy a := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [Fin.castSucc_zero, cyclicHolonomy_zero, Fin.contractNth_apply_of_eq _ _ _ _ rfl,
      Fin.castSucc_zero, Fin.succ_zero_eq_one]
    conv_rhs => rw [← Fin.cons_self_tail a, cyclicHolonomy_cons]
    simp [Fin.tail]
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      rw [← Fin.cons_self_tail a, Fin.castSucc_zero, Fin.contractNth_zero_cons,
        cyclicHolonomy_cons, cyclicHolonomy_cons]
      conv_rhs => rw [← Fin.cons_self_tail (Fin.tail a), cyclicHolonomy_cons]
      rw [mul_assoc]
    | succ j =>
      rw [← Fin.cons_self_tail a, Fin.castSucc_succ, Fin.contractNth_succ_cons,
        cyclicHolonomy_cons, cyclicHolonomy_cons, ih j (Fin.tail a)]

/-- All interior Hochschild faces `dᵢ` (`0 ≤ i ≤ n`) preserve `Monoid.cyclicHolonomy` in any
monoid `M`. -/
theorem cyclicHolonomy_hochschildFace_castSucc {n : ℕ} (j : Fin (n + 1)) (a : Fin (n + 2) → M) :
    cyclicHolonomy (TauCeti.hochschildFace j.castSucc a) = cyclicHolonomy a := by
  rw [TauCeti.hochschildFace_castSucc, cyclicHolonomy_contractNth_castSucc]

/-- Inserting `1 : M` at any coordinate `j : Fin (n + 2)` (covering both simplicial degeneracies
`j = i.succ` and the extra initial degeneracy `j = 0`) preserves `Monoid.cyclicHolonomy`. -/
@[simp]
theorem cyclicHolonomy_insertNth_one {n : ℕ} (j : Fin (n + 2)) (b : Fin (n + 1) → M) :
    cyclicHolonomy (Fin.insertNth j 1 b) = cyclicHolonomy b := by
  induction n with
  | zero =>
    cases j using Fin.lastCases with
    | last => rw [Fin.insertNth_last', cyclicHolonomy_snoc, mul_one]
    | cast j =>
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      rw [Fin.castSucc_zero, Fin.insertNth_zero', cyclicHolonomy_cons, one_mul]
  | succ n ih =>
    cases j using Fin.cases with
    | zero => rw [Fin.insertNth_zero', cyclicHolonomy_cons, one_mul]
    | succ j =>
      rw [← Fin.cons_self_tail b, Fin.insertNth_succ_cons, cyclicHolonomy_cons,
        cyclicHolonomy_cons, ih j (Fin.tail b)]

/-- Inserting `1 : M` at any coordinate `j : Fin (n + 2)` preserves `Monoid.cyclicConjHolonomy`. -/
@[simp]
theorem cyclicConjHolonomy_insertNth_one {n : ℕ} (j : Fin (n + 2)) (b : Fin (n + 1) → M) :
    cyclicConjHolonomy (Fin.insertNth j 1 b) = cyclicConjHolonomy b := by
  rw [cyclicConjHolonomy_def, cyclicHolonomy_insertNth_one, ← cyclicConjHolonomy_def]

private theorem comp_finRotate_symm_eq_cons_init {α : Type*} {n : ℕ} (b : Fin (n + 2) → α) :
    b ∘ (finRotate (n + 2)).symm = Fin.cons (b (Fin.last (n + 1))) (Fin.init b) := by
  funext k
  cases k using Fin.cases with
  | zero => rw [Function.comp_apply, Fin.finRotate_symm_zero, Fin.cons_zero]
  | succ k => rw [Function.comp_apply, Fin.finRotate_symm_succ, Fin.cons_succ, Fin.init_def]

/-- Rotating `b : Fin (n + 2) → M` forward by one step moves `b (Fin.last (n + 1))` to the left of
`Monoid.cyclicHolonomy (Fin.init b)`. -/
theorem cyclicHolonomy_comp_finRotate_symm_eq_last_mul_init {n : ℕ} (b : Fin (n + 2) → M) :
    cyclicHolonomy (b ∘ (finRotate (n + 2)).symm) =
      b (Fin.last (n + 1)) * cyclicHolonomy (Fin.init b) := by
  rw [comp_finRotate_symm_eq_cons_init, cyclicHolonomy_cons]

/-- Splitting off the final coordinate expresses `Monoid.cyclicHolonomy b` as
`Monoid.cyclicHolonomy (Fin.init b) * b (Fin.last (n + 1))`. -/
theorem cyclicHolonomy_eq_init_mul_last {n : ℕ} (b : Fin (n + 2) → M) :
    cyclicHolonomy b = cyclicHolonomy (Fin.init b) * b (Fin.last (n + 1)) := by
  conv_lhs => rw [← Fin.snoc_init_self b]
  exact cyclicHolonomy_snoc (Fin.init b) (b (Fin.last (n + 1)))

end GeneralMonoid

section CommMonoid

variable {M : Type*} [CommMonoid M]

/-- In a commutative monoid `M`, `Monoid.cyclicHolonomy` is invariant under Connes' cyclic rotation
`(· ∘ (finRotate (n + 1)).symm)`. -/
theorem cyclicHolonomy_comp_finRotate_symm {n : ℕ} (b : Fin (n + 1) → M) :
    cyclicHolonomy (b ∘ (finRotate (n + 1)).symm) = cyclicHolonomy b := by
  cases n with
  | zero => simp [finRotate_one]
  | succ n =>
    rw [cyclicHolonomy_comp_finRotate_symm_eq_last_mul_init, cyclicHolonomy_eq_init_mul_last,
      mul_comm]

/-- In a commutative monoid `M`, `Monoid.cyclicHolonomy` is invariant under every Hochschild face
`TauCeti.hochschildFace i` (`0 ≤ i ≤ n + 1`), including `i = Fin.last (n + 1)`. -/
theorem cyclicHolonomy_hochschildFace {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 2) → M) :
    cyclicHolonomy (TauCeti.hochschildFace i a) = cyclicHolonomy a := by
  induction i using Fin.lastCases with
  | last =>
    rw [← TauCeti.hochschildFace_zero_comp_finRotate_symm, ← Fin.castSucc_zero,
      cyclicHolonomy_hochschildFace_castSucc, cyclicHolonomy_comp_finRotate_symm]
  | cast j => exact cyclicHolonomy_hochschildFace_castSucc j a

end CommMonoid

section Group

variable {G : Type*} [Group G]

/-- In a group `G`, rotating `b : Fin (n + 1) → G` by `(finRotate (n + 1)).symm` conjugates
`Monoid.cyclicHolonomy b` by `b (Fin.last n)`. -/
theorem cyclicHolonomy_comp_finRotate_symm_group {n : ℕ} (b : Fin (n + 1) → G) :
    cyclicHolonomy (b ∘ (finRotate (n + 1)).symm) =
      b (Fin.last n) * cyclicHolonomy b * (b (Fin.last n))⁻¹ := by
  cases n with
  | zero => simp [finRotate_one]
  | succ n =>
    rw [cyclicHolonomy_comp_finRotate_symm_eq_last_mul_init, cyclicHolonomy_eq_init_mul_last]
    simp [mul_assoc]

/-- On any group `G`, `Monoid.cyclicConjHolonomy` is invariant under Connes' cyclic rotation. -/
@[simp]
theorem cyclicConjHolonomy_comp_finRotate_symm {n : ℕ} (b : Fin (n + 1) → G) :
    cyclicConjHolonomy (b ∘ (finRotate (n + 1)).symm) = cyclicConjHolonomy b := by
  rw [cyclicConjHolonomy_def, cyclicConjHolonomy_def, cyclicHolonomy_comp_finRotate_symm_group,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  exact ⟨(b (Fin.last n))⁻¹, by simp [mul_assoc]⟩

/-- On any group `G`, `Monoid.cyclicConjHolonomy` is invariant under all Hochschild faces
`TauCeti.hochschildFace i` (`0 ≤ i ≤ n + 1`). -/
@[simp]
theorem cyclicConjHolonomy_hochschildFace {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 2) → G) :
    cyclicConjHolonomy (TauCeti.hochschildFace i a) = cyclicConjHolonomy a := by
  induction i using Fin.lastCases with
  | last =>
    rw [← TauCeti.hochschildFace_zero_comp_finRotate_symm, ← Fin.castSucc_zero,
      cyclicConjHolonomy_def, cyclicHolonomy_hochschildFace_castSucc, ← cyclicConjHolonomy_def,
      cyclicConjHolonomy_comp_finRotate_symm]
  | cast j =>
    rw [cyclicConjHolonomy_def, cyclicHolonomy_hochschildFace_castSucc, ← cyclicConjHolonomy_def]

/-- Two elements `x, y : G` of a group are connected by a `1`-simplex `e : Fin 2 → G` with
`d₀(e) = (x)` and `d₁(e) = (y)` if and only if `IsConj x y`. -/
theorem exists_hochschildFace_eq_iff_isConj {x y : G} :
    (∃ e : Fin 2 → G, TauCeti.hochschildFace 0 e 0 = x ∧ TauCeti.hochschildFace 1 e 0 = y) ↔
      IsConj x y := by
  have hface0 (e : Fin 2 → G) : TauCeti.hochschildFace 0 e 0 = e 0 * e 1 := by
    rw [← Fin.castSucc_zero, TauCeti.hochschildFace_castSucc]; rfl
  have hface1 (e : Fin 2 → G) : TauCeti.hochschildFace 1 e 0 = e 1 * e 0 := by
    change TauCeti.hochschildFace (Fin.last 1) e 0 = e 1 * e 0
    rw [TauCeti.hochschildFace_last]; rfl
  constructor
  · rintro ⟨e, rfl, rfl⟩
    rw [hface0, hface1, isConj_iff]
    exact ⟨e 1, by simp [mul_assoc]⟩
  · rw [isConj_iff]
    rintro ⟨u, rfl⟩
    exact ⟨![x * u⁻¹, u], by rw [hface0]; simp [mul_assoc], by rw [hface1]; simp [mul_assoc]⟩

variable (G) in
/-- Canonical bijection between the quotient of a group `G` by the cyclic `1`-simplex edge relation
`d₀(e) 0 = x ∧ d₁(e) 0 = y` and the set of conjugacy classes `ConjClasses G`. -/
def cyclicEdgeQuotEquivConjClasses :
    Quot (fun x y : G ↦ ∃ e : Fin 2 → G,
      TauCeti.hochschildFace 0 e 0 = x ∧ TauCeti.hochschildFace 1 e 0 = y) ≃
      ConjClasses G where
  toFun := Quot.lift ConjClasses.mk fun _ _ h ↦
    ConjClasses.mk_eq_mk_iff_isConj.mpr (exists_hochschildFace_eq_iff_isConj.mp h)
  invFun := Quotient.lift
    (Quot.mk (fun x y : G ↦ ∃ e : Fin 2 → G,
      TauCeti.hochschildFace 0 e 0 = x ∧ TauCeti.hochschildFace 1 e 0 = y))
    fun _ _ h ↦ Quot.sound (exists_hochschildFace_eq_iff_isConj.mpr h)
  left_inv q := Quot.inductionOn q fun _ ↦ rfl
  right_inv c := Quotient.inductionOn c fun _ ↦ rfl

/-- `Monoid.cyclicEdgeQuotEquivConjClasses G` sends `Quot.mk _ x` to `ConjClasses.mk x`. -/
@[simp]
theorem cyclicEdgeQuotEquivConjClasses_mk (x : G) :
    cyclicEdgeQuotEquivConjClasses G (Quot.mk _ x) = ConjClasses.mk x := by rfl

/-- `(Monoid.cyclicEdgeQuotEquivConjClasses G).symm` sends `ConjClasses.mk x` to `Quot.mk _ x`. -/
@[simp]
theorem cyclicEdgeQuotEquivConjClasses_symm_mk (x : G) :
    (cyclicEdgeQuotEquivConjClasses G).symm (ConjClasses.mk x) = Quot.mk _ x := by rfl

private theorem prod_ofFn_inv_rev {n : ℕ} (c : Fin n → G) :
    (List.ofFn fun k : Fin n ↦ (c k.rev)⁻¹).prod = (List.ofFn c).prod⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.prod_concat, Fin.rev_last]
    have hinit : (fun i : Fin n ↦ (c i.castSucc.rev)⁻¹) = fun i : Fin n ↦ (Fin.tail c i.rev)⁻¹ :=
      funext fun i ↦ by rw [Fin.rev_castSucc, Fin.tail]
    rw [hinit, ih (Fin.tail c)]
    conv_rhs => rw [← Fin.cons_self_tail c, List.ofFn_succ, List.prod_cons, Fin.cons_zero]
    have htail : (fun i : Fin n ↦ Fin.cons (c 0) (Fin.tail c) i.succ) = Fin.tail c :=
      funext (Fin.cons_succ _ _)
    rw [htail, mul_inv_rev]

/-- Origin-anchored group reversal `(b₀, b₁, …, bₙ) ↦ (b₀⁻¹, bₙ⁻¹, …, b₁⁻¹)` sends the ordered
holonomy `μₙ(b)` to `(b 0)⁻¹ * (μₙ(b))⁻¹ * b 0`. -/
theorem cyclicHolonomy_cons_inv_rev {n : ℕ} (b : Fin (n + 1) → G) :
    cyclicHolonomy (Fin.cons (b 0)⁻¹ (fun k : Fin n ↦ (b k.rev.succ)⁻¹)) =
      (b 0)⁻¹ * (cyclicHolonomy b)⁻¹ * b 0 := by
  cases n with
  | zero =>
    have hb : Fin.cons (b 0)⁻¹ (fun k : Fin 0 ↦ (b k.rev.succ)⁻¹) = fun _ ↦ (b 0)⁻¹ :=
      funext fun k ↦ by obtain rfl : k = 0 := Fin.fin_one_eq_zero k; rfl
    rw [hb, cyclicHolonomy_zero, cyclicHolonomy_zero]
    simp [mul_assoc]
  | succ n =>
    rw [cyclicHolonomy_cons, cyclicHolonomy, prod_ofFn_inv_rev (fun k : Fin (n + 1) ↦ b k.succ)]
    conv_rhs => rw [← Fin.cons_self_tail b, cyclicHolonomy_cons]
    rw [Fin.tail_def, cyclicHolonomy, mul_inv_rev]
    simp [mul_assoc]

end Group

/-- Non-vacuity witness on the non-abelian symmetric group `Equiv.Perm (Fin 3)`:
for the transpositions `σ = (0 1)` and `τ = (1 2)`, the rotated pair `(τ, σ)` has strictly
different ordered holonomy from `(σ, τ)` yet the same conjugacy holonomy, whereas `(σ, 1)` and
`(1, 1)` lie in distinct conjugacy holonomy classes. -/
theorem exists_cyclicConjHolonomy_eq_and_ne_perm_fin_three :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    cyclicHolonomy (![σ, τ] ∘ (finRotate 2).symm) ≠ cyclicHolonomy ![σ, τ] ∧
      cyclicConjHolonomy (![σ, τ] ∘ (finRotate 2).symm) = cyclicConjHolonomy ![σ, τ] ∧
      cyclicConjHolonomy ![σ, 1] ≠ cyclicConjHolonomy ![1, 1] := by
  intro σ τ
  have hhol1 : cyclicHolonomy ![σ, τ] = σ * τ := by simp [cyclicHolonomy, List.ofFn_succ]
  have hhol2 : cyclicHolonomy (![σ, τ] ∘ (finRotate 2).symm) = τ * σ := by
    simp [cyclicHolonomy, List.ofFn_succ]
  refine ⟨?_, cyclicConjHolonomy_comp_finRotate_symm ![σ, τ], ?_⟩
  · rw [hhol2, hhol1]
    intro h
    have h0 := Equiv.Perm.ext_iff.mp h 0
    revert h0; decide
  · rw [cyclicConjHolonomy, cyclicConjHolonomy]
    have h1 : cyclicHolonomy ![σ, (1 : Equiv.Perm (Fin 3))] = σ := by
      simp [cyclicHolonomy, List.ofFn_succ]
    have h2 : cyclicHolonomy ![(1 : Equiv.Perm (Fin 3)), 1] = 1 := by
      simp [cyclicHolonomy, List.ofFn_succ]
    rw [h1, h2, ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
    intro hσ
    have h0 := Equiv.Perm.ext_iff.mp hσ 0
    revert h0; decide

end PaperLib.Monoid

/-! ### Representation character trace functional -/

namespace PaperLib.Representation

/-- The degree-`n` cyclic character functional `χ_{ρ, n}(a) = tr_k(ρ(a₀ a₁ ⋯ aₙ))` associated to
a `k`-linear representation `ρ : Representation k M V` on a `k`-module `V`. -/
noncomputable def cyclicTrace {k M V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Monoid M] (ρ : Representation k M V) (n : ℕ) (a : Fin (n + 1) → M) : k :=
  LinearMap.trace k V (ρ (Monoid.cyclicHolonomy a))

/-- Definitional formula for `PaperLib.Representation.cyclicTrace` via `LinearMap.trace` and
`PaperLib.Monoid.cyclicHolonomy`. -/
theorem cyclicTrace_def {k M V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Monoid M] (ρ : Representation k M V) (n : ℕ) (a : Fin (n + 1) → M) :
    cyclicTrace ρ n a = LinearMap.trace k V (ρ (Monoid.cyclicHolonomy a)) := by rfl

/-- In degree `0`, `cyclicTrace ρ 0 a` evaluates to `LinearMap.trace k V (ρ (a 0))`. -/
@[simp, grind =]
theorem cyclicTrace_zero {k M V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Monoid M] (ρ : Representation k M V) (a : Fin 1 → M) :
    cyclicTrace ρ 0 a = LinearMap.trace k V (ρ (a 0)) := by simp [cyclicTrace_def]

/-- `PaperLib.Representation.cyclicTrace` is invariant under Connes' cyclic rotation on any monoid
`M`. -/
@[simp]
theorem cyclicTrace_comp_finRotate_symm {k M V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Monoid M] (ρ : Representation k M V) (n : ℕ) (b : Fin (n + 1) → M) :
    cyclicTrace ρ n (b ∘ (finRotate (n + 1)).symm) = cyclicTrace ρ n b := by
  cases n with
  | zero => simp [finRotate_one]
  | succ n =>
    rw [cyclicTrace_def, cyclicTrace_def,
      Monoid.cyclicHolonomy_comp_finRotate_symm_eq_last_mul_init,
      Monoid.cyclicHolonomy_eq_init_mul_last, ρ.map_mul, ρ.map_mul, LinearMap.trace_mul_comm]

/-- `PaperLib.Representation.cyclicTrace` is invariant under all Hochschild faces
`TauCeti.hochschildFace i` (`0 ≤ i ≤ n + 1`) on any monoid `M`. -/
@[simp]
theorem cyclicTrace_hochschildFace {k M V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Monoid M] (ρ : Representation k M V) (n : ℕ) (i : Fin (n + 2)) (a : Fin (n + 2) → M) :
    cyclicTrace ρ n (TauCeti.hochschildFace i a) = cyclicTrace ρ (n + 1) a := by
  induction i using Fin.lastCases with
  | last =>
    rw [← TauCeti.hochschildFace_zero_comp_finRotate_symm, ← Fin.castSucc_zero,
      cyclicTrace_def, Monoid.cyclicHolonomy_hochschildFace_castSucc, ← cyclicTrace_def,
      cyclicTrace_comp_finRotate_symm]
  | cast j =>
    rw [cyclicTrace_def, Monoid.cyclicHolonomy_hochschildFace_castSucc, ← cyclicTrace_def]

/-- `PaperLib.Representation.cyclicTrace` is invariant under inserting `1 : M` at any coordinate
`j : Fin (n + 2)`. -/
@[simp]
theorem cyclicTrace_insertNth_one {k M V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Monoid M] (ρ : Representation k M V) (n : ℕ) (j : Fin (n + 2)) (b : Fin (n + 1) → M) :
    cyclicTrace ρ (n + 1) (Fin.insertNth j 1 b) = cyclicTrace ρ n b := by
  rw [cyclicTrace_def, Monoid.cyclicHolonomy_insertNth_one, ← cyclicTrace_def]

/-- `PaperLib.Representation.cyclicTrace` is invariant under entrywise conjugation by any unit
`u : Mˣ`. -/
theorem cyclicTrace_conj_units {k M V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Monoid M] (ρ : Representation k M V) (n : ℕ) (u : Mˣ) (b : Fin (n + 1) → M) :
    cyclicTrace ρ n (fun m ↦ (u : M) * b m * ↑u⁻¹) = cyclicTrace ρ n b := by
  rw [cyclicTrace_def, Monoid.cyclicHolonomy_conj_units, ρ.map_mul, ρ.map_mul,
    LinearMap.trace_mul_comm, ← mul_assoc, ← ρ.map_mul, Units.inv_mul, ρ.map_one, one_mul,
    ← cyclicTrace_def]

/-- On a finite free `k`-module `V`, `PaperLib.Representation.cyclicTrace` at `(1) : Fin 1 → M`
evaluates to the module rank `(Module.finrank k V : k)`. -/
theorem cyclicTrace_zero_const_one {k M V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] [Monoid M] (ρ : Representation k M V) :
    cyclicTrace ρ 0 (fun _ ↦ 1) = (Module.finrank k V : k) := by
  rw [cyclicTrace_zero, ρ.map_one, LinearMap.trace_one]

/-- Contragredient duality: for a group representation `ρ : Representation k G V` on a finite free
`k`-module `V`, pulling back `cyclicTrace ρ n` along origin-anchored inversion
`(b₀, b₁, …, bₙ) ↦ (b₀⁻¹, bₙ⁻¹, …, b₁⁻¹)` equals `cyclicTrace ρ.dual n`. -/
theorem cyclicTrace_cons_inv_rev {k G V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [Module.Free k V] [Module.Finite k V] [Group G]
    (ρ : Representation k G V) (n : ℕ) (b : Fin (n + 1) → G) :
    cyclicTrace ρ n (Fin.cons (b 0)⁻¹ (fun m : Fin n ↦ (b m.rev.succ)⁻¹)) =
      cyclicTrace ρ.dual n b := by
  rw [cyclicTrace_def, Monoid.cyclicHolonomy_cons_inv_rev, ρ.map_mul, ρ.map_mul,
    LinearMap.trace_mul_comm, ← mul_assoc, ← ρ.map_mul, mul_inv_cancel, ρ.map_one, one_mul,
    cyclicTrace_def, Representation.dual_apply, LinearMap.trace_transpose']

end PaperLib.Representation

/-! ### Commuting cyclic-automorphism actions and twisted fixed-point formulas -/

namespace PaperLib.MulAut

section PermActions

/-- Coordinatewise action of `MulAut M` as a group homomorphism into permutations of
`Fin (n + 1) → M`, sending `φ` to `a ↦ φ ∘ a`. -/
def tuplePerm (M : Type*) [Mul M] (n : ℕ) : MulAut M →* Equiv.Perm (Fin (n + 1) → M) where
  toFun φ := Equiv.arrowCongr (Equiv.refl (Fin (n + 1))) φ.toEquiv
  map_one' := by ext a k; rfl
  map_mul' φ ψ := by ext a k; rfl

/-- Definitional equation for `MulAut.tuplePerm M n φ` via `Equiv.arrowCongr`. -/
theorem tuplePerm_def {M : Type*} [Mul M] {n : ℕ} (φ : MulAut M) :
    tuplePerm M n φ = Equiv.arrowCongr (Equiv.refl (Fin (n + 1))) φ.toEquiv := by rfl

/-- `MulAut.tuplePerm M n φ` acts on `a` by postcomposition `φ ∘ a`. -/
@[simp, grind =]
theorem tuplePerm_apply {M : Type*} [Mul M] {n : ℕ} (φ : MulAut M) (a : Fin (n + 1) → M) :
    tuplePerm M n φ a = φ ∘ a := by rfl

/-- `(MulAut.tuplePerm M n φ).symm` acts on `a` by postcomposition `φ.symm ∘ a`. -/
@[simp, grind =]
theorem tuplePerm_symm_apply {M : Type*} [Mul M] {n : ℕ} (φ : MulAut M) (a : Fin (n + 1) → M) :
    (tuplePerm M n φ).symm a = φ.symm ∘ a := by rfl

/-- Coordinatewise application of `φ : MulAut M` commutes with Connes' cyclic rotation
`Monoid.cyclicRotation M n`. -/
theorem commute_tuplePerm_finRotate {M : Type*} [Mul M] (n : ℕ) (φ : MulAut M) :
    Commute (tuplePerm M n φ) (Monoid.cyclicRotation M n) := by
  ext a k
  simp [Monoid.cyclicRotation_apply]

/-- Coordinatewise action of `φ : MulAut M` commutes with every element of the `C_{n+1}` rotation
action `Monoid.cyclicRotationHom M n`. -/
theorem commute_tuplePerm_cyclicRotationHom {M : Type*} [Mul M] (n : ℕ) (φ : MulAut M)
    (g : Multiplicative (ZMod (n + 1))) :
    Commute (tuplePerm M n φ) (Monoid.cyclicRotationHom M n g) := by
  obtain ⟨r, rfl⟩ : ∃ r : ZMod (n + 1), Multiplicative.ofAdd r = g := ⟨g.toAdd, rfl⟩
  ext a k
  simp [Monoid.cyclicRotationHom_ofAdd_apply, Monoid.cyclicRotation_pow_apply]

/-- Over any semiring `k`, the `k`-linear permutation operator of `MulAut.tuplePerm M n φ` on
`MonoidAlgebra k (Fin (n + 1) → M)` commutes with the `k`-linear permutation operator of cyclic
rotation. -/
theorem commute_ofMulAction_tuplePerm_finRotate {k M : Type*} [Semiring k] [Mul M] (n : ℕ)
    (φ : MulAut M) :
    Commute
      (Representation.ofMulAction k (Equiv.Perm (Fin (n + 1) → M)) (Fin (n + 1) → M)
        (tuplePerm M n φ))
      (Representation.ofMulAction k (Equiv.Perm (Fin (n + 1) → M)) (Fin (n + 1) → M)
        (Monoid.cyclicRotation M n)) :=
  (commute_tuplePerm_finRotate n φ).map _

/-- On any monoid `M`, the permutation representation of `MulAut M` on
`MonoidAlgebra k (Fin (n + 1) → M)` agrees with restricting `Equiv.Perm` along
`MulAut.tuplePerm`. -/
theorem ofMulAction_tuplePerm_eq {k M : Type*} [Semiring k] [Monoid M] (n : ℕ) (φ : MulAut M) :
    Representation.ofMulAction k (Equiv.Perm (Fin (n + 1) → M)) (Fin (n + 1) → M)
      (tuplePerm M n φ) =
      Representation.ofMulAction k (MulAut M) (Fin (n + 1) → M) φ := by
  refine MonoidAlgebra.lhom_ext' fun a ↦ LinearMap.ext_ring ?_
  have hsmul : (tuplePerm M n φ) • a = φ • a := funext fun _ ↦ rfl
  rw [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Representation.ofMulAction_single,
    LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Representation.ofMulAction_single, hsmul]

/-- Over any semiring `k` and monoid `M`, the `k`-linear permutation operator of `φ : MulAut M` on
`MonoidAlgebra k (Fin (n + 1) → M)` commutes with the `k`-linear permutation operator of cyclic
rotation. -/
theorem commute_ofMulAction_finRotate {k M : Type*} [Semiring k] [Monoid M] (n : ℕ)
    (φ : MulAut M) :
    Commute
      (Representation.ofMulAction k (MulAut M) (Fin (n + 1) → M) φ)
      (Representation.ofMulAction k (Equiv.Perm (Fin (n + 1) → M)) (Fin (n + 1) → M)
        (Monoid.cyclicRotation M n)) := by
  rw [← ofMulAction_tuplePerm_eq]
  exact commute_ofMulAction_tuplePerm_finRotate n φ

/-- Equipping `Fin (n + 1) → M` with the `MulAut M` and `C_{n+1}` actions via `MulAction.compHom`,
their `k`-linear permutation representations on `MonoidAlgebra k (Fin (n + 1) → M)` commute over
every semiring `k` (`TauCeti.commute_ofMulAction`). -/
theorem commute_ofMulAction_cyclicRotate {k M : Type*} [Semiring k] [Mul M] (n : ℕ)
    (φ : MulAut M) (g : Multiplicative (ZMod (n + 1))) :
    @Commute (MonoidAlgebra k (Fin (n + 1) → M) →ₗ[k] MonoidAlgebra k (Fin (n + 1) → M)) _
      (@Representation.ofMulAction k _ (MulAut M) _ (Fin (n + 1) → M)
        (MulAction.compHom (Fin (n + 1) → M) (tuplePerm M n)) φ)
      (@Representation.ofMulAction k _ (Multiplicative (ZMod (n + 1))) _ (Fin (n + 1) → M)
        (MulAction.compHom (Fin (n + 1) → M) (Monoid.cyclicRotationHom M n)) g) := by
  let _ : MulAction (MulAut M) (Fin (n + 1) → M) :=
    MulAction.compHom (Fin (n + 1) → M) (tuplePerm M n)
  let _ : MulAction (Multiplicative (ZMod (n + 1))) (Fin (n + 1) → M) :=
    MulAction.compHom (Fin (n + 1) → M) (Monoid.cyclicRotationHom M n)
  have _ : SMulCommClass (MulAut M) (Multiplicative (ZMod (n + 1))) (Fin (n + 1) → M) :=
    ⟨fun ψ h a ↦ congrFun (congrArg DFunLike.coe
      (commute_tuplePerm_cyclicRotationHom n ψ h).eq) a⟩
  exact TauCeti.commute_ofMulAction φ g

end PermActions

section TwistedFixedPoints

private def cycleStep {n : ℕ} (r : ℕ) (k : Fin (n + 1)) :
    Fin ((n + 1) / Nat.gcd r (n + 1)) :=
  let d := Nat.gcd r (n + 1)
  let q := (n + 1) / d
  let u : ZMod q :=
    ((k.val / d : ℕ) : ZMod q) *
      (ZMod.unitOfCoprime (r / d)
        (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))))⁻¹
  ⟨u.val, by
    have : NeZero q := ⟨Nat.ne_of_gt (Nat.div_gcd_pos_of_pos_right r (Nat.succ_pos n))⟩
    exact u.val_lt⟩

private theorem div_gcd_mul_eq {n r : ℕ} :
    ((n + 1) / Nat.gcd r (n + 1)) * r = (n + 1) * (r / Nat.gcd r (n + 1)) := by
  have hqd := Nat.div_mul_cancel (Nat.gcd_dvd_right r (n + 1))
  have hrd := Nat.mul_div_cancel' (Nat.gcd_dvd_left r (n + 1))
  calc
    ((n + 1) / Nat.gcd r (n + 1)) * r
        = ((n + 1) / Nat.gcd r (n + 1)) * (Nat.gcd r (n + 1) * (r / Nat.gcd r (n + 1))) := by
          rw [hrd]
    _ = (((n + 1) / Nat.gcd r (n + 1)) * Nat.gcd r (n + 1)) * (r / Nat.gcd r (n + 1)) :=
          (mul_assoc _ _ _).symm
    _ = (n + 1) * (r / Nat.gcd r (n + 1)) := by rw [hqd]

private theorem cycleStep_spec {n : ℕ} (r : ℕ) (k : Fin (n + 1)) :
    (k.val % Nat.gcd r (n + 1) + (cycleStep r k).val * r) % (n + 1) = k.val := by
  set d := Nat.gcd r (n + 1)
  set q := (n + 1) / d
  have hqd : q * d = n + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right r (n + 1))
  have hrd : (r / d) * d = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r (n + 1))
  have : NeZero q := ⟨Nat.ne_of_gt (Nat.div_gcd_pos_of_pos_right r (Nat.succ_pos n))⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime (r / d)
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n)))
  have hm_zmod : (((cycleStep r k).val : ZMod q) * ((r / d : ℕ) : ZMod q)) =
      ((k.val / d : ℕ) : ZMod q) := by
    dsimp [cycleStep]; rw [ZMod.natCast_zmod_val]
    change ((k.val / d : ℕ) : ZMod q) * ↑u⁻¹ * ↑u = ((k.val / d : ℕ) : ZMod q)
    rw [mul_assoc, Units.inv_mul, mul_one]
  have hm_mod : ((cycleStep r k).val * (r / d)) % q = k.val / d := by
    have hv := congrArg ZMod.val (by push_cast; exact hm_zmod :
      (((cycleStep r k).val * (r / d) : ℕ) : ZMod q) = ((k.val / d : ℕ) : ZMod q))
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul
        (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))).mpr (hqd.symm ▸ k.isLt))] at hv
    exact hv
  have hmul : ((cycleStep r k).val * r) % (n + 1) = (k.val / d) * d := by
    calc
      ((cycleStep r k).val * r) % (n + 1) = (((cycleStep r k).val * (r / d)) * d) % (q * d) := by
        rw [mul_assoc, hrd, hqd]
      _ = (k.val / d) * d := by rw [Nat.mul_mod_mul_right, hm_mod]
  calc
    (k.val % d + (cycleStep r k).val * r) % (n + 1)
        = (k.val % d % (n + 1) + ((cycleStep r k).val * r) % (n + 1)) % (n + 1) :=
          Nat.add_mod _ _ _
    _ = (k.val % d + (k.val / d) * d) % (n + 1) := by
          rw [Nat.mod_eq_of_lt ((Nat.mod_lt _
            (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))).trans_le
              (Nat.gcd_le_right r (Nat.succ_pos n))), hmul]
    _ = k.val := by rw [mul_comm, Nat.mod_add_div, Nat.mod_eq_of_lt k.isLt]

private theorem cycleStep_eq_of_mod_eq {n r m : ℕ} {c : ℕ} (hc : c < Nat.gcd r (n + 1))
    (hm : m < (n + 1) / Nat.gcd r (n + 1)) :
    cycleStep r ⟨(c + m * r) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ = ⟨m, hm⟩ := by
  set d := Nat.gcd r (n + 1)
  set q := (n + 1) / d
  have hqd : q * d = n + 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right r (n + 1))
  have hrd : (r / d) * d = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r (n + 1))
  have : NeZero q := ⟨Nat.ne_of_gt (Nat.div_gcd_pos_of_pos_right r (Nat.succ_pos n))⟩
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime (r / d)
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n)))
  let k : Fin (n + 1) := ⟨(c + m * r) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  have hk_div : k.val / d = (m * (r / d)) % q := by
    have h1 : (c + m * r) % (n + 1) = c + ((m * (r / d)) % q) * d := by
      have hmr : m * r = (m * (r / d)) * d := by rw [mul_assoc, hrd]
      rw [hmr, ← hqd]
      have hdiv_eq : c + (m * (r / d)) * d =
          (c + ((m * (r / d)) % q) * d) + (q * d) * ((m * (r / d)) / q) := by
        conv_lhs => rw [← Nat.mod_add_div (m * (r / d)) q]
        ring
      have hlt : c + ((m * (r / d)) % q) * d < q * d := by
        have hrem : (m * (r / d)) % q + 1 ≤ q :=
          Nat.succ_le_of_lt (Nat.mod_lt _ (Nat.div_gcd_pos_of_pos_right r (Nat.succ_pos n)))
        calc
          c + ((m * (r / d)) % q) * d < d + ((m * (r / d)) % q) * d := Nat.add_lt_add_right hc _
          _ = (((m * (r / d)) % q) + 1) * d := by ring
          _ ≤ q * d := Nat.mul_le_mul_right d hrem
      rw [hdiv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    dsimp [k]
    rw [h1, Nat.add_mul_div_right _ _ (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n)),
      Nat.div_eq_of_lt hc, zero_add]
  ext
  dsimp [cycleStep]
  change (((k.val / d : ℕ) : ZMod q) * ↑u⁻¹).val = m
  rw [hk_div, ZMod.natCast_mod, Nat.cast_mul]
  change ((m : ZMod q) * ↑u * ↑u⁻¹).val = m
  rw [mul_assoc, Units.mul_inv, mul_one, ZMod.val_natCast, Nat.mod_eq_of_lt hm]

private theorem mod_gcd_finRotate_pow_symm {n r : ℕ} (k : Fin (n + 1)) :
    (((finRotate (n + 1) ^ r).symm k : Fin (n + 1)) : ℕ) % Nat.gcd r (n + 1) =
      k.val % Nat.gcd r (n + 1) := by
  set d := Nat.gcd r (n + 1)
  let j := (finRotate (n + 1) ^ r).symm k
  have hval : (j.val + r) % (n + 1) = k.val := by
    rw [← Fin.coe_finRotate_pow, Equiv.apply_symm_apply]
  have hmod : ((j.val + r) % (n + 1)) % d = (j.val + r) % d :=
    Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right r (n + 1))
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left r (n + 1)
  rw [hval, hu, Nat.add_mul_mod_self_left] at hmod
  exact hmod.symm

private theorem apply_iterate_finRotate_pow {M : Type*} [Mul M] (φ : MulAut M) {n r : ℕ}
    {a : Fin (n + 1) → M} (ha : φ ∘ a ∘ (finRotate (n + 1) ^ r).symm = a) :
    ∀ (m : ℕ) (j : Fin (n + 1)), a ((finRotate (n + 1) ^ (m * r)) j) = (φ ^ m) (a j)
  | 0, j => by simp
  | m + 1, j => by
    have step : ∀ u : Fin (n + 1), a ((finRotate (n + 1) ^ r) u) = φ (a u) := fun u ↦ by
      simpa [Function.comp_apply] using (congrFun ha ((finRotate (n + 1) ^ r) u)).symm
    have hmul : (finRotate (n + 1) ^ ((m + 1) * r)) j =
        (finRotate (n + 1) ^ r) ((finRotate (n + 1) ^ (m * r)) j) := by
      have hexp : (m + 1) * r = r + m * r := by ring
      rw [hexp, pow_add, Equiv.Perm.mul_apply]
    rw [hmul, step, apply_iterate_finRotate_pow φ ha m j, pow_succ', MulAut.mul_apply]

/-- Evaluation at coordinate `0` defines an explicit bijection between tuples `a : Fin (n + 1) → M`
fixed by `φ`-twisted Connes rotation `a ↦ φ ∘ a ∘ (finRotate (n + 1)).symm` and `(n + 1)`-periodic
elements `{x : M // (φ ^ (n + 1)) x = x}`, with inverse `x ↦ (x, φ(x), …, φⁿ(x))`. -/
def fixedPointsTwistedRotateEquiv {M : Type*} [Mul M] (φ : MulAut M) (n : ℕ) :
    {a : Fin (n + 1) → M // φ ∘ a ∘ (finRotate (n + 1)).symm = a} ≃
      {x : M // (φ ^ (n + 1)) x = x} where
  toFun a :=
    ⟨a.1 0, by
      have ha1 : φ ∘ a.1 ∘ (finRotate (n + 1) ^ 1).symm = a.1 := by simpa using a.2
      have hiter := apply_iterate_finRotate_pow φ ha1 (n + 1) 0
      have hrot : (finRotate (n + 1) ^ ((n + 1) * 1)) 0 = 0 := by
        ext; rw [Fin.coe_finRotate_pow, mul_one, Fin.val_zero, zero_add, Nat.mod_self]
      rw [hrot] at hiter; exact hiter.symm⟩
  invFun x :=
    ⟨fun k ↦ (φ ^ k.val) x.1, by
      funext k
      cases k using Fin.cases with
      | zero =>
        simp only [Function.comp_apply, Fin.finRotate_symm_zero, Fin.val_last, Fin.val_zero,
          pow_zero, MulAut.one_apply, ← MulAut.mul_apply, ← pow_succ']
        exact x.2
      | succ k =>
        simp only [Function.comp_apply, Fin.finRotate_symm_succ, Fin.val_castSucc, Fin.val_succ,
          pow_succ', MulAut.mul_apply]⟩
  left_inv a := by
    ext k; dsimp
    have ha1 : φ ∘ a.1 ∘ (finRotate (n + 1) ^ 1).symm = a.1 := by simpa using a.2
    have hiter := apply_iterate_finRotate_pow φ ha1 k.val 0
    have hrot : (finRotate (n + 1) ^ (k.val * 1)) 0 = k := by
      ext; rw [Fin.coe_finRotate_pow, mul_one, Fin.val_zero, zero_add, Nat.mod_eq_of_lt k.isLt]
    rw [hrot] at hiter; exact hiter.symm
  right_inv x := by ext; simp

/-- Evaluating `MulAut.fixedPointsTwistedRotateEquiv φ n` on `a` returns `a.1 0`. -/
@[simp]
theorem fixedPointsTwistedRotateEquiv_apply {M : Type*} [Mul M] (φ : MulAut M) (n : ℕ)
    (a : {a : Fin (n + 1) → M // φ ∘ a ∘ (finRotate (n + 1)).symm = a}) :
    (fixedPointsTwistedRotateEquiv φ n a : M) = a.1 0 := by rfl

/-- Coordinate `k` of `(MulAut.fixedPointsTwistedRotateEquiv φ n).symm x` is `(φ ^ k.val) x.1`. -/
@[simp]
theorem fixedPointsTwistedRotateEquiv_symm_apply {M : Type*} [Mul M] (φ : MulAut M) (n : ℕ)
    (x : {x : M // (φ ^ (n + 1)) x = x}) (k : Fin (n + 1)) :
    ((fixedPointsTwistedRotateEquiv φ n).symm x).1 k = (φ ^ k.val) x.1 := by rfl

/-- Restricting to the first `d = Nat.gcd r (n + 1)` coordinates gives an explicit bijection
between tuples `a : Fin (n + 1) → M` fixed by `a ↦ φ ∘ a ∘ (finRotate (n + 1) ^ r).symm` and
`d`-tuples of `((n + 1) / d)`-periodic elements of `M`. -/
def fixedPointsTwistedRotatePowEquiv {M : Type*} [Mul M] (φ : MulAut M) (n r : ℕ) :
    {a : Fin (n + 1) → M // φ ∘ a ∘ (finRotate (n + 1) ^ r).symm = a} ≃
      (Fin (Nat.gcd r (n + 1)) → {x : M // (φ ^ ((n + 1) / Nat.gcd r (n + 1))) x = x}) where
  toFun := fun a c ↦
    ⟨a.1 ⟨c.val, c.isLt.trans_le (Nat.gcd_le_right r (Nat.succ_pos n))⟩, by
      let c' : Fin (n + 1) := ⟨c.val, c.isLt.trans_le (Nat.gcd_le_right r (Nat.succ_pos n))⟩
      have hiter := apply_iterate_finRotate_pow φ a.2 ((n + 1) / Nat.gcd r (n + 1)) c'
      have hrot : (finRotate (n + 1) ^ (((n + 1) / Nat.gcd r (n + 1)) * r)) c' = c' := by
        ext; rw [Fin.coe_finRotate_pow, div_gcd_mul_eq, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt c'.isLt]
      rw [hrot] at hiter; exact hiter.symm⟩
  invFun := fun f ↦
    ⟨fun k ↦ (φ ^ (cycleStep r k).val)
        (f ⟨k.val % Nat.gcd r (n + 1),
          Nat.mod_lt _ (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))⟩).1, by
      funext k
      simp only [Function.comp_apply]
      let j := (finRotate (n + 1) ^ r).symm k
      let c : Fin (Nat.gcd r (n + 1)) :=
        ⟨k.val % Nat.gcd r (n + 1), Nat.mod_lt _ (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))⟩
      have hj_mod : j.val % Nat.gcd r (n + 1) = c.val := mod_gcd_finRotate_pow_symm k
      have hc_eq : (⟨j.val % Nat.gcd r (n + 1),
          Nat.mod_lt _ (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))⟩ :
          Fin (Nat.gcd r (n + 1))) = c := Fin.ext hj_mod
      change φ ((φ ^ (cycleStep r j).val) (f ⟨j.val % Nat.gcd r (n + 1), _⟩).1) =
        (φ ^ (cycleStep r k).val) (f c).1
      rw [hc_eq]
      set m := (cycleStep r j).val
      have hj_spec : (c.val + m * r) % (n + 1) = j.val := hj_mod ▸ cycleStep_spec r j
      have hk_eq : k = ⟨(c.val + (m + 1) * r) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
        ext
        rw [← Equiv.apply_symm_apply (finRotate (n + 1) ^ r) k, Fin.coe_finRotate_pow,
          ← hj_spec, Nat.mod_add_mod, Nat.succ_mul, add_assoc]
      by_cases hm1 : m + 1 < (n + 1) / Nat.gcd r (n + 1)
      · have hstep : cycleStep r k = ⟨m + 1, hm1⟩ := hk_eq ▸ cycleStep_eq_of_mod_eq c.isLt hm1
        rw [hstep, pow_succ', MulAut.mul_apply]
      · have hmq : m + 1 = (n + 1) / Nat.gcd r (n + 1) :=
          Nat.le_antisymm (cycleStep r j).isLt (Nat.not_lt.mp hm1)
        have hk0 : k = ⟨(c.val + 0 * r) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
          rw [hk_eq, hmq]; ext; dsimp
          rw [div_gcd_mul_eq, Nat.add_mul_mod_self_left, zero_mul, add_zero]
        have hstep0 : cycleStep r k = ⟨0, Nat.div_gcd_pos_of_pos_right r (Nat.succ_pos n)⟩ :=
          hk0 ▸ cycleStep_eq_of_mod_eq c.isLt (Nat.div_gcd_pos_of_pos_right r (Nat.succ_pos n))
        rw [hstep0]; dsimp
        rw [pow_zero, MulAut.one_apply, ← MulAut.mul_apply, ← pow_succ', hmq]
        exact (f c).2⟩
  left_inv := fun a ↦ by
    ext k; dsimp
    let c' : Fin (n + 1) :=
      ⟨k.val % Nat.gcd r (n + 1),
        (Nat.mod_lt _ (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))).trans_le
          (Nat.gcd_le_right r (Nat.succ_pos n))⟩
    have hiter := apply_iterate_finRotate_pow φ a.2 (cycleStep r k).val c'
    have hrot : (finRotate (n + 1) ^ ((cycleStep r k).val * r)) c' = k := by
      ext; rw [Fin.coe_finRotate_pow]; exact cycleStep_spec r k
    rw [hrot] at hiter; exact hiter.symm
  right_inv := fun f ↦ by
    funext c; ext
    let k : Fin (n + 1) := ⟨c.val, c.isLt.trans_le (Nat.gcd_le_right r (Nat.succ_pos n))⟩
    have hk0 : k = ⟨(c.val + 0 * r) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ := by
      ext; dsimp [k]; rw [zero_mul, add_zero, Nat.mod_eq_of_lt k.isLt]
    have hstep0 : cycleStep r k = ⟨0, Nat.div_gcd_pos_of_pos_right r (Nat.succ_pos n)⟩ :=
      hk0 ▸ cycleStep_eq_of_mod_eq c.isLt (Nat.div_gcd_pos_of_pos_right r (Nat.succ_pos n))
    have hc_mod : (⟨c.val % Nat.gcd r (n + 1),
        Nat.mod_lt _ (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))⟩ :
        Fin (Nat.gcd r (n + 1))) = c := Fin.ext (Nat.mod_eq_of_lt c.isLt)
    change (φ ^ (cycleStep r k).val)
      (f ⟨c.val % Nat.gcd r (n + 1),
        Nat.mod_lt _ (Nat.gcd_pos_of_pos_right r (Nat.succ_pos n))⟩).1 = (f c).1
    rw [hstep0, hc_mod]; simp

/-- Evaluating `MulAut.fixedPointsTwistedRotatePowEquiv φ n r a` at residue `c` reads `a.1` at
coordinate `c.val`. -/
@[simp]
theorem fixedPointsTwistedRotatePowEquiv_apply {M : Type*} [Mul M] (φ : MulAut M) (n r : ℕ)
    (a : {a : Fin (n + 1) → M // φ ∘ a ∘ (finRotate (n + 1) ^ r).symm = a})
    (c : Fin (Nat.gcd r (n + 1))) :
    (fixedPointsTwistedRotatePowEquiv φ n r a c : M) =
      a.1 ⟨c.val, c.isLt.trans_le
        (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_right r (n + 1)))⟩ := by
  rfl

/-- Evaluating `(MulAut.fixedPointsTwistedRotatePowEquiv φ n r).symm f` at an initial coordinate
`c.val < Nat.gcd r (n + 1)` recovers `(f c).1`. -/
@[simp]
theorem fixedPointsTwistedRotatePowEquiv_symm_apply_cast {M : Type*} [Mul M] (φ : MulAut M)
    (n r : ℕ)
    (f : Fin (Nat.gcd r (n + 1)) → {x : M // (φ ^ ((n + 1) / Nat.gcd r (n + 1))) x = x})
    (c : Fin (Nat.gcd r (n + 1))) :
    ((fixedPointsTwistedRotatePowEquiv φ n r).symm f).1
      ⟨c.val, c.isLt.trans_le
        (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_right r (n + 1)))⟩ =
      (f c).1 :=
  congrArg (fun g ↦ (g c : M)) ((fixedPointsTwistedRotatePowEquiv φ n r).apply_symm_apply f)

/-- Exact `Nat.card` fixed-point formula for `φ`-twisted `r`-fold cyclic rotation on any
multiplicative carrier `M`: `Nat.card` of fixed `(n + 1)`-tuples equals
`Nat.card {x : M // (φ ^ ((n + 1) / gcd(r, n + 1))) x = x} ^ gcd(r, n + 1)`. -/
theorem card_fixedPoints_twisted_rotate_pow {M : Type*} [Mul M]
    (φ : MulAut M) (n r : ℕ) :
    Nat.card {a : Fin (n + 1) → M // φ ∘ a ∘ (finRotate (n + 1) ^ r).symm = a} =
      Nat.card {x : M // (φ ^ ((n + 1) / Nat.gcd r (n + 1))) x = x} ^ Nat.gcd r (n + 1) := by
  rw [Nat.card_congr (fixedPointsTwistedRotatePowEquiv φ n r), Nat.card_fun, Nat.card_fin]

/-- Automatic periodicity in a group `G`: if the `φ`-twisted norm
`x · φ(x) · φ²(x) ⋯ φⁿ(x)` equals `1`, then `(φ ^ (n + 1)) x = x`. -/
theorem pow_apply_eq_self_of_cyclicHolonomy_eq_one {G : Type*} [Group G] (φ : MulAut G)
    {n : ℕ} {x : G}
    (hx : Monoid.cyclicHolonomy (fun k : Fin (n + 1) ↦ (φ ^ k.val) x) = 1) :
    (φ ^ (n + 1)) x = x := by
  have hmap := Monoid.map_cyclicHolonomy φ (fun k : Fin (n + 1) ↦ (φ ^ k.val) x)
  have hcomp : φ ∘ (fun k : Fin (n + 1) ↦ (φ ^ k.val) x) =
      fun k : Fin (n + 1) ↦ (φ ^ (k.val + 1)) x :=
    funext fun k ↦ by rw [Function.comp_apply, ← MulAut.mul_apply, ← pow_succ']
  rw [hx, map_one, hcomp] at hmap
  have hsnoc : (Fin.snoc (fun k : Fin (n + 1) ↦ (φ ^ k.val) x) ((φ ^ (n + 1)) x) :
      Fin (n + 2) → G) =
      Fin.cons x (fun k : Fin (n + 1) ↦ (φ ^ (k.val + 1)) x) := by
    funext k
    cases k using Fin.lastCases with
    | last =>
      have hlast : (Fin.snoc (fun m : Fin (n + 1) ↦ (φ ^ m.val) x) ((φ ^ (n + 1)) x) :
          Fin (n + 2) → G) (Fin.last (n + 1)) = (φ ^ (n + 1)) x := by simp
      rw [hlast]; cases n <;> simp
    | cast j =>
      have hcast : (Fin.snoc (fun m : Fin (n + 1) ↦ (φ ^ m.val) x) ((φ ^ (n + 1)) x) :
          Fin (n + 2) → G) j.castSucc = (φ ^ j.val) x := by simp
      rw [hcast]; cases j using Fin.cases <;> simp
  have hprod := congrArg Monoid.cyclicHolonomy hsnoc
  rw [Monoid.cyclicHolonomy_snoc, Monoid.cyclicHolonomy_cons, hx, ← hmap, one_mul, mul_one]
    at hprod
  exact hprod

/-- Inside the identity-holonomy fiber `{a : Fin (n + 1) → G | μₙ(a) = 1}`, evaluation at
coordinate `0` restricts to an explicit bijection between simplices fixed by `φ`-twisted rotation
and `φ`-twisted `(n + 1)`-torsion elements `{x : G | x · φ(x) ⋯ φⁿ(x) = 1}`. -/
def fixedPointsUnitHolonomyEquiv {G : Type*} [Group G] (φ : MulAut G) (n : ℕ) :
    {a : Fin (n + 1) → G // Monoid.cyclicHolonomy a = 1 ∧ φ ∘ a ∘ (finRotate (n + 1)).symm = a} ≃
      {x : G // Monoid.cyclicHolonomy (fun k : Fin (n + 1) ↦ (φ ^ k.val) x) = 1} where
  toFun a :=
    ⟨a.1 0, by
      let a' : {b : Fin (n + 1) → G // φ ∘ b ∘ (finRotate (n + 1)).symm = b} := ⟨a.1, a.2.2⟩
      have heq : (fun k : Fin (n + 1) ↦ (φ ^ k.val) (a.1 0)) = a.1 :=
        congrArg Subtype.val ((fixedPointsTwistedRotateEquiv φ n).left_inv a')
      rw [heq, a.2.1]⟩
  invFun x :=
    ⟨fun k ↦ (φ ^ k.val) x.1, x.2,
      ((fixedPointsTwistedRotateEquiv φ n).symm
        ⟨x.1, pow_apply_eq_self_of_cyclicHolonomy_eq_one φ x.2⟩).2⟩
  left_inv a := by
    ext k
    let a' : {b : Fin (n + 1) → G // φ ∘ b ∘ (finRotate (n + 1)).symm = b} := ⟨a.1, a.2.2⟩
    exact congrFun (congrArg Subtype.val ((fixedPointsTwistedRotateEquiv φ n).left_inv a')) k
  right_inv x := by ext; simp

/-- Evaluating `MulAut.fixedPointsUnitHolonomyEquiv φ n` on `a` returns `a.1 0`. -/
@[simp]
theorem fixedPointsUnitHolonomyEquiv_apply {G : Type*} [Group G] (φ : MulAut G) (n : ℕ)
    (a : {a : Fin (n + 1) → G //
      Monoid.cyclicHolonomy a = 1 ∧ φ ∘ a ∘ (finRotate (n + 1)).symm = a}) :
    (fixedPointsUnitHolonomyEquiv φ n a : G) = a.1 0 := by rfl

/-- Coordinate `k` of `(MulAut.fixedPointsUnitHolonomyEquiv φ n).symm x` is `(φ ^ k.val) x.1`. -/
@[simp]
theorem fixedPointsUnitHolonomyEquiv_symm_apply {G : Type*} [Group G] (φ : MulAut G) (n : ℕ)
    (x : {x : G // Monoid.cyclicHolonomy (fun k : Fin (n + 1) ↦ (φ ^ k.val) x) = 1})
    (k : Fin (n + 1)) :
    ((fixedPointsUnitHolonomyEquiv φ n).symm x).1 k = (φ ^ k.val) x.1 := by rfl

/-- Non-vacuity witness on `Equiv.Perm (Fin 3)` with `φ = 1` and `n = 1`: the transposition
`σ = (0 1) ≠ 1` satisfies `σ * φ(σ) = 1` and yields a non-identity `1`-simplex `(σ, σ)` in the
unit-holonomy twisted fixed-point fiber. -/
theorem exists_fixedPointsUnitHolonomy_ne_one_perm_fin_three :
    ∃ a : {a : Fin 2 → Equiv.Perm (Fin 3) //
      Monoid.cyclicHolonomy a = 1 ∧
        (1 : MulAut (Equiv.Perm (Fin 3))) ∘ a ∘ (finRotate 2).symm = a},
      (fixedPointsUnitHolonomyEquiv (1 : MulAut (Equiv.Perm (Fin 3))) 1 a :
        Equiv.Perm (Fin 3)) ≠ 1 := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have hhol : Monoid.cyclicHolonomy
      (fun k : Fin 2 ↦ ((1 : MulAut (Equiv.Perm (Fin 3))) ^ k.val) σ) = 1 := by
    simp [Monoid.cyclicHolonomy, List.ofFn_succ, σ]
  refine ⟨(fixedPointsUnitHolonomyEquiv 1 1).symm ⟨σ, hhol⟩, ?_⟩
  rw [Equiv.apply_symm_apply]; dsimp [σ]
  intro h
  have h0 := Equiv.Perm.ext_iff.mp h 0
  revert h0; decide

end TwistedFixedPoints

end PaperLib.MulAut
