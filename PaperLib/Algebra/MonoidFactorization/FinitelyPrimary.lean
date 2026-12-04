module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.Algebra.MonoidFactorization.Basic
public import Mathlib.Basic.ENNReal.Basic

import PaperLib.Algebra.Group.Equiv.FinsuppAut
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.Inv
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Elasticity and Finitely Primary Monoids

This module develops the elasticity invariant `AddCommMonoid.monoidElasticity` of an additive
commutative monoid and studies finitely primary submonoids `AddSubmonoid.IsFinitelyPrimary`:

1. **Elasticity (`AddCommMonoid.monoidElasticity`)**: defined in `ENNReal` as the supremum of
   `1` and all length ratios `(l : ENNReal) / (k : ENNReal)` arising from factorizations of the
   same element `x : M`, satisfying `1 ≤ monoidElasticity M`,
   `monoidElasticity M = 1 ↔ IsHalfFactorialAddMonoid M` for atomic monoids, and invariance
   under additive equivalences (`AddEquiv.monoidElasticity_congr`) and unit reduction
   (`reducedAddMonoid_monoidElasticity`).
2. **Finitely primary monoids (`AddSubmonoid.IsFinitelyPrimary`)**: submonoids
   `H ≤ F₀ × (Fin s → ℕ)` of rank `s > 0` and exponent `α > 0` whose non-units have strictly
   positive `(Fin s → ℕ)`-coordinates and which contain all pairs `(u, e)` with `∀ i, α ≤ e i`.
   Every finitely primary monoid is a bounded factorization monoid, has finite elasticity
   `monoidElasticity H < ⊤` iff `s = 1` (`≤ 2 * α - 1` when `s = 1`, `= ⊤` when `2 ≤ s`), and
   satisfies
   `AddMonoid.FG H ↔ s = 1 ∧ Finite (F₀ ⧸ H.unitZeroSubgroup) ∧ AddMonoid.FG H.unitZeroSubgroup`
   (specializing to `AddMonoid.FG H ↔ s = 1 ∧ Finite F₀` when `Subsingleton (AddUnits H)`).
3. **Rank-1 elasticity formula and concrete witnesses**: when `s = 1` and
   `Finite (F₀ ⧸ H.unitZeroSubgroup)` (in particular when `AddMonoid.FG H` or `Finite F₀`), if
   all atoms `a ∈ addAtomSet H` satisfy `n_min ≤ a.1.2 0 ≤ n_max` with both bounds attained, then
   `monoidElasticity H = (n_max : ENNReal) / (n_min : ENNReal)`. Concrete witnesses compute
   `monoidElasticity ℕ = 1` and `monoidElasticity AffineAddMonoid.cuspSubmonoid = 3 / 2`.

## Main declarations

- `AddCommMonoid.monoidElasticity`, `AddCommMonoid.monoidElasticity_def`,
  `AddCommMonoid.one_le_monoidElasticity`, `AddCommMonoid.div_le_monoidElasticity`,
  `AddCommMonoid.monoidElasticity_le_iff`, `AddCommMonoid.monoidElasticity_eq_one_iff`,
  `AddCommMonoid.monoidElasticity_eq_one_iff_isHalfFactorialAddMonoid`,
  `AddCommMonoid.monoidElasticity_of_isHalfFactorialAddMonoid`,
  `AddEquiv.monoidElasticity_congr`, `AddCommMonoid.reducedAddMonoid_monoidElasticity`:
  definition, characterization, and invariance of monoid elasticity.
- `AddSubmonoid.IsFinitelyPrimary`, `AddSubmonoid.isFinitelyPrimary_def`,
  `AddSubmonoid.isFinitelyPrimary_iff`, `AddSubmonoid.unitZeroSubgroup`,
  `AddSubmonoid.IsFinitelyPrimary.isBoundedFactorizationAddMonoid`,
  `AddSubmonoid.IsFinitelyPrimary.isAtomicAddMonoid`: finitely primary monoids, their unit
  subgroup, and bounded-factorization atomicity.
- `AddSubmonoid.IsFinitelyPrimary.monoidElasticity_eq_top_of_two_le`,
  `AddSubmonoid.IsFinitelyPrimary.monoidElasticity_le`,
  `AddSubmonoid.IsFinitelyPrimary.monoidElasticity_lt_top_iff`,
  `AddSubmonoid.IsFinitelyPrimary.fg_iff`,
  `AddSubmonoid.IsFinitelyPrimary.fg_iff_of_subsingleton_addUnits`,
  `AddSubmonoid.IsFinitelyPrimary.monoidElasticity_eq_div_of_finite_quotient`,
  `AddSubmonoid.IsFinitelyPrimary.monoidElasticity_eq_div`,
  `AddSubmonoid.IsFinitelyPrimary.monoidElasticity_eq_div_of_finite`:
  elasticity finiteness dichotomy, finite-generation characterizations, and rank-1 formula.
- `AddCommMonoid.monoidElasticity_nat`, `AddCommMonoid.monoidElasticity_cuspSubmonoid`:
  concrete computations for `ℕ` and `AffineAddMonoid.cuspSubmonoid`.
-/

@[expose] public section

open Function PaperLib
open _root_.PaperLib.AddCommMonoid

/-! ### Monoid Elasticity: Definition, Characterization, and Invariance -/

namespace AddCommMonoid

section Elasticity

/-- The elasticity `ρ(M) ∈ [1, ∞]` of an additive commutative monoid `M`, defined as the
supremum of `1` and all ratios `l / k` where `k, l` are factorization lengths of a common
element `x : M` with `0 < k`. -/
noncomputable def monoidElasticity (M : Type*) [AddCommMonoid M] : ENNReal :=
  sSup (insert 1 {r : ENNReal | ∃ (x : M) (k l : ℕ),
    0 < k ∧ k ∈ addFactorizationLengths x ∧ l ∈ addFactorizationLengths x ∧
      r = (l : ENNReal) / (k : ENNReal)})

/-- Definitional unfolding of `AddCommMonoid.monoidElasticity`. -/
lemma monoidElasticity_def (M : Type*) [AddCommMonoid M] :
    monoidElasticity M =
      sSup (insert 1 {r : ENNReal | ∃ (x : M) (k l : ℕ),
        0 < k ∧ k ∈ addFactorizationLengths x ∧ l ∈ addFactorizationLengths x ∧
          r = (l : ENNReal) / (k : ENNReal)}) := rfl

/-- Every additive commutative monoid has elasticity at least `1`. -/
theorem one_le_monoidElasticity (M : Type*) [AddCommMonoid M] : 1 ≤ monoidElasticity M :=
  le_sSup (Set.mem_insert 1 _)

/-- Any ratio `l / k` of factorization lengths of a common element `x : M` with `0 < k` is at
most `monoidElasticity M`. -/
theorem div_le_monoidElasticity {M : Type*} [AddCommMonoid M] {x : M} {k l : ℕ} (hk : 0 < k)
    (hkx : k ∈ addFactorizationLengths x) (hlx : l ∈ addFactorizationLengths x) :
    (l : ENNReal) / (k : ENNReal) ≤ monoidElasticity M :=
  le_sSup (Set.mem_insert_of_mem _ ⟨x, k, l, hk, hkx, hlx, rfl⟩)

/-- Upper-bound characterization for `monoidElasticity M ≤ r`. -/
theorem monoidElasticity_le_iff {M : Type*} [AddCommMonoid M] {r : ENNReal} :
    monoidElasticity M ≤ r ↔
      1 ≤ r ∧ ∀ (x : M) (k l : ℕ),
        0 < k → k ∈ addFactorizationLengths x → l ∈ addFactorizationLengths x →
          (l : ENNReal) / (k : ENNReal) ≤ r := by
  rw [monoidElasticity_def, sSup_le_iff]
  exact ⟨fun h ↦ ⟨h 1 (Set.mem_insert 1 _), fun x k l hk hkx hlx ↦
      h _ (Set.mem_insert_of_mem _ ⟨x, k, l, hk, hkx, hlx, rfl⟩)⟩,
    fun ⟨h1, hd⟩ _ hy ↦ hy.elim (fun hr ↦ hr ▸ h1)
      fun ⟨x, k, l, hk, hkx, hlx, hr⟩ ↦ hr ▸ hd x k l hk hkx hlx⟩

private lemma nat_div_le_one_iff {l k : ℕ} (hk : 0 < k) :
    (l : ENNReal) / (k : ENNReal) ≤ 1 ↔ l ≤ k := by
  have hk0 : (k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hk0) (Or.inl (ENNReal.natCast_ne_top k)), one_mul]
  exact_mod_cast Iff.rfl

private lemma nat_div_le_nat_div_iff {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    (a : ENNReal) / (b : ENNReal) ≤ (c : ENNReal) / (d : ENNReal) ↔ a * d ≤ c * b := by
  have hb0 : (b : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hd0 : (d : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hb0) (Or.inl (ENNReal.natCast_ne_top b)),
    ← ENNReal.mul_div_right_comm,
    ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top d))]
  exact_mod_cast Iff.rfl

/-- Characterization of `monoidElasticity M = 1`. -/
theorem monoidElasticity_eq_one_iff {M : Type*} [AddCommMonoid M] :
    monoidElasticity M = 1 ↔
      ∀ (x : M) (k l : ℕ), 0 < k → k ∈ addFactorizationLengths x → l ∈ addFactorizationLengths x →
        l ≤ k := by
  rw [le_antisymm_iff, and_iff_left (one_le_monoidElasticity M), monoidElasticity_le_iff,
    and_iff_right le_rfl]
  exact ⟨fun h x k l hk hkx hlx ↦ (nat_div_le_one_iff hk).mp (h x k l hk hkx hlx),
    fun h x k l hk hkx hlx ↦ (nat_div_le_one_iff hk).mpr (h x k l hk hkx hlx)⟩

/-- An atomic additive commutative monoid has elasticity `1` if and only if it is
half-factorial. -/
theorem monoidElasticity_eq_one_iff_isHalfFactorialAddMonoid (M : Type*) [AddCommMonoid M]
    [IsAtomicAddMonoid M] : monoidElasticity M = 1 ↔ IsHalfFactorialAddMonoid M := by
  rw [monoidElasticity_eq_one_iff, isHalfFactorialAddMonoid_iff]
  refine ⟨fun h ↦ ⟨inferInstance, fun x k hk l hl ↦ ?_⟩, fun ⟨_, hsub⟩ x k l _ hkx hlx ↦
    (hsub x hlx hkx).le⟩
  by_cases hux : IsAddUnit x
  · rw [PaperLib.IsAddUnit.addFactorizationLengths_eq hux] at hk hl
    rw [Set.mem_singleton_iff.mp hk, Set.mem_singleton_iff.mp hl]
  · exact le_antisymm (h x l k (pos_of_mem_addFactorizationLengths hux hl) hl hk)
      (h x k l (pos_of_mem_addFactorizationLengths hux hk) hk hl)

/-- Every half-factorial additive commutative monoid has elasticity `1`. -/
@[simp]
theorem monoidElasticity_of_isHalfFactorialAddMonoid (M : Type*) [AddCommMonoid M]
    [IsHalfFactorialAddMonoid M] : monoidElasticity M = 1 :=
  (monoidElasticity_eq_one_iff_isHalfFactorialAddMonoid M).mpr inferInstance

/-- An additive commutative monoid whose elements are all additive units has elasticity `1`. -/
theorem monoidElasticity_eq_one_of_forall_isAddUnit {M : Type*} [AddCommMonoid M]
    (h : ∀ x : M, IsAddUnit x) : monoidElasticity M = 1 := by
  rw [monoidElasticity_eq_one_iff]
  intro x k _ hk hkx _
  rw [PaperLib.IsAddUnit.addFactorizationLengths_eq (h x), Set.mem_singleton_iff] at hkx
  omega

end Elasticity

end AddCommMonoid

section EquivElasticity

open _root_.AddCommMonoid

namespace AddEquiv

private lemma addFactorizationLengths_apply {M N : Type*} [AddCommMonoid M]
    [AddCommMonoid N] (e : M ≃+ N) (x : M) :
    addFactorizationLengths (e x) = addFactorizationLengths x := by
  ext n
  simp only [mem_addFactorizationLengths_iff, mem_addFactorizationsOf_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(PaperLib.AddEquiv.addFactorizationEquiv e).symm w, ?_, ?_⟩
    · apply (PaperLib.AddEquiv.toReducedAddEquiv e).injective
      rw [← PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e,
        (PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply,
        PaperLib.AddEquiv.toReducedAddEquiv_toReduced e, hw]
    · have hlen := PaperLib.AddEquiv.addFactorizationLength_addFactorizationEquiv e
        ((PaperLib.AddEquiv.addFactorizationEquiv e).symm w)
      rw [(PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply] at hlen
      exact hlen.symm
  · rintro ⟨z, hz, rfl⟩
    refine ⟨PaperLib.AddEquiv.addFactorizationEquiv e z, ?_,
      PaperLib.AddEquiv.addFactorizationLength_addFactorizationEquiv e z⟩
    rw [PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e, hz,
      PaperLib.AddEquiv.toReducedAddEquiv_toReduced e]

/-- Additive equivalences preserve `monoidElasticity`. -/
theorem monoidElasticity_congr {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) : monoidElasticity M = monoidElasticity N := by
  apply le_antisymm <;> rw [monoidElasticity_le_iff]
  · refine ⟨one_le_monoidElasticity N, fun x k l hk hkx hlx ↦ ?_⟩
    rw [← addFactorizationLengths_apply e x] at hkx hlx
    exact div_le_monoidElasticity hk hkx hlx
  · refine ⟨one_le_monoidElasticity M, fun y k l hk hky hly ↦ ?_⟩
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [addFactorizationLengths_apply e] at hky hly
    exact div_le_monoidElasticity hk hky hly

end AddEquiv

end EquivElasticity

namespace AddCommMonoid

section Elasticity

private noncomputable def toReducedReducedEquiv (M : Type*) [AddCommMonoid M] :
    ReducedAddMonoid M ≃+ ReducedAddMonoid (ReducedAddMonoid M) :=
  AddEquiv.ofBijective toReduced ⟨fun a b hab ↦ by
    obtain ⟨u, hu⟩ := toReduced_eq_iff.mp hab
    simpa [AddUnits.eq_zero u] using hu, toReduced_surjective⟩

private noncomputable def redFactEquiv (M : Type*) [AddCommMonoid M] :
    AddFactorization M ≃+ AddFactorization (ReducedAddMonoid M) :=
  Finsupp.domCongr
    { toFun := fun a ↦ ⟨toReducedReducedEquiv M a.1, a.2.map (toReducedReducedEquiv M)⟩
      invFun := fun b ↦ ⟨(toReducedReducedEquiv M).symm b.1,
        b.2.map (toReducedReducedEquiv M).symm⟩
      left_inv := fun a ↦ Subtype.ext ((toReducedReducedEquiv M).symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext ((toReducedReducedEquiv M).apply_symm_apply b.1) }

private lemma addFactorizationMap_redFactEquiv {M : Type*} [AddCommMonoid M]
    (z : AddFactorization M) :
    addFactorizationMap (ReducedAddMonoid M) (redFactEquiv M z) =
      toReducedReducedEquiv M (addFactorizationMap M z) := by
  refine z.induction (by simp only [map_zero]) fun a n f _ _ ih ↦ ?_
  have hs : redFactEquiv M (Finsupp.single a n) =
      Finsupp.single ⟨toReducedReducedEquiv M a.1, a.2.map (toReducedReducedEquiv M)⟩ n :=
    PaperLib.Finsupp.domCongr_single _ a n
  rw [map_add, map_add, hs, addFactorizationMap_single, ih, map_add (addFactorizationMap M),
    addFactorizationMap_single, map_add, map_nsmul]

private lemma addFactorizationLength_redFactEquiv {M : Type*} [AddCommMonoid M]
    (z : AddFactorization M) :
    addFactorizationLength (ReducedAddMonoid M) (redFactEquiv M z) =
      addFactorizationLength M z := by
  refine z.induction (by rw [map_zero, map_zero, map_zero]) fun a n f _ _ ih ↦ ?_
  have hs : redFactEquiv M (Finsupp.single a n) =
      Finsupp.single ⟨toReducedReducedEquiv M a.1, a.2.map (toReducedReducedEquiv M)⟩ n :=
    PaperLib.Finsupp.domCongr_single _ a n
  simp only [map_add, hs, addFactorizationLength_single, ih]

/-- Passing to the reduced unit quotient `toReduced x` preserves factorization length sets. -/
theorem addFactorizationLengths_toReduced {M : Type*} [AddCommMonoid M] (x : M) :
    addFactorizationLengths (toReduced x) = addFactorizationLengths x := by
  ext n
  simp only [mem_addFactorizationLengths_iff, mem_addFactorizationsOf_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(redFactEquiv M).symm w, (toReducedReducedEquiv M).injective ?_, ?_⟩
    · have hmap := addFactorizationMap_redFactEquiv ((redFactEquiv M).symm w)
      rw [(redFactEquiv M).apply_symm_apply] at hmap
      exact hmap.symm.trans hw
    · have hlen := addFactorizationLength_redFactEquiv ((redFactEquiv M).symm w)
      rw [(redFactEquiv M).apply_symm_apply] at hlen
      exact hlen.symm
  · rintro ⟨z, hz, rfl⟩
    refine ⟨redFactEquiv M z, ?_, addFactorizationLength_redFactEquiv z⟩
    rw [addFactorizationMap_redFactEquiv, hz]; rfl

/-- Passing to the reduced unit quotient `ReducedAddMonoid M` preserves `monoidElasticity`. -/
@[simp]
theorem reducedAddMonoid_monoidElasticity (M : Type*) [AddCommMonoid M] :
    monoidElasticity (ReducedAddMonoid M) = monoidElasticity M := by
  apply le_antisymm <;> rw [monoidElasticity_le_iff]
  · refine ⟨one_le_monoidElasticity M, fun y k l hk hky hly ↦ ?_⟩
    obtain ⟨x, rfl⟩ := toReduced_surjective y
    rw [addFactorizationLengths_toReduced] at hky hly
    exact div_le_monoidElasticity hk hky hly
  · refine ⟨one_le_monoidElasticity (ReducedAddMonoid M), fun x k l hk hkx hlx ↦ ?_⟩
    rw [← addFactorizationLengths_toReduced x] at hkx hlx
    exact div_le_monoidElasticity hk hkx hlx

end Elasticity

end AddCommMonoid

/-! ### Finitely Primary Submonoids: Definition and Structural API -/

namespace AddSubmonoid

section FinitelyPrimary

open _root_.AddCommMonoid

/-- A submonoid `H ≤ F₀ × (Fin s → ℕ)` is *finitely primary* of rank `s` and exponent `α` if
`0 < s`, `0 < α`, every non-unit element of `H` has strictly positive `Fin s → ℕ` coordinates,
and every pair `(u, e)` with `∀ i, α ≤ e i` belongs to `H`. -/
def IsFinitelyPrimary {F₀ : Type*} [AddCommGroup F₀] {s : ℕ}
    (H : AddSubmonoid (F₀ × (Fin s → ℕ))) (α : ℕ) : Prop :=
  0 < s ∧ 0 < α ∧
    (∀ x : H, ¬ IsAddUnit x → ∀ i : Fin s, 1 ≤ x.1.2 i) ∧
    (∀ (u : F₀) (e : Fin s → ℕ), (∀ i : Fin s, α ≤ e i) → (u, e) ∈ H)

/-- Definitional unfolding of `AddSubmonoid.IsFinitelyPrimary`. -/
lemma isFinitelyPrimary_def {F₀ : Type*} [AddCommGroup F₀] {s : ℕ}
    (H : AddSubmonoid (F₀ × (Fin s → ℕ))) (α : ℕ) :
    H.IsFinitelyPrimary α ↔
      0 < s ∧ 0 < α ∧
        (∀ x : H, ¬ IsAddUnit x → ∀ i : Fin s, 1 ≤ x.1.2 i) ∧
        (∀ (u : F₀) (e : Fin s → ℕ), (∀ i : Fin s, α ≤ e i) → (u, e) ∈ H) := Iff.rfl

/-- Explicit characterization of `AddSubmonoid.IsFinitelyPrimary`. -/
@[grind =]
lemma isFinitelyPrimary_iff {F₀ : Type*} [AddCommGroup F₀] {s : ℕ}
    (H : AddSubmonoid (F₀ × (Fin s → ℕ))) (α : ℕ) :
    H.IsFinitelyPrimary α ↔
      0 < s ∧ 0 < α ∧
        (∀ x : H, ¬ IsAddUnit x → ∀ i : Fin s, 1 ≤ x.1.2 i) ∧
        (∀ (u : F₀) (e : Fin s → ℕ), (∀ i : Fin s, α ≤ e i) → (u, e) ∈ H) := Iff.rfl

/-- The additive subgroup of `F₀` consisting of elements `u` such that `(u, 0)` is an additive
unit of `H`. -/
def unitZeroSubgroup {F₀ : Type*} [AddCommGroup F₀] {s : ℕ}
    (H : AddSubmonoid (F₀ × (Fin s → ℕ))) : AddSubgroup F₀ where
  carrier := {u : F₀ | ∃ h : (u, 0) ∈ H, IsAddUnit (⟨(u, 0), h⟩ : H)}
  zero_mem' := ⟨H.zero_mem, isAddUnit_zero⟩
  add_mem' := fun ⟨hu, huu⟩ ⟨hv, hvu⟩ ↦ ⟨H.add_mem hu hv, huu.add hvu⟩
  neg_mem' := by
    rintro u ⟨hmem, huu⟩
    obtain ⟨y, hy⟩ := huu.exists_neg
    have h1 : u + y.1.1 = 0 := congrArg (fun p : F₀ × (Fin s → ℕ) ↦ p.1) (congrArg Subtype.val hy)
    have h2 : (0 : Fin s → ℕ) + y.1.2 = 0 :=
      congrArg (fun p : F₀ × (Fin s → ℕ) ↦ p.2) (congrArg Subtype.val hy)
    have hy1 : y.1.1 = -u := eq_neg_of_add_eq_zero_right h1
    have hy2 : y.1.2 = 0 := by simpa using h2
    have hneg_mem : (-u, (0 : Fin s → ℕ)) ∈ H := by
      have hy_eq : (-u, (0 : Fin s → ℕ)) = y.1 := Prod.ext hy1.symm hy2.symm
      exact hy_eq ▸ y.2
    refine ⟨hneg_mem, ?_⟩
    have hy_sub : (⟨(-u, 0), hneg_mem⟩ : H) = y := Subtype.ext (Prod.ext hy1.symm hy2.symm)
    rw [hy_sub]
    exact ⟨⟨y, ⟨(u, 0), hmem⟩, (add_comm (⟨(u, 0), hmem⟩ : H) y).symm.trans hy, hy⟩, rfl⟩

/-- Definitional unfolding of `AddSubmonoid.unitZeroSubgroup`. -/
lemma unitZeroSubgroup_def {F₀ : Type*} [AddCommGroup F₀] {s : ℕ}
    (H : AddSubmonoid (F₀ × (Fin s → ℕ))) :
    H.unitZeroSubgroup =
      { carrier := {u : F₀ | ∃ h : (u, 0) ∈ H, IsAddUnit (⟨(u, 0), h⟩ : H)}
        zero_mem' := ⟨H.zero_mem, isAddUnit_zero⟩
        add_mem' := fun ⟨hu, huu⟩ ⟨hv, hvu⟩ ↦ ⟨H.add_mem hu hv, huu.add hvu⟩
        neg_mem' := H.unitZeroSubgroup.neg_mem' } := rfl

/-- Membership criterion for `AddSubmonoid.unitZeroSubgroup`. -/
@[simp, grind =]
lemma mem_unitZeroSubgroup_iff {F₀ : Type*} [AddCommGroup F₀] {s : ℕ}
    {H : AddSubmonoid (F₀ × (Fin s → ℕ))} {u : F₀} :
    u ∈ H.unitZeroSubgroup ↔ ∃ h : (u, 0) ∈ H, IsAddUnit (⟨(u, 0), h⟩ : H) := Iff.rfl

namespace IsFinitelyPrimary

variable {F₀ : Type*} [AddCommGroup F₀] {s : ℕ}
  {H : AddSubmonoid (F₀ × (Fin s → ℕ))} {α : ℕ}

/-- A finitely primary submonoid has strictly positive rank `s`. -/
theorem pos_rank (hH : H.IsFinitelyPrimary α) : 0 < s := hH.1

/-- A finitely primary submonoid has strictly positive exponent `α`. -/
theorem pos_exponent (hH : H.IsFinitelyPrimary α) : 0 < α := hH.2.1

/-- Every non-unit element of a finitely primary submonoid has strictly positive second
coordinates. -/
theorem one_le_snd_of_not_isAddUnit (hH : H.IsFinitelyPrimary α) {x : H} (hx : ¬ IsAddUnit x)
    (i : Fin s) : 1 ≤ x.1.2 i := hH.2.2.1 x hx i

/-- Every pair `(u, e)` with all coordinates `e i ≥ α` lies in a finitely primary submonoid. -/
theorem mem_of_le (hH : H.IsFinitelyPrimary α) {u : F₀} {e : Fin s → ℕ}
    (he : ∀ i : Fin s, α ≤ e i) : (u, e) ∈ H := hH.2.2.2 u e he

/-- An element of a finitely primary submonoid with a vanishing second coordinate is an additive
unit in `H`. -/
theorem isAddUnit_of_snd_eq_zero (hH : H.IsFinitelyPrimary α) {x : H} {i : Fin s}
    (hi : x.1.2 i = 0) : IsAddUnit x := by
  by_contra hx; have h1 := hH.one_le_snd_of_not_isAddUnit hx i; omega

/-- An element of a finitely primary submonoid is an additive unit in `H` if and only if its
`(Fin s → ℕ)`-coordinate is `0`. -/
theorem isAddUnit_iff_snd_eq_zero (hH : H.IsFinitelyPrimary α) {x : H} :
    IsAddUnit x ↔ x.1.2 = 0 := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx.exists_neg
    have hsum : x.1.2 + y.1.2 = 0 :=
      congrArg (fun p : F₀ × (Fin s → ℕ) ↦ p.2) (congrArg Subtype.val hy)
    ext i
    have hi := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at hi ⊢; omega
  · intro h0; exact hH.isAddUnit_of_snd_eq_zero (congrFun h0 ⟨0, hH.pos_rank⟩)

/-- For a finitely primary submonoid `H`, `u ∈ H.unitZeroSubgroup` if and only if `(u, 0) ∈ H`. -/
theorem mem_unitZeroSubgroup_iff (hH : H.IsFinitelyPrimary α) {u : F₀} :
    u ∈ H.unitZeroSubgroup ↔ (u, 0) ∈ H :=
  ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, (hH.isAddUnit_iff_snd_eq_zero (x := ⟨(u, 0), h⟩)).mpr rfl⟩⟩

/-- A finitely primary submonoid is reduced (`Subsingleton (AddUnits H)`) if and only if
`H.unitZeroSubgroup = ⊥`. -/
theorem subsingleton_addUnits_iff (hH : H.IsFinitelyPrimary α) :
    Subsingleton (AddUnits H) ↔ H.unitZeroSubgroup = ⊥ := by
  constructor
  · intro _; rw [eq_bot_iff]; rintro u ⟨hmem, hunit⟩
    exact AddSubgroup.mem_bot.mpr (congrArg (fun x : H ↦ x.1.1) (isAddUnit_iff_eq_zero.mp hunit))
  · intro hbot
    refine Subsingleton.addUnits_of_isAddUnit fun x hx ↦ ?_
    have h0 : x.1.2 = 0 := (hH.isAddUnit_iff_snd_eq_zero).mp hx
    have hmem0 : (x.1.1, 0) ∈ H := (Prod.ext rfl h0.symm : (x.1.1, (0 : Fin s → ℕ)) = x.1) ▸ x.2
    have hu : x.1.1 ∈ H.unitZeroSubgroup := (hH.mem_unitZeroSubgroup_iff).mpr hmem0
    rw [hbot, AddSubgroup.mem_bot] at hu
    exact Subtype.ext (Prod.ext hu h0)

private def fstHom (H : AddSubmonoid (F₀ × (Fin s → ℕ))) : H →+ F₀ where
  toFun x := x.1.1
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def coordHom (j : Fin s) : H →+ ℕ where
  toFun x := x.1.2 j
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def coordSumHom (H : AddSubmonoid (F₀ × (Fin s → ℕ))) : H →+ ℕ where
  toFun x := ∑ i : Fin s, x.1.2 i
  map_zero' := by simp
  map_add' x y := by change ∑ i : Fin s, (x.1.2 i + y.1.2 i) = _; rw [Finset.sum_add_distrib]

private noncomputable def redNatHom (hH : H.IsFinitelyPrimary α) (φ : H →+ ℕ)
    (hφ : ∀ x : H, x.1.2 = 0 → φ x = 0) : ReducedAddMonoid H →+ ℕ :=
  (unitAddCon H).lift φ fun a b hab ↦ by
    obtain ⟨u, hu⟩ := unitAddCon_rel.mp hab
    have hu0 : φ (u : H) = 0 := hφ (u : H) ((hH.isAddUnit_iff_snd_eq_zero).mp u.isAddUnit)
    have hval := congrArg φ hu
    rw [map_add, hu0, add_zero] at hval; exact hval

private lemma mul_length_le_of_hom (hH : H.IsFinitelyPrimary α) (φ : H →+ ℕ)
    (hφ : ∀ x : H, x.1.2 = 0 → φ x = 0) {c : ℕ} (hc : ∀ a ∈ addAtomSet H, c ≤ φ a)
    {x : H} {z : AddFactorization H} (hz : z ∈ addFactorizationsOf x) :
    c * addFactorizationLength H z ≤ φ x := by
  let ψ := redNatHom hH φ hφ
  have hgen : ∀ w : AddFactorization H,
      c * addFactorizationLength H w ≤ ψ (addFactorizationMap H w) := fun w ↦ by
    refine w.induction (by simp) fun a n f _ _ ih ↦ ?_
    obtain ⟨a₀, ha₀⟩ := toReduced_surjective a.1
    have hca : c ≤ ψ a.1 := ha₀ ▸ hc a₀ (mem_addAtomSet_iff.mpr
      (addIrreducible_toReduced_iff.mp (ha₀ ▸ a.2)))
    rw [map_add (addFactorizationLength H), addFactorizationLength_single,
      map_add (addFactorizationMap H), addFactorizationMap_single,
      map_add ψ, map_nsmul ψ, smul_eq_mul]
    nlinarith
  have h := hgen z; rwa [mem_addFactorizationsOf_iff.mp hz] at h

private lemma apply_le_mul_length_of_hom (hH : H.IsFinitelyPrimary α) (φ : H →+ ℕ)
    (hφ : ∀ x : H, x.1.2 = 0 → φ x = 0) {d : ℕ} (hd : ∀ a ∈ addAtomSet H, φ a ≤ d)
    {x : H} {z : AddFactorization H} (hz : z ∈ addFactorizationsOf x) :
    φ x ≤ d * addFactorizationLength H z := by
  let ψ := redNatHom hH φ hφ
  have hgen : ∀ w : AddFactorization H,
      ψ (addFactorizationMap H w) ≤ d * addFactorizationLength H w := fun w ↦ by
    refine w.induction (by simp) fun a n f _ _ ih ↦ ?_
    obtain ⟨a₀, ha₀⟩ := toReduced_surjective a.1
    have hda : ψ a.1 ≤ d := ha₀ ▸ hd a₀ (mem_addAtomSet_iff.mpr
      (addIrreducible_toReduced_iff.mp (ha₀ ▸ a.2)))
    rw [map_add (addFactorizationLength H), addFactorizationLength_single,
      map_add (addFactorizationMap H), addFactorizationMap_single,
      map_add ψ, map_nsmul ψ, smul_eq_mul]
    nlinarith
  have h := hgen z; rwa [mem_addFactorizationsOf_iff.mp hz] at h

/-- Every finitely primary submonoid is a bounded factorization monoid (in particular, atomic). -/
theorem isBoundedFactorizationAddMonoid (hH : H.IsFinitelyPrimary α) :
    IsBoundedFactorizationAddMonoid H where
  exists_factorization x₀ hx₀ := by
    let i₀ : Fin s := ⟨0, hH.pos_rank⟩
    have hstrong : ∀ n : ℕ, ∀ x : H, coordSumHom H x = n → ¬ IsAddUnit x →
        (addFactorizationsOf x).Nonempty := by
      intro n; induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x hnx hx
        by_cases hirr : AddIrreducible x
        · rw [PaperLib.AddIrreducible.addFactorizationsOf_eq hirr]; exact Set.singleton_nonempty _
        · rw [addIrreducible_iff] at hirr; push Not at hirr
          obtain ⟨a, b, hab, ha, hb⟩ := hirr hx
          have hapos : 0 < coordSumHom H a := Nat.lt_of_lt_of_le
            (hH.one_le_snd_of_not_isAddUnit ha i₀) (Finset.single_le_sum
              (f := fun i : Fin s ↦ a.1.2 i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
          have hbpos : 0 < coordSumHom H b := Nat.lt_of_lt_of_le
            (hH.one_le_snd_of_not_isAddUnit hb i₀) (Finset.single_le_sum
              (f := fun i : Fin s ↦ b.1.2 i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
          have hsum : coordSumHom H a + coordSumHom H b = n := by rw [← map_add, ← hab, hnx]
          obtain ⟨za, hza⟩ := ih (coordSumHom H a) (by omega) a rfl ha
          obtain ⟨zb, hzb⟩ := ih (coordSumHom H b) (by omega) b rfl hb
          exact ⟨za + zb, hab ▸ add_mem_addFactorizationsOf_add hza hzb⟩
    exact hstrong (coordSumHom H x₀) x₀ rfl hx₀
  finite_lengths x := by
    refine (Set.finite_Iic (coordSumHom H x)).subset ?_
    intro n hn
    obtain ⟨z, hz, rfl⟩ := mem_addFactorizationLengths_iff.mp hn
    have hle := mul_length_le_of_hom hH (coordSumHom H) (fun _ h0 ↦ by simp [coordSumHom, h0])
      (c := 1) (fun a ha ↦ Nat.le_trans
        (hH.one_le_snd_of_not_isAddUnit (mem_addAtomSet_iff.mp ha).not_isAddUnit ⟨0, hH.pos_rank⟩)
        (Finset.single_le_sum (f := fun i : Fin s ↦ a.1.2 i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ (⟨0, hH.pos_rank⟩ : Fin s)))) hz
    simpa [Set.mem_Iic] using hle

/-- Every finitely primary submonoid is atomic. -/
theorem isAtomicAddMonoid (hH : H.IsFinitelyPrimary α) : IsAtomicAddMonoid H :=
  (hH.isBoundedFactorizationAddMonoid).toIsAtomicAddMonoid

/-! ### Elasticity Dichotomy, Finite Generation, and Rank-1 Formula -/

private lemma nsmul_mem_addFactorizationsOf {M : Type*} [AddCommMonoid M] {x : M}
    {z : AddFactorization M} (hz : z ∈ addFactorizationsOf x) (m : ℕ) :
    m • z ∈ addFactorizationsOf (m • x) := by
  induction m with
  | zero => simp [addFactorizationsOf_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul]; exact add_mem_addFactorizationsOf_add ih hz

private lemma nsmul_mem_addFactorizationLengths_of_addIrreducible {M : Type*} [AddCommMonoid M]
    {a : M} (ha : AddIrreducible a) (m : ℕ) : m ∈ addFactorizationLengths (m • a) := by
  obtain ⟨z, hz⟩ := (by
    rw [PaperLib.AddIrreducible.addFactorizationsOf_eq ha]
    exact Set.singleton_nonempty _ : (addFactorizationsOf a).Nonempty)
  rw [mem_addFactorizationLengths_iff]
  refine ⟨m • z, nsmul_mem_addFactorizationsOf hz m, ?_⟩
  have hmem : addFactorizationLength M z ∈ addFactorizationLengths a :=
    mem_addFactorizationLengths_iff.mpr ⟨z, hz, rfl⟩
  rw [PaperLib.AddIrreducible.addFactorizationLengths_eq ha, Set.mem_singleton_iff] at hmem
  simp [hmem]

/-- A finitely primary submonoid of rank `s ≥ 2` has infinite elasticity `monoidElasticity H = ⊤`,
witnessed by `(0, fun i ↦ if i = 0 then α * n else α) + (0, fun i ↦ if i = 0 then α else α * n)`.
-/
theorem monoidElasticity_eq_top_of_two_le (hH : H.IsFinitelyPrimary α) (hs : 2 ≤ s) :
    monoidElasticity H = ⊤ := by
  let _ : IsAtomicAddMonoid H := hH.isAtomicAddMonoid
  let i₀ : Fin s := ⟨0, hH.pos_rank⟩
  let i₁ : Fin s := ⟨1, hs⟩
  have hi₀₁ : i₁ ≠ i₀ := fun h ↦ by have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  let c : H := ⟨(0, fun _ ↦ α), hH.mem_of_le fun _ ↦ le_rfl⟩
  have hc_nu : ¬ IsAddUnit c := fun h ↦ by
    have hval := congrFun ((hH.isAddUnit_iff_snd_eq_zero).mp h) i₀
    change α = 0 at hval; have := hH.pos_exponent; omega
  obtain ⟨zc, hzc⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty c
  let k := addFactorizationLength H zc
  have hk_pos : 0 < k :=
    pos_of_mem_addFactorizationLengths hc_nu (mem_addFactorizationLengths_iff.mpr ⟨zc, hzc, rfl⟩)
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ((n + 1 : ℕ) : ENNReal) / ((2 * α : ℕ) : ENNReal) ≤ monoidElasticity H := by
    intro n hn
    let x : H := ⟨(0, fun i ↦ if i = i₀ then α * n else α), hH.mem_of_le fun i ↦ by
      split_ifs <;> nlinarith [hH.pos_exponent]⟩
    let y : H := ⟨(0, fun i ↦ if i = i₀ then α else α * n), hH.mem_of_le fun i ↦ by
      split_ifs <;> nlinarith [hH.pos_exponent]⟩
    have hx_nu : ¬ IsAddUnit x := fun h ↦ by
      have hval := congrFun ((hH.isAddUnit_iff_snd_eq_zero).mp h) i₁
      change (if i₁ = i₀ then α * n else α) = 0 at hval
      simp only [hi₀₁, ↓reduceIte] at hval; have := hH.pos_exponent; omega
    have hy_nu : ¬ IsAddUnit y := fun h ↦ by
      have hval := congrFun ((hH.isAddUnit_iff_snd_eq_zero).mp h) i₀
      change (if i₀ = i₀ then α else α * n) = 0 at hval
      simp only [↓reduceIte] at hval; have := hH.pos_exponent; omega
    obtain ⟨z₁, hz₁⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty x
    obtain ⟨z₂, hz₂⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty y
    let k₁ := addFactorizationLength H z₁
    let k₂ := addFactorizationLength H z₂
    have hk₁_pos : 0 < k₁ :=
      pos_of_mem_addFactorizationLengths hx_nu (mem_addFactorizationLengths_iff.mpr ⟨z₁, hz₁, rfl⟩)
    have hk₂_pos : 0 < k₂ :=
      pos_of_mem_addFactorizationLengths hy_nu (mem_addFactorizationLengths_iff.mpr ⟨z₂, hz₂, rfl⟩)
    have hk₁_le : k₁ ≤ α := by
      have hle := mul_length_le_of_hom hH (coordHom i₁) (fun _ h0 ↦ congrFun h0 i₁) (c := 1)
        (fun a ha ↦ hH.one_le_snd_of_not_isAddUnit (mem_addAtomSet_iff.mp ha).not_isAddUnit i₁)
        hz₁
      simpa [k₁, coordHom, x, hi₀₁] using hle
    have hk₂_le : k₂ ≤ α := by
      have hle := mul_length_le_of_hom hH (coordHom i₀) (fun _ h0 ↦ congrFun h0 i₀) (c := 1)
        (fun a ha ↦ hH.one_le_snd_of_not_isAddUnit (mem_addAtomSet_iff.mp ha).not_isAddUnit i₀)
        hz₂
      simpa [k₂, coordHom, y] using hle
    have hsum_eq : x + y = (n + 1) • c := by
      apply Subtype.ext; refine Prod.ext (by simp [x, y, c]) (funext fun i ↦ ?_)
      change (if i = i₀ then α * n else α) + (if i = i₀ then α else α * n) = (n + 1) * α
      split_ifs <;> ring
    have hlen_small : k₁ + k₂ ∈ addFactorizationLengths (x + y) :=
      add_mem_addFactorizationLengths_add (mem_addFactorizationLengths_iff.mpr ⟨z₁, hz₁, rfl⟩)
        (mem_addFactorizationLengths_iff.mpr ⟨z₂, hz₂, rfl⟩)
    have hlen_big : (n + 1) * k ∈ addFactorizationLengths (x + y) := by
      rw [hsum_eq, mem_addFactorizationLengths_iff]
      refine ⟨(n + 1) • zc, nsmul_mem_addFactorizationsOf hzc (n + 1), ?_⟩; simp [k]
    exact (ENNReal.div_le_div (by exact_mod_cast Nat.le_mul_of_pos_right (n + 1) hk_pos)
      (by exact_mod_cast (by omega : k₁ + k₂ ≤ 2 * α))).trans
      (div_le_monoidElasticity (by omega) hlen_small hlen_big)
  by_contra hne
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt hne
  have h2α : 0 < 2 * α := by have := hH.pos_exponent; omega
  have hMlt : (M : ENNReal) < ((M * (2 * α) + 2 : ℕ) : ENNReal) / ((2 * α : ℕ) : ENNReal) := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl (Nat.cast_ne_zero.mpr h2α.ne'))
      (Or.inl (ENNReal.natCast_ne_top (2 * α)))]
    exact_mod_cast (by omega : M * (2 * α) < M * (2 * α) + 2)
  exact not_lt_of_ge (hbound (M * (2 * α) + 1) (by omega)) (lt_trans hM hMlt)

/-- In a rank-1 finitely primary submonoid `H` of exponent `α`, every atom `a` has second
coordinate at most `2 * α - 1`. -/
theorem snd_le_of_addIrreducible_of_rank_one (hH : H.IsFinitelyPrimary α) (hs : s = 1) {a : H}
    (ha : AddIrreducible a) : a.1.2 ⟨0, hH.pos_rank⟩ ≤ 2 * α - 1 := by
  let i₀ : Fin s := ⟨0, hH.pos_rank⟩
  change a.1.2 i₀ ≤ 2 * α - 1
  by_contra hgt
  have hge : 2 * α ≤ a.1.2 i₀ := by omega
  let b₁ : H := ⟨(a.1.1, fun _ ↦ α), hH.mem_of_le fun _ ↦ le_rfl⟩
  let b₂ : H := ⟨(0, fun _ ↦ a.1.2 i₀ - α), hH.mem_of_le fun _ ↦ by omega⟩
  have hab : a = b₁ + b₂ := by
    apply Subtype.ext; refine Prod.ext (by simp [b₁, b₂]) (funext fun i ↦ ?_)
    rw [Fin.ext (by have := i.isLt; omega : i.1 = i₀.1)]
    change a.1.2 i₀ = α + (a.1.2 i₀ - α); have := hH.pos_exponent; omega
  rcases ha.isAddUnit_or_isAddUnit hab with hb₁ | hb₂
  · rw [hH.isAddUnit_iff_snd_eq_zero] at hb₁
    have hval := congrFun hb₁ i₀; change α = 0 at hval; have := hH.pos_exponent; omega
  · rw [hH.isAddUnit_iff_snd_eq_zero] at hb₂
    have hval := congrFun hb₂ i₀; change a.1.2 i₀ - α = 0 at hval; have := hH.pos_exponent; omega

private lemma monoidElasticity_le_div_of_bounds (hH : H.IsFinitelyPrimary α)
    {n_min n_max : ℕ} (hn_min : 0 < n_min) (hn_le : n_min ≤ n_max)
    (hmin : ∀ a ∈ addAtomSet H, n_min ≤ a.1.2 ⟨0, hH.pos_rank⟩)
    (hmax : ∀ a ∈ addAtomSet H, a.1.2 ⟨0, hH.pos_rank⟩ ≤ n_max) :
    monoidElasticity H ≤ (n_max : ENNReal) / (n_min : ENNReal) := by
  let i₀ : Fin s := ⟨0, hH.pos_rank⟩
  rw [monoidElasticity_le_iff]
  refine ⟨?_, fun x k l hk hkx hlx ↦ ?_⟩
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hn_min.ne'))
      (Or.inl (ENNReal.natCast_ne_top n_min)), one_mul]
    exact_mod_cast hn_le
  · obtain ⟨z₁, hz₁, rfl⟩ := mem_addFactorizationLengths_iff.mp hkx
    obtain ⟨z₂, hz₂, rfl⟩ := mem_addFactorizationLengths_iff.mp hlx
    have hb₁ := apply_le_mul_length_of_hom hH (coordHom i₀) (fun _ h0 ↦ congrFun h0 i₀) hmax hz₁
    have hb₂ := mul_length_le_of_hom hH (coordHom i₀) (fun _ h0 ↦ congrFun h0 i₀) hmin hz₂
    exact (nat_div_le_nat_div_iff hk hn_min).mpr (by nlinarith)

/-- When `s = 1`, a finitely primary submonoid of exponent `α` has elasticity at most
`2 * α - 1`. -/
theorem monoidElasticity_le (hH : H.IsFinitelyPrimary α) (hs : s = 1) :
    monoidElasticity H ≤ 2 * α - 1 := by
  have h1le : 1 ≤ 2 * α := by have := hH.pos_exponent; omega
  have hle := monoidElasticity_le_div_of_bounds hH zero_lt_one (by omega)
    (fun a ha ↦ hH.one_le_snd_of_not_isAddUnit (mem_addAtomSet_iff.mp ha).not_isAddUnit _)
    (fun a ha ↦ hH.snd_le_of_addIrreducible_of_rank_one hs (mem_addAtomSet_iff.mp ha))
  have hcast : ((2 * α - 1 : ℕ) : ENNReal) = 2 * (α : ENNReal) - 1 := by
    rw [ENNReal.natCast_sub]; push_cast; rfl
  simpa [hcast] using hle

/-- A finitely primary submonoid has finite elasticity if and only if its rank is `s = 1`. -/
theorem monoidElasticity_lt_top_iff (hH : H.IsFinitelyPrimary α) :
    monoidElasticity H < ⊤ ↔ s = 1 := by
  constructor
  · intro hlt; by_contra hne
    have hs2 : 2 ≤ s := by have := hH.pos_rank; omega
    rw [hH.monoidElasticity_eq_top_of_two_le hs2] at hlt; exact (lt_irrefl ⊤) hlt
  · rintro rfl
    exact lt_of_le_of_lt (hH.monoidElasticity_le rfl)
      (lt_of_le_of_lt tsub_le_self (ENNReal.mul_lt_top ENNReal.ofNat_lt_top
        (ENNReal.natCast_lt_top α)))

private lemma rank_eq_one_of_fg (hH : H.IsFinitelyPrimary α) [AddMonoid.FG H] : s = 1 := by
  by_contra hne; have hs2 : 2 ≤ s := by have := hH.pos_rank; omega
  obtain ⟨S, hS⟩ := AddMonoid.exists_of_isAddFG H
  let i₀ : Fin s := ⟨0, hH.pos_rank⟩; let i₁ : Fin s := ⟨1, hs2⟩
  have hi₀₁ : i₁ ≠ i₀ := fun h ↦ by have : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  let M : ℕ := S.sup (fun g ↦ g.1.2 i₁)
  let x : H := ⟨(0, fun i ↦ if i = i₀ then α else α * (M + 1)), hH.mem_of_le fun i ↦ by
    split_ifs <;> nlinarith [hH.pos_exponent]⟩
  obtain ⟨f, _, hf_sum⟩ := (AddSubmonoid.mem_closure_finset (s := S)).mp
    (hS ▸ AddSubmonoid.mem_top x)
  have hf_sum_i₀ : ∑ g ∈ S, f g * g.1.2 i₀ = α := by
    simpa [map_sum, map_nsmul, coordHom, smul_eq_mul, x] using congrArg (coordHom i₀) hf_sum
  have hf_sum_i₁ : ∑ g ∈ S, f g * g.1.2 i₁ = α * (M + 1) := by
    simpa [map_sum, map_nsmul, coordHom, smul_eq_mul, x, hi₀₁] using congrArg (coordHom i₁) hf_sum
  have hle_sum : ∑ g ∈ S, f g * g.1.2 i₁ ≤ (∑ g ∈ S, f g * g.1.2 i₀) * M := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun g hg ↦ ?_
    by_cases hgu : IsAddUnit g
    · simp [(hH.isAddUnit_iff_snd_eq_zero).mp hgu]
    · have hg₀ : 1 ≤ g.1.2 i₀ := hH.one_le_snd_of_not_isAddUnit hgu i₀
      have hg₁ : g.1.2 i₁ ≤ M := Finset.le_sup (f := fun g : H ↦ g.1.2 i₁) hg
      exact (Nat.mul_le_mul_left (f g) hg₁).trans
        (Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right (f g) hg₀))
  rw [hf_sum_i₁, hf_sum_i₀] at hle_sum; have := hH.pos_exponent; nlinarith

private lemma finite_quotient_of_fg (hH : H.IsFinitelyPrimary α) [AddMonoid.FG H] :
    Finite (F₀ ⧸ H.unitZeroSubgroup) := by
  classical
  obtain ⟨S, hS⟩ := AddMonoid.exists_of_isAddFG H
  let i₀ : Fin s := ⟨0, hH.pos_rank⟩
  let S_nu : Finset H := S.filter (fun g ↦ ¬ IsAddUnit g)
  let φ : (S_nu → Fin (α + 1)) → F₀ ⧸ H.unitZeroSubgroup := fun c ↦
    QuotientAddGroup.mk (∑ g : S_nu, (c g : ℕ) • g.1.1.1)
  refine Finite.of_surjective φ fun q ↦ ?_
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective H.unitZeroSubgroup q
  let x : H := ⟨(u, fun _ ↦ α), hH.mem_of_le fun _ ↦ le_rfl⟩
  obtain ⟨f, _, hf_sum⟩ := (AddSubmonoid.mem_closure_finset (s := S)).mp
    (hS ▸ AddSubmonoid.mem_top x)
  have hcoord : ∑ g ∈ S, f g * g.1.2 i₀ = α := by
    simpa [map_sum, map_nsmul, coordHom, smul_eq_mul, x] using congrArg (coordHom i₀) hf_sum
  have hfg_le : ∀ g ∈ S_nu, f g < α + 1 := fun g hg ↦ by
    have h1 := hH.one_le_snd_of_not_isAddUnit (Finset.mem_filter.mp hg).2 i₀
    have hle := Finset.single_le_sum (f := fun h : H ↦ f h * h.1.2 i₀)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mp hg).1
    nlinarith
  refine ⟨fun g ↦ ⟨f g.1, hfg_le g.1 g.2⟩, ?_⟩
  change QuotientAddGroup.mk (∑ g : S_nu, f g.1 • g.1.1.1) = QuotientAddGroup.mk u
  rw [QuotientAddGroup.eq]
  have hu_eq : ∑ g ∈ S, f g • g.1.1 = u := by
    simpa [map_sum, map_nsmul, fstHom] using congrArg (fstHom H) hf_sum
  have hsplit : ∑ g ∈ S, f g • g.1.1 =
      (∑ g ∈ S.filter (fun g ↦ IsAddUnit g), f g • g.1.1) + (∑ g ∈ S_nu, f g • g.1.1) := by
    simpa [S_nu] using (Finset.sum_filter_add_sum_filter_not S (fun g ↦ IsAddUnit g)
      (fun g ↦ f g • g.1.1)).symm
  have hunit_sum : (∑ g ∈ S.filter (fun g ↦ IsAddUnit g), f g • g.1.1) ∈ H.unitZeroSubgroup :=
    AddSubgroup.sum_mem _ fun g hg ↦ AddSubgroup.nsmul_mem _ ((hH.mem_unitZeroSubgroup_iff).mpr
      (by rw [← (hH.isAddUnit_iff_snd_eq_zero).mp (Finset.mem_filter.mp hg).2]; exact g.2)) _
  rw [Finset.sum_coe_sort S_nu (fun g ↦ f g • g.1.1)]
  have hdiff : -(∑ g ∈ S_nu, f g • g.1.1) + u =
      ∑ g ∈ S.filter (fun g ↦ IsAddUnit g), f g • g.1.1 := by rw [← hu_eq, hsplit]; abel
  rwa [hdiff]

private lemma fg_unitZeroSubgroup_of_fg (hH : H.IsFinitelyPrimary α) [AddMonoid.FG H] :
    AddMonoid.FG H.unitZeroSubgroup := by
  classical
  obtain ⟨S, hS⟩ := AddMonoid.exists_of_isAddFG H
  let i₀ : Fin s := ⟨0, hH.pos_rank⟩
  let S_u : Finset H := S.filter (fun g ↦ IsAddUnit g)
  let toU : H → H.unitZeroSubgroup := fun g ↦
    if hg : IsAddUnit g then ⟨g.1.1, (hH.mem_unitZeroSubgroup_iff).mpr
      (by rw [← (hH.isAddUnit_iff_snd_eq_zero).mp hg]; exact g.2)⟩ else 0
  have htoU : ∀ g ∈ S_u, (toU g : F₀) = g.1.1 := fun g hg ↦ by
    simp [toU, (Finset.mem_filter.mp hg).2]
  rw [AddMonoid.fg_iff]
  refine ⟨↑(S_u.image toU), eq_top_iff.mpr fun u _ ↦ ?_, (S_u.image toU).finite_toSet⟩
  let x : H := ⟨(u.1, 0), (hH.mem_unitZeroSubgroup_iff).mp u.2⟩
  obtain ⟨f, _, hf_sum⟩ := (AddSubmonoid.mem_closure_finset (s := S)).mp
    (hS ▸ AddSubmonoid.mem_top x)
  have hcoord : ∑ g ∈ S, f g * g.1.2 i₀ = 0 := by
    simpa [map_sum, map_nsmul, coordHom, smul_eq_mul, x] using congrArg (coordHom i₀) hf_sum
  have hfg0 : ∀ g ∈ S, ¬ IsAddUnit g → f g = 0 := fun g hg hgnu ↦ by
    have h1 := hH.one_le_snd_of_not_isAddUnit hgnu i₀
    have hsingle := Finset.single_le_sum (f := fun h : H ↦ f h * h.1.2 i₀)
      (fun _ _ ↦ Nat.zero_le _) hg
    nlinarith
  have hu_eq : u = ∑ g ∈ S_u, f g • toU g := by
    apply Subtype.ext
    have hsum1 : u.1 = ∑ g ∈ S, f g • g.1.1 := by
      simpa [map_sum, map_nsmul, fstHom, x] using (congrArg (fstHom H) hf_sum).symm
    have hsplit : ∑ g ∈ S, f g • g.1.1 =
        (∑ g ∈ S_u, f g • g.1.1) + ∑ g ∈ S.filter (fun g ↦ ¬ IsAddUnit g), f g • g.1.1 := by
      simpa [S_u] using (Finset.sum_filter_add_sum_filter_not S (fun g ↦ IsAddUnit g)
        (fun g ↦ f g • g.1.1)).symm
    have hzero : ∑ g ∈ S.filter (fun g ↦ ¬ IsAddUnit g), f g • g.1.1 = 0 :=
      Finset.sum_eq_zero fun g hg ↦ by
        rw [hfg0 g (Finset.mem_filter.mp hg).1 (Finset.mem_filter.mp hg).2, zero_nsmul]
    rw [hsplit, hzero, add_zero] at hsum1
    rw [hsum1]
    change ∑ g ∈ S_u, f g • g.1.1 = H.unitZeroSubgroup.subtype (∑ g ∈ S_u, f g • toU g)
    rw [map_sum]
    exact Finset.sum_congr rfl fun g hg ↦ by
      rw [map_nsmul, AddSubgroup.coe_subtype, htoU g hg]
  rw [hu_eq]
  exact AddSubmonoid.sum_mem _ fun g hg ↦
    AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Finset.mem_image_of_mem _ hg)) _

private lemma fg_of_rank_one_of_finite_quotient (hH : H.IsFinitelyPrimary α) (hs : s = 1)
    [Finite (F₀ ⧸ H.unitZeroSubgroup)] [AddMonoid.FG H.unitZeroSubgroup] :
    AddMonoid.FG H := by
  subst hs
  classical
  cases nonempty_fintype (F₀ ⧸ H.unitZeroSubgroup)
  obtain ⟨S_u, hS_u⟩ := AddMonoid.exists_of_isAddFG H.unitZeroSubgroup
  let G_u : Finset H := S_u.image fun u ↦ ⟨(u.1, 0), (hH.mem_unitZeroSubgroup_iff).mp u.2⟩
  let P_ok := ((Finset.univ : Finset (F₀ ⧸ H.unitZeroSubgroup)) ×ˢ Finset.Ico 1 (2 * α)).filter
    fun p ↦ ∃ v : F₀, QuotientAddGroup.mk v = p.1 ∧ (v, fun _ ↦ p.2) ∈ H
  choose! v hv_q hv_mem using fun p (hp : p ∈ P_ok) ↦ (Finset.mem_filter.mp hp).2
  let G_k : Finset H := P_ok.attach.image fun p ↦ ⟨(v p.1, fun _ ↦ p.1.2), hv_mem p.1 p.2⟩
  rw [AddMonoid.fg_iff]
  refine ⟨↑(G_u ∪ G_k), eq_top_iff.mpr ?_, (G_u ∪ G_k).finite_toSet⟩
  have hunit_mem : ∀ u : H.unitZeroSubgroup,
      (⟨(u.1, 0), (hH.mem_unitZeroSubgroup_iff).mp u.2⟩ : H) ∈
        AddSubmonoid.closure (↑(G_u ∪ G_k) : Set H) := fun u ↦
    AddSubmonoid.closure_induction
      (motive := fun w _ ↦ (⟨(w.1, 0), (hH.mem_unitZeroSubgroup_iff).mp w.2⟩ : H) ∈
        AddSubmonoid.closure (↑(G_u ∪ G_k) : Set H))
      (fun w hw ↦ AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left G_k
        (Finset.mem_image_of_mem _ hw))))
      (AddSubmonoid.zero_mem _) (fun _ _ _ _ iha ihb ↦ AddSubmonoid.add_mem _ iha ihb)
      (hS_u ▸ AddSubmonoid.mem_top u)
  have hstrong : ∀ n : ℕ, ∀ x : H, x.1.2 0 = n →
      x ∈ AddSubmonoid.closure (↑(G_u ∪ G_k) : Set H) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxn
      by_cases hn0 : n = 0
      · have hx0 : x.1.2 = 0 := by ext i; simp [Fin.eq_zero i, hxn, hn0]
        have hx_u : x.1.1 ∈ H.unitZeroSubgroup :=
          (hH.mem_unitZeroSubgroup_iff).mpr (by rw [← hx0]; exact x.2)
        have hxeq : x = ⟨(x.1.1, 0), (hH.mem_unitZeroSubgroup_iff).mp hx_u⟩ :=
          Subtype.ext (Prod.ext rfl hx0)
        rw [hxeq]; exact hunit_mem ⟨x.1.1, hx_u⟩
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        by_cases hlt : n < 2 * α
        · let p0 : (F₀ ⧸ H.unitZeroSubgroup) × ℕ := (QuotientAddGroup.mk x.1.1, n)
          have hx_fun : (fun _ : Fin 1 ↦ n) = x.1.2 := by ext i; simp [Fin.eq_zero i, hxn]
          have hp0_mem : p0 ∈ P_ok := Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mpr ⟨hn1, hlt⟩⟩,
              ⟨x.1.1, rfl, by rw [hx_fun]; exact x.2⟩⟩
          have hdiff : x.1.1 - v p0 ∈ H.unitZeroSubgroup := by
            have hq := QuotientAddGroup.eq.mp (hv_q p0 hp0_mem)
            simpa [p0, sub_eq_add_neg, add_comm] using hq
          let w : H := ⟨(x.1.1 - v p0, 0), (hH.mem_unitZeroSubgroup_iff).mp hdiff⟩
          let g : H := ⟨(v p0, fun _ ↦ n), hv_mem p0 hp0_mem⟩
          have hxg : x = w + g := Subtype.ext (Prod.ext (by simp [w, g])
            (funext fun i ↦ by simp [Fin.eq_zero i, hxn, w, g]))
          rw [hxg]
          refine AddSubmonoid.add_mem _ (hunit_mem ⟨x.1.1 - v p0, hdiff⟩) ?_
          exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right G_u
            (Finset.mem_image.mpr ⟨⟨p0, hp0_mem⟩, Finset.mem_attach _ _, rfl⟩)))
        · have hge : 2 * α ≤ n := Nat.le_of_not_lt hlt
          let y₁ : H := ⟨(0, fun _ ↦ α), hH.mem_of_le fun _ ↦ le_rfl⟩
          let y₂ : H := ⟨(x.1.1, fun _ ↦ n - α), hH.mem_of_le fun _ ↦ by omega⟩
          have hxy : x = y₁ + y₂ := Subtype.ext (Prod.ext (by simp [y₁, y₂]) (funext fun i ↦ by
            rw [Fin.eq_zero i, hxn]; change n = α + (n - α); omega))
          have := hH.pos_exponent; rw [hxy]
          exact AddSubmonoid.add_mem _ (ih α (by omega) y₁ rfl) (ih (n - α) (by omega) y₂ rfl)
  exact fun x _ ↦ hstrong (x.1.2 0) x rfl

/-- Characterization of finite generation for arbitrary finitely primary submonoids. -/
theorem fg_iff (hH : H.IsFinitelyPrimary α) :
    AddMonoid.FG H ↔
      s = 1 ∧ Finite (F₀ ⧸ H.unitZeroSubgroup) ∧ AddMonoid.FG H.unitZeroSubgroup :=
  ⟨fun _ ↦ ⟨hH.rank_eq_one_of_fg, hH.finite_quotient_of_fg, hH.fg_unitZeroSubgroup_of_fg⟩,
    fun ⟨hs, _, _⟩ ↦ hH.fg_of_rank_one_of_finite_quotient hs⟩

/-- A reduced (`Subsingleton (AddUnits H)`) finitely primary submonoid is finitely generated if
and only if `s = 1` and `F₀` is finite. -/
theorem fg_iff_of_subsingleton_addUnits [Subsingleton (AddUnits H)]
    (hH : H.IsFinitelyPrimary α) :
    AddMonoid.FG H ↔ s = 1 ∧ Finite F₀ := by
  rw [hH.fg_iff, hH.subsingleton_addUnits_iff.mp inferInstance]
  have hequiv : (F₀ ⧸ (⊥ : AddSubgroup F₀)) ≃+ F₀ := QuotientAddGroup.quotientBot
  have hfin_iff : Finite (F₀ ⧸ (⊥ : AddSubgroup F₀)) ↔ Finite F₀ :=
    ⟨fun _ ↦ Finite.of_equiv _ hequiv.toEquiv, fun _ ↦ Finite.of_equiv _ hequiv.symm.toEquiv⟩
  have hfg_bot : AddMonoid.FG (⊥ : AddSubgroup F₀) := AddMonoid.fg_of_finite
  simp only [hfin_iff, hfg_bot, and_true]

/-- Elasticity formula for rank-1 finitely primary submonoids with finite unit-coset quotient
`F₀ ⧸ H.unitZeroSubgroup`: if every atom `a ∈ addAtomSet H` satisfies
`n_min ≤ a.1.2 0 ≤ n_max` with both bounds attained, then
`monoidElasticity H = (n_max : ENNReal) / (n_min : ENNReal)`. -/
theorem monoidElasticity_eq_div_of_finite_quotient {H : AddSubmonoid (F₀ × (Fin 1 → ℕ))}
    (hH : H.IsFinitelyPrimary α) [Finite (F₀ ⧸ H.unitZeroSubgroup)] {n_min n_max : ℕ}
    (hmin : ∀ a ∈ addAtomSet H, n_min ≤ a.1.2 0)
    (hmax : ∀ a ∈ addAtomSet H, a.1.2 0 ≤ n_max)
    (hat_min : ∃ a ∈ addAtomSet H, a.1.2 0 = n_min)
    (hat_max : ∃ a ∈ addAtomSet H, a.1.2 0 = n_max) :
    monoidElasticity H = (n_max : ENNReal) / (n_min : ENNReal) := by
  obtain ⟨a₁, ha₁_mem, ha₁_eq⟩ := hat_min
  obtain ⟨a₂, ha₂_mem, ha₂_eq⟩ := hat_max
  have ha₁_irr : AddIrreducible a₁ := mem_addAtomSet_iff.mp ha₁_mem
  have ha₂_irr : AddIrreducible a₂ := mem_addAtomSet_iff.mp ha₂_mem
  have hn_min_pos : 0 < n_min := by
    rw [← ha₁_eq]; exact hH.one_le_snd_of_not_isAddUnit ha₁_irr.not_isAddUnit 0
  have hn_le : n_min ≤ n_max := by rw [← ha₁_eq]; exact hmax a₁ ha₁_mem
  apply le_antisymm (monoidElasticity_le_div_of_bounds hH hn_min_pos hn_le hmin hmax)
  let m := Nat.card (F₀ ⧸ H.unitZeroSubgroup)
  have hm_pos : 0 < m := Nat.card_pos
  have hq₁ : m • QuotientAddGroup.mk' H.unitZeroSubgroup a₁.1.1 = 0 := card_nsmul_eq_zero'
  have hq₂ : m • QuotientAddGroup.mk' H.unitZeroSubgroup a₂.1.1 = 0 := card_nsmul_eq_zero'
  have hq_eq : (m * n_max) • QuotientAddGroup.mk' H.unitZeroSubgroup a₁.1.1 =
      (m * n_min) • QuotientAddGroup.mk' H.unitZeroSubgroup a₂.1.1 := by
    rw [mul_nsmul, hq₁, smul_zero, mul_nsmul, hq₂, smul_zero]
  rw [← map_nsmul, ← map_nsmul] at hq_eq
  have hdiff : -((m * n_max) • a₁.1.1) + (m * n_min) • a₂.1.1 ∈ H.unitZeroSubgroup :=
    QuotientAddGroup.eq.mp hq_eq
  let u_diff : H := ⟨(-((m * n_max) • a₁.1.1) + (m * n_min) • a₂.1.1, 0),
    (hH.mem_unitZeroSubgroup_iff).mp hdiff⟩
  have hu_diff : IsAddUnit u_diff := (hH.isAddUnit_iff_snd_eq_zero).mpr rfl
  have hrel : (m * n_max) • a₁ + u_diff = (m * n_min) • a₂ := by
    apply Subtype.ext
    refine Prod.ext (by change (m * n_max) • a₁.1.1 + (-((m * n_max) • a₁.1.1) +
      (m * n_min) • a₂.1.1) = (m * n_min) • a₂.1.1; abel) (funext fun i ↦ ?_)
    rw [Fin.eq_zero i]; change (m * n_max) * a₁.1.2 0 + 0 = (m * n_min) * a₂.1.2 0
    rw [ha₁_eq, ha₂_eq, add_zero, mul_assoc, mul_assoc, mul_comm n_max n_min]
  have hred_eq : toReduced ((m * n_max) • a₁) = toReduced ((m * n_min) • a₂) :=
    toReduced_eq_iff.mpr ⟨hu_diff.addUnit, by simpa [IsAddUnit.addUnit_spec] using hrel⟩
  have hlen₁ := nsmul_mem_addFactorizationLengths_of_addIrreducible ha₁_irr (m * n_max)
  have hlen₂ : m * n_min ∈ addFactorizationLengths ((m * n_max) • a₁) := by
    have h2 := nsmul_mem_addFactorizationLengths_of_addIrreducible ha₂_irr (m * n_min)
    rwa [← addFactorizationLengths_toReduced, ← hred_eq, addFactorizationLengths_toReduced] at h2
  have hdiv_le := div_le_monoidElasticity (Nat.mul_pos hm_pos hn_min_pos) hlen₂ hlen₁
  have hcancel : ((m * n_max : ℕ) : ENNReal) / ((m * n_min : ℕ) : ENNReal) =
      (n_max : ENNReal) / (n_min : ENNReal) := by
    push_cast
    exact ENNReal.mul_div_mul_left (n_max : ENNReal) (n_min : ENNReal)
      (Nat.cast_ne_zero.mpr hm_pos.ne') (ENNReal.natCast_ne_top m)
  rwa [← hcancel]

/-- Elasticity formula for finitely generated rank-1 finitely primary submonoids. -/
theorem monoidElasticity_eq_div {H : AddSubmonoid (F₀ × (Fin 1 → ℕ))}
    (hH : H.IsFinitelyPrimary α) [AddMonoid.FG H] {n_min n_max : ℕ}
    (hmin : ∀ a ∈ addAtomSet H, n_min ≤ a.1.2 0)
    (hmax : ∀ a ∈ addAtomSet H, a.1.2 0 ≤ n_max)
    (hat_min : ∃ a ∈ addAtomSet H, a.1.2 0 = n_min)
    (hat_max : ∃ a ∈ addAtomSet H, a.1.2 0 = n_max) :
    monoidElasticity H = (n_max : ENNReal) / (n_min : ENNReal) := by
  have _ : Finite (F₀ ⧸ H.unitZeroSubgroup) := hH.finite_quotient_of_fg
  exact hH.monoidElasticity_eq_div_of_finite_quotient hmin hmax hat_min hat_max

/-- Elasticity formula for rank-1 finitely primary submonoids over a finite group `F₀`. -/
theorem monoidElasticity_eq_div_of_finite {H : AddSubmonoid (F₀ × (Fin 1 → ℕ))}
    (hH : H.IsFinitelyPrimary α) [Finite F₀] {n_min n_max : ℕ}
    (hmin : ∀ a ∈ addAtomSet H, n_min ≤ a.1.2 0)
    (hmax : ∀ a ∈ addAtomSet H, a.1.2 0 ≤ n_max)
    (hat_min : ∃ a ∈ addAtomSet H, a.1.2 0 = n_min)
    (hat_max : ∃ a ∈ addAtomSet H, a.1.2 0 = n_max) :
    monoidElasticity H = (n_max : ENNReal) / (n_min : ENNReal) := by
  have _ : Finite (F₀ ⧸ H.unitZeroSubgroup) :=
    Finite.of_surjective _ (QuotientAddGroup.mk'_surjective H.unitZeroSubgroup)
  exact hH.monoidElasticity_eq_div_of_finite_quotient hmin hmax hat_min hat_max

end IsFinitelyPrimary

end FinitelyPrimary

end AddSubmonoid

/-! ### Concrete Elasticity Witnesses -/

namespace AddCommMonoid

/-- The natural numbers `ℕ` have elasticity `1`. -/
theorem monoidElasticity_nat : monoidElasticity ℕ = 1 := by
  rw [monoidElasticity_eq_one_iff]
  intro x k l _ hkx hlx
  obtain ⟨z₁, hz₁, rfl⟩ := mem_addFactorizationLengths_iff.mp hkx
  obtain ⟨z₂, hz₂, rfl⟩ := mem_addFactorizationLengths_iff.mp hlx
  rw [IsUniqueFactorizationAddMonoid.subsingleton_factorizations x hz₂ hz₁]

/-- The numerical cusp submonoid `⟨2, 3⟩_ℕ` has elasticity `3 / 2`. -/
theorem monoidElasticity_cuspSubmonoid :
    monoidElasticity AffineAddMonoid.cuspSubmonoid = 3 / 2 := by
  have _ : AddMonoid.FG AffineAddMonoid.cuspSubmonoid := AffineAddMonoid.instFGCuspSubmonoid
  let H : AddSubmonoid (Unit × (Fin 1 → ℕ)) :=
    { carrier := {p | p.2 0 ∈ AffineAddMonoid.cuspSubmonoid}
      zero_mem' := by simp [AffineAddMonoid.mem_cuspSubmonoid_iff]
      add_mem' := fun ha hb ↦ AffineAddMonoid.cuspSubmonoid.add_mem ha hb }
  let e : AffineAddMonoid.cuspSubmonoid ≃+ H :=
    { toFun := fun n ↦ ⟨((), fun _ ↦ n.1), n.2⟩
      invFun := fun p ↦ ⟨p.1.2 0, p.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (funext fun i ↦ by rw [Fin.eq_zero i]))
      map_add' := fun _ _ ↦ rfl }
  have hH : H.IsFinitelyPrimary 2 := by
    refine ⟨by omega, by omega, fun x hx i ↦ ?_, fun _ f hf ↦ ?_⟩
    · rw [Fin.eq_zero i]; by_contra hlt
      have hx0 : x.1.2 0 = 0 := by omega
      exact hx ((Subtype.ext (Prod.ext rfl (funext fun j ↦ by
        rw [Fin.eq_zero j]; exact hx0)) : x = 0) ▸ isAddUnit_zero)
    · change f 0 ∈ AffineAddMonoid.cuspSubmonoid
      rw [AffineAddMonoid.mem_cuspSubmonoid_iff]; have h2 := hf 0; omega
  have ha_iff : ∀ a ∈ addAtomSet H, a.1.2 0 = 2 ∨ a.1.2 0 = 3 := by
    intro a ha
    have hmem := AffineAddMonoid.mem_hilbertBasis_iff.mpr ((mem_addAtomSet_iff.mp ha).map e.symm)
    rw [AffineAddMonoid.hilbertBasis_cuspSubmonoid] at hmem
    rcases Finset.mem_insert.mp hmem with h2 | h3
    · exact Or.inl (congrArg (fun z : AffineAddMonoid.cuspSubmonoid ↦ z.1) h2)
    · exact Or.inr (congrArg (fun z : AffineAddMonoid.cuspSubmonoid ↦ z.1)
        (Finset.mem_singleton.mp h3))
  have ha₂ : e ⟨2, by simp⟩ ∈ addAtomSet H := by
    rw [mem_addAtomSet_iff]
    exact (AffineAddMonoid.mem_hilbertBasis_iff.mp (by
      rw [AffineAddMonoid.hilbertBasis_cuspSubmonoid]; simp)).map e
  have ha₃ : e ⟨3, by simp⟩ ∈ addAtomSet H := by
    rw [mem_addAtomSet_iff]
    exact (AffineAddMonoid.mem_hilbertBasis_iff.mp (by
      rw [AffineAddMonoid.hilbertBasis_cuspSubmonoid]; simp)).map e
  rw [e.monoidElasticity_congr]
  refine hH.monoidElasticity_eq_div_of_finite (n_min := 2) (n_max := 3)
    (fun a ha ↦ by rcases ha_iff a ha with h | h <;> omega)
    (fun a ha ↦ by rcases ha_iff a ha with h | h <;> omega)
    ⟨e ⟨2, by simp⟩, ha₂, rfl⟩ ⟨e ⟨3, by simp⟩, ha₃, rfl⟩

end AddCommMonoid
