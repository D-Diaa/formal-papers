module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Mumford Theta Groups, Weil Sets, and Normalization Theory

This module develops the algebraic core of Mumford's theory of theta groups and Shepherd-Barron's
normal Weil sets over arbitrary commutative groups, using canonical Mathlib carriers directly:

1. **Theta groups as semidirect-product central extensions (`AlgebraicGeometry.ThetaGroup`)**:
   Given an additive commutative group `A` acting on a multiplicative commutative group `F` by
   group automorphisms via `tr : Multiplicative A →* MulAut F` (representing translation pullbacks
   `T_P^*` on rational functions), we define the theta group law
   `(P, f_P) * (Q, f_Q) = (P + Q, f_P * T_P^* f_Q)` directly as a genuine `Group` structure on
   `ThetaGroup tr`, construct its central subgroup embedding `K →* ThetaGroup tr`, characterize
   the subgroup `thetaDivisorSubgroup` of pairs `(P, f_P)` with `divMap f_P = N • (divTr P W - W)`,
   and identify the commutator `[(P, f_P), (Q, f_Q)]` with the Weil pairing `e_N(P, Q)`.
2. **2-Cocycles, Weil Pairings, and Normal Weil Sets**:
   We define `IsGroupTwoCocycle`, the induced cocycle `weilCocycleRatio`, the alternating
   bimultiplicative commutator pairing `weilPairingFromCocycle`, normal Weil sets `IsNormalWeilSet`
   and rescaling normalizations `IsWeilNormalization`, and the Shepherd-Barron cocycle
   `normalizationCocycle`.
3. **Shepherd-Barron Normalization Algorithm & Symmetric Character Rigidity**:
   We prove the telescoping $N$-th power formula `normalization_pow_torsion_eq_prod_Ico`, cyclic
   and multi-generator recursion laws, associativity consistency from the $2$-cocycle condition,
   symmetric normalization uniqueness for odd $N$ and $\pm 1$ ambiguity for even $N$, and the
   character torsor classification on normal Weil sets.
4. **Canonical Bilinear Pairings**:
   We define `symplecticBasisPairing`, `symplecticBasisPairingZMod`, and `oddHalfExponentPairing`
   (`e_N(P, Q)^((N + 1) / 2)`), proving bimultiplicativity and exact Weil-pairing splitting.

## Main declarations

- `AlgebraicGeometry.ThetaGroup`: bundled element `(P, f_P)` of Mumford's theta group with genuine
  `Group` instance for `tr : Multiplicative A →* MulAut F`.
- `AlgebraicGeometry.IsThetaDivisorElem`, `AlgebraicGeometry.thetaDivisorSubgroup`: membership
  predicate and `Subgroup (ThetaGroup tr)` for $\mathscr{G}(\mathcal{L})$.
- `AlgebraicGeometry.IsGroupTwoCocycle`, `AlgebraicGeometry.weilCocycleRatio`,
  `AlgebraicGeometry.weilPairingFromCocycle`, `AlgebraicGeometry.IsNormalWeilSet`,
  `AlgebraicGeometry.IsWeilNormalization`, `AlgebraicGeometry.normalizationCocycle`.
- `AlgebraicGeometry.normalization_pow_torsion_eq_prod_Ico`,
  `AlgebraicGeometry.odd_exponent_normalization_unique`,
  `AlgebraicGeometry.isNormalWeilSet_mul_iff_map_add`.
- `AlgebraicGeometry.symplecticBasisPairing`, `AlgebraicGeometry.symplecticBasisPairingZMod`,
  `AlgebraicGeometry.oddHalfExponentPairing`.
-/

public section

namespace AlgebraicGeometry

open scoped BigOperators

/-! ### Mumford's Theta Group and Central Extension -/

section ThetaGroupSection

variable {A F K DivA : Type*} [AddCommGroup A] [CommGroup F] [CommGroup K] [AddCommGroup DivA]

/-- An element `(P, f_P)` of the ambient Mumford theta group associated to a translation pullback
action `tr : Multiplicative A →* MulAut F`, equipped with the twisted product
`(P, f_P) * (Q, f_Q) = (P + Q, f_P * T_P^*(f_Q))`. -/
@[ext]
structure ThetaGroup (tr : Multiplicative A →* MulAut F) where
  /-- The translation point `P ∈ A`. -/
  point : A
  /-- The rational function component `f_P ∈ F`. -/
  func : F

namespace ThetaGroup

variable {tr : Multiplicative A →* MulAut F}

/-- Unfolding identity for the translation pullback action `tr (Multiplicative.ofAdd P) f`. -/
@[grind =]
lemma tr_zero (f : F) : tr (Multiplicative.ofAdd (0 : A)) f = f := by
  simp

/-- Composition law for the translation pullback action: `T_{P+Q}^* f = T_P^* (T_Q^* f)`. -/
@[grind =]
lemma tr_add (P Q : A) (f : F) :
    tr (Multiplicative.ofAdd (P + Q)) f =
      tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd Q) f) := by
  rw [ofAdd_add, map_mul, MulAut.mul_apply]

/-- Inversion law for the translation pullback action: `T_{-P}^* (T_P^* f) = f`. -/
@[grind =]
lemma tr_neg_tr (P : A) (f : F) :
    tr (Multiplicative.ofAdd (-P)) (tr (Multiplicative.ofAdd P) f) = f := by
  rw [← tr_add, neg_add_cancel, tr_zero]

/-- Right inversion law for the translation pullback action: `T_P^* (T_{-P}^* f) = f`. -/
@[grind =]
lemma tr_tr_neg (P : A) (f : F) :
    tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd (-P)) f) = f := by
  rw [← tr_add, add_neg_cancel, tr_zero]

/-- Genuine `Group` structure on Mumford's ambient theta group `ThetaGroup tr` with
`(P, f_P) * (Q, f_Q) = (P + Q, f_P * T_P^*(f_Q))`, identity `(0, 1)`, and inverse
`(P, f_P)⁻¹ = (-P, T_{-P}^*(f_P⁻¹))`. -/
instance instGroup : Group (ThetaGroup tr) where
  mul x y := ⟨x.point + y.point, x.func * tr (Multiplicative.ofAdd x.point) y.func⟩
  one := ⟨0, 1⟩
  inv x := ⟨-x.point, tr (Multiplicative.ofAdd (-x.point)) x.func⁻¹⟩
  mul_assoc x y z := by
    apply ThetaGroup.ext
    · exact add_assoc x.point y.point z.point
    · change x.func * tr (Multiplicative.ofAdd x.point) y.func *
          tr (Multiplicative.ofAdd (x.point + y.point)) z.func =
        x.func * tr (Multiplicative.ofAdd x.point)
          (y.func * tr (Multiplicative.ofAdd y.point) z.func)
      rw [map_mul, tr_add, mul_assoc]
  one_mul x := by
    apply ThetaGroup.ext
    · exact zero_add x.point
    · change 1 * tr (Multiplicative.ofAdd (0 : A)) x.func = x.func
      rw [tr_zero, one_mul]
  mul_one x := by
    apply ThetaGroup.ext
    · exact add_zero x.point
    · change x.func * tr (Multiplicative.ofAdd x.point) 1 = x.func
      rw [map_one, mul_one]
  inv_mul_cancel x := by
    apply ThetaGroup.ext
    · exact neg_add_cancel x.point
    · change tr (Multiplicative.ofAdd (-x.point)) x.func⁻¹ *
          tr (Multiplicative.ofAdd (-x.point)) x.func = 1
      rw [← map_mul, inv_mul_cancel, map_one]

@[simp, grind =]
lemma mul_point (x y : ThetaGroup tr) : (x * y).point = x.point + y.point := (rfl)

@[simp, grind =]
lemma mul_func (x y : ThetaGroup tr) :
    (x * y).func = x.func * tr (Multiplicative.ofAdd x.point) y.func := (rfl)

@[simp, grind =]
lemma one_point : (1 : ThetaGroup tr).point = 0 := (rfl)

@[simp, grind =]
lemma one_func : (1 : ThetaGroup tr).func = 1 := (rfl)

@[simp, grind =]
lemma inv_point (x : ThetaGroup tr) : x⁻¹.point = -x.point := (rfl)

@[simp, grind =]
lemma inv_func (x : ThetaGroup tr) :
    x⁻¹.func = tr (Multiplicative.ofAdd (-x.point)) x.func⁻¹ := (rfl)

/-- The canonical projection homomorphism `ThetaGroup tr →* Multiplicative A`, `(P, f_P) ↦ P`. -/
def projHom : ThetaGroup tr →* Multiplicative A where
  toFun x := Multiplicative.ofAdd x.point
  map_one' := rfl
  map_mul' x y := by simp [ofAdd_add]

/-- Unfolding identity for `ThetaGroup.projHom`. -/
theorem projHom_def (x : ThetaGroup tr) : projHom x = Multiplicative.ofAdd x.point := (rfl)

@[simp, grind =]
lemma projHom_apply (x : ThetaGroup tr) : projHom x = Multiplicative.ofAdd x.point := (rfl)

/-- Surjectivity of `projHom : ThetaGroup tr →* Multiplicative A`. -/
theorem projHom_surjective : Function.Surjective (projHom (tr := tr)) := fun P ↦
  ⟨⟨Multiplicative.toAdd P, 1⟩, by simp⟩

/-- Central embedding `K →* ThetaGroup tr`, `c ↦ (0, ι c)` along `ι : K →* F`. -/
def scalarHom (ι : K →* F) : K →* ThetaGroup tr where
  toFun c := ⟨0, ι c⟩
  map_one' := by ext <;> simp
  map_mul' c₁ c₂ := by ext <;> simp

/-- Unfolding identity for `ThetaGroup.scalarHom`. -/
theorem scalarHom_def (ι : K →* F) (c : K) : scalarHom (tr := tr) ι c = ⟨0, ι c⟩ := (rfl)

@[simp, grind =]
lemma scalarHom_point (ι : K →* F) (c : K) : (scalarHom (tr := tr) ι c).point = 0 := (rfl)

@[simp, grind =]
lemma scalarHom_func (ι : K →* F) (c : K) : (scalarHom (tr := tr) ι c).func = ι c := (rfl)

/-- The scalar embedding `scalarHom ι` is injective whenever `ι : K →* F` is injective. -/
theorem scalarHom_injective {ι : K →* F} (hι : Function.Injective ι) :
    Function.Injective (scalarHom (tr := tr) ι) := by
  intro c₁ c₂ h
  exact hι (congrArg ThetaGroup.func h)

/-- Elements of `scalarHom ι` are central in `ThetaGroup tr` whenever translations fix constants. -/
theorem scalarHom_comm (ι : K →* F)
    (hfix : ∀ (P : A) (c : K), tr (Multiplicative.ofAdd P) (ι c) = ι c)
    (c : K) (x : ThetaGroup tr) :
    scalarHom (tr := tr) ι c * x = x * scalarHom (tr := tr) ι c := by
  ext
  · simp
  · simp [hfix x.point c, mul_comm]

/-- The group commutator `x * y * x⁻¹ * y⁻¹` in `ThetaGroup tr` equals
`(0, (x.func * T_{x.point}^* y.func) / (y.func * T_{y.point}^* x.func))`. -/
theorem commutator_eq (x y : ThetaGroup tr) :
    x * y * x⁻¹ * y⁻¹ =
      ⟨0, (x.func * tr (Multiplicative.ofAdd x.point) y.func) /
          (y.func * tr (Multiplicative.ofAdd y.point) x.func)⟩ := by
  have hxy : x * y = ⟨0, (x.func * tr (Multiplicative.ofAdd x.point) y.func) /
      (y.func * tr (Multiplicative.ofAdd y.point) x.func)⟩ * (y * x) := by
    ext
    · simp [add_comm]
    · simp only [mul_func, tr_zero]
      exact (div_mul_cancel _ _).symm
  have hcalc : x * y * x⁻¹ * y⁻¹ = (x * y) * (y * x)⁻¹ := by
    rw [mul_inv_rev, mul_assoc]
  rw [hcalc, hxy, mul_inv_cancel_right]

end ThetaGroup

/-- Divisor-characterization predicate for membership in Mumford's theta group
$\mathscr{G}(\mathcal{O}(N\mathcal{W}))$: `divMap x.func = N • (divTr x.point W - W)`. -/
def IsThetaDivisorElem {tr : Multiplicative A →* MulAut F}
    (divMap : F →* Multiplicative DivA) (divTr : A →+ AddAut DivA)
    (N : ℤ) (W : DivA) (x : ThetaGroup tr) : Prop :=
  Multiplicative.toAdd (divMap x.func) = N • (divTr x.point W - W)

/-- Unfolding identity for `IsThetaDivisorElem`. -/
theorem isThetaDivisorElem_def {tr : Multiplicative A →* MulAut F}
    (divMap : F →* Multiplicative DivA) (divTr : A →+ AddAut DivA)
    (N : ℤ) (W : DivA) (x : ThetaGroup tr) :
    IsThetaDivisorElem divMap divTr N W x =
      (Multiplicative.toAdd (divMap x.func) = N • (divTr x.point W - W)) := (rfl)

@[simp, grind =]
lemma isThetaDivisorElem_iff {tr : Multiplicative A →* MulAut F}
    (divMap : F →* Multiplicative DivA) (divTr : A →+ AddAut DivA)
    (N : ℤ) (W : DivA) (x : ThetaGroup tr) :
    IsThetaDivisorElem divMap divTr N W x ↔
      Multiplicative.toAdd (divMap x.func) = N • (divTr x.point W - W) := Iff.rfl

/-- Mumford's theta group $\mathscr{G}(\mathcal{O}(N\mathcal{W}))$ as a genuine `Subgroup` of
`ThetaGroup tr`, assuming `divMap` is equivariant with respect to `tr` and `divTr`. -/
def thetaDivisorSubgroup {tr : Multiplicative A →* MulAut F}
    (divMap : F →* Multiplicative DivA) (divTr : A →+ AddAut DivA)
    (hdiv_tr : ∀ (P : A) (f : F),
      Multiplicative.toAdd (divMap (tr (Multiplicative.ofAdd P) f)) =
        divTr P (Multiplicative.toAdd (divMap f)))
    (N : ℤ) (W : DivA) : Subgroup (ThetaGroup tr) where
  carrier := {x | IsThetaDivisorElem divMap divTr N W x}
  one_mem' := by
    simp [IsThetaDivisorElem]
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, isThetaDivisorElem_iff] at hx hy ⊢
    simp only [ThetaGroup.mul_func, ThetaGroup.mul_point, map_mul, toAdd_mul]
    rw [hdiv_tr, hx, hy, map_add, AddAut.add_apply, map_zsmul, map_sub,
      ← smul_add, sub_add_sub_cancel']
  inv_mem' {x} hx := by
    rw [Set.mem_ofPred_eq, isThetaDivisorElem_iff] at hx ⊢
    simp only [ThetaGroup.inv_func, ThetaGroup.inv_point]
    rw [hdiv_tr, map_inv, toAdd_inv, hx, map_neg, map_zsmul, map_sub,
      ← AddAut.add_apply, ← map_add, neg_add_cancel, map_zero,
      AddAut.zero_apply, ← smul_neg, neg_sub]

@[simp, grind =]
lemma mem_thetaDivisorSubgroup_iff {tr : Multiplicative A →* MulAut F}
    (divMap : F →* Multiplicative DivA) (divTr : A →+ AddAut DivA)
    (hdiv_tr : ∀ (P : A) (f : F),
      Multiplicative.toAdd (divMap (tr (Multiplicative.ofAdd P) f)) =
        divTr P (Multiplicative.toAdd (divMap f)))
    (N : ℤ) (W : DivA) (x : ThetaGroup tr) :
    x ∈ thetaDivisorSubgroup divMap divTr hdiv_tr N W ↔
      IsThetaDivisorElem divMap divTr N W x := Iff.rfl

/-- Exactness at the middle of `1 → K → 𝒢(ℒ) → A → 0`: an element `x ∈ 𝒢(ℒ)` lies in the kernel of
`projHom` if and only if it lies in the image of `scalarHom ι`. -/
theorem thetaDivisorSubgroup_proj_eq_one_iff {tr : Multiplicative A →* MulAut F}
    (divMap : F →* Multiplicative DivA) (divTr : A →+ AddAut DivA)
    (N : ℤ) (W : DivA) (ι : K →* F)
    (hconst : ∀ f : F, Multiplicative.toAdd (divMap f) = 0 ↔ ∃ c : K, ι c = f)
    {x : ThetaGroup tr} (hx : IsThetaDivisorElem divMap divTr N W x) :
    x.point = 0 ↔ ∃ c : K, ThetaGroup.scalarHom (tr := tr) ι c = x := by
  constructor
  · intro hp
    rw [isThetaDivisorElem_iff, hp, map_zero, AddAut.zero_apply, sub_self, smul_zero] at hx
    rcases (hconst x.func).mp hx with ⟨c, hc⟩
    exact ⟨c, ThetaGroup.ext hp.symm hc⟩
  · rintro ⟨c, rfl⟩
    rfl

end ThetaGroupSection

/-! ### 2-Cocycles, Weil Pairings, and Normal Weil Sets -/

section CocyclesAndNormalWeilSets

variable {A F K DivA : Type*} [AddCommGroup A] [CommGroup F] [CommGroup K] [AddCommGroup DivA]

/-- A map `d : A → A → K` is a $2$-cocycle for the trivial action of `A` on `K` if
`d P Q * d (P + Q) R = d Q R * d P (Q + R)` for all `P, Q, R ∈ A`. -/
def IsGroupTwoCocycle (d : A → A → K) : Prop :=
  ∀ P Q R : A, d P Q * d (P + Q) R = d Q R * d P (Q + R)

/-- Unfolding identity for `IsGroupTwoCocycle`. -/
theorem isGroupTwoCocycle_def (d : A → A → K) :
    IsGroupTwoCocycle d = (∀ P Q R : A, d P Q * d (P + Q) R = d Q R * d P (Q + R)) := (rfl)

@[simp, grind =]
lemma isGroupTwoCocycle_iff (d : A → A → K) :
    IsGroupTwoCocycle d ↔ ∀ P Q R : A, d P Q * d (P + Q) R = d Q R * d P (Q + R) := Iff.rfl

/-- Cocycle ratio `d_f(P, Q) = f_P * T_P^*(f_Q) / f_{P+Q}` for a Weil set `f : A → F`. -/
def weilCocycleRatio (tr : Multiplicative A →* MulAut F) (f : A → F) (P Q : A) : F :=
  f P * tr (Multiplicative.ofAdd P) (f Q) / f (P + Q)

/-- Unfolding identity for `weilCocycleRatio`. -/
theorem weilCocycleRatio_def (tr : Multiplicative A →* MulAut F) (f : A → F) (P Q : A) :
    weilCocycleRatio tr f P Q = f P * tr (Multiplicative.ofAdd P) (f Q) / f (P + Q) := (rfl)

@[simp, grind =]
lemma weilCocycleRatio_apply (tr : Multiplicative A →* MulAut F) (f : A → F) (P Q : A) :
    weilCocycleRatio tr f P Q = f P * tr (Multiplicative.ofAdd P) (f Q) / f (P + Q) := (rfl)

/-- Every Weil set of elements in $\mathscr{G}(\mathcal{O}(N\mathcal{W}))$ has principal-divisor
cocycle ratio (`divMap (weilCocycleRatio tr f P Q) = 0`). -/
theorem divMap_weilCocycleRatio_eq_zero {tr : Multiplicative A →* MulAut F}
    (divMap : F →* Multiplicative DivA) (divTr : A →+ AddAut DivA)
    (hdiv_tr : ∀ (P : A) (g : F),
      Multiplicative.toAdd (divMap (tr (Multiplicative.ofAdd P) g)) =
        divTr P (Multiplicative.toAdd (divMap g)))
    (N : ℤ) (W : DivA) (f : A → F)
    (hf : ∀ P : A, IsThetaDivisorElem (tr := tr) divMap divTr N W ⟨P, f P⟩) (P Q : A) :
    Multiplicative.toAdd (divMap (weilCocycleRatio tr f P Q)) = 0 := by
  simp only [weilCocycleRatio_apply, map_div, map_mul, toAdd_div, toAdd_mul]
  rw [hdiv_tr, (isThetaDivisorElem_iff ..).mp (hf P), (isThetaDivisorElem_iff ..).mp (hf Q),
    (isThetaDivisorElem_iff ..).mp (hf (P + Q))]
  simp only [map_add, AddAut.add_apply, map_zsmul, map_sub]
  rw [← smul_add, sub_add_sub_cancel', sub_self]

/-- Associativity of Mumford's theta group implies that `weilCocycleRatio tr f` is a $2$-cocycle
whenever its values are translation-invariant (e.g., constant scalars). -/
theorem isGroupTwoCocycle_weilCocycleRatio {tr : Multiplicative A →* MulAut F} (f : A → F)
    (hinv : ∀ P Q R : A,
      tr (Multiplicative.ofAdd P) (weilCocycleRatio tr f Q R) = weilCocycleRatio tr f Q R) :
    IsGroupTwoCocycle (weilCocycleRatio tr f) := by
  intro P Q R
  have hL :
      weilCocycleRatio tr f P Q * weilCocycleRatio tr f (P + Q) R =
        (f P * tr (Multiplicative.ofAdd P) (f Q) *
          tr (Multiplicative.ofAdd (P + Q)) (f R)) / f (P + Q + R) := by
    simp only [weilCocycleRatio_apply]
    rw [div_mul_div_comm, mul_comm (f (P + Q)) (f (P + Q + R))]
    have hnum :
        f P * tr (Multiplicative.ofAdd P) (f Q) *
          (f (P + Q) * tr (Multiplicative.ofAdd (P + Q)) (f R)) =
        f P * tr (Multiplicative.ofAdd P) (f Q) *
          tr (Multiplicative.ofAdd (P + Q)) (f R) * f (P + Q) := by ac_rfl
    rw [hnum]
    exact mul_div_mul_right_eq_div _ _ _
  have hR :
      weilCocycleRatio tr f Q R * weilCocycleRatio tr f P (Q + R) =
        (f P * tr (Multiplicative.ofAdd P) (f Q) *
          tr (Multiplicative.ofAdd (P + Q)) (f R)) / f (P + Q + R) := by
    rw [← hinv P Q R]
    simp only [weilCocycleRatio_apply, map_div, map_mul, ThetaGroup.tr_add]
    rw [mul_comm, div_mul_div_comm, add_assoc]
    have hnum :
        f P * tr (Multiplicative.ofAdd P) (f (Q + R)) *
          (tr (Multiplicative.ofAdd P) (f Q) *
            tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd Q) (f R))) =
        f P * tr (Multiplicative.ofAdd P) (f Q) *
            tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd Q) (f R)) *
          tr (Multiplicative.ofAdd P) (f (Q + R)) := by ac_rfl
    rw [hnum]
    exact mul_div_mul_right_eq_div
      (f P * tr (Multiplicative.ofAdd P) (f Q) *
        tr (Multiplicative.ofAdd P) (tr (Multiplicative.ofAdd Q) (f R)))
      (f (P + (Q + R))) (tr (Multiplicative.ofAdd P) (f (Q + R)))
  rw [hL, hR]

/-- The commutator pairing `e(P, Q) = d(P, Q) / d(Q, P)` attached to a $2$-cocycle `d`. -/
def weilPairingFromCocycle {X : Type*} (d : X → X → K) (P Q : X) : K :=
  d P Q / d Q P

/-- Unfolding identity for `weilPairingFromCocycle`. -/
theorem weilPairingFromCocycle_def {X : Type*} (d : X → X → K) (P Q : X) :
    weilPairingFromCocycle d P Q = d P Q / d Q P := (rfl)

@[simp, grind =]
lemma weilPairingFromCocycle_apply {X : Type*} (d : X → X → K) (P Q : X) :
    weilPairingFromCocycle d P Q = d P Q / d Q P := (rfl)

@[grind =]
lemma weilPairingFromCocycle_self {X : Type*} (d : X → X → K) (P : X) :
    weilPairingFromCocycle d P P = 1 :=
  div_self' (d P P)

theorem weilPairingFromCocycle_swap {X : Type*} (d : X → X → K) (P Q : X) :
    weilPairingFromCocycle d Q P = (weilPairingFromCocycle d P Q)⁻¹ := by
  simp [weilPairingFromCocycle_apply, inv_div]

/-- Every $2$-cocycle on an abelian group induces a commutator pairing multiplicative in its first
argument. -/
theorem IsGroupTwoCocycle.weilPairingFromCocycle_add_left {d : A → A → K}
    (hd : IsGroupTwoCocycle d) (P Q R : A) :
    weilPairingFromCocycle d (P + Q) R =
      weilPairingFromCocycle d P R * weilPairingFromCocycle d Q R := by
  have h1 := hd P Q R
  have h2 := hd P R Q
  have h3 := hd R P Q
  rw [add_comm R Q] at h2
  rw [add_comm R P] at h3
  have hnum :
      d (P + Q) R * (d R P * d R Q) = d P R * d Q R * d R (P + Q) := by
    have ha : d P Q * d (P + Q) R * (d R P * d R Q) =
        d Q R * d P (Q + R) * (d R P * d R Q) := by rw [h1]
    have hb : d P (Q + R) * d R Q = d P R * d (P + R) Q := by
      rw [mul_comm, ← h2]
    have hc : d R P * d (P + R) Q = d P Q * d R (P + Q) := h3
    apply mul_left_cancel (a := d P Q)
    calc
      d P Q * (d (P + Q) R * (d R P * d R Q))
        = d P Q * d (P + Q) R * (d R P * d R Q) := by rw [mul_assoc]
      _ = d Q R * (d P (Q + R) * d R Q) * d R P := by
            rw [ha]; ac_rfl
      _ = d Q R * (d P R * d (P + R) Q) * d R P := by rw [hb]
      _ = d P R * d Q R * (d R P * d (P + R) Q) := by ac_rfl
      _ = d P R * d Q R * (d P Q * d R (P + Q)) := by rw [hc]
      _ = d P Q * (d P R * d Q R * d R (P + Q)) := by ac_rfl
  simp only [weilPairingFromCocycle_apply]
  rw [div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
  exact hnum

/-- Every $2$-cocycle on an abelian group induces a commutator pairing multiplicative in its second
argument. -/
theorem IsGroupTwoCocycle.weilPairingFromCocycle_add_right {d : A → A → K}
    (hd : IsGroupTwoCocycle d) (P Q R : A) :
    weilPairingFromCocycle d P (Q + R) =
      weilPairingFromCocycle d P Q * weilPairingFromCocycle d P R := by
  have hswap : ∀ X Y : A, (weilPairingFromCocycle d Y X)⁻¹ = weilPairingFromCocycle d X Y := by
    intro X Y
    rw [weilPairingFromCocycle_swap, inv_inv]
  calc
    weilPairingFromCocycle d P (Q + R)
      = (weilPairingFromCocycle d (Q + R) P)⁻¹ := (hswap P (Q + R)).symm
    _ = (weilPairingFromCocycle d Q P * weilPairingFromCocycle d R P)⁻¹ := by
          rw [hd.weilPairingFromCocycle_add_left Q R P]
    _ = (weilPairingFromCocycle d Q P)⁻¹ * (weilPairingFromCocycle d R P)⁻¹ := by
          rw [mul_inv, mul_comm]
    _ = weilPairingFromCocycle d P Q * weilPairingFromCocycle d P R := by
          rw [hswap P Q, hswap P R]

/-- Rescaling a Weil set by translation-invariant scalars multiplies `weilCocycleRatio` by a
coboundary and leaves the induced Weil pairing invariant. -/
theorem weilCocycleRatio_rescale (tr : Multiplicative A →* MulAut F) (f α : A → F)
    (hα : ∀ P Q : A, tr (Multiplicative.ofAdd P) (α Q) = α Q) (P Q : A) :
    weilCocycleRatio tr (fun X ↦ α X * f X) P Q =
      (α P * α Q / α (P + Q)) * weilCocycleRatio tr f P Q := by
  simp only [weilCocycleRatio_apply, map_mul, hα]
  rw [div_mul_div_comm]
  congr 1
  ac_rfl

/-- The commutator Weil pairing of a Weil set is invariant under scalar rescaling. -/
theorem weilPairingFromCocycle_rescale (tr : Multiplicative A →* MulAut F) (f α : A → F)
    (hα : ∀ P Q : A, tr (Multiplicative.ofAdd P) (α Q) = α Q) (P Q : A) :
    weilPairingFromCocycle (weilCocycleRatio tr (fun X ↦ α X * f X)) P Q =
      weilPairingFromCocycle (weilCocycleRatio tr f) P Q := by
  simp only [weilPairingFromCocycle_apply, weilCocycleRatio_rescale tr f α hα]
  rw [add_comm Q P, mul_comm (α Q) (α P)]
  exact mul_div_mul_left_eq_div _ _ _

/-- A Weil set `f : A → F` is normal with respect to a target pairing `dN : A → A → F` if
`f_P * T_P^*(f_Q) = dN(P, Q) * f_{P+Q}` for all `P, Q ∈ A`. -/
def IsNormalWeilSet (tr : Multiplicative A →* MulAut F) (dN : A → A → F) (f : A → F) : Prop :=
  ∀ P Q : A, f P * tr (Multiplicative.ofAdd P) (f Q) = dN P Q * f (P + Q)

/-- Unfolding identity for `IsNormalWeilSet`. -/
theorem isNormalWeilSet_def (tr : Multiplicative A →* MulAut F) (dN : A → A → F) (f : A → F) :
    IsNormalWeilSet tr dN f =
      (∀ P Q : A, f P * tr (Multiplicative.ofAdd P) (f Q) = dN P Q * f (P + Q)) := (rfl)

@[simp, grind =]
lemma isNormalWeilSet_iff (tr : Multiplicative A →* MulAut F) (dN : A → A → F) (f : A → F) :
    IsNormalWeilSet tr dN f ↔
      ∀ P Q : A, f P * tr (Multiplicative.ofAdd P) (f Q) = dN P Q * f (P + Q) := Iff.rfl

/-- A family `α : A → F` is a normalization of a Weil set `f` with respect to `dN` if the rescaled
family `P ↦ α P * f P` is a normal Weil set. -/
def IsWeilNormalization (tr : Multiplicative A →* MulAut F) (dN : A → A → F)
    (f α : A → F) : Prop :=
  IsNormalWeilSet tr dN (fun P ↦ α P * f P)

/-- Unfolding identity for `IsWeilNormalization`. -/
theorem isWeilNormalization_def (tr : Multiplicative A →* MulAut F) (dN : A → A → F)
    (f α : A → F) :
    IsWeilNormalization tr dN f α = IsNormalWeilSet tr dN (fun P ↦ α P * f P) := (rfl)

@[simp, grind =]
lemma isWeilNormalization_iff (tr : Multiplicative A →* MulAut F) (dN : A → A → F)
    (f α : A → F) :
    IsWeilNormalization tr dN f α ↔ IsNormalWeilSet tr dN (fun P ↦ α P * f P) := Iff.rfl

/-- Shepherd-Barron's normalization cocycle
`γ(P, Q) = dN(P, Q) * f_{P+Q} / (f_P * T_P^*(f_Q)) = dN(P, Q) / d_f(P, Q)`. -/
def normalizationCocycle (tr : Multiplicative A →* MulAut F) (dN : A → A → F)
    (f : A → F) (P Q : A) : F :=
  dN P Q * (f (P + Q) / (f P * tr (Multiplicative.ofAdd P) (f Q)))

/-- Unfolding identity for `normalizationCocycle`. -/
theorem normalizationCocycle_def (tr : Multiplicative A →* MulAut F) (dN : A → A → F)
    (f : A → F) (P Q : A) :
    normalizationCocycle tr dN f P Q =
      dN P Q * (f (P + Q) / (f P * tr (Multiplicative.ofAdd P) (f Q))) := (rfl)

@[simp, grind =]
lemma normalizationCocycle_apply (tr : Multiplicative A →* MulAut F) (dN : A → A → F)
    (f : A → F) (P Q : A) :
    normalizationCocycle tr dN f P Q =
      dN P Q * (f (P + Q) / (f P * tr (Multiplicative.ofAdd P) (f Q))) := (rfl)

theorem normalizationCocycle_eq_div (tr : Multiplicative A →* MulAut F) (dN : A → A → F)
    (f : A → F) (P Q : A) :
    normalizationCocycle tr dN f P Q = dN P Q / weilCocycleRatio tr f P Q := by
  simp only [normalizationCocycle_apply, weilCocycleRatio_apply]
  rw [div_div_eq_mul_div, mul_div_assoc]

/-- Coboundary characterization: translation-invariant `α : A → F` normalizes `f` with respect
to `dN` if and only if `α_P * α_Q / α_{P+Q} = γ(P, Q)` for all `P, Q`. -/
theorem isWeilNormalization_iff_coboundary (tr : Multiplicative A →* MulAut F)
    (dN : A → A → F) (f α : A → F)
    (hα : ∀ P Q : A, tr (Multiplicative.ofAdd P) (α Q) = α Q) :
    IsWeilNormalization tr dN f α ↔
      ∀ P Q : A, α P * α Q / α (P + Q) = normalizationCocycle tr dN f P Q := by
  have heq : ∀ P Q : A,
      (α P * α Q / α (P + Q) = normalizationCocycle tr dN f P Q) ↔
        α P * α Q * (f P * tr (Multiplicative.ofAdd P) (f Q)) =
          dN P Q * (α (P + Q) * f (P + Q)) := by
    intro P Q
    rw [normalizationCocycle_apply, ← mul_div_assoc, div_eq_div_iff_mul_eq_mul]
    constructor <;> intro h
    · calc
        α P * α Q * (f P * tr (Multiplicative.ofAdd P) (f Q))
          = dN P Q * f (P + Q) * α (P + Q) := h
        _ = dN P Q * (α (P + Q) * f (P + Q)) := by ac_rfl
    · calc
        α P * α Q * (f P * tr (Multiplicative.ofAdd P) (f Q))
          = dN P Q * (α (P + Q) * f (P + Q)) := h
        _ = dN P Q * f (P + Q) * α (P + Q) := by ac_rfl
  constructor
  · intro hnorm P Q
    rw [heq P Q]
    have h := hnorm P Q
    simp only [map_mul, hα] at h
    calc
      α P * α Q * (f P * tr (Multiplicative.ofAdd P) (f Q))
        = α P * f P * (α Q * tr (Multiplicative.ofAdd P) (f Q)) := by ac_rfl
      _ = dN P Q * (α (P + Q) * f (P + Q)) := h
  · intro hcob P Q
    have h := (heq P Q).mp (hcob P Q)
    simp only [map_mul, hα]
    calc
      α P * f P * (α Q * tr (Multiplicative.ofAdd P) (f Q))
        = α P * α Q * (f P * tr (Multiplicative.ofAdd P) (f Q)) := by ac_rfl
      _ = dN P Q * (α (P + Q) * f (P + Q)) := h

/-- Symmetry of the normalization cocycle `γ(P, Q) = γ(Q, P)` whenever `dN` splits the Weil pairing
of `f`: `dN(P, Q) / dN(Q, P) = e_f(P, Q)`. -/
theorem normalizationCocycle_symm (tr : Multiplicative A →* MulAut F)
    (dN : A → A → F) (f : A → F)
    (hsplit : ∀ P Q : A, dN P Q / dN Q P = weilPairingFromCocycle (weilCocycleRatio tr f) P Q)
    (P Q : A) :
    normalizationCocycle tr dN f P Q = normalizationCocycle tr dN f Q P := by
  rw [normalizationCocycle_eq_div, normalizationCocycle_eq_div, div_eq_div_iff_mul_eq_mul]
  have h := hsplit P Q
  rw [weilPairingFromCocycle_apply, div_eq_div_iff_mul_eq_mul] at h
  calc
    dN P Q * weilCocycleRatio tr f Q P
      = weilCocycleRatio tr f P Q * dN Q P := h
    _ = dN Q P * weilCocycleRatio tr f P Q := mul_comm _ _

/-- Quotient of two $2$-cocycles is a $2$-cocycle; hence `normalizationCocycle` is a $2$-cocycle. -/
theorem IsGroupTwoCocycle.div {d₁ d₂ : A → A → K}
    (h₁ : IsGroupTwoCocycle d₁) (h₂ : IsGroupTwoCocycle d₂) :
    IsGroupTwoCocycle (fun P Q ↦ d₁ P Q / d₂ P Q) := by
  intro P Q R
  rw [div_mul_div_comm, div_mul_div_comm, h₁ P Q R, h₂ P Q R]

/-- Associativity consistency for a coboundary `α_P * α_Q / α_{P+Q} = γ(P, Q)`: computing
`α_{P+Q+R}` via `(P + Q) + R` or via `P + (Q + R)` yields the same element. -/
theorem normalization_assoc_consistency {α : A → K} {γ : A → A → K}
    (hcob : ∀ P Q : A, α P * α Q / α (P + Q) = γ P Q) (P Q R : A) :
    (α P * α Q / γ P Q) * α R / γ (P + Q) R =
      α P * (α Q * α R / γ Q R) / γ P (Q + R) := by
  have hstep : ∀ X Y : A, α X * α Y / γ X Y = α (X + Y) := by
    intro X Y
    rw [← hcob X Y, div_div_eq_mul_div, mul_comm (α X * α Y), mul_div_cancel_right]
  rw [hstep P Q, hstep (P + Q) R, hstep Q R, hstep P (Q + R), add_assoc]

/-- Telescoping product formula: if `α_P * α_Q / α_{P+Q} = γ(P, Q)` for all `P, Q`, then
`α_P ^ k = α_{k • P} * ∏ j ∈ range k, γ(P, j • P)` (for `k ≥ 1`, starting from `α_0 = 1`). -/
theorem normalization_pow_eq_mul_prod_range {α : A → K} {γ : A → A → K}
    (hcob : ∀ P Q : A, α P * α Q / α (P + Q) = γ P Q)
    (hα0 : α 0 = 1) (P : A) (k : ℕ) :
    (α P) ^ k = α (k • P) * ∏ j ∈ Finset.range k, γ P (j • P) := by
  induction k with
  | zero => simp [hα0]
  | succ k ih =>
    rw [pow_succ, ih, Finset.prod_range_succ, succ_nsmul']
    have hstep := hcob P (k • P)
    rw [div_eq_iff_eq_mul] at hstep
    calc
      α (k • P) * (∏ j ∈ Finset.range k, γ P (j • P)) * α P
        = (α P * α (k • P)) * ∏ j ∈ Finset.range k, γ P (j • P) := by ac_rfl
      _ = (γ P (k • P) * α (P + k • P)) * ∏ j ∈ Finset.range k, γ P (j • P) := by rw [hstep]
      _ = α (P + k • P) * ((∏ j ∈ Finset.range k, γ P (j • P)) * γ P (k • P)) := by ac_rfl

/-- Shepherd-Barron's $N$-th power formula: for an $N$-torsion point `N • P = 0` with `1 ≤ N`
and `α 0 = 1`, `α_P ^ N = ∏ j ∈ Ico 1 N, γ(P, j • P)`. -/
theorem normalization_pow_torsion_eq_prod_Ico {α : A → K} {γ : A → A → K}
    (hcob : ∀ P Q : A, α P * α Q / α (P + Q) = γ P Q)
    (hα0 : α 0 = 1) {N : ℕ} (hN : 1 ≤ N) {P : A} (hNP : N • P = 0) :
    (α P) ^ N = ∏ j ∈ Finset.Ico 1 N, γ P (j • P) := by
  have h0 : γ P 0 = 1 := by
    rw [← hcob P 0, add_zero, hα0, mul_one, div_self']
  have hrange := normalization_pow_eq_mul_prod_range hcob hα0 P N
  rw [hNP, hα0, one_mul] at hrange
  rw [hrange]
  have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.prod_insert (by simp), zero_nsmul, h0, one_mul]

/-- Cyclic induction step for normalization scalars: `α_{(j+1)•P} = α_{j•P} * α_P / γ(j•P, P)`. -/
theorem normalization_step_zsmul {α : A → K} {γ : A → A → K}
    (hcob : ∀ P Q : A, α P * α Q / α (P + Q) = γ P Q) (P : A) (j : ℤ) :
    α ((j + 1) • P) = α (j • P) * α P / γ (j • P) P := by
  rw [add_zsmul, one_zsmul, ← hcob (j • P) P, div_div_eq_mul_div, mul_comm (α (j • P) * α P),
    mul_div_cancel_right]

/-- Multi-basis induction step: `α_{P + j•Q} = α_{j•Q} * α_P / γ(j•Q, P)`. -/
theorem normalization_add_zsmul_step {α : A → K} {γ : A → A → K}
    (hcob : ∀ P Q : A, α P * α Q / α (P + Q) = γ P Q) (P Q : A) (j : ℤ) :
    α (P + j • Q) = α (j • Q) * α P / γ (j • Q) P := by
  rw [add_comm P (j • Q), ← hcob (j • Q) P, div_div_eq_mul_div, mul_comm (α (j • Q) * α P),
    mul_div_cancel_right]

/-- Symmetric normalization square formula: if `[-1]^*(α_P f_P) = α_{-P} f_{-P}` and `α_0 = 1`,
then `α_P ^ 2 = γ(P, -P) * f_{-P} / [-1]^*(f_P)`. -/
theorem symmetric_normalization_sq_eq {α f : A → F} {γ : A → A → F}
    (invPull : F →* F)
    (hcob : ∀ P Q : A, α P * α Q / α (P + Q) = γ P Q)
    (hα0 : α 0 = 1)
    (hα_inv : ∀ P : A, invPull (α P) = α P)
    (hsym : ∀ P : A, invPull (α P * f P) = α (-P) * f (-P)) (P : A) :
    (α P) ^ 2 = γ P (-P) * (f (-P) / invPull (f P)) := by
  have h1 : α P * α (-P) = γ P (-P) := by
    have h := hcob P (-P)
    rw [add_neg_cancel, hα0, div_one] at h
    exact h
  have h2 : α P * invPull (f P) = α (-P) * f (-P) := by
    have h := hsym P
    rw [map_mul, hα_inv P] at h
    exact h
  have h3 : α P = α (-P) * (f (-P) / invPull (f P)) := by
    rw [← mul_div_assoc, eq_div_iff_mul_eq']
    exact h2
  rw [sq]
  calc
    α P * α P
      = α P * (α (-P) * (f (-P) / invPull (f P))) := by rw [← h3]
    _ = (α P * α (-P)) * (f (-P) / invPull (f P)) := by rw [mul_assoc]
    _ = γ P (-P) * (f (-P) / invPull (f P)) := by rw [h1]

/-- For odd level `N = 2m + 1`, `α` is uniquely recovered from `α^N` and `α^2` via
`α = α^(2m + 1) / (α^2)^m`. -/
theorem odd_exponent_normalization_unique (α : K) (m : ℕ) :
    α ^ (2 * m + 1) / (α ^ 2) ^ m = α := by
  rw [← pow_mul, pow_succ, mul_div_cancel_left]

/-- For even level in an integral domain, `α^2 = β^2` leaves exactly the `± 1` sign ambiguity. -/
theorem even_exponent_sq_eq_iff {R : Type*} [CommRing R] [IsDomain R] (α β : R) :
    α ^ 2 = β ^ 2 ↔ α = β ∨ α = -β :=
  sq_eq_sq_iff_eq_or_eq_neg

/-- Character torsor theorem: given a normal Weil set `f`, the rescaled set `P ↦ χ P * f P` (for
translation-invariant `χ`) is normal if and only if `χ` is a multiplicative homomorphism
`χ(P + Q) = χ(P) * χ(Q)`. -/
theorem isNormalWeilSet_mul_iff_map_add (tr : Multiplicative A →* MulAut F)
    (dN : A → A → F) (f χ : A → F)
    (hf : IsNormalWeilSet tr dN f)
    (hχ : ∀ P Q : A, tr (Multiplicative.ofAdd P) (χ Q) = χ Q) :
    IsNormalWeilSet tr dN (fun P ↦ χ P * f P) ↔ ∀ P Q : A, χ (P + Q) = χ P * χ Q := by
  constructor
  · intro hnorm P Q
    have h1 := hnorm P Q
    have h2 := hf P Q
    simp only [map_mul, hχ] at h1
    have h3 : (χ P * χ Q) * (f P * tr (Multiplicative.ofAdd P) (f Q)) =
        χ (P + Q) * (dN P Q * f (P + Q)) := by
      calc
        (χ P * χ Q) * (f P * tr (Multiplicative.ofAdd P) (f Q))
          = χ P * f P * (χ Q * tr (Multiplicative.ofAdd P) (f Q)) := by ac_rfl
        _ = dN P Q * (χ (P + Q) * f (P + Q)) := h1
        _ = χ (P + Q) * (dN P Q * f (P + Q)) := by ac_rfl
    rw [h2] at h3
    exact (mul_right_cancel h3).symm
  · intro hadd P Q
    simp only [map_mul, hχ]
    calc
      χ P * f P * (χ Q * tr (Multiplicative.ofAdd P) (f Q))
        = (χ P * χ Q) * (f P * tr (Multiplicative.ofAdd P) (f Q)) := by ac_rfl
      _ = χ (P + Q) * (dN P Q * f (P + Q)) := by rw [hadd P Q, hf P Q]
      _ = dN P Q * (χ (P + Q) * f (P + Q)) := by ac_rfl

/-- A character `χ : A → K` satisfying `χ(-P) = χ(P)` has square `χ(P)^2 = 1`, hence is trivial on
odd-torsion elements. -/
theorem symmetric_character_eq_one_of_odd_torsion {χ : A → K}
    (hadd : ∀ P Q : A, χ (P + Q) = χ P * χ Q)
    (hsym : ∀ P : A, χ (-P) = χ P)
    {m : ℕ} {P : A} (htors : (2 * m + 1) • P = 0) :
    χ P = 1 := by
  have h0 : χ 0 = 1 := by
    have h := hadd 0 0
    rw [add_zero] at h
    exact mul_left_cancel (h.symm.trans (mul_one (χ 0)).symm)
  have hsq : (χ P) ^ 2 = 1 := by
    calc
      (χ P) ^ 2 = χ P * χ P := sq (χ P)
      _ = χ P * χ (-P) := by rw [hsym P]
      _ = χ (P + -P) := (hadd P (-P)).symm
      _ = 1 := by rw [add_neg_cancel, h0]
  have hpow : ∀ n : ℕ, χ (n • P) = (χ P) ^ n := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [succ_nsmul, hadd, ih, pow_succ]
  have hodd : (χ P) ^ (2 * m + 1) = 1 := by
    rw [← hpow (2 * m + 1), htors, h0]
  rw [pow_succ, pow_mul, hsq, one_pow, one_mul] at hodd
  exact hodd

/-- On a $2$-torsion group (`2 • P = 0`), every map automatically satisfies `χ(-P) = χ(P)`. -/
theorem symmetric_character_of_two_torsion {Y : Type*} (χ : A → Y) {P : A} (h2 : 2 • P = 0) :
    χ (-P) = χ P := by
  have hneg : -P = P := by
    rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
    exact h2
  rw [hneg]

end CocyclesAndNormalWeilSets

/-! ### Canonical Bilinear Pairings Splitting the Weil Pairing -/

section BilinearPairings

variable {K : Type*} [CommGroup K]

/-- Symplectic-basis bilinear pairing on `ℤ^g × ℤ^g`:
`d_N((a₁, b₁), (a₂, b₂)) = ∏ i, (ζ i) ^ (a₁ i * b₂ i)`. -/
def symplecticBasisPairing (g : ℕ) (ζ : Fin g → K)
    (u v : (Fin g → ℤ) × (Fin g → ℤ)) : K :=
  ∏ i : Fin g, (ζ i) ^ (u.1 i * v.2 i)

/-- Unfolding identity for `symplecticBasisPairing`. -/
theorem symplecticBasisPairing_def (g : ℕ) (ζ : Fin g → K)
    (u v : (Fin g → ℤ) × (Fin g → ℤ)) :
    symplecticBasisPairing g ζ u v = ∏ i : Fin g, (ζ i) ^ (u.1 i * v.2 i) := (rfl)

@[simp, grind =]
lemma symplecticBasisPairing_apply (g : ℕ) (ζ : Fin g → K)
    (u v : (Fin g → ℤ) × (Fin g → ℤ)) :
    symplecticBasisPairing g ζ u v = ∏ i : Fin g, (ζ i) ^ (u.1 i * v.2 i) := (rfl)

theorem symplecticBasisPairing_add_left (g : ℕ) (ζ : Fin g → K)
    (u₁ u₂ v : (Fin g → ℤ) × (Fin g → ℤ)) :
    symplecticBasisPairing g ζ (u₁ + u₂) v =
      symplecticBasisPairing g ζ u₁ v * symplecticBasisPairing g ζ u₂ v := by
  simp only [symplecticBasisPairing_apply, Prod.fst_add, Pi.add_apply, add_mul, zpow_add,
    Finset.prod_mul_distrib]

theorem symplecticBasisPairing_add_right (g : ℕ) (ζ : Fin g → K)
    (u v₁ v₂ : (Fin g → ℤ) × (Fin g → ℤ)) :
    symplecticBasisPairing g ζ u (v₁ + v₂) =
      symplecticBasisPairing g ζ u v₁ * symplecticBasisPairing g ζ u v₂ := by
  simp only [symplecticBasisPairing_apply, Prod.snd_add, Pi.add_apply, mul_add, zpow_add,
    Finset.prod_mul_distrib]

/-- The modular symplectic-basis bilinear pairing on `(ZMod N)^g × (ZMod N)^g` for $N$-th roots of
unity `ζ : Fin g → K`. -/
def symplecticBasisPairingZMod (g N : ℕ) (ζ : Fin g → K)
    (u v : (Fin g → ZMod N) × (Fin g → ZMod N)) : K :=
  ∏ i : Fin g, (ζ i) ^ (u.1 i * v.2 i).val

/-- Unfolding identity for `symplecticBasisPairingZMod`. -/
theorem symplecticBasisPairingZMod_def (g N : ℕ) (ζ : Fin g → K)
    (u v : (Fin g → ZMod N) × (Fin g → ZMod N)) :
    symplecticBasisPairingZMod g N ζ u v = ∏ i : Fin g, (ζ i) ^ (u.1 i * v.2 i).val := (rfl)

@[simp, grind =]
lemma symplecticBasisPairingZMod_apply (g N : ℕ) (ζ : Fin g → K)
    (u v : (Fin g → ZMod N) × (Fin g → ZMod N)) :
    symplecticBasisPairingZMod g N ζ u v = ∏ i : Fin g, (ζ i) ^ (u.1 i * v.2 i).val := (rfl)

private lemma pow_zmod_val_add {N : ℕ} [NeZero N] {ζ : K} (hζ : ζ ^ N = 1) (a b : ZMod N) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  have hdiv : a.val + b.val = N * ((a.val + b.val) / N) + (a.val + b.val) % N :=
    (Nat.div_add_mod (a.val + b.val) N).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, hζ, one_pow, one_mul]

theorem symplecticBasisPairingZMod_add_left (g N : ℕ) [NeZero N] (ζ : Fin g → K)
    (hζ : ∀ i : Fin g, (ζ i) ^ N = 1)
    (u₁ u₂ v : (Fin g → ZMod N) × (Fin g → ZMod N)) :
    symplecticBasisPairingZMod g N ζ (u₁ + u₂) v =
      symplecticBasisPairingZMod g N ζ u₁ v * symplecticBasisPairingZMod g N ζ u₂ v := by
  simp only [symplecticBasisPairingZMod_apply, Prod.fst_add, Pi.add_apply, add_mul,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ pow_zmod_val_add (hζ i) _ _

theorem symplecticBasisPairingZMod_add_right (g N : ℕ) [NeZero N] (ζ : Fin g → K)
    (hζ : ∀ i : Fin g, (ζ i) ^ N = 1)
    (u v₁ v₂ : (Fin g → ZMod N) × (Fin g → ZMod N)) :
    symplecticBasisPairingZMod g N ζ u (v₁ + v₂) =
      symplecticBasisPairingZMod g N ζ u v₁ * symplecticBasisPairingZMod g N ζ u v₂ := by
  simp only [symplecticBasisPairingZMod_apply, Prod.snd_add, Pi.add_apply, mul_add,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ pow_zmod_val_add (hζ i) _ _

/-- The odd-level bilinear pairing `d_N(P, Q) = e_N(P, Q)^((N + 1) / 2)` for odd `N = 2m + 1`,
taking the half-exponent `m + 1`. -/
def oddHalfExponentPairing {A : Type*} (eN : A → A → K) (halfExp : ℕ) (P Q : A) : K :=
  (eN P Q) ^ halfExp

/-- Unfolding identity for `oddHalfExponentPairing`. -/
theorem oddHalfExponentPairing_def {A : Type*} (eN : A → A → K) (halfExp : ℕ) (P Q : A) :
    oddHalfExponentPairing eN halfExp P Q = (eN P Q) ^ halfExp := (rfl)

@[simp, grind =]
lemma oddHalfExponentPairing_apply {A : Type*} (eN : A → A → K) (halfExp : ℕ) (P Q : A) :
    oddHalfExponentPairing eN halfExp P Q = (eN P Q) ^ halfExp := (rfl)

theorem oddHalfExponentPairing_add_left {A : Type*} [Add A] {eN : A → A → K}
    (hadd : ∀ P₁ P₂ Q : A, eN (P₁ + P₂) Q = eN P₁ Q * eN P₂ Q)
    (halfExp : ℕ) (P₁ P₂ Q : A) :
    oddHalfExponentPairing eN halfExp (P₁ + P₂) Q =
      oddHalfExponentPairing eN halfExp P₁ Q * oddHalfExponentPairing eN halfExp P₂ Q := by
  simp only [oddHalfExponentPairing_apply, hadd, mul_pow]

theorem oddHalfExponentPairing_add_right {A : Type*} [Add A] {eN : A → A → K}
    (hadd : ∀ P Q₁ Q₂ : A, eN P (Q₁ + Q₂) = eN P Q₁ * eN P Q₂)
    (halfExp : ℕ) (P Q₁ Q₂ : A) :
    oddHalfExponentPairing eN halfExp P (Q₁ + Q₂) =
      oddHalfExponentPairing eN halfExp P Q₁ * oddHalfExponentPairing eN halfExp P Q₂ := by
  simp only [oddHalfExponentPairing_apply, hadd, mul_pow]

/-- For skew-symmetric `e_N` taking `(2m + 1)`-th roots of unity,
`d_N(P, Q) / d_N(Q, P) = e_N(P, Q)` where `d_N(P, Q) = e_N(P, Q)^(m + 1)`. -/
theorem oddHalfExponentPairing_div_swap {A : Type*} {eN : A → A → K} {m : ℕ} {P Q : A}
    (hskew : eN Q P = (eN P Q)⁻¹) (htors : (eN P Q) ^ (2 * m + 1) = 1) :
    oddHalfExponentPairing eN (m + 1) P Q / oddHalfExponentPairing eN (m + 1) Q P =
      eN P Q := by
  simp only [oddHalfExponentPairing_apply, hskew, inv_pow, div_inv_eq_mul, ← pow_add]
  have hexp : m + 1 + (m + 1) = (2 * m + 1) + 1 := by omega
  rw [hexp, pow_succ, htors, one_mul]

end BilinearPairings

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness on `[Nontrivial]` carrier `ℤ`: `ThetaGroup` admits non-identity elements
satisfying `IsThetaDivisorElem`. -/
theorem exists_nontrivial_isThetaDivisorElem :
    ∃ x : ThetaGroup (1 : Multiplicative ℤ →* MulAut (Multiplicative ℤ)), x ≠ 1 ∧
      IsThetaDivisorElem (MonoidHom.id (Multiplicative ℤ))
        (0 : ℤ →+ AddAut ℤ) 2 1 x := by
  refine ⟨⟨1, 1⟩, ?_, ?_⟩
  · intro h
    have hp := congrArg ThetaGroup.point h
    exact one_ne_zero hp
  · simp [IsThetaDivisorElem]

/-- Negative witness on `[Nontrivial]` carrier `ℤ`: `IsThetaDivisorElem` is not tautological. -/
theorem exists_nontrivial_not_isThetaDivisorElem :
    ∃ x : ThetaGroup (1 : Multiplicative ℤ →* MulAut (Multiplicative ℤ)),
      ¬ IsThetaDivisorElem (MonoidHom.id (Multiplicative ℤ))
        (0 : ℤ →+ AddAut ℤ) 2 1 x := by
  refine ⟨⟨0, Multiplicative.ofAdd (1 : ℤ)⟩, ?_⟩
  simp [IsThetaDivisorElem]

/-- Positive witness for `IsGroupTwoCocycle`: a nontrivial multiplicative pairing on `ℤ`. -/
theorem exists_nontrivial_isGroupTwoCocycle :
    ∃ d : ℤ → ℤ → Multiplicative ℤ, d 1 1 ≠ 1 ∧ IsGroupTwoCocycle d := by
  refine ⟨fun a b ↦ Multiplicative.ofAdd (a * b), ?_, ?_⟩
  · intro h
    have h' : (1 : ℤ) * 1 = 0 := Multiplicative.ofAdd.injective h
    norm_num at h'
  · intro P Q R
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    ring

/-- Negative witness for `IsGroupTwoCocycle`: `ofAdd (a * a * b)` fails the cocycle law. -/
theorem exists_nontrivial_not_isGroupTwoCocycle :
    ∃ d : ℤ → ℤ → Multiplicative ℤ, ¬ IsGroupTwoCocycle d := by
  refine ⟨fun a b ↦ Multiplicative.ofAdd (a * a * b), ?_⟩
  intro h
  have h1 := congrArg Multiplicative.toAdd (h 1 1 1)
  simp only [toAdd_mul, toAdd_ofAdd] at h1
  norm_num at h1

end Witnesses

end AlgebraicGeometry
