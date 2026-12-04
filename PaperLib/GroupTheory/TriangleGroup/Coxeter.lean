module

public import PaperLib.GroupTheory.TriangleGroup.EvenLengthSubgroup
public import TauCeti.GroupTheory.Coxeter.Geometric.Basic
public import TauCeti.GroupTheory.TriangleGroup.Signatures

import PaperLib.GroupTheory.TriangleGroup.Symmetry
import TauCeti.Data.ZMod.Pow
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.Coxeter.Geometric.Sign
import TauCeti.GroupTheory.TriangleGroup.Dihedral

/-!
# Reflection Triangle Groups, Exact Generator Orders, and Tits Linear Faithfulness

Building on `PaperLib.GroupTheory.TriangleGroup.EvenLengthSubgroup` and
`PaperLib.GroupTheory.TriangleGroup.Symmetry`, this module constructs the involutive
orientation-reversing automorphism `reflAut` of `Δ(a, b, c)` and the rank-three reflection
triangle Coxeter matrix `triangleCoxeterMatrix` for `a, b, c ≠ 1`, proves von Dyck's index-two
semidirect product isomorphism `(Δ(a, b, c) ⋊ Multiplicative (ZMod 2)) ≃* W(a, b, c)` identifying
`Δ(a, b, c)` with the even-length subgroup of `W(a, b, c)`, deduces the exact generator order
formulas across all of `ℕ³`, and constructs Tits' faithful three-dimensional real linear
representation of `Δ(a, b, c)` for `a, b, c ≠ 1`.

## Main declarations

* `TauCeti.TriangleGroup.reflAut`, `TauCeti.TriangleGroup.reflAct`,
  `TauCeti.TriangleGroup.ExtendedTriangleGroup`: involutive orientation-reversing automorphism and
  extended triangle group for arbitrary `a, b, c : ℕ`.
* `TauCeti.TriangleGroup.triangleCoxeterMatrix`, `TauCeti.TriangleGroup.toReflectionGroup`,
  `TauCeti.TriangleGroup.extendedEquivReflectionGroup`,
  `TauCeti.TriangleGroup.equivEvenLengthSubgroup`: rank-three triangle Coxeter matrix and von
  Dyck's embedding and semidirect isomorphism for `a, b, c ≠ 1`.
* `TauCeti.TriangleGroup.natCard_reflectionTriangleGroup`,
  `TauCeti.TriangleGroup.finite_reflectionTriangleGroup_iff`,
  `TauCeti.TriangleGroup.finite_reflectionTriangleGroup_iff_orbifoldEulerChar_pos`: cardinality
  doubling and finiteness criteria for `W(a, b, c)`.
* `TauCeti.TriangleGroup.orderOf_x_of_ne_one`, `TauCeti.TriangleGroup.orderOf_y_of_ne_one`,
  `TauCeti.TriangleGroup.orderOf_z_of_ne_one`, `TauCeti.TriangleGroup.orderOf_x`,
  `TauCeti.TriangleGroup.orderOf_y`, `TauCeti.TriangleGroup.orderOf_z`: exact generator orders
  away from `1` and unconditionally across `ℕ³`.
* `TauCeti.TriangleGroup.linearRep`, `TauCeti.TriangleGroup.linearRep_injective`: Tits' faithful
  three-dimensional real linear representation of `Δ(a, b, c)` for `a, b, c ≠ 1`.
* `TauCeti.TriangleGroup.natCard_reflectionTriangleGroup_two_three_three`,
  `TauCeti.TriangleGroup.natCard_reflectionTriangleGroup_two_three_four`,
  `TauCeti.TriangleGroup.natCard_reflectionTriangleGroup_two_three_five`,
  `TauCeti.TriangleGroup.natCard_reflectionTriangleGroup_two_two`,
  `TauCeti.TriangleGroup.orderOf_x_two_one_three`: full polyhedral reflection orders (`24`, `48`,
  `120`, `4 * m`) and order collapse at parameter `1`.
-/

public section

namespace TauCeti.TriangleGroup

section ReflectionAut

variable (a b c : ℕ)

private theorem y_eq_inv_z_mul_inv_x : y a b c = (z a b c)⁻¹ * (x a b c)⁻¹ := by
  have hz : z a b c * y a b c * x a b c = 1 := z_mul_y_mul_x a b c
  calc
    y a b c = (z a b c)⁻¹ * (z a b c * y a b c * x a b c) * (x a b c)⁻¹ := by group
    _ = (z a b c)⁻¹ * (x a b c)⁻¹ := by rw [hz, mul_one]

private theorem z_mul_x_eq_conj_inv_y :
    z a b c * x a b c = z a b c * (y a b c)⁻¹ * (z a b c)⁻¹ := by
  rw [y_eq_inv_z_mul_inv_x a b c]
  group

/-- The orientation-reversing endomorphism of `Δ(a, b, c)` sending `x ↦ x⁻¹`, `y ↦ z * x`, and
`z ↦ z⁻¹`. -/
private def reflEnd : TriangleGroup a b c →* TriangleGroup a b c :=
  lift (x a b c)⁻¹ (z a b c * x a b c) (z a b c)⁻¹
    (by rw [inv_pow, x_pow, inv_one])
    (by rw [z_mul_x_eq_conj_inv_y, conj_pow, inv_pow, y_pow, inv_one, mul_one, mul_inv_cancel])
    (by rw [inv_pow, z_pow, inv_one])
    (by group)

/-- The involutive orientation-reversing automorphism of `Δ(a, b, c)` sending `x ↦ x⁻¹`,
`y ↦ z * x`, and `z ↦ z⁻¹`. -/
def reflAut : MulAut (TriangleGroup a b c) :=
  MonoidHom.toMulEquiv (reflEnd a b c) (reflEnd a b c)
    (by
      ext
      · simp [reflEnd]
      · simp [reflEnd, y_eq_inv_z_mul_inv_x a b c])
    (by
      ext
      · simp [reflEnd]
      · simp [reflEnd, y_eq_inv_z_mul_inv_x a b c])

/-- Defining formula for `reflAut a b c` on elements of `TriangleGroup a b c`. -/
theorem reflAut_def (g : TriangleGroup a b c) :
    reflAut a b c g =
      lift (x a b c)⁻¹ (z a b c * x a b c) (z a b c)⁻¹
        (by rw [inv_pow, x_pow, inv_one])
        (by rw [z_mul_x_eq_conj_inv_y, conj_pow, inv_pow, y_pow, inv_one, mul_one, mul_inv_cancel])
        (by rw [inv_pow, z_pow, inv_one])
        (by group) g := (rfl)

/-- `reflAut a b c` maps `x a b c` to `(x a b c)⁻¹`. -/
@[simp, grind =]
theorem reflAut_x : reflAut a b c (x a b c) = (x a b c)⁻¹ := by
  rw [reflAut_def, lift_x]

/-- `reflAut a b c` maps `y a b c` to `z a b c * x a b c`. -/
@[simp, grind =]
theorem reflAut_y : reflAut a b c (y a b c) = z a b c * x a b c := by
  rw [reflAut_def, lift_y]

/-- `reflAut a b c` maps `z a b c` to `(z a b c)⁻¹`. -/
@[simp, grind =]
theorem reflAut_z : reflAut a b c (z a b c) = (z a b c)⁻¹ := by
  rw [reflAut_def, lift_z]

/-- The inverse of `reflAut a b c` is `reflAut a b c`. -/
@[simp, grind =]
theorem reflAut_symm : (reflAut a b c).symm = reflAut a b c := (rfl)

/-- Applying `reflAut a b c` twice is the identity on `Δ(a, b, c)`. -/
@[simp, grind =]
theorem reflAut_apply_reflAut (g : TriangleGroup a b c) :
    reflAut a b c (reflAut a b c g) = g :=
  (reflAut a b c).left_inv g

/-- The orientation-reversing automorphism `reflAut a b c` has order dividing `2`. -/
theorem reflAut_mul_self : reflAut a b c * reflAut a b c = 1 := by
  ext g
  exact reflAut_apply_reflAut a b c g

/-- The square of `reflAut a b c` is `1`. -/
theorem reflAut_sq : reflAut a b c ^ 2 = 1 := by
  rw [sq, reflAut_mul_self]

/-- The action of `Multiplicative (ZMod 2)` on `Δ(a, b, c)` in which the nontrivial element acts
by the orientation-reversing automorphism `reflAut a b c`. -/
def reflAct : Multiplicative (ZMod 2) →* MulAut (TriangleGroup a b c) where
  toFun k := reflAut a b c ^ (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' k₁ k₂ :=
    TauCeti.pow_val_add (reflAut_sq a b c) (Multiplicative.toAdd k₁) (Multiplicative.toAdd k₂)

/-- Defining formula for `reflAct a b c` on `k : Multiplicative (ZMod 2)`. -/
theorem reflAct_def (k : Multiplicative (ZMod 2)) :
    reflAct a b c k = reflAut a b c ^ (Multiplicative.toAdd k).val := (rfl)

/-- The nontrivial element `Multiplicative.ofAdd 1` acts via `reflAut a b c`. -/
@[simp, grind =]
theorem reflAct_ofAdd_one :
    reflAct a b c (Multiplicative.ofAdd 1) = reflAut a b c :=
  TauCeti.pow_val_one (reflAut_sq a b c)

/-- The extended triangle group `Δ(a, b, c) ⋊[reflAct a b c] Multiplicative (ZMod 2)`. -/
abbrev ExtendedTriangleGroup : Type :=
  TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)

end ReflectionAut

section CoxeterEmbedding

/-- The entries of the `3 × 3` triangle Coxeter matrix on `Fin 3` with off-diagonal parameters
`(0, 1) = c`, `(0, 2) = b`, and `(1, 2) = a`. -/
private def triangleCoxeterEntry (a b c : ℕ) : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 1
  | 0, 1 => c
  | 0, 2 => b
  | 1, 0 => c
  | 1, 1 => 1
  | 1, 2 => a
  | 2, 0 => b
  | 2, 1 => a
  | 2, 2 => 1

/-- The rank-three triangle Coxeter matrix `M(a, b, c)` on `Fin 3` for `a ≠ 1`, `b ≠ 1`, `c ≠ 1`,
with diagonal `1` and off-diagonal entries `M_{0,1} = M_{1,0} = c`, `M_{0,2} = M_{2,0} = b`, and
`M_{1,2} = M_{2,1} = a`. -/
def triangleCoxeterMatrix (a b c : ℕ) (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) :
    CoxeterMatrix (Fin 3) where
  M := Matrix.of (triangleCoxeterEntry a b c)
  isSymm := Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by
    fin_cases i <;> rfl
  off_diagonal i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [triangleCoxeterEntry]

/-- Entrywise defining formula for `triangleCoxeterMatrix a b c ha hb hc`. -/
theorem triangleCoxeterMatrix_def (a b c : ℕ) (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)
    (i j : Fin 3) :
    triangleCoxeterMatrix a b c ha hb hc i j =
      match i, j with
      | 0, 0 => 1 | 0, 1 => c | 0, 2 => b
      | 1, 0 => c | 1, 1 => 1 | 1, 2 => a
      | 2, 0 => b | 2, 1 => a | 2, 2 => 1 := by
  fin_cases i <;> fin_cases j <;> rfl

section Entries

variable {a b c : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)

/-- The `(0, 1)` entry of `triangleCoxeterMatrix a b c ha hb hc` equals `c`. -/
@[simp, grind =]
theorem triangleCoxeterMatrix_zero_one :
    triangleCoxeterMatrix a b c ha hb hc 0 1 = c := (rfl)

/-- The `(1, 0)` entry of `triangleCoxeterMatrix a b c ha hb hc` equals `c`. -/
@[simp, grind =]
theorem triangleCoxeterMatrix_one_zero :
    triangleCoxeterMatrix a b c ha hb hc 1 0 = c := (rfl)

/-- The `(0, 2)` entry of `triangleCoxeterMatrix a b c ha hb hc` equals `b`. -/
@[simp, grind =]
theorem triangleCoxeterMatrix_zero_two :
    triangleCoxeterMatrix a b c ha hb hc 0 2 = b := (rfl)

/-- The `(2, 0)` entry of `triangleCoxeterMatrix a b c ha hb hc` equals `b`. -/
@[simp, grind =]
theorem triangleCoxeterMatrix_two_zero :
    triangleCoxeterMatrix a b c ha hb hc 2 0 = b := (rfl)

/-- The `(1, 2)` entry of `triangleCoxeterMatrix a b c ha hb hc` equals `a`. -/
@[simp, grind =]
theorem triangleCoxeterMatrix_one_two :
    triangleCoxeterMatrix a b c ha hb hc 1 2 = a := (rfl)

/-- The `(2, 1)` entry of `triangleCoxeterMatrix a b c ha hb hc` equals `a`. -/
@[simp, grind =]
theorem triangleCoxeterMatrix_two_one :
    triangleCoxeterMatrix a b c ha hb hc 2 1 = a := (rfl)

/-- Von Dyck's homomorphism from the oriented triangle group `Δ(a, b, c)` into the full reflection
triangle Coxeter group `W(a, b, c)`, sending `x ↦ s₂ s₁`, `y ↦ s₀ s₂`, and `z ↦ s₁ s₀`. -/
def toReflectionGroup :
    TriangleGroup a b c →* (triangleCoxeterMatrix a b c ha hb hc).Group :=
  let cs := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem
  lift (cs.simple 2 * cs.simple 1) (cs.simple 0 * cs.simple 2) (cs.simple 1 * cs.simple 0)
    (by simpa using cs.simple_mul_simple_pow 2 1)
    (by simpa using cs.simple_mul_simple_pow 0 2)
    (by simpa using cs.simple_mul_simple_pow 1 0)
    (by simp [mul_assoc])

/-- Defining formula for `toReflectionGroup ha hb hc` on elements of `TriangleGroup a b c`. -/
theorem toReflectionGroup_def (g : TriangleGroup a b c) :
    toReflectionGroup ha hb hc g =
      let cs := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem
      lift (cs.simple 2 * cs.simple 1) (cs.simple 0 * cs.simple 2) (cs.simple 1 * cs.simple 0)
        (by simpa using cs.simple_mul_simple_pow 2 1)
        (by simpa using cs.simple_mul_simple_pow 0 2)
        (by simpa using cs.simple_mul_simple_pow 1 0)
        (by simp [mul_assoc]) g := (rfl)

/-- `toReflectionGroup ha hb hc` maps `x a b c` to `s₂ * s₁`. -/
@[simp, grind =]
theorem toReflectionGroup_x :
    toReflectionGroup ha hb hc (x a b c) =
      (triangleCoxeterMatrix a b c ha hb hc).simple 2 *
        (triangleCoxeterMatrix a b c ha hb hc).simple 1 := by
  rw [toReflectionGroup_def, lift_x]
  rfl

/-- `toReflectionGroup ha hb hc` maps `y a b c` to `s₀ * s₂`. -/
@[simp, grind =]
theorem toReflectionGroup_y :
    toReflectionGroup ha hb hc (y a b c) =
      (triangleCoxeterMatrix a b c ha hb hc).simple 0 *
        (triangleCoxeterMatrix a b c ha hb hc).simple 2 := by
  rw [toReflectionGroup_def, lift_y]
  rfl

/-- `toReflectionGroup ha hb hc` maps `z a b c` to `s₁ * s₀`. -/
@[simp, grind =]
theorem toReflectionGroup_z :
    toReflectionGroup ha hb hc (z a b c) =
      (triangleCoxeterMatrix a b c ha hb hc).simple 1 *
        (triangleCoxeterMatrix a b c ha hb hc).simple 0 := by
  rw [toReflectionGroup_def, lift_z]
  rfl

private def reflectionSimpleOneHom :
    Multiplicative (ZMod 2) →* (triangleCoxeterMatrix a b c ha hb hc).Group where
  toFun k := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.simple 1 ^
    (Multiplicative.toAdd k).val
  map_one' := by simp
  map_mul' k₁ k₂ :=
    TauCeti.pow_val_add ((triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.simple_sq 1)
      (Multiplicative.toAdd k₁) (Multiplicative.toAdd k₂)

private theorem reflectionSimpleOneHom_ofAdd_one :
    reflectionSimpleOneHom ha hb hc (Multiplicative.ofAdd 1) =
      (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.simple 1 :=
  TauCeti.pow_val_one ((triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.simple_sq 1)

private theorem toReflectionGroup_comp_reflAct (k : Multiplicative (ZMod 2)) :
    (toReflectionGroup ha hb hc).comp (reflAct a b c k).toMonoidHom =
      (MulAut.conj (reflectionSimpleOneHom ha hb hc k)).toMonoidHom.comp
        (toReflectionGroup ha hb hc) := by
  let cs := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem
  rcases k.eq_one_or_eq_ofAdd_one with rfl | rfl
  · refine hom_ext a b c ?_ ?_ <;> simp
  · refine hom_ext a b c ?_ ?_
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, reflAct_ofAdd_one, reflAut_x,
        map_inv, toReflectionGroup_x, MulAut.conj_apply, reflectionSimpleOneHom_ofAdd_one]
      change (cs.simple 2 * cs.simple 1)⁻¹ =
        cs.simple 1 * (cs.simple 2 * cs.simple 1) * (cs.simple 1)⁻¹
      simp [mul_assoc]
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.coe_toMonoidHom, reflAct_ofAdd_one, reflAut_y, map_mul, toReflectionGroup_z,
        toReflectionGroup_x, MulAut.conj_apply, reflectionSimpleOneHom_ofAdd_one,
        toReflectionGroup_y]
      change (cs.simple 1 * cs.simple 0) * (cs.simple 2 * cs.simple 1) =
        cs.simple 1 * (cs.simple 0 * cs.simple 2) * (cs.simple 1)⁻¹
      simp [mul_assoc]

private def extendedToReflectionHom :
    (TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)) →*
      (triangleCoxeterMatrix a b c ha hb hc).Group :=
  SemidirectProduct.lift (toReflectionGroup ha hb hc) (reflectionSimpleOneHom ha hb hc)
    (toReflectionGroup_comp_reflAct ha hb hc)

private def reflectionLetter (a b c : ℕ) :
    Fin 3 → TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)
  | 0 => ⟨(z a b c)⁻¹, Multiplicative.ofAdd 1⟩
  | 1 => ⟨1, Multiplicative.ofAdd 1⟩
  | 2 => ⟨x a b c, Multiplicative.ofAdd 1⟩

private theorem inl_pow_eq_one_of_pow_eq_one {g : TriangleGroup a b c} {m : ℕ} (hg : g ^ m = 1) :
    (SemidirectProduct.inl g :
      TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)) ^ m = 1 := by
  rw [← map_pow, hg, map_one]

private theorem isLiftable_reflectionLetter :
    (triangleCoxeterMatrix a b c ha hb hc).IsLiftable (reflectionLetter a b c) := by
  intro i j
  change (reflectionLetter a b c i * reflectionLetter a b c j) ^
      triangleCoxeterMatrix a b c ha hb hc i j = 1
  have htau : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
    decide
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 =>
    rw [(triangleCoxeterMatrix a b c ha hb hc).diagonal, pow_one]
    ext1 <;> simp [reflectionLetter, htau]
  | 0, 1 =>
    rw [triangleCoxeterMatrix_zero_one, show reflectionLetter a b c 0 * reflectionLetter a b c 1 =
      SemidirectProduct.inl (z a b c)⁻¹ by ext1 <;> simp [reflectionLetter, htau]]
    exact inl_pow_eq_one_of_pow_eq_one (by simp)
  | 0, 2 =>
    rw [triangleCoxeterMatrix_zero_two, show reflectionLetter a b c 0 * reflectionLetter a b c 2 =
      SemidirectProduct.inl (y a b c) by
        ext1 <;> simp [reflectionLetter, y_eq_inv_z_mul_inv_x a b c, htau]]
    exact inl_pow_eq_one_of_pow_eq_one (y_pow a b c)
  | 1, 0 =>
    rw [triangleCoxeterMatrix_one_zero, show reflectionLetter a b c 1 * reflectionLetter a b c 0 =
      SemidirectProduct.inl (z a b c) by ext1 <;> simp [reflectionLetter, htau]]
    exact inl_pow_eq_one_of_pow_eq_one (z_pow a b c)
  | 1, 2 =>
    rw [triangleCoxeterMatrix_one_two, show reflectionLetter a b c 1 * reflectionLetter a b c 2 =
      SemidirectProduct.inl (x a b c)⁻¹ by ext1 <;> simp [reflectionLetter, htau]]
    exact inl_pow_eq_one_of_pow_eq_one (by simp)
  | 2, 0 =>
    rw [triangleCoxeterMatrix_two_zero, show reflectionLetter a b c 2 * reflectionLetter a b c 0 =
      SemidirectProduct.inl (y a b c)⁻¹ by
        ext1 <;> simp [reflectionLetter, y_eq_inv_z_mul_inv_x a b c, htau]]
    exact inl_pow_eq_one_of_pow_eq_one (by simp)
  | 2, 1 =>
    rw [triangleCoxeterMatrix_two_one, show reflectionLetter a b c 2 * reflectionLetter a b c 1 =
      SemidirectProduct.inl (x a b c) by ext1 <;> simp [reflectionLetter, htau]]
    exact inl_pow_eq_one_of_pow_eq_one (x_pow a b c)

private def reflectionToExtendedHom :
    (triangleCoxeterMatrix a b c ha hb hc).Group →*
      (TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)) :=
  (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.lift
    ⟨reflectionLetter a b c, isLiftable_reflectionLetter ha hb hc⟩

private theorem reflectionToExtendedHom_simple (i : Fin 3) :
    reflectionToExtendedHom ha hb hc ((triangleCoxeterMatrix a b c ha hb hc).simple i) =
      reflectionLetter a b c i :=
  (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.lift_apply_simple
    (isLiftable_reflectionLetter ha hb hc) i

/-- The von Dyck group isomorphism
`(Δ(a, b, c) ⋊[reflAct a b c] Multiplicative (ZMod 2)) ≃* W(a, b, c)` extending
`toReflectionGroup` and sending the reflection generator `Multiplicative.ofAdd 1` to `s₁`. -/
def extendedEquivReflectionGroup :
    (TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)) ≃*
      (triangleCoxeterMatrix a b c ha hb hc).Group :=
  MonoidHom.toMulEquiv (extendedToReflectionHom ha hb hc) (reflectionToExtendedHom ha hb hc)
    (by
      have htau :
          (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by
        decide
      refine SemidirectProduct.hom_ext ?_ ?_
      · refine hom_ext a b c ?_ ?_
        · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, extendedToReflectionHom,
            SemidirectProduct.lift_inl, toReflectionGroup_x, map_mul,
            reflectionToExtendedHom_simple]
          ext1 <;> simp [reflectionLetter, htau]
        · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, extendedToReflectionHom,
            SemidirectProduct.lift_inl, toReflectionGroup_y, map_mul,
            reflectionToExtendedHom_simple]
          ext1
          · simp [reflectionLetter, y_eq_inv_z_mul_inv_x a b c]
          · simp [reflectionLetter, htau]
      · refine MonoidHom.ext fun k ↦ ?_
        rcases k.eq_one_or_eq_ofAdd_one with rfl | rfl
        · simp
        · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, extendedToReflectionHom,
            SemidirectProduct.lift_inr, reflectionSimpleOneHom_ofAdd_one,
            CoxeterMatrix.toCoxeterSystem_simple, reflectionToExtendedHom_simple]
          rfl)
    (by
      let cs := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem
      refine cs.ext_simple fun i ↦ ?_
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
      change extendedToReflectionHom ha hb hc
          (reflectionToExtendedHom ha hb hc ((triangleCoxeterMatrix a b c ha hb hc).simple i)) =
        cs.simple i
      rw [reflectionToExtendedHom_simple]
      match i with
      | 0 =>
        simp only [reflectionLetter, SemidirectProduct.mk_eq_inl_mul_inr, map_mul,
          extendedToReflectionHom, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
          map_inv, toReflectionGroup_z, reflectionSimpleOneHom_ofAdd_one]
        change (cs.simple 1 * cs.simple 0)⁻¹ * cs.simple 1 = cs.simple 0
        simp [mul_assoc]
      | 1 =>
        change extendedToReflectionHom ha hb hc (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
          cs.simple 1
        simp [extendedToReflectionHom, reflectionSimpleOneHom_ofAdd_one, cs]
      | 2 =>
        simp only [reflectionLetter, SemidirectProduct.mk_eq_inl_mul_inr, map_mul,
          extendedToReflectionHom, SemidirectProduct.lift_inl, SemidirectProduct.lift_inr,
          toReflectionGroup_x, reflectionSimpleOneHom_ofAdd_one]
        change (cs.simple 2 * cs.simple 1) * cs.simple 1 = cs.simple 2
        simp [mul_assoc])

/-- Defining formula for `extendedEquivReflectionGroup ha hb hc`. -/
theorem extendedEquivReflectionGroup_def
    (p : TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)) :
    extendedEquivReflectionGroup ha hb hc p =
      toReflectionGroup ha hb hc p.left *
        (triangleCoxeterMatrix a b c ha hb hc).simple 1 ^
          (Multiplicative.toAdd p.right).val := (rfl)

/-- Evaluation of `extendedEquivReflectionGroup ha hb hc` on `SemidirectProduct.inl g`. -/
@[simp, grind =]
theorem extendedEquivReflectionGroup_inl (g : TriangleGroup a b c) :
    extendedEquivReflectionGroup ha hb hc (SemidirectProduct.inl g) =
      toReflectionGroup ha hb hc g := by
  rw [extendedEquivReflectionGroup_def]
  simp

/-- `extendedEquivReflectionGroup ha hb hc` sends `SemidirectProduct.inr (Multiplicative.ofAdd 1)`
to the simple reflection `s₁`. -/
@[simp, grind =]
theorem extendedEquivReflectionGroup_inr_ofAdd_one :
    extendedEquivReflectionGroup ha hb hc
        (SemidirectProduct.inr (Multiplicative.ofAdd 1)) =
      (triangleCoxeterMatrix a b c ha hb hc).simple 1 := by
  rw [extendedEquivReflectionGroup_def]
  simp [ZMod.val_one'' (by decide : (2 : ℕ) ≠ 1)]

/-- `(extendedEquivReflectionGroup ha hb hc).symm` sends the simple reflection `s₀` to
`⟨(z a b c)⁻¹, Multiplicative.ofAdd 1⟩`. -/
@[simp, grind =]
theorem extendedEquivReflectionGroup_symm_simple_zero :
    (extendedEquivReflectionGroup ha hb hc).symm
        ((triangleCoxeterMatrix a b c ha hb hc).simple 0) =
      ⟨(z a b c)⁻¹, Multiplicative.ofAdd 1⟩ :=
  reflectionToExtendedHom_simple ha hb hc 0

/-- `(extendedEquivReflectionGroup ha hb hc).symm` sends the simple reflection `s₁` to
`SemidirectProduct.inr (Multiplicative.ofAdd 1)`. -/
@[simp, grind =]
theorem extendedEquivReflectionGroup_symm_simple_one :
    (extendedEquivReflectionGroup ha hb hc).symm
        ((triangleCoxeterMatrix a b c ha hb hc).simple 1) =
      SemidirectProduct.inr (Multiplicative.ofAdd 1) :=
  reflectionToExtendedHom_simple ha hb hc 1

/-- `(extendedEquivReflectionGroup ha hb hc).symm` sends the simple reflection `s₂` to
`⟨x a b c, Multiplicative.ofAdd 1⟩`. -/
@[simp, grind =]
theorem extendedEquivReflectionGroup_symm_simple_two :
    (extendedEquivReflectionGroup ha hb hc).symm
        ((triangleCoxeterMatrix a b c ha hb hc).simple 2) =
      ⟨x a b c, Multiplicative.ofAdd 1⟩ :=
  reflectionToExtendedHom_simple ha hb hc 2

/-- Von Dyck's homomorphism `toReflectionGroup` is injective for all `a, b, c ≠ 1`. -/
theorem toReflectionGroup_injective :
    Function.Injective (toReflectionGroup ha hb hc) := by
  intro g₁ g₂ h
  refine SemidirectProduct.inl_injective ((extendedEquivReflectionGroup ha hb hc).injective ?_)
  simpa using h

/-- The image of `toReflectionGroup` is the even-length subgroup of the reflection triangle
Coxeter group `W(a, b, c)`. -/
theorem range_toReflectionGroup :
    (toReflectionGroup ha hb hc).range =
      (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.evenLengthSubgroup := by
  let cs := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem
  rw [range_eq_closure]
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · rw [toReflectionGroup_x]
      exact cs.simple_mul_simple_mem_evenLengthSubgroup 2 1
    · rw [toReflectionGroup_y]
      exact cs.simple_mul_simple_mem_evenLengthSubgroup 0 2
  · rw [← cs.closure_simple_mul_range 1, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hx : toReflectionGroup ha hb hc (x a b c) ∈
        Subgroup.closure {toReflectionGroup ha hb hc (x a b c),
          toReflectionGroup ha hb hc (y a b c)} :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hy : toReflectionGroup ha hb hc (y a b c) ∈
        Subgroup.closure {toReflectionGroup ha hb hc (x a b c),
          toReflectionGroup ha hb hc (y a b c)} :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    match j with
    | 0 =>
      have hz := inv_mem (mul_mem hy hx)
      rwa [← map_mul, ← map_inv, ← z_eq, toReflectionGroup_z] at hz
    | 1 =>
      rw [cs.simple_mul_simple_self]
      exact Subgroup.one_mem _
    | 2 =>
      have hx' := inv_mem hx
      rw [toReflectionGroup_x] at hx'
      change (cs.simple 2 * cs.simple 1)⁻¹ ∈ _ at hx'
      simpa using hx'

/-- Von Dyck's isomorphism between the oriented triangle group `Δ(a, b, c)` and the even-length
subgroup of the reflection triangle Coxeter group `W(a, b, c)`. -/
noncomputable def equivEvenLengthSubgroup :
    TriangleGroup a b c ≃*
      (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.evenLengthSubgroup :=
  (MonoidHom.ofInjective (toReflectionGroup_injective ha hb hc)).trans
    (MulEquiv.subgroupCongr (range_toReflectionGroup ha hb hc))

/-- Defining formula for `equivEvenLengthSubgroup ha hb hc`. -/
theorem equivEvenLengthSubgroup_def (g : TriangleGroup a b c) :
    equivEvenLengthSubgroup ha hb hc g =
      ⟨toReflectionGroup ha hb hc g,
        range_toReflectionGroup ha hb hc ▸ ⟨g, rfl⟩⟩ := by
  ext
  simp [equivEvenLengthSubgroup, MonoidHom.ofInjective_apply]

/-- Coercion of `equivEvenLengthSubgroup ha hb hc g` to the reflection group equals
`toReflectionGroup ha hb hc g`. -/
@[simp, grind =]
theorem coe_equivEvenLengthSubgroup_apply (g : TriangleGroup a b c) :
    (equivEvenLengthSubgroup ha hb hc g :
      (triangleCoxeterMatrix a b c ha hb hc).Group) =
      toReflectionGroup ha hb hc g := by
  simp [equivEvenLengthSubgroup, MonoidHom.ofInjective_apply]

/-- The cardinality of the full reflection triangle Coxeter group `W(a, b, c)` is twice the
cardinality of the oriented triangle group `Δ(a, b, c)` (with `0 = 2 * 0` when infinite). -/
theorem natCard_reflectionTriangleGroup :
    Nat.card (triangleCoxeterMatrix a b c ha hb hc).Group =
      2 * Nat.card (TriangleGroup a b c) := by
  calc
    Nat.card (triangleCoxeterMatrix a b c ha hb hc).Group
      = Nat.card (TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)) :=
        Nat.card_congr (extendedEquivReflectionGroup ha hb hc).symm.toEquiv
    _ = Nat.card (TriangleGroup a b c) * Nat.card (Multiplicative (ZMod 2)) :=
        SemidirectProduct.card
    _ = 2 * Nat.card (TriangleGroup a b c) := by
        simp [mul_comm]

/-- The full reflection triangle Coxeter group `W(a, b, c)` is finite if and only if the oriented
triangle group `Δ(a, b, c)` is finite. -/
theorem finite_reflectionTriangleGroup_iff :
    Finite (triangleCoxeterMatrix a b c ha hb hc).Group ↔ Finite (TriangleGroup a b c) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact Finite.of_injective _ (toReflectionGroup_injective ha hb hc)
  · have : Finite (TriangleGroup a b c ⋊[reflAct a b c] Multiplicative (ZMod 2)) :=
      Finite.of_equiv _ SemidirectProduct.equivProd.symm
    exact Finite.of_equiv _ (extendedEquivReflectionGroup ha hb hc).toEquiv

/-- For `a ≠ 1`, `b ≠ 1`, and `c ≠ 1`, the full reflection triangle Coxeter group `W(a, b, c)` is
finite if and only if `a ≠ 0`, `b ≠ 0`, `c ≠ 0`, and `0 < orbifoldEulerChar a b c`. -/
theorem finite_reflectionTriangleGroup_iff_orbifoldEulerChar_pos :
    Finite (triangleCoxeterMatrix a b c ha hb hc).Group ↔
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ 0 < orbifoldEulerChar a b c := by
  rw [finite_reflectionTriangleGroup_iff, finite_iff]
  simp [ha, hb, hc]

/-- When `a ≠ 1`, `b ≠ 1`, and `c ≠ 1`, the first distinguished generator `x a b c` of
`Δ(a, b, c)` has exact order `a`. -/
theorem orderOf_x_of_ne_one (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) :
    orderOf (x a b c) = a := by
  let cs := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem
  rw [← orderOf_injective (toReflectionGroup ha hb hc)
    (toReflectionGroup_injective ha hb hc) (x a b c), toReflectionGroup_x]
  exact (cs.orderOf_simple_mul_simple 2 1).trans (triangleCoxeterMatrix_two_one ha hb hc)

/-- When `a ≠ 1`, `b ≠ 1`, and `c ≠ 1`, the second distinguished generator `y a b c` of
`Δ(a, b, c)` has exact order `b`. -/
theorem orderOf_y_of_ne_one (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) :
    orderOf (y a b c) = b := by
  let cs := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem
  rw [← orderOf_injective (toReflectionGroup ha hb hc)
    (toReflectionGroup_injective ha hb hc) (y a b c), toReflectionGroup_y]
  exact (cs.orderOf_simple_mul_simple 0 2).trans (triangleCoxeterMatrix_zero_two ha hb hc)

/-- When `a ≠ 1`, `b ≠ 1`, and `c ≠ 1`, the third distinguished generator `z a b c` of
`Δ(a, b, c)` has exact order `c`. -/
theorem orderOf_z_of_ne_one (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1) :
    orderOf (z a b c) = c := by
  let cs := (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem
  rw [← orderOf_injective (toReflectionGroup ha hb hc)
    (toReflectionGroup_injective ha hb hc) (z a b c), toReflectionGroup_z]
  exact (cs.orderOf_simple_mul_simple 1 0).trans (triangleCoxeterMatrix_one_zero ha hb hc)

/-- Tits' faithful three-dimensional real linear representation of `Δ(a, b, c)` for `a, b, c ≠ 1`,
obtained by composing `toReflectionGroup` with the standard geometric representation of
`W(a, b, c)` and transporting along `Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3)` into
`LinearMap.GeneralLinearGroup ℝ (Fin 3 → ℝ)`. -/
noncomputable def linearRep :
    TriangleGroup a b c →* LinearMap.GeneralLinearGroup ℝ (Fin 3 → ℝ) :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3))).toMonoidHom.comp
    ((triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.geometricRepresentation.asGroupHom.comp
      (toReflectionGroup ha hb hc))

/-- Defining formula for `linearRep ha hb hc` on elements of `TriangleGroup a b c`. -/
theorem linearRep_def (g : TriangleGroup a b c) :
    linearRep ha hb hc g =
      LinearMap.GeneralLinearGroup.congrLinearEquiv
        (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3))
        ((triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.geometricRepresentation.asGroupHom
          (toReflectionGroup ha hb hc g)) := (rfl)

/-- Tits' three-dimensional real linear representation `linearRep` of `Δ(a, b, c)` is injective
whenever `a ≠ 1`, `b ≠ 1`, and `c ≠ 1`. -/
theorem linearRep_injective : Function.Injective (linearRep ha hb hc) := by
  intro g₁ g₂ h
  rw [linearRep_def, linearRep_def] at h
  have h₁ := (LinearMap.GeneralLinearGroup.congrLinearEquiv
    (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin 3))).injective h
  have h₂ :=
    (triangleCoxeterMatrix a b c ha hb hc).toCoxeterSystem.geometricRepresentation_injective
      (congrArg Units.val h₁)
  exact toReflectionGroup_injective ha hb hc h₂

end Entries

end CoxeterEmbedding

section GeneratorOrders

/-- Unconditional exact order formula for the first distinguished generator `x a b c` of
`Δ(a, b, c)` across all `a, b, c : ℕ`. -/
@[simp, grind =]
theorem orderOf_x (a b c : ℕ) :
    orderOf (x a b c) =
      if b = 1 then Nat.gcd a c else if c = 1 then Nat.gcd a b else a := by
  by_cases hb : b = 1
  · subst hb
    simp only [↓reduceIte]
    rw [← MulEquiv.orderOf_eq (rotate (a := a) (b := 1) (c := c)) (x a 1 c), rotate_x,
      ← MulEquiv.orderOf_eq (equivCyclic c a) (z 1 c a), equivCyclic_z]
    have hinv : Multiplicative.ofAdd (-1 : ZMod (Nat.gcd c a)) =
        (Multiplicative.ofAdd (1 : ZMod (Nat.gcd c a)))⁻¹ := rfl
    rw [hinv, orderOf_inv, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one, Nat.gcd_comm]
  · by_cases hc : c = 1
    · subst hc
      simp only [hb, ↓reduceIte]
      rw [← MulEquiv.orderOf_eq (rotate (a := a) (b := b) (c := 1)) (x a b 1), rotate_x,
        ← MulEquiv.orderOf_eq (rotate (a := b) (b := 1) (c := a)) (z b 1 a), rotate_z,
        ← MulEquiv.orderOf_eq (equivCyclic a b) (y 1 a b), equivCyclic_y,
        orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    · simp only [hb, hc, ↓reduceIte]
      by_cases ha : a = 1
      · subst ha
        have hx : x 1 b c = 1 := by simpa using x_pow 1 b c
        rw [hx, orderOf_one]
      · exact orderOf_x_of_ne_one ha hb hc

/-- Unconditional exact order formula for the second distinguished generator `y a b c` of
`Δ(a, b, c)` across all `a, b, c : ℕ`. -/
@[simp, grind =]
theorem orderOf_y (a b c : ℕ) :
    orderOf (y a b c) =
      if a = 1 then Nat.gcd b c else if c = 1 then Nat.gcd a b else b := by
  rw [← MulEquiv.orderOf_eq (rotate (a := a) (b := b) (c := c)) (y a b c), rotate_y,
    orderOf_x b c a]
  by_cases hc : c = 1
  · subst hc
    simp only [↓reduceIte, Nat.gcd_comm b a]
    split_ifs with ha
    · subst ha
      simp
    · rfl
  · simp [hc]

/-- Unconditional exact order formula for the third distinguished generator `z a b c` of
`Δ(a, b, c)` across all `a, b, c : ℕ`. -/
@[simp, grind =]
theorem orderOf_z (a b c : ℕ) :
    orderOf (z a b c) =
      if a = 1 then Nat.gcd b c else if b = 1 then Nat.gcd a c else c := by
  rw [← MulEquiv.orderOf_eq (rotate (a := a) (b := b) (c := c)) (z a b c), rotate_z,
    orderOf_y b c a]
  by_cases ha : a = 1
  · subst ha
    simp only [↓reduceIte]
    split_ifs with hb
    · subst hb
      simp
    · rfl
  · simp [ha, Nat.gcd_comm c a]

end GeneratorOrders

section Witnesses

/-- The full reflection tetrahedral Coxeter group `W(2, 3, 3)` has cardinality `24`. -/
theorem natCard_reflectionTriangleGroup_two_three_three :
    Nat.card (triangleCoxeterMatrix 2 3 3 (by decide) (by decide) (by decide)).Group = 24 := by
  rw [natCard_reflectionTriangleGroup, natCard_two_three_three]

/-- The full reflection octahedral Coxeter group `W(2, 3, 4)` has cardinality `48`. -/
theorem natCard_reflectionTriangleGroup_two_three_four :
    Nat.card (triangleCoxeterMatrix 2 3 4 (by decide) (by decide) (by decide)).Group = 48 := by
  rw [natCard_reflectionTriangleGroup, natCard_two_three_four]

/-- The full reflection icosahedral Coxeter group `W(2, 3, 5)` has cardinality `120`. -/
theorem natCard_reflectionTriangleGroup_two_three_five :
    Nat.card (triangleCoxeterMatrix 2 3 5 (by decide) (by decide) (by decide)).Group = 120 := by
  rw [natCard_reflectionTriangleGroup, natCard_two_three_five]

/-- For every `m ≠ 1`, the full reflection dihedral Coxeter group `W(2, 2, m)` has cardinality
`4 * m`. -/
theorem natCard_reflectionTriangleGroup_two_two (m : ℕ) (hm : m ≠ 1) :
    Nat.card (triangleCoxeterMatrix 2 2 m (by decide) (by decide) hm).Group = 4 * m := by
  rw [natCard_reflectionTriangleGroup, natCard_two_two]
  ring

/-- In `Δ(2, 1, 3)`, the parameter `b = 1` forces `x 2 1 3` to have order `1` (`≠ 2`), witnessing
the necessity of `b ≠ 1` in `orderOf_x_of_ne_one`. -/
theorem orderOf_x_two_one_three : orderOf (x 2 1 3) = 1 := by
  simp

end Witnesses

end TauCeti.TriangleGroup

end
