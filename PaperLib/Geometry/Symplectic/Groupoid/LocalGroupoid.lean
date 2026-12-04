module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.Basic

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Set-Theoretic Local Groupoids, Cyclic Index Shifts, and Right-Associated $n$-Cycles

Foundational theory of cyclic index arithmetic on `Fin n`, set-theoretic local groupoids,
pullback along bijections, and right-associated partial chain products and $n$-cycles:

1. **Cyclic `Fin n` index helpers**: `SymplecticGroupoid.cyclicSucc`,
   `SymplecticGroupoid.cyclicPred`, and the bijection
   `SymplecticGroupoid.cyclicSuccEquiv : Fin n ≃ Fin n`, with inverse cancellation laws, values on
   `n = 1`, `n = 2`, and `n = 3`, and explicit piecewise formulas when `k.val + 1 < n` versus
   `k.val + 1 = n`.
2. **Set-theoretic local groupoids**: `SymplecticGroupoid.LocalGroupoid M S`, encoding source,
   target, unit, partial inversion on `invDom`, and partial multiplication on `mulDom`, together
   with unit injectivity, source/target surjectivity, local inverse cancellation, and equivalence
   pullback `SymplecticGroupoid.LocalGroupoid.comapEquiv`.
3. **Right-associated chain products and $n$-cycles**:
   `SymplecticGroupoid.LocalGroupoid.IsChainProduct`,
   `SymplecticGroupoid.LocalGroupoid.IsNCycle`, and
   `SymplecticGroupoid.LocalGroupoid.nCycleSet`, proving unit-diagonal membership, the exact
   characterization of $1$-cycles as the unit image, $2$-cycle construction and characterization
   via inversion, explicit $3$-cycle conditions, and invariance under `comapEquiv`.

## Main declarations

* `SymplecticGroupoid.cyclicSucc`, `SymplecticGroupoid.cyclicPred`,
  `SymplecticGroupoid.cyclicSuccEquiv`.
* `SymplecticGroupoid.LocalGroupoid`, `SymplecticGroupoid.LocalGroupoid.comapEquiv`.
* `SymplecticGroupoid.LocalGroupoid.IsChainProduct`,
  `SymplecticGroupoid.LocalGroupoid.IsNCycle`,
  `SymplecticGroupoid.LocalGroupoid.nCycleSet`,
  `SymplecticGroupoid.LocalGroupoid.unit_diag_mem_nCycleSet`,
  `SymplecticGroupoid.LocalGroupoid.mem_nCycleSet_one_iff`,
  `SymplecticGroupoid.LocalGroupoid.mem_nCycleSet_two_of_inv`,
  `SymplecticGroupoid.LocalGroupoid.mem_nCycleSet_two_iff_of_mem_invDom`,
  `SymplecticGroupoid.LocalGroupoid.mem_nCycleSet_three_iff`,
  `SymplecticGroupoid.LocalGroupoid.isNCycle_comapEquiv_iff`.
-/

public section

open Function Set

namespace SymplecticGroupoid

/-! ### 1. Cyclic index helpers on `Fin n` -/

section CyclicFin

/-- Cyclic successor $k \mapsto (k + 1) \bmod n$ on `Fin n`. -/
def cyclicSucc {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- Cyclic predecessor $k \mapsto (k + n - 1) \bmod n$ on `Fin n`. -/
def cyclicPred {n : ℕ} (k : Fin n) : Fin n :=
  ⟨(k.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩

/-- Definitional unfolding of `SymplecticGroupoid.cyclicSucc`. -/
theorem cyclicSucc_def {n : ℕ} (k : Fin n) :
    cyclicSucc k = ⟨(k.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by rfl

/-- Definitional unfolding of `SymplecticGroupoid.cyclicPred`. -/
theorem cyclicPred_def {n : ℕ} (k : Fin n) :
    cyclicPred k = ⟨(k.val + n - 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)⟩ := by rfl

@[simp, grind =]
theorem val_cyclicSucc {n : ℕ} (k : Fin n) : (cyclicSucc k).val = (k.val + 1) % n := by rfl

@[simp, grind =]
theorem val_cyclicPred {n : ℕ} (k : Fin n) : (cyclicPred k).val = (k.val + n - 1) % n := by rfl

@[simp, grind =]
theorem cyclicPred_cyclicSucc {n : ℕ} (k : Fin n) : cyclicPred (cyclicSucc k) = k := by
  ext
  simp only [val_cyclicPred, val_cyclicSucc]
  by_cases h : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt h, show k.val + 1 + n - 1 = k.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  · have hk : k.val + 1 = n := by have := k.isLt; omega
    rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
    omega

@[simp, grind =]
theorem cyclicSucc_cyclicPred {n : ℕ} (k : Fin n) : cyclicSucc (cyclicPred k) = k := by
  ext
  simp only [val_cyclicSucc, val_cyclicPred]
  by_cases h : k.val = 0
  · have hmod : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by have := k.isLt; omega)
    rw [h, zero_add, hmod, show n - 1 + 1 = n by have := k.isLt; omega, Nat.mod_self]
  · have hlt : k.val - 1 < n := by have := k.isLt; omega
    rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt k.isLt]

/-- The cyclic shift permutation $k \mapsto (k + 1) \bmod n$ on `Fin n`, with inverse
`SymplecticGroupoid.cyclicPred`. -/
def cyclicSuccEquiv {n : ℕ} : Fin n ≃ Fin n where
  toFun := cyclicSucc
  invFun := cyclicPred
  left_inv := cyclicPred_cyclicSucc
  right_inv := cyclicSucc_cyclicPred

@[simp, grind =]
theorem cyclicSuccEquiv_apply {n : ℕ} (k : Fin n) : cyclicSuccEquiv k = cyclicSucc k := by rfl

@[simp, grind =]
theorem cyclicSuccEquiv_symm_apply {n : ℕ} (k : Fin n) :
    cyclicSuccEquiv.symm k = cyclicPred k := by rfl

theorem cyclicSucc_eq_iff {n : ℕ} {j k : Fin n} : cyclicSucc j = k ↔ j = cyclicPred k :=
  cyclicSuccEquiv.eq_symm_apply.symm

theorem cyclicPred_eq_iff {n : ℕ} {j k : Fin n} : cyclicPred j = k ↔ j = cyclicSucc k :=
  cyclicSuccEquiv.symm_apply_eq

@[simp]
theorem cyclicSucc_fin_one (k : Fin 1) : cyclicSucc k = k := Subsingleton.elim _ _

@[simp]
theorem cyclicPred_fin_one (k : Fin 1) : cyclicPred k = k := Subsingleton.elim _ _

@[simp]
theorem cyclicSucc_zero_fin_two : cyclicSucc (0 : Fin 2) = 1 := by rfl

@[simp]
theorem cyclicSucc_one_fin_two : cyclicSucc (1 : Fin 2) = 0 := by rfl

@[simp]
theorem cyclicSucc_zero_fin_three : cyclicSucc (0 : Fin 3) = 1 := by rfl

@[simp]
theorem cyclicSucc_one_fin_three : cyclicSucc (1 : Fin 3) = 2 := by rfl

@[simp]
theorem cyclicSucc_two_fin_three : cyclicSucc (2 : Fin 3) = 0 := by rfl

/-- When $k + 1 < n$ (in particular on non-final indices for $2 \le n$), `cyclicSucc k` advances
the underlying natural number by $1$. -/
theorem val_cyclicSucc_of_lt {n : ℕ} {k : Fin n} (h : k.val + 1 < n) :
    (cyclicSucc k).val = k.val + 1 :=
  Nat.mod_eq_of_lt h

/-- Explicit value of `cyclicSucc k` when $k + 1 < n$. -/
theorem cyclicSucc_eq_of_lt {n : ℕ} {k : Fin n} (h : k.val + 1 < n) :
    cyclicSucc k = ⟨k.val + 1, h⟩ :=
  Fin.ext (val_cyclicSucc_of_lt h)

/-- When $k + 1 = n$, `cyclicSucc k` wraps around to index $0$. -/
theorem val_cyclicSucc_of_eq {n : ℕ} {k : Fin n} (h : k.val + 1 = n) :
    (cyclicSucc k).val = 0 := by simp [h]

/-- Explicit wrap-around value of `cyclicSucc k` when $k + 1 = n$. -/
theorem cyclicSucc_eq_of_eq {n : ℕ} {k : Fin n} (h : k.val + 1 = n) :
    cyclicSucc k = ⟨0, Nat.zero_lt_of_lt k.isLt⟩ :=
  Fin.ext (val_cyclicSucc_of_eq h)

/-- For $2 \le n$, `cyclicSucc` has no fixed points on `Fin n`. -/
theorem cyclicSucc_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) : cyclicSucc k ≠ k := by
  intro h
  have hval := congrArg Fin.val h
  by_cases hlt : k.val + 1 < n
  · rw [val_cyclicSucc_of_lt hlt] at hval; omega
  · rw [val_cyclicSucc_of_eq (by have := k.isLt; omega)] at hval; omega

@[simp]
theorem cyclicSucc_castSucc {m : ℕ} (k : Fin m) : cyclicSucc k.castSucc = k.succ :=
  Fin.ext (val_cyclicSucc_of_lt (Nat.succ_lt_succ k.isLt))

@[simp]
theorem cyclicSucc_last (m : ℕ) : cyclicSucc (Fin.last m) = 0 :=
  Fin.ext (val_cyclicSucc_of_eq rfl)

end CyclicFin

/-! ### 2. Set-theoretic local groupoids and equivalence pullback -/

/-- A set-theoretic local groupoid $S \rightrightarrows M$ over object type $M$ with morphism
type $S$, equipped with source and target maps, unit map, an inversion domain `invDom` with
involutive partial inversion, and a multiplication domain `mulDom` inside composable pairs with
locally associative partial multiplication. -/
@[ext]
structure LocalGroupoid (M S : Type*) where
  /-- Source map $s : S \to M$. -/
  src : S → M
  /-- Target map $t : S \to M$. -/
  tgt : S → M
  /-- Unit (identity morphism) map $\epsilon : M \to S$. -/
  unit : M → S
  /-- Domain of invertibility in $S$. -/
  invDom : Set S
  /-- Totalized inversion map $i : S \to S$, governed on `invDom` by the groupoid axioms. -/
  inv : S → S
  /-- Domain of composability in $S \times S$. -/
  mulDom : Set (S × S)
  /-- Totalized multiplication map $m : S \to S \to S$, governed on `mulDom` by the groupoid
  axioms. -/
  mul : S → S → S
  /-- Every unit $\epsilon(x)$ has source $x$. -/
  src_unit : ∀ x, src (unit x) = x
  /-- Every unit $\epsilon(x)$ has target $x$. -/
  tgt_unit : ∀ x, tgt (unit x) = x
  /-- Every unit lies in the inversion domain. -/
  unit_mem_invDom : ∀ x, unit x ∈ invDom
  /-- The inversion domain is closed under `inv`. -/
  inv_mem_invDom : ∀ {a}, a ∈ invDom → inv a ∈ invDom
  /-- Inversion is involutive on `invDom`. -/
  inv_inv : ∀ {a}, a ∈ invDom → inv (inv a) = a
  /-- Units are fixed by inversion. -/
  inv_unit : ∀ x, inv (unit x) = unit x
  /-- Source of an inverse on `invDom` equals the original target. -/
  src_inv : ∀ {a}, a ∈ invDom → src (inv a) = tgt a
  /-- Target of an inverse on `invDom` equals the original source. -/
  tgt_inv : ∀ {a}, a ∈ invDom → tgt (inv a) = src a
  /-- Every pair in `mulDom` satisfies the matching condition $s(a) = t(b)$. -/
  composable_of_mem_mulDom : ∀ {p}, p ∈ mulDom → src p.1 = tgt p.2
  /-- Every pair of identical units $(\epsilon(x), \epsilon(x))$ is multipliable. -/
  unit_pair_mem_mulDom : ∀ x, (unit x, unit x) ∈ mulDom
  /-- Source of a product $a b$ equals $s(b)$ when $(a, b) \in \mathrm{mulDom}$. -/
  src_mul : ∀ {a b}, (a, b) ∈ mulDom → src (mul a b) = src b
  /-- Target of a product $a b$ equals $t(a)$ when $(a, b) \in \mathrm{mulDom}$. -/
  tgt_mul : ∀ {a b}, (a, b) ∈ mulDom → tgt (mul a b) = tgt a
  /-- Left multiplication by $\epsilon(t(a))$ is defined for every $a$. -/
  unit_left_mem_mulDom : ∀ a, (unit (tgt a), a) ∈ mulDom
  /-- Left unit law $\epsilon(t(a)) \cdot a = a$. -/
  mul_unit_left : ∀ a, mul (unit (tgt a)) a = a
  /-- Right multiplication by $\epsilon(s(a))$ is defined for every $a$. -/
  unit_right_mem_mulDom : ∀ a, (a, unit (src a)) ∈ mulDom
  /-- Right unit law $a \cdot \epsilon(s(a)) = a$. -/
  mul_unit_right : ∀ a, mul a (unit (src a)) = a
  /-- Right inverse multiplication $(a, a^{-1})$ is defined on `invDom`. -/
  mul_inv_right_mem_mulDom : ∀ {a}, a ∈ invDom → (a, inv a) ∈ mulDom
  /-- Right inverse law $a \cdot a^{-1} = \epsilon(t(a))$ on `invDom`. -/
  mul_inv_right : ∀ {a}, a ∈ invDom → mul a (inv a) = unit (tgt a)
  /-- Left inverse multiplication $(a^{-1}, a)$ is defined on `invDom`. -/
  mul_inv_left_mem_mulDom : ∀ {a}, a ∈ invDom → (inv a, a) ∈ mulDom
  /-- Left inverse law $a^{-1} \cdot a = \epsilon(s(a))$ on `invDom`. -/
  mul_inv_left : ∀ {a}, a ∈ invDom → mul (inv a) a = unit (src a)
  /-- Local associativity whenever all four intermediate and outer pairs lie in `mulDom`. -/
  mul_assoc : ∀ {a b c}, (a, b) ∈ mulDom → (b, c) ∈ mulDom →
    (mul a b, c) ∈ mulDom → (a, mul b c) ∈ mulDom →
    mul (mul a b) c = mul a (mul b c)

namespace LocalGroupoid

attribute [simp] src_unit tgt_unit unit_mem_invDom inv_unit unit_pair_mem_mulDom
  unit_left_mem_mulDom mul_unit_left unit_right_mem_mulDom mul_unit_right

section BasicAPI

variable {M S : Type*} (G : LocalGroupoid M S)

/-- `G.unit` is a right inverse to `G.src` (`G.src` is a left inverse to `G.unit`). -/
theorem unit_leftInverse_src : LeftInverse G.src G.unit := G.src_unit

/-- `G.unit` is a right inverse to `G.tgt` (`G.tgt` is a left inverse to `G.unit`). -/
theorem unit_leftInverse_tgt : LeftInverse G.tgt G.unit := G.tgt_unit

/-- The unit map $\epsilon : M \to S$ of any local groupoid is injective. -/
theorem unit_injective : Injective G.unit := G.unit_leftInverse_src.injective

@[simp]
theorem unit_inj {x y : M} : G.unit x = G.unit y ↔ x = y := G.unit_injective.eq_iff

/-- The source map $s : S \to M$ of any local groupoid is surjective. -/
theorem surjective_src : Surjective G.src := G.unit_leftInverse_src.surjective

/-- The target map $t : S \to M$ of any local groupoid is surjective. -/
theorem surjective_tgt : Surjective G.tgt := G.unit_leftInverse_tgt.surjective

@[simp]
theorem mul_unit_unit (x : M) : G.mul (G.unit x) (G.unit x) = G.unit x := by
  have h := G.mul_unit_left (G.unit x)
  rwa [G.tgt_unit] at h

/-- Inversion is injective on `invDom`. -/
theorem inv_injOn : InjOn G.inv G.invDom := fun _ ha _ hb h ↦ by
  rw [← G.inv_inv ha, h, G.inv_inv hb]

/-- Local left-cancellation of an invertible morphism $a \in \mathrm{invDom}$: if $(a, b) \in
\mathrm{mulDom}$ and $a \cdot b = \epsilon(t(a))$, then $b = a^{-1}$. -/
theorem eq_inv_of_mul_eq_unit_tgt {a b : S} (ha : a ∈ G.invDom) (hab : (a, b) ∈ G.mulDom)
    (hmul : G.mul a b = G.unit (G.tgt a)) : b = G.inv a := by
  have hst : G.src a = G.tgt b := G.composable_of_mem_mulDom hab
  have h1 : (G.inv a, a) ∈ G.mulDom := G.mul_inv_left_mem_mulDom ha
  have h2 : (G.mul (G.inv a) a, b) ∈ G.mulDom := by
    rw [G.mul_inv_left ha, hst]; exact G.unit_left_mem_mulDom b
  have h3 : (G.inv a, G.mul a b) ∈ G.mulDom := by
    rw [hmul, ← G.src_inv ha]; exact G.unit_right_mem_mulDom (G.inv a)
  have hassoc := G.mul_assoc h1 hab h2 h3
  rw [G.mul_inv_left ha, hst, G.mul_unit_left, hmul, ← G.src_inv ha, G.mul_unit_right] at hassoc
  exact hassoc

end BasicAPI

section ComapEquiv

variable {M S S' S'' : Type*}

/-- Pull back a local groupoid structure on $S'$ along a bijection $e : S \simeq S'$ leaving the
base $M$ fixed. -/
def comapEquiv (G : LocalGroupoid M S') (e : S ≃ S') : LocalGroupoid M S where
  src a := G.src (e a)
  tgt a := G.tgt (e a)
  unit x := e.symm (G.unit x)
  invDom := e ⁻¹' G.invDom
  inv a := e.symm (G.inv (e a))
  mulDom := Prod.map e e ⁻¹' G.mulDom
  mul a b := e.symm (G.mul (e a) (e b))
  src_unit x := by simp
  tgt_unit x := by simp
  unit_mem_invDom x := by simp
  inv_mem_invDom ha := by simpa using G.inv_mem_invDom ha
  inv_inv ha := by simp [G.inv_inv ha]
  inv_unit x := by simp
  src_inv ha := by simp [G.src_inv ha]
  tgt_inv ha := by simp [G.tgt_inv ha]
  composable_of_mem_mulDom hp := G.composable_of_mem_mulDom hp
  unit_pair_mem_mulDom x := by simp
  src_mul hab := by simp [G.src_mul hab]
  tgt_mul hab := by simp [G.tgt_mul hab]
  unit_left_mem_mulDom a := by simp
  mul_unit_left a := by simp
  unit_right_mem_mulDom a := by simp
  mul_unit_right a := by simp
  mul_inv_right_mem_mulDom ha := by simpa using G.mul_inv_right_mem_mulDom ha
  mul_inv_right ha := by simp [G.mul_inv_right ha]
  mul_inv_left_mem_mulDom ha := by simpa using G.mul_inv_left_mem_mulDom ha
  mul_inv_left ha := by simp [G.mul_inv_left ha]
  mul_assoc hab hbc hab_c ha_bc := by
    simp only [mem_preimage, Prod.map_apply, Equiv.apply_symm_apply] at hab hbc hab_c ha_bc
    simp [G.mul_assoc hab hbc hab_c ha_bc]

@[simp, grind =]
theorem comapEquiv_src (G : LocalGroupoid M S') (e : S ≃ S') (a : S) :
    (G.comapEquiv e).src a = G.src (e a) := by rfl

@[simp, grind =]
theorem comapEquiv_tgt (G : LocalGroupoid M S') (e : S ≃ S') (a : S) :
    (G.comapEquiv e).tgt a = G.tgt (e a) := by rfl

@[simp, grind =]
theorem comapEquiv_unit (G : LocalGroupoid M S') (e : S ≃ S') (x : M) :
    (G.comapEquiv e).unit x = e.symm (G.unit x) := by rfl

@[simp, grind =]
theorem comapEquiv_invDom (G : LocalGroupoid M S') (e : S ≃ S') :
    (G.comapEquiv e).invDom = e ⁻¹' G.invDom := by rfl

theorem mem_comapEquiv_invDom_iff (G : LocalGroupoid M S') (e : S ≃ S') (a : S) :
    a ∈ (G.comapEquiv e).invDom ↔ e a ∈ G.invDom := Iff.rfl

@[simp, grind =]
theorem comapEquiv_inv (G : LocalGroupoid M S') (e : S ≃ S') (a : S) :
    (G.comapEquiv e).inv a = e.symm (G.inv (e a)) := by rfl

@[simp, grind =]
theorem comapEquiv_mulDom (G : LocalGroupoid M S') (e : S ≃ S') :
    (G.comapEquiv e).mulDom = Prod.map e e ⁻¹' G.mulDom := by rfl

theorem mem_comapEquiv_mulDom_iff (G : LocalGroupoid M S') (e : S ≃ S') (p : S × S) :
    p ∈ (G.comapEquiv e).mulDom ↔ (e p.1, e p.2) ∈ G.mulDom := Iff.rfl

@[simp, grind =]
theorem comapEquiv_mul (G : LocalGroupoid M S') (e : S ≃ S') (a b : S) :
    (G.comapEquiv e).mul a b = e.symm (G.mul (e a) (e b)) := by rfl

@[simp]
theorem comapEquiv_refl (G : LocalGroupoid M S) : G.comapEquiv (Equiv.refl S) = G := by
  ext <;> rfl

/-- Contravariant functoriality of `comapEquiv` under composition of bijections. -/
theorem comapEquiv_trans (G : LocalGroupoid M S'') (e₁ : S ≃ S') (e₂ : S' ≃ S'') :
    G.comapEquiv (e₁.trans e₂) = (G.comapEquiv e₂).comapEquiv e₁ := by
  ext <;> rfl

@[simp]
theorem comapEquiv_symm_comapEquiv (G : LocalGroupoid M S') (e : S ≃ S') :
    (G.comapEquiv e).comapEquiv e.symm = G := by
  rw [← comapEquiv_trans, Equiv.symm_trans_self, comapEquiv_refl]

end ComapEquiv

/-! ### 3. Right-associated chain products and $n$-cycles -/

section Cycles

variable {M S S' : Type*}

/-- Right-associated partial chain product on a list of morphisms in a local groupoid `G`: empty
lists have no product, singleton `[a]` evaluates to `a`, and `a :: b :: rest` evaluates to `res`
iff `b :: rest` evaluates to some `c` with `(a, c) ∈ G.mulDom` and `G.mul a c = res`. -/
def IsChainProduct (G : LocalGroupoid M S) : List S → S → Prop
  | [], _ => False
  | [a], res => a = res
  | a :: b :: rest, res =>
      ∃ c, G.IsChainProduct (b :: rest) c ∧ (a, c) ∈ G.mulDom ∧ G.mul a c = res

@[simp]
theorem isChainProduct_nil (G : LocalGroupoid M S) (res : S) : ¬ G.IsChainProduct [] res := by
  intro h; exact h

@[simp, grind =]
theorem isChainProduct_singleton (G : LocalGroupoid M S) (a res : S) :
    G.IsChainProduct [a] res ↔ a = res := by rfl

theorem isChainProduct_cons_cons (G : LocalGroupoid M S) (a b : S) (rest : List S) (res : S) :
    G.IsChainProduct (a :: b :: rest) res ↔
      ∃ c, G.IsChainProduct (b :: rest) c ∧ (a, c) ∈ G.mulDom ∧ G.mul a c = res := by rfl

theorem isChainProduct_pair_iff (G : LocalGroupoid M S) (a b res : S) :
    G.IsChainProduct [a, b] res ↔ (a, b) ∈ G.mulDom ∧ G.mul a b = res := by
  simp [isChainProduct_cons_cons]

theorem isChainProduct_triple_iff (G : LocalGroupoid M S) (a b c res : S) :
    G.IsChainProduct [a, b, c] res ↔
      (b, c) ∈ G.mulDom ∧ (a, G.mul b c) ∈ G.mulDom ∧ G.mul a (G.mul b c) = res := by
  rw [isChainProduct_cons_cons]
  constructor
  · rintro ⟨d, hd, had, rfl⟩
    obtain ⟨hbc, rfl⟩ := (isChainProduct_pair_iff G b c d).1 hd
    exact ⟨hbc, had, rfl⟩
  · rintro ⟨hbc, habc, rfl⟩
    exact ⟨G.mul b c, (isChainProduct_pair_iff G b c _).2 ⟨hbc, rfl⟩, habc, rfl⟩

/-- Right-associated chain products in a local groupoid are uniquely determined when defined. -/
theorem IsChainProduct.unique {G : LocalGroupoid M S} {l : List S} {r₁ r₂ : S}
    (h₁ : G.IsChainProduct l r₁) (h₂ : G.IsChainProduct l r₂) : r₁ = r₂ := by
  induction l generalizing r₁ r₂ with
  | nil => exact False.elim (G.isChainProduct_nil _ h₁)
  | cons a tail ih =>
    cases tail with
    | nil =>
      rw [isChainProduct_singleton] at h₁ h₂
      exact h₁.symm.trans h₂
    | cons b rest =>
      rw [isChainProduct_cons_cons] at h₁ h₂
      rcases h₁ with ⟨c₁, hc₁, _, rfl⟩
      rcases h₂ with ⟨c₂, hc₂, _, rfl⟩
      rw [ih hc₁ hc₂]

/-- Replicating a unit $\epsilon(x)$ $n \ge 1$ times yields a right-associated chain product
equal to $\epsilon(x)$. -/
theorem isChainProduct_replicate_unit (G : LocalGroupoid M S) {n : ℕ} (hn : 0 < n) (x : M) :
    G.IsChainProduct (List.replicate n (G.unit x)) (G.unit x) := by
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    cases m with
    | zero => simp
    | succ k =>
      simp only [List.replicate_succ, isChainProduct_cons_cons]
      exact ⟨G.unit x, ih (Nat.succ_pos k), G.unit_pair_mem_mulDom x, G.mul_unit_unit x⟩

@[simp, grind =]
theorem isChainProduct_comapEquiv_iff (G : LocalGroupoid M S') (e : S ≃ S')
    (l : List S) (res : S) :
    (G.comapEquiv e).IsChainProduct l res ↔ G.IsChainProduct (l.map e) (e res) := by
  induction l generalizing res with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      simp only [List.map_cons, isChainProduct_cons_cons, comapEquiv_mulDom, mem_preimage,
        Prod.map_apply, comapEquiv_mul, Equiv.symm_apply_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨c, hc, hac, hmul⟩
        exact ⟨e c, (ih c).1 hc, hac, hmul⟩
      · rintro ⟨c', hc', hac', hmul'⟩
        refine ⟨e.symm c', (ih (e.symm c')).2 ?_, ?_, ?_⟩ <;> simpa using ‹_›

/-- An $n$-tuple $\alpha : \mathrm{Fin}\,n \to S$ is an $n$-cycle of the local groupoid `G` if
cyclic consecutive morphisms are composable ($s(\alpha_k) = t(\alpha_{k+1 \bmod n})$ for all $k$)
and, whenever $0 < n$, the right-associated chain product of $(\alpha_0, \ldots, \alpha_{n-1})$ is
defined and equals $\epsilon(t(\alpha_0))$. -/
def IsNCycle (G : LocalGroupoid M S) {n : ℕ} (α : Fin n → S) : Prop :=
  (∀ k : Fin n, G.src (α k) = G.tgt (α (cyclicSucc k))) ∧
    (∀ hn : 0 < n, G.IsChainProduct (List.ofFn α) (G.unit (G.tgt (α ⟨0, hn⟩))))

/-- Definitional unfolding of `SymplecticGroupoid.LocalGroupoid.IsNCycle`. -/
theorem isNCycle_def (G : LocalGroupoid M S) {n : ℕ} (α : Fin n → S) :
    G.IsNCycle α ↔
      (∀ k : Fin n, G.src (α k) = G.tgt (α (cyclicSucc k))) ∧
        (∀ hn : 0 < n, G.IsChainProduct (List.ofFn α) (G.unit (G.tgt (α ⟨0, hn⟩)))) := by rfl

/-- The set $\Sigma_n \subseteq S^n$ of $n$-cycles of a local groupoid `G`. -/
def nCycleSet (G : LocalGroupoid M S) (n : ℕ) : Set (Fin n → S) :=
  {α | G.IsNCycle α}

/-- Definitional unfolding of `SymplecticGroupoid.LocalGroupoid.nCycleSet`. -/
theorem nCycleSet_def (G : LocalGroupoid M S) (n : ℕ) :
    G.nCycleSet n = {α | G.IsNCycle α} := by rfl

@[simp, grind =]
theorem mem_nCycleSet_iff (G : LocalGroupoid M S) {n : ℕ} (α : Fin n → S) :
    α ∈ G.nCycleSet n ↔ G.IsNCycle α := by rfl

@[simp]
theorem isNCycle_zero (G : LocalGroupoid M S) (α : Fin 0 → S) : G.IsNCycle α :=
  ⟨fun k ↦ k.elim0, fun hn ↦ absurd hn (lt_irrefl 0)⟩

/-- Every constant unit tuple $(\epsilon(x), \ldots, \epsilon(x))$ is an $n$-cycle. -/
theorem isNCycle_unit_diag (G : LocalGroupoid M S) (n : ℕ) (x : M) :
    G.IsNCycle (fun _ : Fin n ↦ G.unit x) := by
  refine ⟨fun _ ↦ by simp, fun hn ↦ ?_⟩
  rw [List.ofFn_const, G.tgt_unit]
  exact G.isChainProduct_replicate_unit hn x

/-- The unit diagonal $(\epsilon(x), \ldots, \epsilon(x))$ belongs to $\Sigma_n$ for every $n$ and
$x \in M$. -/
theorem unit_diag_mem_nCycleSet (G : LocalGroupoid M S) (n : ℕ) (x : M) :
    (fun _ : Fin n ↦ G.unit x) ∈ G.nCycleSet n :=
  G.isNCycle_unit_diag n x

/-- The set $\Sigma_1$ of $1$-cycles is identified with the unit space $\epsilon(M)$. -/
theorem mem_nCycleSet_one_iff (G : LocalGroupoid M S) (α : Fin 1 → S) :
    α ∈ G.nCycleSet 1 ↔ α 0 ∈ range G.unit := by
  rw [mem_nCycleSet_iff, isNCycle_def]
  constructor
  · intro h
    have hprod := h.2 zero_lt_one
    rw [List.ofFn_succ, List.ofFn_zero, isChainProduct_singleton] at hprod
    exact ⟨G.tgt (α 0), hprod.symm⟩
  · rintro ⟨x, hx⟩
    refine ⟨fun k ↦ ?_, fun _ ↦ ?_⟩
    · rw [Subsingleton.elim k 0, cyclicSucc_fin_one, ← hx, G.src_unit, G.tgt_unit]
    · rw [List.ofFn_succ, List.ofFn_zero, isChainProduct_singleton]
      change α 0 = G.unit (G.tgt (α 0))
      rw [← hx, G.tgt_unit]

/-- For every invertible morphism $a \in \mathrm{invDom}$, the pair $(a, a^{-1})$ forms a
$2$-cycle. -/
theorem mem_nCycleSet_two_of_inv (G : LocalGroupoid M S) {a : S} (ha : a ∈ G.invDom) :
    ![a, G.inv a] ∈ G.nCycleSet 2 := by
  rw [mem_nCycleSet_iff, isNCycle_def]
  refine ⟨fun k ↦ ?_, fun _ ↦ ?_⟩
  · fin_cases k
    · simp [G.tgt_inv ha]
    · simp [G.src_inv ha]
  · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp only [Fin.isValue, Matrix.cons_val_zero, isChainProduct_pair_iff]
    exact ⟨G.mul_inv_right_mem_mulDom ha, G.mul_inv_right ha⟩

/-- Whenever $\alpha_0 \in \mathrm{invDom}$, a $2$-tuple $\alpha : \mathrm{Fin}\,2 \to S$ lies in
$\Sigma_2$ if and only if $\alpha_1 = \alpha_0^{-1}$. -/
theorem mem_nCycleSet_two_iff_of_mem_invDom (G : LocalGroupoid M S) {α : Fin 2 → S}
    (ha : α 0 ∈ G.invDom) :
    α ∈ G.nCycleSet 2 ↔ α 1 = G.inv (α 0) := by
  constructor
  · intro h
    rw [mem_nCycleSet_iff, isNCycle_def] at h
    have hprod := h.2 zero_lt_two
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hprod
    change G.IsChainProduct [α 0, α 1] (G.unit (G.tgt (α 0))) at hprod
    rw [isChainProduct_pair_iff] at hprod
    exact G.eq_inv_of_mul_eq_unit_tgt ha hprod.1 hprod.2
  · intro h
    have hα : α = ![α 0, G.inv (α 0)] := by ext k; fin_cases k <;> simp [h]
    rw [hα]
    exact G.mem_nCycleSet_two_of_inv ha

/-- Explicit characterization of $3$-cycles $\alpha : \mathrm{Fin}\,3 \to S$ in any local
groupoid. -/
theorem mem_nCycleSet_three_iff (G : LocalGroupoid M S) (α : Fin 3 → S) :
    α ∈ G.nCycleSet 3 ↔
      G.src (α 0) = G.tgt (α 1) ∧ G.src (α 1) = G.tgt (α 2) ∧ G.src (α 2) = G.tgt (α 0) ∧
      (α 1, α 2) ∈ G.mulDom ∧ (α 0, G.mul (α 1) (α 2)) ∈ G.mulDom ∧
      G.mul (α 0) (G.mul (α 1) (α 2)) = G.unit (G.tgt (α 0)) := by
  rw [mem_nCycleSet_iff, isNCycle_def]
  constructor
  · rintro ⟨hcyc, hprod⟩
    have hp := hprod (by decide)
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hp
    change G.IsChainProduct [α 0, α 1, α 2] (G.unit (G.tgt (α 0))) at hp
    obtain ⟨hm12, hm012, hmul⟩ := (isChainProduct_triple_iff G _ _ _ _).1 hp
    exact ⟨hcyc 0, hcyc 1, hcyc 2, hm12, hm012, hmul⟩
  · rintro ⟨h01, h12, h20, hm12, hm012, hmul⟩
    refine ⟨fun k ↦ by fin_cases k <;> assumption, fun _ ↦ ?_⟩
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    change G.IsChainProduct [α 0, α 1, α 2] (G.unit (G.tgt (α 0)))
    exact (isChainProduct_triple_iff G _ _ _ _).2 ⟨hm12, hm012, hmul⟩

/-- Pulling back a local groupoid along $e : S \simeq S'$ pulls $n$-cycles back componentwise. -/
@[simp, grind =]
theorem isNCycle_comapEquiv_iff (G : LocalGroupoid M S') (e : S ≃ S') {n : ℕ} (α : Fin n → S) :
    (G.comapEquiv e).IsNCycle α ↔ G.IsNCycle (fun k ↦ e (α k)) := by
  simp only [isNCycle_def, comapEquiv_src, comapEquiv_tgt, comapEquiv_unit,
    isChainProduct_comapEquiv_iff, Equiv.apply_symm_apply, List.map_ofFn]
  rfl

theorem mem_comapEquiv_nCycleSet_iff (G : LocalGroupoid M S') (e : S ≃ S') {n : ℕ}
    (α : Fin n → S) :
    α ∈ (G.comapEquiv e).nCycleSet n ↔ (fun k ↦ e (α k)) ∈ G.nCycleSet n := by
  simp

end Cycles

end LocalGroupoid

end SymplecticGroupoid
