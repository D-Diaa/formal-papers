module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.RepresentationTheory.Cyclic.Automorphism

import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Generator Calculus, Partial Norms, and Coprime-Order Splitting for Cyclic Representations

This module develops the universal generator calculus for linear representations of finite and
infinite cyclic groups over general semirings, rings, and commutative rings, bridging and
generalizing `TauCeti.RepresentationTheory.Cyclic`.

## Main declarations

* `PaperLib.LinearEquiv.cyclicRepresentation`: the `k`-linear representation of
  `Multiplicative (ZMod m)` associated to `T : V ≃ₗ[k] V` satisfying `T ^ m = 1`.
* `PaperLib.AddEquiv.cyclicRepresentation_eq_toIntLinearEquiv`: compatibility identifying
  `AddEquiv.cyclicRepresentation` with `PaperLib.LinearEquiv.cyclicRepresentation` over `ℤ`.
* `PaperLib.Representation.zmodLinearEquiv`: equivalence between `k`-linear representations of
  `Multiplicative (ZMod m)` on `V` and `{T : V ≃ₗ[k] V // T ^ m = 1}`.
* `PaperLib.LinearEquiv.intCyclicRepresentation` and `PaperLib.Representation.intLinearEquiv`:
  infinite cyclic representation associated to `T : V ≃ₗ[k] V` and equivalence
  `Representation k (Multiplicative ℤ) V ≃ (V ≃ₗ[k] V)`.
* `PaperLib.Representation.isIntertwiningMap_iff_of_forall_mem_zpowers`,
  `PaperLib.Representation.IntertwiningMap.ofGenerator`, and
  `PaperLib.Representation.intertwiningMapLinearEquivCommute`: generator characterization and linear
  equivalence for intertwiners of cyclic group representations.
* `PaperLib.LinearMap.cyclicRepResHom`: `k`-linear restriction morphism
  `Rep.res χ (Rep.of (cyclicRepresentation T hT)) ⟶ Rep.of (cyclicRepresentation S hS)`.
* `PaperLib.Representation.forall_apply_mem_submodule_iff_of_forall_mem_zpowers`,
  `PaperLib.Representation.forall_apply_mem_submodule_iff_of_isOfFinOrder`, and
  `PaperLib.Representation.subrepresentationOrderIsoInvariantSubmodule`: generator criteria for
  invariant submodules and order isomorphism for `Subrepresentation ρ`.
* `PaperLib.Representation.cyclicPartialNorm`: the partial norm operator
  `∑ i ∈ Finset.range n, ρ (g ^ i)`, together with addition, generator-commutation, group-norm
  specialization, two-sided telescoping, and universal second-order homotopy identities.
* `PaperLib.Representation.ker_norm_eq_range_id_sub_of_isUnit_card`,
  `PaperLib.Representation.range_norm_eq_invariants_of_isUnit_card`, and
  `PaperLib.Representation.isCompl_invariants_ker_norm_of_isUnit_card`: exactness of the periodic
  cyclic complex and canonical splitting `V = V^G ⊕ ker(norm)` when `IsUnit (Nat.card G : k)`.
* `PaperLib.Representation.ker_norm_intSignRep_ne_range_id_sub` and
  `PaperLib.Representation.ker_norm_ratSignRep_eq_range_id_sub`: nontrivial negative (`ℤ`) and
  positive (`ℚ`) witnesses for the invertible-order exactness hypothesis on `C_2`.
-/

public section

namespace PaperLib

namespace LinearEquiv

section Semiring

variable {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]

section FiniteCyclic

variable {m : ℕ} [NeZero m]

/-- The `k`-linear representation of the finite cyclic group `Multiplicative (ZMod m)` on `V`
associated to a `k`-linear automorphism `T : V ≃ₗ[k] V` satisfying `T ^ m = 1`, sending each
residue class `a` to `T ^ a.val` and `.ofAdd 1` to `T`. -/
noncomputable def cyclicRepresentation (T : V ≃ₗ[k] V) (hT : T ^ m = 1) :
    Representation k (Multiplicative (ZMod m)) V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((TauCeti.zmodMonoidHomEquiv m (V ≃ₗ[k] V)).symm ⟨T, hT⟩)

/-- Definitional expansion of `PaperLib.LinearEquiv.cyclicRepresentation`. -/
theorem cyclicRepresentation_def (T : V ≃ₗ[k] V) (hT : T ^ m = 1) :
    cyclicRepresentation T hT =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
        ((TauCeti.zmodMonoidHomEquiv m (V ≃ₗ[k] V)).symm ⟨T, hT⟩) := by
  rfl

/-- Each residue class `a : ZMod m` acts in `cyclicRepresentation T hT` by `T ^ a.val`. -/
@[grind =]
theorem cyclicRepresentation_ofAdd_apply (T : V ≃ₗ[k] V) (hT : T ^ m = 1) (a : ZMod m) (v : V) :
    cyclicRepresentation T hT (.ofAdd a) v = (T ^ a.val) v := by
  simp [cyclicRepresentation]

/-- The residue class `a : ZMod m` acts in `cyclicRepresentation T hT` by the `a.val`-th iterate
of `T`. -/
theorem cyclicRepresentation_ofAdd_apply_iterate (T : V ≃ₗ[k] V) (hT : T ^ m = 1) (a : ZMod m)
    (v : V) :
    cyclicRepresentation T hT (.ofAdd a) v = (⇑T)^[a.val] v := by
  rw [cyclicRepresentation_ofAdd_apply, pow_apply_eq_iterate]

/-- At the distinguished generator `.ofAdd 1`, `cyclicRepresentation T hT` evaluates to `T`,
including in the degenerate case `m = 1`. -/
theorem cyclicRepresentation_ofAdd_one (T : V ≃ₗ[k] V) (hT : T ^ m = 1) :
    cyclicRepresentation T hT (.ofAdd 1) = T.toLinearMap := by
  rw [cyclicRepresentation, MonoidHom.comp_apply, TauCeti.zmodMonoidHomEquiv_symm_apply_ofAdd_one,
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply]

/-- Evaluating `cyclicRepresentation T hT` at the generator `.ofAdd 1` and vector `v` gives
`T v`. -/
@[simp, grind =]
theorem cyclicRepresentation_ofAdd_one_apply (T : V ≃ₗ[k] V) (hT : T ^ m = 1) (v : V) :
    cyclicRepresentation T hT (.ofAdd 1) v = T v := by
  rw [cyclicRepresentation_ofAdd_one, LinearEquiv.coe_coe]

/-- Any natural-number power of `.ofAdd 1` acts in `cyclicRepresentation T hT` by the same group
power `T ^ d` without reducing the exponent modulo `m`. -/
theorem cyclicRepresentation_ofAdd_one_pow_apply (T : V ≃ₗ[k] V) (hT : T ^ m = 1) (d : ℕ) (v : V) :
    cyclicRepresentation T hT ((.ofAdd 1) ^ d) v = (T ^ d) v := by
  rw [map_pow, pow_apply_eq_iterate, pow_apply_eq_iterate]
  congr 1
  exact funext (cyclicRepresentation_ofAdd_one_apply T hT)

/-- The cyclic representation associated to the identity automorphism `1 : V ≃ₗ[k] V` is the
trivial representation of `Multiplicative (ZMod m)` on `V`. -/
@[simp]
theorem cyclicRepresentation_one :
    cyclicRepresentation (1 : V ≃ₗ[k] V) (one_pow m) =
      Representation.trivial k (Multiplicative (ZMod m)) V := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  simp [cyclicRepresentation_ofAdd_apply]

end FiniteCyclic

section InfiniteCyclic

/-- The `k`-linear representation of the infinite cyclic group `Multiplicative ℤ` on `V`
associated to an arbitrary `k`-linear automorphism `T : V ≃ₗ[k] V`, sending `.ofAdd n` to
`T ^ n`. -/
def intCyclicRepresentation (T : V ≃ₗ[k] V) : Representation k (Multiplicative ℤ) V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (zpowersHom (V ≃ₗ[k] V) T)

/-- Definitional expansion of `PaperLib.LinearEquiv.intCyclicRepresentation`. -/
theorem intCyclicRepresentation_def (T : V ≃ₗ[k] V) :
    intCyclicRepresentation T =
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (zpowersHom (V ≃ₗ[k] V) T) := by
  rfl

/-- Each integer `n : ℤ` acts in `intCyclicRepresentation T` by `T ^ n`. -/
@[simp, grind =]
theorem intCyclicRepresentation_ofAdd_apply (T : V ≃ₗ[k] V) (n : ℤ) (v : V) :
    intCyclicRepresentation T (.ofAdd n) v = (T ^ n) v := by
  rfl

/-- At the standard generator `.ofAdd 1`, `intCyclicRepresentation T` evaluates to `T`. -/
theorem intCyclicRepresentation_ofAdd_one (T : V ≃ₗ[k] V) :
    intCyclicRepresentation T (.ofAdd 1) = T.toLinearMap := by
  ext v
  simp

/-- At `.ofAdd 1`, `intCyclicRepresentation T` acts by `T`. -/
theorem intCyclicRepresentation_ofAdd_one_apply (T : V ≃ₗ[k] V) (v : V) :
    intCyclicRepresentation T (.ofAdd 1) v = T v := by
  simp

/-- At `(.ofAdd 1)⁻¹`, `intCyclicRepresentation T` acts by `T.symm`. -/
@[simp]
theorem intCyclicRepresentation_ofAdd_one_inv_apply (T : V ≃ₗ[k] V) (v : V) :
    intCyclicRepresentation T (.ofAdd 1)⁻¹ v = T.symm v := by
  rw [← ofAdd_neg, intCyclicRepresentation_ofAdd_apply, zpow_neg_one]
  rfl

/-- At `.ofAdd (-1)`, `intCyclicRepresentation T` acts by `T.symm`. -/
theorem intCyclicRepresentation_ofAdd_neg_one_apply (T : V ≃ₗ[k] V) (v : V) :
    intCyclicRepresentation T (.ofAdd (-1)) v = T.symm v := by
  simp

/-- The infinite cyclic representation associated to `1 : V ≃ₗ[k] V` is the trivial representation
of `Multiplicative ℤ` on `V`. -/
@[simp]
theorem intCyclicRepresentation_one :
    intCyclicRepresentation (1 : V ≃ₗ[k] V) =
      Representation.trivial k (Multiplicative ℤ) V := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ ?_
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
  simp

end InfiniteCyclic

end Semiring

end LinearEquiv

namespace AddEquiv

variable {T : Type*} [AddCommGroup T] {m : ℕ}

/-- An additive automorphism `A : T ≃+ T` satisfying `(⇑A)^[m] = id` has `m`-th power equal to `1`
when viewed as a `ℤ`-linear equivalence `T ≃ₗ[ℤ] T`. -/
theorem toIntLinearEquiv_pow_eq_one (A : T ≃+ T) (hA : (⇑A)^[m] = id) :
    A.toIntLinearEquiv ^ m = 1 := by
  ext x
  rw [pow_apply_eq_iterate]
  exact congrFun hA x

/-- Over `ℤ`, the integral cyclic representation `AddEquiv.cyclicRepresentation A hA` coincides
with `PaperLib.LinearEquiv.cyclicRepresentation` applied to `A.toIntLinearEquiv`. -/
theorem cyclicRepresentation_eq_toIntLinearEquiv [NeZero m] (A : T ≃+ T) (hA : (⇑A)^[m] = id) :
    A.cyclicRepresentation hA =
      LinearEquiv.cyclicRepresentation A.toIntLinearEquiv (toIntLinearEquiv_pow_eq_one A hA) := by
  refine MonoidHom.ext fun g ↦ LinearMap.ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
  rw [AddEquiv.cyclicRepresentation_ofAdd_apply,
    LinearEquiv.cyclicRepresentation_ofAdd_apply_iterate, AddEquiv.coe_toIntLinearEquiv]

end AddEquiv

namespace Representation

section GeneratorEquiv

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- The `k`-linear automorphism of `V` induced by a group representation `ρ` at `g : G`, with
inverse `ρ g⁻¹`. -/
def applyLinearEquiv (ρ : Representation k G V) (g : G) : V ≃ₗ[k] V :=
  LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
    (LinearMap.ext (ρ.self_inv_apply g)) (LinearMap.ext (ρ.inv_self_apply g))

/-- Definitional expansion of `PaperLib.Representation.applyLinearEquiv`. -/
theorem applyLinearEquiv_def (ρ : Representation k G V) (g : G) :
    applyLinearEquiv ρ g =
      LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
        (LinearMap.ext (ρ.self_inv_apply g)) (LinearMap.ext (ρ.inv_self_apply g)) := by
  rfl

/-- Applying `applyLinearEquiv ρ g` to a vector `v` gives `ρ g v`. -/
@[simp, grind =]
theorem applyLinearEquiv_apply (ρ : Representation k G V) (g : G) (v : V) :
    applyLinearEquiv ρ g v = ρ g v := by
  rfl

/-- The inverse of `applyLinearEquiv ρ g` is `applyLinearEquiv ρ g⁻¹`. -/
@[simp]
theorem applyLinearEquiv_symm (ρ : Representation k G V) (g : G) :
    (applyLinearEquiv ρ g).symm = applyLinearEquiv ρ g⁻¹ := by
  ext v
  rfl

/-- The underlying linear map of `applyLinearEquiv ρ g` is `ρ g`. -/
@[simp]
theorem toLinearMap_applyLinearEquiv (ρ : Representation k G V) (g : G) :
    (applyLinearEquiv ρ g).toLinearMap = ρ g := by
  rfl

/-- Evaluating `applyLinearEquiv ρ` at the identity `1 : G` yields the identity automorphism `1`. -/
@[simp]
theorem applyLinearEquiv_one (ρ : Representation k G V) :
    applyLinearEquiv ρ 1 = 1 := by
  ext v
  simp

/-- `applyLinearEquiv ρ` preserves group multiplication into `V ≃ₗ[k] V`. -/
@[simp]
theorem applyLinearEquiv_mul (ρ : Representation k G V) (g h : G) :
    applyLinearEquiv ρ (g * h) = applyLinearEquiv ρ g * applyLinearEquiv ρ h := by
  ext v
  simp

/-- Natural-number powers in `G` map to powers in `V ≃ₗ[k] V` under `applyLinearEquiv`. -/
theorem applyLinearEquiv_pow (ρ : Representation k G V) (g : G) (n : ℕ) :
    applyLinearEquiv ρ (g ^ n) = applyLinearEquiv ρ g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, applyLinearEquiv_mul, ih]

/-- Integer powers in `G` map to integer powers in `V ≃ₗ[k] V` under `applyLinearEquiv`. -/
theorem applyLinearEquiv_zpow (ρ : Representation k G V) (g : G) (z : ℤ) :
    applyLinearEquiv ρ (g ^ z) = applyLinearEquiv ρ g ^ z := by
  cases z with
  | ofNat n => simpa using applyLinearEquiv_pow ρ g n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, ← applyLinearEquiv_pow ρ g (n + 1)]
    ext v
    rfl

end GeneratorEquiv

section CyclicParametrization

/-- Evaluation at the generator `.ofAdd 1` identifies `k`-linear representations of
`Multiplicative (ZMod m)` on `V` with `k`-linear automorphisms `T : V ≃ₗ[k] V` satisfying
`T ^ m = 1`, with inverse `PaperLib.LinearEquiv.cyclicRepresentation`. -/
noncomputable def zmodLinearEquiv (k : Type*) [Semiring k] (m : ℕ) [NeZero m] (V : Type*)
    [AddCommMonoid V] [Module k V] :
    Representation k (Multiplicative (ZMod m)) V ≃ {T : V ≃ₗ[k] V // T ^ m = 1} where
  toFun ρ := ⟨applyLinearEquiv ρ (.ofAdd 1), by
    rw [← applyLinearEquiv_pow ρ (.ofAdd 1) m, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self,
      ofAdd_zero, applyLinearEquiv_one ρ]⟩
  invFun T := LinearEquiv.cyclicRepresentation T.1 T.2
  left_inv ρ := by
    refine MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ ?_
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    have ha : (Multiplicative.ofAdd (1 : ZMod m)) ^ a.val = .ofAdd a := by
      rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    rw [LinearEquiv.cyclicRepresentation_ofAdd_apply, ← applyLinearEquiv_pow ρ, ha,
      applyLinearEquiv_apply]
  right_inv T := by
    refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
    exact LinearEquiv.cyclicRepresentation_ofAdd_one_apply T.1 T.2 v

/-- Definitional expansion of `PaperLib.Representation.zmodLinearEquiv` as evaluation at
`.ofAdd 1`. -/
theorem zmodLinearEquiv_def (k : Type*) [Semiring k] (m : ℕ) [NeZero m] (V : Type*)
    [AddCommMonoid V] [Module k V] (ρ : Representation k (Multiplicative (ZMod m)) V) :
    (zmodLinearEquiv k m V ρ : V ≃ₗ[k] V) = applyLinearEquiv ρ (.ofAdd 1) := by
  rfl

/-- The automorphism underlying `zmodLinearEquiv k m V ρ` is `applyLinearEquiv ρ (.ofAdd 1)`. -/
@[simp]
theorem coe_zmodLinearEquiv_apply {k : Type*} [Semiring k] {m : ℕ} [NeZero m] {V : Type*}
    [AddCommMonoid V] [Module k V] (ρ : Representation k (Multiplicative (ZMod m)) V) :
    (zmodLinearEquiv k m V ρ : V ≃ₗ[k] V) = applyLinearEquiv ρ (.ofAdd 1) := by
  rfl

/-- Evaluating the automorphism `zmodLinearEquiv k m V ρ` at `v` yields `ρ (.ofAdd 1) v`. -/
theorem zmodLinearEquiv_apply_apply {k : Type*} [Semiring k] {m : ℕ} [NeZero m] {V : Type*}
    [AddCommMonoid V] [Module k V] (ρ : Representation k (Multiplicative (ZMod m)) V) (v : V) :
    (zmodLinearEquiv k m V ρ : V ≃ₗ[k] V) v = ρ (.ofAdd 1) v := by
  rfl

/-- The inverse of `zmodLinearEquiv k m V` sends `T` to
`LinearEquiv.cyclicRepresentation T.1 T.2`. -/
@[simp]
theorem zmodLinearEquiv_symm_apply {k : Type*} [Semiring k] {m : ℕ} [NeZero m] {V : Type*}
    [AddCommMonoid V] [Module k V] (T : {T : V ≃ₗ[k] V // T ^ m = 1}) :
    (zmodLinearEquiv k m V).symm T = LinearEquiv.cyclicRepresentation T.1 T.2 := by
  rfl

/-- Evaluation at the standard generator `.ofAdd 1` identifies `k`-linear representations of the
infinite cyclic group `Multiplicative ℤ` on `V` with `k`-linear automorphisms `V ≃ₗ[k] V`, with
inverse `PaperLib.LinearEquiv.intCyclicRepresentation`. -/
def intLinearEquiv (k V : Type*) [Semiring k] [AddCommMonoid V] [Module k V] :
    Representation k (Multiplicative ℤ) V ≃ (V ≃ₗ[k] V) where
  toFun ρ := applyLinearEquiv ρ (.ofAdd 1)
  invFun := LinearEquiv.intCyclicRepresentation
  left_inv ρ := by
    refine MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ ?_
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
    have hn : (Multiplicative.ofAdd (1 : ℤ)) ^ n = .ofAdd n := by
      rw [← ofAdd_zsmul, zsmul_one, Int.cast_id]
    rw [LinearEquiv.intCyclicRepresentation_ofAdd_apply, ← applyLinearEquiv_zpow ρ, hn,
      applyLinearEquiv_apply]
  right_inv T := by
    ext v
    exact LinearEquiv.intCyclicRepresentation_ofAdd_one_apply T v

/-- Definitional expansion of `PaperLib.Representation.intLinearEquiv` as evaluation at
`.ofAdd 1`. -/
theorem intLinearEquiv_def (k V : Type*) [Semiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k (Multiplicative ℤ) V) :
    intLinearEquiv k V ρ = applyLinearEquiv ρ (.ofAdd 1) := by
  rfl

/-- Applying `intLinearEquiv k V` to `ρ` gives `applyLinearEquiv ρ (.ofAdd 1)`. -/
@[simp]
theorem intLinearEquiv_apply {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k (Multiplicative ℤ) V) :
    intLinearEquiv k V ρ = applyLinearEquiv ρ (.ofAdd 1) := by
  rfl

/-- The inverse of `intLinearEquiv k V` sends `T` to `LinearEquiv.intCyclicRepresentation T`. -/
@[simp]
theorem intLinearEquiv_symm_apply {k V : Type*} [Semiring k] [AddCommMonoid V] [Module k V]
    (T : V ≃ₗ[k] V) :
    (intLinearEquiv k V).symm T = LinearEquiv.intCyclicRepresentation T := by
  rfl

end CyclicParametrization

section IntertwinersSemiring

variable {k G V W : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W]

private theorem apply_pow_intertwine (ρ : Representation k G V) (σ : Representation k G W)
    {g : G} {f : V →ₗ[k] W} (hfg : ∀ u, f (ρ g u) = σ g (f u)) (n : ℕ) (u : V) :
    f (ρ (g ^ n) u) = σ (g ^ n) (f u) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_apply, LinearMap.comp_apply, hfg, ih]

/-- For a group `G` generated by `g`, a `k`-linear map `f : V →ₗ[k] W` intertwines two
representations `ρ` and `σ` if and only if it commutes with the action of the single generator
`g`. -/
theorem isIntertwiningMap_iff_of_forall_mem_zpowers (ρ : Representation k G V)
    (σ : Representation k G W) {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : V →ₗ[k] W) :
    ρ.IsIntertwiningMap σ f ↔ f ∘ₗ ρ g = σ g ∘ₗ f := by
  rw [Representation.isIntertwiningMap_iff]
  refine ⟨fun hf ↦ LinearMap.ext (hf g), fun h x v ↦ ?_⟩
  have hfg : ∀ u, f (ρ g u) = σ g (f u) := fun u ↦ congr($h u)
  have hfginv : ∀ u, f (ρ g⁻¹ u) = σ g⁻¹ (f u) := fun u ↦ by
    calc
      f (ρ g⁻¹ u) = σ g⁻¹ (σ g (f (ρ g⁻¹ u))) := (σ.inv_self_apply g _).symm
      _ = σ g⁻¹ (f (ρ g (ρ g⁻¹ u))) := by rw [← hfg]
      _ = σ g⁻¹ (f u) := by rw [ρ.self_inv_apply]
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  cases z with
  | ofNat n => simpa using apply_pow_intertwine ρ σ hfg n v
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact apply_pow_intertwine ρ σ hfginv (n + 1) v

namespace IntertwiningMap

/-- Construct an intertwining map `Representation.IntertwiningMap ρ σ` on a cyclic group
`G = ⟨g⟩` from generator equivariance `∀ v, f (ρ g v) = σ g (f v)`. -/
def ofGenerator (ρ : Representation k G V) (σ : Representation k G W) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : V →ₗ[k] W) (hf : ∀ v, f (ρ g v) = σ g (f v)) :
    Representation.IntertwiningMap ρ σ :=
  f.intertwiningMap_of_isIntertwiningMap ρ σ
    (((isIntertwiningMap_iff_of_forall_mem_zpowers ρ σ hg f).mpr
      (LinearMap.ext hf)).isIntertwining)

/-- Definitional expansion of `PaperLib.Representation.IntertwiningMap.ofGenerator`. -/
theorem ofGenerator_def (ρ : Representation k G V) (σ : Representation k G W) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : V →ₗ[k] W) (hf : ∀ v, f (ρ g v) = σ g (f v)) :
    ofGenerator ρ σ hg f hf =
      f.intertwiningMap_of_isIntertwiningMap ρ σ
        (((isIntertwiningMap_iff_of_forall_mem_zpowers ρ σ hg f).mpr
          (LinearMap.ext hf)).isIntertwining) := by
  rfl

/-- The underlying linear map of `IntertwiningMap.ofGenerator ρ σ hg f hf` is `f`. -/
@[simp]
theorem toLinearMap_ofGenerator (ρ : Representation k G V) (σ : Representation k G W) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : V →ₗ[k] W) (hf : ∀ v, f (ρ g v) = σ g (f v)) :
    (ofGenerator ρ σ hg f hf).toLinearMap = f := by
  rfl

/-- Applying `IntertwiningMap.ofGenerator ρ σ hg f hf` to a vector `v` gives `f v`. -/
@[simp, grind =]
theorem ofGenerator_apply (ρ : Representation k G V) (σ : Representation k G W) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (f : V →ₗ[k] W) (hf : ∀ v, f (ρ g v) = σ g (f v)) (v : V) :
    ofGenerator ρ σ hg f hf v = f v := by
  rfl

end IntertwiningMap

end IntertwinersSemiring

section IntertwinersCommSemiring

variable {k G V W : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W]

/-- The `k`-submodule of linear maps `f : V →ₗ[k] W` intertwining `ρ g` and `σ g`. -/
def generatorCommuteSubmodule (ρ : Representation k G V) (σ : Representation k G W) (g : G) :
    Submodule k (V →ₗ[k] W) where
  carrier := {f : V →ₗ[k] W | f ∘ₗ ρ g = σ g ∘ₗ f}
  zero_mem' := by simp
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    change (f₁ + f₂) ∘ₗ ρ g = σ g ∘ₗ (f₁ + f₂)
    rw [LinearMap.add_comp, LinearMap.comp_add, hf₁, hf₂]
  smul_mem' c {f} hf := by
    change (c • f) ∘ₗ ρ g = σ g ∘ₗ (c • f)
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hf]

/-- A linear map `f : V →ₗ[k] W` belongs to `generatorCommuteSubmodule ρ σ g` if and only if
`f ∘ₗ ρ g = σ g ∘ₗ f`. -/
@[simp, grind =]
theorem mem_generatorCommuteSubmodule_iff (ρ : Representation k G V) (σ : Representation k G W)
    (g : G) (f : V →ₗ[k] W) :
    f ∈ generatorCommuteSubmodule ρ σ g ↔ f ∘ₗ ρ g = σ g ∘ₗ f :=
  Iff.rfl

/-- Over a commutative semiring `k`, when `G` is generated by `g`, forgetting `G`-equivariance
defines a `k`-linear isomorphism between `Representation.IntertwiningMap ρ σ` and the submodule of
`k`-linear maps commuting with the action of `g`. -/
def intertwiningMapLinearEquivCommute (ρ : Representation k G V) (σ : Representation k G W) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    Representation.IntertwiningMap ρ σ ≃ₗ[k] generatorCommuteSubmodule ρ σ g where
  toFun φ := ⟨φ.toLinearMap, φ.isIntertwining' g⟩
  invFun f := IntertwiningMap.ofGenerator ρ σ hg f.1 fun v ↦ LinearMap.congr_fun f.2 v
  left_inv φ := by ext v; rfl
  right_inv f := by ext v; rfl
  map_add' φ ψ := rfl
  map_smul' c φ := rfl

/-- The linear map underlying `intertwiningMapLinearEquivCommute ρ σ hg φ` is `φ.toLinearMap`. -/
@[simp]
theorem coe_intertwiningMapLinearEquivCommute_apply (ρ : Representation k G V)
    (σ : Representation k G W) {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (φ : Representation.IntertwiningMap ρ σ) :
    (intertwiningMapLinearEquivCommute ρ σ hg φ : V →ₗ[k] W) = φ.toLinearMap := by
  rfl

/-- The inverse of `intertwiningMapLinearEquivCommute ρ σ hg` reconstructs the intertwiner via
`IntertwiningMap.ofGenerator`. -/
@[simp]
theorem intertwiningMapLinearEquivCommute_symm_apply (ρ : Representation k G V)
    (σ : Representation k G W) {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (f : generatorCommuteSubmodule ρ σ g) :
    (intertwiningMapLinearEquivCommute ρ σ hg).symm f =
      IntertwiningMap.ofGenerator ρ σ hg f.1
        (fun v ↦ LinearMap.congr_fun ((mem_generatorCommuteSubmodule_iff ρ σ g f.1).mp f.2) v) := by
  rfl

end IntertwinersCommSemiring

end Representation

namespace LinearMap

universe u

open CategoryTheory Rep

/-- Over a commutative ring `k`, any `k`-linear map `f : V →ₗ[k] W` intertwining `T ^ d` with `S`
defines a morphism from `Rep.res χ (Rep.of (LinearEquiv.cyclicRepresentation T hT))` to
`Rep.of (LinearEquiv.cyclicRepresentation S hS)` along any cyclic group homomorphism
`χ : C_n →* C_m` sending `.ofAdd 1` to `(.ofAdd 1) ^ d`. -/
noncomputable def cyclicRepResHom {k : Type u} [CommRing k] {V W : Type u} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {m n : ℕ} [NeZero m] [NeZero n]
    {T : V ≃ₗ[k] V} {S : W ≃ₗ[k] W} (f : V →ₗ[k] W) (hT : T ^ m = 1) (hS : S ^ n = 1)
    (χ : Multiplicative (ZMod n) →* Multiplicative (ZMod m)) (d : ℕ)
    (hχ : χ (.ofAdd 1) = (.ofAdd 1) ^ d) (hf : ∀ v, f ((T ^ d) v) = S (f v)) :
    res χ (Rep.of (LinearEquiv.cyclicRepresentation T hT)) ⟶
      Rep.of (LinearEquiv.cyclicRepresentation S hS) :=
  Rep.ofHom <| Representation.IntertwiningMap.ofGenerator
    ((LinearEquiv.cyclicRepresentation T hT).comp χ) (LinearEquiv.cyclicRepresentation S hS)
    Multiplicative.mem_zpowers_ofAdd_one f fun v ↦ by
      rw [MonoidHom.comp_apply, hχ, LinearEquiv.cyclicRepresentation_ofAdd_one_pow_apply,
        LinearEquiv.cyclicRepresentation_ofAdd_one_apply, hf]

/-- The underlying function of `(cyclicRepResHom f hT hS χ d hχ hf).hom` is `f`. -/
@[simp]
theorem coe_cyclicRepResHom_hom {k : Type u} [CommRing k] {V W : Type u} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {m n : ℕ} [NeZero m] [NeZero n]
    {T : V ≃ₗ[k] V} {S : W ≃ₗ[k] W} (f : V →ₗ[k] W) (hT : T ^ m = 1) (hS : S ^ n = 1)
    (χ : Multiplicative (ZMod n) →* Multiplicative (ZMod m)) (d : ℕ)
    (hχ : χ (.ofAdd 1) = (.ofAdd 1) ^ d) (hf : ∀ v, f ((T ^ d) v) = S (f v)) :
    DFunLike.coe
      (F := Representation.IntertwiningMap ((LinearEquiv.cyclicRepresentation T hT).comp χ)
        (LinearEquiv.cyclicRepresentation S hS))
      (cyclicRepResHom f hT hS χ d hχ hf).hom = f := by
  rfl

end LinearMap

namespace Representation

section Subrepresentations

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]

private theorem apply_pow_mem_of_apply_mem (ρ : Representation k G V) {g : G} {U : Submodule k V}
    (hgU : ∀ w ∈ U, ρ g w ∈ U) (n : ℕ) {w : V} (hw : w ∈ U) :
    ρ (g ^ n) w ∈ U := by
  induction n generalizing w with
  | zero => simpa using hw
  | succ n ih =>
    rw [pow_succ', map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
    exact hgU _ (ih hw)

/-- For a group `G` generated by `g`, a `k`-submodule `U : Submodule k V` is `G`-invariant if and
only if it is preserved by both `ρ g` and `ρ g⁻¹`. -/
theorem forall_apply_mem_submodule_iff_of_forall_mem_zpowers (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (U : Submodule k V) :
    (∀ x : G, ∀ w ∈ U, ρ x w ∈ U) ↔ (∀ w ∈ U, ρ g w ∈ U) ∧ (∀ w ∈ U, ρ g⁻¹ w ∈ U) := by
  refine ⟨fun h ↦ ⟨h g, h g⁻¹⟩, fun ⟨hgU, hginvU⟩ x w hw ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  cases z with
  | ofNat n => simpa using apply_pow_mem_of_apply_mem ρ hgU n hw
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact apply_pow_mem_of_apply_mem ρ hginvU (n + 1) hw

/-- When `G` is generated by an element `g` of finite multiplicative order, a `k`-submodule
`U : Submodule k V` is `G`-invariant if and only if it is preserved by `ρ g` alone. -/
theorem forall_apply_mem_submodule_iff_of_isOfFinOrder (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hfin : IsOfFinOrder g) (U : Submodule k V) :
    (∀ x : G, ∀ w ∈ U, ρ x w ∈ U) ↔ ∀ w ∈ U, ρ g w ∈ U := by
  rw [forall_apply_mem_submodule_iff_of_forall_mem_zpowers ρ hg U]
  refine ⟨And.left, fun hgU ↦ ⟨hgU, fun w hw ↦ ?_⟩⟩
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have hinv : g⁻¹ = g ^ (orderOf g - 1) := by
    apply mul_left_cancel (a := g)
    rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
  rw [hinv]
  exact apply_pow_mem_of_apply_mem ρ hgU (orderOf g - 1) hw

/-- In a finite group `G` generated by `g`, a `k`-submodule `U : Submodule k V` is `G`-invariant
if and only if it is preserved by `ρ g`. -/
theorem forall_apply_mem_submodule_iff_of_finite [Finite G] (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (U : Submodule k V) :
    (∀ x : G, ∀ w ∈ U, ρ x w ∈ U) ↔ ∀ w ∈ U, ρ g w ∈ U :=
  forall_apply_mem_submodule_iff_of_isOfFinOrder ρ hg (isOfFinOrder_of_finite g) U

/-- When `G` is generated by an element `g` of finite order, forgetting `G`-stability identifies
the lattice of subrepresentations `Subrepresentation ρ` order-isomorphically with the lattice of
`ρ g`-invariant `k`-submodules `{U : Submodule k V // ∀ w ∈ U, ρ g w ∈ U}`. -/
def subrepresentationOrderIsoInvariantSubmodule (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hfin : IsOfFinOrder g) :
    Subrepresentation ρ ≃o {U : Submodule k V // ∀ w ∈ U, ρ g w ∈ U} where
  toFun W := ⟨W.toSubmodule, fun w hw ↦ W.apply_mem_toSubmodule g hw⟩
  invFun U := ⟨U.1, fun x w hw ↦
    (forall_apply_mem_submodule_iff_of_isOfFinOrder ρ hg hfin U.1).mpr U.2 x w hw⟩
  left_inv W := by ext w; rfl
  right_inv U := by ext w; rfl
  map_rel_iff' := Iff.rfl

/-- The submodule underlying `subrepresentationOrderIsoInvariantSubmodule ρ hg hfin W` is
`W.toSubmodule`. -/
@[simp]
theorem coe_subrepresentationOrderIsoInvariantSubmodule_apply (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hfin : IsOfFinOrder g) (W : Subrepresentation ρ) :
    (subrepresentationOrderIsoInvariantSubmodule ρ hg hfin W : Submodule k V) = W.toSubmodule := by
  rfl

/-- The underlying submodule of `(subrepresentationOrderIsoInvariantSubmodule ρ hg hfin).symm U`
is `U.1`. -/
@[simp]
theorem toSubmodule_subrepresentationOrderIsoInvariantSubmodule_symm_apply
    (ρ : Representation k G V) {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) (hfin : IsOfFinOrder g)
    (U : {U : Submodule k V // ∀ w ∈ U, ρ g w ∈ U}) :
    ((subrepresentationOrderIsoInvariantSubmodule ρ hg hfin).symm U).toSubmodule = U.1 := by
  rfl

end Subrepresentations

section PartialNormSemiring

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]

/-- The `n`-th cyclic partial norm `N_{g, n} = ∑ i ∈ Finset.range n, ρ (g ^ i)` of a
representation `ρ` along `g : G`. -/
def cyclicPartialNorm (ρ : Representation k G V) (g : G) (n : ℕ) : V →ₗ[k] V :=
  ∑ i ∈ Finset.range n, ρ (g ^ i)

/-- Definitional expansion of `PaperLib.Representation.cyclicPartialNorm` as a finite sum over
`Finset.range n`. -/
theorem cyclicPartialNorm_def (ρ : Representation k G V) (g : G) (n : ℕ) :
    cyclicPartialNorm ρ g n = ∑ i ∈ Finset.range n, ρ (g ^ i) := by
  rfl

/-- Pointwise evaluation of `cyclicPartialNorm ρ g n` at `v` equals
`∑ i ∈ Finset.range n, ρ (g ^ i) v`. -/
@[simp, grind =]
theorem cyclicPartialNorm_apply (ρ : Representation k G V) (g : G) (n : ℕ) (v : V) :
    cyclicPartialNorm ρ g n v = ∑ i ∈ Finset.range n, ρ (g ^ i) v := by
  rw [cyclicPartialNorm, LinearMap.sum_apply]

/-- The `0`-th cyclic partial norm `cyclicPartialNorm ρ g 0` is `0`. -/
@[simp]
theorem cyclicPartialNorm_zero (ρ : Representation k G V) (g : G) :
    cyclicPartialNorm ρ g 0 = 0 := by
  simp [cyclicPartialNorm]

/-- The `1`-st cyclic partial norm `cyclicPartialNorm ρ g 1` is `LinearMap.id`. -/
@[simp]
theorem cyclicPartialNorm_one (ρ : Representation k G V) (g : G) :
    cyclicPartialNorm ρ g 1 = LinearMap.id := by
  simp [cyclicPartialNorm, Module.End.one_eq_id]

/-- Right recurrence `N_{g, n + 1} = N_{g, n} + ρ (g ^ n)` for cyclic partial norms. -/
theorem cyclicPartialNorm_succ (ρ : Representation k G V) (g : G) (n : ℕ) :
    cyclicPartialNorm ρ g (n + 1) = cyclicPartialNorm ρ g n + ρ (g ^ n) := by
  rw [cyclicPartialNorm, cyclicPartialNorm, Finset.sum_range_succ]

/-- Left recurrence `N_{g, n + 1} = id + ρ g ∘ₗ N_{g, n}` for cyclic partial norms. -/
theorem cyclicPartialNorm_succ' (ρ : Representation k G V) (g : G) (n : ℕ) :
    cyclicPartialNorm ρ g (n + 1) = LinearMap.id + ρ g ∘ₗ cyclicPartialNorm ρ g n := by
  rw [cyclicPartialNorm, cyclicPartialNorm, Finset.sum_range_succ', pow_zero, map_one,
    Module.End.one_eq_id, ← Module.End.mul_eq_comp, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ', map_mul]

/-- Addition identity `N_{g, m + n} = N_{g, m} + ρ (g ^ m) ∘ₗ N_{g, n}` for cyclic partial
norms. -/
theorem cyclicPartialNorm_add (ρ : Representation k G V) (g : G) (m n : ℕ) :
    cyclicPartialNorm ρ g (m + n) =
      cyclicPartialNorm ρ g m + ρ (g ^ m) ∘ₗ cyclicPartialNorm ρ g n := by
  rw [cyclicPartialNorm, cyclicPartialNorm, cyclicPartialNorm, Finset.sum_range_add,
    ← Module.End.mul_eq_comp, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add, map_mul]

/-- Every cyclic partial norm along `g` commutes with `ρ g` in `Module.End k V`. -/
theorem commute_cyclicPartialNorm (ρ : Representation k G V) (g : G) (n : ℕ) :
    Commute (ρ g) (cyclicPartialNorm ρ g n) := by
  rw [Commute, SemiconjBy, cyclicPartialNorm, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← map_mul, ← map_mul, ← pow_succ', ← pow_succ]

/-- In a finite cyclic group `G` generated by `g`, the group norm `ρ.norm` coincides with the
cyclic partial norm of length `orderOf g`. -/
theorem norm_eq_cyclicPartialNorm_orderOf [Fintype G] (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ρ.norm = cyclicPartialNorm ρ g (orderOf g) := by
  rw [Representation.norm, cyclicPartialNorm,
    TauCeti.sum_range_orderOf_eq_sum g hg (fun x ↦ ρ x)]

/-- In a finite cyclic group `G` generated by `g`, the group norm `ρ.norm` coincides with the
cyclic partial norm of length `Nat.card G`. -/
theorem norm_eq_cyclicPartialNorm_natCard [Fintype G] (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    ρ.norm = cyclicPartialNorm ρ g (Nat.card G) := by
  rw [norm_eq_cyclicPartialNorm_orderOf ρ hg, orderOf_eq_card_of_forall_mem_zpowers hg]

end PartialNormSemiring

section PartialNormRing

variable {k G V : Type*} [Ring k] [Group G] [AddCommGroup V] [Module k V]

/-- Left telescoping identity `(id - ρ g) ∘ₗ N_{g, n} = id - ρ (g ^ n)` for cyclic partial
norms. -/
theorem id_sub_comp_cyclicPartialNorm (ρ : Representation k G V) (g : G) (n : ℕ) :
    (LinearMap.id - ρ g) ∘ₗ cyclicPartialNorm ρ g n = LinearMap.id - ρ (g ^ n) := by
  induction n with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [cyclicPartialNorm_succ, LinearMap.comp_add, ih, LinearMap.sub_comp, LinearMap.id_comp,
      ← Module.End.mul_eq_comp, ← map_mul, ← pow_succ']
    abel

/-- Right telescoping identity `N_{g, n} ∘ₗ (id - ρ g) = id - ρ (g ^ n)` for cyclic partial
norms. -/
theorem cyclicPartialNorm_comp_id_sub (ρ : Representation k G V) (g : G) (n : ℕ) :
    cyclicPartialNorm ρ g n ∘ₗ (LinearMap.id - ρ g) = LinearMap.id - ρ (g ^ n) := by
  rw [← id_sub_comp_cyclicPartialNorm, LinearMap.sub_comp, LinearMap.id_comp,
    LinearMap.comp_sub, LinearMap.comp_id, ← Module.End.mul_eq_comp,
    ← (commute_cyclicPartialNorm ρ g n).eq, Module.End.mul_eq_comp]

/-- Left universal second-order homotopy identity
`(id - ρ g) ∘ₗ (∑ i ∈ Finset.range n, N_{g, i}) = n • id - N_{g, n}`. -/
theorem id_sub_comp_sum_cyclicPartialNorm (ρ : Representation k G V) (g : G) (n : ℕ) :
    (LinearMap.id - ρ g) ∘ₗ (∑ i ∈ Finset.range n, cyclicPartialNorm ρ g i) =
      n • LinearMap.id - cyclicPartialNorm ρ g n := by
  rw [← Module.End.mul_eq_comp, Finset.mul_sum]
  simp only [Module.End.mul_eq_comp, id_sub_comp_cyclicPartialNorm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, cyclicPartialNorm]

/-- Right universal second-order homotopy identity
`(∑ i ∈ Finset.range n, N_{g, i}) ∘ₗ (id - ρ g) = n • id - N_{g, n}`. -/
theorem sum_cyclicPartialNorm_comp_id_sub (ρ : Representation k G V) (g : G) (n : ℕ) :
    (∑ i ∈ Finset.range n, cyclicPartialNorm ρ g i) ∘ₗ (LinearMap.id - ρ g) =
      n • LinearMap.id - cyclicPartialNorm ρ g n := by
  rw [← Module.End.mul_eq_comp, Finset.sum_mul]
  simp only [Module.End.mul_eq_comp, cyclicPartialNorm_comp_id_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, cyclicPartialNorm]

end PartialNormRing

section PeriodicComplex

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- For a cyclic group `G` generated by `g`, the kernel of `LinearMap.id - ρ g` equals the
invariant submodule `ρ.invariants`. -/
theorem ker_id_sub_eq_invariants_of_forall_mem_zpowers (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    LinearMap.ker (LinearMap.id - ρ g) = ρ.invariants := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, eq_comm,
    ρ.mem_invariants_iff_of_forall_mem_zpowers g hg]

section FiniteGroup

variable [Fintype G]

/-- Unconditionally on any finite group `G`, `(LinearMap.id - ρ g) ∘ₗ ρ.norm = 0`. -/
theorem id_sub_comp_norm (ρ : Representation k G V) (g : G) :
    (LinearMap.id - ρ g) ∘ₗ ρ.norm = 0 := by
  rw [LinearMap.sub_comp, LinearMap.id_comp, ρ.self_comp_norm g, sub_self]

/-- Unconditionally on any finite group `G`, `ρ.norm ∘ₗ (LinearMap.id - ρ g) = 0`. -/
theorem norm_comp_id_sub (ρ : Representation k G V) (g : G) :
    ρ.norm ∘ₗ (LinearMap.id - ρ g) = 0 := by
  rw [LinearMap.comp_sub, LinearMap.comp_id, ρ.norm_comp_self g, sub_self]

/-- Unconditionally on any finite group `G`, the image of `ρ.norm` is contained in
`ρ.invariants`. -/
theorem range_norm_le_invariants (ρ : Representation k G V) :
    LinearMap.range ρ.norm ≤ ρ.invariants := by
  rintro _ ⟨v, rfl⟩ x
  exact ρ.self_norm_apply x v

/-- Unconditionally on any finite group `G`, `LinearMap.range (LinearMap.id - ρ g)` is contained in
`LinearMap.ker ρ.norm`. -/
theorem range_id_sub_le_ker_norm (ρ : Representation k G V) (g : G) :
    LinearMap.range (LinearMap.id - ρ g) ≤ LinearMap.ker ρ.norm := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, norm_comp_id_sub ρ g, LinearMap.zero_apply]

/-- On `v ∈ ρ.invariants`, the group norm acts as multiplication by `Nat.card G`. -/
theorem norm_apply_of_mem_invariants (ρ : Representation k G V) {v : V} (hv : v ∈ ρ.invariants) :
    ρ.norm v = (Nat.card G : k) • v := by
  rw [Representation.norm, LinearMap.sum_apply, Finset.sum_congr rfl fun x _ ↦ hv x,
    Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card, ← Nat.cast_smul_eq_nsmul k]

/-- When `G` is a finite cyclic group generated by `g` and `(Nat.card G : k)` is a unit in `k`,
the kernel of `ρ.norm` coincides with `LinearMap.range (LinearMap.id - ρ g)`. -/
theorem ker_norm_eq_range_id_sub_of_isUnit_card (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hG : IsUnit (Nat.card G : k)) :
    LinearMap.ker ρ.norm = LinearMap.range (LinearMap.id - ρ g) := by
  refine le_antisymm ?_ (range_id_sub_le_ker_norm ρ g)
  intro v hv
  rw [LinearMap.mem_ker] at hv
  obtain ⟨u, hu⟩ := hG
  let H : V →ₗ[k] V := ∑ i ∈ Finset.range (Nat.card G), cyclicPartialNorm ρ g i
  refine ⟨H ((↑u⁻¹ : k) • v), ?_⟩
  have hhom := congr($(id_sub_comp_sum_cyclicPartialNorm ρ g (Nat.card G)) v)
  rw [← norm_eq_cyclicPartialNorm_natCard ρ hg, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, hv, sub_zero, ← Nat.cast_smul_eq_nsmul k, ← hu] at hhom
  rw [map_smul, map_smul, ← LinearMap.comp_apply, hhom, smul_smul, Units.inv_mul, one_smul]

/-- When `(Nat.card G : k)` is a unit in `k`, the image of `ρ.norm` equals `ρ.invariants`. -/
theorem range_norm_eq_invariants_of_isUnit_card (ρ : Representation k G V)
    (hG : IsUnit (Nat.card G : k)) :
    LinearMap.range ρ.norm = ρ.invariants := by
  refine le_antisymm (range_norm_le_invariants ρ) ?_
  intro v hv
  obtain ⟨u, hu⟩ := hG
  refine ⟨(↑u⁻¹ : k) • v, ?_⟩
  rw [map_smul, norm_apply_of_mem_invariants ρ hv, ← hu, smul_smul, Units.inv_mul, one_smul]

/-- When `(Nat.card G : k)` is a unit in `k`, the invariant submodule `ρ.invariants` and
`LinearMap.ker ρ.norm` are complementary submodules of `V`. -/
theorem isCompl_invariants_ker_norm_of_isUnit_card (ρ : Representation k G V)
    (hG : IsUnit (Nat.card G : k)) :
    IsCompl ρ.invariants (LinearMap.ker ρ.norm) := by
  obtain ⟨u, hu⟩ := hG
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro v hv
    rcases Submodule.mem_inf.mp hv with ⟨hvinv, hvker⟩
    rw [Submodule.mem_bot]
    rw [LinearMap.mem_ker, norm_apply_of_mem_invariants ρ hvinv, ← hu] at hvker
    simpa [smul_smul] using congr((↑u⁻¹ : k) • $hvker)
  · rw [eq_top_iff]
    intro v _
    let w : V := (↑u⁻¹ : k) • ρ.norm v
    have hw_inv : w ∈ ρ.invariants :=
      ρ.invariants.smul_mem (↑u⁻¹ : k) (range_norm_le_invariants ρ ⟨v, rfl⟩)
    have hv_sub : v - w ∈ LinearMap.ker ρ.norm := by
      rw [LinearMap.mem_ker, map_sub, map_smul,
        norm_apply_of_mem_invariants ρ (range_norm_le_invariants ρ ⟨v, rfl⟩), ← hu,
        smul_smul, Units.inv_mul, one_smul, sub_self]
    simpa [w] using Submodule.add_mem_sup hw_inv hv_sub

end FiniteGroup

/-- When `G` is a finite cyclic group generated by `g` and `(Nat.card G : k)` is a unit in `k`,
`ρ.invariants` and `LinearMap.range (LinearMap.id - ρ g)` are complementary submodules of `V`. -/
theorem isCompl_invariants_range_id_sub_of_isUnit_card [Finite G] (ρ : Representation k G V) {g : G}
    (hg : ∀ x, x ∈ Subgroup.zpowers g) (hG : IsUnit (Nat.card G : k)) :
    IsCompl ρ.invariants (LinearMap.range (LinearMap.id - ρ g)) := by
  let _ := Fintype.ofFinite G
  rw [← ker_norm_eq_range_id_sub_of_isUnit_card ρ hg hG]
  exact isCompl_invariants_ker_norm_of_isUnit_card ρ hG

end PeriodicComplex

section SharpnessWitnesses

/-- The integral sign representation of `C_2 = Multiplicative (ZMod 2)` on the nontrivial
`ℤ`-module `ℤ`, sending the generator `.ofAdd 1` to negation. -/
noncomputable def intSignRep : Representation ℤ (Multiplicative (ZMod 2)) ℤ :=
  LinearEquiv.cyclicRepresentation (LinearEquiv.neg ℤ) (by ext x; simp [sq])

/-- Definitional expansion of `PaperLib.Representation.intSignRep` via `LinearEquiv.neg ℤ`. -/
theorem intSignRep_def :
    intSignRep = LinearEquiv.cyclicRepresentation (LinearEquiv.neg ℤ) (by ext x; simp [sq]) := by
  rfl

/-- The generator `.ofAdd 1` acts on `ℤ` in `intSignRep` by negation. -/
@[simp]
theorem intSignRep_ofAdd_one_apply (x : ℤ) :
    intSignRep (.ofAdd 1) x = -x := by
  rw [intSignRep_def, LinearEquiv.cyclicRepresentation_ofAdd_one_apply, LinearEquiv.neg_apply]

/-- For the `C_2` sign representation on `ℤ` (where `|C_2| = 2` is not a unit in `ℤ`), the group
norm vanishes identically, so `LinearMap.ker intSignRep.norm = ⊤`. -/
theorem ker_norm_intSignRep_eq_top : LinearMap.ker intSignRep.norm = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [LinearMap.mem_ker,
    norm_eq_cyclicPartialNorm_orderOf intSignRep Multiplicative.mem_zpowers_ofAdd_one]
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers Multiplicative.mem_zpowers_ofAdd_one]
    simp
  rw [hord, cyclicPartialNorm_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- For the `C_2` sign representation on `ℤ`, the image
`LinearMap.range (LinearMap.id - intSignRep (.ofAdd 1))` equals `Submodule.span ℤ {(2 : ℤ)}`. -/
theorem range_id_sub_intSignRep :
    LinearMap.range (LinearMap.id - intSignRep (.ofAdd 1)) = Submodule.span ℤ {(2 : ℤ)} := by
  ext x
  rw [LinearMap.mem_range, Submodule.mem_span_singleton]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩, fun ⟨b, hb⟩ ↦ ⟨b, ?_⟩⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, intSignRep_ofAdd_one_apply] at hb
    rw [zsmul_eq_mul, Int.cast_id]
    omega
  · rw [LinearMap.sub_apply, LinearMap.id_apply, intSignRep_ofAdd_one_apply]
    rw [zsmul_eq_mul, Int.cast_id] at hb
    omega

/-- For the `C_2` sign representation on `ℤ`, `(1 : ℤ)` does not belong to
`LinearMap.range (LinearMap.id - intSignRep (.ofAdd 1)) = 2ℤ`. -/
theorem one_notMem_range_id_sub_intSignRep :
    (1 : ℤ) ∉ LinearMap.range (LinearMap.id - intSignRep (.ofAdd 1)) := by
  rintro ⟨b, hb⟩
  rw [LinearMap.sub_apply, LinearMap.id_apply, intSignRep_ofAdd_one_apply, sub_neg_eq_add] at hb
  omega

/-- On the nontrivial `ℤ`-module `ℤ`, exactness `ker(norm) = range(id - ρ(g))` fails for the `C_2`
sign representation when `(Nat.card G : ℤ)` is not invertible. -/
theorem ker_norm_intSignRep_ne_range_id_sub :
    LinearMap.ker intSignRep.norm ≠ LinearMap.range (LinearMap.id - intSignRep (.ofAdd 1)) := by
  intro h
  apply one_notMem_range_id_sub_intSignRep
  rw [← h, ker_norm_intSignRep_eq_top]
  trivial

/-- The rational sign representation of `C_2 = Multiplicative (ZMod 2)` on the nontrivial
`ℚ`-vector space `ℚ`, sending `.ofAdd 1` to negation. -/
noncomputable def ratSignRep : Representation ℚ (Multiplicative (ZMod 2)) ℚ :=
  LinearEquiv.cyclicRepresentation (LinearEquiv.neg ℚ) (by ext x; simp [sq])

/-- Definitional expansion of `PaperLib.Representation.ratSignRep` via `LinearEquiv.neg ℚ`. -/
theorem ratSignRep_def :
    ratSignRep = LinearEquiv.cyclicRepresentation (LinearEquiv.neg ℚ) (by ext x; simp [sq]) := by
  rfl

/-- The generator `.ofAdd 1` acts on `ℚ` in `ratSignRep` by negation. -/
@[simp]
theorem ratSignRep_ofAdd_one_apply (x : ℚ) :
    ratSignRep (.ofAdd 1) x = -x := by
  rw [ratSignRep_def, LinearEquiv.cyclicRepresentation_ofAdd_one_apply, LinearEquiv.neg_apply]

/-- Positive non-vacuity witness over `[Nontrivial ℚ]`: for `ratSignRep` on `ℚ`, the group order
`(Nat.card (Multiplicative (ZMod 2)) : ℚ) = 2` is a unit, and
`LinearMap.ker ratSignRep.norm = LinearMap.range (LinearMap.id - ratSignRep (.ofAdd 1)) = ⊤` is
nontrivial (`(1 : ℚ) ≠ 0` lies in both). -/
theorem ker_norm_ratSignRep_eq_range_id_sub :
    IsUnit (Nat.card (Multiplicative (ZMod 2)) : ℚ) ∧
      LinearMap.ker ratSignRep.norm =
        LinearMap.range (LinearMap.id - ratSignRep (.ofAdd 1)) ∧
      (1 : ℚ) ∈ LinearMap.ker ratSignRep.norm := by
  have hunit : IsUnit (Nat.card (Multiplicative (ZMod 2)) : ℚ) := by
    simp
  refine ⟨hunit,
    ker_norm_eq_range_id_sub_of_isUnit_card ratSignRep
      Multiplicative.mem_zpowers_ofAdd_one hunit, ?_⟩
  rw [ker_norm_eq_range_id_sub_of_isUnit_card ratSignRep
    Multiplicative.mem_zpowers_ofAdd_one hunit]
  refine ⟨(2⁻¹ : ℚ), ?_⟩
  rw [LinearMap.sub_apply, LinearMap.id_apply, ratSignRep_ofAdd_one_apply]
  norm_num

end SharpnessWitnesses

end Representation

end PaperLib
