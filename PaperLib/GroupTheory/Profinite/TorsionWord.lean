module

public import PaperLib.GroupTheory.Nilpotent.Engel
public import PaperLib.GroupTheory.Order.OrderType
public import PaperLib.Topology.Algebra.SemidirectProduct
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Basic

import Mathlib.Topology.Separation.Connected

/-!
# Profinite Torsion Word Sets, Twisted Power Products, and Quotient Automorphisms

Foundational algebraic, topological, and commutator infrastructure for torsion word equations and
twisted power products in groups and profinite groups:

1. **Power-solution loci and twisted power products**:
   bridge lemmas for `Monoid.powSolSet`, the recursive twisted product `Group.twistedPowProd` and
   its solution set `Group.twistedSolutionSet`, together with recursion, addition, functoriality,
   product, continuity, closedness, and quotient cardinality bounds
   (`Group.ncard_twistedSolutionSet_le_quotient`).
2. **Semidirect products and cyclic `ZMod` actions**:
   total disconnectedness `SemidirectProduct.instTotallyDisconnectedSpace`, discrete-base
   continuity `SemidirectProduct.continuousAction_of_continuous_apply`, the cyclic automorphism
   action `Group.zmodAutAction`, exact power formulas in semidirect products
   (`SemidirectProduct.pow_eq`) and normal cosets (`Group.mul_pow_eq_twistedPowProd_mul`), and
   coset solution characterizations.
3. **Hughes–Thompson subgroups, profinite interior criteria, and invariant finite-index quotients**:
   `Group.hughesSubgroup` (normality, characteristicity, triviality equivalence, and
   `DihedralGroup 3` witnesses), the equivalence between containing a coset of an open (normal)
   subgroup and having nonempty interior in a profinite group, and finite-index subgroup invariance
   and induced quotient automorphisms (`QuotientGroup.quotientAutOfMapLe`).
4. **Eight-cube `2`-Engel commutator identity**:
   `Group.commutatorElement_commutatorElement_eq_one_of_eight_cubes` and its twisted-product
   counterpart `Group.commutatorElement_commutatorElement_eq_one_of_twisted_eight`, yielding
   `Group.isBoundedEngel_two_of_twistedSolutionSet_three_eq_univ`.

## Main declarations

* `Monoid.one_mem_powSolSet`, `Monoid.mem_powSolSet_of_dvd`, `Monoid.powSolSet_subset_of_dvd`,
  `Monoid.map_mem_powSolSet`, `Monoid.map_mem_powSolSet_iff`, `Monoid.isClosed_powSolSet`,
  `Monoid.ncard_powSolSet_congr`, `Group.inv_mem_powSolSet_iff`, `Group.conj_mem_powSolSet_iff`.
* `Group.twistedPowProd`, `Group.twistedPowProd_def`, `Group.twistedPowProd_two`,
  `Group.twistedPowProd_three`, `Group.twistedSolutionSet`, `Group.twistedSolutionSet_def`,
  `Group.ncard_twistedSolutionSet_le_quotient`.
* `SemidirectProduct.instTotallyDisconnectedSpace`,
  `SemidirectProduct.continuousAction_of_continuous_apply`, `Group.zmodAutAction`,
  `Group.zmodAutAction_ofAdd_neg_one`, `SemidirectProduct.pow_eq`,
  `SemidirectProduct.mem_powSolSet_iff`, `SemidirectProduct.powSolSet_inter_right_eq_image`,
  `Group.mul_pow_eq_twistedPowProd_mul`,
  `Group.mul_mem_powSolSet_iff_mem_twistedSolutionSet`.
* `Group.hughesSubgroup`, `Group.hughesSubgroup_characteristic`, `Group.hughesSubgroup_normal`,
  `Subgroup.exists_openSubgroup_coset_subset_iff_interior_nonempty`,
  `OpenNormalSubgroup.exists_coset_subset_iff_interior_nonempty`,
  `Subgroup.exists_openSubgroup_coset_orderOf_dvd_iff_interior_nonempty`,
  `Subgroup.map_eq_self_of_map_le_of_finiteIndex`,
  `Subgroup.comap_eq_self_of_map_le_of_finiteIndex`, `QuotientGroup.quotientAutOfMapLe`.
* `Group.commutatorElement_commutatorElement_eq_one_of_eight_cubes`,
  `Group.commutatorElement_commutatorElement_eq_one_of_twisted_eight`,
  `Group.isBoundedEngel_two_of_twistedSolutionSet_three_eq_univ`,
  `Group.hughesSubgroup_dihedralGroup_three_two_ne_bot`,
  `Group.hughesSubgroup_dihedralGroup_three_two_ne_top`.
-/

public section

open scoped commutatorElement
open Filter Topology

/-! ### 1. Power-Solution Loci Bridges and Twisted Power Products -/

namespace Monoid

section PowSolSetBridge

variable {M : Type*} [Monoid M]

/-- The identity element always belongs to `Monoid.powSolSet n M`. -/
theorem one_mem_powSolSet (n : ℕ) : (1 : M) ∈ powSolSet n M := one_pow n

/-- If `m ∣ n`, then every `m`-th power solution is an `n`-th power solution. -/
theorem mem_powSolSet_of_dvd {m n : ℕ} (hmn : m ∣ n) {x : M}
    (hx : x ∈ powSolSet m M) : x ∈ powSolSet n M := by
  obtain ⟨k, rfl⟩ := hmn
  rw [mem_powSolSet_iff, pow_mul, mem_powSolSet_iff.mp hx, one_pow]

/-- If `m ∣ n`, then `Monoid.powSolSet m M ⊆ Monoid.powSolSet n M`. -/
theorem powSolSet_subset_of_dvd {m n : ℕ} (hmn : m ∣ n) :
    powSolSet m M ⊆ powSolSet n M :=
  fun _ hx ↦ mem_powSolSet_of_dvd hmn hx

end PowSolSetBridge

/-- Monoid homomorphisms preserve `Monoid.powSolSet`. -/
theorem map_mem_powSolSet {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) {n : ℕ} {x : M}
    (hx : x ∈ powSolSet n M) : f x ∈ powSolSet n N := by
  rw [mem_powSolSet_iff, ← map_pow, mem_powSolSet_iff.mp hx, map_one]

/-- Injective monoid homomorphisms reflect and preserve `Monoid.powSolSet`. -/
theorem map_mem_powSolSet_iff {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] (f : F) (hf : Function.Injective f) {n : ℕ} {x : M} :
    f x ∈ powSolSet n N ↔ x ∈ powSolSet n M := by
  rw [mem_powSolSet_iff, mem_powSolSet_iff, ← map_pow, ← map_one f, hf.eq_iff]

/-- Under continuous multiplication and `T₁` separation, `Monoid.powSolSet n M` is closed. -/
theorem isClosed_powSolSet {M : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M]
    [T1Space M] (n : ℕ) : IsClosed (powSolSet n M) :=
  isClosed_singleton.preimage (continuous_pow n)

/-- Multiplicative isomorphisms preserve the cardinality `Set.ncard` of `Monoid.powSolSet`. -/
theorem ncard_powSolSet_congr {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] (e : M₁ ≃* M₂) (n : ℕ) :
    (powSolSet n M₁).ncard = (powSolSet n M₂).ncard := by
  rw [← e.image_powSolSet n, Set.ncard_image_of_injective _ e.injective]

end Monoid

namespace Group

section PowSolSetGroup

variable {G : Type*} [Group G]

/-- `x⁻¹` satisfies `x⁻¹ ^ n = 1` if and only if `x ^ n = 1`. -/
theorem inv_mem_powSolSet_iff {n : ℕ} {x : G} :
    x⁻¹ ∈ Monoid.powSolSet n G ↔ x ∈ Monoid.powSolSet n G := by
  simp only [Monoid.mem_powSolSet_iff, inv_pow, inv_eq_one]

/-- Conjugation preserves membership in `Monoid.powSolSet n G`. -/
theorem conj_mem_powSolSet_iff {n : ℕ} (g x : G) :
    g * x * g⁻¹ ∈ Monoid.powSolSet n G ↔ x ∈ Monoid.powSolSet n G := by
  simp only [Monoid.mem_powSolSet_iff, conj_pow]
  exact ⟨fun h ↦ mul_left_cancel (a := g) <| mul_right_cancel (b := g⁻¹) <| by
    simpa [mul_one, one_mul] using h, fun h ↦ by rw [h, mul_one, mul_inv_cancel]⟩

end PowSolSetGroup

section TwistedPowProd

variable {G : Type*} [Group G]

private theorem iterate_map_one (φ : G →* G) : ∀ k : ℕ, (φ^[k]) 1 = 1
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', iterate_map_one φ k, map_one]

private theorem iterate_map_mul (φ : G →* G) :
    ∀ (k : ℕ) (a b : G), (φ^[k]) (a * b) = (φ^[k]) a * (φ^[k]) b
  | 0, _, _ => rfl
  | k + 1, a, b => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', iterate_map_mul φ k a b, map_mul]

/-- The twisted power product `x * φ(x) * φ²(x) * ... * φ^(k-1)(x)` for `φ : G →* G`. -/
def twistedPowProd (φ : G →* G) : ℕ → G → G
  | 0, _ => 1
  | k + 1, x => twistedPowProd φ k x * (φ^[k]) x

/-- Explicit recursion equation for `Group.twistedPowProd`. -/
theorem twistedPowProd_def (φ : G →* G) (k : ℕ) (x : G) :
    twistedPowProd φ k x = Nat.rec (1 : G) (fun m acc ↦ acc * (φ^[m]) x) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [twistedPowProd, ih]

/-- At exponent `0`, `Group.twistedPowProd φ 0 x` equals `1`. -/
@[simp, grind =]
theorem twistedPowProd_zero (φ : G →* G) (x : G) : twistedPowProd φ 0 x = 1 := by rfl

/-- Step law: `twistedPowProd φ (k + 1) x = twistedPowProd φ k x * (φ^[k]) x`. -/
@[simp, grind =]
theorem twistedPowProd_succ (φ : G →* G) (k : ℕ) (x : G) :
    twistedPowProd φ (k + 1) x = twistedPowProd φ k x * (φ^[k]) x := by rfl

/-- The twisted power product of the identity `1 : G` is `1` at every exponent `k`. -/
@[simp, grind =]
theorem twistedPowProd_one_left (φ : G →* G) : ∀ k : ℕ, twistedPowProd φ k 1 = 1
  | 0 => rfl
  | k + 1 => by
    rw [twistedPowProd_succ, twistedPowProd_one_left φ k, iterate_map_one φ k, mul_one]

/-- At exponent `1`, `Group.twistedPowProd φ 1 x` equals `x`. -/
theorem twistedPowProd_one_step (φ : G →* G) (x : G) : twistedPowProd φ 1 x = x := by
  rw [twistedPowProd_succ, twistedPowProd_zero, one_mul, Function.iterate_zero_apply]

/-- At exponent `2`, `Group.twistedPowProd φ 2 x` equals `x * φ x`. -/
theorem twistedPowProd_two (φ : G →* G) (x : G) : twistedPowProd φ 2 x = x * φ x := by
  rw [twistedPowProd_succ, twistedPowProd_one_step, Function.iterate_one]

/-- At exponent `3`, `Group.twistedPowProd φ 3 x` equals `x * φ x * (φ^[2]) x`. -/
theorem twistedPowProd_three (φ : G →* G) (x : G) :
    twistedPowProd φ 3 x = x * φ x * (φ^[2]) x := by
  rw [twistedPowProd_succ, twistedPowProd_two]

/-- Iterating `φ` distributes into the base argument of `Group.twistedPowProd`. -/
theorem iterate_twistedPowProd (φ : G →* G) (m : ℕ) :
    ∀ (n : ℕ) (x : G), (φ^[m]) (twistedPowProd φ n x) = twistedPowProd φ n ((φ^[m]) x)
  | 0, _ => iterate_map_one φ m
  | n + 1, x => by
    rw [twistedPowProd_succ, iterate_map_mul, iterate_twistedPowProd φ m n x, twistedPowProd_succ,
      ← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm m n]

/-- Addition law for `Group.twistedPowProd`:
`twistedPowProd φ (m + n) x = twistedPowProd φ m x * (φ^[m]) (twistedPowProd φ n x)`. -/
theorem twistedPowProd_add (φ : G →* G) (m : ℕ) :
    ∀ (n : ℕ) (x : G),
      twistedPowProd φ (m + n) x = twistedPowProd φ m x * (φ^[m]) (twistedPowProd φ n x)
  | 0, x => by rw [Nat.add_zero, twistedPowProd_zero, iterate_map_one, mul_one]
  | n + 1, x => by
    rw [← Nat.add_assoc, twistedPowProd_succ, twistedPowProd_add φ m n x,
      Function.iterate_add_apply, mul_assoc, ← iterate_map_mul, ← twistedPowProd_succ]

/-- Left-peeling step: `twistedPowProd φ (k + 1) x = x * φ (twistedPowProd φ k x)`. -/
theorem twistedPowProd_succ' (φ : G →* G) (k : ℕ) (x : G) :
    twistedPowProd φ (k + 1) x = x * φ (twistedPowProd φ k x) := by
  rw [Nat.add_comm k 1, twistedPowProd_add φ 1 k x, twistedPowProd_one_step, Function.iterate_one]

/-- When `φ = MonoidHom.id G`, `Group.twistedPowProd` reduces to ordinary powers `x ^ k`. -/
@[simp]
theorem twistedPowProd_id : ∀ (k : ℕ) (x : G), twistedPowProd (MonoidHom.id G) k x = x ^ k
  | 0, x => by rw [twistedPowProd_zero, pow_zero]
  | k + 1, x => by
    rw [twistedPowProd_succ, twistedPowProd_id k x, MonoidHom.coe_id,
      Function.iterate_id, id_eq, pow_succ]

end TwistedPowProd

/-- Equivariant group homomorphisms intertwine `Group.twistedPowProd`. -/
theorem map_twistedPowProd {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (φ : G →* G) (ψ : H →* H) (h : ∀ y, f (φ y) = ψ (f y)) :
    ∀ (k : ℕ) (x : G), f (twistedPowProd φ k x) = twistedPowProd ψ k (f x)
  | 0, _ => map_one f
  | k + 1, x => by
    have hiter : ∀ m y, f ((φ^[m]) y) = (ψ^[m]) (f y) := fun m ↦ by
      induction m with
      | zero => intro _; rfl
      | succ m ihm =>
        intro y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ihm]
    rw [twistedPowProd_succ, map_mul, map_twistedPowProd f φ ψ h k x, hiter k x,
      twistedPowProd_succ]

/-- `Group.twistedPowProd` on an indexed product under `MonoidHom.piMap` acts coordinatewise. -/
theorem twistedPowProd_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (φ : ∀ i, G i →* G i) (k : ℕ) (x : ∀ i, G i) (i : ι) :
    twistedPowProd (MonoidHom.piMap φ) k x i = twistedPowProd (φ i) k (x i) :=
  map_twistedPowProd (Pi.evalMonoidHom G i) (MonoidHom.piMap φ) (φ i) (fun _ ↦ rfl) k x

/-- `Group.twistedPowProd` on a binary product under `φ.prodMap ψ` acts coordinatewise. -/
theorem twistedPowProd_prod {G H : Type*} [Group G] [Group H]
    (φ : G →* G) (ψ : H →* H) (k : ℕ) (x : G) (y : H) :
    twistedPowProd (φ.prodMap ψ) k (x, y) = (twistedPowProd φ k x, twistedPowProd ψ k y) := by
  ext
  · exact map_twistedPowProd (MonoidHom.fst G H) (φ.prodMap ψ) φ (fun _ ↦ rfl) k (x, y)
  · exact map_twistedPowProd (MonoidHom.snd G H) (φ.prodMap ψ) ψ (fun _ ↦ rfl) k (x, y)

/-- Continuity of `twistedPowProd φ k` when `φ` and multiplication are continuous. -/
@[continuity, fun_prop]
theorem continuous_twistedPowProd {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {φ : G →* G} (hφ : Continuous φ) : ∀ k : ℕ, Continuous (twistedPowProd φ k)
  | 0 => continuous_const
  | k + 1 => (continuous_twistedPowProd hφ k).mul (hφ.iterate k)

section TwistedSolutionSet

variable (G : Type*) [Group G] (φ : G →* G)

/-- The set `{x : G | twistedPowProd φ n x = 1}` of `φ`-twisted `n`-th power solutions in `G`. -/
def twistedSolutionSet (n : ℕ) : Set G := {x : G | twistedPowProd φ n x = 1}

/-- Definitional unfolding of `Group.twistedSolutionSet`. -/
theorem twistedSolutionSet_def (n : ℕ) :
    twistedSolutionSet G φ n = {x : G | twistedPowProd φ n x = 1} := by rfl

variable {G φ}

/-- Membership in `Group.twistedSolutionSet G φ n` means `twistedPowProd φ n x = 1`. -/
@[simp, grind =]
theorem mem_twistedSolutionSet_iff {n : ℕ} {x : G} :
    x ∈ twistedSolutionSet G φ n ↔ twistedPowProd φ n x = 1 := Iff.rfl

/-- The identity element always belongs to `Group.twistedSolutionSet G φ n`. -/
theorem one_mem_twistedSolutionSet (n : ℕ) : (1 : G) ∈ twistedSolutionSet G φ n :=
  twistedPowProd_one_left φ n

/-- For `MonoidHom.id G`, `Group.twistedSolutionSet` equals `Monoid.powSolSet`. -/
@[simp]
theorem twistedSolutionSet_id (n : ℕ) :
    twistedSolutionSet G (MonoidHom.id G) n = Monoid.powSolSet n G := by
  ext x; simp only [mem_twistedSolutionSet_iff, twistedPowProd_id, Monoid.mem_powSolSet_iff]

/-- At exponent `0`, every group element lies in `Group.twistedSolutionSet G φ 0`. -/
@[simp]
theorem twistedSolutionSet_zero : twistedSolutionSet G φ 0 = Set.univ := by
  ext x; simp only [mem_twistedSolutionSet_iff, twistedPowProd_zero, Set.mem_univ]

/-- At exponent `1`, `Group.twistedSolutionSet G φ 1` is the singleton `{1}`. -/
@[simp]
theorem twistedSolutionSet_one : twistedSolutionSet G φ 1 = ({1} : Set G) := by
  ext x; simp only [mem_twistedSolutionSet_iff, twistedPowProd_one_step, Set.mem_singleton_iff]

end TwistedSolutionSet

/-- Equivariant group homomorphisms preserve `Group.twistedSolutionSet`. -/
theorem map_mem_twistedSolutionSet {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) {φ : G →* G} {ψ : H →* H} (h : ∀ y, f (φ y) = ψ (f y))
    {n : ℕ} {x : G} (hx : x ∈ twistedSolutionSet G φ n) :
    f x ∈ twistedSolutionSet H ψ n := by
  rw [mem_twistedSolutionSet_iff, ← map_twistedPowProd f φ ψ h,
    mem_twistedSolutionSet_iff.mp hx, map_one]

/-- Equivariant homomorphisms map `Group.twistedSolutionSet G φ n` into
`Group.twistedSolutionSet H ψ n`. -/
theorem image_subset_twistedSolutionSet {G H F : Type*} [Group G] [Group H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) {φ : G →* G} {ψ : H →* H} (h : ∀ y, f (φ y) = ψ (f y))
    (n : ℕ) : f '' twistedSolutionSet G φ n ⊆ twistedSolutionSet H ψ n := by
  rintro _ ⟨x, hx, rfl⟩; exact map_mem_twistedSolutionSet f h hx

/-- `Group.twistedSolutionSet` on an indexed product is the product of coordinate sets. -/
theorem twistedSolutionSet_pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    (φ : ∀ i, G i →* G i) (n : ℕ) :
    twistedSolutionSet (∀ i, G i) (MonoidHom.piMap φ) n =
      Set.univ.pi fun i ↦ twistedSolutionSet (G i) (φ i) n := by
  ext x; simp only [mem_twistedSolutionSet_iff, Set.mem_univ_pi, funext_iff, twistedPowProd_pi,
    Pi.one_apply]

/-- `Group.twistedSolutionSet` on a binary product is the product of coordinate sets. -/
theorem twistedSolutionSet_prod {G H : Type*} [Group G] [Group H]
    (φ : G →* G) (ψ : H →* H) (n : ℕ) :
    twistedSolutionSet (G × H) (φ.prodMap ψ) n =
      twistedSolutionSet G φ n ×ˢ twistedSolutionSet H ψ n := by
  ext ⟨x, y⟩; simp only [mem_twistedSolutionSet_iff, twistedPowProd_prod, Prod.mk_eq_one,
    Set.mem_prod]

/-- Under continuous multiplication and `T₁` separation, `Group.twistedSolutionSet G φ n` is
closed whenever `φ` is continuous. -/
theorem isClosed_twistedSolutionSet {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    [T1Space G] {φ : G →* G} (hφ : Continuous φ) (n : ℕ) :
    IsClosed (twistedSolutionSet G φ n) :=
  isClosed_singleton.preimage (continuous_twistedPowProd hφ n)

/-- Equivariant isomorphisms preserve `Set.ncard` of `Group.twistedSolutionSet`. -/
theorem ncard_twistedSolutionSet_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    {φ : G →* G} {ψ : H →* H} (h : ∀ x, e (φ x) = ψ (e x)) (n : ℕ) :
    (twistedSolutionSet G φ n).ncard = (twistedSolutionSet H ψ n).ncard := by
  have hsymm : ∀ y, e.symm (ψ y) = φ (e.symm y) := fun y ↦ e.injective <| by
    rw [e.apply_symm_apply, h, e.apply_symm_apply]
  exact Set.ncard_congr'
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, map_mem_twistedSolutionSet e h hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, map_mem_twistedSolutionSet e.symm hsymm hy⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }

private theorem ncard_preimage_eq_ncard_mul_card_ker {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (T : Set H) :
    (f ⁻¹' T).ncard = T.ncard * Nat.card f.ker := by
  classical
  let s : H → G := Function.surjInv hf
  have hs : ∀ y, f (s y) = y := Function.surjInv_eq hf
  have heq : (f ⁻¹' T).ncard = (T ×ˢ (Set.univ : Set f.ker)).ncard :=
    Set.ncard_congr'
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨(f x, ⟨x * (s (f x))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩), hx, trivial⟩
        invFun := fun ⟨⟨y, k⟩, hy, _⟩ ↦
          ⟨(k : G) * s y, by
            rw [Set.mem_preimage, map_mul, MonoidHom.mem_ker.mp k.2, one_mul, hs]; exact hy⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (by simp [mul_assoc])
        right_inv := fun ⟨⟨y, k⟩, _, _⟩ ↦ by
          have hfk : f ((k : G) * s y) = y := by
            rw [map_mul, MonoidHom.mem_ker.mp k.2, one_mul, hs]
          refine Subtype.ext (Prod.ext hfk (Subtype.ext ?_)); simp [hfk] }
  rw [heq, Set.ncard_prod, Set.ncard_univ]

/-- The cardinality of `Group.twistedSolutionSet G φ n` is at most `Nat.card f.ker` times that
of an equivariant quotient. -/
theorem ncard_twistedSolutionSet_le_card_ker_mul {G H : Type*} [Group G] [Finite G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) {φ : G →* G} {ψ : H →* H}
    (h : ∀ y, f (φ y) = ψ (f y)) (n : ℕ) :
    (twistedSolutionSet G φ n).ncard ≤ Nat.card f.ker * (twistedSolutionSet H ψ n).ncard := by
  have hsub : twistedSolutionSet G φ n ⊆ f ⁻¹' twistedSolutionSet H ψ n :=
    fun _ hx ↦ map_mem_twistedSolutionSet f h hx
  calc (twistedSolutionSet G φ n).ncard
      ≤ (f ⁻¹' twistedSolutionSet H ψ n).ncard := Set.ncard_le_ncard hsub
    _ = (twistedSolutionSet H ψ n).ncard * Nat.card f.ker :=
      ncard_preimage_eq_ncard_mul_card_ker f hf (twistedSolutionSet H ψ n)
    _ = Nat.card f.ker * (twistedSolutionSet H ψ n).ncard := mul_comm _ _

/-- The proportion of `φ`-twisted `n`-th power solutions in a finite group `G` is at most that
in any equivariant quotient `H`. -/
theorem ncard_twistedSolutionSet_le_quotient {G H : Type*} [Group G] [Finite G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) {φ : G →* G} {ψ : H →* H}
    (h : ∀ y, f (φ y) = ψ (f y)) (n : ℕ) :
    ((twistedSolutionSet G φ n).ncard : ℝ) / (Nat.card G : ℝ) ≤
      ((twistedSolutionSet H ψ n).ncard : ℝ) / (Nat.card H : ℝ) := by
  have hGcard : Nat.card G = Nat.card H * Nat.card f.ker := by
    have hidx := Subgroup.index_mul_card f.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv] at hidx
    exact hidx.symm
  have : Finite H := Finite.of_surjective f hf
  have hKpos : (0 : ℝ) < (Nat.card f.ker : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hHpos : (0 : ℝ) < (Nat.card H : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hle : ((twistedSolutionSet G φ n).ncard : ℝ) ≤
      (twistedSolutionSet H ψ n).ncard * (Nat.card f.ker : ℝ) := by
    exact_mod_cast (ncard_twistedSolutionSet_le_card_ker_mul f hf h n).trans_eq (mul_comm _ _)
  rw [hGcard, Nat.cast_mul, div_le_div_iff₀ (mul_pos hHpos hKpos) hHpos]
  calc ((twistedSolutionSet G φ n).ncard : ℝ) * (Nat.card H : ℝ)
      ≤ ((twistedSolutionSet H ψ n).ncard * (Nat.card f.ker : ℝ)) * (Nat.card H : ℝ) :=
        mul_le_mul_of_nonneg_right hle hHpos.le
    _ = (twistedSolutionSet H ψ n).ncard * ((Nat.card H : ℝ) * (Nat.card f.ker : ℝ)) := by
        ring

end Group

/-! ### 2. Semidirect Products, Cyclic `ZMod` Actions, and Coset Power Formulas -/

namespace SemidirectProduct

section Topology

variable {N Q : Type*} [Group N] [Group Q] [TopologicalSpace N] [TopologicalSpace Q]
  {act : Q →* MulAut N}

/-- `N ⋊[act] Q` is totally disconnected whenever both `N` and `Q` are totally disconnected. -/
instance instTotallyDisconnectedSpace [TotallyDisconnectedSpace N] [TotallyDisconnectedSpace Q] :
    TotallyDisconnectedSpace (N ⋊[act] Q) :=
  homeomorphProd.symm.totallyDisconnectedSpace

/-- A twisting action `act : Q →* MulAut N` out of a discrete group `Q` is jointly continuous
whenever every fiber `act q : N → N` is continuous. -/
theorem continuousAction_of_continuous_apply [DiscreteTopology Q]
    (hact : ∀ q : Q, Continuous (act q)) : ContinuousAction act where
  continuous_apply := by
    rw [continuous_iff_continuousAt]
    rintro ⟨q, n⟩
    refine ((hact q).comp continuous_snd).continuousAt.congr ?_
    filter_upwards [prod_mem_nhds ((isOpen_discrete ({q} : Set Q)).mem_nhds rfl)
      Filter.univ_mem] with ⟨q', n'⟩ ⟨hq, _⟩
    rw [Set.mem_singleton_iff] at hq
    subst hq
    rfl

/-- Any homomorphism `Q →* TauCeti.ContinuousAut N` from discrete `Q` is a jointly continuous
twisting action on `N`. -/
instance instContinuousActionCompContinuousAut [DiscreteTopology Q]
    (act : Q →* TauCeti.ContinuousAut N) :
    ContinuousAction (TauCeti.ContinuousAut.toMulAut.comp act) :=
  continuousAction_of_continuous_apply fun q ↦ by
    rw [MonoidHom.comp_apply, TauCeti.ContinuousAut.coe_toMulAut]
    exact ((act q).continuous).congr fun _ ↦ rfl

end Topology

section Powers

private lemma monoidHom_pow_apply {A B : Type*} [Group A] [Group B] (f : A →* MulAut B)
    (a : A) : ∀ (m : ℕ) (z : B), (f (a ^ m)) z = ((f a).toMonoidHom^[m]) z
  | 0, _ => by simp
  | m + 1, z => by
    rw [pow_succ, map_mul, MulAut.mul_apply, monoidHom_pow_apply f a m]
    exact (Function.iterate_succ_apply (f a).toMonoidHom m z).symm

variable {N Q : Type*} [Group N] [Group Q] {act : Q →* MulAut N}

/-- Exact power formula: `⟨x, q⟩ ^ k = ⟨Group.twistedPowProd (act q).toMonoidHom k x, q ^ k⟩`. -/
theorem pow_eq (x : N) (q : Q) :
    ∀ k : ℕ, (⟨x, q⟩ : N ⋊[act] Q) ^ k = ⟨Group.twistedPowProd (act q).toMonoidHom k x, q ^ k⟩
  | 0 => by rw [pow_zero, Group.twistedPowProd_zero, pow_zero]; rfl
  | k + 1 => by
    rw [pow_succ, pow_eq x q k, mul_def, Group.twistedPowProd_succ, pow_succ,
      monoidHom_pow_apply act q k x]

/-- Left coordinate of a power in `N ⋊[act] Q`. -/
theorem pow_left (y : N ⋊[act] Q) (k : ℕ) :
    (y ^ k).left = Group.twistedPowProd (act y.right).toMonoidHom k y.left := by
  simpa using congrArg SemidirectProduct.left (pow_eq (act := act) y.left y.right k)

/-- Membership of `y` in `Monoid.powSolSet n (N ⋊[act] Q)` splits into twisted membership of
`y.left` and torsion membership of `y.right`. -/
theorem mem_powSolSet_iff_and (y : N ⋊[act] Q) (n : ℕ) :
    y ∈ Monoid.powSolSet n (N ⋊[act] Q) ↔
      y.left ∈ Group.twistedSolutionSet N (act y.right).toMonoidHom n ∧
        y.right ∈ Monoid.powSolSet n Q := by
  rw [Monoid.mem_powSolSet_iff, SemidirectProduct.ext_iff, pow_left, pow_right,
    one_left, one_right, Group.mem_twistedSolutionSet_iff, Monoid.mem_powSolSet_iff]

/-- When `q ^ n = 1`, `⟨x, q⟩ ∈ Monoid.powSolSet n (N ⋊[act] Q)` iff
`x ∈ Group.twistedSolutionSet N (act q).toMonoidHom n`. -/
theorem mem_powSolSet_iff (x : N) {q : Q} {n : ℕ} (hq : q ^ n = 1) :
    (⟨x, q⟩ : N ⋊[act] Q) ∈ Monoid.powSolSet n (N ⋊[act] Q) ↔
      x ∈ Group.twistedSolutionSet N (act q).toMonoidHom n := by
  rw [mem_powSolSet_iff_and]
  simp only [Monoid.mem_powSolSet_iff, hq, and_true]

/-- When `q ^ n = 1`, the `q`-fiber of `Monoid.powSolSet n (N ⋊[act] Q)` is the image of
`Group.twistedSolutionSet N (act q).toMonoidHom n` under `x ↦ ⟨x, q⟩`. -/
theorem powSolSet_inter_right_eq_image {q : Q} {n : ℕ} (hq : q ^ n = 1) :
    Monoid.powSolSet n (N ⋊[act] Q) ∩ (SemidirectProduct.right ⁻¹' {q}) =
      (fun x : N ↦ (⟨x, q⟩ : N ⋊[act] Q)) ''
        Group.twistedSolutionSet N (act q).toMonoidHom n := by
  ext ⟨x, q'⟩
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨hx, rfl⟩; exact ⟨x, (mem_powSolSet_iff (act := act) x hq).mp hx, rfl⟩
  · rintro ⟨x₀, hx₀, heq⟩
    obtain ⟨rfl, rfl⟩ := SemidirectProduct.ext_iff.mp heq
    exact ⟨(mem_powSolSet_iff (act := act) x₀ hq).mpr hx₀, rfl⟩

/-- When `q ^ n = 1`, the `q`-fiber of `Monoid.powSolSet n (N ⋊[act] Q)` has the same
cardinality as `Group.twistedSolutionSet N (act q).toMonoidHom n`. -/
theorem ncard_powSolSet_inter_right_eq {q : Q} {n : ℕ} (hq : q ^ n = 1) :
    (Monoid.powSolSet n (N ⋊[act] Q) ∩ (SemidirectProduct.right ⁻¹' {q})).ncard =
      (Group.twistedSolutionSet N (act q).toMonoidHom n).ncard := by
  rw [powSolSet_inter_right_eq_image (act := act) hq]
  exact Set.ncard_image_of_injective _ fun _ _ h ↦ congrArg SemidirectProduct.left h

end Powers

end SemidirectProduct

namespace Group

section ZModAutAction

variable {G : Type*} [Group G] {n : ℕ}

/-- Cyclic twisting homomorphism `Multiplicative (ZMod n) →* MulAut G` sending
`Multiplicative.ofAdd 1` to `φ : MulAut G`, constructed from `hφ : φ ^ n = 1` via `ZMod.lift`. -/
def zmodAutAction (φ : MulAut G) (hφ : φ ^ n = 1) : Multiplicative (ZMod n) →* MulAut G :=
  AddMonoidHom.toMultiplicativeLeft <| ZMod.lift n
    ⟨{ toFun := fun k ↦ Additive.ofMul (φ ^ k)
       map_zero' := by rw [zpow_zero]; rfl
       map_add' := fun a b ↦ by rw [zpow_add]; rfl },
     by change Additive.ofMul (φ ^ (n : ℤ)) = 0; rw [zpow_natCast, hφ]; rfl⟩

/-- Definitional unfolding of `Group.zmodAutAction`. -/
theorem zmodAutAction_def (φ : MulAut G) (hφ : φ ^ n = 1) (q : Multiplicative (ZMod n)) :
    zmodAutAction φ hφ q = Additive.toMul (ZMod.lift n
      ⟨{ toFun := fun k ↦ Additive.ofMul (φ ^ k)
         map_zero' := by rw [zpow_zero]; rfl
         map_add' := fun a b ↦ by rw [zpow_add]; rfl },
       by change Additive.ofMul (φ ^ (n : ℤ)) = 0; rw [zpow_natCast, hφ]; rfl⟩
      (Multiplicative.toAdd q)) := by rfl

/-- Evaluation of `Group.zmodAutAction` on integer casts `Multiplicative.ofAdd (k : ZMod n)`. -/
theorem zmodAutAction_ofAdd_intCast (φ : MulAut G) (hφ : φ ^ n = 1) (k : ℤ) :
    zmodAutAction φ hφ (Multiplicative.ofAdd (k : ZMod n)) = φ ^ k := by
  rw [zmodAutAction_def, toAdd_ofAdd, ZMod.lift_coe]; rfl

/-- Evaluation of `Group.zmodAutAction` on natural casts `Multiplicative.ofAdd (k : ZMod n)`. -/
@[simp, grind =]
theorem zmodAutAction_ofAdd_natCast (φ : MulAut G) (hφ : φ ^ n = 1) (k : ℕ) :
    zmodAutAction φ hφ (Multiplicative.ofAdd (k : ZMod n)) = φ ^ k := by
  rw [← Int.cast_natCast k, zmodAutAction_ofAdd_intCast, zpow_natCast]

/-- Evaluation of `Group.zmodAutAction` on the canonical generator `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem zmodAutAction_ofAdd_one (φ : MulAut G) (hφ : φ ^ n = 1) :
    zmodAutAction φ hφ (Multiplicative.ofAdd (1 : ZMod n)) = φ := by
  simpa only [Nat.cast_one, pow_one] using zmodAutAction_ofAdd_natCast φ hφ 1

/-- Evaluation of `Group.zmodAutAction` on `Multiplicative.ofAdd (-1 : ZMod n)`. -/
@[grind =]
theorem zmodAutAction_ofAdd_neg_one (φ : MulAut G) (hφ : φ ^ n = 1) :
    zmodAutAction φ hφ (Multiplicative.ofAdd (-1 : ZMod n)) = φ⁻¹ := by
  simpa only [Int.cast_neg, Int.cast_one, zpow_neg_one] using
    zmodAutAction_ofAdd_intCast φ hφ (-1)

/-- When `φ : TauCeti.ContinuousAut G`, every element of `Multiplicative (ZMod n)` acts
continuously under `Group.zmodAutAction`. -/
theorem continuous_zmodAutAction_apply [TopologicalSpace G] (φ : TauCeti.ContinuousAut G)
    (hφ : φ.toMulAut ^ n = 1) (q : Multiplicative (ZMod n)) :
    Continuous (zmodAutAction φ.toMulAut hφ q) := by
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd q)
  have hq : q = Multiplicative.ofAdd (k : ZMod n) := by rw [hk, ofAdd_toAdd]
  rw [hq, zmodAutAction_ofAdd_intCast, ← map_zpow TauCeti.ContinuousAut.toMulAut φ k,
    TauCeti.ContinuousAut.coe_toMulAut]
  exact ((φ ^ k).continuous).congr fun _ ↦ rfl

/-- For `φ : TauCeti.ContinuousAut G`, `Group.zmodAutAction φ.toMulAut hφ` is jointly
continuous. -/
instance continuousAction_zmodAutAction [TopologicalSpace G] (φ : TauCeti.ContinuousAut G)
    (hφ : φ.toMulAut ^ n = 1) :
    SemidirectProduct.ContinuousAction (zmodAutAction φ.toMulAut hφ) :=
  SemidirectProduct.continuousAction_of_continuous_apply (continuous_zmodAutAction_apply φ hφ)

end ZModAutAction

section CosetPower

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

/-- Normal subgroup coset power formula:
`((x : G) * g) ^ k = (Group.twistedPowProd (MulAut.conjNormal g).toMonoidHom k x : G) * g ^ k`.
-/
theorem mul_pow_eq_twistedPowProd_mul (x : N) (g : G) :
    ∀ k : ℕ, ((x : G) * g) ^ k =
      ((twistedPowProd (MulAut.conjNormal (H := N) g).toMonoidHom k x : N) : G) * g ^ k
  | 0 => by simp only [pow_zero, twistedPowProd_zero, OneMemClass.coe_one, mul_one]
  | k + 1 => by
    rw [pow_succ, mul_pow_eq_twistedPowProd_mul x g k, twistedPowProd_succ, Subgroup.coe_mul,
      ← SemidirectProduct.monoidHom_pow_apply (MulAut.conjNormal (H := N)) g k x,
      MulAut.conjNormal_apply, pow_succ]
    group

/-- When `g ^ n = 1`, `(x : G) * g ∈ Monoid.powSolSet n G` iff
`x ∈ Group.twistedSolutionSet N (MulAut.conjNormal g).toMonoidHom n`. -/
theorem mul_mem_powSolSet_iff_mem_twistedSolutionSet (x : N) {g : G} {n : ℕ}
    (hg : g ^ n = 1) :
    (x : G) * g ∈ Monoid.powSolSet n G ↔
      x ∈ twistedSolutionSet N (MulAut.conjNormal (H := N) g).toMonoidHom n := by
  rw [Monoid.mem_powSolSet_iff, mul_pow_eq_twistedPowProd_mul, hg, mul_one,
    OneMemClass.coe_eq_one, mem_twistedSolutionSet_iff]

end CosetPower

/-! ### 3. Hughes–Thompson Subgroups, Profinite Interiors, and Quotient Automorphisms -/

section HughesSubgroup

variable (G : Type*) [Group G]

/-- The **Hughes–Thompson subgroup** $H_n(G) = \langle x \in G \mid x^n \ne 1 \rangle$, generated
by all elements whose $n$-th power is nontrivial. -/
def hughesSubgroup (n : ℕ) : Subgroup G := Subgroup.closure {x : G | x ^ n ≠ 1}

/-- Definitional unfolding of `Group.hughesSubgroup`. -/
theorem hughesSubgroup_def (n : ℕ) :
    hughesSubgroup G n = Subgroup.closure {x : G | x ^ n ≠ 1} := by rfl

variable {G}

/-- Membership characterization for `Group.hughesSubgroup`. -/
theorem mem_hughesSubgroup_iff {n : ℕ} {x : G} :
    x ∈ hughesSubgroup G n ↔ x ∈ Subgroup.closure {y : G | y ^ n ≠ 1} := Iff.rfl

/-- Every element with `x ^ n ≠ 1` lies in `Group.hughesSubgroup G n`. -/
theorem subset_hughesSubgroup (n : ℕ) : {x : G | x ^ n ≠ 1} ⊆ (hughesSubgroup G n : Set G) :=
  Subgroup.subset_closure

/-- An element `x` with `x ^ n ≠ 1` belongs to `Group.hughesSubgroup G n`. -/
theorem mem_hughesSubgroup_of_pow_ne_one {n : ℕ} {x : G} (hx : x ^ n ≠ 1) :
    x ∈ hughesSubgroup G n :=
  subset_hughesSubgroup n hx

/-- `Group.hughesSubgroup G n` is a characteristic subgroup of `G`. -/
instance hughesSubgroup_characteristic (n : ℕ) : (hughesSubgroup G n).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ
  rw [hughesSubgroup_def, Subgroup.closure_le]
  intro x hx
  rw [SetLike.mem_coe, Subgroup.mem_comap, ← hughesSubgroup_def]
  refine mem_hughesSubgroup_of_pow_ne_one fun hpow ↦ ?_
  rw [← map_pow, ← map_one φ, MulEquiv.coe_toMonoidHom, φ.injective.eq_iff] at hpow
  exact hx hpow

/-- `Group.hughesSubgroup G n` is a normal subgroup of `G`. -/
theorem hughesSubgroup_normal (n : ℕ) : (hughesSubgroup G n).Normal := inferInstance

/-- Elements outside `Group.hughesSubgroup G n` belong to `Monoid.powSolSet n G`. -/
theorem compl_hughesSubgroup_subset_powSolSet (n : ℕ) :
    (hughesSubgroup G n : Set G)ᶜ ⊆ Monoid.powSolSet n G :=
  fun _ hx ↦ by_contra fun hnot ↦ hx (mem_hughesSubgroup_of_pow_ne_one hnot)

/-- If `x ∉ Group.hughesSubgroup G n`, then `x ^ n = 1`. -/
theorem pow_eq_one_of_notMem_hughesSubgroup {n : ℕ} {x : G} (hx : x ∉ hughesSubgroup G n) :
    x ^ n = 1 :=
  compl_hughesSubgroup_subset_powSolSet n hx

/-- `Group.hughesSubgroup G n = ⊥` if and only if every element of `G` satisfies `x ^ n = 1`. -/
theorem hughesSubgroup_eq_bot_iff_powSolSet_eq_univ (n : ℕ) :
    hughesSubgroup G n = ⊥ ↔ Monoid.powSolSet n G = Set.univ := by
  rw [hughesSubgroup_def, Subgroup.closure_eq_bot_iff]
  constructor
  · intro h; ext x; simp only [Monoid.mem_powSolSet_iff, Set.mem_univ, iff_true]
    by_contra hne; have h1 : x = 1 := h hne; rw [h1, one_pow] at hne; exact hne rfl
  · intro h x hx
    have hmem : x ∈ Monoid.powSolSet n G := by rw [h]; trivial
    exact False.elim (hx (Monoid.mem_powSolSet_iff.mp hmem))

/-- At exponent `0`, `Group.hughesSubgroup G 0 = ⊥`. -/
@[simp]
theorem hughesSubgroup_zero : hughesSubgroup G 0 = ⊥ :=
  (hughesSubgroup_eq_bot_iff_powSolSet_eq_univ 0).mpr (Monoid.powSolSet_zero G)

/-- At exponent `1`, `Group.hughesSubgroup G 1 = ⊤`. -/
@[simp]
theorem hughesSubgroup_one : hughesSubgroup G 1 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rcases eq_or_ne x 1 with rfl | hne
  · exact one_mem _
  · exact mem_hughesSubgroup_of_pow_ne_one (by simpa [pow_one] using hne)

end HughesSubgroup

end Group

section ProfiniteInterior

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-- In a profinite group `G`, a set `S` contains a left coset of an open normal subgroup iff
`S` has nonempty interior. -/
theorem OpenNormalSubgroup.exists_coset_subset_iff_interior_nonempty (S : Set G) :
    (∃ H : OpenNormalSubgroup G, ∃ t : G, (fun h : G ↦ t * h) '' (H : Set G) ⊆ S) ↔
      (interior S).Nonempty := by
  constructor
  · rintro ⟨H, t, hsub⟩
    exact ⟨t, interior_maximal hsub ((Homeomorph.mulLeft t).isOpenMap _ H.isOpen)
      ⟨1, H.one_mem, mul_one t⟩⟩
  · rintro ⟨t, ht⟩
    have hopen : IsOpen ((fun h : G ↦ t * h) ⁻¹' interior S) :=
      isOpen_interior.preimage (continuous_const_mul t)
    have h1 : (1 : G) ∈ (fun h : G ↦ t * h) ⁻¹' interior S := by
      simpa only [Set.mem_preimage, mul_one] using ht
    obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen h1
    exact ⟨H, t, by rintro _ ⟨h, hh, rfl⟩; exact interior_subset (hH hh)⟩

/-- In a profinite group `G`, a set `S` contains a left coset of an open subgroup iff `S` has
nonempty interior. -/
theorem Subgroup.exists_openSubgroup_coset_subset_iff_interior_nonempty (S : Set G) :
    (∃ H : OpenSubgroup G, ∃ t : G, (fun h : G ↦ t * h) '' (H : Set G) ⊆ S) ↔
      (interior S).Nonempty := by
  constructor
  · rintro ⟨H, t, hsub⟩
    exact ⟨t, interior_maximal hsub ((Homeomorph.mulLeft t).isOpenMap _ H.isOpen)
      ⟨1, H.one_mem, mul_one t⟩⟩
  · intro hne
    obtain ⟨H, t, hsub⟩ := (OpenNormalSubgroup.exists_coset_subset_iff_interior_nonempty S).mpr hne
    exact ⟨H.toOpenSubgroup, t, hsub⟩

/-- In a profinite group `G`, some coset of an open subgroup has all element orders dividing `n`
iff `interior (Monoid.powSolSet n G)` is nonempty. -/
theorem Subgroup.exists_openSubgroup_coset_orderOf_dvd_iff_interior_nonempty (n : ℕ) :
    (∃ H : OpenSubgroup G, ∃ t : G, ∀ h ∈ H, orderOf (t * h) ∣ n) ↔
      (interior (Monoid.powSolSet n G)).Nonempty := by
  rw [← Subgroup.exists_openSubgroup_coset_subset_iff_interior_nonempty]
  refine exists_congr fun H ↦ exists_congr fun t ↦ ⟨?_, ?_⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact Monoid.mem_powSolSet_iff.mpr (orderOf_dvd_iff_pow_eq_one.mp (h x hx))
  · intro h x hx
    exact orderOf_dvd_iff_pow_eq_one.mpr (Monoid.mem_powSolSet_iff.mp (h ⟨x, hx, rfl⟩))

end ProfiniteInterior

section FiniteIndexInvariantQuotient

/-- A finite-index subgroup mapped into itself by an automorphism is preserved by it. -/
theorem Subgroup.map_eq_self_of_map_le_of_finiteIndex {G : Type*} [Group G] (N : Subgroup G)
    [N.FiniteIndex] (φ : MulAut G) (hφ : N.map φ.toMonoidHom ≤ N) :
    N.map φ.toMonoidHom = N :=
  Subgroup.eq_of_index_dvd_index hφ (Subgroup.index_map_equiv N φ).dvd

/-- A finite-index subgroup mapped into itself by an automorphism equals its preimage under
that automorphism. -/
theorem Subgroup.comap_eq_self_of_map_le_of_finiteIndex {G : Type*} [Group G] (N : Subgroup G)
    [N.FiniteIndex] (φ : MulAut G) (hφ : N.map φ.toMonoidHom ≤ N) :
    N.comap φ.toMonoidHom = N := by
  have hmap := Subgroup.map_eq_self_of_map_le_of_finiteIndex N φ hφ
  conv_lhs => rw [← hmap]
  exact Subgroup.comap_map_eq_self_of_injective φ.injective N

/-- Quotient automorphism on `G ⧸ N` induced by an automorphism `φ : MulAut G` mapping a
finite-index normal subgroup `N` into itself. -/
def QuotientGroup.quotientAutOfMapLe {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (φ : MulAut G) (hφ : N.map φ.toMonoidHom ≤ N) :
    MulAut (G ⧸ N) :=
  QuotientGroup.congr N N φ (Subgroup.map_eq_self_of_map_le_of_finiteIndex N φ hφ)

/-- Definitional unfolding of `QuotientGroup.quotientAutOfMapLe`. -/
theorem QuotientGroup.quotientAutOfMapLe_def {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (φ : MulAut G) (hφ : N.map φ.toMonoidHom ≤ N) :
    QuotientGroup.quotientAutOfMapLe N φ hφ =
      QuotientGroup.congr N N φ (Subgroup.map_eq_self_of_map_le_of_finiteIndex N φ hφ) := by
  rfl

/-- Evaluation of `QuotientGroup.quotientAutOfMapLe` on quotient cosets. -/
@[simp]
theorem QuotientGroup.quotientAutOfMapLe_mk {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [N.FiniteIndex] (φ : MulAut G) (hφ : N.map φ.toMonoidHom ≤ N) (x : G) :
    QuotientGroup.quotientAutOfMapLe N φ hφ (x : G ⧸ N) = (φ x : G ⧸ N) := by
  rfl

/-- Evaluation of the inverse of `QuotientGroup.quotientAutOfMapLe` on quotient cosets. -/
theorem QuotientGroup.quotientAutOfMapLe_symm_mk {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] (φ : MulAut G) (hφ : N.map φ.toMonoidHom ≤ N) (x : G) :
    (QuotientGroup.quotientAutOfMapLe N φ hφ).symm (x : G ⧸ N) = (φ.symm x : G ⧸ N) := by
  rfl

/-- Iterates of `QuotientGroup.quotientAutOfMapLe` commute with quotient projection. -/
theorem QuotientGroup.quotientAutOfMapLe_pow_mk {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] (φ : MulAut G) (hφ : N.map φ.toMonoidHom ≤ N) (k : ℕ) (x : G) :
    (QuotientGroup.quotientAutOfMapLe N φ hφ ^ k) (x : G ⧸ N) = ((φ ^ k) x : G ⧸ N) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply, ih, QuotientGroup.quotientAutOfMapLe_mk, pow_succ',
      MulAut.mul_apply]

/-- If `φ ^ k = 1`, then `QuotientGroup.quotientAutOfMapLe N φ hφ ^ k = 1`. -/
theorem QuotientGroup.quotientAutOfMapLe_pow_eq_one {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [N.FiniteIndex] (φ : MulAut G) (hφ : N.map φ.toMonoidHom ≤ N) {k : ℕ}
    (hk : φ ^ k = 1) :
    QuotientGroup.quotientAutOfMapLe N φ hφ ^ k = 1 := by
  ext q
  rcases QuotientGroup.mk_surjective q with ⟨x, rfl⟩
  rw [QuotientGroup.quotientAutOfMapLe_pow_mk, hk, MulAut.one_apply, MulAut.one_apply]

end FiniteIndexInvariantQuotient

/-! ### 4. Eight-Cube `2`-Engel Commutator Identity and Hughes Witnesses -/

namespace Group

private lemma commute_conj_sq_of_four_cubes {G : Type*} [Group G] {u a b : G}
    (hu : u ^ 3 = 1) (hau : (a * u) ^ 3 = 1) (habu : (a * b * u) ^ 3 = 1)
    (habinv : (a * b⁻¹ * u) ^ 3 = 1) :
    Commute (u ^ 2 * b * (u ^ 2)⁻¹) (a * b * a⁻¹) := by
  let α : G → G := fun x ↦ u * x * u⁻¹
  have hα2 : ∀ x : G, α (α x) = u ^ 2 * x * (u ^ 2)⁻¹ := fun x ↦ by simp only [α, sq]; group
  have hcube : ∀ x : G, (x * u) ^ 3 = 1 → x * α x * α (α x) = 1 := fun x hx ↦ by
    have h1 : x * α x * α (α x) * u ^ 3 = (x * u) ^ 3 := by simp only [α, pow_three]; group
    rw [← h1, hu, mul_one] at hx; exact hx
  have ha_eq : α (α a) = (α a)⁻¹ * a⁻¹ := calc
    α (α a) = (a * α a)⁻¹ * (a * α a * α (α a)) := by group
    _ = (α a)⁻¹ * a⁻¹ := by rw [hcube a hau, mul_one, mul_inv_rev]
  have hab_conj : α a * α b * (α a)⁻¹ = b⁻¹ * a⁻¹ * (α (α b))⁻¹ * a := by
    have h3 := hcube (a * b) habu
    have hmul : α (a * b) = α a * α b := by simp only [α]; group
    have hmul2 : α (α a * α b) = α (α a) * α (α b) := by simp only [α]; group
    rw [hmul, hmul2, ha_eq] at h3
    calc α a * α b * (α a)⁻¹
        = (a * b)⁻¹ * (a * b * (α a * α b) * ((α a)⁻¹ * a⁻¹ * α (α b))) *
            (α (α b))⁻¹ * a := by group
      _ = b⁻¹ * a⁻¹ * (α (α b))⁻¹ * a := by rw [h3, mul_one, mul_inv_rev]
  have habinv_conj : α a * (α b)⁻¹ * (α a)⁻¹ = b * a⁻¹ * α (α b) * a := by
    have h3 := hcube (a * b⁻¹) habinv
    have hmul : α (a * b⁻¹) = α a * (α b)⁻¹ := by simp only [α]; group
    have hmul2 : α (α a * (α b)⁻¹) = α (α a) * (α (α b))⁻¹ := by simp only [α]; group
    rw [hmul, hmul2, ha_eq] at h3
    calc α a * (α b)⁻¹ * (α a)⁻¹
        = (a * b⁻¹)⁻¹ * (a * b⁻¹ * (α a * (α b)⁻¹) * ((α a)⁻¹ * a⁻¹ * (α (α b))⁻¹)) *
            α (α b) * a := by group
      _ = b * a⁻¹ * α (α b) * a := by rw [h3, mul_one, mul_inv_rev, inv_inv]
  have hprod : (b⁻¹ * a⁻¹ * (α (α b))⁻¹ * a) * (b * a⁻¹ * α (α b) * a) = 1 := by
    rw [← hab_conj, ← habinv_conj]; group
  have hcomm_b : b * (a⁻¹ * α (α b) * a) = (a⁻¹ * α (α b) * a) * b := calc
    b * (a⁻¹ * α (α b) * a) = b * (a⁻¹ * α (α b) * a) *
        ((b⁻¹ * a⁻¹ * (α (α b))⁻¹ * a) * (b * a⁻¹ * α (α b) * a))⁻¹ := by
      rw [hprod, inv_one, mul_one]
    _ = a⁻¹ * α (α b) * a * b := by simp only [mul_inv_rev, inv_inv]; group
  have hcomm_conj : α (α b) * (a * b * a⁻¹) = (a * b * a⁻¹) * α (α b) := calc
    α (α b) * (a * b * a⁻¹) = a * ((a⁻¹ * α (α b) * a) * b) * a⁻¹ := by group
    _ = a * (b * (a⁻¹ * α (α b) * a)) * a⁻¹ := by rw [← hcomm_b]
    _ = (a * b * a⁻¹) * α (α b) := by group
  rw [← hα2 b]; exact hcomm_conj

private lemma inv_cube_eq_one_conj {G : Type*} [Group G] {u x : G}
    (hx : (x⁻¹ * u) ^ 3 = 1) : (x * u⁻¹) ^ 3 = 1 := by
  have hinv : (u⁻¹ * x) ^ 3 = 1 := by
    have h1 : (u⁻¹ * x) ^ 3 = ((x⁻¹ * u) ^ 3)⁻¹ := by simp only [pow_three]; group
    rw [h1, hx, inv_one]
  have hconj : (x * u⁻¹) ^ 3 = u * (u⁻¹ * x) ^ 3 * u⁻¹ := by simp only [pow_three]; group
  rw [hconj, hinv, mul_one, mul_inv_cancel]

/-- **Eight-cube `2`-Engel identity**: if `u ^ 3 = 1` and `(w * u) ^ 3 = 1` for the eight words
`w ∈ {1, b, a, a⁻¹, a * b⁻¹, b * a⁻¹, a * b, b⁻¹ * a⁻¹}`, then `⁅⁅a, b⁆, b⁆ = 1`. -/
theorem commutatorElement_commutatorElement_eq_one_of_eight_cubes {G : Type*} [Group G] {u a b : G}
    (hu : u ^ 3 = 1) (hbu : (b * u) ^ 3 = 1) (hau : (a * u) ^ 3 = 1)
    (hainv : (a⁻¹ * u) ^ 3 = 1) (habinv : (a * b⁻¹ * u) ^ 3 = 1)
    (hbainv : (b * a⁻¹ * u) ^ 3 = 1) (habu : (a * b * u) ^ 3 = 1)
    (hbainvu : (b⁻¹ * a⁻¹ * u) ^ 3 = 1) :
    ⁅⁅a, b⁆, b⁆ = 1 := by
  have hc1 : Commute (u ^ 2 * b * (u ^ 2)⁻¹) (a * b * a⁻¹) :=
    commute_conj_sq_of_four_cubes hu hau habu habinv
  have huinv : (u⁻¹) ^ 3 = 1 := by rw [inv_pow, hu, inv_one]
  have hc2_raw : Commute ((u⁻¹) ^ 2 * b * ((u⁻¹) ^ 2)⁻¹) (a * b * a⁻¹) :=
    commute_conj_sq_of_four_cubes huinv (inv_cube_eq_one_conj hainv)
      (inv_cube_eq_one_conj (by simpa [mul_inv_rev, mul_assoc] using hbainvu))
      (inv_cube_eq_one_conj (by simpa [mul_inv_rev, mul_assoc] using hbainv))
  have huinv_sq : (u⁻¹) ^ 2 = u := calc
    (u⁻¹) ^ 2 = (u⁻¹) ^ 2 * u ^ 3 := by rw [hu, mul_one]
    _ = u := by simp only [sq, pow_three]; group
  have hc2 : Commute (u * b * u⁻¹) (a * b * a⁻¹) := by rwa [huinv_sq] at hc2_raw
  have hb_eq : b = (u ^ 2 * b * (u ^ 2)⁻¹)⁻¹ * (u * b * u⁻¹)⁻¹ := by
    have hprod : b * (u * b * u⁻¹) * (u ^ 2 * b * (u ^ 2)⁻¹) = (b * u) ^ 3 * (u ^ 3)⁻¹ := by
      simp only [sq, pow_three]; group
    rw [hbu, hu, inv_one, mul_one] at hprod
    calc b = (b * (u * b * u⁻¹) * (u ^ 2 * b * (u ^ 2)⁻¹))⁻¹ * b := by
          rw [hprod, inv_one, one_mul]
      _ = (u ^ 2 * b * (u ^ 2)⁻¹)⁻¹ * (u * b * u⁻¹)⁻¹ := by
          simp only [mul_inv_rev, inv_inv]; group
  have hcomm : Commute b (a * b * a⁻¹) := by
    conv_lhs => rw [hb_eq]
    exact hc1.inv_left.mul_left hc2.inv_left
  refine commutatorElement_eq_one_iff_commute.mpr ?_
  rw [commutatorElement_def, Commute, SemiconjBy]
  calc (a * b * a⁻¹ * b⁻¹) * b = a * b * a⁻¹ := by group
    _ = b * (a * b * a⁻¹) * b⁻¹ := by rw [hcomm.eq]; group
    _ = b * (a * b * a⁻¹ * b⁻¹) := by group

/-- Left-normed Engel form of `Group.commutatorElement_commutatorElement_eq_one_of_eight_cubes`:
under the same eight cube hypotheses, `engelCommutator a b 2 = 1`. -/
theorem engelCommutator_two_eq_one_of_eight_cubes {G : Type*} [Group G] {u a b : G}
    (hu : u ^ 3 = 1) (hbu : (b * u) ^ 3 = 1) (hau : (a * u) ^ 3 = 1)
    (hainv : (a⁻¹ * u) ^ 3 = 1) (habinv : (a * b⁻¹ * u) ^ 3 = 1)
    (hbainv : (b * a⁻¹ * u) ^ 3 = 1) (habu : (a * b * u) ^ 3 = 1)
    (hbainvu : (b⁻¹ * a⁻¹ * u) ^ 3 = 1) :
    engelCommutator a b 2 = 1 := by
  rw [engelCommutator_succ, engelCommutator_succ, engelCommutator_zero]
  exact commutatorElement_commutatorElement_eq_one_of_eight_cubes
    hu hbu hau hainv habinv hbainv habu hbainvu

/-- Twisted eight-element `2`-Engel identity: if `φ ^ 3 = 1` and `x, b*x, a*x, a⁻¹*x, a*b⁻¹*x,
b*a⁻¹*x, a*b*x, b⁻¹*a⁻¹*x` all lie in `Group.twistedSolutionSet G φ.toMonoidHom 3`, then
`⁅⁅a, b⁆, b⁆ = 1`. -/
theorem commutatorElement_commutatorElement_eq_one_of_twisted_eight {G : Type*} [Group G]
    {φ : MulAut G} (hφ : φ ^ 3 = 1) {x a b : G}
    (hx : x ∈ twistedSolutionSet G φ.toMonoidHom 3)
    (hbx : b * x ∈ twistedSolutionSet G φ.toMonoidHom 3)
    (hax : a * x ∈ twistedSolutionSet G φ.toMonoidHom 3)
    (hainvx : a⁻¹ * x ∈ twistedSolutionSet G φ.toMonoidHom 3)
    (habinvx : a * b⁻¹ * x ∈ twistedSolutionSet G φ.toMonoidHom 3)
    (hbainvx : b * a⁻¹ * x ∈ twistedSolutionSet G φ.toMonoidHom 3)
    (habx : a * b * x ∈ twistedSolutionSet G φ.toMonoidHom 3)
    (hbainvx' : b⁻¹ * a⁻¹ * x ∈ twistedSolutionSet G φ.toMonoidHom 3) :
    ⁅⁅a, b⁆, b⁆ = 1 := by
  let q₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  have hq₁ : q₁ ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    change (3 : ℕ) • (1 : ZMod 3) = 0
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
  let inl' : G →* G ⋊[zmodAutAction φ hφ] Multiplicative (ZMod 3) := SemidirectProduct.inl
  let u : G ⋊[zmodAutAction φ hφ] Multiplicative (ZMod 3) := ⟨x, q₁⟩
  have hcube : ∀ {y : G}, y ∈ twistedSolutionSet G φ.toMonoidHom 3 →
      (⟨y, q₁⟩ : G ⋊[zmodAutAction φ hφ] Multiplicative (ZMod 3)) ^ 3 = 1 := fun hy ↦ by
    rw [SemidirectProduct.pow_eq, zmodAutAction_ofAdd_one, hq₁, mem_twistedSolutionSet_iff.mp hy]
    exact SemidirectProduct.ext rfl rfl
  have hmul : ∀ y : G, inl' y * u = ⟨y * x, q₁⟩ := fun y ↦ SemidirectProduct.ext
    (by rw [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      map_one, MulAut.one_apply])
    (by rw [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul])
  apply SemidirectProduct.inl_injective (φ := zmodAutAction φ hφ)
  rw [map_commutatorElement, map_commutatorElement, map_one]
  exact commutatorElement_commutatorElement_eq_one_of_eight_cubes
    (u := u) (a := inl' a) (b := inl' b) (hcube hx) (by rw [hmul]; exact hcube hbx)
    (by rw [hmul]; exact hcube hax) (by rw [← inl'.map_inv, hmul]; exact hcube hainvx)
    (by rw [← inl'.map_inv, ← inl'.map_mul, hmul]; exact hcube habinvx)
    (by rw [← inl'.map_inv, ← inl'.map_mul, hmul]; exact hcube hbainvx)
    (by rw [← inl'.map_mul, hmul]; exact hcube habx)
    (by rw [← inl'.map_inv, ← inl'.map_inv, ← inl'.map_mul, hmul]; exact hcube hbainvx')

/-- If `φ ^ 3 = 1` and `Group.twistedSolutionSet G φ.toMonoidHom 3 = Set.univ`, then `G` is
bounded `2`-Engel. -/
theorem isBoundedEngel_two_of_twistedSolutionSet_three_eq_univ {G : Type*} [Group G]
    {φ : MulAut G} (hφ : φ ^ 3 = 1) (huniv : twistedSolutionSet G φ.toMonoidHom 3 = Set.univ) :
    IsBoundedEngel 2 G where
  engelCommutator_eq_one a b := by
    rw [engelCommutator_succ, engelCommutator_succ, engelCommutator_zero]
    have hmem : ∀ y : G, y ∈ twistedSolutionSet G φ.toMonoidHom 3 := fun y ↦ by rw [huniv]; trivial
    exact commutatorElement_commutatorElement_eq_one_of_twisted_eight hφ
      (hmem 1) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _) (hmem _)

/-- Positive witness: `Group.hughesSubgroup (DihedralGroup 3) 2 ≠ ⊥`. -/
theorem hughesSubgroup_dihedralGroup_three_two_ne_bot :
    hughesSubgroup (DihedralGroup 3) 2 ≠ ⊥ := by
  intro hbot
  have hmem : DihedralGroup.r (1 : ZMod 3) ∈ hughesSubgroup (DihedralGroup 3) 2 :=
    mem_hughesSubgroup_of_pow_ne_one (by decide)
  rw [hbot, Subgroup.mem_bot] at hmem
  exact absurd hmem (by decide)

/-- Non-triviality witness: `Group.hughesSubgroup (DihedralGroup 3) 2 ≠ ⊤`. -/
theorem hughesSubgroup_dihedralGroup_three_two_ne_top :
    hughesSubgroup (DihedralGroup 3) 2 ≠ ⊤ := by
  let R : Subgroup (DihedralGroup 3) :=
    { carrier := {x : DihedralGroup 3 | ∃ i : ZMod 3, x = DihedralGroup.r i}
      mul_mem' := by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact ⟨i + j, rfl⟩
      one_mem' := ⟨0, rfl⟩
      inv_mem' := by rintro _ ⟨i, rfl⟩; exact ⟨-i, rfl⟩ }
  have hle : hughesSubgroup (DihedralGroup 3) 2 ≤ R := by
    rw [hughesSubgroup_def, Subgroup.closure_le]
    rintro (i | i) hi
    · exact ⟨i, rfl⟩
    · exact False.elim (hi (by rw [sq, DihedralGroup.sr_mul_self]))
  intro htop
  obtain ⟨_, hi⟩ := hle (htop ▸ Subgroup.mem_top (DihedralGroup.sr (0 : ZMod 3)))
  cases hi

end Group
