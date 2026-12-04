module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import TauCeti.Combinatorics.PermutationTriple.BranchPoints
public import TauCeti.Combinatorics.PermutationTriple.Regular
public import TauCeti.GroupTheory.TriangleGroup.Signatures

import TauCeti.Algebra.Order.Field.HurwitzTriangle
import TauCeti.Combinatorics.PermutationTriple.Examples

/-!
# Uniform Ramification, Hurwitz's `84(g - 1)` Bound, and Galois Closures

For a permutation triple `t` of degree `n` with order triple `(a, b, c) = t.orderTriple`, the
orbifold lower bound `n * χᵒʳᵇ(a, b, c) ≤ χ(t)` becomes an exact rational identity whenever every
branch permutation has cycles of uniform length — as holds automatically for every regular triple —
locking the genus of `t` to its geometry type and yielding Hurwitz's sharp `84(g - 1)` bound in
genus `g ≥ 2`. Pushing an arbitrary triple `t` forward along the left regular permutation
representation of its monodromy group constructs the Galois closure `t.galoisClosure e`, a regular
cover with the same order triple and geometry type as `t`.

## Main declarations

* `TauCeti.PermutationTriple.IsUniformlyRamified`: uniform ramification predicate
  (`orbitCount * orderOf = n` at `0`, `1`, `∞`), invariant under relabeling, transport,
  isomorphism, and branch-point permutations.
* `TauCeti.PermutationTriple.leftRegMonodromyHom`, `TauCeti.PermutationTriple.galoisClosure`,
  `TauCeti.PermutationTriple.galoisProj`: left regular monodromy representation, Galois closure, and
  sheet evaluation projection.
* `TauCeti.PermutationTriple.IsRegular.minimalPeriod_eq_orderOf`,
  `TauCeti.PermutationTriple.IsRegular.parts_partition_eq_replicate`,
  `TauCeti.PermutationTriple.IsRegular.isUniformlyRamified`,
  `TauCeti.PermutationTriple.IsUniformlyRamified.eulerChar_eq_mul_orbifoldEulerChar`: uniform cycle
  lengths in regular covers and the exact rational orbifold Euler characteristic identity.
* `TauCeti.PermutationTriple.geometryType_eq_spherical_iff_genus_eq_zero`,
  `TauCeti.PermutationTriple.geometryType_eq_euclidean_iff_genus_eq_one`,
  `TauCeti.PermutationTriple.geometryType_eq_hyperbolic_iff_two_le_genus`: genus–geometry
  trichotomy for connected uniformly ramified and regular covers.
* `TauCeti.PermutationTriple.degree_le_84_mul_genus_sub_one`,
  `TauCeti.PermutationTriple.degree_eq_84_mul_genus_sub_one_iff`,
  `TauCeti.PermutationTriple.IsRegular.card_automorphismGroup_le_84_mul_genus_sub_one`: Hurwitz's
  `84(g - 1)` degree, monodromy, and automorphism bounds and `{2, 3, 7}` equality characterization.
* `TauCeti.PermutationTriple.isRegular_galoisClosure`,
  `TauCeti.PermutationTriple.monodromyGroupGaloisClosureMulEquiv`,
  `TauCeti.PermutationTriple.automorphismGroupGaloisClosureMulEquiv`,
  `TauCeti.PermutationTriple.orderTriple_galoisClosure`,
  `TauCeti.PermutationTriple.geometryType_galoisClosure`,
  `TauCeti.PermutationTriple.ncard_preimage_galoisProj`,
  `TauCeti.PermutationTriple.genus_le_genus_galoisClosure`,
  `TauCeti.PermutationTriple.ofBijective_galoisProj_smul_galoisClosure`: universal regularity,
  group isomorphisms, order/geometry preservation, intermediate projection, and idempotence.
* `TauCeti.PermutationTriple.tetrahedralTriple`: degree-`4` alternating triple of genus `0` and
  Euclidean signature `(3, 3, 3)` whose degree-`12` Galois closure has genus `1`.
-/

open Equiv Equiv.Perm Function MulAction

public section

namespace TauCeti

namespace PermutationTriple

/-! ### Uniformly ramified permutation triples -/

section UniformRamification

variable {m n : ℕ}

/-- A permutation triple `t` of degree `n` is *uniformly ramified* if at each branch point `0`,
`1`, and `∞`, the product of its cycle count and its component order equals `n`. -/
def IsUniformlyRamified (t : PermutationTriple n) : Prop :=
  orbitCount t.σ0 * orderOf t.σ0 = n ∧
    orbitCount t.σ1 * orderOf t.σ1 = n ∧
    orbitCount t.σinf * orderOf t.σinf = n

/-- Defining equation for `TauCeti.PermutationTriple.IsUniformlyRamified`. -/
theorem isUniformlyRamified_def (t : PermutationTriple n) :
    t.IsUniformlyRamified = (orbitCount t.σ0 * orderOf t.σ0 = n ∧
      orbitCount t.σ1 * orderOf t.σ1 = n ∧ orbitCount t.σinf * orderOf t.σinf = n) := (rfl)

/-- Characterization of `IsUniformlyRamified` via `orbitCount * orderOf = n` at all three
branch points. -/
@[simp, grind =]
theorem isUniformlyRamified_iff (t : PermutationTriple n) :
    t.IsUniformlyRamified ↔ orbitCount t.σ0 * orderOf t.σ0 = n ∧
      orbitCount t.σ1 * orderOf t.σ1 = n ∧ orbitCount t.σinf * orderOf t.σinf = n := Iff.rfl

/-- At `0`, a uniformly ramified degree-`n` triple satisfies
`orbitCount t.σ0 * orderOf t.σ0 = n`. -/
theorem IsUniformlyRamified.orbitCount_σ0_mul_orderOf {t : PermutationTriple n}
    (hu : t.IsUniformlyRamified) : orbitCount t.σ0 * orderOf t.σ0 = n := hu.1

/-- At `1`, a uniformly ramified degree-`n` triple satisfies
`orbitCount t.σ1 * orderOf t.σ1 = n`. -/
theorem IsUniformlyRamified.orbitCount_σ1_mul_orderOf {t : PermutationTriple n}
    (hu : t.IsUniformlyRamified) : orbitCount t.σ1 * orderOf t.σ1 = n := hu.2.1

/-- At `∞`, a uniformly ramified degree-`n` triple satisfies
`orbitCount t.σinf * orderOf t.σinf = n`. -/
theorem IsUniformlyRamified.orbitCount_σinf_mul_orderOf {t : PermutationTriple n}
    (hu : t.IsUniformlyRamified) : orbitCount t.σinf * orderOf t.σinf = n := hu.2.2

/-- Uniform ramification read off `cycleCounts` and `orderTriple`. -/
theorem isUniformlyRamified_iff_cycleCounts_orderTriple (t : PermutationTriple n) :
    t.IsUniformlyRamified ↔ t.cycleCounts.1 * t.orderTriple.1 = n ∧
      t.cycleCounts.2.1 * t.orderTriple.2.1 = n ∧ t.cycleCounts.2.2 * t.orderTriple.2.2 = n := by
  simp

/-- Uniform ramification expressed across the three indexed branch components. -/
theorem isUniformlyRamified_iff_forall_component (t : PermutationTriple n) :
    t.IsUniformlyRamified ↔
      ∀ i : Fin 3, orbitCount (t.component i) * orderOf (t.component i) = n := by
  rw [isUniformlyRamified_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp

/-- The trivial `n`-sheeted cover is uniformly ramified in every degree `n`. -/
theorem isUniformlyRamified_one (n : ℕ) : (1 : PermutationTriple n).IsUniformlyRamified := by simp

/-- Uniform ramification is invariant under sheet relabeling. -/
theorem isUniformlyRamified_smul_iff (τ : Perm (Fin n)) (t : PermutationTriple n) :
    (τ • t).IsUniformlyRamified ↔ t.IsUniformlyRamified := by
  rw [isUniformlyRamified_iff_cycleCounts_orderTriple,
    isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_smul, orderTriple_smul]

/-- Uniform ramification is invariant under sheet transport along `e : Fin n ≃ Fin m`. -/
theorem isUniformlyRamified_transport_iff (e : Fin n ≃ Fin m) (t : PermutationTriple n) :
    (transport e t).IsUniformlyRamified ↔ t.IsUniformlyRamified := by
  obtain rfl : n = m := by simpa using Fintype.card_congr e
  rw [isUniformlyRamified_iff_cycleCounts_orderTriple,
    isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_transport, orderTriple_transport]

/-- Isomorphic permutation triples are uniformly ramified together. -/
theorem isUniformlyRamified_iff_of_equivalent {t t' : PermutationTriple n} (h : Equivalent t t') :
    t.IsUniformlyRamified ↔ t'.IsUniformlyRamified := by
  obtain ⟨τ, rfl⟩ := equivalent_iff_exists_smul_eq.mp h
  exact (isUniformlyRamified_smul_iff τ t).symm

/-- Branch-point braiding `swap01` preserves uniform ramification. -/
theorem isUniformlyRamified_swap01_iff (t : PermutationTriple n) :
    (swap01 t).IsUniformlyRamified ↔ t.IsUniformlyRamified := by
  simp only [isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_swap01,
    orderTriple_swap01]; tauto

/-- Branch-point braiding `swap1Inf` preserves uniform ramification. -/
theorem isUniformlyRamified_swap1Inf_iff (t : PermutationTriple n) :
    (swap1Inf t).IsUniformlyRamified ↔ t.IsUniformlyRamified := by
  simp only [isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_swap1Inf,
    orderTriple_swap1Inf]; tauto

/-- Branch-point braiding `swap0Inf` preserves uniform ramification. -/
theorem isUniformlyRamified_swap0Inf_iff (t : PermutationTriple n) :
    (swap0Inf t).IsUniformlyRamified ↔ t.IsUniformlyRamified := by
  simp only [isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_swap0Inf,
    orderTriple_swap0Inf]; tauto

/-- Cyclic branch-point rotation `rot` preserves uniform ramification. -/
theorem isUniformlyRamified_rot_iff (t : PermutationTriple n) :
    (rot t).IsUniformlyRamified ↔ t.IsUniformlyRamified := by
  simp only [isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_rot,
    orderTriple_rot]; tauto

/-- Inverse cyclic branch-point rotation `rotInv` preserves uniform ramification. -/
theorem isUniformlyRamified_rotInv_iff (t : PermutationTriple n) :
    (rotInv t).IsUniformlyRamified ↔ t.IsUniformlyRamified := by
  simp only [isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_rotInv,
    orderTriple_rotInv]; tauto

/-- Any permutation of the three branch points preserves uniform ramification. -/
theorem isUniformlyRamified_reindexBranchPoints_iff (t : PermutationTriple n) (ρ : Perm (Fin 3)) :
    (t.reindexBranchPoints ρ).IsUniformlyRamified ↔ t.IsUniformlyRamified := by
  rw [isUniformlyRamified_iff_forall_component, isUniformlyRamified_iff_forall_component]
  have hconj (i : Fin 3) :
      orbitCount ((t.reindexBranchPoints ρ).component i) *
          orderOf ((t.reindexBranchPoints ρ).component i) =
        orbitCount (t.component (ρ i)) * orderOf (t.component (ρ i)) := by
    obtain ⟨c, hc⟩ := isConj_iff.mp (t.isConj_component_reindexBranchPoints ρ i)
    have hc' : (t.reindexBranchPoints ρ).component i = c⁻¹ * t.component (ρ i) * c⁻¹⁻¹ := by
      rw [inv_inv, ← hc]; group
    rw [hc', orbitCount_conj, ← lcm_parts_partition, ← lcm_parts_partition, parts_partition_conj]
  simp_rw [hconj]
  exact ⟨fun h i ↦ by simpa using h (ρ.symm i), fun h i ↦ h (ρ i)⟩

end UniformRamification

/-! ### The Galois closure and Galois evaluation projection -/

section GaloisClosureDefs

variable {m n : ℕ} (t : PermutationTriple n) (e : t.monodromyGroup ≃ Fin m)

/-- The left regular permutation representation of `t.monodromyGroup`, transported to `Fin m`
along a numbering `e : t.monodromyGroup ≃ Fin m`. -/
def leftRegMonodromyHom : t.monodromyGroup →* Perm (Fin m) :=
  e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom t.monodromyGroup t.monodromyGroup)

/-- Defining formula for `TauCeti.PermutationTriple.leftRegMonodromyHom`. -/
theorem leftRegMonodromyHom_def : t.leftRegMonodromyHom e =
    e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom t.monodromyGroup t.monodromyGroup) := (rfl)

/-- Pointwise evaluation of `t.leftRegMonodromyHom e g` on a sheet `i : Fin m`. -/
theorem leftRegMonodromyHom_apply (g : t.monodromyGroup) (i : Fin m) :
    t.leftRegMonodromyHom e g i = e (g * e.symm i) := by simp [leftRegMonodromyHom_def]

/-- Pulling back `t.leftRegMonodromyHom e g i` along `e.symm` gives left multiplication by `g`. -/
@[simp, grind =] theorem symm_leftRegMonodromyHom_apply (g : t.monodromyGroup) (i : Fin m) :
    e.symm (t.leftRegMonodromyHom e g i) = g * e.symm i := by simp [leftRegMonodromyHom_def]

/-- Evaluating `t.leftRegMonodromyHom e g` at `e h` yields `e (g * h)`. -/
@[simp, grind =] theorem leftRegMonodromyHom_apply_equiv (g h : t.monodromyGroup) :
    t.leftRegMonodromyHom e g (e h) = e (g * h) := by simp [leftRegMonodromyHom_def]

/-- The left regular permutation representation of `t.monodromyGroup` is injective. -/
theorem leftRegMonodromyHom_injective : Function.Injective (t.leftRegMonodromyHom e) :=
  fun _ _ hgh ↦ by simpa using congrArg (fun σ : Perm (Fin m) ↦ e.symm (σ (e 1))) hgh

/-- The left regular representation preserves element orders. -/
@[simp] theorem orderOf_leftRegMonodromyHom (g : t.monodromyGroup) :
    orderOf (t.leftRegMonodromyHom e g) = orderOf (g : Perm (Fin n)) := by
  rw [orderOf_injective (t.leftRegMonodromyHom e) (t.leftRegMonodromyHom_injective e) g,
    Subgroup.orderOf_coe]

/-- The *Galois closure* (or *Cayley regular cover*) of a permutation triple `t` with respect to a
numbering `e : t.monodromyGroup ≃ Fin m` of its monodromy group. -/
def galoisClosure : PermutationTriple m := t.mapMonodromy (t.leftRegMonodromyHom e)

/-- Defining formula for `TauCeti.PermutationTriple.galoisClosure`. -/
theorem galoisClosure_def : t.galoisClosure e = t.mapMonodromy (t.leftRegMonodromyHom e) := (rfl)

/-- The `0`-component of `t.galoisClosure e` is the left regular action of `t.σ0`. -/
@[simp, grind =] theorem galoisClosure_σ0 :
    (t.galoisClosure e).σ0 = t.leftRegMonodromyHom e ⟨t.σ0, t.σ0_mem_monodromyGroup⟩ :=
  t.mapMonodromy_σ0 _

/-- The `1`-component of `t.galoisClosure e` is the left regular action of `t.σ1`. -/
@[simp, grind =] theorem galoisClosure_σ1 :
    (t.galoisClosure e).σ1 = t.leftRegMonodromyHom e ⟨t.σ1, t.σ1_mem_monodromyGroup⟩ :=
  t.mapMonodromy_σ1 _

/-- The `∞`-component of `t.galoisClosure e` is the left regular action of `t.σinf`. -/
@[simp, grind =] theorem galoisClosure_σinf :
    (t.galoisClosure e).σinf = t.leftRegMonodromyHom e ⟨t.σinf, t.σinf_mem_monodromyGroup⟩ :=
  t.mapMonodromy_σinf _

/-- The *Galois evaluation projection* `Fin m → Fin n` associated to `e : t.monodromyGroup ≃ Fin m`
and a base sheet `x₀ : Fin n`, sending `i` to `(e.symm i : Perm (Fin n)) x₀`. -/
def galoisProj (x₀ : Fin n) : Fin m → Fin n := fun i ↦ (e.symm i : Perm (Fin n)) x₀

/-- Defining formula for `TauCeti.PermutationTriple.galoisProj`. -/
theorem galoisProj_def (x₀ : Fin n) :
    t.galoisProj e x₀ = fun i ↦ (e.symm i : Perm (Fin n)) x₀ := (rfl)

/-- Pointwise evaluation of `t.galoisProj e x₀` on a sheet `i : Fin m`. -/
@[simp, grind =] theorem galoisProj_apply (x₀ : Fin n) (i : Fin m) :
    t.galoisProj e x₀ i = (e.symm i : Perm (Fin n)) x₀ := (rfl)

end GaloisClosureDefs

/-! ### Uniform ramification, orbifold identity, and Hurwitz's `84(g - 1)` bound -/

section RegularAndHurwitz

variable {n : ℕ} {t : PermutationTriple n}

/-- In a regular triple `t`, every `g ∈ t.monodromyGroup` acts with uniform minimal period
`orderOf g` at every sheet `x`. -/
theorem IsRegular.minimalPeriod_eq_orderOf (ht : t.IsRegular)
    {g : Perm (Fin n)} (hg : g ∈ t.monodromyGroup) (x : Fin n) :
    Function.minimalPeriod g x = orderOf g := by
  have hdvd : Function.minimalPeriod g x ∣ orderOf g :=
    Function.IsPeriodicPt.minimalPeriod_dvd <| by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one,
        Perm.one_apply]
  have hdvd' : orderOf g ∣ Function.minimalPeriod g x := by
    let _ : IsCancelSMul t.monodromyGroup (Fin n) := ht.isCancelSMul
    set d := Function.minimalPeriod g x
    have hfix : (g ^ d) x = x := by rw [Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod g x
    have hsmul : (⟨g ^ d, pow_mem hg d⟩ : t.monodromyGroup) • x = (1 : t.monodromyGroup) • x := by
      simpa [Subgroup.smul_def, Perm.smul_def] using hfix
    exact orderOf_dvd_of_pow_eq_one (congrArg Subtype.val (IsCancelSMul.right_cancel _ _ x hsmul))
  exact Nat.dvd_antisymm hdvd hdvd'

/-- In a regular triple `t`, the full cycle partition of every `g ∈ t.monodromyGroup` consists of
`orbitCount g` parts equal to `orderOf g`. -/
theorem IsRegular.parts_partition_eq_replicate (ht : t.IsRegular)
    {g : Perm (Fin n)} (hg : g ∈ t.monodromyGroup) :
    g.partition.parts = Multiset.replicate (orbitCount g) (orderOf g) := by
  classical
  let Q := Quotient (SameCycle.setoid g)
  let _ : Fintype Q := Fintype.ofFinite Q
  rw [← g.fullCycleType_def,
    g.fullCycleType_eq_map_univ (Equiv.refl Q) (f := fun _ ↦ orderOf g)
      (fun x ↦ (ht.minimalPeriod_eq_orderOf hg x).symm),
    Multiset.map_const', Finset.card_val, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← orbitCount_def]

/-- In a regular triple `t`, every `g ∈ t.monodromyGroup` obeys `orbitCount g * orderOf g = n`. -/
theorem IsRegular.orbitCount_mul_orderOf (ht : t.IsRegular)
    {g : Perm (Fin n)} (hg : g ∈ t.monodromyGroup) : orbitCount g * orderOf g = n := by
  have hsum := congrArg Multiset.sum (ht.parts_partition_eq_replicate hg)
  rw [g.partition.parts_sum, Fintype.card_fin, Multiset.sum_replicate, smul_eq_mul] at hsum
  exact hsum.symm

/-- Every regular permutation triple is uniformly ramified. -/
theorem IsRegular.isUniformlyRamified (ht : t.IsRegular) : t.IsUniformlyRamified :=
  ⟨ht.orbitCount_mul_orderOf t.σ0_mem_monodromyGroup,
    ht.orbitCount_mul_orderOf t.σ1_mem_monodromyGroup,
    ht.orbitCount_mul_orderOf t.σinf_mem_monodromyGroup⟩

/-- **Exact orbifold Euler characteristic identity.** For any uniformly ramified triple `t` of
degree `n`, `(t.eulerChar : ℚ) = n * orbifoldEulerChar a b c` where `(a, b, c) = t.orderTriple`. -/
theorem IsUniformlyRamified.eulerChar_eq_mul_orbifoldEulerChar (hu : t.IsUniformlyRamified) :
    (t.eulerChar : ℚ) =
      (n : ℚ) * orbifoldEulerChar t.orderTriple.1 t.orderTriple.2.1 t.orderTriple.2.2 := by
  have key {σ : Perm (Fin n)} (h : orbitCount σ * orderOf σ = n) :
      (orbitCount σ : ℚ) = (n : ℚ) * (orderOf σ : ℚ)⁻¹ := by
    have hpos : (orderOf σ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos σ).ne'
    exact (eq_div_of_mul_eq hpos (by exact_mod_cast h)).trans (div_eq_mul_inv _ _)
  rw [eulerChar_def, orbifoldEulerChar_def, orderTriple_σ0, orderTriple_σ1, orderTriple_σinf]
  push_cast
  rw [key hu.1, key hu.2.1, key hu.2.2]
  ring

/-- For a regular triple `t` of degree `n`, `(t.eulerChar : ℚ) = n * orbifoldEulerChar a b c`. -/
theorem IsRegular.eulerChar_eq_mul_orbifoldEulerChar (ht : t.IsRegular) :
    (t.eulerChar : ℚ) =
      (n : ℚ) * orbifoldEulerChar t.orderTriple.1 t.orderTriple.2.1 t.orderTriple.2.2 :=
  ht.isUniformlyRamified.eulerChar_eq_mul_orbifoldEulerChar

/-- A connected uniformly ramified triple is spherical if and only if `t.eulerChar = 2`. -/
theorem geometryType_eq_spherical_iff_eulerChar_eq_two (ht : t.IsConnected)
    (hu : t.IsUniformlyRamified) : t.geometryType = .spherical ↔ t.eulerChar = 2 := by
  have hn : (0 : ℚ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht.ne_zero)
  have hχ := hu.eulerChar_eq_mul_orbifoldEulerChar
  rw [t.geometryType_eq_spherical_iff_orbifoldEulerChar_pos (t.hasExactOrders_iff.mpr rfl)]
  refine ⟨fun hpos ↦ ?_, fun h2 ↦ (mul_pos_iff_of_pos_left hn).mp (by rw [← hχ, h2]; norm_num)⟩
  have hχposZ : 0 < t.eulerChar := by exact_mod_cast hχ.symm ▸ mul_pos hn hpos
  have hle := ht.eulerChar_le_two
  obtain ⟨k, hk⟩ := even_eulerChar t
  omega

/-- A connected uniformly ramified triple is spherical if and only if `t.genus = 0`. -/
theorem geometryType_eq_spherical_iff_genus_eq_zero (ht : t.IsConnected)
    (hu : t.IsUniformlyRamified) : t.geometryType = .spherical ↔ t.genus = 0 := by
  rw [geometryType_eq_spherical_iff_eulerChar_eq_two ht hu]
  have := ht.two_sub_two_mul_genus; omega

/-- For a connected uniformly ramified genus-zero triple, `(n : ℚ) = 2 / χᵒʳᵇ`. -/
theorem natCast_degree_eq_two_div_orbifoldEulerChar_of_genus_eq_zero (ht : t.IsConnected)
    (hu : t.IsUniformlyRamified) (hg : t.genus = 0) :
    (n : ℚ) = 2 / orbifoldEulerChar t.orderTriple.1 t.orderTriple.2.1 t.orderTriple.2.2 := by
  have h2 : t.eulerChar = 2 := by have := ht.two_sub_two_mul_genus; omega
  have hχ := hu.eulerChar_eq_mul_orbifoldEulerChar
  rw [h2] at hχ
  refine eq_div_of_mul_eq (fun h0 ↦ ?_) hχ.symm
  rw [h0, mul_zero] at hχ; norm_num at hχ

/-- A connected uniformly ramified triple is Euclidean if and only if `t.eulerChar = 0`. -/
theorem geometryType_eq_euclidean_iff_eulerChar_eq_zero (ht : t.IsConnected)
    (hu : t.IsUniformlyRamified) : t.geometryType = .euclidean ↔ t.eulerChar = 0 := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne_zero
  have hχ := hu.eulerChar_eq_mul_orbifoldEulerChar
  rw [t.geometryType_eq_euclidean_iff_orbifoldEulerChar_eq_zero (t.hasExactOrders_iff.mpr rfl)]
  refine ⟨fun h0 ↦ by rw [h0, mul_zero] at hχ; exact_mod_cast hχ, fun h0 ↦ ?_⟩
  rw [h0, Int.cast_zero, eq_comm, mul_eq_zero] at hχ
  exact hχ.resolve_left hn

/-- A connected uniformly ramified triple is Euclidean if and only if `t.genus = 1`. -/
theorem geometryType_eq_euclidean_iff_genus_eq_one (ht : t.IsConnected)
    (hu : t.IsUniformlyRamified) : t.geometryType = .euclidean ↔ t.genus = 1 := by
  rw [geometryType_eq_euclidean_iff_eulerChar_eq_zero ht hu]
  have := ht.two_sub_two_mul_genus; omega

/-- A connected uniformly ramified triple is hyperbolic if and only if `t.eulerChar < 0`. -/
theorem geometryType_eq_hyperbolic_iff_eulerChar_neg (ht : t.IsConnected)
    (hu : t.IsUniformlyRamified) : t.geometryType = .hyperbolic ↔ t.eulerChar < 0 := by
  have hn : (0 : ℚ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht.ne_zero)
  have hχ := hu.eulerChar_eq_mul_orbifoldEulerChar
  rw [t.geometryType_eq_hyperbolic_iff_orbifoldEulerChar_neg (t.hasExactOrders_iff.mpr rfl)]
  refine ⟨fun hneg ↦ ?_, fun hneg ↦ neg_of_mul_neg_right (by rw [← hχ]; exact_mod_cast hneg) hn.le⟩
  exact_mod_cast (hχ.symm ▸ mul_neg_of_pos_of_neg hn hneg : (t.eulerChar : ℚ) < 0)

/-- A connected uniformly ramified triple is hyperbolic if and only if `2 ≤ t.genus`. -/
theorem geometryType_eq_hyperbolic_iff_two_le_genus (ht : t.IsConnected)
    (hu : t.IsUniformlyRamified) : t.geometryType = .hyperbolic ↔ 2 ≤ t.genus := by
  rw [geometryType_eq_hyperbolic_iff_eulerChar_neg ht hu]
  have := ht.two_sub_two_mul_genus; omega

/-- A regular triple is spherical if and only if `t.genus = 0`. -/
theorem IsRegular.geometryType_eq_spherical_iff_genus_eq_zero (ht : t.IsRegular) :
    t.geometryType = .spherical ↔ t.genus = 0 :=
  PermutationTriple.geometryType_eq_spherical_iff_genus_eq_zero ht.isConnected
    ht.isUniformlyRamified

/-- A regular triple is spherical if and only if `t.eulerChar = 2`. -/
theorem IsRegular.geometryType_eq_spherical_iff_eulerChar_eq_two (ht : t.IsRegular) :
    t.geometryType = .spherical ↔ t.eulerChar = 2 :=
  PermutationTriple.geometryType_eq_spherical_iff_eulerChar_eq_two ht.isConnected
    ht.isUniformlyRamified

/-- For a regular genus-zero triple of degree `n`, `(n : ℚ) = 2 / χᵒʳᵇ`. -/
theorem IsRegular.natCast_degree_eq_two_div_orbifoldEulerChar_of_genus_eq_zero (ht : t.IsRegular)
    (hg : t.genus = 0) :
    (n : ℚ) = 2 / orbifoldEulerChar t.orderTriple.1 t.orderTriple.2.1 t.orderTriple.2.2 :=
  PermutationTriple.natCast_degree_eq_two_div_orbifoldEulerChar_of_genus_eq_zero
    ht.isConnected ht.isUniformlyRamified hg

/-- A regular triple is Euclidean if and only if `t.genus = 1`. -/
theorem IsRegular.geometryType_eq_euclidean_iff_genus_eq_one (ht : t.IsRegular) :
    t.geometryType = .euclidean ↔ t.genus = 1 :=
  PermutationTriple.geometryType_eq_euclidean_iff_genus_eq_one ht.isConnected ht.isUniformlyRamified

/-- A regular triple is Euclidean if and only if `t.eulerChar = 0`. -/
theorem IsRegular.geometryType_eq_euclidean_iff_eulerChar_eq_zero (ht : t.IsRegular) :
    t.geometryType = .euclidean ↔ t.eulerChar = 0 :=
  PermutationTriple.geometryType_eq_euclidean_iff_eulerChar_eq_zero ht.isConnected
    ht.isUniformlyRamified

/-- A regular triple is hyperbolic if and only if `2 ≤ t.genus`. -/
theorem IsRegular.geometryType_eq_hyperbolic_iff_two_le_genus (ht : t.IsRegular) :
    t.geometryType = .hyperbolic ↔ 2 ≤ t.genus :=
  PermutationTriple.geometryType_eq_hyperbolic_iff_two_le_genus ht.isConnected
    ht.isUniformlyRamified

/-- A regular triple is hyperbolic if and only if `t.eulerChar < 0`. -/
theorem IsRegular.geometryType_eq_hyperbolic_iff_eulerChar_neg (ht : t.IsRegular) :
    t.geometryType = .hyperbolic ↔ t.eulerChar < 0 :=
  PermutationTriple.geometryType_eq_hyperbolic_iff_eulerChar_neg ht.isConnected
    ht.isUniformlyRamified

/-- In a connected uniformly ramified triple of genus at least `2`, all three entries of the order
triple are at least `2`. -/
theorem two_le_orderTriple_of_two_le_genus (ht : t.IsConnected) (hu : t.IsUniformlyRamified)
    (hg : 2 ≤ t.genus) :
    2 ≤ t.orderTriple.1 ∧ 2 ≤ t.orderTriple.2.1 ∧ 2 ≤ t.orderTriple.2.2 := by
  have hhyp : (orderOf t.σ0 : ℚ)⁻¹ + (orderOf t.σ1 : ℚ)⁻¹ + (orderOf t.σinf : ℚ)⁻¹ < 1 :=
    (t.geometryType_eq_hyperbolic_iff).mp
      ((geometryType_eq_hyperbolic_iff_two_le_genus ht hu).mpr hg)
  have key {k b c : ℕ} (hk : 0 < k) (hb : 0 < b) (hc : 0 < c)
      (hsum : (k : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1) : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    have hb' : (0 : ℚ) < (b : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hb)
    have hc' : (0 : ℚ) < (c : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hc)
    rw [hk1, Nat.cast_one, inv_one] at hsum
    linarith
  simp only [orderTriple_σ0, orderTriple_σ1, orderTriple_σinf]
  exact ⟨key (orderOf_pos t.σ0) (orderOf_pos t.σ1) (orderOf_pos t.σinf) hhyp,
    key (orderOf_pos t.σ1) (orderOf_pos t.σ0) (orderOf_pos t.σinf) (by linarith),
    key (orderOf_pos t.σinf) (orderOf_pos t.σ0) (orderOf_pos t.σ1) (by linarith)⟩

private theorem hyperbolic_deficit_eq_one_div_forty_two_iff {a b c : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    (1 : ℚ) - 1 / a - 1 / b - 1 / c = 1 / 42 ↔ ({a, b, c} : Multiset ℕ) = {2, 3, 7} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · wlog hab : a ≤ b generalizing a b c
    · rw [show ({a, b, c} : Multiset ℕ) = {b, a, c} from Multiset.cons_swap a b {c}]
      exact this hb ha hc (by linarith) (by omega)
    wlog hbc : b ≤ c generalizing a b c
    · rcases le_total a c with hac | hca
      · rw [show ({a, b, c} : Multiset ℕ) = {a, c, b} from
          congrArg (a ::ₘ ·) (Multiset.pair_comm b c)]
        exact this ha hc hb (by linarith) hac (by omega)
      · rw [show ({a, b, c} : Multiset ℕ) = {c, a, b} from
          (congrArg (a ::ₘ ·) (Multiset.pair_comm b c)).trans (Multiset.cons_swap a c {b})]
        exact this hc ha hb (by linarith) hca hab
    have hsum : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ = 41 / 42 := by simp only [one_div] at h; linarith
    rcases (by omega : a = 2 ∧ b = 2 ∨ a = 2 ∧ b = 3 ∨ a = 2 ∧ 4 ≤ b ∨ 3 ≤ a) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb4⟩ | ha3
    · have hcpos : (0 : ℚ) < (c : ℚ)⁻¹ := by positivity
      norm_num at hsum; linarith
    · norm_num at hsum
      have hinv : (c : ℚ)⁻¹ = 1 / 7 := by linarith
      have hc0 : (c : ℚ) ≠ 0 := by positivity
      field_simp at hinv
      have rfl_c : c = 7 := by exact_mod_cast (by linarith : (c : ℚ) = 7)
      subst rfl_c; rfl
    · rcases (by omega : b = 4 ∧ c = 4 ∨ 5 ≤ c) with ⟨rfl, rfl⟩ | hc5
      · norm_num at hsum
      · have hle : (1 : ℚ) / b + 1 / c ≤ 1 / (4 : ℕ) + 1 / (5 : ℕ) := by gcongr
        norm_num [one_div] at hsum hle; linarith
    · rcases (by omega : a = 3 ∧ b = 3 ∧ c = 3 ∨ 4 ≤ c) with ⟨rfl, rfl, rfl⟩ | hc4
      · norm_num at hsum
      · have hle : (1 : ℚ) / a + 1 / b + 1 / c ≤
            1 / (3 : ℕ) + 1 / (3 : ℕ) + 1 / (4 : ℕ) := by gcongr; omega
        norm_num [one_div] at hsum hle; linarith
  · have hmap : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ =
        (({a, b, c} : Multiset ℕ).map fun k : ℕ ↦ (k : ℚ)⁻¹).sum := by simp [add_assoc]
    rw [h] at hmap; norm_num at hmap; simp only [one_div]; linarith

private theorem mul_deficit_eq_two_mul_genus_sub_one (ht : t.IsConnected)
    (hu : t.IsUniformlyRamified) (hg : 1 ≤ t.genus) :
    (n : ℚ) * (1 - 1 / t.orderTriple.1 - 1 / t.orderTriple.2.1 - 1 / t.orderTriple.2.2) =
      2 * ((t.genus - 1 : ℕ) : ℚ) := by
  have hχ := hu.eulerChar_eq_mul_orbifoldEulerChar
  have hrel : (t.eulerChar : ℚ) = 2 - 2 * (t.genus : ℚ) := by
    exact_mod_cast ht.two_sub_two_mul_genus.symm
  rw [Nat.cast_sub hg, Nat.cast_one]
  simp only [orbifoldEulerChar_def, ← one_div] at hχ
  linarith

/-- **Hurwitz's `84(g - 1)` degree bound.** Every connected uniformly ramified triple `t` of degree
`n` and genus `t.genus ≥ 2` satisfies `n ≤ 84 * (t.genus - 1)`. -/
theorem degree_le_84_mul_genus_sub_one (ht : t.IsConnected) (hu : t.IsUniformlyRamified)
    (hg : 2 ≤ t.genus) : n ≤ 84 * (t.genus - 1) := by
  have hhyp : (1 : ℚ) / t.orderTriple.1 + 1 / t.orderTriple.2.1 + 1 / t.orderTriple.2.2 < 1 := by
    simpa only [one_div, orderTriple_σ0, orderTriple_σ1, orderTriple_σinf] using
      (t.geometryType_eq_hyperbolic_iff).mp
        ((geometryType_eq_hyperbolic_iff_two_le_genus ht hu).mpr hg)
  have hmul := mul_le_mul_of_nonneg_left
    (one_div_forty_two_le_hyperbolic_triangle_deficit (K := ℚ) hhyp) (Nat.cast_nonneg n)
  rw [mul_deficit_eq_two_mul_genus_sub_one ht hu (by omega)] at hmul
  exact_mod_cast (by linarith : (n : ℚ) ≤ 84 * ((t.genus - 1 : ℕ) : ℚ))

/-- **Equality in Hurwitz's `84(g - 1)` bound.** For a connected uniformly ramified triple `t` of
degree `n` and genus `t.genus ≥ 2`, `n = 84 * (t.genus - 1)` holds if and only if the unordered
multiset of its component orders equals `{2, 3, 7}`. -/
theorem degree_eq_84_mul_genus_sub_one_iff (ht : t.IsConnected) (hu : t.IsUniformlyRamified)
    (hg : 2 ≤ t.genus) :
    n = 84 * (t.genus - 1) ↔
      ({t.orderTriple.1, t.orderTriple.2.1, t.orderTriple.2.2} : Multiset ℕ) = {2, 3, 7} := by
  obtain ⟨ha, hb, hc⟩ := two_le_orderTriple_of_two_le_genus ht hu hg
  rw [← hyperbolic_deficit_eq_one_div_forty_two_iff ha hb hc]
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne_zero
  have hident := mul_deficit_eq_two_mul_genus_sub_one ht hu (by omega)
  refine ⟨fun heq ↦ ?_, fun hdef ↦ ?_⟩
  · have heqQ : (n : ℚ) = 84 * ((t.genus - 1 : ℕ) : ℚ) := by exact_mod_cast heq
    exact mul_left_cancel₀ hn (by linarith)
  · rw [hdef] at hident
    exact_mod_cast (by linarith : (n : ℚ) = 84 * ((t.genus - 1 : ℕ) : ℚ))

/-- Every regular triple `t` of degree `n` and genus `t.genus ≥ 2` satisfies
`n ≤ 84 * (t.genus - 1)`. -/
theorem IsRegular.degree_le_84_mul_genus_sub_one (ht : t.IsRegular) (hg : 2 ≤ t.genus) :
    n ≤ 84 * (t.genus - 1) :=
  PermutationTriple.degree_le_84_mul_genus_sub_one ht.isConnected ht.isUniformlyRamified hg

/-- For a regular triple `t` of genus `t.genus ≥ 2`,
`Nat.card t.monodromyGroup ≤ 84 * (t.genus - 1)`. -/
theorem IsRegular.card_monodromyGroup_le_84_mul_genus_sub_one (ht : t.IsRegular)
    (hg : 2 ≤ t.genus) : Nat.card t.monodromyGroup ≤ 84 * (t.genus - 1) :=
  (isRegular_iff_card_monodromyGroup.mp ht).2.symm ▸ ht.degree_le_84_mul_genus_sub_one hg

/-- For a regular triple `t` of genus `t.genus ≥ 2`,
`Nat.card t.automorphismGroup ≤ 84 * (t.genus - 1)`. -/
theorem IsRegular.card_automorphismGroup_le_84_mul_genus_sub_one (ht : t.IsRegular)
    (hg : 2 ≤ t.genus) : Nat.card t.automorphismGroup ≤ 84 * (t.genus - 1) :=
  (isRegular_iff_card_automorphismGroup.mp ht).2.symm ▸ ht.degree_le_84_mul_genus_sub_one hg

end RegularAndHurwitz

/-! ### Universal regularity, order preservation, and intermediate quotient geometry -/

section GaloisClosureCard

variable {m n : ℕ}

/-- The degree of `t.galoisClosure e` equals `Nat.card t.monodromyGroup`. -/
theorem degree_galoisClosure_eq (t : PermutationTriple n) (e : t.monodromyGroup ≃ Fin m) :
    m = Nat.card t.monodromyGroup :=
  (Nat.card_fin m).symm.trans (Nat.card_congr e.symm)

/-- Every Galois closure has positive degree `m ≥ 1`, even when `n = 0`. -/
theorem degree_galoisClosure_pos (t : PermutationTriple n) (e : t.monodromyGroup ≃ Fin m) :
    0 < m := Fin.pos (e 1)

end GaloisClosureCard

section GaloisClosureProperties

variable {m n : ℕ} (t : PermutationTriple n) (e : t.monodromyGroup ≃ Fin m)

/-- The monodromy group of `t.galoisClosure e` is the range of `t.leftRegMonodromyHom e`. -/
theorem monodromyGroup_galoisClosure :
    (t.galoisClosure e).monodromyGroup = (t.leftRegMonodromyHom e).range :=
  t.monodromyGroup_mapMonodromy _

/-- The canonical group isomorphism `t.monodromyGroup ≃* (t.galoisClosure e).monodromyGroup`
induced by `t.leftRegMonodromyHom e`, with explicit inverse `h ↦ e.symm (h (e 1))`. -/
def monodromyGroupGaloisClosureMulEquiv :
    t.monodromyGroup ≃* (t.galoisClosure e).monodromyGroup where
  toFun g := ⟨t.leftRegMonodromyHom e g, by rw [monodromyGroup_galoisClosure]; exact ⟨g, rfl⟩⟩
  invFun h := e.symm ((h : Perm (Fin m)) (e 1))
  left_inv g := by simp
  right_inv h := by
    have hh : (h : Perm (Fin m)) ∈ (t.leftRegMonodromyHom e).range := by
      rw [← monodromyGroup_galoisClosure]; exact h.2
    obtain ⟨g, hg⟩ := hh
    apply Subtype.ext; dsimp only
    rw [← hg, symm_leftRegMonodromyHom_apply, e.symm_apply_apply, mul_one]
  map_mul' g₁ g₂ := Subtype.ext ((t.leftRegMonodromyHom e).map_mul g₁ g₂)

/-- Underlying permutation of `t.monodromyGroupGaloisClosureMulEquiv e g`. -/
@[simp] theorem coe_monodromyGroupGaloisClosureMulEquiv_apply (g : t.monodromyGroup) :
    (t.monodromyGroupGaloisClosureMulEquiv e g : Perm (Fin m)) = t.leftRegMonodromyHom e g := (rfl)

/-- Explicit inverse evaluation of `t.monodromyGroupGaloisClosureMulEquiv e`. -/
@[simp] theorem monodromyGroupGaloisClosureMulEquiv_symm_apply
    (h : (t.galoisClosure e).monodromyGroup) :
    (t.monodromyGroupGaloisClosureMulEquiv e).symm h = e.symm ((h : Perm (Fin m)) (e 1)) := (rfl)

/-- The monodromy group of `t.galoisClosure e` has cardinality equal to its degree `m`. -/
theorem card_monodromyGroup_galoisClosure : Nat.card (t.galoisClosure e).monodromyGroup = m := by
  rw [Nat.card_congr (t.monodromyGroupGaloisClosureMulEquiv e).toEquiv.symm,
    ← degree_galoisClosure_eq t e]

/-- **Universal connectedness of the Galois closure.** For every `n : ℕ` and every
`t : PermutationTriple n`, `t.galoisClosure e` is connected. -/
theorem isConnected_galoisClosure : (t.galoisClosure e).IsConnected := by
  rw [galoisClosure_def, isConnected_mapMonodromy_iff]
  refine ⟨(t.degree_galoisClosure_pos e).ne', ?_⟩
  rw [leftRegMonodromyHom_def, MonoidHom.range_comp, Equiv.isPretransitive_map_permCongrHom_iff,
    MulAction.isPretransitive_range_toPermHom_iff]
  infer_instance

/-- **Universal regularity of the Galois closure.** For every `n : ℕ` and every
`t : PermutationTriple n`, `t.galoisClosure e` is regular. -/
theorem isRegular_galoisClosure : (t.galoisClosure e).IsRegular :=
  isRegular_iff_card_monodromyGroup.mpr
    ⟨t.isConnected_galoisClosure e, t.card_monodromyGroup_galoisClosure e⟩

/-- Every Galois closure `t.galoisClosure e` is uniformly ramified. -/
theorem isUniformlyRamified_galoisClosure : (t.galoisClosure e).IsUniformlyRamified :=
  (t.isRegular_galoisClosure e).isUniformlyRamified

/-- Changing the numbering from `e` to `e'` relabels `t.galoisClosure e` by `e.symm.trans e'`. -/
theorem galoisClosure_eq_smul (e' : t.monodromyGroup ≃ Fin m) :
    t.galoisClosure e' = (e.symm.trans e') • t.galoisClosure e := by
  rw [galoisClosure_def, galoisClosure_def, ← mapMonodromy_conj_comp]
  congr 1; ext1 g
  refine Equiv.ext fun i ↦ e'.symm.injective ?_
  simp

/-- Up to sheet relabeling, `t.galoisClosure e` does not depend on the numbering `e`. -/
theorem equivalent_galoisClosure (e' : t.monodromyGroup ≃ Fin m) :
    Equivalent (t.galoisClosure e) (t.galoisClosure e') :=
  equivalent_iff_exists_smul_eq.mpr ⟨e.symm.trans e', (t.galoisClosure_eq_smul e e').symm⟩

private theorem permCongr_mulRight_mem_automorphismGroup_galoisClosure (g : t.monodromyGroup) :
    e.permCongr (Equiv.mulRight g) ∈ (t.galoisClosure e).automorphismGroup := by
  rw [automorphismGroup_eq_centralizer_monodromyGroup, monodromyGroup_galoisClosure,
    Subgroup.mem_centralizer_iff]
  rintro _ ⟨k, rfl⟩
  refine Equiv.ext fun i ↦ e.symm.injective ?_
  simp [mul_assoc]

/-- The canonical group isomorphism `(t.galoisClosure e).automorphismGroup ≃* t.monodromyGroupᵐᵒᵖ`
sending `τ` to `MulOpposite.op (e.symm (τ (e 1)))` and `MulOpposite.op g` to
`e.permCongr (Equiv.mulRight g)`. -/
def automorphismGroupGaloisClosureMulEquiv :
    (t.galoisClosure e).automorphismGroup ≃* t.monodromyGroupᵐᵒᵖ :=
  MulEquiv.symm
    { toFun := fun g ↦
        ⟨e.permCongr (Equiv.mulRight g.unop),
          permCongr_mulRight_mem_automorphismGroup_galoisClosure t e g.unop⟩
      invFun := fun τ ↦ MulOpposite.op (e.symm ((τ : Perm (Fin m)) (e 1)))
      left_inv := fun g ↦ MulOpposite.unop_injective (by simp)
      right_inv := fun τ ↦ Subtype.ext <| by
        set σ : Perm (Fin m) := e.permCongr (Equiv.mulRight (e.symm ((τ : Perm (Fin m)) (e 1))))
        have hσ : σ ∈ (t.galoisClosure e).automorphismGroup :=
          permCongr_mulRight_mem_automorphismGroup_galoisClosure t e _
        have hfix : (τ.1⁻¹ * σ) (e 1) = e 1 := by simp [σ]
        exact (inv_mul_eq_one.mp <| eq_one_of_mem_automorphismGroup_of_apply_eq
          (t.isConnected_galoisClosure e).isPretransitive
          (mul_mem (inv_mem τ.2) hσ) hfix).symm
      map_mul' := fun g₁ g₂ ↦ Subtype.ext <| Equiv.ext fun i ↦ e.symm.injective <| by
        simp [MulOpposite.unop_mul, mul_assoc] }

/-- Forward evaluation of `t.automorphismGroupGaloisClosureMulEquiv e`. -/
@[simp] theorem automorphismGroupGaloisClosureMulEquiv_apply
    (τ : (t.galoisClosure e).automorphismGroup) :
    t.automorphismGroupGaloisClosureMulEquiv e τ =
      MulOpposite.op (e.symm ((τ : Perm (Fin m)) (e 1))) := (rfl)

/-- Underlying permutation of `(t.automorphismGroupGaloisClosureMulEquiv e).symm g`. -/
@[simp] theorem coe_automorphismGroupGaloisClosureMulEquiv_symm_apply (g : t.monodromyGroupᵐᵒᵖ) :
    ((t.automorphismGroupGaloisClosureMulEquiv e).symm g : Perm (Fin m)) =
      e.permCongr (Equiv.mulRight g.unop) := (rfl)

/-- Passing to the Galois closure preserves all three component orders. -/
@[simp] theorem orderTriple_galoisClosure : (t.galoisClosure e).orderTriple = t.orderTriple := by
  simp [Prod.ext_iff]

/-- Passing to the Galois closure preserves the geometry type of any permutation triple. -/
@[simp] theorem geometryType_galoisClosure : (t.galoisClosure e).geometryType = t.geometryType := by
  cases h : t.geometryType
  · rw [geometryType_eq_spherical_iff] at h ⊢; simpa using h
  · rw [geometryType_eq_euclidean_iff] at h ⊢; simpa using h
  · rw [geometryType_eq_hyperbolic_iff] at h ⊢; simpa using h

/-- For every `t : PermutationTriple n`, `t` is spherical iff `(t.galoisClosure e).genus = 0`. -/
theorem geometryType_eq_spherical_iff_genus_galoisClosure_eq_zero :
    t.geometryType = .spherical ↔ (t.galoisClosure e).genus = 0 := by
  rw [← geometryType_galoisClosure t e,
    (t.isRegular_galoisClosure e).geometryType_eq_spherical_iff_genus_eq_zero]

/-- For every `t : PermutationTriple n`, `t` is Euclidean iff `(t.galoisClosure e).genus = 1`. -/
theorem geometryType_eq_euclidean_iff_genus_galoisClosure_eq_one :
    t.geometryType = .euclidean ↔ (t.galoisClosure e).genus = 1 := by
  rw [← geometryType_galoisClosure t e,
    (t.isRegular_galoisClosure e).geometryType_eq_euclidean_iff_genus_eq_one]

/-- For every `t : PermutationTriple n`, `t` is hyperbolic iff `2 ≤ (t.galoisClosure e).genus`. -/
theorem geometryType_eq_hyperbolic_iff_two_le_genus_galoisClosure :
    t.geometryType = .hyperbolic ↔ 2 ≤ (t.galoisClosure e).genus := by
  rw [← geometryType_galoisClosure t e,
    (t.isRegular_galoisClosure e).geometryType_eq_hyperbolic_iff_two_le_genus]

/-! ### The intermediate Galois covering projection -/

/-- `t.galoisProj e x₀` intertwines `t.leftRegMonodromyHom e g` with `(g : Perm (Fin n))`. -/
theorem galoisProj_leftRegMonodromyHom (x₀ : Fin n) (g : t.monodromyGroup) (j : Fin m) :
    t.galoisProj e x₀ (t.leftRegMonodromyHom e g j) = (g : Perm (Fin n)) (t.galoisProj e x₀ j) := by
  simp

/-- `t.galoisProj e x₀` is a semiconjugacy from `t.leftRegMonodromyHom e g` to `g`. -/
@[simp] theorem semiconj_galoisProj_leftRegMonodromyHom (x₀ : Fin n) (g : t.monodromyGroup) :
    Function.Semiconj (t.galoisProj e x₀) (t.leftRegMonodromyHom e g) (g : Perm (Fin n)) :=
  t.galoisProj_leftRegMonodromyHom e x₀ g

/-- The Galois evaluation projection intertwines the first branch components. -/
theorem galoisProj_σ0 (x₀ : Fin n) (j : Fin m) :
    t.galoisProj e x₀ ((t.galoisClosure e).σ0 j) = t.σ0 (t.galoisProj e x₀ j) := by simp

/-- The Galois evaluation projection intertwines the second branch components. -/
theorem galoisProj_σ1 (x₀ : Fin n) (j : Fin m) :
    t.galoisProj e x₀ ((t.galoisClosure e).σ1 j) = t.σ1 (t.galoisProj e x₀ j) := by simp

/-- The Galois evaluation projection intertwines the third branch components. -/
theorem galoisProj_σinf (x₀ : Fin n) (j : Fin m) :
    t.galoisProj e x₀ ((t.galoisClosure e).σinf j) = t.σinf (t.galoisProj e x₀ j) := by simp

/-- `t.galoisProj e x₀` is a semiconjugacy from `(t.galoisClosure e).σ0` to `t.σ0`. -/
theorem semiconj_galoisProj_σ0 (x₀ : Fin n) :
    Function.Semiconj (t.galoisProj e x₀) (t.galoisClosure e).σ0 t.σ0 := t.galoisProj_σ0 e x₀

/-- `t.galoisProj e x₀` is a semiconjugacy from `(t.galoisClosure e).σ1` to `t.σ1`. -/
theorem semiconj_galoisProj_σ1 (x₀ : Fin n) :
    Function.Semiconj (t.galoisProj e x₀) (t.galoisClosure e).σ1 t.σ1 := t.galoisProj_σ1 e x₀

/-- `t.galoisProj e x₀` is a semiconjugacy from `(t.galoisClosure e).σinf` to `t.σinf`. -/
theorem semiconj_galoisProj_σinf (x₀ : Fin n) :
    Function.Semiconj (t.galoisProj e x₀) (t.galoisClosure e).σinf t.σinf := t.galoisProj_σinf e x₀

end GaloisClosureProperties

section GaloisClosurePretransitive

variable {m n : ℕ} {t : PermutationTriple n}

/-- Under pretransitive monodromy on `Fin n`, `t.galoisProj e x₀` is surjective. -/
theorem galoisProj_surjective (ht : MulAction.IsPretransitive t.monodromyGroup (Fin n))
    (e : t.monodromyGroup ≃ Fin m) (x₀ : Fin n) : Function.Surjective (t.galoisProj e x₀) := by
  intro y
  obtain ⟨g, hg⟩ := ht.exists_smul_eq x₀ y
  exact ⟨e g, by simpa [Subgroup.smul_def, Perm.smul_def] using hg⟩

/-- Under pretransitive monodromy, every fiber of `t.galoisProj e x₀` has cardinality
`Nat.card (MulAction.stabilizer t.monodromyGroup x₀)`. -/
@[simp] theorem ncard_preimage_galoisProj (ht : MulAction.IsPretransitive t.monodromyGroup (Fin n))
    (e : t.monodromyGroup ≃ Fin m) (x₀ y : Fin n) :
    (t.galoisProj e x₀ ⁻¹' {y}).ncard = Nat.card (MulAction.stabilizer t.monodromyGroup x₀) := by
  obtain ⟨h, rfl⟩ := ht.exists_smul_eq x₀ y
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun ⟨j, hj⟩ ↦ ⟨h⁻¹ * e.symm j, ?_⟩
      invFun := fun k ↦ ⟨e (h * k.1), ?_⟩
      left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (by simp)
      right_inv := fun k ↦ Subtype.ext (by simp) }
  · rw [Set.mem_preimage, Set.mem_singleton_iff, galoisProj_apply] at hj
    change (h⁻¹ * e.symm j) • x₀ = x₀
    rw [mul_smul, Subgroup.smul_def (g := e.symm j), Perm.smul_def, hj, inv_smul_smul]
  · rw [Set.mem_preimage, Set.mem_singleton_iff, galoisProj_apply, e.symm_apply_apply]
    change (h * k.1) • x₀ = h • x₀
    rw [mul_smul, k.2]

/-- Under pretransitive monodromy, the Galois closure degree `m` equals `|Stab(x₀)| * n`. -/
theorem degree_galoisClosure_eq_card_stabilizer_mul
    (ht : MulAction.IsPretransitive t.monodromyGroup (Fin n)) (e : t.monodromyGroup ≃ Fin m)
    (x₀ : Fin n) : m = Nat.card (MulAction.stabilizer t.monodromyGroup x₀) * n := by
  rw [degree_galoisClosure_eq t e, ← (MulAction.stabilizer t.monodromyGroup x₀).card_mul_index,
    MulAction.index_stabilizer_of_transitive, Nat.card_fin]

/-- Under pretransitive monodromy, the cycle count of `t.leftRegMonodromyHom e g` is at most
`|Stab(x₀)| * orbitCount g`. -/
theorem orbitCount_leftRegMonodromyHom_le (ht : MulAction.IsPretransitive t.monodromyGroup (Fin n))
    (e : t.monodromyGroup ≃ Fin m) (x₀ : Fin n) (g : t.monodromyGroup) :
    orbitCount (t.leftRegMonodromyHom e g) ≤
      Nat.card (MulAction.stabilizer t.monodromyGroup x₀) * orbitCount (g : Perm (Fin n)) :=
  orbitCount_le_mul_orbitCount_of_semiconj (t.semiconj_galoisProj_leftRegMonodromyHom e x₀ g)
    fun y ↦ (t.ncard_preimage_galoisProj ht e x₀ y).le

/-- **Intermediate Riemann–Hurwitz Euler inequality for the Galois closure.** Under pretransitive
monodromy, `(t.galoisClosure e).eulerChar ≤ |Stab(x₀)| * t.eulerChar`. -/
theorem eulerChar_galoisClosure_le (ht : MulAction.IsPretransitive t.monodromyGroup (Fin n))
    (e : t.monodromyGroup ≃ Fin m) (x₀ : Fin n) :
    (t.galoisClosure e).eulerChar ≤
      Nat.card (MulAction.stabilizer t.monodromyGroup x₀) * t.eulerChar := by
  have h0 := t.orbitCount_leftRegMonodromyHom_le ht e x₀ ⟨t.σ0, t.σ0_mem_monodromyGroup⟩
  have h1 := t.orbitCount_leftRegMonodromyHom_le ht e x₀ ⟨t.σ1, t.σ1_mem_monodromyGroup⟩
  have h2 := t.orbitCount_leftRegMonodromyHom_le ht e x₀ ⟨t.σinf, t.σinf_mem_monodromyGroup⟩
  have hm : (m : ℤ) = Nat.card (MulAction.stabilizer t.monodromyGroup x₀) * n := by
    exact_mod_cast t.degree_galoisClosure_eq_card_stabilizer_mul ht e x₀
  rw [eulerChar_def, eulerChar_def, galoisClosure_σ0, galoisClosure_σ1, galoisClosure_σinf, hm]
  push_cast at h0 h1 h2 ⊢
  linarith

/-- **Genus monotonicity for the Galois closure.** For every connected triple `t`,
`t.genus ≤ (t.galoisClosure e).genus`. -/
theorem genus_le_genus_galoisClosure (htc : t.IsConnected) (e : t.monodromyGroup ≃ Fin m) :
    t.genus ≤ (t.galoisClosure e).genus := by
  let x₀ : Fin n := ⟨0, Nat.pos_of_ne_zero htc.ne_zero⟩
  have hχ := t.eulerChar_galoisClosure_le htc.isPretransitive e x₀
  rw [← htc.two_sub_two_mul_genus,
    ← (t.isConnected_galoisClosure e).two_sub_two_mul_genus] at hχ
  have hk : (1 : ℤ) ≤ Nat.card (MulAction.stabilizer t.monodromyGroup x₀) := by
    exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer t.monodromyGroup x₀))
  rcases Nat.eq_zero_or_pos t.genus with hg0 | hgpos
  · simp [hg0]
  · have := mul_le_mul_of_nonpos_right hk (by omega : (2 : ℤ) - 2 * t.genus ≤ 0)
    omega

/-- When `t` is regular, the degree `m` of any Galois closure `t.galoisClosure e` equals `n`. -/
theorem degree_galoisClosure_eq_of_isRegular (hr : t.IsRegular) (e : t.monodromyGroup ≃ Fin m) :
    m = n := (t.degree_galoisClosure_eq e).trans (isRegular_iff_card_monodromyGroup.mp hr).2

/-- When `t` is regular, `t.galoisProj e x₀ : Fin n → Fin n` is bijective for every `x₀`. -/
theorem galoisProj_bijective_of_isRegular (hr : t.IsRegular) (e : t.monodromyGroup ≃ Fin n)
    (x₀ : Fin n) : Function.Bijective (t.galoisProj e x₀) :=
  Finite.surjective_iff_bijective.mp (t.galoisProj_surjective hr.isConnected.isPretransitive e x₀)

/-- **Idempotence of the Galois closure on regular triples.** Relabeling `t.galoisClosure e` by
`Equiv.ofBijective (t.galoisProj e x₀) ...` recovers `t`. -/
theorem ofBijective_galoisProj_smul_galoisClosure (hr : t.IsRegular) (e : t.monodromyGroup ≃ Fin n)
    (x₀ : Fin n) :
    Equiv.ofBijective (t.galoisProj e x₀) (t.galoisProj_bijective_of_isRegular hr e x₀) •
      t.galoisClosure e = t := by
  set π : Perm (Fin n) :=
    Equiv.ofBijective (t.galoisProj e x₀) (t.galoisProj_bijective_of_isRegular hr e x₀)
  refine ext_of_two (Equiv.ext fun y ↦ ?_) (Equiv.ext fun y ↦ ?_)
  · rw [smul_σ0, Perm.mul_apply, Perm.mul_apply, Equiv.ofBijective_apply, t.galoisProj_σ0 e x₀,
      ← Equiv.ofBijective_apply (t.galoisProj e x₀) (t.galoisProj_bijective_of_isRegular hr e x₀)]
    exact congrArg t.σ0 (π.apply_symm_apply y)
  · rw [smul_σ1, Perm.mul_apply, Perm.mul_apply, Equiv.ofBijective_apply, t.galoisProj_σ1 e x₀,
      ← Equiv.ofBijective_apply (t.galoisProj e x₀) (t.galoisProj_bijective_of_isRegular hr e x₀)]
    exact congrArg t.σ1 (π.apply_symm_apply y)

/-- Every regular permutation triple is isomorphic to its Galois closure. -/
theorem equivalent_galoisClosure_self_of_isRegular (hr : t.IsRegular)
    (e : t.monodromyGroup ≃ Fin n) : Equivalent (t.galoisClosure e) t :=
  equivalent_iff_exists_smul_eq.mpr ⟨_,
    t.ofBijective_galoisProj_smul_galoisClosure hr e ⟨0, Nat.pos_of_ne_zero hr.isConnected.ne_zero⟩⟩

end GaloisClosurePretransitive

/-! ### Tetrahedral non-regular witness and non-vacuity witnesses -/

section Witnesses

/-- The degree-`4` tetrahedral permutation triple `(c[0, 1, 2], c[0, 2, 3], c[0, 3, 1])`, whose
monodromy group is `A₄` of order `12`: connected of genus `0` and Euclidean signature `(3, 3, 3)`,
with degree-`12` Galois closure of genus `1`. -/
def tetrahedralTriple : PermutationTriple 4 := ofTwo c[0, 1, 2] c[0, 2, 3]

/-- Defining formula for `TauCeti.PermutationTriple.tetrahedralTriple`. -/
theorem tetrahedralTriple_def : tetrahedralTriple = ofTwo c[0, 1, 2] c[0, 2, 3] := (rfl)

/-- The `0`-component of `tetrahedralTriple` is the `3`-cycle `c[0, 1, 2]`. -/
@[simp] theorem tetrahedralTriple_σ0 : tetrahedralTriple.σ0 = c[0, 1, 2] := (rfl)

/-- The `1`-component of `tetrahedralTriple` is the `3`-cycle `c[0, 2, 3]`. -/
@[simp] theorem tetrahedralTriple_σ1 : tetrahedralTriple.σ1 = c[0, 2, 3] := (rfl)

/-- The `∞`-component of `tetrahedralTriple` is the `3`-cycle `c[0, 3, 1]`. -/
@[simp] theorem tetrahedralTriple_σinf : tetrahedralTriple.σinf = c[0, 3, 1] := by
  rw [tetrahedralTriple_def, ofTwo_σinf]; decide

/-- The tetrahedral triple is connected. -/
theorem isConnected_tetrahedralTriple : tetrahedralTriple.IsConnected := by
  refine isConnected_iff.mpr ⟨by decide, ⟨fun i j ↦ ?_⟩⟩
  have hreach (k : Fin 4) : ∃ g ∈ tetrahedralTriple.monodromyGroup, g 0 = k := by
    fin_cases k
    · exact ⟨1, one_mem _, rfl⟩
    · exact ⟨tetrahedralTriple.σ0, tetrahedralTriple.σ0_mem_monodromyGroup, by decide⟩
    · exact ⟨tetrahedralTriple.σ1, tetrahedralTriple.σ1_mem_monodromyGroup, by decide⟩
    · exact ⟨tetrahedralTriple.σ1 ^ 2, pow_mem tetrahedralTriple.σ1_mem_monodromyGroup 2, by decide⟩
  obtain ⟨gi, hgi_mem, hgi⟩ := hreach i
  obtain ⟨gj, hgj_mem, hgj⟩ := hreach j
  refine ⟨⟨gj * gi⁻¹, mul_mem hgj_mem (inv_mem hgi_mem)⟩, ?_⟩
  simp only [Subgroup.smul_def, Perm.smul_def, Perm.mul_apply]
  rw [Perm.inv_eq_iff_eq.mpr hgi.symm, hgj]

/-- The monodromy group of `tetrahedralTriple` is the alternating group on `Fin 4`. -/
theorem monodromyGroup_tetrahedralTriple :
    tetrahedralTriple.monodromyGroup = alternatingGroup (Fin 4) := by
  have hle : tetrahedralTriple.monodromyGroup ≤ alternatingGroup (Fin 4) := by
    rw [← closure_pair_eq_monodromyGroup, Subgroup.closure_le, Set.insert_subset_iff,
      Set.singleton_subset_iff, tetrahedralTriple_σ0, tetrahedralTriple_σ1]
    constructor <;> rw [SetLike.mem_coe, mem_alternatingGroup] <;> decide
  refine Subgroup.eq_of_le_of_card_ge hle ?_
  have := isConnected_tetrahedralTriple.isPretransitive
  let s : MulAction.stabilizer tetrahedralTriple.monodromyGroup (3 : Fin 4) :=
    ⟨⟨tetrahedralTriple.σ0, tetrahedralTriple.σ0_mem_monodromyGroup⟩,
      show tetrahedralTriple.σ0 3 = 3 by decide⟩
  have hs_ord : orderOf s = 3 := by
    have h1 := (Subgroup.orderOf_coe s).symm
    have h2 := (Subgroup.orderOf_coe (s : tetrahedralTriple.monodromyGroup)).symm
    have hdvd3 : orderOf (c[0, 1, 2] : Perm (Fin 4)) ∣ 3 := orderOf_dvd_of_pow_eq_one (by decide)
    have hne1 : orderOf (c[0, 1, 2] : Perm (Fin 4)) ≠ 1 := orderOf_eq_one_iff.not.mpr (by decide)
    rw [h1, h2, show (s.1 : Perm (Fin 4)) = c[0, 1, 2] from rfl,
      (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three _ hdvd3).resolve_left hne1]
  have hdvd := orderOf_dvd_natCard s
  rw [hs_ord] at hdvd
  have h3le := Nat.le_of_dvd Nat.card_pos hdvd
  have hcard : Nat.card (MulAction.stabilizer tetrahedralTriple.monodromyGroup (3 : Fin 4)) * 4 =
      Nat.card tetrahedralTriple.monodromyGroup := by
    rw [← (MulAction.stabilizer tetrahedralTriple.monodromyGroup (3 : Fin 4)).card_mul_index,
      MulAction.index_stabilizer_of_transitive, Nat.card_fin]
  have halt : Nat.card (alternatingGroup (Fin 4)) = 12 := by rw [Nat.card_eq_fintype_card]; decide
  omega

/-- The monodromy group of `tetrahedralTriple` has order `12`. -/
theorem card_monodromyGroup_tetrahedralTriple :
    Nat.card tetrahedralTriple.monodromyGroup = 12 := by
  rw [monodromyGroup_tetrahedralTriple, Nat.card_eq_fintype_card]; decide

/-- The tetrahedral triple is not regular (`12 ≠ 4`). -/
theorem not_isRegular_tetrahedralTriple : ¬ tetrahedralTriple.IsRegular := by
  rw [isRegular_iff_card_monodromyGroup, card_monodromyGroup_tetrahedralTriple]; omega

/-- Each branch permutation of `tetrahedralTriple` has cycle partition `{3, 1}`. -/
theorem cycleData_tetrahedralTriple :
    tetrahedralTriple.cycleData = ({3, 1}, {3, 1}, {3, 1}) := by
  have hc0 : (c[0, 1, 2] : Perm (Fin 4)).IsCycle := by
    refine ⟨0, by decide, fun y hy ↦ ?_⟩
    fin_cases y
    · exact ⟨(0 : ℤ), rfl⟩
    · exact ⟨(1 : ℤ), by decide⟩
    · exact ⟨(2 : ℤ), by decide⟩
    · exact absurd (by decide : (c[0, 1, 2] : Perm (Fin 4)) 3 = 3) hy
  have hp0 : (c[0, 1, 2] : Perm (Fin 4)).partition.parts = {3, 1} := by
    rw [parts_partition_of_isCycle hc0,
      show (c[0, 1, 2] : Perm (Fin 4)).support.card = 3 by decide, Fintype.card_fin]; rfl
  have hp1 : (c[0, 2, 3] : Perm (Fin 4)).partition.parts = {3, 1} := by
    rw [show (c[0, 2, 3] : Perm (Fin 4)) = c[1, 2, 3] * c[0, 1, 2] * c[1, 2, 3]⁻¹ by decide,
      parts_partition_conj, hp0]
  have hpinf : (c[0, 3, 1] : Perm (Fin 4)).partition.parts = {3, 1} := by
    rw [show (c[0, 3, 1] : Perm (Fin 4)) = c[1, 3, 2] * c[0, 1, 2] * c[1, 3, 2]⁻¹ by decide,
      parts_partition_conj, hp0]
  simp only [Prod.ext_iff, cycleData_σ0, cycleData_σ1, cycleData_σinf,
    tetrahedralTriple_σ0, tetrahedralTriple_σ1, tetrahedralTriple_σinf]
  exact ⟨hp0, hp1, hpinf⟩

/-- The cycle counts of `tetrahedralTriple` are `(2, 2, 2)`. -/
theorem cycleCounts_tetrahedralTriple : tetrahedralTriple.cycleCounts = (2, 2, 2) := by
  simp [cycleCounts_eq_card_cycleData, cycleData_tetrahedralTriple]

/-- The order triple of `tetrahedralTriple` is `(3, 3, 3)`. -/
theorem orderTriple_tetrahedralTriple : tetrahedralTriple.orderTriple = (3, 3, 3) := by
  rw [orderTriple_eq_lcm_cycleData, cycleData_tetrahedralTriple]; decide

/-- The tetrahedral triple is not uniformly ramified (`2 * 3 = 6 ≠ 4`). -/
theorem not_isUniformlyRamified_tetrahedralTriple : ¬ tetrahedralTriple.IsUniformlyRamified := by
  rw [isUniformlyRamified_iff_cycleCounts_orderTriple, cycleCounts_tetrahedralTriple,
    orderTriple_tetrahedralTriple]; omega

/-- The Euler characteristic of `tetrahedralTriple` is `2`. -/
theorem eulerChar_tetrahedralTriple : tetrahedralTriple.eulerChar = 2 := by
  rw [eulerChar_eq_cycleCounts, cycleCounts_tetrahedralTriple]; norm_num

/-- The genus of `tetrahedralTriple` is `0`. -/
theorem genus_tetrahedralTriple : tetrahedralTriple.genus = 0 := by
  rw [genus_def, eulerChar_tetrahedralTriple]; norm_num

/-- Despite having genus `0`, `tetrahedralTriple` has Euclidean geometry type. -/
theorem geometryType_tetrahedralTriple : tetrahedralTriple.geometryType = .euclidean := by
  have h := orderTriple_tetrahedralTriple
  simp only [Prod.ext_iff, orderTriple_σ0, orderTriple_σ1, orderTriple_σinf] at h
  rw [geometryType_eq_euclidean_iff, h.1, h.2.1, h.2.2]; norm_num

/-- Any Galois closure of `tetrahedralTriple` has degree `12`. -/
theorem degree_galoisClosure_tetrahedralTriple {m : ℕ}
    (e : tetrahedralTriple.monodromyGroup ≃ Fin m) : m = 12 := by
  rw [degree_galoisClosure_eq tetrahedralTriple e, card_monodromyGroup_tetrahedralTriple]

/-- Any Galois closure of `tetrahedralTriple` has genus `1`. -/
theorem genus_galoisClosure_tetrahedralTriple {m : ℕ}
    (e : tetrahedralTriple.monodromyGroup ≃ Fin m) :
    (tetrahedralTriple.galoisClosure e).genus = 1 :=
  (geometryType_eq_euclidean_iff_genus_galoisClosure_eq_one tetrahedralTriple e).mp
    geometryType_tetrahedralTriple

/-- `tetrahedralTriple` has strictly smaller genus than its Galois closure (`0 < 1`). -/
theorem genus_tetrahedralTriple_lt_genus_galoisClosure {m : ℕ}
    (e : tetrahedralTriple.monodromyGroup ≃ Fin m) :
    tetrahedralTriple.genus < (tetrahedralTriple.galoisClosure e).genus := by
  rw [genus_tetrahedralTriple, genus_galoisClosure_tetrahedralTriple]; omega

/-- Non-vacuity witness on nontrivial `Fin 4`: `torusTriple` is connected and uniformly ramified. -/
theorem exists_isConnected_and_isUniformlyRamified_four :
    ∃ t : PermutationTriple 4, t.IsConnected ∧ t.IsUniformlyRamified :=
  ⟨torusTriple, isConnected_torusTriple, isRegular_torusTriple.isUniformlyRamified⟩

/-- Non-tautology witness on nontrivial `Fin 4`: `tetrahedralTriple` is connected and not uniformly
ramified. -/
theorem exists_isConnected_and_not_isUniformlyRamified_four :
    ∃ t : PermutationTriple 4, t.IsConnected ∧ ¬ t.IsUniformlyRamified :=
  ⟨tetrahedralTriple, isConnected_tetrahedralTriple, not_isUniformlyRamified_tetrahedralTriple⟩

/-- Non-vacuity witness on nontrivial `Fin 5`: `cyclicPowTriple 5 1` is regular, uniformly
ramified, and has genus `2`. -/
theorem exists_isRegular_and_two_le_genus_five :
    ∃ t : PermutationTriple 5, t.IsRegular ∧ t.IsUniformlyRamified ∧ 2 ≤ t.genus := by
  have hr : (cyclicPowTriple 5 1).IsRegular := by
    refine isRegular_iff_card_monodromyGroup.mpr ⟨isConnected_cyclicPowTriple (by decide), ?_⟩
    rw [monodromyGroup_cyclicPowTriple, Nat.card_zpowers, orderOf_finRotate (by decide)]
  have hg : (cyclicPowTriple 5 1).genus = 2 := by
    simpa using genus_cyclicPowTriple (n := 5) (k := 1) (by decide) (by decide)
  exact ⟨cyclicPowTriple 5 1, hr, hr.isUniformlyRamified, by omega⟩

end Witnesses

end PermutationTriple

end TauCeti
