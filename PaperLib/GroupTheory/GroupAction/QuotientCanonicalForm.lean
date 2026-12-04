module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Quotient Group Actions and Canonical Forms

This module develops quotient group actions on normal-subgroup orbit spaces, canonical forms for
setoids, and orbit-reduction equivalences under subgroup factorizations:

1. **Canonical forms**: the `MulAction.IsCanonicalForm` typeclass for a map `cf : X → X` picking a
   unique representative in each `s`-equivalence class (`equiv_self` and `eq_iff`), together with
   idempotence and quotient-equality characterizations.
2. **Quotient group actions**: for a normal subgroup `N ≤ G` and a `G`-action on `X`, the
   well-defined action of `G` (and hence any subgroup `H ≤ G`) on the `N`-orbit space
   `Quotient (orbitRel N X)` via `g • [x]_N = [g • x]_N` (`MulAction.quotientSMul` and the
   `MulAction.QuotientOrbit`-scoped instance `MulAction.instMulActionQuotientOrbitRel`).
3. **Orbit reduction under factorizations**: when `G = N H` (bridged from `N ⊔ H = ⊤`, internal
   semidirect complements `N.IsComplement' H`, and external semidirect products `N ⋊[φ] H`), two
   points `x, y : X` lie in the same `G`-orbit if and only if `[h • x]_N = [y]_N` (equivalently
   `cf (h • x) = cf y`) for some `h ∈ H`, with symmetric inversion equivalence.
4. **Concrete witnesses**: absolute value `abs : ℤ → ℤ` as a canonical form for the `ℤˣ`-orbit
   relation on `ℤ`, and the alternating-kernel complement `(Equiv.Perm.sign).ker ⊔ zpowers
   (Equiv.swap 0 1) = ⊤` acting nontrivially on `(ker sign)`-orbits of `Equiv.Perm (Fin 3)`.

## Main declarations

- Canonical forms: `MulAction.IsCanonicalForm`, `MulAction.IsCanonicalForm.idempotent`,
  `MulAction.IsCanonicalForm.mk_eq_mk_iff`, `MulAction.IsCanonicalForm.mk_canonical`.
- Quotient actions: `MulAction.quotientSMul`, `MulAction.quotientSMul_def`,
  `MulAction.quotientSMul_mk`, `MulAction.instMulActionQuotientOrbitRel`,
  `MulAction.smul_quotient_mk`, `MulAction.subgroup_smul_quotient_mk`,
  `MulAction.exists_smul_eq_iff_exists_quotient_smul_eq`,
  `MulAction.exists_smul_eq_iff_exists_canonicalForm_eq`,
  `MulAction.quotient_smul_eq_iff_inv_smul_eq`,
  `MulAction.canonicalForm_smul_eq_iff_inv_smul_eq`.
- Factorization bridges: `MulAction.exists_mul_mem_of_sup_eq_top`,
  `MulAction.exists_smul_eq_iff_exists_quotient_smul_eq_of_sup_eq_top`,
  `MulAction.exists_mul_mem_of_isComplement'`,
  `MulAction.exists_smul_eq_iff_exists_quotient_smul_eq_of_isComplement'`,
  `MulAction.normal_range_inl_semidirectProduct`, `MulAction.exists_mul_mem_semidirectProduct`,
  `MulAction.exists_smul_eq_iff_exists_quotient_smul_eq_semidirectProduct`.
- Concrete witnesses: `MulAction.isCanonicalForm_abs_int`,
  `MulAction.permThreeSignKer_sup_swap_eq_top`.
-/

public section

namespace MulAction

section CanonicalForm

/-- A canonical form for a setoid `s` on `X` is a map `cf : X → X` sending every element into its
own equivalence class (`s.r (cf x) x`) and equating elements iff they are `s`-equivalent. -/
class IsCanonicalForm {X : Type*} (s : Setoid X) (cf : X → X) : Prop where
  /-- Every element is equivalent under `s` to its canonical form. -/
  equiv_self : ∀ x : X, s.r (cf x) x
  /-- Two elements have the same canonical form iff they are equivalent under `s`. -/
  eq_iff : ∀ x y : X, cf x = cf y ↔ s.r x y

/-- A canonical form is idempotent: applying `cf` twice equals applying `cf` once. -/
theorem IsCanonicalForm.idempotent {X : Type*} {s : Setoid X} {cf : X → X}
    [IsCanonicalForm s cf] (x : X) : cf (cf x) = cf x :=
  (IsCanonicalForm.eq_iff (s := s) (cf := cf) (cf x) x).mpr (IsCanonicalForm.equiv_self x)

/-- Two elements represent the same `s`-quotient class iff their canonical forms are equal. -/
theorem IsCanonicalForm.mk_eq_mk_iff {X : Type*} {s : Setoid X} {cf : X → X}
    [IsCanonicalForm s cf] (x y : X) :
    Quotient.mk s x = Quotient.mk s y ↔ cf x = cf y :=
  Quotient.eq.trans (IsCanonicalForm.eq_iff (s := s) (cf := cf) x y).symm

/-- Applying `cf` does not change the `s`-quotient class. -/
theorem IsCanonicalForm.mk_canonical {X : Type*} {s : Setoid X} {cf : X → X}
    [IsCanonicalForm s cf] (x : X) :
    Quotient.mk s (cf x) = Quotient.mk s x :=
  Quotient.sound (IsCanonicalForm.equiv_self x)

end CanonicalForm

section QuotientAction

variable {G : Type*} [Group G] {X : Type*} [MulAction G X]

/-- Action of a group element `g : G` on the `N`-orbit space `Quotient (orbitRel N X)` for a
normal subgroup `N ≤ G`, defined on representatives by `x ↦ g • x` and well-defined via
`g • (n • x) = (g * n * g⁻¹) • (g • x)`. -/
def quotientSMul (N : Subgroup G) [N.Normal] (g : G) :
    Quotient (orbitRel N X) → Quotient (orbitRel N X) :=
  Quotient.map' (g • ·) fun x y hxy ↦ by
    obtain ⟨n, rfl⟩ := hxy
    refine ⟨⟨g * (n : G) * g⁻¹, Subgroup.Normal.conj_mem (n : G) n.2 g⟩, ?_⟩
    change (g * (n : G) * g⁻¹) • (g • y) = g • ((n : G) • y)
    rw [mul_smul, mul_smul, inv_smul_smul]

/-- Representative evaluation formula for `MulAction.quotientSMul`. -/
@[simp, grind =]
theorem quotientSMul_mk (N : Subgroup G) [N.Normal] (g : G) (x : X) :
    quotientSMul N g (Quotient.mk (orbitRel N X) x) = Quotient.mk (orbitRel N X) (g • x) := by
  rfl

/-- Every normal subgroup `N ≤ G` induces a canonical group action of `G` (and hence of every
subgroup `H ≤ G` via `Subgroup.mulAction`) on the `N`-orbit quotient `Quotient (orbitRel N X)`.
Scoped under `MulAction.QuotientOrbit` to avoid polluting global `MulAction` synthesis. -/
@[instance_reducible]
def instMulActionQuotientOrbitRel (N : Subgroup G) [N.Normal] :
    MulAction G (Quotient (orbitRel N X)) where
  smul := quotientSMul N
  one_smul q := by
    induction q using Quotient.inductionOn' with
    | h x => exact congrArg (Quotient.mk _) (one_smul G x)
  mul_smul g₁ g₂ q := by
    induction q using Quotient.inductionOn' with
    | h x => exact congrArg (Quotient.mk _) (mul_smul g₁ g₂ x)

scoped[MulAction.QuotientOrbit] attribute [instance] instMulActionQuotientOrbitRel
open scoped MulAction.QuotientOrbit

/-- Definitional unfolding of scalar multiplication on `Quotient (orbitRel N X)`. -/
theorem quotientSMul_def (N : Subgroup G) [N.Normal] (g : G) (q : Quotient (orbitRel N X)) :
    g • q = quotientSMul N g q := by
  rfl

/-- Applying `g : G` to a quotient class `Quotient.mk (orbitRel N X) x` multiplies the
representative by `g`. -/
theorem smul_quotient_mk (N : Subgroup G) [N.Normal] (g : G) (x : X) :
    g • Quotient.mk (orbitRel N X) x = Quotient.mk (orbitRel N X) (g • x) := by
  rfl

/-- Applying a subgroup element `h : H` to a quotient class `Quotient.mk (orbitRel N X) x`
multiplies the representative by `(h : G)`. -/
theorem subgroup_smul_quotient_mk (N : Subgroup G) [N.Normal] {H : Subgroup G} (h : H) (x : X) :
    h • Quotient.mk (orbitRel N X) x = Quotient.mk (orbitRel N X) ((h : G) • x) := by
  rfl

/-- Orbit equivalence under a group `G` reduces to orbit equivalence on `N`-orbits under any
subgroup `H ≤ G` satisfying `G = NH`: `(∃ g : G, g • x = y) ↔ ∃ h : H, h • [x]_N = [y]_N`. -/
theorem exists_smul_eq_iff_exists_quotient_smul_eq {N H : Subgroup G} [N.Normal]
    (hNH : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, g = n * h) (x y : X) :
    (∃ g : G, g • x = y) ↔
      ∃ h : H, h • Quotient.mk (orbitRel N X) x = Quotient.mk (orbitRel N X) y := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨n, hn, h, hh, rfl⟩ := hNH g
    refine ⟨⟨h, hh⟩, Quotient.sound ⟨⟨n⁻¹, N.inv_mem hn⟩, ?_⟩⟩
    change n⁻¹ • ((n * h) • x) = h • x
    rw [mul_smul, inv_smul_smul]
  · rintro ⟨h, hh⟩
    obtain ⟨n, hn⟩ := Quotient.exact hh
    refine ⟨(n : G)⁻¹ * (h : G), ?_⟩
    have hny : (n : G) • y = (h : G) • x := hn
    rw [mul_smul, ← hny, inv_smul_smul]

/-- Given a canonical form `cf` for `N`-orbits and `G = NH`, two points `x, y : X` lie in the
same `G`-orbit iff `cf ((h : G) • x) = cf y` for some `h : H`. -/
theorem exists_smul_eq_iff_exists_canonicalForm_eq {N H : Subgroup G} [N.Normal]
    (hNH : ∀ g : G, ∃ n ∈ N, ∃ h ∈ H, g = n * h)
    {cf : X → X} [IsCanonicalForm (orbitRel N X) cf] (x y : X) :
    (∃ g : G, g • x = y) ↔ ∃ h : H, cf ((h : G) • x) = cf y := by
  rw [exists_smul_eq_iff_exists_quotient_smul_eq hNH]
  exact exists_congr fun h ↦ by
    rw [subgroup_smul_quotient_mk, IsCanonicalForm.mk_eq_mk_iff (s := orbitRel N X) (cf := cf)]

/-- Symmetry of the quotient action equation: `h • [x]_N = [y]_N ↔ h⁻¹ • [y]_N = [x]_N`. -/
theorem quotient_smul_eq_iff_inv_smul_eq (N : Subgroup G) [N.Normal] {H : Subgroup G}
    (h : H) (x y : X) :
    h • Quotient.mk (orbitRel N X) x = Quotient.mk (orbitRel N X) y ↔
      h⁻¹ • Quotient.mk (orbitRel N X) y = Quotient.mk (orbitRel N X) x := by
  rw [inv_smul_eq_iff, eq_comm]

/-- Canonical-form version of `quotient_smul_eq_iff_inv_smul_eq`. -/
theorem canonicalForm_smul_eq_iff_inv_smul_eq (N : Subgroup G) [N.Normal] {H : Subgroup G}
    {cf : X → X} [IsCanonicalForm (orbitRel N X) cf] (h : H) (x y : X) :
    cf ((h : G) • x) = cf y ↔ cf (((h⁻¹ : H) : G) • y) = cf x := by
  have hq := quotient_smul_eq_iff_inv_smul_eq (X := X) N h x y
  rw [subgroup_smul_quotient_mk, subgroup_smul_quotient_mk,
    IsCanonicalForm.mk_eq_mk_iff (s := orbitRel N X) (cf := cf),
    IsCanonicalForm.mk_eq_mk_iff (s := orbitRel N X) (cf := cf)] at hq
  exact hq

end QuotientAction

section Bridges

open scoped MulAction.QuotientOrbit

variable {G : Type*} [Group G]

/-- Bridge from `N ⊔ H = ⊤` (with `N.Normal`) to the factorization hypothesis `G = N H`. -/
theorem exists_mul_mem_of_sup_eq_top {N H : Subgroup G} [N.Normal]
    (hNH : N ⊔ H = ⊤) (g : G) :
    ∃ n ∈ N, ∃ h ∈ H, g = n * h := by
  have hle : H ≤ Subgroup.normalizer (N : Set G) := by
    rw [Subgroup.normalizer_eq_top]
    exact le_top
  have hg : g ∈ ((N ⊔ H : Subgroup G) : Set G) := by rw [hNH]; exact Set.mem_univ g
  rw [Subgroup.coe_mul_of_right_le_normalizer_left N H hle, Set.mem_mul] at hg
  obtain ⟨n, hn, h, hh, rfl⟩ := hg
  exact ⟨n, hn, h, hh, rfl⟩

/-- Orbit-reduction equivalence specialized to `N ⊔ H = ⊤` with `[N.Normal]`. -/
theorem exists_smul_eq_iff_exists_quotient_smul_eq_of_sup_eq_top {N H : Subgroup G} [N.Normal]
    (hNH : N ⊔ H = ⊤) {X : Type*} [MulAction G X] (x y : X) :
    (∃ g : G, g • x = y) ↔
      ∃ h : H, h • Quotient.mk (orbitRel N X) x = Quotient.mk (orbitRel N X) y :=
  exists_smul_eq_iff_exists_quotient_smul_eq (exists_mul_mem_of_sup_eq_top hNH) x y

/-- Bridge from an internal semidirect-product complement `N.IsComplement' H` to `G = N H`. -/
theorem exists_mul_mem_of_isComplement' {N H : Subgroup G}
    (hNH : N.IsComplement' H) (g : G) :
    ∃ n ∈ N, ∃ h ∈ H, g = n * h := by
  obtain ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, hmul, -⟩ := hNH.existsUnique g
  exact ⟨n, hn, h, hh, hmul.symm⟩

/-- Orbit-reduction equivalence for an internal semidirect product `N.IsComplement' H` with
`[N.Normal]`. -/
theorem exists_smul_eq_iff_exists_quotient_smul_eq_of_isComplement' {N H : Subgroup G} [N.Normal]
    (hNH : N.IsComplement' H) {X : Type*} [MulAction G X] (x y : X) :
    (∃ g : G, g • x = y) ↔
      ∃ h : H, h • Quotient.mk (orbitRel N X) x = Quotient.mk (orbitRel N X) y :=
  exists_smul_eq_iff_exists_quotient_smul_eq (exists_mul_mem_of_isComplement' hNH) x y

/-- The left factor `inl.range` in an external semidirect product `N ⋊[φ] H` is normal. -/
theorem normal_range_inl_semidirectProduct {N H : Type*} [Group N] [Group H]
    (φ : H →* MulAut N) :
    (SemidirectProduct.inl : N →* N ⋊[φ] H).range.Normal := by
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]
  exact MonoidHom.normal_ker _

/-- Bridge from an external semidirect product `N ⋊[φ] H` to `G = inl.range * inr.range`. -/
theorem exists_mul_mem_semidirectProduct {N H : Type*} [Group N] [Group H]
    (φ : H →* MulAut N) (g : N ⋊[φ] H) :
    ∃ n ∈ (SemidirectProduct.inl : N →* N ⋊[φ] H).range,
      ∃ h ∈ (SemidirectProduct.inr : H →* N ⋊[φ] H).range, g = n * h :=
  ⟨SemidirectProduct.inl g.left, ⟨g.left, rfl⟩,
    SemidirectProduct.inr g.right, ⟨g.right, rfl⟩,
    (SemidirectProduct.inl_left_mul_inr_right g).symm⟩

attribute [local instance] normal_range_inl_semidirectProduct in
/-- Orbit-reduction equivalence for an external semidirect product `N ⋊[φ] H` acting on `X`. -/
theorem exists_smul_eq_iff_exists_quotient_smul_eq_semidirectProduct {N H X : Type*}
    [Group N] [Group H] {φ : H →* MulAut N} [MulAction (N ⋊[φ] H) X] (x y : X) :
    (∃ g : N ⋊[φ] H, g • x = y) ↔
      ∃ h : H,
        (SemidirectProduct.inr h : N ⋊[φ] H) •
            Quotient.mk (orbitRel (SemidirectProduct.inl : N →* N ⋊[φ] H).range X) x =
          Quotient.mk (orbitRel (SemidirectProduct.inl : N →* N ⋊[φ] H).range X) y := by
  rw [exists_smul_eq_iff_exists_quotient_smul_eq (exists_mul_mem_semidirectProduct φ)]
  exact ⟨fun ⟨⟨_, h, rfl⟩, hh⟩ ↦ ⟨h, hh⟩, fun ⟨h, hh⟩ ↦ ⟨⟨SemidirectProduct.inr h, h, rfl⟩, hh⟩⟩

end Bridges

section Witnesses

open scoped MulAction.QuotientOrbit

/-- Concrete witness that `abs : ℤ → ℤ` is a canonical form for the `ℤˣ`-orbit relation on
`ℤ`. -/
theorem isCanonicalForm_abs_int : IsCanonicalForm (orbitRel ℤˣ ℤ) abs where
  equiv_self x := by
    rcases le_or_gt 0 x with hx | hx
    · exact ⟨1, by simp [abs_of_nonneg hx]⟩
    · refine ⟨-1, ?_⟩
      change ((-1 : ℤˣ) : ℤ) * x = |x|
      simp [abs_of_neg hx]
  eq_iff x y := by
    constructor
    · intro hxy
      rcases abs_eq_abs.mp hxy with h | h
      · exact ⟨1, by simp [h]⟩
      · refine ⟨-1, ?_⟩
        change ((-1 : ℤˣ) : ℤ) * y = x
        simp [h]
    · rintro ⟨u, rfl⟩
      change |(u : ℤ) * y| = |y|
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Non-trivial quotient-action witness on `Equiv.Perm (Fin 3)`: `ker sign` is normal,
`zpowers (swap 0 1)` complements it so `(ker sign) ⊔ zpowers (swap 0 1) = ⊤`, and
`swap 0 1` acts non-trivially on the `ker sign`-orbit of `1`. -/
theorem permThreeSignKer_sup_swap_eq_top :
    (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker ⊔
        Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) = ⊤ ∧
      (⟨Equiv.swap (0 : Fin 3) 1, Subgroup.mem_zpowers _⟩ :
          ↥(Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))) •
        Quotient.mk (orbitRel (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker
          (Equiv.Perm (Fin 3))) 1 ≠
        Quotient.mk (orbitRel (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker
          (Equiv.Perm (Fin 3))) 1 := by
  refine ⟨top_unique fun σ _ ↦ ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
    · exact Subgroup.mem_sup_left hsign
    · have hker : σ * Equiv.swap (0 : Fin 3) 1 ∈
          (Equiv.Perm.sign : Equiv.Perm (Fin 3) →* ℤˣ).ker := by
        rw [MonoidHom.mem_ker, map_mul, hsign, Equiv.Perm.sign_swap (by decide)]; simp
      rw [show σ = (σ * Equiv.swap (0 : Fin 3) 1) * Equiv.swap (0 : Fin 3) 1 by simp [mul_assoc]]
      exact Subgroup.mul_mem_sup hker (Subgroup.mem_zpowers _)
  · intro heq
    rw [subgroup_smul_quotient_mk, Quotient.eq] at heq
    obtain ⟨n, hn⟩ := heq
    have hmul : (n : Equiv.Perm (Fin 3)) = Equiv.swap (0 : Fin 3) 1 := by
      simpa [Subgroup.smul_def, smul_eq_mul] using hn
    have hsign := congrArg Equiv.Perm.sign hmul
    rw [MonoidHom.mem_ker.mp n.2, Equiv.Perm.sign_swap (by decide)] at hsign
    exact absurd hsign (by decide)

end Witnesses

end MulAction
