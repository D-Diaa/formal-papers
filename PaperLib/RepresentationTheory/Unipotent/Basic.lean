module

public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Unipotent
public import TauCeti.RepresentationTheory.BaseChange

import TauCeti.Data.ZMod.Two
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.LinearAlgebra.Dual.Exp
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Kolchin
import TauCeti.LinearAlgebra.End.Prod
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.LinearAlgebra.LinearMap.BaseChange
import TauCeti.LinearAlgebra.Quotient.Nilpotent
import TauCeti.LinearAlgebra.Trace.Nilpotent
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Unipotent.Quotient

/-!
# Unipotent Representations, Functorial Closure, and Spectral Invariants

This module develops the domain-agnostic representation theory of unipotent monoid and group
representations across semirings, rings, commutative rings, and fields:

1. **Core unipotency predicate (`Representation.IsUnipotent`)**: $\rho(g) - 1$ is nilpotent for
   every $g \in G$, matching `LinearMap.GeneralLinearGroup.IsUnipotent` on `ρ.asGroupHom g`.
2. **Restriction, transport, subrepresentations, quotients, and extensions**: pullback along
   monoid homomorphisms, transport across `IntertwiningMap`s and `Representation.Equiv`, and
   short-exact closure (`isUnipotent_iff_subrepresentation_and_quotient`).
3. **Monoidal, contragredient, `linHom`, and base-change closure**: products, finite external
   direct sums, tensor products, contragredients (with field reflection), conjugation `linHom`,
   and scalar extension with faithfully flat descent (`isUnipotent_baseChange_iff`).
4. **Spectral, character, `charpoly`, and rigidity**: maximal generalized $1$-eigenspace,
   eigenvalue-$1$ rigidity, reduced finite-free `charpoly` $(X - 1)^d$, determinant $1$,
   trace/character rank formulas, rank-one triviality, and Kolchin irreducible/semisimple rigidity.
5. **Non-vacuity and sharpness witnesses**: the infinite-order shear `intShearRep` on $R \times R$
   and the coordinate swap `zmodTwoSwapRep` of `Multiplicative (ZMod 2)`.

## Main declarations

- `Representation.IsUnipotent`, `Representation.isUnipotent_iff`,
  `Representation.IsUnipotent.isNilpotent_sub_one`,
  `Representation.isUnipotent_iff_forall_asGroupHom`.
- `Representation.IsUnipotent.comp`, `Representation.isUnipotent_comp_surjective_iff`,
  `Representation.IntertwiningMap.isUnipotent_of_injective`,
  `Representation.IntertwiningMap.isUnipotent_of_surjective`,
  `Representation.Equiv.isUnipotent_iff`,
  `Representation.IsUnipotent.subrepresentation`, `Representation.IsUnipotent.quotient`,
  `Representation.isUnipotent_of_subrepresentation_of_quotient`,
  `Representation.isUnipotent_iff_subrepresentation_and_quotient`.
- `Representation.isUnipotent_prod_iff`, `Representation.isUnipotent_directSum_iff`,
  `Representation.IsUnipotent.tprod`, `Representation.IsUnipotent.dual`,
  `Representation.isUnipotent_dual_iff`, `Representation.IsUnipotent.linHom`,
  `Representation.IsUnipotent.baseChange`, `Representation.isUnipotent_baseChange_iff`.
- `Representation.IsUnipotent.maxGenEigenspace_one_eq_top`,
  `Representation.IsUnipotent.eigenvalue_eq_one`,
  `Representation.isUnipotent_iff_forall_charpoly_eq`,
  `Representation.IsUnipotent.det_apply`, `Representation.IsUnipotent.trace_apply`,
  `Representation.IsUnipotent.character_apply`,
  `Representation.IsUnipotent.eq_trivial_of_finrank_eq_one`,
  `Representation.IsIrreducible.eq_trivial_of_isUnipotent`,
  `Representation.IsIrreducible.finrank_eq_one_of_isUnipotent`,
  `Representation.isSemisimpleRepresentation_iff_eq_trivial_of_isUnipotent`.
- `Representation.intShearRep`, `Representation.intShearRep_ne_trivial`,
  `Representation.trace_intShearRep_apply`,
  `Representation.not_isSemisimpleRepresentation_intShearRep`, `Representation.zmodTwoSwapRep`,
  `Representation.isUnipotent_zmodTwoSwapRep_iff`, `Representation.not_isUnipotent_zmodTwoSwapRep`,
  `Representation.exists_isUnipotent_and_ne_trivial`, `Representation.exists_not_isUnipotent`.
-/

public section

open scoped DirectSum TensorProduct Polynomial

namespace Representation

/-! ### 1. Core Unipotency Predicate -/

section Defs

variable {R G V : Type*} [Semiring R] [Monoid G] [AddCommGroup V] [Module R V]

/-- A linear representation $\rho : G \to \mathrm{End}_R(V)$ is *unipotent* if for every
$g \in G$, the endomorphism $\rho(g) - 1 \in \mathrm{End}_R(V)$ is nilpotent. -/
class IsUnipotent (ρ : Representation R G V) : Prop where
  /-- Every representing operator differs from the identity by a nilpotent endomorphism. -/
  out : ∀ g : G, IsNilpotent (ρ g - 1)

/-- Characterization of `Representation.IsUnipotent`: a representation $\rho$ is unipotent if and
only if $\rho(g) - 1$ is nilpotent for every $g \in G$. -/
@[grind =]
theorem isUnipotent_iff (ρ : Representation R G V) :
    ρ.IsUnipotent ↔ ∀ g : G, IsNilpotent (ρ g - 1) :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- For a unipotent representation $\rho$, every difference operator $\rho(g) - 1$ is nilpotent. -/
theorem IsUnipotent.isNilpotent_sub_one (ρ : Representation R G V) [ρ.IsUnipotent] (g : G) :
    IsNilpotent (ρ g - 1) :=
  IsUnipotent.out g

/-- Every representation satisfying `Representation.IsTrivial` is unipotent. -/
instance instIsUnipotentOfIsTrivial (ρ : Representation R G V) [ρ.IsTrivial] : ρ.IsUnipotent where
  out g := by
    rw [isTrivial_def ρ g, Module.End.one_eq_id, sub_self]
    exact IsNilpotent.zero

/-- Any representation on a subsingleton module is unipotent. -/
instance instIsUnipotentOfSubsingletonRight (ρ : Representation R G V) [Subsingleton V] :
    ρ.IsUnipotent := ⟨fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩

/-- Any representation of a subsingleton monoid is unipotent. -/
instance instIsUnipotentOfSubsingletonLeft (ρ : Representation R G V) [Subsingleton G] :
    ρ.IsUnipotent := ⟨fun g ↦ by rw [Subsingleton.elim g 1, map_one, sub_self]; exact .zero⟩

end Defs

section GroupBridge

variable {R G V : Type*} [CommSemiring R] [Group G] [AddCommGroup V] [Module R V]

/-- A group representation $\rho : G \to \mathrm{End}_R(V)$ is unipotent if and only if every
image automorphism $\rho^\times(g) \in \mathrm{GL}_R(V)$ satisfies
`LinearMap.GeneralLinearGroup.IsUnipotent`. -/
theorem isUnipotent_iff_forall_asGroupHom (ρ : Representation R G V) :
    ρ.IsUnipotent ↔ ∀ g : G, LinearMap.GeneralLinearGroup.IsUnipotent (ρ.asGroupHom g) := by
  rw [isUnipotent_iff]; exact forall_congr' fun g ↦ by
    rw [LinearMap.GeneralLinearGroup.isUnipotent_def, asGroupHom_apply]

/-- For a unipotent group representation $\rho$, each automorphism `ρ.asGroupHom g` is unipotent
in $\mathrm{GL}_R(V)$. -/
theorem IsUnipotent.asGroupHom (ρ : Representation R G V) [ρ.IsUnipotent] (g : G) :
    LinearMap.GeneralLinearGroup.IsUnipotent (ρ.asGroupHom g) :=
  (isUnipotent_iff_forall_asGroupHom ρ).mp ‹_› g

end GroupBridge

/-! ### 2. Restriction, Equivariant Transport, Subrepresentations, Quotients, and Extensions -/

section Comp

variable {R G H V : Type*} [Semiring R] [Monoid G] [Monoid H] [AddCommGroup V] [Module R V]

/-- Pulling back a unipotent representation along a monoid homomorphism $f : H \to G$ yields a
unipotent representation of $H$. -/
theorem IsUnipotent.comp (ρ : Representation R G V) [ρ.IsUnipotent] (f : H →* G) :
    IsUnipotent (ρ.comp f) :=
  ⟨fun h ↦ IsUnipotent.isNilpotent_sub_one ρ (f h)⟩

/-- Restriction of a unipotent representation to a submonoid $S \le G$ is unipotent. -/
instance instIsUnipotentCompSubmonoidSubtype (ρ : Representation R G V) [ρ.IsUnipotent]
    (S : Submonoid G) : IsUnipotent (ρ.comp S.subtype) :=
  IsUnipotent.comp ρ S.subtype

/-- Along a surjective monoid homomorphism $f : H \to G$, the pulled-back representation
$\rho \circ f$ is unipotent if and only if $\rho$ is unipotent. -/
@[simp]
theorem isUnipotent_comp_surjective_iff (ρ : Representation R G V) {f : H →* G}
    (hf : Function.Surjective f) : IsUnipotent (ρ.comp f) ↔ ρ.IsUnipotent := by
  refine ⟨fun ⟨hcomp⟩ ↦ ⟨fun g ↦ ?_⟩, fun hρ ↦ @IsUnipotent.comp _ _ _ _ _ _ _ _ _ ρ hρ f⟩
  obtain ⟨h, rfl⟩ := hf g
  exact hcomp h

end Comp

section SubgroupComp

variable {R G V : Type*} [Semiring R] [Group G] [AddCommGroup V] [Module R V]

/-- Restriction of a unipotent group representation to a subgroup $H \le G$ is unipotent. -/
instance instIsUnipotentCompSubgroupSubtype (ρ : Representation R G V) [ρ.IsUnipotent]
    (H : Subgroup G) : IsUnipotent (ρ.comp H.subtype) :=
  IsUnipotent.comp ρ H.subtype

end SubgroupComp

section Intertwining

variable {R G V W : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {ρ : Representation R G V} {σ : Representation R G W}

private lemma map_sub_one_pow_apply (f : IntertwiningMap ρ σ) (g : G) (n : ℕ) (v : V) :
    f (((ρ g - 1) ^ n) v) = ((σ g - 1) ^ n) (f v) := by
  induction n generalizing v with
  | zero => simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih ((ρ g - 1) v)]
    simp [f.isIntertwining]

/-- If $\varphi \in \mathrm{Hom}_G(V, W)$ is an injective intertwining map and $\sigma$ is
unipotent, then $\rho$ is unipotent. -/
theorem IntertwiningMap.isUnipotent_of_injective [σ.IsUnipotent] (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) : ρ.IsUnipotent := by
  refine ⟨fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := IsUnipotent.isNilpotent_sub_one σ g
  refine ⟨n, LinearMap.ext fun v ↦ hf ?_⟩
  rw [LinearMap.zero_apply, map_zero, map_sub_one_pow_apply f g n v, hn, LinearMap.zero_apply]

/-- If $\varphi \in \mathrm{Hom}_G(V, W)$ is a surjective intertwining map and $\rho$ is
unipotent, then $\sigma$ is unipotent. -/
theorem IntertwiningMap.isUnipotent_of_surjective [ρ.IsUnipotent] (f : IntertwiningMap ρ σ)
    (hf : Function.Surjective f) : σ.IsUnipotent := by
  refine ⟨fun g ↦ ?_⟩
  obtain ⟨n, hn⟩ := IsUnipotent.isNilpotent_sub_one ρ g
  refine ⟨n, LinearMap.ext fun w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hf w
  rw [LinearMap.zero_apply, ← map_sub_one_pow_apply f g n v, hn, LinearMap.zero_apply, map_zero]

/-- Equivalent representations over a ring are simultaneously unipotent or non-unipotent. -/
theorem Equiv.isUnipotent_iff (e : ρ.Equiv σ) : ρ.IsUnipotent ↔ σ.IsUnipotent :=
  ⟨fun _ ↦ e.toIntertwiningMap.isUnipotent_of_surjective e.surjective,
   fun _ ↦ e.toIntertwiningMap.isUnipotent_of_injective e.injective⟩

end Intertwining

section Subquotient

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]

/-- For a unipotent representation $\rho$ over a ring $R$ and any $G$-invariant submodule
$P \le V$, the restricted subrepresentation `ρ.subrepresentation P hP` is unipotent. -/
theorem IsUnipotent.subrepresentation (ρ : Representation R G V) [ρ.IsUnipotent]
    (P : Submodule R V) (hP : ∀ g, P ≤ P.comap (ρ g)) :
    (ρ.subrepresentation P hP).IsUnipotent := by
  let S : Subrepresentation ρ := ⟨P, fun g _ hv ↦ hP g hv⟩
  exact S.subtype.isUnipotent_of_injective S.subtype_injective

/-- Every bundled `Subrepresentation` of a unipotent representation over a ring is unipotent. -/
instance instIsUnipotentSubrepresentationToRepresentation (ρ : Representation R G V)
    [ρ.IsUnipotent] (S : Subrepresentation ρ) : S.toRepresentation.IsUnipotent :=
  S.subtype.isUnipotent_of_injective S.subtype_injective

/-- Instance form of `IsUnipotent.subrepresentation` on `ρ.subrepresentation P hP`. -/
instance instIsUnipotentSubrepresentation (ρ : Representation R G V) [ρ.IsUnipotent]
    (P : Submodule R V) (hP : ∀ g, P ≤ P.comap (ρ g)) :
    (ρ.subrepresentation P hP).IsUnipotent :=
  IsUnipotent.subrepresentation ρ P hP

/-- For a unipotent representation $\rho$ over a ring $R$ and any $G$-invariant submodule
$P \le V$, the quotient representation `ρ.quotient P hP` on $V / P$ is unipotent. -/
theorem IsUnipotent.quotient (ρ : Representation R G V) [ρ.IsUnipotent]
    (P : Submodule R V) (hP : ∀ g, P ≤ P.comap (ρ g)) :
    (ρ.quotient P hP).IsUnipotent :=
  ⟨fun g ↦ ρ.isNilpotent_quotient_sub_one P hP (IsUnipotent.isNilpotent_sub_one ρ g)⟩

/-- For any `S : Subrepresentation ρ` of a unipotent representation, `S.quotient` is unipotent. -/
instance instIsUnipotentSubrepresentationQuotient (ρ : Representation R G V) [ρ.IsUnipotent]
    (S : Subrepresentation ρ) : S.quotient.IsUnipotent :=
  IsUnipotent.quotient ρ S.toSubmodule (fun g _ hv ↦ S.apply_mem_toSubmodule g hv)

/-- Instance form of `IsUnipotent.quotient` on `ρ.quotient P hP`. -/
instance instIsUnipotentQuotient (ρ : Representation R G V) [ρ.IsUnipotent]
    (P : Submodule R V) (hP : ∀ g, P ≤ P.comap (ρ g)) :
    (ρ.quotient P hP).IsUnipotent :=
  IsUnipotent.quotient ρ P hP

/-- Extension closure of unipotent representations: if $P \le V$ is a $G$-invariant submodule such
that both `ρ.subrepresentation P hP` and `ρ.quotient P hP` are unipotent, then $\rho$ is
unipotent. -/
theorem isUnipotent_of_subrepresentation_of_quotient (ρ : Representation R G V)
    (P : Submodule R V) (hP : ∀ g, P ≤ P.comap (ρ g))
    (hsub : (ρ.subrepresentation P hP).IsUnipotent)
    (hquot : (ρ.quotient P hP).IsUnipotent) : ρ.IsUnipotent := by
  refine ⟨fun g ↦ ?_⟩
  have hinv : P ≤ P.comap (ρ g - 1) := fun x hx ↦ P.sub_mem (hP g hx) hx
  have hres : (ρ g - 1).restrict hinv = (ρ.subrepresentation P hP) g - 1 := by
    ext x; simp [subrepresentation_apply]
  refine P.isNilpotent_of_isNilpotent_restrict_of_isNilpotent_mapQ (ρ g - 1) hinv ?_ ?_
  · rw [hres]; exact @IsUnipotent.isNilpotent_sub_one _ _ _ _ _ _ _ _ hsub g
  · have hq := @IsUnipotent.isNilpotent_sub_one _ _ _ _ _ _ _ _ hquot g
    rwa [ρ.quotient_sub_one_eq_mapQ P hP g] at hq

/-- Two-way short-exact criterion: over any ring $R$, $\rho$ is unipotent on $V$ if and only if
both `ρ.subrepresentation P hP` on $P$ and `ρ.quotient P hP` on $V / P$ are unipotent. -/
theorem isUnipotent_iff_subrepresentation_and_quotient (ρ : Representation R G V)
    (P : Submodule R V) (hP : ∀ g, P ≤ P.comap (ρ g)) :
    ρ.IsUnipotent ↔ (ρ.subrepresentation P hP).IsUnipotent ∧ (ρ.quotient P hP).IsUnipotent :=
  ⟨fun _ ↦ ⟨IsUnipotent.subrepresentation ρ P hP, IsUnipotent.quotient ρ P hP⟩,
   fun ⟨hs, hq⟩ ↦ isUnipotent_of_subrepresentation_of_quotient ρ P hP hs hq⟩

end Subquotient

/-! ### 3. Monoidal, Contragredient, Internal Hom, and Base-Change Closure -/

section ProdDirectSum

variable {R G : Type*} [Semiring R] [Monoid G]

section Prod

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- For representations $\rho_1$ on $V_1$ and $\rho_2$ on $V_2$ over any semiring $R$, the product
representation $\rho_1 \times \rho_2$ on $V_1 \times V_2$ is unipotent if and only if both
$\rho_1$ and $\rho_2$ are unipotent. -/
@[simp]
theorem isUnipotent_prod_iff (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂) :
    (ρ₁.prod ρ₂).IsUnipotent ↔ ρ₁.IsUnipotent ∧ ρ₂.IsUnipotent := by
  have hsub (g : G) : (ρ₁.prod ρ₂) g - 1 = (ρ₁ g - 1).prodMap (ρ₂ g - 1) := by
    change (ρ₁ g).prodMap (ρ₂ g) - 1 = _
    simpa [LinearMap.prodMapRingHom_apply] using
      (map_sub (LinearMap.prodMapRingHom R V₁ V₂) (ρ₁ g, ρ₂ g) 1).symm
  have hpow (g : G) (n : ℕ) :
      ((ρ₁.prod ρ₂) g - 1) ^ n = ((ρ₁ g - 1) ^ n).prodMap ((ρ₂ g - 1) ^ n) := by
    rw [hsub]
    exact (map_pow (LinearMap.prodMapRingHom R V₁ V₂) (ρ₁ g - 1, ρ₂ g - 1) n).symm
  refine ⟨fun ⟨h⟩ ↦ ⟨⟨fun g ↦ ?_⟩, ⟨fun g ↦ ?_⟩⟩,
    fun ⟨⟨h₁⟩, ⟨h₂⟩⟩ ↦ ⟨fun g ↦ hsub g ▸ (h₁ g).prodMap (h₂ g)⟩⟩
  · obtain ⟨n, hn⟩ := h g
    rw [hpow] at hn
    exact ⟨n, LinearMap.ext fun v₁ ↦ congrArg Prod.fst (LinearMap.congr_fun hn (v₁, 0))⟩
  · obtain ⟨n, hn⟩ := h g
    rw [hpow] at hn
    exact ⟨n, LinearMap.ext fun v₂ ↦ congrArg Prod.snd (LinearMap.congr_fun hn (0, v₂))⟩

/-- The binary product of unipotent representations over any semiring is unipotent. -/
instance instIsUnipotentProd (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂)
    [ρ₁.IsUnipotent] [ρ₂.IsUnipotent] : (ρ₁.prod ρ₂).IsUnipotent :=
  (isUnipotent_prod_iff ρ₁ ρ₂).mpr ⟨‹_›, ‹_›⟩

end Prod

section DirectSum

variable {ι : Type*} {V : ι → Type*} [(i : ι) → AddCommGroup (V i)] [(i : ι) → Module R (V i)]

private lemma directSumLmap_sub_one_pow (f : (i : ι) → Module.End R (V i))
    (n : ℕ) :
    ((DirectSum.lmap f : Module.End R (⨁ i, V i)) - 1) ^ n =
      DirectSum.lmap (fun i ↦ (f i - 1) ^ n) := by
  classical
  induction n with
  | zero => ext i v; simp [Module.End.one_eq_id]
  | succ n ih => rw [pow_succ, ih]; ext i v; simp [pow_succ, Module.End.mul_eq_comp,
      Module.End.one_eq_id]

/-- Over any semiring $R$ and finite index type $\iota$, the external direct sum
`Representation.directSum ρ` on $\bigoplus_{i \in \iota} V_i$ is unipotent if and only if every
summand $\rho_i$ is unipotent. -/
@[simp]
theorem isUnipotent_directSum_iff [Finite ι] (ρ : (i : ι) → Representation R G (V i)) :
    (Representation.directSum ρ).IsUnipotent ↔ ∀ i, (ρ i).IsUnipotent := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun ⟨h⟩ i ↦ ⟨fun g ↦ ?_⟩, fun hall ↦ ⟨fun g ↦ ?_⟩⟩
  · obtain ⟨n, hn⟩ := h g
    rw [directSum_apply, directSumLmap_sub_one_pow] at hn
    refine ⟨n, LinearMap.ext fun v ↦ DirectSum.of_injective i ?_⟩
    have hv := LinearMap.congr_fun hn (DirectSum.lof R ι V i v)
    rw [DirectSum.lmap_lof, LinearMap.zero_apply] at hv
    exact hv.trans (map_zero (DirectSum.of V i)).symm
  · choose n hn using fun i ↦ (hall i).out g
    refine ⟨Finset.univ.sup n, ?_⟩
    rw [directSum_apply, directSumLmap_sub_one_pow]
    apply DirectSum.linearMap_ext; intro i; ext v
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.lmap_lof, LinearMap.zero_apply,
      pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hn i),
      LinearMap.zero_apply, map_zero]

/-- A finite external direct sum of unipotent representations over any semiring is unipotent. -/
instance instIsUnipotentDirectSum [Finite ι] (ρ : (i : ι) → Representation R G (V i))
    [∀ i, (ρ i).IsUnipotent] : (Representation.directSum ρ).IsUnipotent :=
  (isUnipotent_directSum_iff ρ).mpr inferInstance

end DirectSum

end ProdDirectSum

section TensorProduct

variable {R G V₁ V₂ : Type*} [CommSemiring R] [Monoid G]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- Over a commutative semiring $R$, the tensor product $\rho_1 \otimes_R \rho_2$ of two unipotent
representations is unipotent. -/
theorem IsUnipotent.tprod (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂)
    [ρ₁.IsUnipotent] [ρ₂.IsUnipotent] : (ρ₁.tprod ρ₂).IsUnipotent :=
  ⟨fun g ↦ (IsUnipotent.isNilpotent_sub_one ρ₁ g).tensorProduct_map_sub_one
    (IsUnipotent.isNilpotent_sub_one ρ₂ g)⟩

/-- Instance form of `IsUnipotent.tprod`. -/
instance instIsUnipotentTprod (ρ₁ : Representation R G V₁) (ρ₂ : Representation R G V₂)
    [ρ₁.IsUnipotent] [ρ₂.IsUnipotent] : (ρ₁.tprod ρ₂).IsUnipotent :=
  IsUnipotent.tprod ρ₁ ρ₂

end TensorProduct

section DualAndLinHom

variable {R G V W : Type*} [CommRing R] [Group G]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- Over a commutative ring $R$, the contragredient representation $\rho^\vee$ of a unipotent group
representation $\rho$ is unipotent. -/
theorem IsUnipotent.dual (ρ : Representation R G V) [ρ.IsUnipotent] : ρ.dual.IsUnipotent := by
  refine ⟨fun g ↦ ?_⟩
  have hsub : ρ.dual g - 1 = (ρ g⁻¹ - 1).dualMap := by
    ext φ v; simp [Module.End.one_eq_id, Module.Dual.transpose_apply]
  exact hsub ▸ (IsUnipotent.isNilpotent_sub_one ρ g⁻¹).dualMap

/-- Instance form of `IsUnipotent.dual`. -/
instance instIsUnipotentDual (ρ : Representation R G V) [ρ.IsUnipotent] : ρ.dual.IsUnipotent :=
  IsUnipotent.dual ρ

private lemma llcomp_pow_apply (a : Module.End R W) (m : ℕ) (f : V →ₗ[R] W) :
    ((LinearMap.llcomp R V W W a : Module.End R (V →ₗ[R] W)) ^ m) f = (a ^ m) ∘ₗ f := by
  induction m generalizing f with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.llcomp_apply', ih, pow_succ',
      Module.End.mul_eq_comp, LinearMap.comp_assoc]

private lemma lcomp_pow_apply (b : Module.End R V) (m : ℕ) (f : V →ₗ[R] W) :
    ((LinearMap.lcomp R W b : Module.End R (V →ₗ[R] W)) ^ m) f = f ∘ₗ (b ^ m) := by
  induction m generalizing f with
  | zero => simp [Module.End.one_eq_id]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, LinearMap.lcomp_apply', pow_succ',
      Module.End.mul_eq_comp, LinearMap.comp_assoc]

/-- Over a commutative ring $R$, if $\rho : G \to \mathrm{End}_R(V)$ and
$\sigma : G \to \mathrm{End}_R(W)$ are unipotent group representations, then the conjugation
representation `Representation.linHom ρ σ` on $\mathrm{Hom}_R(V, W)$ is unipotent. -/
theorem IsUnipotent.linHom (ρ : Representation R G V) (σ : Representation R G W)
    [ρ.IsUnipotent] [σ.IsUnipotent] : (Representation.linHom ρ σ).IsUnipotent := by
  refine ⟨fun g ↦ ?_⟩
  let L : Module.End R (V →ₗ[R] W) := LinearMap.llcomp R V W W (σ g - 1)
  let R' : Module.End R (V →ₗ[R] W) := LinearMap.lcomp R W (ρ g⁻¹ - 1)
  have hL : IsNilpotent L := by
    obtain ⟨m, hm⟩ := IsUnipotent.isNilpotent_sub_one σ g
    exact ⟨m, LinearMap.ext fun f ↦ by rw [llcomp_pow_apply, hm, LinearMap.zero_comp]; rfl⟩
  have hR : IsNilpotent R' := by
    obtain ⟨n, hn⟩ := IsUnipotent.isNilpotent_sub_one ρ g⁻¹
    exact ⟨n, LinearMap.ext fun f ↦ by rw [lcomp_pow_apply, hn, LinearMap.comp_zero]; rfl⟩
  have hcomm : Commute L R' := by
    rw [commute_iff_eq]; ext f v; simp [L, R', Module.End.mul_eq_comp]
  have heq : Representation.linHom ρ σ g - 1 = L + R' + L * R' := by
    ext f v
    simp only [L, R', LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp,
      linHom_apply, LinearMap.comp_apply, LinearMap.llcomp_apply', LinearMap.lcomp_apply',
      Module.End.one_eq_id, LinearMap.id_apply, map_sub]
    abel
  rw [heq]
  exact Commute.isNilpotent_add
    (((Commute.refl L).mul_right hcomm).add_left (hcomm.symm.mul_right (Commute.refl R')))
    (Commute.isNilpotent_add hcomm hL hR) (hcomm.isNilpotent_mul_left hR)

/-- Instance form of `IsUnipotent.linHom`. -/
instance instIsUnipotentLinHom (ρ : Representation R G V) (σ : Representation R G W)
    [ρ.IsUnipotent] [σ.IsUnipotent] : (Representation.linHom ρ σ).IsUnipotent :=
  IsUnipotent.linHom ρ σ

end DualAndLinHom

section DualField

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- Over a field $K$, the contragredient representation $\rho^\vee$ on $V^\vee$ is unipotent if and
only if $\rho$ is unipotent (for $V$ of arbitrary dimension). -/
@[simp]
theorem isUnipotent_dual_iff (ρ : Representation K G V) :
    ρ.dual.IsUnipotent ↔ ρ.IsUnipotent := by
  refine ⟨fun ⟨hdual⟩ ↦ ⟨fun g ↦ ?_⟩, fun _ ↦ IsUnipotent.dual ρ⟩
  obtain ⟨n, hn⟩ := hdual g⁻¹
  have hsub : ρ.dual g⁻¹ - 1 = (ρ g - 1).dualMap := by
    ext φ v; simp [Module.End.one_eq_id, Module.Dual.transpose_apply]
  rw [hsub, ← LinearMap.dualMap_pow] at hn
  refine ⟨n, by_contra fun hne ↦ ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : V, ((ρ g - 1) ^ n) v ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext hall)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K hv
  exact hφ (DFunLike.congr_fun (LinearMap.congr_fun hn φ) v)

end DualField

section BaseChange

variable {R G V : Type*} [CommSemiring R] [Monoid G] [AddCommGroup V] [Module R V]

/-- Extending scalars of a unipotent representation $\rho : G \to \mathrm{End}_R(V)$ along any
ring $R$-algebra $A$ yields a unipotent representation $A \otimes_R \rho$ on $A \otimes_R V$. -/
theorem IsUnipotent.baseChange (A : Type*) [Ring A] [Algebra R A]
    (ρ : Representation R G V) [ρ.IsUnipotent] : (ρ.baseChange A).IsUnipotent := by
  refine ⟨fun g ↦ ?_⟩
  have hbase (f : Module.End R V) : Module.End.baseChangeHom R A V f = f.baseChange A := rfl
  have h := (IsUnipotent.isNilpotent_sub_one ρ g).map (Module.End.baseChangeHom R A V)
  rw [map_sub, map_one, hbase] at h
  rwa [baseChange_apply]

/-- Instance form of `IsUnipotent.baseChange`. -/
instance instIsUnipotentBaseChange (A : Type*) [Ring A] [Algebra R A]
    (ρ : Representation R G V) [ρ.IsUnipotent] : (ρ.baseChange A).IsUnipotent :=
  IsUnipotent.baseChange A ρ

end BaseChange

section FaithfullyFlatBaseChange

variable {R A G V : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.FaithfullyFlat R A]
  [Monoid G] [AddCommGroup V] [Module R V]

/-- Faithfully flat descent for unipotency: over a faithfully flat commutative $R$-algebra $A$,
$A \otimes_R \rho$ is unipotent if and only if $\rho$ is unipotent. -/
@[simp]
theorem isUnipotent_baseChange_iff (ρ : Representation R G V) :
    (ρ.baseChange A).IsUnipotent ↔ ρ.IsUnipotent := by
  refine ⟨fun ⟨hA⟩ ↦ ⟨fun g ↦ ?_⟩, fun _ ↦ IsUnipotent.baseChange A ρ⟩
  obtain ⟨n, hn⟩ := hA g
  refine ⟨n, LinearMap.baseChange_injective (A := A) ?_⟩
  have hhom : (((ρ g - 1) ^ n).baseChange A) = (ρ.baseChange A g - 1) ^ n := by
    change Module.End.baseChangeHom R A V ((ρ g - 1) ^ n) = (ρ.baseChange A g - 1) ^ n
    rw [map_pow, map_sub, map_one, baseChange_apply]; rfl
  rw [hhom, hn, LinearMap.baseChange_zero]

end FaithfullyFlatBaseChange

/-! ### 4. Spectral, Character, Characteristic-Polynomial, and Rank-One Rigidity -/

section SpectralCommRing

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]

/-- For a unipotent representation $\rho$ over a commutative ring $R$, the maximal generalized
$1$-eigenspace of $\rho(g)$ equals $\top$ for every $g \in G$. -/
@[simp]
theorem IsUnipotent.maxGenEigenspace_one_eq_top (ρ : Representation R G V) [ρ.IsUnipotent]
    (g : G) : Module.End.maxGenEigenspace (ρ g) 1 = ⊤ := by
  rw [eq_top_iff]; intro v _; rw [Module.End.mem_maxGenEigenspace]
  obtain ⟨n, hn⟩ := IsUnipotent.isNilpotent_sub_one ρ g
  exact ⟨n, by simpa only [one_smul, LinearMap.zero_apply] using LinearMap.congr_fun hn v⟩

end SpectralCommRing

section EigenvalueDomain

variable {R G V : Type*} [CommRing R] [IsDomain R] [Monoid G]
  [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V]

/-- Over an integral domain $R$ on a torsion-free $R$-module $V$, every eigenvalue of any operator
$\rho(g)$ of a unipotent representation equals $1$. -/
theorem IsUnipotent.eigenvalue_eq_one (ρ : Representation R G V) [ρ.IsUnipotent]
    {g : G} {v : V} {μ : R} (hv : v ≠ 0) (heigen : ρ g v = μ • v) : μ = 1 := by
  have hev : Module.End.HasEigenvalue (ρ g) μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr heigen, hv⟩
  have hsub : Module.End.HasEigenvalue (ρ g - 1) (μ - 1) := by
    have hshift : Module.End.HasEigenvalue (ρ g) ((μ - 1) + 1) := by simpa using hev
    simpa only [one_smul, Module.End.one_eq_id] using
      (Module.End.hasEigenvalue_sub_iff (f := ρ g) (ρ := (1 : R)) (μ := μ - 1)).mpr hshift
  exact sub_eq_zero.mp
    (hsub.isNilpotent_of_isNilpotent (IsUnipotent.isNilpotent_sub_one ρ g)).eq_zero

end EigenvalueDomain

section CharpolyDetTrace

variable {R G V : Type*} [CommRing R] [IsReduced R] [Monoid G]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- Over a reduced commutative ring $R$ on a finite free $R$-module $V$ of rank
$d = \mathrm{finrank}_R(V)$, a representation $\rho : G \to \mathrm{End}_R(V)$ is unipotent if and
only if $\mathrm{charpoly}(\rho(g)) = (X - 1)^d$ for every $g \in G$. -/
theorem isUnipotent_iff_forall_charpoly_eq (ρ : Representation R G V) :
    ρ.IsUnipotent ↔ ∀ g : G, (ρ g).charpoly = (Polynomial.X - 1) ^ Module.finrank R V := by
  refine ⟨fun ⟨h⟩ g ↦ ?_, fun h ↦ ⟨fun g ↦ ?_⟩⟩
  · simpa using LinearMap.charpoly_eq_pow_of_isNilpotent_sub_smul (ρ g) 1
      (by simpa only [one_smul] using h g)
  · have hnil : (ρ g - 1).charpoly = Polynomial.X ^ Module.finrank R V := by
      simpa [h g] using LinearMap.charpoly_sub_smul (ρ g) 1
    exact ⟨Module.finrank R V,
      by rw [← @Polynomial.aeval_X_pow R, ← hnil, LinearMap.aeval_self_charpoly]⟩

/-- Over a reduced commutative ring $R$ on a finite free $R$-module $V$, every operator $\rho(g)$
of a unipotent representation has determinant $1$. -/
@[simp]
theorem IsUnipotent.det_apply (ρ : Representation R G V) [ρ.IsUnipotent] (g : G) :
    LinearMap.det (ρ g) = 1 := by
  nontriviality R
  have heval := congrArg (Polynomial.eval 0) ((isUnipotent_iff_forall_charpoly_eq ρ).mp ‹_› g)
  rw [LinearMap.eval_charpoly, map_zero, zero_sub, ← neg_one_smul R (ρ g), LinearMap.det_smul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    zero_sub] at heval
  have hsign : (-1 : R) ^ Module.finrank R V * (-1 : R) ^ Module.finrank R V = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc LinearMap.det (ρ g)
    _ = ((-1 : R) ^ Module.finrank R V * (-1 : R) ^ Module.finrank R V) *
          LinearMap.det (ρ g) := by rw [hsign, one_mul]
    _ = (-1 : R) ^ Module.finrank R V *
          ((-1 : R) ^ Module.finrank R V * LinearMap.det (ρ g)) := mul_assoc _ _ _
    _ = 1 := by rw [heval, hsign]

/-- Over a reduced commutative ring $R$ on a finite free $R$-module $V$, every operator $\rho(g)$
of a unipotent representation has trace equal to $\mathrm{finrank}_R(V)$. -/
@[simp]
theorem IsUnipotent.trace_apply (ρ : Representation R G V) [ρ.IsUnipotent] (g : G) :
    LinearMap.trace R V (ρ g) = Module.finrank R V := by
  have hnil := LinearMap.isNilpotent_trace_of_isNilpotent (IsUnipotent.isNilpotent_sub_one ρ g)
  rw [map_sub, LinearMap.trace_one] at hnil
  exact sub_eq_zero.mp hnil.eq_zero

end CharpolyDetTrace

section CharacterField

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a field $K$ on a finite-dimensional vector space $V$, the character of a unipotent
representation satisfies $\chi_\rho(g) = \dim_K V$ for all $g \in G$. -/
@[simp]
theorem IsUnipotent.character_apply (ρ : Representation K G V) [ρ.IsUnipotent] (g : G) :
    ρ.character g = Module.finrank K V :=
  IsUnipotent.trace_apply ρ g

end CharacterField

section RankOneRigidity

variable {R G V : Type*} [CommRing R] [IsReduced R] [Monoid G]
  [AddCommGroup V] [Module R V] [Module.Free R V]

/-- Over a reduced commutative ring $R$, any unipotent representation on a free rank-one $R$-module
$V$ is equal to the trivial representation. -/
theorem IsUnipotent.eq_trivial_of_finrank_eq_one (ρ : Representation R G V) [ρ.IsUnipotent]
    (hdim : Module.finrank R V = 1) : ρ = trivial R G V := by
  cases subsingleton_or_nontrivial R
  · have : Subsingleton V := Module.subsingleton R V
    ext g v; exact Subsingleton.elim _ _
  ext g v
  let e := LinearEquiv.smul_id_of_finrank_eq_one (M := V) hdim
  obtain ⟨c, hc⟩ := e.surjective (ρ g)
  have hinj : Function.Injective (algebraMap R (Module.End R V)) :=
    fun a b hab ↦ e.injective (by simpa [e, Module.algebraMap_end_eq_smul_id] using hab)
  have hEnd : ρ g - 1 = algebraMap R (Module.End R V) (c - 1) := by
    simp [← hc, e, Module.algebraMap_end_eq_smul_id, sub_smul, Module.End.one_eq_id]
  have hnil := IsUnipotent.isNilpotent_sub_one ρ g
  rw [hEnd, IsNilpotent.map_iff hinj] at hnil
  have hsub : ρ g - 1 = 0 := by rw [hEnd, hnil.eq_zero, map_zero]
  simpa [Module.End.one_eq_id] using LinearMap.congr_fun (sub_eq_zero.mp hsub) v

end RankOneRigidity

section IrreducibleAndSemisimpleRigidity

section FixedLineHelper

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V]

private def fixedLineSubrep (ρ : Representation K G V) {v : V} (hvfix : ∀ g : G, ρ g v = v) :
    Subrepresentation ρ where
  toSubmodule := K ∙ v
  apply_mem_toSubmodule g _ hw := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, hvfix g]
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

private lemma fixedLineSubrep_eq_top_of_isIrreducible {ρ : Representation K G V}
    (h : ρ.IsIrreducible) {v : V} (hv0 : v ≠ 0) (hvfix : ∀ g : G, ρ g v = v) :
    fixedLineSubrep ρ hvfix = ⊤ := by
  refine (h.eq_bot_or_eq_top (fixedLineSubrep ρ hvfix)).resolve_left fun hbot ↦ hv0 ?_
  have hvS : v ∈ (fixedLineSubrep ρ hvfix).toSubmodule := Submodule.mem_span_singleton_self v
  rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hvS

end FixedLineHelper

variable {K G V : Type*} [Field K] [Monoid G] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over any field $K$, a finite-dimensional irreducible unipotent representation of an arbitrary
monoid $G$ is the trivial representation. -/
theorem IsIrreducible.eq_trivial_of_isUnipotent {ρ : Representation K G V} [ρ.IsUnipotent]
    (h : ρ.IsIrreducible) : ρ = trivial K G V := by
  have : Nontrivial V := h.nontrivial
  obtain ⟨v, hv0, hvfix⟩ := ρ.exists_common_fixed_vector_of_isUnipotent
    (IsUnipotent.isNilpotent_sub_one ρ)
  have htop := fixedLineSubrep_eq_top_of_isIrreducible h hv0 hvfix
  ext g x
  have hx : x ∈ K ∙ v := by
    change x ∈ (fixedLineSubrep ρ hvfix).toSubmodule
    rw [htop, Subrepresentation.toSubmodule_top]; trivial
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [map_smul, hvfix g, trivial_apply]

/-- Over any field $K$, a finite-dimensional irreducible unipotent representation of an arbitrary
monoid $G$ has dimension $1$. -/
theorem IsIrreducible.finrank_eq_one_of_isUnipotent {ρ : Representation K G V} [ρ.IsUnipotent]
    (h : ρ.IsIrreducible) : Module.finrank K V = 1 := by
  have : Nontrivial V := h.nontrivial
  obtain ⟨v, hv0, hvfix⟩ := ρ.exists_common_fixed_vector_of_isUnipotent
    (IsUnipotent.isNilpotent_sub_one ρ)
  have htop : (fixedLineSubrep ρ hvfix).toSubmodule = ⊤ := by
    rw [fixedLineSubrep_eq_top_of_isIrreducible h hv0 hvfix, Subrepresentation.toSubmodule_top]
  rw [← finrank_top, ← htop]
  exact finrank_span_singleton hv0

/-- Over any field $K$, a finite-dimensional unipotent representation $\rho$ of a monoid $G$ is
semisimple if and only if $\rho$ is the trivial representation. -/
theorem isSemisimpleRepresentation_iff_eq_trivial_of_isUnipotent (ρ : Representation K G V)
    [ρ.IsUnipotent] : ρ.IsSemisimpleRepresentation ↔ ρ = trivial K G V := by
  refine ⟨fun hss ↦ ?_, fun htriv ↦ ?_⟩
  · let F : Subrepresentation ρ :=
      { toSubmodule := ⨅ g : G, LinearMap.ker (ρ g - 1)
        apply_mem_toSubmodule := fun h v hv ↦ by
          rw [Submodule.mem_iInf] at hv ⊢
          intro g
          have hgh := hv (g * h)
          have hh := hv h
          rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
            sub_eq_zero] at hgh hh ⊢
          rw [← mul_apply_eq_comp, ← map_mul, hgh, hh] }
    let _ : ComplementedLattice (Subrepresentation ρ) := hss
    obtain ⟨C, hFC⟩ := exists_isCompl F
    have hC_bot : C.toSubmodule = ⊥ := by
      by_contra hC_ne
      have : Nontrivial C.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr hC_ne
      obtain ⟨w, hw0, hwfix⟩ := C.toRepresentation.exists_common_fixed_vector_of_isUnipotent
        (IsUnipotent.isNilpotent_sub_one C.toRepresentation)
      have hwF : (w : V) ∈ F.toSubmodule := (Submodule.mem_iInf _).mpr fun g ↦ by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
          sub_eq_zero]
        exact congrArg Subtype.val (hwfix g)
      have hwFC : (w : V) ∈ F.toSubmodule ⊓ C.toSubmodule := ⟨hwF, w.2⟩
      have hdisj : F.toSubmodule ⊓ C.toSubmodule = ⊥ :=
        disjoint_iff.mp (Subrepresentation.isCompl_toSubmodule.mpr hFC).disjoint
      rw [hdisj, Submodule.mem_bot] at hwFC
      exact hw0 (Subtype.ext hwFC)
    have hF_top : F.toSubmodule = ⊤ := by
      have hcod : F.toSubmodule ⊔ C.toSubmodule = ⊤ :=
        codisjoint_iff.mp (Subrepresentation.isCompl_toSubmodule.mpr hFC).codisjoint
      rwa [hC_bot, sup_bot_eq] at hcod
    ext g v
    have hv : v ∈ ⨅ h : G, LinearMap.ker (ρ h - 1) := by
      change v ∈ F.toSubmodule; rw [hF_top]; trivial
    have hvg := (Submodule.mem_iInf _).mp hv g
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
      sub_eq_zero] at hvg
    rw [hvg, trivial_apply]
  · subst htriv
    refine ⟨fun S ↦ ?_⟩
    obtain ⟨W, hW⟩ := S.toSubmodule.exists_isCompl
    exact ⟨⟨W, fun _ _ hv ↦ hv⟩, Subrepresentation.isCompl_toSubmodule.mp hW⟩

end IrreducibleAndSemisimpleRigidity

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The upper-unitriangular shear representation of `Multiplicative ℤ` on $R \times R$, sending
`Multiplicative.ofAdd m` to $(x, y) \mapsto (x + m \cdot y, y)$. -/
def intShearRep (R : Type*) [CommRing R] : Representation R (Multiplicative ℤ) (R × R) where
  toFun g := LinearMap.prod (LinearMap.fst R R R + g.toAdd • LinearMap.snd R R R)
    (LinearMap.snd R R R)
  map_one' := by ext <;> simp
  map_mul' g h := by
    apply LinearMap.ext; intro p; ext
    · change p.1 + (g * h).toAdd • p.2 = (p.1 + h.toAdd • p.2) + g.toAdd • p.2
      rw [toAdd_mul, add_smul]; abel
    · rfl

/-- Definitional formula for the shear operator `intShearRep R g` on $R \times R$. -/
theorem intShearRep_def (R : Type*) [CommRing R] (g : Multiplicative ℤ) :
    intShearRep R g = LinearMap.prod (LinearMap.fst R R R + g.toAdd • LinearMap.snd R R R)
      (LinearMap.snd R R R) := (rfl)

/-- Action of the shear operator `intShearRep R g` on a pair $p \in R \times R$. -/
@[simp, grind =]
theorem intShearRep_apply (R : Type*) [CommRing R] (g : Multiplicative ℤ) (p : R × R) :
    intShearRep R g p = (p.1 + g.toAdd • p.2, p.2) := (rfl)

/-- Over any commutative ring $R$, the shear representation `intShearRep R` is unipotent (with
uniform nilpotency index at most $2$). -/
instance instIsUnipotentIntShearRep (R : Type*) [CommRing R] : (intShearRep R).IsUnipotent where
  out _ := ⟨2, by ext <;> simp [sq, Module.End.mul_eq_comp, Module.End.one_eq_id]⟩

/-- Over any nontrivial commutative ring $R$, `intShearRep R` is not the trivial representation. -/
theorem intShearRep_ne_trivial (R : Type*) [CommRing R] [Nontrivial R] :
    intShearRep R ≠ trivial R (Multiplicative ℤ) (R × R) := by
  intro h
  have h1 := congrArg (fun ρ : Representation R (Multiplicative ℤ) (R × R) ↦
    (ρ (Multiplicative.ofAdd 1) (0, 1)).1) h
  simp only [intShearRep_apply, toAdd_ofAdd, one_smul, zero_add, trivial_apply] at h1
  exact one_ne_zero h1

/-- Over any commutative ring $R$, every shear operator `intShearRep R g` has trace $2$. -/
@[simp]
theorem trace_intShearRep_apply (R : Type*) [CommRing R] (g : Multiplicative ℤ) :
    LinearMap.trace R (R × R) (intShearRep R g) = 2 := by
  have hdecomp : intShearRep R g = 1 + g.toAdd •
      ((LinearMap.inl R R R).comp (LinearMap.snd R R R)) := by
    ext <;> simp [Module.End.one_eq_id]
  have htr_nil : LinearMap.trace R (R × R)
      ((LinearMap.inl R R R).comp (LinearMap.snd R R R)) = 0 := by
    rw [LinearMap.trace_comp_comm', LinearMap.snd_comp_inl, map_zero]
  nontriviality R
  rw [hdecomp, map_add, map_zsmul, htr_nil, smul_zero, add_zero, LinearMap.trace_one,
    Module.finrank_prod, Module.finrank_self, Nat.cast_add, Nat.cast_one]
  ring

/-- Over any field $K$, the unipotent shear representation `intShearRep K` is not semisimple. -/
theorem not_isSemisimpleRepresentation_intShearRep (K : Type*) [Field K] :
    ¬ (intShearRep K).IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_eq_trivial_of_isUnipotent]
  exact intShearRep_ne_trivial K

/-- The coordinate-swap representation of `Multiplicative (ZMod 2)` on $R \times R$, sending the
nontrivial element to $(x, y) \mapsto (y, x)$. -/
def zmodTwoSwapRep (R : Type*) [CommRing R] :
    Representation R (Multiplicative (ZMod 2)) (R × R) where
  toFun g := if g.toAdd = 0 then LinearMap.id else (LinearEquiv.prodComm R R R).toLinearMap
  map_one' := by rw [toAdd_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Module.End.one_eq_id]
  map_mul' g h := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases Multiplicative.eq_one_or_eq_ofAdd_one g with rfl | rfl <;>
      rcases Multiplicative.eq_one_or_eq_ofAdd_one h with rfl | rfl <;>
      ext <;> simp [h10, h11]

/-- Definitional formula for the coordinate-swap operator `zmodTwoSwapRep R g` on $R \times R$. -/
theorem zmodTwoSwapRep_def (R : Type*) [CommRing R] (g : Multiplicative (ZMod 2)) :
    zmodTwoSwapRep R g =
      if g.toAdd = 0 then LinearMap.id else (LinearEquiv.prodComm R R R).toLinearMap := (rfl)

/-- The identity element `Multiplicative.ofAdd 0` acts trivially under `zmodTwoSwapRep R`. -/
theorem zmodTwoSwapRep_ofAdd_zero (R : Type*) [CommRing R] :
    zmodTwoSwapRep R (Multiplicative.ofAdd 0) = LinearMap.id := by
  simp [zmodTwoSwapRep_def]

/-- The nontrivial generator `Multiplicative.ofAdd 1` swaps coordinates under
`zmodTwoSwapRep R`. -/
@[simp, grind =]
theorem zmodTwoSwapRep_ofAdd_one_apply (R : Type*) [CommRing R] (p : R × R) :
    zmodTwoSwapRep R (Multiplicative.ofAdd 1) p = (p.2, p.1) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [zmodTwoSwapRep_def, toAdd_ofAdd, ite_eq_right_iff.mpr fun h ↦ absurd h h10]; rfl

private lemma zmodTwoSwapRep_sub_one_pow {R : Type*} [CommRing R] (n : ℕ) :
    (zmodTwoSwapRep R (Multiplicative.ofAdd 1) - 1) ^ (n + 1) =
      (-2 : R) ^ n • (zmodTwoSwapRep R (Multiplicative.ofAdd 1) - 1) := by
  induction n with
  | zero => ext <;> simp [Module.End.one_eq_id]
  | succ n ih =>
    rw [pow_succ', ih]
    ext <;> simp [Module.End.mul_eq_comp, Module.End.one_eq_id, pow_succ] <;> ring

/-- Over any commutative ring $R$, the coordinate-swap representation `zmodTwoSwapRep R` is
unipotent if and only if $(2 : R)$ is nilpotent in $R$. -/
@[simp]
theorem isUnipotent_zmodTwoSwapRep_iff (R : Type*) [CommRing R] :
    (zmodTwoSwapRep R).IsUnipotent ↔ IsNilpotent (2 : R) := by
  rw [← isNilpotent_neg_iff]
  refine ⟨fun ⟨hunip⟩ ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨fun g ↦ ?_⟩⟩
  · obtain ⟨m, hm⟩ := hunip (Multiplicative.ofAdd 1)
    cases m with
    | zero =>
      have h0 := congrArg Prod.fst (LinearMap.congr_fun hm (1, 0))
      simp only [pow_zero, Module.End.one_eq_id, LinearMap.id_apply, LinearMap.zero_apply,
        Prod.fst_zero] at h0
      have : Subsingleton R := subsingleton_of_zero_eq_one h0.symm
      exact ⟨1, Subsingleton.elim _ _⟩
    | succ n =>
      refine ⟨n, ?_⟩
      have hpow := congrArg Prod.fst (LinearMap.congr_fun hm (1, 0))
      rw [zmodTwoSwapRep_sub_one_pow n] at hpow
      simpa [Module.End.one_eq_id] using hpow
  · rcases Multiplicative.eq_one_or_eq_ofAdd_one g with rfl | rfl
    · rw [map_one, sub_self]
      exact IsNilpotent.zero
    · exact ⟨n + 1, by rw [zmodTwoSwapRep_sub_one_pow n, hn, zero_smul]⟩

/-- Over any reduced commutative ring $R$ with $(2 : R) \ne 0$, the coordinate-swap representation
`zmodTwoSwapRep R` is not unipotent. -/
theorem not_isUnipotent_zmodTwoSwapRep {R : Type*} [CommRing R] [IsReduced R] (h2 : (2 : R) ≠ 0) :
    ¬ (zmodTwoSwapRep R).IsUnipotent := by
  rw [isUnipotent_zmodTwoSwapRep_iff]
  exact fun hnil ↦ h2 hnil.eq_zero

/-- Non-vacuity witness on $\mathbb{Q} \times \mathbb{Q}$: there exists a unipotent representation
of `Multiplicative ℤ` that is not trivial. -/
theorem exists_isUnipotent_and_ne_trivial :
    ∃ ρ : Representation ℚ (Multiplicative ℤ) (ℚ × ℚ),
      ρ.IsUnipotent ∧ ρ ≠ trivial ℚ (Multiplicative ℤ) (ℚ × ℚ) :=
  ⟨intShearRep ℚ, inferInstance, intShearRep_ne_trivial ℚ⟩

/-- Non-tautology witness on $\mathbb{Q} \times \mathbb{Q}$: there exists a representation of
`Multiplicative (ZMod 2)` that is not unipotent. -/
theorem exists_not_isUnipotent :
    ∃ ρ : Representation ℚ (Multiplicative (ZMod 2)) (ℚ × ℚ), ¬ ρ.IsUnipotent :=
  ⟨zmodTwoSwapRep ℚ, not_isUnipotent_zmodTwoSwapRep two_ne_zero⟩

end Witnesses

end Representation
