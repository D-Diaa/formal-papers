/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed
public import TauCeti.RingTheory.RootsOfUnity.Map
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
public import TauCeti.RingTheory.RootsOfUnity.ZMod

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.Algebra.AddCircle
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# Primary Root Towers, Mod-`p^n` Tate Coinvariants, and Rational-Circle Duality

For a commutative monoid $M$ and $p \in \mathbb{N}$, `TauCeti.pPowerRootsOfUnity p M` is the
$p$-primary unit subgroup $\mu_{p^\infty}(M) = \bigcup_{k \ge 0} \mu_{p^k}(M) \le M^\times$,
`TauCeti.PadicTateTwist p M` is the $p$-adic Tate twist $T_p(\mu(M)) = \varprojlim_n \mu_{p^n}(M)$
along $p$-th power transitions, and `TauCeti.PrimeToPTateModule 1 E` is the full projective limit
$\widehat{T}(\mu(E)) = \varprojlim_{n \ge 1} \mu_n(E)$ along divisibility power transitions.

Building on `TauCeti.RingTheory.RootsOfUnity.PPower`, `TauCeti.RingTheory.RootsOfUnity.Map`,
`TauCeti.RingTheory.RootsOfUnity.IntegrallyClosed`, `TauCeti.RingTheory.RootsOfUnity.ZMod`,
`TauCeti.RingTheory.RootsOfUnity.TateModule`, `TauCeti.RingTheory.RootsOfUnity.PadicTateTwist`, and
`TauCeti.Algebra.AddCircle`, all results in this module are proved unconditionally under standard
Lean axioms (`0` custom axioms, `0` megatheorems):

1. **Equivariance, integrally closed invariance, and domain dichotomy of $\mu_{p^\infty}$ and
   $T_p(\mu(R))$**: stability of $\mu_{p^\infty}(M)$ under any multiplicative monoid action on
   $M^\times$, canonical group isomorphism $\mu_{p^\infty}(R) \simeq \mu_{p^\infty}(A)$ whenever $R$
   is integrally closed in $A$, the exclusive dichotomy over an integral domain $R$ between an
   infinite $p$-divisible tower with $|\mu_{p^n}(R)| = p^n$ for all $n$ and finite cyclic
   stabilization $\mu_{p^\infty}(R) = \mu_{p^N}(R)$ of order $p^N$, and the resulting
   vanishing-versus-rank-one dichotomy for $T_p(\mu(R))$, contrasted via concrete instantiations
   over $\mathbb{Z}$ and $\mathbb{C}$.
2. **Functoriality, integrally closed invariance, and mod-$p^n$ coinvariants of $T_p(\mu(M))$**:
   continuous $\mathbb{Z}_p$-linear functoriality of `PadicTateTwist`, topological
   $\mathbb{Z}_p$-linear invariance along integrally closed extensions, and, when $M$ has enough
   $p^k$-th roots of unity for all $k \in \mathbb{N}$, surjectivity of level-$n$ projection with
   kernel $p^n T_p(\mu(M))$ together with the canonical additive and
   $\mathbb{Z}/p^n\mathbb{Z}$-linear coinvariant isomorphisms
   $T_p(\mu(M)) / p^n T_p(\mu(M)) \simeq \mu_{p^n}(M)$.
3. **Unconditional $\mathbb{Q}/\mathbb{Z}$ character duality for $\widehat{T}(\mu(E))$**: for an
   arbitrary commutative monoid $E$, descent of `TauCeti.PrimeToPTateModule.ratChar E` to the
   rational circle `AddCircle (1 : ℚ)`, explicit inverse evaluation at $[1 / n] \in
   \mathbb{Q}/\mathbb{Z}$, and the natural group isomorphism $\widehat{T}(\mu(E)) \simeq
   \mathrm{Hom}_{\mathrm{grp}}(\mathbb{Q}/\mathbb{Z}, E^\times)$.

## Main definitions

- `PaperLib.pPowerRootsOfUnity.mulDistribMulAction`: inherited multiplicative monoid action on
  $\mu_{p^\infty}(M)$.
- `PaperLib.pPowerRootsOfUnity.pPowerRootsOfUnityAlgebraMulEquiv`: canonical isomorphism
  $\mu_{p^\infty}(R) \simeq^* \mu_{p^\infty}(A)$ for $R$ integrally closed in $A$.
- `PaperLib.PadicTateTwist.mapLinearMap`, `PaperLib.PadicTateTwist.mapLinearEquiv`,
  `PaperLib.PadicTateTwist.mapContinuousAddEquiv`: continuous $\mathbb{Z}_p$-linear functoriality of
  $T_p(\mu(M))$.
- `PaperLib.PadicTateTwist.algebraLinearEquiv`, `PaperLib.PadicTateTwist.algebraContinuousAddEquiv`:
  topological $\mathbb{Z}_p$-linear invariance of $T_p(\mu(R))$ under integrally closed extensions.
- `PaperLib.PadicTateTwist.quotientPowSmulAddEquiv`,
  `PaperLib.PadicTateTwist.quotientPowSmulLinearEquiv`: mod-$p^n$ coinvariant isomorphisms
  $T_p(\mu(M)) / p^n T_p(\mu(M)) \simeq \mu_{p^n}(M)$.
- `PaperLib.PrimeToPTateModule.ratCircleChar`, `PaperLib.PrimeToPTateModule.ofRatCircleChar`,
  `PaperLib.PrimeToPTateModule.ratCircleCharMulEquiv`: unconditional $\mathbb{Q}/\mathbb{Z}$
  character duality $\widehat{T}(\mu(E)) \simeq^* \mathrm{Hom}_{\mathrm{grp}}(\mathbb{Q}/\mathbb{Z},
  E^\times)$.

## Main results

- `PaperLib.pPowerRootsOfUnity.pPowerRootsOfUnityMap_algebraMap_bijective`: bijectivity of
  $\mu_{p^\infty}(R) \to \mu_{p^\infty}(A)$ when $R$ is integrally closed in $A$.
- `PaperLib.pPowerRootsOfUnity.natCard_rootsOfUnity_prime_pow`,
  `PaperLib.pPowerRootsOfUnity.infinite_pPowerRootsOfUnity`,
  `PaperLib.pPowerRootsOfUnity.exists_pow_prime_pow_eq_of_mem_pPowerRootsOfUnity`,
  `PaperLib.pPowerRootsOfUnity.pPowerRootsOfUnity_dichotomy`,
  `PaperLib.pPowerRootsOfUnity.not_forall_hasEnoughRootsOfUnity_and_finite`: the infinite divisible
  tower versus finite cyclic stabilization dichotomy over integral domains.
- `PaperLib.PadicTateTwist.subsingleton_padicTateTwist_of_finite`,
  `PaperLib.PadicTateTwist.subsingleton_padicTateTwist_iff_finite`,
  `PaperLib.PadicTateTwist.nontrivial_padicTateTwist`,
  `PaperLib.PadicTateTwist.infinite_padicTateTwist`,
  `PaperLib.pPowerRootsOfUnity.finite_pPowerRootsOfUnity_two_int`,
  `PaperLib.PadicTateTwist.nontrivial_padicTateTwist_two_complex`: Tate-module vanishing versus
  rank-one dichotomy and concrete evaluations on $\mathbb{Z}$ and $\mathbb{C}$.
- `PaperLib.PadicTateTwist.proj_smul_zmod`, `PaperLib.PadicTateTwist.mem_ker_proj_iff`,
  `PaperLib.PadicTateTwist.proj_surjective`: kernel and surjectivity of level-$n$ projections on
  $T_p(\mu(M))$.
- `PaperLib.PrimeToPTateModule.ratCircleCharMulEquiv_map`: naturality of $\mathbb{Q}/\mathbb{Z}$
  character duality with respect to monoid homomorphisms.

## References

- J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren der
  mathematischen Wissenschaften **323**, Springer-Verlag, Berlin, 2008,
  doi:10.1007/978-3-540-37889-1.
- J.-P. Serre, *Galois Cohomology*, Springer-Verlag, Berlin, 1997,
  doi:10.1007/978-3-642-59141-9.
- J.-P. Serre and J. Tate, *Good Reduction of Abelian Varieties*, Ann. of Math. (1968),
  doi:10.2307/1970722.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  **106**, Springer, New York, 2009, doi:10.1007/978-0-387-09494-6.
- L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Graduate Texts in Mathematics
  **83**, Springer, New York, 1997, doi:10.1007/978-1-4612-1934-7.
-/

public section

open scoped Pointwise
open TauCeti

/-! ## 1. Equivariance, Integrally Closed Invariance, and Domain Dichotomy of `μ_{p^∞}` -/

namespace PaperLib.pPowerRootsOfUnity

section PPowerAction

variable {G M : Type*} [Monoid G] [CommMonoid M] [MulDistribMulAction G Mˣ] (p : ℕ)

variable {p} in
/-- A multiplicative action of a monoid `G` on `Mˣ` preserves `p`-power roots of unity. -/
theorem smul_mem_pPowerRootsOfUnity (g : G) {u : Mˣ} (hu : u ∈ pPowerRootsOfUnity p M) :
    g • u ∈ pPowerRootsOfUnity p M := by
  obtain ⟨k, hk⟩ := (mem_pPowerRootsOfUnity_iff p M u).mp hu
  exact (mem_pPowerRootsOfUnity_iff p M (g • u)).mpr ⟨k, by rw [← smul_pow', hk, smul_one]⟩

/-- The multiplicative action of `G` on `pPowerRootsOfUnity p M` inherited from `Mˣ`. -/
scoped instance mulDistribMulAction :
    MulDistribMulAction G (pPowerRootsOfUnity p M) where
  smul g u := ⟨g • (u : Mˣ), smul_mem_pPowerRootsOfUnity g u.2⟩
  one_smul _ := Subtype.ext (one_smul G _)
  mul_smul _ _ _ := Subtype.ext (mul_smul _ _ _)
  smul_mul _ _ _ := Subtype.ext (smul_mul' _ _ _)
  smul_one _ := Subtype.ext (smul_one _)

@[simp, norm_cast, grind =]
theorem coe_smul (g : G) (u : pPowerRootsOfUnity p M) :
    ((g • u : pPowerRootsOfUnity p M) : Mˣ) = g • (u : Mˣ) :=
  rfl

end PPowerAction

section PPowerIntegrallyClosed

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]
variable (p : ℕ) [NeZero p]

/-- If `R` is integrally closed in `A` and `p ≠ 0`, the structural homomorphism `R → A` induces a
bijection on `p`-power roots of unity. -/
theorem pPowerRootsOfUnityMap_algebraMap_bijective :
    Function.Bijective (pPowerRootsOfUnityMap p (algebraMap R A).toMonoidHom) := by
  refine ⟨pPowerRootsOfUnityMap_injective p _ (IsIntegralClosure.algebraMap_injective R R A),
    fun y ↦ ?_⟩
  obtain ⟨k, hk⟩ := (mem_pPowerRootsOfUnity_iff p A y.1).mp y.2
  have hpk : NeZero (p ^ k) := ⟨pow_ne_zero k (NeZero.ne p)⟩
  obtain ⟨x, hx⟩ :=
    (restrictRootsOfUnity_bijective R A (p ^ k)).2 ⟨y.1, (mem_rootsOfUnity _ _).mpr hk⟩
  refine ⟨⟨x.1, (mem_pPowerRootsOfUnity_iff p R x.1).mpr ⟨k, (mem_rootsOfUnity _ _).mp x.2⟩⟩, ?_⟩
  apply Subtype.ext
  apply Units.ext
  simpa using congrArg (fun z : rootsOfUnity (p ^ k) A ↦ ((z : Aˣ) : A)) hx

/-- If `R` is integrally closed in `A` and `p ≠ 0`, the structural map `R → A` induces a canonical
group isomorphism `μ_{p^∞}(R) ≃* μ_{p^∞}(A)`. -/
@[expose] noncomputable def pPowerRootsOfUnityAlgebraMulEquiv :
    pPowerRootsOfUnity p R ≃* pPowerRootsOfUnity p A :=
  MulEquiv.ofBijective (pPowerRootsOfUnityMap p (algebraMap R A).toMonoidHom)
    (pPowerRootsOfUnityMap_algebraMap_bijective R A p)

/-- Unfolding identity for `pPowerRootsOfUnityAlgebraMulEquiv`. -/
theorem pPowerRootsOfUnityAlgebraMulEquiv_def :
    (pPowerRootsOfUnityAlgebraMulEquiv R A p).toMonoidHom =
      pPowerRootsOfUnityMap p (algebraMap R A).toMonoidHom :=
  rfl

@[simp, grind =]
theorem coe_pPowerRootsOfUnityAlgebraMulEquiv (u : pPowerRootsOfUnity p R) :
    (((pPowerRootsOfUnityAlgebraMulEquiv R A p u : pPowerRootsOfUnity p A) : Aˣ) : A) =
      algebraMap R A ((u : Rˣ) : R) := by
  change ((pPowerRootsOfUnityMap p (algebraMap R A).toMonoidHom u : Aˣ) : A) = _
  rw [pPowerRootsOfUnityMap_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

@[simp, grind =]
theorem algebraMap_coe_pPowerRootsOfUnityAlgebraMulEquiv_symm (v : pPowerRootsOfUnity p A) :
    algebraMap R A
        ((((pPowerRootsOfUnityAlgebraMulEquiv R A p).symm v : pPowerRootsOfUnity p R) : Rˣ) : R) =
      ((v : Aˣ) : A) := by
  rw [← coe_pPowerRootsOfUnityAlgebraMulEquiv, MulEquiv.apply_symm_apply]

end PPowerIntegrallyClosed

section EnoughPPowerTower

variable {p : ℕ} [hp : Fact p.Prime] {M : Type*} [CommMonoid M]
  [∀ n : ℕ, HasEnoughRootsOfUnity M (p ^ n)]

/-- When `M` has enough `p^n`-th roots of unity for every `n`, each finite level `μ_{p^n}(M)` has
exact cardinality `p ^ n`. -/
theorem natCard_rootsOfUnity_prime_pow (n : ℕ) :
    Nat.card (rootsOfUnity (p ^ n) M) = p ^ n := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity M (p ^ n)

/-- When `M` has enough `p^n`-th roots of unity for every `n`, the primary root group
`pPowerRootsOfUnity p M` is infinite. -/
theorem infinite_pPowerRootsOfUnity : Infinite (pPowerRootsOfUnity p M) := by
  refine not_finite_iff_infinite.mp fun hfin ↦ ?_
  let m := Nat.card (pPowerRootsOfUnity p M)
  have hle : Nat.card (rootsOfUnity (p ^ m) M) ≤ m := by
    refine Nat.card_le_card_of_injective
      (fun u : rootsOfUnity (p ^ m) M ↦
        (⟨u.1, (mem_pPowerRootsOfUnity_iff p M u.1).mpr ⟨m, (mem_rootsOfUnity _ _).mp u.2⟩⟩ :
          pPowerRootsOfUnity p M))
      fun u v huv ↦ Subtype.ext (congrArg (fun z : pPowerRootsOfUnity p M ↦ z.1) huv)
  rw [natCard_rootsOfUnity_prime_pow (p := p) (M := M) m] at hle
  exact (m.lt_pow_self hp.out.one_lt).not_ge hle

/-- When `M` has enough `p^n`-th roots of unity for every `n`, `pPowerRootsOfUnity p M` is
`p^k`-divisible: every `u ∈ μ_{p^∞}(M)` admits `v ∈ μ_{p^∞}(M)` with `v ^ (p ^ k) = u`. -/
theorem exists_pow_prime_pow_eq_of_mem_pPowerRootsOfUnity
    (u : pPowerRootsOfUnity p M) (k : ℕ) :
    ∃ v : pPowerRootsOfUnity p M, v ^ (p ^ k) = u := by
  obtain ⟨n, hn⟩ := (mem_pPowerRootsOfUnity_iff p M u.1).mp u.2
  have hpnk : NeZero (p ^ (n + k)) := ⟨pow_ne_zero (n + k) hp.out.ne_zero⟩
  have hpn : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot M (p ^ (n + k))
  let w : Mˣ := hζ.toRootsOfUnity
  have hwu : IsPrimitiveRoot w (p ^ (n + k)) := by
    rwa [← IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.val_toRootsOfUnity_coe]
  have hdiv_eq : p ^ (n + k) / p ^ k = p ^ n := by
    rw [pow_add, Nat.mul_div_cancel _ (pow_pos hp.out.pos k)]
  have hpow_prim : IsPrimitiveRoot (w ^ (p ^ k)) (p ^ n) := by
    rw [← hdiv_eq]
    exact hwu.pow_of_dvd (pow_ne_zero k hp.out.ne_zero) ⟨p ^ n, by rw [← pow_add, add_comm]⟩
  have hcyc : IsCyclic (rootsOfUnity (p ^ n) M) :=
    (inferInstance : HasEnoughRootsOfUnity M (p ^ n)).cyc
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
    (hpow_prim.zpowers_eq_of_isCyclic.symm ▸ (mem_rootsOfUnity _ _).mpr hn)
  have hv0 : w ^ j ∈ pPowerRootsOfUnity p M := (mem_pPowerRootsOfUnity_iff p M _).mpr
    ⟨n + k, by rw [← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast,
      hwu.pow_eq_one, one_zpow]⟩
  refine ⟨⟨w ^ j, hv0⟩, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, ← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, hj]

end EnoughPPowerTower

section VanishingOfFinite

variable {p : ℕ} [Fact p.Prime] {M : Type*} [CommMonoid M]

/-- Having enough `p^n`-th roots of unity at every level and having a finite `p`-power root group
are mutually exclusive. -/
theorem not_forall_hasEnoughRootsOfUnity_and_finite :
    ¬ ((∀ n : ℕ, HasEnoughRootsOfUnity M (p ^ n)) ∧ Finite (pPowerRootsOfUnity p M)) := by
  rintro ⟨hall, hfin⟩
  have : Infinite (pPowerRootsOfUnity p M) := infinite_pPowerRootsOfUnity (p := p) (M := M)
  exact not_finite (pPowerRootsOfUnity p M)

end VanishingOfFinite

section DomainDichotomy

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]

/-- **Finite-versus-divisible dichotomy of `p`-power roots of unity over an integral domain.**
Either `R` has enough `p^n`-th roots of unity for every `n : ℕ` (so `μ_{p^∞}(R)` is infinite and
`p^k`-divisible with `|μ_{p^n}(R)| = p^n` for all `n`), or there exists a unique `N : ℕ` at which
`μ_{p^∞}(R) = μ_{p^N}(R)` stabilizes as a finite cyclic group of cardinality `p^N` (`R` has enough
`p^N`-th roots of unity, lacks a primitive `p^(N + 1)`-th root of unity, and satisfies
`μ_{p^n}(R) = μ_{p^N}(R)` for all `n ≥ N`). -/
theorem pPowerRootsOfUnity_dichotomy :
    ((∀ n : ℕ, HasEnoughRootsOfUnity R (p ^ n)) ∧
      Infinite (pPowerRootsOfUnity p R) ∧
      (∀ (u : pPowerRootsOfUnity p R) (k : ℕ),
        ∃ v : pPowerRootsOfUnity p R, v ^ (p ^ k) = u) ∧
      (∀ n : ℕ, Nat.card (rootsOfUnity (p ^ n) R) = p ^ n)) ∨
    (∃! N : ℕ,
      pPowerRootsOfUnity p R = rootsOfUnity (p ^ N) R ∧
      Finite (pPowerRootsOfUnity p R) ∧
      IsCyclic (pPowerRootsOfUnity p R) ∧
      Nat.card (pPowerRootsOfUnity p R) = p ^ N ∧
      HasEnoughRootsOfUnity R (p ^ N) ∧
      (¬ ∃ ζ : R, IsPrimitiveRoot ζ (p ^ (N + 1))) ∧
      (∀ n : ℕ, N ≤ n → rootsOfUnity (p ^ n) R = rootsOfUnity (p ^ N) R)) := by
  classical
  by_cases hall : ∀ n : ℕ, ∃ ζ : R, IsPrimitiveRoot ζ (p ^ n)
  · left
    have henough : ∀ n : ℕ, HasEnoughRootsOfUnity R (p ^ n) := fun n ↦
      ⟨hall n, rootsOfUnity.isCyclic R (p ^ n)⟩
    exact ⟨henough, infinite_pPowerRootsOfUnity (p := p) (M := R),
      exists_pow_prime_pow_eq_of_mem_pPowerRootsOfUnity (p := p) (M := R),
      natCard_rootsOfUnity_prime_pow (p := p) (M := R)⟩
  · right
    let P : ℕ → Prop := fun m ↦ ¬ ∃ ζ : R, IsPrimitiveRoot ζ (p ^ m)
    have hex : ∃ m : ℕ, P m := not_forall.mp hall
    let m₀ := Nat.find hex
    have hm₀ : P m₀ := Nat.find_spec hex
    have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 ↦ hm₀ (h0 ▸ pow_zero p ▸ ⟨1, .one⟩)
    let N := m₀ - 1
    have hN1 : N + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
    have hprimN : ∃ ζ : R, IsPrimitiveRoot ζ (p ^ N) := by
      by_contra hnot
      exact Nat.find_min hex (by omega : N < m₀) hnot
    have hnprim : ¬ ∃ ζ : R, IsPrimitiveRoot ζ (p ^ (N + 1)) := hN1.symm ▸ hm₀
    have hnprim_gt : ∀ r : ℕ, N < r → ¬ ∃ ζ : R, IsPrimitiveRoot ζ (p ^ r) := by
      intro r hr ⟨ζ, hζ⟩
      have hdvd : p ^ (N + 1) ∣ p ^ r := pow_dvd_pow p hr
      have h1 := hζ.pow_of_dvd (Nat.div_ne_zero_iff_of_dvd hdvd |>.2
        ⟨pow_ne_zero r hp.out.ne_zero, pow_ne_zero (N + 1) hp.out.ne_zero⟩)
        (Nat.div_dvd_of_dvd hdvd)
      rw [Nat.div_div_self hdvd (pow_ne_zero r hp.out.ne_zero)] at h1
      exact hnprim ⟨_, h1⟩
    have hle : pPowerRootsOfUnity p R ≤ rootsOfUnity (p ^ N) R := by
      intro u hu
      obtain ⟨m, hm⟩ := (mem_pPowerRootsOfUnity_iff p R u).mp hu
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hm)
      have hrN : r ≤ N := by
        by_contra hlt
        refine hnprim_gt r (Nat.lt_of_not_ge hlt) ⟨(u : R), ?_⟩
        rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, hr]
      rw [mem_rootsOfUnity, ← orderOf_dvd_iff_pow_eq_one, hr]
      exact pow_dvd_pow p hrN
    have heq : pPowerRootsOfUnity p R = rootsOfUnity (p ^ N) R :=
      le_antisymm hle fun u hu ↦
        (mem_pPowerRootsOfUnity_iff p R u).mpr ⟨N, (mem_rootsOfUnity _ _).mp hu⟩
    have hstab : ∀ n : ℕ, N ≤ n → rootsOfUnity (p ^ n) R = rootsOfUnity (p ^ N) R := fun n hn ↦
      le_antisymm (fun u hu ↦ hle ((mem_pPowerRootsOfUnity_iff p R u).mpr
        ⟨n, (mem_rootsOfUnity _ _).mp hu⟩)) (rootsOfUnity_le_of_dvd (pow_dvd_pow p hn))
    have hpN_ne : NeZero (p ^ N) := ⟨pow_ne_zero N hp.out.ne_zero⟩
    have henoughN : HasEnoughRootsOfUnity R (p ^ N) := ⟨hprimN, rootsOfUnity.isCyclic R (p ^ N)⟩
    have hcard : Nat.card (pPowerRootsOfUnity p R) = p ^ N :=
      heq ▸ HasEnoughRootsOfUnity.natCard_rootsOfUnity R (p ^ N)
    refine ⟨N, ⟨heq, heq ▸ inferInstance, heq ▸ rootsOfUnity.isCyclic R (p ^ N),
      hcard, henoughN, hnprim, hstab⟩, ?_⟩
    rintro M ⟨-, -, -, hcardM, -, -, -⟩
    exact Nat.pow_right_injective hp.out.two_le (hcardM.symm.trans hcard)

end DomainDichotomy

section DichotomyWitnesses

/-- Over `ℤ`, the `2`-power roots of unity stabilize at `μ_2(ℤ) = {±1}` of cardinality `2`. -/
theorem finite_pPowerRootsOfUnity_two_int :
    pPowerRootsOfUnity 2 ℤ = rootsOfUnity 2 ℤ ∧
      Finite (pPowerRootsOfUnity 2 ℤ) ∧
      Nat.card (pPowerRootsOfUnity 2 ℤ) = 2 := by
  have heq : pPowerRootsOfUnity 2 ℤ = rootsOfUnity 2 ℤ := by
    refine le_antisymm (fun u _ ↦ ?_) fun u hu ↦
      (mem_pPowerRootsOfUnity_iff 2 ℤ u).mpr ⟨1, by simp [(mem_rootsOfUnity 2 u).mp hu]⟩
    rw [mem_rootsOfUnity]
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  exact ⟨heq, heq ▸ inferInstance,
    heq ▸ card_rootsOfUnity_two (by norm_num : (2 : ℤ) ≠ 0)⟩

private theorem hasEnoughRootsOfUnity_two_pow_complex (n : ℕ) :
    HasEnoughRootsOfUnity ℂ (2 ^ n) :=
  ⟨⟨_, Complex.isPrimitiveRoot_exp (2 ^ n) (pow_ne_zero n (by norm_num))⟩,
    rootsOfUnity.isCyclic ℂ (2 ^ n)⟩

/-- Over `ℂ`, the `2`-power roots of unity form an infinite divisible group. -/
theorem infinite_pPowerRootsOfUnity_two_complex : Infinite (pPowerRootsOfUnity 2 ℂ) :=
  let _ : ∀ n : ℕ, HasEnoughRootsOfUnity ℂ (2 ^ n) := hasEnoughRootsOfUnity_two_pow_complex
  infinite_pPowerRootsOfUnity (p := 2) (M := ℂ)

end DichotomyWitnesses

end PaperLib.pPowerRootsOfUnity

/-! ## 2. Dichotomy, Functoriality, Integrally Closed Invariance, and Coinvariants of `ℤ_p(1)` -/

namespace PaperLib.PadicTateTwist

open PaperLib TauCeti.PadicTateTwist

section Dichotomy

section EnoughTower

variable {p : ℕ} [hp : Fact p.Prime] {M : Type*} [CommMonoid M]
  [∀ n : ℕ, HasEnoughRootsOfUnity M (p ^ n)]

/-- When `M` has enough `p^n`-th roots of unity for every `n`, the `p`-adic Tate twist
`PadicTateTwist p M` is nontrivial. -/
theorem nontrivial_padicTateTwist : Nontrivial (PadicTateTwist p M) :=
  (nonempty_linearEquiv p M).some.toEquiv.nontrivial

/-- When `M` has enough `p^n`-th roots of unity for every `n`, the `p`-adic Tate twist
`PadicTateTwist p M` is infinite. -/
theorem infinite_padicTateTwist : Infinite (PadicTateTwist p M) := by
  have : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
  exact (nonempty_linearEquiv p M).some.toEquiv.infinite_iff.mpr inferInstance

end EnoughTower

section VanishingOfFinite

variable {p : ℕ} [Fact p.Prime] {M : Type*} [CommMonoid M]

/-- If `pPowerRootsOfUnity p M` is finite, then `PadicTateTwist p M` is trivial (`Subsingleton`). -/
theorem subsingleton_padicTateTwist_of_finite [Finite (pPowerRootsOfUnity p M)] :
    Subsingleton (PadicTateTwist p M) := by
  obtain ⟨N, hNpow⟩ : ∃ N : ℕ, Nat.card (pPowerRootsOfUnity p M) = p ^ N :=
    IsPGroup.iff_card.mp CommGroup.primaryComponent.isPGroup
  refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ext fun n ↦ ?_
  rw [map_zero]
  refine Additive.toMul.injective <| Subtype.ext ?_
  rw [toMul_zero, OneMemClass.coe_one, coe_proj]
  have h1 := congrArg Additive.toMul (TateModule.coe_proj_eq_pow_nsmul x n N)
  rw [toMul_nsmul] at h1
  rw [h1]
  set u : Mˣ := (TateModule.proj (n + N) x : Additive Mˣ).toMul
  have hu_mem : u ∈ pPowerRootsOfUnity p M := (mem_pPowerRootsOfUnity_iff p M u).mpr ⟨n + N, by
    simpa [u, toMul_nsmul] using congrArg Additive.toMul
      (congrArg Subtype.val (AddSubgroup.torsionBy.nsmul (TateModule.proj (n + N) x)))⟩
  have hu_card : (⟨u, hu_mem⟩ : pPowerRootsOfUnity p M) ^ Nat.card (pPowerRootsOfUnity p M) = 1 :=
    pow_card_eq_one'
  rw [hNpow] at hu_card
  exact congrArg Subtype.val hu_card

end VanishingOfFinite

section DomainDichotomy

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, the `p`-adic Tate twist `PadicTateTwist p R` is trivial if and
only if `pPowerRootsOfUnity p R` is finite. -/
theorem subsingleton_padicTateTwist_iff_finite :
    Subsingleton (PadicTateTwist p R) ↔ Finite (pPowerRootsOfUnity p R) := by
  refine ⟨fun hsub ↦ ?_, fun hfin ↦ subsingleton_padicTateTwist_of_finite⟩
  rcases PaperLib.pPowerRootsOfUnity.pPowerRootsOfUnity_dichotomy (p := p) (R := R) with
    ⟨henough, -, -, -⟩ | ⟨N, hN, -⟩
  · have : Nontrivial (PadicTateTwist p R) := nontrivial_padicTateTwist (p := p) (M := R)
    exact (false_of_nontrivial_of_subsingleton (PadicTateTwist p R)).elim
  · exact hN.2.1

end DomainDichotomy

section Witnesses

/-- Over `ℤ`, the `2`-adic Tate twist `PadicTateTwist 2 ℤ` vanishes. -/
theorem subsingleton_padicTateTwist_two_int : Subsingleton (PadicTateTwist 2 ℤ) := by
  have : Finite (pPowerRootsOfUnity 2 ℤ) :=
    PaperLib.pPowerRootsOfUnity.finite_pPowerRootsOfUnity_two_int.2.1
  exact subsingleton_padicTateTwist_of_finite

/-- Over `ℂ`, the `2`-adic Tate twist `PadicTateTwist 2 ℂ` is nontrivial (rank `1` over `ℤ_2`). -/
theorem nontrivial_padicTateTwist_two_complex : Nontrivial (PadicTateTwist 2 ℂ) :=
  let _ : ∀ n : ℕ, HasEnoughRootsOfUnity ℂ (2 ^ n) :=
    PaperLib.pPowerRootsOfUnity.hasEnoughRootsOfUnity_two_pow_complex
  nontrivial_padicTateTwist (p := 2) (M := ℂ)

end Witnesses

end Dichotomy

section Functoriality

variable {p : ℕ} [hp : Fact p.Prime]

/-- The `ℤ_p`-linear homomorphism `T_p(μ(M)) →ₗ[ℤ_p] T_p(μ(N))` induced by a monoid homomorphism
`f : M →* N`. -/
@[expose] noncomputable def mapLinearMap {M N : Type*} [CommMonoid M] [CommMonoid N]
    (f : M →* N) :
    PadicTateTwist p M →ₗ[ℤ_[p]] PadicTateTwist p N :=
  TateModule.mapLinearMap (MonoidHom.toAdditive (Units.map f))

/-- Unfolding identity for `PaperLib.PadicTateTwist.mapLinearMap`. -/
theorem mapLinearMap_def {M N : Type*} [CommMonoid M] [CommMonoid N] (f : M →* N) :
    mapLinearMap (p := p) f = TateModule.mapLinearMap (MonoidHom.toAdditive (Units.map f)) :=
  rfl

@[simp, grind =]
theorem proj_mapLinearMap {M N : Type*} [CommMonoid M] [CommMonoid N] (f : M →* N)
    (x : PadicTateTwist p M) (n : ℕ) :
    proj n (mapLinearMap (p := p) f x) =
      Additive.ofMul (restrictRootsOfUnity f (p ^ n) (proj n x).toMul) := by
  refine Additive.toMul.injective <| Subtype.ext <| Units.ext ?_
  rw [coe_proj, toMul_ofMul, restrictRootsOfUnity_coe_apply, mapLinearMap_def,
    TateModule.mapLinearMap_apply, TateModule.proj_map, TateModule.levelMap_apply,
    MonoidHom.toAdditive_apply_apply, toMul_ofMul, Units.coe_map, coe_proj]

@[simp, grind =]
theorem mapLinearMap_id (M : Type*) [CommMonoid M] :
    mapLinearMap (p := p) (MonoidHom.id M) = LinearMap.id := by
  ext x n
  simp

@[simp, grind =]
theorem mapLinearMap_comp {M N P : Type*} [CommMonoid M] [CommMonoid N] [CommMonoid P]
    (g : N →* P) (f : M →* N) :
    mapLinearMap (p := p) (g.comp f) =
      (mapLinearMap (p := p) g).comp (mapLinearMap (p := p) f) := by
  ext x n
  simp

/-- The induced `ℤ_p`-linear map `mapLinearMap f` on `p`-adic Tate twists is continuous for the
inverse-limit topology. -/
@[fun_prop]
theorem continuous_mapLinearMap {M N : Type*} [CommMonoid M] [CommMonoid N] (f : M →* N) :
    Continuous (mapLinearMap (p := p) f) := by
  have heq : (mapLinearMap (p := p) f : PadicTateTwist p M → PadicTateTwist p N) =
      TateModule.map (p := p) (MonoidHom.toAdditive (Units.map f)) :=
    funext fun x ↦ by rw [mapLinearMap_def, TateModule.mapLinearMap_apply]
  rw [heq]
  exact TateModule.continuous_map (MonoidHom.toAdditive (Units.map f))

/-- A multiplicative isomorphism `e : M ≃* N` induces a `ℤ_p`-linear equivalence of `p`-adic Tate
twists. -/
@[expose] noncomputable def mapLinearEquiv {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) :
    PadicTateTwist p M ≃ₗ[ℤ_[p]] PadicTateTwist p N :=
  LinearEquiv.ofLinearMap (mapLinearMap (p := p) e.toMonoidHom)
    (mapLinearMap (p := p) e.symm.toMonoidHom)
    (by
      rw [← mapLinearMap_comp]
      have h1 : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id N := by ext; simp
      rw [h1, mapLinearMap_id])
    (by
      rw [← mapLinearMap_comp]
      have h2 : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id M := by ext; simp
      rw [h2, mapLinearMap_id])

/-- Unfolding identity for `PadicTateTwist.mapLinearEquiv`. -/
theorem mapLinearEquiv_def {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N) :
    (mapLinearEquiv (p := p) e).toLinearMap = mapLinearMap (p := p) e.toMonoidHom :=
  rfl

@[simp, grind =]
theorem mapLinearEquiv_apply {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N)
    (x : PadicTateTwist p M) :
    mapLinearEquiv (p := p) e x = mapLinearMap (p := p) e.toMonoidHom x :=
  rfl

@[simp, grind =]
theorem mapLinearEquiv_symm {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N) :
    (mapLinearEquiv (p := p) e).symm = mapLinearEquiv (p := p) e.symm :=
  rfl

/-- A multiplicative isomorphism `e : M ≃* N` induces a topological additive isomorphism of
`p`-adic Tate twists. -/
@[expose] noncomputable def mapContinuousAddEquiv {M N : Type*} [CommMonoid M] [CommMonoid N]
    (e : M ≃* N) :
    PadicTateTwist p M ≃ₜ+ PadicTateTwist p N where
  toAddEquiv := (mapLinearEquiv (p := p) e).toAddEquiv
  continuous_toFun := continuous_mapLinearMap (p := p) e.toMonoidHom
  continuous_invFun := continuous_mapLinearMap (p := p) e.symm.toMonoidHom

/-- Unfolding identity for `PadicTateTwist.mapContinuousAddEquiv`. -/
theorem mapContinuousAddEquiv_def {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N) :
    (mapContinuousAddEquiv (p := p) e).toAddEquiv = (mapLinearEquiv (p := p) e).toAddEquiv :=
  rfl

@[simp, grind =]
theorem mapContinuousAddEquiv_apply {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N)
    (x : PadicTateTwist p M) :
    mapContinuousAddEquiv (p := p) e x = mapLinearMap (p := p) e.toMonoidHom x :=
  rfl

@[simp, grind =]
theorem mapContinuousAddEquiv_symm {M N : Type*} [CommMonoid M] [CommMonoid N] (e : M ≃* N) :
    (mapContinuousAddEquiv (p := p) e).symm = mapContinuousAddEquiv (p := p) e.symm :=
  rfl

end Functoriality

section IntegrallyClosed

variable {p : ℕ} [hp : Fact p.Prime]
variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]

private noncomputable def algebraInvLevel (n : ℕ) :
    PadicTateTwist p A →+ TateModuleLevel p (Additive Rˣ) n :=
  (levelAddEquivRootsOfUnity (p := p) (K := R) n).symm.toAddMonoidHom.comp <|
    (MulEquiv.toAdditive (rootsOfUnityMulEquiv R A (p ^ n)).symm).toAddMonoidHom.comp
      (proj (p := p) (K := A) n)

private theorem algebraMap_coe_algebraInvLevel (n : ℕ) (y : PadicTateTwist p A) :
    algebraMap R A (((algebraInvLevel (p := p) R A n y : Additive Rˣ).toMul : Rˣ) : R) =
      (((proj n y).toMul : Aˣ) : A) := by
  dsimp [algebraInvLevel]
  rw [coe_levelAddEquivRootsOfUnity_symm, toMul_ofMul]
  exact algebraMap_rootsOfUnityMulEquiv_symm_apply R A (p ^ n) (proj n y).toMul

private theorem algebraInvLevel_compat (n : ℕ) :
    (tateModuleTransition p (Additive Rˣ) n).comp (algebraInvLevel (p := p) R A (n + 1)) =
      algebraInvLevel (p := p) R A n := by
  have hinj : Function.Injective (algebraMap R A) := IsIntegralClosure.algebraMap_injective R R A
  refine AddMonoidHom.ext fun y ↦ Subtype.ext <| Additive.toMul.injective <| Units.ext <| hinj ?_
  rw [AddMonoidHom.comp_apply, tateModuleTransition_apply, toMul_nsmul, Units.val_pow_eq_pow_val,
    map_pow, algebraMap_coe_algebraInvLevel, algebraMap_coe_algebraInvLevel, coe_proj, coe_proj,
    ← Units.val_pow_eq_pow_val, coe_tateModuleProj_succ_pow]

/-- If `R` is integrally closed in `A`, the structural homomorphism `R → A` induces a bijection on
`p`-adic Tate twists. -/
theorem algebraMap_bijective :
    Function.Bijective (mapLinearMap (p := p) (algebraMap R A).toMonoidHom) := by
  have hinj : Function.Injective (algebraMap R A) := IsIntegralClosure.algebraMap_injective R R A
  refine ⟨fun x y hxy ↦ ext fun n ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext <|
    hinj ?_, fun y ↦ ?_⟩
  · have hn := congrArg (proj n) hxy
    rw [proj_mapLinearMap, proj_mapLinearMap] at hn
    simpa only [toMul_ofMul, restrictRootsOfUnity_coe_apply, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass] using
      congrArg (fun z : Additive (rootsOfUnity (p ^ n) A) ↦ ((z.toMul : Aˣ) : A)) hn
  · let x : PadicTateTwist p R :=
      TateModule.lift (algebraInvLevel (p := p) R A) (algebraInvLevel_compat (p := p) R A) y
    refine ⟨x, ext fun n ↦ Additive.toMul.injective <| Subtype.ext <| Units.ext ?_⟩
    rw [proj_mapLinearMap, toMul_ofMul, restrictRootsOfUnity_coe_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, coe_proj]
    have hl := DFunLike.congr_fun
      (TateModule.proj_lift (algebraInvLevel (p := p) R A)
        (algebraInvLevel_compat (p := p) R A) n) y
    rw [AddMonoidHom.comp_apply] at hl
    rw [hl]
    exact algebraMap_coe_algebraInvLevel R A n y

/-- If `R` is integrally closed in `A`, the structural homomorphism `R → A` induces a canonical
`ℤ_p`-linear isomorphism `PadicTateTwist p R ≃ₗ[ℤ_p] PadicTateTwist p A`. -/
@[expose] noncomputable def algebraLinearEquiv :
    PadicTateTwist p R ≃ₗ[ℤ_[p]] PadicTateTwist p A :=
  LinearEquiv.ofBijective (mapLinearMap (p := p) (algebraMap R A).toMonoidHom)
    (algebraMap_bijective R A)

/-- Unfolding identity for `PadicTateTwist.algebraLinearEquiv`. -/
theorem algebraLinearEquiv_def :
    (algebraLinearEquiv (p := p) R A).toLinearMap =
      mapLinearMap (p := p) (algebraMap R A).toMonoidHom :=
  rfl

@[simp, grind =]
theorem algebraLinearEquiv_apply (x : PadicTateTwist p R) :
    algebraLinearEquiv (p := p) R A x =
      mapLinearMap (p := p) (algebraMap R A).toMonoidHom x :=
  rfl

/-- Evaluating `proj n` on `algebraLinearEquiv R A x` restricts `proj n x` along
`algebraMap R A`. -/
@[grind =]
theorem proj_algebraLinearEquiv (x : PadicTateTwist p R) (n : ℕ) :
    proj n (algebraLinearEquiv (p := p) R A x) =
      Additive.ofMul (restrictRootsOfUnity (algebraMap R A) (p ^ n) (proj n x).toMul) :=
  proj_mapLinearMap (algebraMap R A).toMonoidHom x n

@[simp, grind =]
theorem proj_algebraLinearEquiv_symm (y : PadicTateTwist p A) (n : ℕ) :
    proj n ((algebraLinearEquiv (p := p) R A).symm y) =
      Additive.ofMul ((rootsOfUnityMulEquiv R A (p ^ n)).symm (proj n y).toMul) := by
  have hinj : Function.Injective (algebraMap R A) := IsIntegralClosure.algebraMap_injective R R A
  refine Additive.toMul.injective <| Subtype.ext <| Units.ext <| hinj ?_
  have h1 := proj_algebraLinearEquiv R A ((algebraLinearEquiv (p := p) R A).symm y) n
  rw [LinearEquiv.apply_symm_apply] at h1
  have h2 := congrArg (fun z : Additive (rootsOfUnity (p ^ n) A) ↦ ((z.toMul : Aˣ) : A)) h1
  simp only [toMul_ofMul, restrictRootsOfUnity_coe_apply] at h2
  rw [← h2, toMul_ofMul, algebraMap_rootsOfUnityMulEquiv_symm_apply]

/-- If `R` is integrally closed in `A`, the structural homomorphism `R → A` induces a canonical
topological additive isomorphism `PadicTateTwist p R ≃ₜ+ PadicTateTwist p A`. -/
@[expose] noncomputable def algebraContinuousAddEquiv :
    PadicTateTwist p R ≃ₜ+ PadicTateTwist p A where
  toAddEquiv := (algebraLinearEquiv (p := p) R A).toAddEquiv
  continuous_toFun := continuous_mapLinearMap (p := p) (algebraMap R A).toMonoidHom
  continuous_invFun := by
    refine TateModule.continuous_iff.mpr fun n ↦ ?_
    let g : TateModuleLevel p (Additive Aˣ) n → TateModuleLevel p (Additive Rˣ) n :=
      fun t ↦ (levelAddEquivRootsOfUnity n).symm
        (Additive.ofMul ((rootsOfUnityMulEquiv R A (p ^ n)).symm
          ((levelAddEquivRootsOfUnity n t).toMul)))
    have heq : (fun y : PadicTateTwist p A ↦
        TateModule.proj n ((algebraLinearEquiv (p := p) R A).toAddEquiv.invFun y)) =
        g ∘ TateModule.proj n := by
      funext y
      apply (levelAddEquivRootsOfUnity (p := p) (K := R) n).injective
      rw [Function.comp_apply, ← proj_def]
      change proj n ((algebraLinearEquiv (p := p) R A).symm y) =
        levelAddEquivRootsOfUnity n (g (TateModule.proj n y))
      dsimp only [g]
      rw [AddEquiv.apply_symm_apply, proj_algebraLinearEquiv_symm, ← proj_def]
    rw [heq]
    exact (TateModule.isLocallyConstant_proj n).comp g

/-- Unfolding identity for `PadicTateTwist.algebraContinuousAddEquiv`. -/
theorem algebraContinuousAddEquiv_def :
    (algebraContinuousAddEquiv (p := p) R A).toAddEquiv =
      (algebraLinearEquiv (p := p) R A).toAddEquiv :=
  rfl

@[simp, grind =]
theorem algebraContinuousAddEquiv_apply (x : PadicTateTwist p R) :
    algebraContinuousAddEquiv (p := p) R A x =
      mapLinearMap (p := p) (algebraMap R A).toMonoidHom x :=
  rfl

/-- Evaluating `proj n` on `algebraContinuousAddEquiv R A x` restricts `proj n x` along
`algebraMap R A`. -/
@[grind =]
theorem proj_algebraContinuousAddEquiv (x : PadicTateTwist p R) (n : ℕ) :
    proj n (algebraContinuousAddEquiv (p := p) R A x) =
      Additive.ofMul (restrictRootsOfUnity (algebraMap R A) (p ^ n) (proj n x).toMul) :=
  proj_mapLinearMap (algebraMap R A).toMonoidHom x n

@[simp, grind =]
theorem proj_algebraContinuousAddEquiv_symm (y : PadicTateTwist p A) (n : ℕ) :
    proj n ((algebraContinuousAddEquiv (p := p) R A).symm y) =
      Additive.ofMul ((rootsOfUnityMulEquiv R A (p ^ n)).symm (proj n y).toMul) :=
  proj_algebraLinearEquiv_symm R A y n

end IntegrallyClosed

section Coinvariants

variable {p : ℕ} [hp : Fact p.Prime] {M : Type*} [CommMonoid M]

/-- Projection of `PadicTateTwist p M` to level `n` is semilinear with respect to reduction
`PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)`. -/
@[scoped simp, scoped grind =]
theorem proj_smul_zmod (a : ℤ_[p]) (x : PadicTateTwist p M) (n : ℕ) :
    proj n (a • x) = PadicInt.toZModPow n a • proj n x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  refine Additive.toMul.injective <| Subtype.ext ?_
  rw [coe_proj, TateModule.proj_smul, TateModule.coe_zmod_smul, toMul_nsmul]
  let c : ZMod (p ^ n) := PadicInt.toZModPow n a
  change _ = ((c • proj n x).toMul : Mˣ)
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, toMul_nsmul, Subgroup.coe_pow, coe_proj]

/-- The kernel of the level-`n` projection `proj n : PadicTateTwist p M →+ Additive μ_{p^n}(M)` is
exactly `p^n • ⊤`. -/
theorem mem_ker_proj_iff (n : ℕ) (x : PadicTateTwist p M) :
    x ∈ (proj n).ker ↔ x ∈ ((p : ℤ_[p]) ^ n) • (⊤ : Submodule ℤ_[p] (PadicTateTwist p M)) := by
  rw [AddMonoidHom.mem_ker, proj_def, map_eq_zero_iff _ (levelAddEquivRootsOfUnity n).injective,
    TateModule.proj_eq_zero_iff, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, Submodule.mem_top, ?_⟩, fun ⟨y, _, hy⟩ ↦ ⟨y, ?_⟩⟩
  · rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hy]
  · rw [← hy, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- The mod-`p^n` coinvariant quotient `T_p(μ(M)) / p^n T_p(μ(M))` carries a canonical
`ZMod (p ^ n)`-module structure, being annihilated by `p ^ n`. -/
noncomputable scoped instance instModuleZModQuotientPowSmul (n : ℕ) :
    Module (ZMod (p ^ n))
      (PadicTateTwist p M ⧸ (((p : ℤ_[p]) ^ n) • (⊤ : Submodule ℤ_[p] (PadicTateTwist p M)))) := by
  refine AddCommGroup.zmodModule fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with | _ x =>
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨x, Submodule.mem_top, by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]⟩

variable [∀ k : ℕ, HasEnoughRootsOfUnity M (p ^ k)]

/-- When `M` has enough `p^k`-th roots of unity for every `k : ℕ`, each level-`n` projection
`proj n : PadicTateTwist p M →+ Additive (rootsOfUnity (p ^ n) M)` is surjective. -/
theorem proj_surjective (n : ℕ) :
    Function.Surjective (proj (p := p) (K := M) n) := by
  have htrans : ∀ k : ℕ, Function.Surjective (tateModuleTransition p (Additive Mˣ) k) := by
    refine TateModule.tateModuleTransition_surjective_of_natCard (r := 1) hp.out.ne_zero fun k ↦ ?_
    have : NeZero p := ⟨hp.out.ne_zero⟩
    simpa using natCard_tateModuleLevel (p := p) (K := M) k
  intro y
  obtain ⟨x, hx⟩ := ((levelAddEquivRootsOfUnity n).surjective.comp
    (TateModule.proj_surjective htrans n)) y
  exact ⟨x, (proj_def n x).trans hx⟩

/-- Canonical additive isomorphism `T_p(μ(M)) / p^n T_p(μ(M)) ≃+ Additive (μ_{p^n}(M))` induced by
`proj n` when `M` has enough `p^k`-th roots of unity at every level. -/
@[expose] noncomputable def quotientPowSmulAddEquiv (n : ℕ) :
    (PadicTateTwist p M ⧸ (((p : ℤ_[p]) ^ n) • (⊤ : Submodule ℤ_[p] (PadicTateTwist p M)))) ≃+
      Additive (rootsOfUnity (p ^ n) M) :=
  (QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun x ↦
    (mem_ker_proj_iff (p := p) (M := M) n x).symm)).trans <|
    QuotientAddGroup.quotientKerEquivOfSurjective (proj n) (proj_surjective n)

/-- Unfolding identity for `PadicTateTwist.quotientPowSmulAddEquiv`. -/
theorem quotientPowSmulAddEquiv_def (n : ℕ) :
    quotientPowSmulAddEquiv (p := p) (M := M) n =
      ((QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.ext fun x ↦
        (mem_ker_proj_iff (p := p) (M := M) n x).symm)).trans <|
        QuotientAddGroup.quotientKerEquivOfSurjective (proj n) (proj_surjective n)) :=
  rfl

@[simp, grind =]
theorem quotientPowSmulAddEquiv_mk (n : ℕ) (x : PadicTateTwist p M) :
    quotientPowSmulAddEquiv n (Submodule.Quotient.mk x) = proj n x :=
  rfl

/-- Canonical `ZMod (p ^ n)`-linear coinvariant isomorphism
`T_p(μ(M)) / p^n T_p(μ(M)) ≃ₗ[ZMod (p ^ n)] Additive (μ_{p^n}(M))`. -/
@[expose] noncomputable def quotientPowSmulLinearEquiv (n : ℕ) :
    (PadicTateTwist p M ⧸ (((p : ℤ_[p]) ^ n) • (⊤ : Submodule ℤ_[p] (PadicTateTwist p M))))
      ≃ₗ[ZMod (p ^ n)] Additive (rootsOfUnity (p ^ n) M) :=
  LinearEquiv.ofLinearMap
    { toFun := quotientPowSmulAddEquiv (p := p) (M := M) n
      map_add' := map_add (quotientPowSmulAddEquiv (p := p) (M := M) n)
      map_smul' := fun c q ↦ by
        have : NeZero p := ⟨hp.out.ne_zero⟩
        rw [RingHom.id_apply, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul]
        exact map_nsmul (quotientPowSmulAddEquiv (p := p) (M := M) n) c.val q }
    { toFun := (quotientPowSmulAddEquiv (p := p) (M := M) n).symm
      map_add' := map_add (quotientPowSmulAddEquiv (p := p) (M := M) n).symm
      map_smul' := fun c y ↦ by
        have : NeZero p := ⟨hp.out.ne_zero⟩
        rw [RingHom.id_apply, ← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul,
          Nat.cast_smul_eq_nsmul]
        exact map_nsmul (quotientPowSmulAddEquiv (p := p) (M := M) n).symm c.val y }
    (LinearMap.ext fun y ↦ (quotientPowSmulAddEquiv (p := p) (M := M) n).apply_symm_apply y)
    (LinearMap.ext fun q ↦ (quotientPowSmulAddEquiv (p := p) (M := M) n).symm_apply_apply q)

/-- Unfolding identity for `PaperLib.PadicTateTwist.quotientPowSmulLinearEquiv`. -/
theorem quotientPowSmulLinearEquiv_def (n : ℕ) :
    (quotientPowSmulLinearEquiv (p := p) (M := M) n).toAddEquiv =
      quotientPowSmulAddEquiv (p := p) (M := M) n :=
  rfl

@[simp, grind =]
theorem quotientPowSmulLinearEquiv_mk (n : ℕ) (x : PadicTateTwist p M) :
    quotientPowSmulLinearEquiv n (Submodule.Quotient.mk x) = proj n x :=
  rfl

end Coinvariants

end PaperLib.PadicTateTwist

/-! ## 3. Unconditional `ℚ/ℤ` Character Duality for the Full Roots-of-Unity Tate Module -/

namespace PaperLib.PrimeToPTateModule

open TauCeti.PrimeToPTateModule

section RatCircle

variable (E : Type*) [CommMonoid E]

private theorem exists_ofAdd_coe_ratCircle (u : Multiplicative (AddCircle (1 : ℚ))) :
    ∃ q : ℚ, u = .ofAdd (q : AddCircle (1 : ℚ)) := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective u.toAdd
  exact ⟨q, Multiplicative.toAdd.injective hq.symm⟩

private noncomputable def ratCircleCharAux (ζ : PrimeToPTateModule 1 E) : ℚ →+ Additive Eˣ where
  toFun q := Additive.ofMul (ratChar E ζ (.ofAdd q))
  map_zero' := by rw [ofAdd_zero, map_one, ofMul_one]
  map_add' a b := by rw [ofAdd_add, map_mul, ofMul_mul]

private theorem ratCircleCharAux_mem_ker (ζ : PrimeToPTateModule 1 E)
    {q : ℚ} (hq : q ∈ AddSubgroup.zmultiples (1 : ℚ)) :
    q ∈ (ratCircleCharAux E ζ).ker := by
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
  rw [AddMonoidHom.mem_ker, zsmul_one]
  change Additive.ofMul (ratChar E ζ (.ofAdd (k : ℚ))) = 0
  rw [ratChar_ofAdd_intCast, ofMul_one]

private noncomputable def ratCircleCharHom (ζ : PrimeToPTateModule 1 E) :
    Multiplicative (AddCircle (1 : ℚ)) →* Eˣ where
  toFun u := Additive.toMul <| QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    (ratCircleCharAux E ζ) (fun _ hq ↦ ratCircleCharAux_mem_ker E ζ hq) u.toAdd
  map_one' := by rw [toAdd_one, map_zero, toMul_zero]
  map_mul' u v := by rw [toAdd_mul, map_add, toMul_add]

private theorem ratCircleCharHom_ofAdd_coe (ζ : PrimeToPTateModule 1 E) (q : ℚ) :
    ratCircleCharHom E ζ (.ofAdd (q : AddCircle (1 : ℚ))) = ratChar E ζ (.ofAdd q) := by
  change Additive.toMul (QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    (ratCircleCharAux E ζ) _ (QuotientAddGroup.mk q)) = ratChar E ζ (.ofAdd q)
  rw [QuotientAddGroup.lift_mk]
  rfl

/-- The canonical homomorphism `lim_n μ_n(E) →* (Multiplicative (ℚ/ℤ) →* Eˣ)` descending the
rational character `TauCeti.PrimeToPTateModule.ratChar E` of a compatible system `ζ = (ζ_n)_n` to
`AddCircle (1 : ℚ)`, sending `[k / n]` to `ζ_n ^ k`. -/
noncomputable def ratCircleChar :
    PrimeToPTateModule 1 E →* (Multiplicative (AddCircle (1 : ℚ)) →* Eˣ) where
  toFun := ratCircleCharHom E
  map_one' := MonoidHom.ext fun u ↦ by
    obtain ⟨q, rfl⟩ := exists_ofAdd_coe_ratCircle u
    rw [ratCircleCharHom_ofAdd_coe, map_one, MonoidHom.one_apply, MonoidHom.one_apply]
  map_mul' ζ₁ ζ₂ := MonoidHom.ext fun u ↦ by
    obtain ⟨q, rfl⟩ := exists_ofAdd_coe_ratCircle u
    rw [MonoidHom.mul_apply, ratCircleCharHom_ofAdd_coe, ratCircleCharHom_ofAdd_coe,
      ratCircleCharHom_ofAdd_coe, map_mul, MonoidHom.mul_apply]

/-- Evaluating `PaperLib.PrimeToPTateModule.ratCircleChar` on a rational representative agrees with
`TauCeti.PrimeToPTateModule.ratChar`. -/
@[simp, grind =]
theorem ratCircleChar_ofAdd_coe (ζ : PrimeToPTateModule 1 E) (q : ℚ) :
    ratCircleChar E ζ (.ofAdd (q : AddCircle (1 : ℚ))) = ratChar E ζ (.ofAdd q) :=
  ratCircleCharHom_ofAdd_coe E ζ q

/-- The rational-circle character sends `[k / n]` to `ζ_n ^ k`. -/
@[grind =]
theorem ratCircleChar_ofAdd_intCast_div (ζ : PrimeToPTateModule 1 E)
    (n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}) (k : ℤ) :
    ratCircleChar E ζ (.ofAdd (((k : ℚ) / (n : ℕ) : ℚ) : AddCircle (1 : ℚ))) =
      (proj n ζ : Eˣ) ^ k := by
  rw [ratCircleChar_ofAdd_coe, ratChar_ofAdd_intCast_div]

/-- Explicit inverse homomorphism `(Multiplicative (ℚ/ℤ) →* Eˣ) →* lim_n μ_n(E)` sending a
character `ψ` of `AddCircle (1 : ℚ)` to the compatible family `(ψ([1 / n]))_{n ≥ 1}`. -/
noncomputable def ofRatCircleChar :
    (Multiplicative (AddCircle (1 : ℚ)) →* Eˣ) →* PrimeToPTateModule 1 E :=
  lift
    (fun n ↦
      { toFun := fun ψ ↦
          ⟨ψ (.ofAdd (((1 : ℚ) / (n : ℕ) : ℚ) : AddCircle (1 : ℚ))), by
            rw [mem_rootsOfUnity, ← map_pow, ← ofAdd_nsmul]
            have h0 : (n : ℕ) • (((1 : ℚ) / (n : ℕ) : ℚ) : AddCircle (1 : ℚ)) = 0 :=
              AddSubgroup.torsionBy.nsmul_iff.mp (AddCircle.coe_period_div_mem_torsionBy (1 : ℚ))
            rw [h0, ofAdd_zero, map_one]⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl })
    (fun m n ψ hmn ↦ by
      dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
      rw [← map_pow, ← ofAdd_nsmul]
      have hdiv : ((m : ℕ) / (n : ℕ)) ∣ (m : ℕ) := Nat.div_dvd_of_dvd hmn
      have hmdiv : (m : ℕ) / ((m : ℕ) / (n : ℕ)) = (n : ℕ) := Nat.div_div_self hmn m.2.1
      rw [AddCircle.nsmul_coe_period_div (1 : ℚ) hdiv, hmdiv])

/-- The `n`-th level component of `PaperLib.PrimeToPTateModule.ofRatCircleChar E ψ` is
`ψ([1 / n])`. -/
@[simp, grind =]
theorem coe_proj_ofRatCircleChar (ψ : Multiplicative (AddCircle (1 : ℚ)) →* Eˣ)
    (n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1}) :
    (proj n (ofRatCircleChar E ψ) : Eˣ) =
      ψ (.ofAdd (((1 : ℚ) / (n : ℕ) : ℚ) : AddCircle (1 : ℚ))) := by
  rw [ofRatCircleChar, proj_lift]
  rfl

/-- **Unconditional `ℚ/ℤ` character duality for the full roots-of-unity Tate module.**
For any commutative monoid `E`, sending `ζ = (ζ_n)_n` to `[k / n] ↦ ζ_n ^ k` defines a canonical
group isomorphism `PrimeToPTateModule 1 E ≃* (Multiplicative (AddCircle (1 : ℚ)) →* Eˣ)` with
inverse `ψ ↦ (ψ([1 / n]))_n`. -/
@[expose] noncomputable def ratCircleCharMulEquiv :
    PrimeToPTateModule 1 E ≃* (Multiplicative (AddCircle (1 : ℚ)) →* Eˣ) :=
  MonoidHom.toMulEquiv (ratCircleChar E) (ofRatCircleChar E)
    (MonoidHom.ext fun ζ ↦ ext fun n ↦ Subtype.ext <| by
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, coe_proj_ofRatCircleChar]
      simpa using ratCircleChar_ofAdd_intCast_div E ζ n 1)
    (MonoidHom.ext fun ψ ↦ MonoidHom.ext fun u ↦ by
      obtain ⟨q, rfl⟩ := exists_ofAdd_coe_ratCircle u
      let n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1} := ⟨q.den, q.den_nz, Nat.coprime_one_right _⟩
      have hq : q = (q.num : ℚ) / (n : ℕ) := (Rat.num_div_den q).symm
      rw [MonoidHom.comp_apply, MonoidHom.id_apply, hq, ratCircleChar_ofAdd_intCast_div,
        coe_proj_ofRatCircleChar, ← map_zpow, ← ofAdd_zsmul]
      congr 2
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_one_div])

/-- Unfolding identity for `PaperLib.PrimeToPTateModule.ratCircleCharMulEquiv`. -/
theorem ratCircleCharMulEquiv_def :
    (ratCircleCharMulEquiv E).toMonoidHom = ratCircleChar E :=
  rfl

@[simp, grind =]
theorem ratCircleCharMulEquiv_apply (ζ : PrimeToPTateModule 1 E) :
    ratCircleCharMulEquiv E ζ = ratCircleChar E ζ :=
  rfl

@[simp, grind =]
theorem ratCircleCharMulEquiv_symm_apply (ψ : Multiplicative (AddCircle (1 : ℚ)) →* Eˣ) :
    (ratCircleCharMulEquiv E).symm ψ = ofRatCircleChar E ψ :=
  rfl

/-- Naturality of `ratCircleChar` with respect to any monoid homomorphism `f : E →* F`. -/
@[simp, grind =]
theorem ratCircleChar_map {F : Type*} [CommMonoid F] (f : E →* F)
    (ζ : PrimeToPTateModule 1 E) :
    ratCircleChar F (map f ζ) = (Units.map f).comp (ratCircleChar E ζ) := by
  refine MonoidHom.ext fun u ↦ ?_
  obtain ⟨q, rfl⟩ := exists_ofAdd_coe_ratCircle u
  let n : {m : ℕ // m ≠ 0 ∧ m.Coprime 1} := ⟨q.den, q.den_nz, Nat.coprime_one_right _⟩
  have hq : q = (q.num : ℚ) / (n : ℕ) := (Rat.num_div_den q).symm
  rw [MonoidHom.comp_apply, hq, ratCircleChar_ofAdd_intCast_div,
    ratCircleChar_ofAdd_intCast_div, map_zpow, proj_map]
  rfl

/-- Naturality of `ratCircleCharMulEquiv` with respect to any monoid homomorphism `f : E →* F`. -/
@[grind =]
theorem ratCircleCharMulEquiv_map {F : Type*} [CommMonoid F] (f : E →* F)
    (ζ : PrimeToPTateModule 1 E) :
    ratCircleCharMulEquiv F (map f ζ) =
      (Units.map f).comp (ratCircleCharMulEquiv E ζ) :=
  ratCircleChar_map E f ζ

end RatCircle

end PaperLib.PrimeToPTateModule

end
