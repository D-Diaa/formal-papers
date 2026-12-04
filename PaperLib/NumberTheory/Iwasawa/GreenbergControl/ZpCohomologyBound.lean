/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GreenbergControl.OrdinaryFiltration
public import PaperLib.NumberTheory.Iwasawa.GreenbergControl.ZpCohomologyBase
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Transgression
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension

/-!
# $\mathbb{Z}_p$-Tower Restriction Surjectivity, Mazur's Uniform Kernel Bound, and Sharpness

Building on `PaperLib.Iwasawa.ZpCohomology` (`ZpCohomologyBase.lean`), this module establishes
the global and local control mechanisms for continuous Galois cohomology along
$\mathbb{Z}_p$-towers, paired with concrete cyclotomic instantiations and sharpness
counterexamples under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Global and local $\mathbb{Z}_p$-quotient restriction surjectivity and kernel duality**:
   For any profinite group $G$, closed normal subgroup $N \trianglelefteq G$ with
   `IsZpTopologicalGroup p (G ⧸ N)`, and discrete $p$-primary torsion continuous $G$-module $A$,
   the invariant submodule $A^N$ is again discrete $p$-primary torsion, so $H^2(G / N, A^N) = 0$.
   The five-term inflation-restriction-transgression exact sequence forces restriction
   `explicitResConj1 G A N : H1 G A →+ H1ConjInvariants G A N` to be **surjective**, with kernel
   isomorphic via inflation to $H^1(G / N, A^N)$. When $A^N$ is finite, Herbrand duality gives
   $|\ker(\mathrm{explicitResConj1}\, G\, A\, N)| = |H^0(G / N, A^N)| = |H^0(G, A)| \le |A^N|$,
   and specializes on Greenberg's two-step ordinary filtration to
   $|H^1_{\mathrm{unr}}(G, I, F^- A)| = |H^0(G, F^- A)|$ and the equality criterion
   $H^0(G, F^- A) = 0 \implies \mathcal{L}_{\mathrm{Gr}}(G, I, A) = \mathcal{L}_+(G, A)$.
2. **Mazur's uniform $n$-independent kernel bound across all layers of a $\mathbb{Z}_p$-tower**:
   Pulling back the canonical filtration `zpGroupLevel p hZN n` along $G \to G / N$ defines the
   layer subgroups $G_n \trianglelefteq G$ ($N \le G_n$, $[G : G_n] = p^n$, $\bigcap_n G_n = N$)
   with relative normal subgroups $N_n = N \cap G_n$ satisfying $G_n / N_n \simeq_{\mathrm{top}}
   \Gamma_n \simeq_{\mathrm{top}} \mathbb{Z}_p$. At every layer $n \in \mathbb{N}$, restriction
   $H^1(G_n, A) \to H^1(N_n, A)^{G_n / N_n}$ is surjective and, whenever $A^N$ is finite,
   $|\ker(\mathrm{res}_n)| = |H^0(G_n / N_n, A^{N_n})| \le |A^N|$ holds uniformly in $n$.
3. **Concrete cyclotomic tower witnesses and sharpness counterexamples**:
   - Concrete witnesses on `Multiplicative ℤ_[p]` and the rational cyclotomic tower
     `ratCyclotomicZpChar p : Field.absoluteGaloisGroup ℚ →ₜ* Multiplicative ℤ_[p]`.
   - **Sharpness Counterexample 1 (Torsion group $\Gamma = \mathbb{Z}/p\mathbb{Z}$)**: the explicit
     carry $2$-cocycle $(g, h) \mapsto \lfloor (g + h) / p \rfloor \bmod p$ witnesses
     $H^2(\mathrm{Multiplicative}\,(\mathrm{ZMod}\, p), \mathbb{Z}/p\mathbb{Z}) \neq 0$, and
     Serre's open-subgroup theorem forces $\mathrm{cd}_p(\mathrm{Multiplicative}\,(\mathrm{ZMod}\,
     p)) = \infty$, showing torsion-freeness of $\mathbb{Z}_p$ is indispensable for $H^2 = 0$.
   - **Sharpness Counterexample 2 (Infinite Prüfer module $M = \mathbb{Q}_p / \mathbb{Z}_p$)**:
     on `ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])` with trivial $\mathbb{Z}_p$-action, all hypotheses
     except `[Finite A^N]` hold, yet $H^1(\mathbb{Z}_p, \mathbb{Q}_p / \mathbb{Z}_p) \simeq_+
     \mathbb{Q}_p / \mathbb{Z}_p$ and $\ker(\mathrm{res})$ are infinite, proving finiteness of
     $A^N$ is indispensable for a finite restriction kernel.

## Main declarations

* `PaperLib.Iwasawa.ZpCohomology.isAddPGroup_fixedPoints`,
  `PaperLib.Iwasawa.ZpCohomology.subsingleton_H2_quotient_fixedPoints`:
  stability of $p$-primary torsion under $N$-invariants and vanishing of $H^2(G / N, A^N)$.
* `PaperLib.Iwasawa.ZpCohomology.surjective_explicitResConj1_of_isZpQuotient`,
  `PaperLib.Iwasawa.ZpCohomology.kerExplicitResConj1Equiv`,
  `PaperLib.Iwasawa.ZpCohomology.quotientInfl1EquivH1ConjInvariants`:
  surjectivity and inflation-kernel identification for $H^1(G, A) \to H^1(N, A)^{G / N}$.
* `PaperLib.Iwasawa.ZpCohomology.natCard_ker_explicitResConj1_eq_natCard_H0`,
  `PaperLib.Iwasawa.ZpCohomology.natCard_ker_explicitResConj1_le_natCard_fixedPoints`,
  `PaperLib.Iwasawa.ZpCohomology.greenberg_unramified_card_and_strict_eq`:
  single-level Mazur kernel formula/bound and Greenberg unramified vanishing criterion.
* `PaperLib.Iwasawa.ZpCohomology.zpQuotientLayerSubgroup`,
  `PaperLib.Iwasawa.ZpCohomology.zpQuotientLayerRelKernel`,
  `PaperLib.Iwasawa.ZpCohomology.zpQuotientLayerQuotEquiv`,
  `PaperLib.Iwasawa.ZpCohomology.surjective_explicitResConj1_zpQuotientLayer`,
  `PaperLib.Iwasawa.ZpCohomology.natCard_ker_explicitResConj1_zpQuotientLayer_le`:
  uniform $n$-independent Mazur control bound along all layers of a $\mathbb{Z}_p$-tower.
* `PaperLib.Iwasawa.ZpCohomology.ratCyclotomicTower_surjective_and_ker_card`:
  concrete cyclotomic $\mathbb{Z}_p$-tower witness over $\mathbb{Q}$.
* `PaperLib.Iwasawa.ZpCohomology.zmodCarryCocycle`,
  `PaperLib.Iwasawa.ZpCohomology.nontrivial_H2_multiplicative_zmod`,
  `PaperLib.Iwasawa.ZpCohomology.cohomologicalDimensionAt_multiplicative_zmod_eq_top`:
  sharpness counterexample on `Multiplicative (ZMod p)`.
* `PaperLib.Iwasawa.ZpCohomology.isAddPGroup_padicQuotientInt`,
  `PaperLib.Iwasawa.ZpCohomology.padicIntH1QuotientIntEquiv`,
  `PaperLib.Iwasawa.ZpCohomology.infinite_H1_padicInt_quotientInt`,
  `PaperLib.Iwasawa.ZpCohomology.infinite_ker_explicitResConj1_padicInt_quotientInt`:
  sharpness counterexample on $\mathbb{Q}_p / \mathbb{Z}_p$.

## References

* R. Greenberg (1989), *Iwasawa theory for $p$-adic representations*, Adv. Stud. Pure Math. 17,
  97–137.
* R. Greenberg (1999), *Iwasawa theory for elliptic curves*, LNM 1716, Springer, 51–144.
* B. Mazur (1972), *Rational points of abelian varieties with values in towers of number fields*,
  Invent. Math. 18, 183–266.
-/

public section

open Iwasawa

namespace PaperLib.Iwasawa.ZpCohomology

open MulAction TauCeti TauCeti.ContCohomology

universe u v

/-! ### 1. Global/local $\mathbb{Z}_p$-quotient restriction surjectivity and single-level bound -/

section ZpQuotientControl

/-- The fixed-point subgroup $A^N = \mathrm{FixedPoints.addSubgroup}\, N\, A$ of a $p$-primary
torsion $G$-module $A$ is again $p$-primary torsion (`IsAddPGroup p`). -/
theorem isAddPGroup_fixedPoints {p : ℕ} {G : Type u} [Group G]
    {A : Type v} [AddCommGroup A] [DistribMulAction G A]
    (N : Subgroup G) (hA : IsAddPGroup p A) :
    IsAddPGroup p (FixedPoints.addSubgroup N A) := by
  intro x
  obtain ⟨k, hk⟩ := hA x.1
  exact ⟨k, Subtype.ext hk⟩

/-- Additive isomorphism between equal additive subgroups of an additive group. -/
@[expose] def addSubgroupCongr {B : Type*} [AddGroup B] {S₁ S₂ : AddSubgroup B} (h : S₁ = S₂) :
    S₁ ≃+ S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

section SingleLevelQuotient

variable {p : ℕ} [Fact p.Prime]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type v} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  {N : Subgroup G} [N.Normal]

/-- When $G / N$ is a topological $\mathbb{Z}_p$-group and $A$ is discrete $p$-primary torsion,
$H^2(G / N, A^N)$ vanishes. -/
theorem subsingleton_H2_quotient_fixedPoints (hZN : IsZpTopologicalGroup p (G ⧸ N))
    (hA : IsAddPGroup p A) :
    Subsingleton (H2 (G ⧸ N) (FixedPoints.addSubgroup N A)) :=
  subsingleton_H2_of_isZpTopologicalGroup hZN (FixedPoints.addSubgroup N A)
    (isAddPGroup_fixedPoints N hA)

/-- Canonical inflation isomorphism identifying $H^1(G / N, A^N)$ with the kernel of
`explicitResConj1 G A N`. -/
@[expose] noncomputable def kerExplicitResConj1Equiv :
    H1 (G ⧸ N) (FixedPoints.addSubgroup N A) ≃+ (explicitResConj1 G A N).ker :=
  (AddEquiv.ofBijective (explicitInfl1 G A N).rangeRestrict
    ⟨fun _ _ hab ↦ explicitInfl1_injective G A N (congrArg Subtype.val hab),
      AddMonoidHom.rangeRestrict_surjective (explicitInfl1 G A N)⟩).trans
    (addSubgroupCongr (explicitInfResConj_exact G A N))

/-- Canonical inflation isomorphism identifying $H^1(G / N, A^N)$ with the kernel of
`explicitRes1 G A N`. -/
@[expose] noncomputable def kerExplicitRes1Equiv :
    H1 (G ⧸ N) (FixedPoints.addSubgroup N A) ≃+ (explicitRes1 G A N).ker :=
  (AddEquiv.ofBijective (explicitInfl1 G A N).rangeRestrict
    ⟨fun _ _ hab ↦ explicitInfl1_injective G A N (congrArg Subtype.val hab),
      AddMonoidHom.rangeRestrict_surjective (explicitInfl1 G A N)⟩).trans
    (addSubgroupCongr (explicitInfRes_exact G A N))

/-- Underlying coercion formula for `kerExplicitResConj1Equiv`. -/
@[simp]
theorem coe_kerExplicitResConj1Equiv (x : H1 (G ⧸ N) (FixedPoints.addSubgroup N A)) :
    ((kerExplicitResConj1Equiv x : (explicitResConj1 G A N).ker) : H1 G A) =
      explicitInfl1 G A N x :=
  rfl

section ProfiniteAmbient

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- When $N \trianglelefteq G$ is closed normal in a profinite group $G$ with $\mathbb{Z}_p$
quotient $G / N$ and $A$ is discrete $p$-primary torsion, the transgression
`transgression G A N hN : H1ConjInvariants G A N →+ H2 (G ⧸ N) (FixedPoints.addSubgroup N A)`
vanishes identically. -/
theorem transgression_eq_zero_of_isZpQuotient (hN : IsClosed (N : Set G))
    (hZN : IsZpTopologicalGroup p (G ⧸ N)) (hA : IsAddPGroup p A) :
    transgression G A N hN = 0 := by
  have hSub := subsingleton_H2_quotient_fixedPoints hZN hA
  ext y
  exact hSub.elim _ _

/-- **Global/Local $\mathbb{Z}_p$-Quotient Restriction Surjectivity**: for any profinite group $G$,
closed normal subgroup $N \trianglelefteq G$ with `IsZpTopologicalGroup p (G ⧸ N)`, and discrete
$p$-primary torsion continuous $G$-module $A$, restriction
`explicitResConj1 G A N : H1 G A →+ H1ConjInvariants G A N` is **surjective**. -/
theorem surjective_explicitResConj1_of_isZpQuotient (hN : IsClosed (N : Set G))
    (hZN : IsZpTopologicalGroup p (G ⧸ N)) (hA : IsAddPGroup p A) :
    Function.Surjective (explicitResConj1 G A N) := by
  rw [← AddMonoidHom.range_eq_top, fiveTerm_exact_H1N G A N hN,
    transgression_eq_zero_of_isZpQuotient hN hZN hA, AddMonoidHom.ker_zero]

/-- Equivalent range formulation: `(explicitRes1 G A N).range = H1ConjInvariants G A N`. -/
theorem range_explicitRes1_eq_H1ConjInvariants_of_isZpQuotient (hN : IsClosed (N : Set G))
    (hZN : IsZpTopologicalGroup p (G ⧸ N)) (hA : IsAddPGroup p A) :
    (explicitRes1 G A N).range = H1ConjInvariants G A N := by
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ explicitRes1_mem_conjInvariants G A N x) fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := surjective_explicitResConj1_of_isZpQuotient hN hZN hA ⟨y, hy⟩
  exact ⟨x, by simpa using congrArg Subtype.val hx⟩

/-- First-isomorphism-theorem identification of $H^1(G, A) / \mathrm{im}(\mathrm{infl})$ with the
invariant restriction target $H^1(N, A)^{G / N}$. -/
@[expose] noncomputable def quotientInfl1EquivH1ConjInvariants (hN : IsClosed (N : Set G))
    (hZN : IsZpTopologicalGroup p (G ⧸ N)) (hA : IsAddPGroup p A) :
    (H1 G A ⧸ (explicitInfl1 G A N).range) ≃+ H1ConjInvariants G A N :=
  (QuotientAddGroup.quotientAddEquivOfEq (explicitInfResConj_exact G A N)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (explicitResConj1 G A N)
      (surjective_explicitResConj1_of_isZpQuotient hN hZN hA))

end ProfiniteAmbient

/-- Finiteness of the restriction kernel `(explicitResConj1 G A N).ker` when $G / N$ is a
$\mathbb{Z}_p$-group and $A^N$ is finite. -/
theorem finite_ker_explicitResConj1_of_isZpQuotient (hZN : IsZpTopologicalGroup p (G ⧸ N))
    (hA : IsAddPGroup p A) [Finite (FixedPoints.addSubgroup N A)] :
    Finite (explicitResConj1 G A N).ker := by
  let _ : Finite (H1 (G ⧸ N) (FixedPoints.addSubgroup N A)) :=
    finite_H1_of_isZpTopologicalGroup hZN (FixedPoints.addSubgroup N A)
      (isAddPGroup_fixedPoints N hA)
  exact Finite.of_equiv _ kerExplicitResConj1Equiv.toEquiv

/-- **Exact Restriction Kernel Cardinality Formula**: when $G / N$ is a topological
$\mathbb{Z}_p$-group and $A^N$ is finite $p$-primary torsion,
$|\ker(\mathrm{explicitResConj1}\, G\, A\, N)| = |H^0(G / N, A^N)|$. -/
theorem natCard_ker_explicitResConj1_eq_natCard_H0 (hZN : IsZpTopologicalGroup p (G ⧸ N))
    (hA : IsAddPGroup p A) [Finite (FixedPoints.addSubgroup N A)] :
    Nat.card (explicitResConj1 G A N).ker =
      Nat.card (H0 (G ⧸ N) (FixedPoints.addSubgroup N A)) := by
  rw [← Nat.card_congr kerExplicitResConj1Equiv.toEquiv]
  exact natCard_H1_eq_natCard_H0_of_isZpTopologicalGroup hZN (FixedPoints.addSubgroup N A)
    (isAddPGroup_fixedPoints N hA)

/-- Ambient-$H^0$ form of the restriction kernel cardinality:
$|\ker(\mathrm{explicitResConj1}\, G\, A\, N)| = |H^0(G, A)|$. -/
theorem natCard_ker_explicitResConj1_eq_natCard_ambient_H0 (hZN : IsZpTopologicalGroup p (G ⧸ N))
    (hA : IsAddPGroup p A) [Finite (FixedPoints.addSubgroup N A)] :
    Nat.card (explicitResConj1 G A N).ker = Nat.card (H0 G A) := by
  rw [natCard_ker_explicitResConj1_eq_natCard_H0 hZN hA]
  exact Nat.card_congr (explicitInfl0Equiv G A N).toEquiv

/-- **Single-Level Mazur Kernel Bound**: when $G / N$ is a topological $\mathbb{Z}_p$-group and
$A^N$ is finite $p$-primary torsion,
$|\ker(\mathrm{explicitResConj1}\, G\, A\, N)| \le |A^N|$. -/
theorem natCard_ker_explicitResConj1_le_natCard_fixedPoints (hZN : IsZpTopologicalGroup p (G ⧸ N))
    (hA : IsAddPGroup p A) [Finite (FixedPoints.addSubgroup N A)] :
    Nat.card (explicitResConj1 G A N).ker ≤ Nat.card (FixedPoints.addSubgroup N A) := by
  rw [← Nat.card_congr kerExplicitResConj1Equiv.toEquiv]
  exact natCard_H1_le_natCard_of_isZpTopologicalGroup hZN (FixedPoints.addSubgroup N A)
    (isAddPGroup_fixedPoints N hA)

/-- Companion bound for `explicitRes1 G A N`:
$|\ker(\mathrm{explicitRes1}\, G\, A\, N)| = |H^0(G, A)| \le |A^N|$. -/
theorem natCard_ker_explicitRes1_le_natCard_fixedPoints (hZN : IsZpTopologicalGroup p (G ⧸ N))
    (hA : IsAddPGroup p A) [Finite (FixedPoints.addSubgroup N A)] :
    Nat.card (explicitRes1 G A N).ker = Nat.card (H0 G A) ∧
      Nat.card (explicitRes1 G A N).ker ≤ Nat.card (FixedPoints.addSubgroup N A) := by
  have heq : Nat.card (explicitRes1 G A N).ker = Nat.card (explicitResConj1 G A N).ker :=
    Nat.card_congr (kerExplicitRes1Equiv.symm.trans kerExplicitResConj1Equiv).toEquiv
  rw [heq]
  exact ⟨natCard_ker_explicitResConj1_eq_natCard_ambient_H0 hZN hA,
    natCard_ker_explicitResConj1_le_natCard_fixedPoints hZN hA⟩

/-- **Greenberg Unramified Defect Bound & Vanishing Criterion**: for a discrete ordinary two-step
filtration $\mathcal{F}$ over $(G, I)$ whose residual Frobenius quotient $G / I$ is a topological
$\mathbb{Z}_p$-group and whose quotient $F^- A$ is $p$-primary torsion with finite inertia
invariants $(F^- A)^I$, one has $|H^1_{\mathrm{unr}}(G, I, F^- A)| = |H^0(G, F^- A)|$, and if
$H^0(G, F^- A) = 0$ then $\mathcal{L}_{\mathrm{Gr}}(G, I, A) = \mathcal{L}_+(G, A)$. -/
theorem greenberg_unramified_card_and_strict_eq
    {I : Subgroup G} [I.Normal]
    {FPlus FMinus : Type v}
    [AddCommGroup FPlus] [TopologicalSpace FPlus] [DiscreteTopology FPlus]
    [DistribMulAction G FPlus] [ContinuousSMul G FPlus]
    [AddCommGroup FMinus] [TopologicalSpace FMinus] [DiscreteTopology FMinus]
    [DistribMulAction G FMinus] [ContinuousSMul G FMinus]
    (ℱ : DiscreteOrdinaryFiltration G I FPlus A FMinus)
    (hZI : IsZpTopologicalGroup p (G ⧸ I)) (hFM : IsAddPGroup p FMinus)
    [Finite (FixedPoints.addSubgroup I FMinus)] :
    Nat.card ℱ.unramifiedQuotientCond = Nat.card (H0 G FMinus) ∧
      (Subsingleton (H0 G FMinus) → ℱ.greenbergLocalCond = ℱ.strictFilPlusCond) := by
  refine ⟨(natCard_ker_explicitRes1_le_natCard_fixedPoints hZI hFM).1, fun hSub0 ↦ ?_⟩
  have hSubQ : Subsingleton (H0 (G ⧸ I) (FixedPoints.addSubgroup I FMinus)) :=
    (explicitInfl0Equiv G FMinus I).toEquiv.subsingleton
  let _ : Subsingleton (H1 (G ⧸ I) (FixedPoints.addSubgroup I FMinus)) :=
    (subsingleton_H1_iff_subsingleton_H0_of_isZpTopologicalGroup hZI
      (FixedPoints.addSubgroup I FMinus) (isAddPGroup_fixedPoints I hFM)).mpr hSubQ
  exact ℱ.greenbergLocalCond_eq_strictFilPlusCond_of_subsingleton_infl

end SingleLevelQuotient

/-! ### 2. Uniform Mazur kernel bound across all finite layers of a $\mathbb{Z}_p$-quotient tower -/

section TowerFiltration

variable (p : ℕ) [Fact p.Prime]
  {G : Type u} [Group G] [TopologicalSpace G]
  (N : Subgroup G) [N.Normal] (hZN : IsZpTopologicalGroup p (G ⧸ N))

/-- The $n$-th open normal layer subgroup $G_n \trianglelefteq G$ ($N \le G_n$, $[G : G_n] = p^n$)
of a group $G$ equipped with a normal subgroup $N$ such that $G / N \simeq_{\mathrm{top}}
\mathbb{Z}_p$, obtained by pulling back `zpGroupLevel p hZN n` along $G \to G / N$. -/
@[expose] noncomputable def zpQuotientLayerSubgroup (n : ℕ) : OpenNormalSubgroup G :=
  (zpGroupLevel p hZN n).comap (QuotientGroup.mk' N) QuotientGroup.continuous_mk

/-- The relative normal subgroup $N_n = N \cap G_n \trianglelefteq G_n$ inside the $n$-th layer
subgroup $G_n = (\mathrm{zpQuotientLayerSubgroup}\, p\, N\, hZN\, n).\mathrm{toSubgroup}$. -/
@[expose] noncomputable def zpQuotientLayerRelKernel (n : ℕ) :
    Subgroup (zpQuotientLayerSubgroup p N hZN n).toSubgroup :=
  N.subgroupOf (zpQuotientLayerSubgroup p N hZN n).toSubgroup

/-- Normality of `zpQuotientLayerRelKernel p N hZN n` inside `zpQuotientLayerSubgroup p N hZN n`. -/
instance instNormalZpQuotientLayerRelKernel (n : ℕ) :
    (zpQuotientLayerRelKernel p N hZN n).Normal :=
  Subgroup.normal_subgroupOf

/-- Every tower layer subgroup $G_n$ contains $N$. -/
theorem le_zpQuotientLayerSubgroup (n : ℕ) :
    N ≤ (zpQuotientLayerSubgroup p N hZN n).toSubgroup := by
  intro g hg
  change QuotientGroup.mk' N g ∈ zpGroupLevel p hZN n
  rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff g).mpr hg]
  exact (zpGroupLevel p hZN n).one_mem

/-- At level `0`, `zpQuotientLayerSubgroup p N hZN 0` is `⊤`. -/
@[simp]
theorem zpQuotientLayerSubgroup_zero :
    zpQuotientLayerSubgroup p N hZN 0 = ⊤ := by
  ext g
  change QuotientGroup.mk' N g ∈ zpGroupLevel p hZN 0 ↔ _
  simp

/-- The index $[G : G_n]$ of the $n$-th tower layer subgroup equals $p^n$. -/
@[simp]
theorem index_zpQuotientLayerSubgroup (n : ℕ) :
    (zpQuotientLayerSubgroup p N hZN n).toSubgroup.index = p ^ n := by
  change ((zpGroupLevel p hZN n).toSubgroup.comap (QuotientGroup.mk' N)).index = p ^ n
  rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), index_zpGroupLevel]

/-- The intersection $\bigcap_{n \in \mathbb{N}} G_n$ of all tower layer subgroups equals $N$. -/
@[simp]
theorem iInf_zpQuotientLayerSubgroup :
    (⨅ n : ℕ, (zpQuotientLayerSubgroup p N hZN n).toSubgroup) = N := by
  refine le_antisymm (fun g hg ↦ ?_)
    (le_iInf fun n ↦ le_zpQuotientLayerSubgroup p N hZN n)
  have hmem : QuotientGroup.mk' N g ∈ ⨅ n : ℕ, (zpGroupLevel p hZN n).toSubgroup :=
    Subgroup.mem_iInf.mpr fun n ↦ Subgroup.mem_iInf.mp hg n
  rw [iInf_zpGroupLevel p hZN, Subgroup.mem_bot, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at hmem
  exact hmem

/-- When $N$ is closed in $G$, the relative subgroup $N_n = N.\mathrm{subgroupOf}\, G_n$ is closed
in $G_n$. -/
theorem isClosed_zpQuotientLayerRelKernel (hN : IsClosed (N : Set G)) (n : ℕ) :
    IsClosed ((zpQuotientLayerRelKernel p N hZN n :
      Subgroup (zpQuotientLayerSubgroup p N hZN n).toSubgroup) :
        Set (zpQuotientLayerSubgroup p N hZN n).toSubgroup) :=
  hN.preimage continuous_subtype_val

/-- Since $N \le G_n$, the fixed-point subgroup $A^{N_n}$ coincides additively with $A^N$. -/
@[expose] def fixedPointsZpQuotientLayerEquiv
    (A : Type v) [AddCommGroup A] [DistribMulAction G A] (n : ℕ) :
    FixedPoints.addSubgroup (zpQuotientLayerRelKernel p N hZN n) A ≃+
      FixedPoints.addSubgroup N A where
  toFun x := ⟨x.1, (FixedPoints.mem_addSubgroup N A x.1).mpr fun g ↦
    (FixedPoints.mem_addSubgroup _ A x.1).mp x.2
      ⟨⟨g.1, le_zpQuotientLayerSubgroup p N hZN n g.2⟩, g.2⟩⟩
  invFun y := ⟨y.1, (FixedPoints.mem_addSubgroup _ A y.1).mpr fun g ↦
    (FixedPoints.mem_addSubgroup N A y.1).mp y.2 ⟨g.1.1, g.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Topological group isomorphism identifying the $n$-th layer quotient $G_n / N_n$ with the open
subgroup $\Gamma_n = (\mathrm{zpGroupLevel}\, p\, hZN\, n).\mathrm{toSubgroup} \le G / N$. -/
@[expose] noncomputable def zpQuotientLayerQuotEquiv [IsTopologicalGroup G] [CompactSpace G]
    (n : ℕ) :
    ((zpQuotientLayerSubgroup p N hZN n).toSubgroup ⧸ zpQuotientLayerRelKernel p N hZN n) ≃ₜ*
      (zpGroupLevel p hZN n).toSubgroup := by
  set Gn := (zpQuotientLayerSubgroup p N hZN n).toSubgroup
  set Nn := zpQuotientLayerRelKernel p N hZN n
  set Γn := (zpGroupLevel p hZN n).toSubgroup
  let φ : Gn →* Γn :=
    { toFun x := ⟨QuotientGroup.mk' N x.1, x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' x y := Subtype.ext (map_mul _ x.1 y.1) }
  have hφ_cont : Continuous φ :=
    (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    exact ⟨⟨g, hq⟩, rfl⟩
  have hφ_ker : φ.ker = Nn := by
    ext x
    rw [MonoidHom.mem_ker, Subtype.ext_iff]
    change QuotientGroup.mk' N x.1 = 1 ↔ x.1 ∈ N
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  let eMul : (Gn ⧸ Nn) ≃* Γn :=
    (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have he_cont : Continuous eMul :=
    (QuotientGroup.isQuotientMap_mk Nn).continuous_iff.mpr hφ_cont
  have hGnClosed : IsClosed (Gn : Set G) :=
    (zpQuotientLayerSubgroup p N hZN n).toOpenSubgroup.isClosed
  let _ : CompactSpace Gn := isCompact_iff_compactSpace.mp hGnClosed.isCompact
  let _ : CompactSpace (Gn ⧸ Nn) := Quotient.compactSpace
  let _ : T2Space (G ⧸ N) := IsZpTopologicalGroup.t2Space hZN
  have he_symm : Continuous eMul.symm :=
    he_cont.continuous_symm_of_equiv_compact_to_t2 (f := eMul.toEquiv)
  exact ContinuousMulEquiv.mk eMul he_cont he_symm

/-- Every layer quotient $G_n / N_n$ in a $\mathbb{Z}_p$-quotient tower of a compact group $G$ is
itself a topological $\mathbb{Z}_p$-group. -/
theorem isZpTopologicalGroup_quotient_zpQuotientLayer [IsTopologicalGroup G] [CompactSpace G]
    (n : ℕ) :
    IsZpTopologicalGroup p
      ((zpQuotientLayerSubgroup p N hZN n).toSubgroup ⧸ zpQuotientLayerRelKernel p N hZN n) :=
  IsZpTopologicalGroup.of_continuousMulEquiv
    (zpQuotientLayerQuotEquiv p N hZN n) (isZpTopologicalGroup_zpGroupLevel p hZN n)

section MazurTowerTheorem

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  (A : Type v) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]

/-- **Layerwise Restriction Surjectivity Along a $\mathbb{Z}_p$-Tower**: for every layer
$n \in \mathbb{N}$ of a profinite $\mathbb{Z}_p$-quotient tower $(G_n, N_n)$ and every discrete
$p$-primary torsion continuous $G$-module $A$, restriction
`explicitResConj1 G_n A N_n : H1 G_n A →+ H1ConjInvariants G_n A N_n` is surjective. -/
theorem surjective_explicitResConj1_zpQuotientLayer (hN : IsClosed (N : Set G))
    (hA : IsAddPGroup p A) (n : ℕ) :
    Function.Surjective
      (explicitResConj1 (zpQuotientLayerSubgroup p N hZN n).toSubgroup A
        (zpQuotientLayerRelKernel p N hZN n)) := by
  have hGnClosed : IsClosed ((zpQuotientLayerSubgroup p N hZN n).toSubgroup : Set G) :=
    (zpQuotientLayerSubgroup p N hZN n).toOpenSubgroup.isClosed
  let _ : CompactSpace (zpQuotientLayerSubgroup p N hZN n).toSubgroup :=
    isCompact_iff_compactSpace.mp hGnClosed.isCompact
  exact surjective_explicitResConj1_of_isZpQuotient
    (isClosed_zpQuotientLayerRelKernel p N hZN hN n)
    (isZpTopologicalGroup_quotient_zpQuotientLayer p N hZN n) hA

omit [TotallyDisconnectedSpace G] in
/-- **Mazur's Uniform Global/Local Kernel Bound Along a $\mathbb{Z}_p$-Tower**: if $A$ is discrete
$p$-primary torsion and $A^N = A(K_\infty)$ is finite, then for *every* layer $n \in \mathbb{N}$:
`Nat.card (explicitResConj1 G_n A N_n).ker = Nat.card (H0 (G_n ⧸ N_n) A^{N_n})` and
`Nat.card (explicitResConj1 G_n A N_n).ker ≤ Nat.card (FixedPoints.addSubgroup N A)`
uniformly and independently of $n$. -/
theorem natCard_ker_explicitResConj1_zpQuotientLayer_le
    (hA : IsAddPGroup p A) [Finite (FixedPoints.addSubgroup N A)] (n : ℕ) :
    Nat.card (explicitResConj1 (zpQuotientLayerSubgroup p N hZN n).toSubgroup A
        (zpQuotientLayerRelKernel p N hZN n)).ker =
      Nat.card (H0 ((zpQuotientLayerSubgroup p N hZN n).toSubgroup ⧸
          zpQuotientLayerRelKernel p N hZN n)
        (FixedPoints.addSubgroup (zpQuotientLayerRelKernel p N hZN n) A)) ∧
    Nat.card (explicitResConj1 (zpQuotientLayerSubgroup p N hZN n).toSubgroup A
        (zpQuotientLayerRelKernel p N hZN n)).ker ≤
      Nat.card (FixedPoints.addSubgroup N A) := by
  set eFix := fixedPointsZpQuotientLayerEquiv p N hZN A n
  let _ : Finite (FixedPoints.addSubgroup (zpQuotientLayerRelKernel p N hZN n) A) :=
    Finite.of_equiv (FixedPoints.addSubgroup N A) eFix.symm.toEquiv
  have hZQn := isZpTopologicalGroup_quotient_zpQuotientLayer p N hZN n
  refine ⟨natCard_ker_explicitResConj1_eq_natCard_H0 hZQn hA, ?_⟩
  calc Nat.card (explicitResConj1 (zpQuotientLayerSubgroup p N hZN n).toSubgroup A
          (zpQuotientLayerRelKernel p N hZN n)).ker
      ≤ Nat.card (FixedPoints.addSubgroup (zpQuotientLayerRelKernel p N hZN n) A) :=
          natCard_ker_explicitResConj1_le_natCard_fixedPoints hZQn hA
    _ = Nat.card (FixedPoints.addSubgroup N A) :=
          Nat.card_congr eFix.toEquiv

end MazurTowerTheorem

end TowerFiltration

end ZpQuotientControl

/-! ### 3. Concrete arithmetic witnesses and sharpness counterexamples -/

section ConcreteWitnessesAndCounterexamples

/-! #### 3A. Concrete witnesses on `Multiplicative ℤ_[p]` and `ratCyclotomicZpExtension` -/

/-- On `Multiplicative ℤ_[p]` with `N = ⊥`, the quotient `Multiplicative ℤ_[p] ⧸ ⊥` is a
topological $\mathbb{Z}_p$-group. -/
theorem isZpTopologicalGroup_padicInt_quotient_bot (p : ℕ) [Fact p.Prime] :
    IsZpTopologicalGroup p
      (Multiplicative ℤ_[p] ⧸ (⊥ : Subgroup (Multiplicative ℤ_[p]))) := by
  let eMul : (Multiplicative ℤ_[p] ⧸ (⊥ : Subgroup (Multiplicative ℤ_[p]))) ≃*
      Multiplicative ℤ_[p] :=
    QuotientGroup.quotientBot
  have hcont : Continuous eMul :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr continuous_id
  have hsymm : Continuous eMul.symm := QuotientGroup.continuous_mk
  exact ⟨ContinuousMulEquiv.mk eMul hcont hsymm⟩

/-- Concrete witness on the absolute Galois group of $\mathbb{Q}$: the quotient of
`Field.absoluteGaloisGroup ℚ` by `(ratCyclotomicZpChar p).ker` is a topological
$\mathbb{Z}_p$-group for every prime $p$. -/
theorem isZpTopologicalGroup_quotient_ratCyclotomicZpKer (p : ℕ) [Fact p.Prime] :
    IsZpTopologicalGroup p
      (Field.absoluteGaloisGroup ℚ ⧸ (ratCyclotomicZpChar p).ker) := by
  let ψbar : Field.absoluteGaloisGroup ℚ ⧸ (ratCyclotomicZpChar p).ker ≃* Multiplicative ℤ_[p] :=
    QuotientGroup.quotientKerEquivOfSurjective (ratCyclotomicZpChar p).toMonoidHom
      (surjective_ratCyclotomicZpChar p)
  have hcont : Continuous ψbar :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (ratCyclotomicZpChar p).continuous
  have hsymm : Continuous ψbar.symm :=
    hcont.continuous_symm_of_equiv_compact_to_t2 (f := ψbar.toEquiv)
  exact ⟨ContinuousMulEquiv.mk ψbar hcont hsymm⟩

/-- Concrete tower witness over $\mathbb{Q}$: for every prime $p$, integer $k \in \mathbb{N}$, and
cyclotomic layer $n \in \mathbb{N}$, the restriction map from the $n$-th cyclotomic absolute Galois
group $G_{\mathbb{Q}, n}$ to $G_{\mathbb{Q}_{\infty, p}}$ on trivial $\mathbb{Z}/p^k\mathbb{Z}$
coefficients is surjective with kernel of exact cardinality $p^k$. -/
theorem ratCyclotomicTower_surjective_and_ker_card (p : ℕ) [hp : Fact p.Prime] (k n : ℕ) :
    let hZ := isZpTopologicalGroup_quotient_ratCyclotomicZpKer p
    let Gn := (zpQuotientLayerSubgroup p (ratCyclotomicZpChar p).ker hZ n).toSubgroup
    let Nn := zpQuotientLayerRelKernel p (ratCyclotomicZpChar p).ker hZ n
    let A := TrivialZMod (Field.absoluteGaloisGroup ℚ) (p ^ k)
    Function.Surjective (explicitResConj1 Gn A Nn) ∧
      Nat.card (explicitResConj1 Gn A Nn).ker = p ^ k := by
  intro hZ Gn Nn A
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  have hCardA : Nat.card A = p ^ k := by
    have heq : A ≃ ZMod (p ^ k) := ⟨TrivialZMod.val, TrivialZMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr heq, Nat.card_zmod]
  have hAP : IsAddPGroup p A := IsAddPGroup.of_card hCardA
  have hClosedKer : IsClosed
      (((ratCyclotomicZpChar p).ker : Subgroup (Field.absoluteGaloisGroup ℚ)) :
        Set (Field.absoluteGaloisGroup ℚ)) :=
    isClosed_ker_ratCyclotomicZpChar p
  have hSurj := surjective_explicitResConj1_zpQuotientLayer p (ratCyclotomicZpChar p).ker hZ
    A hClosedKer hAP n
  have hZQn := isZpTopologicalGroup_quotient_zpQuotientLayer p (ratCyclotomicZpChar p).ker hZ n
  have hTrivGn : ∀ (g : Gn) (a : A), g • a = a := fun _ _ ↦ rfl
  have hH0Top : H0 Gn A = ⊤ := H0_eq_top_of_smul_eq_self hTrivGn
  have hCardKer : Nat.card (explicitResConj1 Gn A Nn).ker = p ^ k := by
    rw [natCard_ker_explicitResConj1_eq_natCard_ambient_H0 hZQn hAP, hH0Top,
      AddSubgroup.card_top, hCardA]
  exact ⟨hSurj, hCardKer⟩

/-! #### 3B. Sharpness 1: Torsion group $\Gamma = \mathbb{Z}/p\mathbb{Z}$ has $H^2 \neq 0$ -/

/-- The finite cyclic group `Multiplicative (ZMod p)` is not a topological $\mathbb{Z}_p$-group. -/
theorem not_isZpTopologicalGroup_multiplicative_zmod (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsZpTopologicalGroup p (Multiplicative (ZMod p)) := by
  intro hZ
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Infinite (Multiplicative (ZMod p)) := IsZpTopologicalGroup.infinite hZ
  exact not_finite (Multiplicative (ZMod p))

/-- Explicit carry $2$-cocycle $(g, h) \mapsto \lfloor (g + h) / p \rfloor \bmod p$ on
`Multiplicative (ZMod p)` with values in `TrivialZMod (Multiplicative (ZMod p)) p`. -/
@[expose] def zmodCarryCocycle (p : ℕ) [hp : Fact p.Prime] :
    Z2 (Multiplicative (ZMod p)) (TrivialZMod (Multiplicative (ZMod p)) p) :=
  let G := Multiplicative (ZMod p)
  let M := TrivialZMod G p
  ⟨fun gh : G × G ↦ ⟨(((gh.1.toAdd.val + gh.2.toAdd.val) / p : ℕ) : ZMod p)⟩, by
    refine mem_Z2_iff.mpr ⟨continuous_of_discreteTopology, ?_⟩
    rw [← d2_apply_eq_zero_iff]
    funext ⟨g, h, j⟩
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    set x : ℕ := g.toAdd.val
    set y : ℕ := h.toAdd.val
    set z : ℕ := j.toAdd.val
    have hgh : (g * h).toAdd.val = (x + y) % p := by
      rw [toAdd_mul, ZMod.val_add]
    have hhj : (h * j).toAdd.val = (y + z) % p := by
      rw [toAdd_mul, ZMod.val_add]
    have hdiv1 : (x + y) / p + ((x + y) % p + z) / p = (x + y + z) / p := by
      have h1 : x + y + z = p * ((x + y) / p) + ((x + y) % p + z) := by
        have hdm := Nat.div_add_mod (x + y) p
        omega
      rw [h1, Nat.mul_add_div hp.out.pos]
    have hdiv2 : (y + z) / p + (x + (y + z) % p) / p = (x + y + z) / p := by
      have h2 : x + y + z = p * ((y + z) / p) + (x + (y + z) % p) := by
        have hdm := Nat.div_add_mod (y + z) p
        omega
      rw [h2, Nat.mul_add_div hp.out.pos]
    have hNatEq : (y + z) / p + (x + (h * j).toAdd.val) / p =
        ((g * h).toAdd.val + z) / p + (x + y) / p := by
      rw [hhj, hgh, hdiv2, add_comm (((x + y) % p + z) / p), hdiv1]
    have hZModEq : (((y + z) / p : ℕ) : ZMod p) - ((((g * h).toAdd.val + z) / p : ℕ) : ZMod p) +
        (((x + (h * j).toAdd.val) / p : ℕ) : ZMod p) - (((x + y) / p : ℕ) : ZMod p) = 0 := by
      have hCast := congrArg (Nat.cast : ℕ → ZMod p) hNatEq
      push_cast at hCast
      linear_combination hCast
    rw [d2_apply, Pi.zero_apply]
    change TrivialZMod.mk ((((y + z) / p : ℕ) : ZMod p) -
      ((((g * h).toAdd.val + z) / p : ℕ) : ZMod p) +
      (((x + (h * j).toAdd.val) / p : ℕ) : ZMod p) - (((x + y) / p : ℕ) : ZMod p)) = 0
    rw [hZModEq]
    rfl⟩

/-- **Sharpness Counterexample 1a ($H^2(\mathbb{Z}/p\mathbb{Z}, \mathbb{Z}/p\mathbb{Z}) \neq 0$)**:
unlike $\mathbb{Z}_p$-groups, the finite cyclic $p$-group `Multiplicative (ZMod p)` has nontrivial
second cohomology on discrete $p$-torsion coefficients, witnessed by `zmodCarryCocycle p`. -/
theorem nontrivial_H2_multiplicative_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nontrivial (H2 (Multiplicative (ZMod p)) (TrivialZMod (Multiplicative (ZMod p)) p)) := by
  let G := Multiplicative (ZMod p)
  let M := TrivialZMod G p
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let _ : Fact (1 < p) := ⟨hp.out.one_lt⟩
  let g₁ : G := Multiplicative.ofAdd (1 : ZMod p)
  refine ⟨(zmodCarryCocycle p : H2 G M), 0, fun hZero ↦ ?_⟩
  have hMemB2 : (zmodCarryCocycle p : G × G → M) ∈ B2 G M :=
    AddSubgroup.mem_addSubgroupOf.mp ((QuotientAddGroup.eq_zero_iff (zmodCarryCocycle p)).mp hZero)
  obtain ⟨f, _, hf⟩ := mem_B2_iff'.mp hMemB2
  have hSumRhs : (∑ g : G, ((f g₁).val - (f (g * g₁)).val + (f g).val)) = 0 := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hShift : (∑ g : G, (f (g * g₁)).val) = ∑ g : G, (f g).val :=
      Equiv.sum_comp (Equiv.mulRight g₁) fun x : G ↦ (f x).val
    have hConst : (∑ _g : G, (f g₁).val) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card,
        nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hConst, hShift, zero_sub, neg_add_cancel]
  have hSumLhs : (∑ g : G, ((zmodCarryCocycle p : G × G → M) (g, g₁)).val) = 1 := by
    let eG : ZMod p ≃ G := Multiplicative.ofAdd
    rw [← Equiv.sum_comp eG fun x : G ↦ ((zmodCarryCocycle p : G × G → M) (x, g₁)).val]
    have hval1 : g₁.toAdd.val = 1 := ZMod.val_one p
    have hTerm : ∀ a : ZMod p,
        ((zmodCarryCocycle p : G × G → M) (eG a, g₁)).val =
          if a = ((p - 1 : ℕ) : ZMod p) then 1 else 0 := by
      intro a
      change (((a.val + g₁.toAdd.val) / p : ℕ) : ZMod p) = _
      rw [hval1]
      have ha_lt : a.val < p := a.val_lt
      have hp1_val : (((p - 1 : ℕ) : ZMod p)).val = p - 1 :=
        ZMod.val_natCast_of_lt (Nat.sub_lt hp.out.pos zero_lt_one)
      split_ifs with ha
      · rw [ha, hp1_val, Nat.sub_add_cancel hp.out.one_le,
          Nat.div_self hp.out.pos, Nat.cast_one]
      · have hne_val : a.val ≠ p - 1 := fun hv ↦ ha (ZMod.val_injective p (hv.trans hp1_val.symm))
        have hlt_p : a.val + 1 < p := by omega
        rw [Nat.div_eq_of_lt hlt_p, Nat.cast_zero]
    simp_rw [hTerm]
    simp
  have hEqFun : ∀ g : G, (f g₁).val - (f (g * g₁)).val + (f g).val =
      ((zmodCarryCocycle p : G × G → M) (g, g₁)).val := by
    intro g
    exact congrArg TrivialZMod.val (hf g g₁)
  have h01 : (0 : ZMod p) = 1 := by
    rw [← hSumRhs, ← hSumLhs]
    exact Finset.sum_congr rfl fun g _ ↦ hEqFun g
  exact zero_ne_one h01

/-- **Sharpness Counterexample 1b ($\mathrm{cd}_p(\mathbb{Z}/p\mathbb{Z}) = \infty$)**: the finite
cyclic $p$-group `Multiplicative (ZMod p)` has infinite $p$-cohomological dimension (`⊤ : ℕ∞`),
contrasting sharply with $\mathrm{cd}_p(\mathbb{Z}_p) = 1$. -/
theorem cohomologicalDimensionAt_multiplicative_zmod_eq_top (p : ℕ) [hp : Fact p.Prime] :
    cohomologicalDimensionAt.{0} p (Multiplicative (ZMod p)) = ⊤ := by
  let G := Multiplicative (ZMod p)
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  by_contra hne_top
  have hOpenBot : IsOpen (((⊥ : Subgroup G) : Set G)) := isOpen_discrete _
  have hcdEq : cohomologicalDimensionAt.{0} p (⊥ : Subgroup G) =
      cohomologicalDimensionAt.{0} p G :=
    cohomologicalDimensionAt_eq_of_isOpen_of_ne_top hOpenBot hne_top
  have hcdBot : cohomologicalDimensionAt.{0} p (⊥ : Subgroup G) = 0 := by
    have hProPBot : IsProP p (⊥ : Subgroup G) :=
      IsPGroup.isProP (IsPGroup.of_card (n := 0) (by simp))
    have hSubFp : Subsingleton (cohomFp p (⊥ : Subgroup G) 1) := by
      let A := TrivialZMod (⊥ : Subgroup G) p
      have hCardA : Nat.card A = p := by
        have heq : A ≃ ZMod p := ⟨TrivialZMod.val, TrivialZMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Nat.card_congr heq, Nat.card_zmod]
      have hSubH1 : Subsingleton (H1 (⊥ : Subgroup G) A) := by
        refine ⟨fun x y ↦ ?_⟩
        obtain ⟨cx, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨cy, rfl⟩ := QuotientAddGroup.mk_surjective y
        have hcx : cx = 0 := Subtype.ext (funext fun u ↦ by
          have hu : u = 1 := Subsingleton.elim u 1
          rw [hu]
          exact map_one_of_mem_Z1 cx.2)
        have hcy : cy = 0 := Subtype.ext (funext fun u ↦ by
          have hu : u = 1 := Subsingleton.elim u 1
          rw [hu]
          exact map_one_of_mem_Z1 cy.2)
        rw [hcx, hcy]
      let _ : Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ (⊥ : Subgroup G) A)) :=
        (explicitH1AddEquivContinuousCohomology (⊥ : Subgroup G) A).symm.toEquiv.subsingleton
      exact (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq
        A hCardA (fun _ _ ↦ rfl) 1).mp inferInstance
    exact nonpos_iff_eq_zero.mp
      ((hProPBot.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp 0).mpr hSubFp)
  have hle1 : cohomologicalDimensionAt.{0} p G ≤ 1 := by
    rw [← hcdEq, hcdBot]
    exact zero_le
  have hcd1 : CohomologicalDimensionLE.{0} p G 1 :=
    (cohomologicalDimensionAt_le_iff p G 1).mp hle1
  have hAP : IsAddPGroup p (TrivialZMod G p) := by
    have heq : TrivialZMod G p ≃ ZMod p :=
      ⟨TrivialZMod.val, TrivialZMod.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact IsAddPGroup.of_card (n := 1) (by rw [Nat.card_congr heq, Nat.card_zmod, pow_one])
  let _ : Subsingleton (continuousCohomology 2 (ofDiscreteModule ℤ G (TrivialZMod G p))) :=
    cohomologicalDimensionLE_iff.mp hcd1 (TrivialZMod G p) hAP 2 one_lt_two
  have hSubH2 : Subsingleton (H2 G (TrivialZMod G p)) :=
    (explicitH2AddEquivContinuousCohomology G (TrivialZMod G p)).toEquiv.subsingleton
  let _ : Nontrivial (H2 G (TrivialZMod G p)) := nontrivial_H2_multiplicative_zmod p
  exact not_subsingleton (H2 G (TrivialZMod G p)) hSubH2

/-! #### 3C. Sharpness Counterexample 2: Infinite Prüfer module $\mathbb{Q}_p / \mathbb{Z}_p$ -/

/-- Abbreviation for the Prüfer $p$-torsion quotient $\mathbb{Q}_p / \mathbb{Z}_p$
(`ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])`). -/
abbrev PadicQuotientInt (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])

/-- The quotient topology on the Prüfer $p$-torsion module
`PadicQuotientInt p` ($\mathbb{Q}_p / \mathbb{Z}_p$) is discrete because
$\mathbb{Z}_p$ is open in $\mathbb{Q}_p$. -/
local instance instDiscreteTopologyPadicQuotientInt (p : ℕ) [Fact p.Prime] :
    DiscreteTopology (PadicQuotientInt p) := by
  have hBallSub : Metric.ball (0 : ℚ_[p]) 1 ⊆ ((1 : Submodule ℤ_[p] ℚ_[p]) : Set ℚ_[p]) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hle : ‖x‖ ≤ 1 := hx.le
    rw [SetLike.mem_coe, Submodule.mem_one]
    exact ⟨⟨x, hle⟩, PadicInt.algebraMap_apply ⟨x, hle⟩⟩
  have hOpen : IsOpen (((1 : Submodule ℤ_[p] ℚ_[p]).toAddSubgroup : AddSubgroup ℚ_[p]) :
      Set ℚ_[p]) :=
    AddSubgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one)
      hBallSub)
  exact QuotientAddGroup.discreteTopology hOpen

/-- Every element of $\mathbb{Q}_p / \mathbb{Z}_p$ (`ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])`) has
$p$-power order (`IsAddPGroup p`). -/
theorem isAddPGroup_padicQuotientInt (p : ℕ) [hp : Fact p.Prime] :
    IsAddPGroup p (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) := by
  intro q
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨k, hk⟩ := exists_nat_gt ‖r‖
  have hkp : (k : ℝ) ≤ (p : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_pow_self hp.out.one_lt).le
  have hr_le : ‖r‖ ≤ (p : ℝ) ^ k := hk.le.trans hkp
  refine ⟨k, ?_⟩
  rw [← Submodule.Quotient.mk_smul]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  rw [Submodule.mem_one]
  have hnorm_p : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
    have hcoe : (p : ℚ_[p]) = ((p : ℤ_[p]) : ℚ_[p]) := rfl
    rw [hcoe, PadicInt.norm_coe, PadicInt.norm_p]
  have hnorm_le : ‖(p ^ k) • r‖ ≤ 1 := by
    rw [nsmul_eq_mul, Nat.cast_pow, norm_mul, norm_pow, hnorm_p, inv_pow]
    exact (inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.mpr hp.out.pos) k)).mpr (hr_le.trans (by simp))
  exact ⟨⟨(p ^ k) • r, hnorm_le⟩, PadicInt.algebraMap_apply ⟨(p ^ k) • r, hnorm_le⟩⟩

/-- The Prüfer $p$-torsion module $\mathbb{Q}_p / \mathbb{Z}_p$
(`ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])`) is infinite, witnessed by the pairwise distinct cosets of
$p^{-n}$ ($n \in \mathbb{N}$). -/
local instance instInfinitePadicQuotientInt (p : ℕ) [hp : Fact p.Prime] :
    Infinite (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])) := by
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine Infinite.of_injective
    (fun n : ℕ ↦
      Submodule.Quotient.mk (p := (1 : Submodule ℤ_[p] ℚ_[p])) (((p : ℚ_[p]) ^ n)⁻¹)) ?_
  have hlt : ∀ {m n : ℕ}, m < n →
      Submodule.Quotient.mk (p := (1 : Submodule ℤ_[p] ℚ_[p])) (((p : ℚ_[p]) ^ m)⁻¹) ≠
        Submodule.Quotient.mk (p := (1 : Submodule ℤ_[p] ℚ_[p])) (((p : ℚ_[p]) ^ n)⁻¹) := by
    intro m n hmn hEq
    have hmem : ((p : ℚ_[p]) ^ m)⁻¹ - ((p : ℚ_[p]) ^ n)⁻¹ ∈ (1 : Submodule ℤ_[p] ℚ_[p]) :=
      (Submodule.Quotient.eq _).mp hEq
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp hmem
    have hz' : ((z : ℚ_[p])) = ((p : ℚ_[p]) ^ m)⁻¹ - ((p : ℚ_[p]) ^ n)⁻¹ := by
      simpa [PadicInt.algebraMap_apply] using hz
    have hm_le : m ≤ n - 1 := Nat.le_sub_one_of_lt hmn
    have hn_eq : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.one_le_of_lt hmn)
    have hmul := congrArg (fun x : ℚ_[p] ↦ (p : ℚ_[p]) ^ (n - 1) * x) hz'
    have hterm1 : (p : ℚ_[p]) ^ (n - 1) * ((p : ℚ_[p]) ^ m)⁻¹ =
        (p : ℚ_[p]) ^ (n - 1 - m) := by
      have hsplit : n - 1 = (n - 1 - m) + m := (Nat.sub_add_cancel hm_le).symm
      conv_lhs => rw [hsplit, pow_add]
      exact mul_inv_cancel_right₀ (pow_ne_zero m hp_ne) _
    have hterm2 : (p : ℚ_[p]) ^ (n - 1) * ((p : ℚ_[p]) ^ n)⁻¹ = (p : ℚ_[p])⁻¹ := by
      have hpn : (p : ℚ_[p]) ^ n = p * (p : ℚ_[p]) ^ (n - 1) := by
        conv_lhs => rw [← hn_eq]
        rw [pow_succ']
      rw [hpn, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero (n - 1) hp_ne), one_mul]
    rw [mul_sub, hterm1, hterm2] at hmul
    let w : ℤ_[p] := (p : ℤ_[p]) ^ (n - 1 - m) - (p : ℤ_[p]) ^ (n - 1) * z
    have hp_inv : (p : ℚ_[p])⁻¹ = (w : ℚ_[p]) := by
      dsimp only [w]
      push_cast
      linear_combination hmul
    have h1 : (1 : ℚ_[p]) = (p : ℚ_[p]) * (w : ℚ_[p]) := by
      have hmulp := congrArg (fun x : ℚ_[p] ↦ (p : ℚ_[p]) * x) hp_inv
      rwa [mul_inv_cancel₀ hp_ne] at hmulp
    have hnorm_p : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
      have hcoe : (p : ℚ_[p]) = ((p : ℤ_[p]) : ℚ_[p]) := rfl
      rw [hcoe, PadicInt.norm_coe, PadicInt.norm_p]
    have hw_norm : ‖(w : ℚ_[p])‖ ≤ 1 := by
      rw [PadicInt.norm_coe]
      exact w.norm_le_one
    have h1_norm : (1 : ℝ) ≤ (p : ℝ)⁻¹ := by
      calc (1 : ℝ) = ‖(1 : ℚ_[p])‖ := norm_one.symm
        _ = ‖(p : ℚ_[p]) * (w : ℚ_[p])‖ := by rw [h1]
        _ = ‖(p : ℚ_[p])‖ * ‖(w : ℚ_[p])‖ := norm_mul _ _
        _ = (p : ℝ)⁻¹ * ‖(w : ℚ_[p])‖ := by rw [hnorm_p]
        _ ≤ (p : ℝ)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hw_norm (inv_nonneg.mpr (Nat.cast_nonneg p))
        _ = (p : ℝ)⁻¹ := mul_one _
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    exact not_lt_of_ge h1_norm (inv_lt_one_of_one_lt₀ hp1)
  intro a b hab
  rcases lt_trichotomy a b with h | rfl | h
  · exact False.elim (hlt h hab)
  · rfl
  · exact False.elim (hlt h hab.symm)

/-- **Exact Computation of $H^1(\mathbb{Z}_p, \mathbb{Q}_p / \mathbb{Z}_p)$ for Trivial Action**:
evaluation at the topological generator `Multiplicative.ofAdd 1` identifies
$H^1(\mathrm{Multiplicative}\,\mathbb{Z}_p, \mathbb{Q}_p / \mathbb{Z}_p)$ additively with
$\mathbb{Q}_p / \mathbb{Z}_p$. -/
@[expose] noncomputable def padicIntH1QuotientIntEquiv {p : ℕ} [Fact p.Prime]
    [DistribMulAction (Multiplicative ℤ_[p]) (PadicQuotientInt p)]
    [ContinuousSMul (Multiplicative ℤ_[p]) (PadicQuotientInt p)]
    (htriv : ∀ (g : Multiplicative ℤ_[p]) (q : PadicQuotientInt p), g • q = q) :
    H1 (Multiplicative ℤ_[p]) (PadicQuotientInt p) ≃+ PadicQuotientInt p := by
  let Q := PadicQuotientInt p
  let evalHom : Additive (Multiplicative ℤ_[p] →ₜ* Multiplicative Q) →+ Q :=
    { toFun φ := Multiplicative.toAdd (φ.toMul (Multiplicative.ofAdd (1 : ℤ_[p])))
      map_zero' := rfl
      map_add' _ _ := rfl }
  have hInj : Function.Injective evalHom := by
    intro φ ψ hEq
    apply Additive.toMul.injective
    apply continuousMonoidHom_ext_multiplicative_padicInt
    exact Multiplicative.toAdd.injective hEq
  have hSurj : Function.Surjective evalHom := by
    intro q
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let ψAdd : ℤ_[p] →+ Q :=
      ((1 : Submodule ℤ_[p] ℚ_[p]).mkQ.toAddMonoidHom).comp
        { toFun x := (x : ℚ_[p]) * r
          map_zero' := by simp
          map_add' x y := by
            push_cast
            ring }
    have hψCont : Continuous ψAdd :=
      QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.mul continuous_const)
    let ψ : Multiplicative ℤ_[p] →ₜ* Multiplicative Q :=
      { toMonoidHom := ψAdd.toMultiplicative
        continuous_toFun := continuous_ofAdd.comp (hψCont.comp continuous_toAdd) }
    refine ⟨Additive.ofMul ψ, ?_⟩
    change Submodule.Quotient.mk (((1 : ℤ_[p]) : ℚ_[p]) * r) = Submodule.Quotient.mk r
    simp
  exact (H1EquivOfSmulEqSelf htriv).trans (AddEquiv.ofBijective evalHom ⟨hInj, hSurj⟩)

/-- **Sharpness Counterexample 2a ($H^1(\mathbb{Z}_p, \mathbb{Q}_p / \mathbb{Z}_p)$ is infinite)**:
without the `[Finite M]` hypothesis, $H^1(\Gamma, M)$ of a discrete $p$-primary torsion continuous
$\mathbb{Z}_p$-module can be infinite. -/
theorem infinite_H1_padicInt_quotientInt {p : ℕ} [Fact p.Prime]
    [DistribMulAction (Multiplicative ℤ_[p]) (PadicQuotientInt p)]
    [ContinuousSMul (Multiplicative ℤ_[p]) (PadicQuotientInt p)]
    (htriv : ∀ (g : Multiplicative ℤ_[p]) (q : PadicQuotientInt p), g • q = q) :
    Infinite (H1 (Multiplicative ℤ_[p]) (PadicQuotientInt p)) :=
  Infinite.of_surjective (padicIntH1QuotientIntEquiv htriv)
    (padicIntH1QuotientIntEquiv htriv).surjective

/-- **Sharpness Counterexample 2b (Failure of Finite Restriction Kernel Bound Without Finiteness of
$A^N$)**: for $G = \mathrm{Multiplicative}\,\mathbb{Z}_p$, $N = \bot$, and $A = \mathbb{Q}_p /
\mathbb{Z}_p$ with trivial action, `IsZpTopologicalGroup p (G ⧸ N)` and `IsAddPGroup p A` both
hold, yet `(explicitResConj1 G A N).ker` is **infinite**, proving finiteness of $A^N$ in Mazur's
kernel bound is indispensable. -/
theorem infinite_ker_explicitResConj1_padicInt_quotientInt {p : ℕ} [Fact p.Prime]
    [DistribMulAction (Multiplicative ℤ_[p]) (PadicQuotientInt p)]
    [ContinuousSMul (Multiplicative ℤ_[p]) (PadicQuotientInt p)]
    (htriv : ∀ (g : Multiplicative ℤ_[p]) (q : PadicQuotientInt p), g • q = q) :
    Infinite
      (explicitResConj1 (Multiplicative ℤ_[p]) (PadicQuotientInt p)
        (⊥ : Subgroup (Multiplicative ℤ_[p]))).ker := by
  let G := Multiplicative ℤ_[p]
  let Q := PadicQuotientInt p
  have hKerTop : (explicitResConj1 G Q (⊥ : Subgroup G)).ker = ⊤ := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_top, iff_true]
    exact Subsingleton.elim _ _
  let _ : Infinite (H1 G Q) := infinite_H1_padicInt_quotientInt htriv
  have hEquivTop : (explicitResConj1 G Q (⊥ : Subgroup G)).ker ≃ H1 G Q :=
    (Equiv.subtypeEquivRight fun x ↦ by
      rw [hKerTop]
      exact Iff.rfl).trans (Equiv.Set.univ (H1 G Q))
  exact Infinite.of_injective hEquivTop.symm hEquivTop.symm.injective

/-- Type wrapper equipping an additive group `M` with the discrete topology and trivial continuous
action of a topological monoid `Γ`. -/
@[ext]
structure TrivialDiscreteModule (Γ : Type u) (M : Type v) where
  /-- Underlying element of `M`. -/
  val : M

namespace TrivialDiscreteModule

section Instances

variable {Γ : Type u} {M : Type v} [AddCommGroup M]

instance instAddCommGroup : AddCommGroup (TrivialDiscreteModule Γ M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := congrArg mk (add_assoc _ _ _)
  zero_add _ := congrArg mk (zero_add _)
  add_zero _ := congrArg mk (add_zero _)
  add_comm _ _ := congrArg mk (add_comm _ _)
  neg_add_cancel _ := congrArg mk (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg mk (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg mk (zero_smul ℕ _)
  nsmul_succ n x := congrArg mk (succ_nsmul x.val n)
  zsmul_zero' _ := congrArg mk (zero_smul ℤ _)
  zsmul_succ' n x := congrArg mk (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := congrArg mk (SubNegMonoid.zsmul_neg' n x.val)

instance instTopologicalSpace : TopologicalSpace (TrivialDiscreteModule Γ M) := ⊥

instance instDiscreteTopology : DiscreteTopology (TrivialDiscreteModule Γ M) := ⟨rfl⟩

instance instDistribMulAction [Monoid Γ] : DistribMulAction Γ (TrivialDiscreteModule Γ M) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance instContinuousSMul [Monoid Γ] [TopologicalSpace Γ] :
    ContinuousSMul Γ (TrivialDiscreteModule Γ M) :=
  ⟨continuous_snd⟩

/-- Equivalence of `TrivialDiscreteModule Γ M` with `M` as an additive group. -/
@[expose] def valAddEquiv : TrivialDiscreteModule Γ M ≃+ M where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

end Instances

end TrivialDiscreteModule

/-- Concrete finite witness on `TrivialDiscreteModule (Multiplicative ℤ_[p]) (ZMod p)`:
`H1` has exact cardinality `p`. -/
theorem natCard_H1_trivialDiscreteModule_zmod (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (H1 (Multiplicative ℤ_[p]) (TrivialDiscreteModule (Multiplicative ℤ_[p]) (ZMod p))) =
      p := by
  let G := Multiplicative ℤ_[p]
  let A := TrivialDiscreteModule G (ZMod p)
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hCardA : Nat.card A = p := by
    rw [Nat.card_congr (TrivialDiscreteModule.valAddEquiv (Γ := G)).toEquiv, Nat.card_zmod]
  let _ : Finite A :=
    Finite.of_equiv (ZMod p) (TrivialDiscreteModule.valAddEquiv (Γ := G)).symm.toEquiv
  have hAP : IsAddPGroup p A :=
    IsAddPGroup.of_card (n := 1) (by rw [hCardA, pow_one])
  have hH0Top : H0 G A = ⊤ := H0_eq_top_of_smul_eq_self fun _ _ ↦ rfl
  rw [natCard_H1_eq_natCard_H0_of_isZpTopologicalGroup (isZpTopologicalGroup_padicInt p) A hAP,
    hH0Top, AddSubgroup.card_top, hCardA]

/-- Parameterless witness on `TrivialDiscreteModule (Multiplicative ℤ_[p]) (ℚ_[p] ⧸ 1)` showing
that `IsZpTopologicalGroup p (G ⧸ N)` and `IsAddPGroup p A` hold while
`(explicitResConj1 G A ⊥).ker` is infinite. -/
theorem infinite_ker_explicitResConj1_trivialPadicQuotientInt (p : ℕ) [Fact p.Prime] :
    let G := Multiplicative ℤ_[p]
    let A := TrivialDiscreteModule G (ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p]))
    IsAddPGroup p A ∧ Infinite (explicitResConj1 G A (⊥ : Subgroup G)).ker := by
  intro G A
  let Q := ℚ_[p] ⧸ (1 : Submodule ℤ_[p] ℚ_[p])
  let instActQ : DistribMulAction G Q :=
    { smul _ q := q
      one_smul _ := rfl
      mul_smul _ _ _ := rfl
      smul_zero _ := rfl
      smul_add _ _ _ := rfl }
  have instContQ : ContinuousSMul G Q := ⟨continuous_snd⟩
  have hAP : IsAddPGroup p A := by
    intro x
    obtain ⟨k, hk⟩ := isAddPGroup_padicQuotientInt p x.val
    exact ⟨k, congrArg TrivialDiscreteModule.mk hk⟩
  have hEquivH1 : H1 G A ≃+ H1 G Q :=
    explicitMap1Equiv G A G Q (ContinuousMulEquiv.refl G) TrivialDiscreteModule.valAddEquiv
      continuous_of_discreteTopology continuous_of_discreteTopology fun _ _ ↦ rfl
  let _ : Infinite (H1 G Q) := infinite_H1_padicInt_quotientInt fun _ _ ↦ rfl
  let _ : Infinite (H1 G A) := Infinite.of_surjective hEquivH1 hEquivH1.surjective
  have hKerTop : (explicitResConj1 G A (⊥ : Subgroup G)).ker = ⊤ := by
    ext x
    simp only [AddMonoidHom.mem_ker, AddSubgroup.mem_top, iff_true]
    exact Subsingleton.elim _ _
  have hEquivKer : (explicitResConj1 G A (⊥ : Subgroup G)).ker ≃ H1 G A :=
    (Equiv.subtypeEquivRight fun x ↦ by
      rw [hKerTop]
      exact Iff.rfl).trans (Equiv.Set.univ (H1 G A))
  exact ⟨hAP, Infinite.of_injective hEquivKer.symm hEquivKer.symm.injective⟩

end ConcreteWitnessesAndCounterexamples

end PaperLib.Iwasawa.ZpCohomology
