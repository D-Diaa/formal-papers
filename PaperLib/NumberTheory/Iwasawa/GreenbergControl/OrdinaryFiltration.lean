/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist

/-!
# Ordinary Two-Step Galois Filtrations and Greenberg's Local Selmer Condition

This module establishes the foundational algebraic and continuous-cohomological structures for
Greenberg's local ordinary Selmer theory over local Galois groups $(G, I)$:

1. **Inertia cyclotomic-twist quotients and rational two-step filtrations**:
   `PaperLib.Iwasawa.IsInertiaCyclotomicTwist` and `PaperLib.Iwasawa.OrdinaryRationalFiltration`
   formalize two-step $G$-equivariant short exact sequences $0 \to F^+ V \to V \to F^- V \to 0$
   over a commutative ring $R$ whose quotient $F^- V$ carries a non-positive cyclotomic-twisted
   inertia action $\sigma \cdot w = \chi(\sigma)^{-b} w$ ($\sigma \in I$, $b \in \mathbb{N}$),
   reducing at $b = 0$ to an unramified inertia-trivial quotient, with concrete instantiation over
   `Field.absoluteGaloisGroup ℚ_[p]` via `TauCeti.localCyclotomicCharacter`.
2. **Discrete two-step ordinary filtrations and Greenberg local cohomology subspaces**:
   `PaperLib.Iwasawa.DiscreteOrdinaryFiltration` packages a
   `TauCeti.ContCohomology.DiscreteShortExact` sequence $0 \to F^+ A \to A \to F^- A \to 0$ of
   discrete continuous $G$-modules and defines the Greenberg local obstruction map
   $\partial_{\mathrm{Gr}} : H^1(G, A) \to H^1(I, F^- A)$, the Greenberg local Selmer subgroup
   $\mathcal{L}_{\mathrm{Gr}}(G, I, A) = \ker(\partial_{\mathrm{Gr}})$, the strict
   positive-filtration image $\mathcal{L}_+(G, A) = \mathrm{im}(H^1(G, F^+ A) \to H^1(G, A))$,
   and the unramified quotient subgroup
   $H^1_{\mathrm{unr}}(G, I, F^- A) = \ker(H^1(G, F^- A) \to H^1(I, F^- A))$.
3. **Exactness, inflation-restriction comparison, defect injection, and singular embeddings**:
   proves $\mathcal{L}_+(G, A) = \ker(\pi_*) \le \mathcal{L}_{\mathrm{Gr}}(G, I, A)$, identifies
   $H^1_{\mathrm{unr}}(G, I, F^- A)$ with
   $\mathrm{im}(\mathrm{infl} : H^1(G/I, (F^- A)^I) \to H^1(G, F^- A))$, establishes equality
   $\mathcal{L}_{\mathrm{Gr}} = \mathcal{L}_+$ whenever $H^1_{\mathrm{unr}} = 0$, embeds the
   defect quotient $\mathcal{L}_{\mathrm{Gr}} / \mathcal{L}_+$ into $H^1_{\mathrm{unr}}$,
   and embeds the singular quotient $H^1(G, A) / \mathcal{L}_{\mathrm{Gr}}$ into both
   $H^1(I, F^- A)^{G/I}$ and $H^1(G, F^- A) / H^1_{\mathrm{unr}}(G, I, F^- A)$.
4. **Concrete non-vacuity producers**: general split, subgroup, and tower-restricted filtrations
   together with the explicit mod-$p^k$ cyclotomic-by-unramified ordinary filtration on
   $G_{\mathbb{Q}_p}$.

All theorems rely exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* R. Greenberg (1989), *Iwasawa theory for $p$-adic representations*, Adv. Stud. Pure Math. 17,
  97–137.
* R. Greenberg (1999), *Iwasawa theory for elliptic curves*, LNM 1716, Springer, 51–144.
* B. Mazur (1972), *Rational points of abelian varieties with values in towers of number fields*,
  Invent. Math. 18, 183–266.
-/

public section

namespace PaperLib.Iwasawa

open TauCeti TauCeti.ContCohomology

/-! ### 1. Inertia cyclotomic-twist quotients and rational two-step ordinary filtrations -/

section RationalFiltration

variable {R G : Type*} [CommRing R] [Group G]

/-- An $R$-module $W$ with $G$-action satisfies the inertia cyclotomic-twist condition of integer
exponent $r \in \mathbb{Z}$ along $(I, \chi)$ if every $\sigma \in I$ acts via scalar
multiplication by $\chi(\sigma)^r$. -/
@[expose] def IsInertiaCyclotomicTwist (I : Subgroup G) (χ : G →* Rˣ) (r : ℤ)
    (W : Type*) [AddCommGroup W] [Module R W] [DistribMulAction G W] : Prop :=
  ∀ ⦃σ : G⦄, σ ∈ I → ∀ w : W, σ • w = ((χ σ ^ r : Rˣ) : R) • w

theorem isInertiaCyclotomicTwist_def (I : Subgroup G) (χ : G →* Rˣ) (r : ℤ)
    (W : Type*) [AddCommGroup W] [Module R W] [DistribMulAction G W] :
    IsInertiaCyclotomicTwist I χ r W =
      (∀ ⦃σ : G⦄, σ ∈ I → ∀ w : W, σ • w = ((χ σ ^ r : Rˣ) : R) • w) :=
  rfl

/-- At exponent $r = 0$, the inertia cyclotomic-twist condition is equivalent to $I$ acting
trivially on $W$ (unramified inertia action). -/
theorem isInertiaCyclotomicTwist_zero_iff {I : Subgroup G} {χ : G →* Rˣ}
    {W : Type*} [AddCommGroup W] [Module R W] [DistribMulAction G W] :
    IsInertiaCyclotomicTwist I χ 0 W ↔ ∀ ⦃σ : G⦄, σ ∈ I → ∀ w : W, σ • w = w := by
  constructor
  · intro h σ hσ w
    simpa using h hσ w
  · intro h σ hσ w
    simpa using h hσ w

/-- Over the trivial inertia subgroup $\bot$, every $G$-module satisfies the cyclotomic-twist
condition for every exponent $r \in \mathbb{Z}$. -/
theorem isInertiaCyclotomicTwist_bot (χ : G →* Rˣ) (r : ℤ)
    (W : Type*) [AddCommGroup W] [Module R W] [DistribMulAction G W] :
    IsInertiaCyclotomicTwist (⊥ : Subgroup G) χ r W := by
  intro σ hσ w
  rw [Subgroup.mem_bot] at hσ
  subst hσ
  simp

/-- Transport of `IsInertiaCyclotomicTwist` along a $G$-equivariant $R$-linear equivalence. -/
theorem IsInertiaCyclotomicTwist.of_linearEquiv {I : Subgroup G} {χ : G →* Rˣ} {r : ℤ}
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module R W₁] [DistribMulAction G W₁]
    [AddCommGroup W₂] [Module R W₂] [DistribMulAction G W₂]
    (hW₁ : IsInertiaCyclotomicTwist I χ r W₁)
    (e : W₁ ≃ₗ[R] W₂) (he : ∀ (g : G) (x : W₁), e (g • x) = g • e x) :
    IsInertiaCyclotomicTwist I χ r W₂ := by
  intro σ hσ w₂
  obtain ⟨w₁, rfl⟩ := e.surjective w₂
  rw [← he σ w₁, hW₁ hσ w₁, map_smul]

/-- Rank-one $R$-module carrier twisted by $\chi^r$ for a character $\chi : G \to R^\times$. -/
structure TwistRankOne (χ : G →* Rˣ) (r : ℤ) where
  /-- Underlying scalar value in $R$. -/
  val : R

namespace TwistRankOne

theorem ext {χ : G →* Rˣ} {r : ℤ} {x y : TwistRankOne χ r} (h : x.val = y.val) : x = y :=
  congrArg mk h

variable (χ : G →* Rˣ) (r : ℤ)

instance instAddCommGroup : AddCommGroup (TwistRankOne χ r) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := ext (zero_smul ℕ a.val)
  nsmul_succ n a := ext (succ_nsmul a.val n)
  zsmul_zero' a := ext (zero_smul ℤ a.val)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.val)

instance instModule : Module R (TwistRankOne χ r) where
  smul c x := ⟨c * x.val⟩
  one_smul x := ext (one_mul x.val)
  mul_smul a b x := ext (mul_assoc a b x.val)
  smul_zero a := ext (mul_zero a)
  smul_add a x y := ext (mul_add a x.val y.val)
  add_smul a b x := ext (add_mul a b x.val)
  zero_smul x := ext (zero_mul x.val)

instance instSMulGroup : SMul G (TwistRankOne χ r) where
  smul g x := ⟨((χ g ^ r : Rˣ) : R) * x.val⟩

instance instDistribMulAction : DistribMulAction G (TwistRankOne χ r) where
  one_smul x := ext (by
    change ((χ 1 ^ r : Rˣ) : R) * x.val = x.val
    rw [map_one, one_zpow, Units.val_one, one_mul])
  mul_smul g h x := ext (by
    change ((χ (g * h) ^ r : Rˣ) : R) * x.val =
      ((χ g ^ r : Rˣ) : R) * (((χ h ^ r : Rˣ) : R) * x.val)
    rw [map_mul, mul_zpow, Units.val_mul, mul_assoc])
  smul_zero _ := ext (mul_zero _)
  smul_add _ x y := ext (mul_add _ x.val y.val)

instance instSMulCommClass : SMulCommClass G R (TwistRankOne χ r) where
  smul_comm _ c x := ext (mul_left_comm _ c x.val)

@[simp]
theorem val_zero : (0 : TwistRankOne χ r).val = 0 := rfl

@[simp]
theorem val_add (x y : TwistRankOne χ r) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem val_smul_ring (c : R) (x : TwistRankOne χ r) : (c • x).val = c * x.val := rfl

@[simp]
theorem val_smul_group (g : G) (x : TwistRankOne χ r) :
    (g • x).val = ((χ g ^ r : Rˣ) : R) * x.val :=
  rfl

/-- `TwistRankOne χ r` satisfies `IsInertiaCyclotomicTwist I χ r` for every subgroup $I \le G$. -/
theorem isInertiaCyclotomicTwist (I : Subgroup G) :
    IsInertiaCyclotomicTwist I χ r (TwistRankOne χ r) := by
  intro _ _ _
  rfl

end TwistRankOne

end RationalFiltration

/-- A **two-step rational/integral ordinary filtration** $0 \to F^+ V \to V \to F^- V \to 0$ over
$(R, G, I, \chi)$ whose quotient $F^- V$ carries a non-positive inertia cyclotomic twist $-b$
($b \in \mathbb{N}$). -/
structure OrdinaryRationalFiltration (R G : Type*) [CommRing R] [Group G]
    (I : Subgroup G) [I.Normal] (χ : G →* Rˣ)
    (FPlus V FMinus : Type*)
    [AddCommGroup FPlus] [Module R FPlus] [DistribMulAction G FPlus]
    [AddCommGroup V] [Module R V] [DistribMulAction G V]
    [AddCommGroup FMinus] [Module R FMinus] [DistribMulAction G FMinus] where
  /-- $R$-linear inclusion $\iota : F^+ V \to V$. -/
  incl : FPlus →ₗ[R] V
  /-- $R$-linear projection $\pi : V \to F^- V$. -/
  proj : V →ₗ[R] FMinus
  /-- $G$-equivariance of $\iota$. -/
  incl_equivariant : ∀ (g : G) (x : FPlus), incl (g • x) = g • incl x
  /-- $G$-equivariance of $\pi$. -/
  proj_equivariant : ∀ (g : G) (v : V), proj (g • v) = g • proj v
  /-- Left exactness: $\iota$ is injective. -/
  incl_injective : Function.Injective incl
  /-- Middle exactness: $\ker(\pi) = \mathrm{im}(\iota)$. -/
  exact : Function.Exact incl proj
  /-- Right exactness: $\pi$ is surjective. -/
  proj_surjective : Function.Surjective proj
  /-- Non-negative integer $b$ such that $I$ acts on $F^- V$ via $\chi^{-b}$. -/
  quotTwist : ℕ
  /-- Verification that $F^- V$ carries inertia cyclotomic twist $-b$. -/
  isInertiaTwist_quot : IsInertiaCyclotomicTwist I χ (-(quotTwist : ℤ)) FMinus

namespace OrdinaryRationalFiltration

variable {R G : Type*} [CommRing R] [Group G]

section Basic

variable {I : Subgroup G} [I.Normal] {χ : G →* Rˣ}
  {FPlus V FMinus : Type*}
  [AddCommGroup FPlus] [Module R FPlus] [DistribMulAction G FPlus]
  [AddCommGroup V] [Module R V] [DistribMulAction G V]
  [AddCommGroup FMinus] [Module R FMinus] [DistribMulAction G FMinus]
  (Φ : OrdinaryRationalFiltration R G I χ FPlus V FMinus)

@[simp]
theorem proj_incl (x : FPlus) : Φ.proj (Φ.incl x) = 0 :=
  Φ.exact.apply_apply_eq_zero x

theorem range_incl_eq_ker_proj : LinearMap.range Φ.incl = LinearMap.ker Φ.proj :=
  Φ.exact.linearMap_ker_eq.symm

/-- When `quotTwist = 0`, inertia $I$ acts trivially on the ordinary quotient $F^- V$. -/
theorem inertia_smul_eq_self_of_quotTwist_eq_zero (h0 : Φ.quotTwist = 0)
    {σ : G} (hσ : σ ∈ I) (w : FMinus) :
    σ • w = w := by
  have htw : IsInertiaCyclotomicTwist I χ 0 FMinus := by
    simpa [h0] using Φ.isInertiaTwist_quot
  exact isInertiaCyclotomicTwist_zero_iff.mp htw hσ w

end Basic

/-- Canonical split two-step ordinary filtration
$0 \to F^+ V \to F^+ V \times F^- V \to F^- V \to 0$ for any $F^+ V$ and any $F^- V$ with
non-positive inertia cyclotomic twist $-b$. -/
@[expose] def splitModel (I : Subgroup G) [I.Normal] (χ : G →* Rˣ)
    (FPlus FMinus : Type*)
    [AddCommGroup FPlus] [Module R FPlus] [DistribMulAction G FPlus]
    [AddCommGroup FMinus] [Module R FMinus] [DistribMulAction G FMinus]
    (b : ℕ) (hb : IsInertiaCyclotomicTwist I χ (-(b : ℤ)) FMinus) :
    OrdinaryRationalFiltration R G I χ FPlus (FPlus × FMinus) FMinus where
  incl := LinearMap.inl R FPlus FMinus
  proj := LinearMap.snd R FPlus FMinus
  incl_equivariant _ _ := by simp
  proj_equivariant _ _ := rfl
  incl_injective _ _ h := congrArg Prod.fst h
  exact v := by
    constructor
    · intro hv
      exact ⟨v.1, Prod.ext rfl hv.symm⟩
    · rintro ⟨x, rfl⟩
      rfl
  proj_surjective y := ⟨(0, y), rfl⟩
  quotTwist := b
  isInertiaTwist_quot := hb

@[simp]
theorem splitModel_quotTwist (I : Subgroup G) [I.Normal] (χ : G →* Rˣ)
    (FPlus FMinus : Type*)
    [AddCommGroup FPlus] [Module R FPlus] [DistribMulAction G FPlus]
    [AddCommGroup FMinus] [Module R FMinus] [DistribMulAction G FMinus]
    (b : ℕ) (hb : IsInertiaCyclotomicTwist I χ (-(b : ℤ)) FMinus) :
    (splitModel I χ FPlus FMinus b hb).quotTwist = b :=
  rfl

end OrdinaryRationalFiltration

/-- Concrete two-step $\mathbb{Z}_p$-lattice ordinary filtration on
`Field.absoluteGaloisGroup ℚ_[p]` with $F^+ T = \mathbb{Z}_p(\chi_p^a)$ and
$F^- T = \mathbb{Z}_p(\chi_p^{-b})$. -/
@[expose] noncomputable def padicRationalOrdinaryModel (p : ℕ) [Fact p.Prime]
    (I : Subgroup (Field.absoluteGaloisGroup ℚ_[p])) [I.Normal] (a : ℤ) (b : ℕ) :
    OrdinaryRationalFiltration ℤ_[p] (Field.absoluteGaloisGroup ℚ_[p]) I
      (localCyclotomicCharacter p ℚ_[p])
      (TwistRankOne (localCyclotomicCharacter p ℚ_[p]) a)
      (TwistRankOne (localCyclotomicCharacter p ℚ_[p]) a ×
        TwistRankOne (localCyclotomicCharacter p ℚ_[p]) (-(b : ℤ)))
      (TwistRankOne (localCyclotomicCharacter p ℚ_[p]) (-(b : ℤ))) :=
  OrdinaryRationalFiltration.splitModel I (localCyclotomicCharacter p ℚ_[p])
    (TwistRankOne (localCyclotomicCharacter p ℚ_[p]) a)
    (TwistRankOne (localCyclotomicCharacter p ℚ_[p]) (-(b : ℤ)))
    b (TwistRankOne.isInertiaCyclotomicTwist (localCyclotomicCharacter p ℚ_[p]) (-(b : ℤ)) I)

/-! ### 2. Discrete two-step ordinary filtrations and Greenberg's local Selmer condition -/

section DiscreteFiltration

universe u v

/-- A **discrete two-step ordinary filtration** $0 \to F^+ A \to A \to F^- A \to 0$ of discrete
continuous $G$-modules over a topological group $G$ equipped with a normal inertia subgroup
$I \trianglelefteq G$. -/
structure DiscreteOrdinaryFiltration (G : Type u) [Group G] [TopologicalSpace G]
    (I : Subgroup G) [I.Normal]
    (FPlus A FMinus : Type v)
    [AddCommGroup FPlus] [TopologicalSpace FPlus] [DiscreteTopology FPlus]
    [DistribMulAction G FPlus] [ContinuousSMul G FPlus]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup FMinus] [TopologicalSpace FMinus] [DiscreteTopology FMinus]
    [DistribMulAction G FMinus] [ContinuousSMul G FMinus] where
  /-- Underlying `DiscreteShortExact` sequence $0 \to F^+ A \to A \to F^- A \to 0$. -/
  shortExact : DiscreteShortExact G FPlus A FMinus

namespace DiscreteOrdinaryFiltration

section Cohomology

variable {G : Type u} [Group G] [TopologicalSpace G]
  {I : Subgroup G} [I.Normal]
  {FPlus A FMinus : Type v}
  [AddCommGroup FPlus] [TopologicalSpace FPlus] [DiscreteTopology FPlus]
  [DistribMulAction G FPlus] [ContinuousSMul G FPlus]
  [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A]
  [AddCommGroup FMinus] [TopologicalSpace FMinus] [DiscreteTopology FMinus]
  [DistribMulAction G FMinus] [ContinuousSMul G FMinus]
  (ℱ : DiscreteOrdinaryFiltration G I FPlus A FMinus)

/-- Induced degree-one cohomology morphism $\iota_* : H^1(G, F^+ A) \to H^1(G, A)$. -/
@[expose] noncomputable def filPlusCoeff1 : H1 G FPlus →+ H1 G A :=
  explicitCoeff1 G FPlus ℱ.shortExact.inclDistribMulActionHom continuous_of_discreteTopology

/-- Induced degree-one cohomology morphism $\pi_* : H^1(G, A) \to H^1(G, F^- A)$. -/
@[expose] noncomputable def filMinusCoeff1 : H1 G A →+ H1 G FMinus :=
  explicitCoeff1 G A ℱ.shortExact.projDistribMulActionHom continuous_of_discreteTopology

include ℱ in
/-- Inertia restriction $\mathrm{res}_I : H^1(G, F^- A) \to H^1(I, F^- A)$ attached to `ℱ`. -/
@[expose] noncomputable def inertiaRes1 : H1 G FMinus →+ H1 I FMinus :=
  let _ := ℱ
  explicitRes1 G FMinus I

/-- Greenberg's local obstruction map
$\partial_{\mathrm{Gr}} = \mathrm{res}_I \circ \pi_* : H^1(G, A) \to H^1(I, F^- A)$. -/
@[expose] noncomputable def greenbergLocalMap : H1 G A →+ H1 I FMinus :=
  ℱ.inertiaRes1.comp ℱ.filMinusCoeff1

/-- **Greenberg's local Selmer condition**
$\mathcal{L}_{\mathrm{Gr}}(G, I, A) = \ker(H^1(G, A) \to H^1(I, F^- A))$. -/
@[expose] noncomputable def greenbergLocalCond : AddSubgroup (H1 G A) :=
  ℱ.greenbergLocalMap.ker

/-- **Strict positive-filtration local condition**
$\mathcal{L}_+(G, A) = \mathrm{im}(H^1(G, F^+ A) \to H^1(G, A))$. -/
@[expose] noncomputable def strictFilPlusCond : AddSubgroup (H1 G A) :=
  ℱ.filPlusCoeff1.range

/-- **Unramified quotient cohomology condition**
$H^1_{\mathrm{unr}}(G, I, F^- A) = \ker(H^1(G, F^- A) \to H^1(I, F^- A))$. -/
@[expose] noncomputable def unramifiedQuotientCond : AddSubgroup (H1 G FMinus) :=
  ℱ.inertiaRes1.ker

@[simp]
theorem greenbergLocalMap_apply (c : H1 G A) :
    ℱ.greenbergLocalMap c = ℱ.inertiaRes1 (ℱ.filMinusCoeff1 c) :=
  rfl

@[simp]
theorem mem_greenbergLocalCond_iff {c : H1 G A} :
    c ∈ ℱ.greenbergLocalCond ↔ ℱ.inertiaRes1 (ℱ.filMinusCoeff1 c) = 0 :=
  Iff.rfl

@[simp]
theorem mem_unramifiedQuotientCond_iff {x : H1 G FMinus} :
    x ∈ ℱ.unramifiedQuotientCond ↔ ℱ.inertiaRes1 x = 0 :=
  Iff.rfl

/-- Exactness at $H^1(G, A)$ identifies $\mathcal{L}_+(G, A)$ with $\ker(\pi_*)$. -/
theorem strictFilPlusCond_eq_ker_filMinusCoeff1 :
    ℱ.strictFilPlusCond = ℱ.filMinusCoeff1.ker :=
  ℱ.shortExact.explicitLongExact_H1B

/-- Every class arising from $H^1(G, F^+ A)$ satisfies Greenberg's local Selmer condition. -/
theorem strictFilPlusCond_le_greenbergLocalCond :
    ℱ.strictFilPlusCond ≤ ℱ.greenbergLocalCond := by
  rw [ℱ.strictFilPlusCond_eq_ker_filMinusCoeff1]
  intro c hc
  rw [AddMonoidHom.mem_ker] at hc
  rw [ℱ.mem_greenbergLocalCond_iff, hc, map_zero]

/-- Greenberg's local condition is the preimage under $\pi_*$ of the unramified quotient subgroup
$H^1_{\mathrm{unr}}(G, I, F^- A)$. -/
theorem greenbergLocalCond_eq_comap_unramified :
    ℱ.greenbergLocalCond = ℱ.unramifiedQuotientCond.comap ℱ.filMinusCoeff1 :=
  rfl

/-- Membership characterization: $c \in \mathcal{L}_{\mathrm{Gr}}(G, I, A)$ if and only if
$\pi_*(c) \in H^1_{\mathrm{unr}}(G, I, F^- A)$. -/
theorem mem_greenbergLocalCond_iff_filMinus_mem_unramified {c : H1 G A} :
    c ∈ ℱ.greenbergLocalCond ↔ ℱ.filMinusCoeff1 c ∈ ℱ.unramifiedQuotientCond :=
  Iff.rfl

/-- If the unramified quotient cohomology $H^1_{\mathrm{unr}}(G, I, F^- A)$ vanishes, Greenberg's
local condition coincides with the strict positive-filtration image $\mathcal{L}_+(G, A)$. -/
theorem greenbergLocalCond_eq_strictFilPlusCond_of_unramified_eq_bot
    (hunr : ℱ.unramifiedQuotientCond = ⊥) :
    ℱ.greenbergLocalCond = ℱ.strictFilPlusCond := by
  rw [ℱ.strictFilPlusCond_eq_ker_filMinusCoeff1]
  ext c
  rw [ℱ.mem_greenbergLocalCond_iff_filMinus_mem_unramified, hunr, AddSubgroup.mem_bot,
    AddMonoidHom.mem_ker]

/-- More refined criterion: if $\mathrm{im}(\pi_*) \cap H^1_{\mathrm{unr}}(G, I, F^- A) = \bot$,
then $\mathcal{L}_{\mathrm{Gr}}(G, I, A) = \mathcal{L}_+(G, A)$. -/
theorem greenbergLocalCond_eq_strictFilPlusCond_of_inf_eq_bot
    (hinf : ℱ.filMinusCoeff1.range ⊓ ℱ.unramifiedQuotientCond = ⊥) :
    ℱ.greenbergLocalCond = ℱ.strictFilPlusCond := by
  apply le_antisymm _ ℱ.strictFilPlusCond_le_greenbergLocalCond
  rw [ℱ.strictFilPlusCond_eq_ker_filMinusCoeff1]
  intro c hc
  have hmem : ℱ.filMinusCoeff1 c ∈ ℱ.filMinusCoeff1.range ⊓ ℱ.unramifiedQuotientCond :=
    ⟨⟨c, rfl⟩, hc⟩
  rw [hinf, AddSubgroup.mem_bot] at hmem
  exact AddMonoidHom.mem_ker.mpr hmem

/-- Restriction of $\pi_*$ from $\mathcal{L}_{\mathrm{Gr}}(G, I, A)$ into
$H^1_{\mathrm{unr}}(G, I, F^- A)$. -/
@[expose] noncomputable def greenbergToUnramifiedHom :
    ℱ.greenbergLocalCond →+ ℱ.unramifiedQuotientCond :=
  (ℱ.filMinusCoeff1.comp ℱ.greenbergLocalCond.subtype).codRestrict
    ℱ.unramifiedQuotientCond fun c ↦ c.2

@[simp]
theorem coe_greenbergToUnramifiedHom (c : ℱ.greenbergLocalCond) :
    (ℱ.greenbergToUnramifiedHom c : H1 G FMinus) = ℱ.filMinusCoeff1 c.1 :=
  rfl

/-- Pullback of $\mathcal{L}_+(G, A)$ inside $\mathcal{L}_{\mathrm{Gr}}(G, I, A)$. -/
@[expose] noncomputable def strictSubgroupOfGreenberg : AddSubgroup ℱ.greenbergLocalCond :=
  ℱ.strictFilPlusCond.comap ℱ.greenbergLocalCond.subtype

/-- Kernel of `greenbergToUnramifiedHom` equals `strictSubgroupOfGreenberg`. -/
theorem ker_greenbergToUnramifiedHom :
    ℱ.greenbergToUnramifiedHom.ker = ℱ.strictSubgroupOfGreenberg := by
  ext c
  rw [AddMonoidHom.mem_ker, Subtype.ext_iff, ℱ.coe_greenbergToUnramifiedHom,
    AddSubgroup.coe_zero, strictSubgroupOfGreenberg, AddSubgroup.mem_comap,
    AddSubgroup.coe_subtype, ℱ.strictFilPlusCond_eq_ker_filMinusCoeff1, AddMonoidHom.mem_ker]

/-- Induced defect map $\mathcal{L}_{\mathrm{Gr}}(G, I, A) / \mathcal{L}_+(G, A) \to
H^1_{\mathrm{unr}}(G, I, F^- A)$. -/
@[expose] noncomputable def greenbergDefectMap :
    (ℱ.greenbergLocalCond ⧸ ℱ.strictSubgroupOfGreenberg) →+ ℱ.unramifiedQuotientCond :=
  QuotientAddGroup.lift ℱ.strictSubgroupOfGreenberg ℱ.greenbergToUnramifiedHom
    (by rw [← ℱ.ker_greenbergToUnramifiedHom])

/-- The local defect map $\mathcal{L}_{\mathrm{Gr}} / \mathcal{L}_+ \to H^1_{\mathrm{unr}}$ is
injective. -/
theorem greenbergDefectInjective : Function.Injective ℱ.greenbergDefectMap := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hc : c ∈ ℱ.greenbergToUnramifiedHom.ker := hq
  rw [ℱ.ker_greenbergToUnramifiedHom] at hc
  exact (QuotientAddGroup.eq_zero_iff c).mpr hc

/-- Canonical map from the local singular quotient $H^1(G, A) / \mathcal{L}_{\mathrm{Gr}}(G, I, A)$
to the inertia cohomology $H^1(I, F^- A)$. -/
@[expose] noncomputable def singularToInertiaMap :
    (H1 G A ⧸ ℱ.greenbergLocalCond) →+ H1 I FMinus :=
  QuotientAddGroup.kerLift ℱ.greenbergLocalMap

/-- The singular-to-inertia map $H^1(G, A) / \mathcal{L}_{\mathrm{Gr}} \to H^1(I, F^- A)$ is
injective. -/
theorem singularToInertiaInjective : Function.Injective ℱ.singularToInertiaMap :=
  QuotientAddGroup.kerLift_injective ℱ.greenbergLocalMap

/-- Canonical map from the local singular quotient $H^1(G, A) / \mathcal{L}_{\mathrm{Gr}}(G, I, A)$
to the ramified quotient $H^1(G, F^- A) / H^1_{\mathrm{unr}}(G, I, F^- A)$. -/
@[expose] noncomputable def singularToQuotientMap :
    (H1 G A ⧸ ℱ.greenbergLocalCond) →+ (H1 G FMinus ⧸ ℱ.unramifiedQuotientCond) :=
  QuotientAddGroup.map ℱ.greenbergLocalCond ℱ.unramifiedQuotientCond ℱ.filMinusCoeff1 le_rfl

/-- The singular-to-ramified-quotient map
$H^1(G, A) / \mathcal{L}_{\mathrm{Gr}} \to H^1(G, F^- A) / H^1_{\mathrm{unr}}$ is injective. -/
theorem singularToQuotientInjective : Function.Injective ℱ.singularToQuotientMap := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective q
  change QuotientAddGroup.mk (s := ℱ.unramifiedQuotientCond) (ℱ.filMinusCoeff1 c) = 0 at hq
  rw [QuotientAddGroup.eq_zero_iff] at hq
  exact (QuotientAddGroup.eq_zero_iff c).mpr hq

section TopologicalGroup

variable [IsTopologicalGroup G]

/-- Refined Greenberg obstruction map landing in the Frobenius-conjugation-invariant inertia
cohomology $H^1(I, F^- A)^{G/I}$. -/
@[expose] noncomputable def greenbergConjLocalMap : H1 G A →+ H1ConjInvariants G FMinus I :=
  (explicitResConj1 G FMinus I).comp ℱ.filMinusCoeff1

@[simp]
theorem coe_greenbergConjLocalMap (c : H1 G A) :
    (ℱ.greenbergConjLocalMap c : H1 I FMinus) = ℱ.greenbergLocalMap c := by
  rw [greenbergConjLocalMap, AddMonoidHom.comp_apply, coe_explicitResConj1]
  rfl

/-- Kernel of `greenbergConjLocalMap` equals `greenbergLocalCond`. -/
theorem ker_greenbergConjLocalMap :
    ℱ.greenbergConjLocalMap.ker = ℱ.greenbergLocalCond := by
  ext c
  rw [AddMonoidHom.mem_ker, Subtype.ext_iff, ℱ.coe_greenbergConjLocalMap,
    AddSubgroup.coe_zero]
  rfl

/-- Induced injection $H^1(G, A) / \mathcal{L}_{\mathrm{Gr}}(G, I, A) \hookrightarrow
H^1(I, F^- A)^{G/I}$. -/
@[expose] noncomputable def singularToConjInertiaMap :
    (H1 G A ⧸ ℱ.greenbergLocalCond) →+ H1ConjInvariants G FMinus I :=
  QuotientAddGroup.lift ℱ.greenbergLocalCond ℱ.greenbergConjLocalMap
    (by rw [ℱ.ker_greenbergConjLocalMap])

theorem singularToConjInertiaInjective : Function.Injective ℱ.singularToConjInertiaMap := by
  intro q₁ q₂ h
  apply ℱ.singularToInertiaInjective
  obtain ⟨c₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
  obtain ⟨c₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
  have hval : (ℱ.greenbergConjLocalMap c₁ : H1 I FMinus) =
      (ℱ.greenbergConjLocalMap c₂ : H1 I FMinus) :=
    congrArg Subtype.val h
  rw [ℱ.coe_greenbergConjLocalMap, ℱ.coe_greenbergConjLocalMap] at hval
  exact hval

omit [IsTopologicalGroup G] in
/-- Inflation-restriction identification:
$H^1_{\mathrm{unr}}(G, I, F^- A) =
\mathrm{im}(\mathrm{infl} : H^1(G/I, (F^- A)^I) \to H^1(G, F^- A))$. -/
theorem unramifiedQuotientCond_eq_range_infl
    [ContinuousSMul (G ⧸ I) (FixedPoints.addSubgroup I FMinus)] :
    ℱ.unramifiedQuotientCond = (explicitInfl1 G FMinus I).range :=
  (explicitInfRes_exact G FMinus I).symm

omit [IsTopologicalGroup G] in
/-- If the residual inflation source $H^1(G/I, (F^- A)^I)$ is a subsingleton, then
$\mathcal{L}_{\mathrm{Gr}}(G, I, A) = \mathcal{L}_+(G, A)$. -/
theorem greenbergLocalCond_eq_strictFilPlusCond_of_subsingleton_infl
    [ContinuousSMul (G ⧸ I) (FixedPoints.addSubgroup I FMinus)]
    [Subsingleton (H1 (G ⧸ I) (FixedPoints.addSubgroup I FMinus))] :
    ℱ.greenbergLocalCond = ℱ.strictFilPlusCond := by
  apply ℱ.greenbergLocalCond_eq_strictFilPlusCond_of_unramified_eq_bot
  rw [ℱ.unramifiedQuotientCond_eq_range_infl, AddSubgroup.eq_bot_iff_forall]
  rintro _ ⟨q, rfl⟩
  rw [Subsingleton.elim q 0, map_zero]

end TopologicalGroup

end Cohomology

/-! ### 3. Concrete producers and tower restriction for `DiscreteOrdinaryFiltration` -/

/-- Canonical split discrete ordinary filtration
$0 \to F^+ A \to F^+ A \times F^- A \to F^- A \to 0$. -/
@[expose] def split (G : Type u) [Group G] [TopologicalSpace G] (I : Subgroup G) [I.Normal]
    (FPlus FMinus : Type v)
    [AddCommGroup FPlus] [TopologicalSpace FPlus] [DiscreteTopology FPlus]
    [DistribMulAction G FPlus] [ContinuousSMul G FPlus]
    [AddCommGroup FMinus] [TopologicalSpace FMinus] [DiscreteTopology FMinus]
    [DistribMulAction G FMinus] [ContinuousSMul G FMinus] :
    DiscreteOrdinaryFiltration G I FPlus (FPlus × FMinus) FMinus where
  shortExact := {
    incl := AddMonoidHom.inl FPlus FMinus
    proj := AddMonoidHom.snd FPlus FMinus
    incl_equivariant := fun _ _ ↦ by simp
    proj_equivariant := fun _ _ ↦ rfl
    incl_injective := fun _ _ h ↦ congrArg Prod.fst h
    exact := fun v ↦ ⟨fun hv ↦ ⟨v.1, Prod.ext rfl hv.symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ rfl⟩
    proj_surjective := fun y ↦ ⟨(0, y), rfl⟩
  }

/-- Canonical discrete ordinary filtration $0 \to N \to A \to A / N \to 0$ associated with an
additive subgroup $N \le A$ equipped with compatible discrete $G$-actions on $N$ and $A / N$. -/
@[expose] def ofSubgroup (G : Type u) [Group G] [TopologicalSpace G] (I : Subgroup G) [I.Normal]
    (A : Type v) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    (N : AddSubgroup A) [DistribMulAction G N] [ContinuousSMul G N]
    [TopologicalSpace (A ⧸ N)] [DiscreteTopology (A ⧸ N)]
    [DistribMulAction G (A ⧸ N)] [ContinuousSMul G (A ⧸ N)]
    (hincl : ∀ (g : G) (x : N), ((g • x : N) : A) = g • (x : A))
    (hproj : ∀ (g : G) (a : A),
      QuotientAddGroup.mk' N (g • a) = g • QuotientAddGroup.mk' N a) :
    DiscreteOrdinaryFiltration G I N A (A ⧸ N) where
  shortExact := {
    incl := N.subtype
    proj := QuotientAddGroup.mk' N
    incl_equivariant := hincl
    proj_equivariant := hproj
    incl_injective := N.subtype_injective
    proj_surjective := QuotientAddGroup.mk'_surjective N
    exact := by
      rw [AddMonoidHom.exact_iff, QuotientAddGroup.ker_mk', AddSubgroup.range_subtype]
  }

/-- Restricting a `DiscreteOrdinaryFiltration` from $G$ to a subgroup $H \le G$ with normal
inertia subgroup $I_H \trianglelefteq H$. -/
@[expose] def restrict {G : Type u} [Group G] [TopologicalSpace G]
    {I : Subgroup G} [I.Normal]
    {FPlus A FMinus : Type v}
    [AddCommGroup FPlus] [TopologicalSpace FPlus] [DiscreteTopology FPlus]
    [DistribMulAction G FPlus] [ContinuousSMul G FPlus]
    [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    [AddCommGroup FMinus] [TopologicalSpace FMinus] [DiscreteTopology FMinus]
    [DistribMulAction G FMinus] [ContinuousSMul G FMinus]
    (ℱ : DiscreteOrdinaryFiltration G I FPlus A FMinus)
    (H : Subgroup G) (IH : Subgroup H) [IH.Normal] :
    DiscreteOrdinaryFiltration H IH FPlus A FMinus where
  shortExact := ℱ.shortExact.restrict H

end DiscreteOrdinaryFiltration

/-- Trivial discrete continuous $G$-module wrapper around `ZMod n` in the universe of $G$. -/
structure TrivialZMod (G : Type u) (n : ℕ) : Type u where
  /-- Underlying residue class modulo `n`. -/
  val : ZMod n

namespace TrivialZMod

variable {G : Type u} [Group G] {n : ℕ}

instance instAddCommGroup : AddCommGroup (TrivialZMod G n) :=
  Equiv.addCommGroup ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instTopologicalSpace : TopologicalSpace (TrivialZMod G n) := ⊥

instance instDiscreteTopology : DiscreteTopology (TrivialZMod G n) := ⟨rfl⟩

instance instDistribMulAction : DistribMulAction G (TrivialZMod G n) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

instance instContinuousSMul [TopologicalSpace G] : ContinuousSMul G (TrivialZMod G n) :=
  ⟨continuous_snd⟩

theorem smul_def (g : G) (x : TrivialZMod G n) : g • x = x := rfl

instance instFinite [NeZero n] : Finite (TrivialZMod G n) :=
  Finite.of_equiv (ZMod n) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

end TrivialZMod

/-- Explicit mod-$p^k$ discrete ordinary two-step filtration over $G_{\mathbb{Q}_p} =
\mathrm{Gal}(\overline{\mathbb{Q}}_p / \mathbb{Q}_p)$ with cyclotomic subobject
$F^+ A_k = \mathbb{Z}/p^k\mathbb{Z}(\chi_p)$ and unramified trivial quotient
$F^- A_k = \mathbb{Z}/p^k\mathbb{Z}$. -/
@[expose] noncomputable def padicCyclotomicOrdinaryFiltration (p : ℕ) [Fact p.Prime] (k : ℕ)
    (I : Subgroup (Field.absoluteGaloisGroup ℚ_[p])) [I.Normal] :
    DiscreteOrdinaryFiltration (Field.absoluteGaloisGroup ℚ_[p]) I
      (ZModTwist (continuousLocalCyclotomicCharacter p ℚ_[p]) k)
      (ZModTwist (continuousLocalCyclotomicCharacter p ℚ_[p]) k ×
        TrivialZMod (Field.absoluteGaloisGroup ℚ_[p]) (p ^ k))
      (TrivialZMod (Field.absoluteGaloisGroup ℚ_[p]) (p ^ k)) :=
  DiscreteOrdinaryFiltration.split (Field.absoluteGaloisGroup ℚ_[p]) I
    (ZModTwist (continuousLocalCyclotomicCharacter p ℚ_[p]) k)
    (TrivialZMod (Field.absoluteGaloisGroup ℚ_[p]) (p ^ k))

end DiscreteFiltration

end PaperLib.Iwasawa
