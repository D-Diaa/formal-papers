module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Subgroup Restriction, Galois Conjugation, and Prime-to-$p$ Cohomology Descent

This module develops $R$-linear twisted group modules, non-homogeneous $1$-cocycles and
$1$-coboundaries, contravariant functoriality of subgroup restriction, normal-subgroup Galois
conjugation and inner-automorphism triviality on $H^1(N, M)$, the inflation--restriction exact
sequence, finite-index corestriction, and prime-to-$p$ Galois descent following C. Soulé (1979),
*K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*, Section III.1, and
W. G. Dwyer and E. M. Friedlander (1985), *Algebraic and étale K-theory*, Section 4:

1. **Twisted $G$-modules, $1$-cocycles, and functorial restriction**: `TwistedGroupModule R G M`,
   `OneCocycleSubmodule ρ`, `OneCoboundarySubmodule ρ`, `coboundary_le_cocycle`, `FirstCohomology`,
   `pullbackModule`, `restrict`, `restrictCocycle`, `restrictCoboundary`, `resH1`, `resH1_id`, and
   `resH1_comp`.
2. **Normal-subgroup Galois conjugation and $G/N$ descent on $H^1(N, M)$**: `conjCocycle`,
   `conjH1`, the inner coboundary identity `conjCocycle_inner_sub_eq_coboundary`,
   `conjH1_coe_subgroup_eq_id`, `quotientGaloisAction`, and `quotientGaloisAction_resH1`.
3. **Inflation--restriction exactness and Soulé's prime-to-$p$ descent**: `invariantSubmodule`,
   `invariantQuotModule`, `infH1`, `infH1_injective`, `range_infH1_eq_ker_resH1`, finite-order
   averaging `oneCocycle_mem_coboundary_of_isUnit_card`, `coresH1`,
   `resH1_injective_of_isUnit_quotient_card`, `resH1GaloisDescentEquiv`,
   `resH1_injective_zmod_pow_of_coprime`, and `resH1_injective_zmod_pow_of_dvd_pred_prime`.
4. **Concrete Tate-twisted ground representations and sharpness counterexamples**: concrete
   $0$-axiom representations over `ZMod 9` ($p = 3$), `ZMod 25` ($p = 5$), and `ZMod 3`, proving
   non-trivial Galois sign action, prime-to-$p$ restriction injectivity, failure when
   $p \mid [G : N]$ (`not_injective_resH1_bot_modThree`), and raw cocycle inner non-triviality
   (`conjCocycle_inner_dihedralKummerMod9_ne`).

All theorems in this module are proved unconditionally under standard Lean axioms.

## Main declarations

* `TwistedGroupModule`, `OneCocycleSubmodule`, `OneCoboundarySubmodule`, `coboundary_le_cocycle`,
  `FirstCohomology`, `pullbackModule`, `restrict`, `resH1`, `resH1_id`, `resH1_comp`.
* `conjCocycle`, `conjH1`, `conjCocycle_inner_sub_eq_coboundary`, `conjH1_coe_subgroup_eq_id`,
  `quotientGaloisAction`, `quotientGaloisAction_resH1`, `galoisInvariantH1`.
* `invariantSubmodule`, `invariantQuotModule`, `infH1`, `infH1_injective`,
  `range_infH1_eq_ker_resH1`, `coresH1`, `resH1_injective_of_isUnit_quotient_card`,
  `resH1GaloisDescentEquiv`, `resH1_injective_zmod_pow_of_coprime`,
  `resH1_injective_zmod_pow_of_dvd_pred_prime`.
* `tateSignModNineProdRep`, `tateKummerModTwentyFiveDihedralRep`,
  `not_injective_resH1_bot_modThree`, `conjCocycle_inner_dihedralKummerMod9_ne`.

## References

* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251--295.
* W. G. Dwyer and E. M. Friedlander, *Algebraic and étale K-theory*,
  Trans. Amer. Math. Soc. **292** (1985), no. 1, 247--280.
-/

@[expose] public section

namespace NumberTheory.AlgebraicKTheory.SubgroupRestrictionMap

/-! ### Twisted group modules, $1$-cocycles, $1$-coboundaries, and $H^1(G, M)$ -/

section TwistedGroupModulesAndCohomology

/-- A twisted left $G$-module over a commutative ring $R$, specified by a multiplicative group
homomorphism from $G$ into the monoid of $R$-linear endomorphisms of $M$. -/
structure TwistedGroupModule (R G M : Type*) [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] where
  /-- The left $R$-linear representation $G \to \mathrm{End}_R(M)$. -/
  act : G →* (M →ₗ[R] M)

/-- The untwisted $G$-module on $M$ over $R$ in which every group element acts as the identity. -/
def trivialModule (R G M : Type*) [CommRing R] [Group G]
    [AddCommGroup M] [Module R M] : TwistedGroupModule R G M where
  act := { toFun := fun _ ↦ LinearMap.id, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

lemma act_one (ρ : TwistedGroupModule R G M) (m : M) : ρ.act 1 m = m := by
  rw [map_one]
  rfl

lemma act_mul (ρ : TwistedGroupModule R G M) (g h : G) (m : M) :
    ρ.act (g * h) m = ρ.act g (ρ.act h m) := by
  rw [map_mul]
  rfl

@[scoped simp]
lemma act_inv_act (ρ : TwistedGroupModule R G M) (g : G) (m : M) :
    ρ.act g⁻¹ (ρ.act g m) = m := by rw [← act_mul, inv_mul_cancel, act_one]

@[scoped simp]
lemma act_act_inv (ρ : TwistedGroupModule R G M) (g : G) (m : M) :
    ρ.act g (ρ.act g⁻¹ m) = m := by rw [← act_mul, mul_inv_cancel, act_one]

@[scoped simp]
lemma trivialModule_act (g : G) (m : M) : (trivialModule R G M).act g m = m := rfl

/-- The $R$-submodule $Z^1(G, M) \subseteq (G \to M)$ of non-homogeneous $1$-cocycles (crossed
homomorphisms) satisfying $c(g h) = c(g) + \rho(g)(c(h))$ for all $g, h \in G$. -/
def OneCocycleSubmodule (ρ : TwistedGroupModule R G M) : Submodule R (G → M) :=
  ⟨⟨⟨{c : G → M | ∀ g h : G, c (g * h) = c g + ρ.act g (c h)}, fun {c₁ c₂} hc₁ hc₂ g h ↦ by
    simp only [Pi.add_apply, hc₁ g h, hc₂ g h, map_add]
    abel⟩, fun g h ↦ by simp only [Pi.zero_apply, map_zero, add_zero]⟩,
    fun r {c} hc g h ↦ by simp only [Pi.smul_apply, hc g h, map_smul, smul_add]⟩

lemma mem_oneCocycleSubmodule_iff (ρ : TwistedGroupModule R G M) {c : G → M} :
    c ∈ OneCocycleSubmodule ρ ↔ ∀ g h : G, c (g * h) = c g + ρ.act g (c h) := Iff.rfl

/-- Every $1$-cocycle $c \in Z^1(G, M)$ vanishes at the identity element $1 \in G$. -/
lemma oneCocycle_eval_one (ρ : TwistedGroupModule R G M) {c : G → M}
    (hc : c ∈ OneCocycleSubmodule ρ) : c 1 = 0 := by
  have h1 : c (1 * 1) = c 1 + ρ.act 1 (c 1) := hc 1 1
  rw [mul_one, act_one] at h1
  have h2 : c 1 + 0 = c 1 + c 1 := by
    rw [add_zero]
    exact h1
  exact (add_left_cancel h2).symm

/-- Inversion formula $c(g^{-1}) = -\rho(g^{-1})(c(g))$ for any $1$-cocycle $c \in Z^1(G, M)$. -/
lemma oneCocycle_eval_inv (ρ : TwistedGroupModule R G M) {c : G → M}
    (hc : c ∈ OneCocycleSubmodule ρ) (g : G) : c g⁻¹ = -ρ.act g⁻¹ (c g) := by
  have hinv : c (g⁻¹ * g) = c g⁻¹ + ρ.act g⁻¹ (c g) := hc g⁻¹ g
  rw [inv_mul_cancel, oneCocycle_eval_one ρ hc] at hinv
  exact eq_neg_of_add_eq_zero_left hinv.symm

/-- Equivalent inversion formula $\rho(g)(c(g^{-1})) = -c(g)$ for $1$-cocycles. -/
lemma act_oneCocycle_eval_inv (ρ : TwistedGroupModule R G M) {c : G → M}
    (hc : c ∈ OneCocycleSubmodule ρ) (g : G) : ρ.act g (c g⁻¹) = -c g := by
  rw [oneCocycle_eval_inv ρ hc g, map_neg, act_act_inv]

/-- The $R$-linear coboundary operator $\partial_\rho \colon M \to (G \to M)$ sending $m$ to
$g \mapsto \rho(g)(m) - m$. -/
def coboundaryMap (ρ : TwistedGroupModule R G M) : M →ₗ[R] (G → M) where
  toFun m g := ρ.act g m - m
  map_add' m₁ m₂ := by
    ext g
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' r m := by
    ext g
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub]

@[scoped simp]
lemma coboundaryMap_apply (ρ : TwistedGroupModule R G M) (m : M) (g : G) :
    coboundaryMap ρ m g = ρ.act g m - m := rfl

/-- The $R$-submodule $B^1(G, M) \subseteq (G \to M)$ of $1$-coboundaries. -/
def OneCoboundarySubmodule (ρ : TwistedGroupModule R G M) : Submodule R (G → M) :=
  LinearMap.range (coboundaryMap ρ)

lemma mem_oneCoboundarySubmodule_iff (ρ : TwistedGroupModule R G M) {b : G → M} :
    b ∈ OneCoboundarySubmodule ρ ↔ ∃ m : M, ∀ g : G, ρ.act g m - m = b g := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, fun _ ↦ rfl⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, funext hm⟩

/-- Every $1$-coboundary is a $1$-cocycle: $B^1(G, M) \le Z^1(G, M)$. -/
theorem coboundary_le_cocycle (ρ : TwistedGroupModule R G M) :
    OneCoboundarySubmodule ρ ≤ OneCocycleSubmodule ρ := by
  rintro b ⟨m, rfl⟩ g h
  simp only [coboundaryMap_apply, map_sub, ← act_mul]
  abel

/-- The submodule of $1$-coboundaries viewed inside `OneCocycleSubmodule ρ`. -/
def coboundaryInCocycle (ρ : TwistedGroupModule R G M) : Submodule R (OneCocycleSubmodule ρ) :=
  (OneCoboundarySubmodule ρ).comap (OneCocycleSubmodule ρ).subtype

lemma mem_coboundaryInCocycle_iff (ρ : TwistedGroupModule R G M) {c : OneCocycleSubmodule ρ} :
    c ∈ coboundaryInCocycle ρ ↔ (c : G → M) ∈ OneCoboundarySubmodule ρ := Iff.rfl

/-- The $R$-linear coboundary operator valued directly in `OneCocycleSubmodule ρ`. -/
def coboundaryToCocycle (ρ : TwistedGroupModule R G M) : M →ₗ[R] OneCocycleSubmodule ρ :=
  (coboundaryMap ρ).codRestrict (OneCocycleSubmodule ρ) fun m ↦ coboundary_le_cocycle ρ ⟨m, rfl⟩

@[scoped simp]
lemma coe_coboundaryToCocycle (ρ : TwistedGroupModule R G M) (m : M) :
    (coboundaryToCocycle ρ m : G → M) = coboundaryMap ρ m := rfl

lemma coboundaryToCocycle_mem (ρ : TwistedGroupModule R G M) (m : M) :
    coboundaryToCocycle ρ m ∈ coboundaryInCocycle ρ := ⟨m, rfl⟩

/-- The first group cohomology $R$-module $H^1(G, M) := Z^1(G, M) / B^1(G, M)$. -/
abbrev FirstCohomology (ρ : TwistedGroupModule R G M) : Type _ :=
  OneCocycleSubmodule ρ ⧸ coboundaryInCocycle ρ

/-- Canonical $R$-linear quotient map $Z^1(G, M) \to H^1(G, M)$. -/
def cocycleClass (ρ : TwistedGroupModule R G M) :
    OneCocycleSubmodule ρ →ₗ[R] FirstCohomology ρ := Submodule.mkQ (coboundaryInCocycle ρ)

lemma cocycleClass_surjective (ρ : TwistedGroupModule R G M) :
    Function.Surjective (cocycleClass ρ) := Submodule.mkQ_surjective (coboundaryInCocycle ρ)

@[scoped simp]
lemma cocycleClass_coboundaryToCocycle (ρ : TwistedGroupModule R G M) (m : M) :
    cocycleClass ρ (coboundaryToCocycle ρ m) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (coboundaryToCocycle_mem ρ m)

/-- A $1$-cocycle represents $0 \in H^1(G, M)$ if and only if it is a $1$-coboundary. -/
theorem cocycleClass_eq_zero_iff (ρ : TwistedGroupModule R G M) (c : OneCocycleSubmodule ρ) :
    cocycleClass ρ c = 0 ↔ (c : G → M) ∈ OneCoboundarySubmodule ρ :=
  Submodule.Quotient.mk_eq_zero (coboundaryInCocycle ρ)

/-- Two $1$-cocycles have equal classes in $H^1(G, M)$ iff their difference is a $1$-coboundary. -/
theorem cocycleClass_eq_iff (ρ : TwistedGroupModule R G M) (c₁ c₂ : OneCocycleSubmodule ρ) :
    cocycleClass ρ c₁ = cocycleClass ρ c₂ ↔
      ((c₁ - c₂ : OneCocycleSubmodule ρ) : G → M) ∈ OneCoboundarySubmodule ρ := by
  rw [← sub_eq_zero, ← map_sub, cocycleClass_eq_zero_iff]

end TwistedGroupModulesAndCohomology

/-! ### Pullback modules and contravariant functoriality of restriction -/

section PullbackAndFunctorialRestriction

variable {R K H G M : Type*} [CommRing R] [Group K] [Group H] [Group G]
  [AddCommGroup M] [Module R M]

/-- Pullback of a twisted $G$-module $\rho$ along a group homomorphism $\varphi \colon H \to G$. -/
def pullbackModule (φ : H →* G) (ρ : TwistedGroupModule R G M) : TwistedGroupModule R H M where
  act := ρ.act.comp φ

@[scoped simp]
lemma pullbackModule_act_apply (φ : H →* G) (ρ : TwistedGroupModule R G M) (h : H) (m : M) :
    (pullbackModule φ ρ).act h m = ρ.act (φ h) m := rfl

@[scoped simp]
lemma pullbackModule_id (ρ : TwistedGroupModule R G M) :
    pullbackModule (MonoidHom.id G) ρ = ρ := rfl

lemma pullbackModule_comp (φ : K →* H) (ψ : H →* G) (ρ : TwistedGroupModule R G M) :
    pullbackModule (ψ.comp φ) ρ = pullbackModule φ (pullbackModule ψ ρ) := rfl

/-- Restriction of a twisted $G$-module $\rho$ to a subgroup $S \le G$ via `S.subtype`. -/
abbrev restrict (S : Subgroup G) (ρ : TwistedGroupModule R G M) : TwistedGroupModule R S M :=
  pullbackModule S.subtype ρ

lemma restrict_act_apply (S : Subgroup G) (ρ : TwistedGroupModule R G M) (s : S) (m : M) :
    (restrict S ρ).act s m = ρ.act (s : G) m := rfl

/-- Restriction of $1$-cocycles along a group homomorphism $\varphi \colon H \to G$. -/
def restrictCocycle (φ : H →* G) (ρ : TwistedGroupModule R G M) :
    OneCocycleSubmodule ρ →ₗ[R] OneCocycleSubmodule (pullbackModule φ ρ) where
  toFun c :=
    ⟨fun h ↦ c.1 (φ h), by
      intro h₁ h₂
      dsimp only
      rw [map_mul]
      exact c.2 (φ h₁) (φ h₂)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
lemma restrictCocycle_apply (φ : H →* G) (ρ : TwistedGroupModule R G M)
    (c : OneCocycleSubmodule ρ) (h : H) :
    (restrictCocycle φ ρ c : H → M) h = (c : G → M) (φ h) := rfl

/-- Identity law for cocycle restriction along `MonoidHom.id G`. -/
@[scoped simp]
theorem restrictCocycle_id (ρ : TwistedGroupModule R G M) :
    restrictCocycle (MonoidHom.id G) ρ = LinearMap.id := rfl

/-- Contravariant composition law for cocycle restriction along $K \xrightarrow{\varphi} H
\xrightarrow{\psi} G$. -/
theorem restrictCocycle_comp (φ : K →* H) (ψ : H →* G) (ρ : TwistedGroupModule R G M) :
    restrictCocycle (ψ.comp φ) ρ =
      (restrictCocycle φ (pullbackModule ψ ρ)).comp (restrictCocycle ψ ρ) := rfl

/-- Restriction of $1$-coboundaries along a group homomorphism $\varphi \colon H \to G$. -/
def restrictCoboundary (φ : H →* G) (ρ : TwistedGroupModule R G M) :
    OneCoboundarySubmodule ρ →ₗ[R] OneCoboundarySubmodule (pullbackModule φ ρ) where
  toFun b :=
    ⟨fun h ↦ b.1 (φ h), by
      rcases b.2 with ⟨m, hm⟩
      exact ⟨m, funext fun h ↦ congrFun hm (φ h)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
lemma restrictCoboundary_apply (φ : H →* G) (ρ : TwistedGroupModule R G M)
    (b : OneCoboundarySubmodule ρ) (h : H) :
    (restrictCoboundary φ ρ b : H → M) h = (b : G → M) (φ h) := rfl

@[scoped simp]
lemma restrictCocycle_coboundaryToCocycle (φ : H →* G) (ρ : TwistedGroupModule R G M) (m : M) :
    restrictCocycle φ ρ (coboundaryToCocycle ρ m) =
      coboundaryToCocycle (pullbackModule φ ρ) m := by
  ext h
  rfl

lemma coboundaryInCocycle_le_comap_restrictCocycle (φ : H →* G) (ρ : TwistedGroupModule R G M) :
    coboundaryInCocycle ρ ≤
      (coboundaryInCocycle (pullbackModule φ ρ)).comap (restrictCocycle φ ρ) := by
  rintro c ⟨m, hm⟩
  exact ⟨m, funext fun h ↦ congrFun hm (φ h)⟩

/-- The $R$-linear cohomology restriction map $\mathrm{res}_\varphi \colon H^1(G, M) \to
H^1(H, \varphi^* M)$ induced by precomposition along $\varphi \colon H \to G$. -/
def resH1 (φ : H →* G) (ρ : TwistedGroupModule R G M) :
    FirstCohomology ρ →ₗ[R] FirstCohomology (pullbackModule φ ρ) :=
  Submodule.mapQ (coboundaryInCocycle ρ) (coboundaryInCocycle (pullbackModule φ ρ))
    (restrictCocycle φ ρ) (coboundaryInCocycle_le_comap_restrictCocycle φ ρ)

@[scoped simp]
lemma resH1_cocycleClass (φ : H →* G) (ρ : TwistedGroupModule R G M)
    (c : OneCocycleSubmodule ρ) :
    resH1 φ ρ (cocycleClass ρ c) =
      cocycleClass (pullbackModule φ ρ) (restrictCocycle φ ρ c) := rfl

/-- Restriction along `MonoidHom.id G` acts as the identity on $H^1(G, M)$. -/
@[scoped simp]
theorem resH1_id (ρ : TwistedGroupModule R G M) : resH1 (MonoidHom.id G) ρ = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    rcases cocycleClass_surjective ρ x with ⟨_, rfl⟩
    rfl

/-- Contravariant functoriality $\mathrm{res}_{\psi \circ \varphi} = \mathrm{res}_\varphi \circ
\mathrm{res}_\psi$ on first group cohomology. -/
theorem resH1_comp (φ : K →* H) (ψ : H →* G) (ρ : TwistedGroupModule R G M) :
    resH1 (ψ.comp φ) ρ = (resH1 φ (pullbackModule ψ ρ)).comp (resH1 ψ ρ) :=
  LinearMap.ext fun x ↦ by
    rcases cocycleClass_surjective ρ x with ⟨_, rfl⟩
    rfl

/-- Subgroup tower transitivity $\mathrm{res}_{K \le G} = \mathrm{res}_{K \le H} \circ
\mathrm{res}_{H \le G}$ for nested subgroups $K \le H \le G$. -/
theorem resH1_subgroup_inclusion {S₁ S₂ : Subgroup G} (hS : S₁ ≤ S₂)
    (ρ : TwistedGroupModule R G M) :
    resH1 S₁.subtype ρ =
      (resH1 (Subgroup.inclusion hS) (restrict S₂ ρ)).comp (resH1 S₂.subtype ρ) :=
  resH1_comp (Subgroup.inclusion hS) S₂.subtype ρ

end PullbackAndFunctorialRestriction

/-! ### Normal-subgroup Galois conjugation on $H^1(N, M)$ and $G/N$ descent -/

section NormalSubgroupGaloisConjugation

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

/-- Right-conjugation group endomorphism $n \mapsto g^{-1} n g$ of a normal subgroup
$N \trianglelefteq G$. -/
def conjSubgroup (N : Subgroup G) [hN : N.Normal] (g : G) : N →* N where
  toFun n := ⟨g⁻¹ * (n : G) * g, by simpa only [inv_inv] using hN.conj_mem (n : G) n.2 g⁻¹⟩
  map_one' := Subtype.ext (by simp only [Subgroup.coe_one, mul_one, inv_mul_cancel])
  map_mul' n₁ n₂ := Subtype.ext (by
    simp only [Subgroup.coe_mul]
    group)

@[scoped simp]
lemma coe_conjSubgroup (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    (conjSubgroup N g n : G) = g⁻¹ * (n : G) * g := rfl

@[scoped simp]
lemma conjSubgroup_one (N : Subgroup G) [N.Normal] (n : N) : conjSubgroup N (1 : G) n = n :=
  Subtype.ext (by simp only [coe_conjSubgroup, inv_one, one_mul, mul_one])

lemma conjSubgroup_mul (N : Subgroup G) [N.Normal] (g₁ g₂ : G) (n : N) :
    conjSubgroup N (g₁ * g₂) n = conjSubgroup N g₂ (conjSubgroup N g₁ n) :=
  Subtype.ext (by
    simp only [coe_conjSubgroup]
    group)

lemma mul_coe_conjSubgroup (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    g * (conjSubgroup N g n : G) = (n : G) * g := by
  simp only [coe_conjSubgroup]
  group

lemma mul_conjSubgroup_self (N : Subgroup G) [N.Normal] (n₀ n : N) :
    n₀ * conjSubgroup N (n₀ : G) n = n * n₀ :=
  Subtype.ext (by
    simp only [Subgroup.coe_mul, coe_conjSubgroup]
    group)

/-- Galois conjugation $({}^g c)(n) := \rho(g)(c(g^{-1} n g))$ on $N \trianglelefteq G$. -/
def conjCocycle (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) (c : N → M) (n : N) : M := ρ.act g (c (conjSubgroup N g n))

@[scoped simp]
lemma conjCocycle_apply (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) (c : N → M) (n : N) :
    conjCocycle N ρ g c n = ρ.act g (c (conjSubgroup N g n)) := rfl

@[scoped simp]
lemma conjCocycle_one (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) (c : N → M) :
    conjCocycle N ρ 1 c = c :=
  funext fun n ↦ by simp only [conjCocycle_apply, conjSubgroup_one, act_one]

lemma conjCocycle_mul (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g₁ g₂ : G) (c : N → M) :
    conjCocycle N ρ (g₁ * g₂) c = conjCocycle N ρ g₁ (conjCocycle N ρ g₂ c) :=
  funext fun n ↦ by simp only [conjCocycle_apply, conjSubgroup_mul, act_mul]

/-- Conjugation by $g \in G$ preserves $1$-cocycles on a normal subgroup $N \trianglelefteq G$. -/
theorem conjCocycle_mem_oneCocycle (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) {c : N → M} (hc : c ∈ OneCocycleSubmodule (restrict N ρ)) :
    conjCocycle N ρ g c ∈ OneCocycleSubmodule (restrict N ρ) := by
  intro n₁ n₂
  simp only [conjCocycle_apply, map_mul]
  rw [hc (conjSubgroup N g n₁) (conjSubgroup N g n₂), map_add, restrict_act_apply]
  rw [← act_mul, mul_coe_conjSubgroup N g n₁, act_mul, restrict_act_apply]

/-- Conjugation by $g \in G$ intertwines the $N$-coboundary operator via $\rho(g)$ on $M$:
${}^g(\partial_{\rho|_N} m) = \partial_{\rho|_N}(\rho(g)(m))$. -/
theorem conjCocycle_coboundaryMap (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) (m : M) :
    conjCocycle N ρ g (coboundaryMap (restrict N ρ) m) =
      coboundaryMap (restrict N ρ) (ρ.act g m) := by
  ext n
  simp only [conjCocycle_apply, coboundaryMap_apply, restrict_act_apply, map_sub, ← act_mul]
  rw [mul_coe_conjSubgroup N g n]

/-- Conjugation by $g \in G$ maps $1$-coboundaries on $N$ to $1$-coboundaries on $N$. -/
theorem conjCocycle_mem_oneCoboundary (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) {b : N → M} (hb : b ∈ OneCoboundarySubmodule (restrict N ρ)) :
    conjCocycle N ρ g b ∈ OneCoboundarySubmodule (restrict N ρ) := by
  rcases hb with ⟨m, rfl⟩
  exact ⟨ρ.act g m, (conjCocycle_coboundaryMap N ρ g m).symm⟩

/-- The $R$-linear endomorphism of $Z^1(N, M)$ induced by conjugation by $g \in G$. -/
def conjCocycleLinear (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) (g : G) :
    OneCocycleSubmodule (restrict N ρ) →ₗ[R] OneCocycleSubmodule (restrict N ρ) where
  toFun c := ⟨conjCocycle N ρ g c.1, conjCocycle_mem_oneCocycle N ρ g c.2⟩
  map_add' c₁ c₂ := by
    ext n
    simp only [Submodule.coe_add, Pi.add_apply, conjCocycle_apply, map_add]
  map_smul' r c := by
    ext n
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, conjCocycle_apply, map_smul,
      RingHom.id_apply]

@[scoped simp]
lemma coe_conjCocycleLinear (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) (c : OneCocycleSubmodule (restrict N ρ)) :
    (conjCocycleLinear N ρ g c : N → M) = conjCocycle N ρ g c.1 := rfl

lemma coboundary_le_comap_conjCocycleLinear (N : Subgroup G) [N.Normal]
    (ρ : TwistedGroupModule R G M) (g : G) :
    coboundaryInCocycle (restrict N ρ) ≤
      (coboundaryInCocycle (restrict N ρ)).comap (conjCocycleLinear N ρ g) :=
  fun _ hc ↦ conjCocycle_mem_oneCoboundary N ρ g hc

/-- The $R$-linear Galois conjugation endomorphism $\mathrm{conj}_g$ on $H^1(N, M)$. -/
def conjH1 (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) (g : G) :
    FirstCohomology (restrict N ρ) →ₗ[R] FirstCohomology (restrict N ρ) :=
  Submodule.mapQ (coboundaryInCocycle (restrict N ρ)) (coboundaryInCocycle (restrict N ρ))
    (conjCocycleLinear N ρ g) (coboundary_le_comap_conjCocycleLinear N ρ g)

@[scoped simp]
lemma conjH1_cocycleClass (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) (c : OneCocycleSubmodule (restrict N ρ)) :
    conjH1 N ρ g (cocycleClass (restrict N ρ) c) =
      cocycleClass (restrict N ρ) (conjCocycleLinear N ρ g c) := rfl

/-- Identity law $\mathrm{conj}_1 = \mathrm{id}$ on $H^1(N, M)$. -/
@[scoped simp]
theorem conjH1_one (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    conjH1 N ρ 1 = LinearMap.id :=
  LinearMap.ext fun x ↦ by
    rcases cocycleClass_surjective (restrict N ρ) x with ⟨c, rfl⟩
    rw [conjH1_cocycleClass, LinearMap.id_apply]
    congr 1
    ext n
    simp only [coe_conjCocycleLinear, conjCocycle_one]

/-- Left group action law $\mathrm{conj}_{g_1 g_2} = \mathrm{conj}_{g_1} \circ \mathrm{conj}_{g_2}$
on $H^1(N, M)$. -/
theorem conjH1_mul (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) (g₁ g₂ : G) :
    conjH1 N ρ (g₁ * g₂) = (conjH1 N ρ g₁).comp (conjH1 N ρ g₂) :=
  LinearMap.ext fun x ↦ by
    rcases cocycleClass_surjective (restrict N ρ) x with ⟨c, rfl⟩
    simp only [LinearMap.comp_apply, conjH1_cocycleClass]
    congr 1
    ext n
    simp only [coe_conjCocycleLinear, conjCocycle_mul]

/-- The group homomorphism $G \to \mathrm{End}_R(H^1(N, M))$ given by `conjH1 N ρ`. -/
def conjH1MonoidHom (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    G →* (FirstCohomology (restrict N ρ) →ₗ[R] FirstCohomology (restrict N ρ)) :=
  { toFun := conjH1 N ρ, map_one' := conjH1_one N ρ, map_mul' := conjH1_mul N ρ }

@[scoped simp]
lemma conjH1MonoidHom_apply (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) (g : G) :
    conjH1MonoidHom N ρ g = conjH1 N ρ g := rfl

/-- Exact coboundary identity for inner conjugation by $n_0 \in N$ on any $1$-cocycle
$c \in Z^1(N, M)$: $({}^{n_0} c)(n) - c(n) = \rho(n)(c(n_0)) - c(n_0)$. -/
theorem conjCocycle_inner_sub_eq_coboundary (N : Subgroup G) [N.Normal]
    (ρ : TwistedGroupModule R G M) (n₀ : N) {c : N → M}
    (hc : c ∈ OneCocycleSubmodule (restrict N ρ)) (n : N) :
    conjCocycle N ρ (n₀ : G) c n - c n = ρ.act (n : G) (c n₀) - c n₀ := by
  have hprod : c (n₀ * conjSubgroup N (n₀ : G) n) = c (n * n₀) :=
    congrArg c (mul_conjSubgroup_self N n₀ n)
  rw [hc n₀ (conjSubgroup N (n₀ : G) n), hc n n₀, restrict_act_apply, restrict_act_apply] at hprod
  calc
    conjCocycle N ρ (n₀ : G) c n - c n =
        (c n₀ + ρ.act (n₀ : G) (c (conjSubgroup N (n₀ : G) n))) - c n₀ - c n := by
      simp only [conjCocycle_apply]
      abel
    _ = (c n + ρ.act (n : G) (c n₀)) - c n₀ - c n := by rw [hprod]
    _ = ρ.act (n : G) (c n₀) - c n₀ := by abel

/-- Triviality of inner conjugation by $N$ on first group cohomology $H^1(N, M)$. -/
@[scoped simp]
theorem conjH1_coe_subgroup_eq_id (N : Subgroup G) [N.Normal]
    (ρ : TwistedGroupModule R G M) (n₀ : N) :
    conjH1 N ρ (n₀ : G) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rcases cocycleClass_surjective (restrict N ρ) x with ⟨c, rfl⟩
  rw [conjH1_cocycleClass, LinearMap.id_apply, cocycleClass_eq_iff]
  refine ⟨c.1 n₀, funext fun n ↦ ?_⟩
  simp only [coboundaryMap_apply, restrict_act_apply, Submodule.coe_sub, Pi.sub_apply,
    coe_conjCocycleLinear]
  exact (conjCocycle_inner_sub_eq_coboundary N ρ n₀ c.2 n).symm

lemma le_ker_conjH1MonoidHom (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    N ≤ (conjH1MonoidHom N ρ).ker := fun g hg ↦ by
  rw [MonoidHom.mem_ker, conjH1MonoidHom_apply]
  exact conjH1_coe_subgroup_eq_id N ρ ⟨g, hg⟩

/-- Canonical quotient Galois action of $G / N$ on $H^1(N, M)$ induced by `conjH1 N ρ`. -/
def quotientGaloisAction (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    G ⧸ N →* (FirstCohomology (restrict N ρ) →ₗ[R] FirstCohomology (restrict N ρ)) :=
  QuotientGroup.lift N (conjH1MonoidHom N ρ) (le_ker_conjH1MonoidHom N ρ)

@[scoped simp]
theorem quotientGaloisAction_mk (N : Subgroup G) [N.Normal]
    (ρ : TwistedGroupModule R G M) (g : G) :
    quotientGaloisAction N ρ (QuotientGroup.mk g) = conjH1 N ρ g := rfl

/-- The $R$-submodule $H^1(N, M)^{G/N}$ of cohomology classes fixed by every element of $G / N$. -/
def galoisInvariantH1 (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    Submodule R (FirstCohomology (restrict N ρ)) :=
  ⟨⟨⟨{y | ∀ σ : G ⧸ N, quotientGaloisAction N ρ σ y = y},
    fun {y₁ y₂} hy₁ hy₂ σ ↦ by rw [map_add, hy₁ σ, hy₂ σ]⟩,
    fun σ ↦ map_zero (quotientGaloisAction N ρ σ)⟩,
    fun r {y} hy σ ↦ by rw [map_smul, hy σ]⟩

lemma mem_galoisInvariantH1_iff (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    {y : FirstCohomology (restrict N ρ)} :
    y ∈ galoisInvariantH1 N ρ ↔ ∀ σ : G ⧸ N, quotientGaloisAction N ρ σ y = y := Iff.rfl

/-- For any global $1$-cocycle $c \in Z^1(G, M)$, conjugation of $c|_N$ by $g \in G$ differs from
$c|_N$ by the $N$-coboundary associated to $c(g) \in M$. -/
theorem conjCocycle_restrict_sub_eq_coboundary (N : Subgroup G) [N.Normal]
    (ρ : TwistedGroupModule R G M) (c : OneCocycleSubmodule ρ) (g : G) (n : N) :
    conjCocycle N ρ g (restrictCocycle N.subtype ρ c).1 n -
        (restrictCocycle N.subtype ρ c).1 n =
      ρ.act (n : G) (c.1 g) - c.1 g := by
  have hprod : c.1 (g * (conjSubgroup N g n : G)) = c.1 ((n : G) * g) :=
    congrArg c.1 (mul_coe_conjSubgroup N g n)
  rw [c.2 g (conjSubgroup N g n : G), c.2 (n : G) g] at hprod
  calc
    conjCocycle N ρ g (restrictCocycle N.subtype ρ c).1 n -
        (restrictCocycle N.subtype ρ c).1 n =
        (c.1 g + ρ.act g (c.1 (conjSubgroup N g n : G))) - c.1 g - c.1 (n : G) := by
      simp only [conjCocycle_apply, restrictCocycle_apply, Subgroup.coe_subtype]
      abel
    _ = (c.1 (n : G) + ρ.act (n : G) (c.1 g)) - c.1 g - c.1 (n : G) := by rw [hprod]
    _ = ρ.act (n : G) (c.1 g) - c.1 g := by abel

/-- Every restricted class $\mathrm{res}_{N \le G}(x)$ is fixed by `conjH1 N ρ g`. -/
@[scoped simp]
theorem conjH1_resH1_eq (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) (x : FirstCohomology ρ) :
    conjH1 N ρ g (resH1 N.subtype ρ x) = resH1 N.subtype ρ x := by
  rcases cocycleClass_surjective ρ x with ⟨c, rfl⟩
  rw [resH1_cocycleClass, conjH1_cocycleClass, cocycleClass_eq_iff]
  refine ⟨c.1 g, funext fun n ↦ ?_⟩
  simp only [coboundaryMap_apply, restrict_act_apply, Submodule.coe_sub, Pi.sub_apply,
    coe_conjCocycleLinear]
  exact (conjCocycle_restrict_sub_eq_coboundary N ρ c g n).symm

/-- Every restricted class $\mathrm{res}_{N \le G}(x)$ is invariant under $G / N$. -/
@[scoped simp]
theorem quotientGaloisAction_resH1 (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (σ : G ⧸ N) (x : FirstCohomology ρ) :
    quotientGaloisAction N ρ σ (resH1 N.subtype ρ x) = resH1 N.subtype ρ x := by
  induction σ using QuotientGroup.induction_on with
  | H g => exact conjH1_resH1_eq N ρ g x

/-- The range of subgroup restriction $\mathrm{res}_{N \le G}$ is contained in $H^1(N, M)^{G/N}$. -/
theorem range_resH1_le_galoisInvariantH1 (N : Subgroup G) [N.Normal]
    (ρ : TwistedGroupModule R G M) :
    LinearMap.range (resH1 N.subtype ρ) ≤ galoisInvariantH1 N ρ := by
  rintro _ ⟨x, rfl⟩ σ
  exact quotientGaloisAction_resH1 N ρ σ x

end NormalSubgroupGaloisConjugation

/-! ### Inflation--restriction exact sequence and Soulé's prime-to-$p$ Galois descent -/

section InflationRestrictionAndDescent

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]

/-- The $R$-submodule $M^N := \{m \in M \mid \forall n \in N, \rho(n)(m) = m\}$ of $N$-fixed
elements. -/
def invariantSubmodule (N : Subgroup G) (ρ : TwistedGroupModule R G M) : Submodule R M :=
  ⟨⟨⟨{m : M | ∀ n : N, ρ.act (n : G) m = m}, fun {m₁ m₂} hm₁ hm₂ n ↦ by
    rw [map_add, hm₁ n, hm₂ n]⟩, fun n ↦ map_zero (ρ.act (n : G))⟩,
    fun r {m} hm n ↦ by rw [map_smul, hm n]⟩

lemma mem_invariantSubmodule_iff (N : Subgroup G) (ρ : TwistedGroupModule R G M) {m : M} :
    m ∈ invariantSubmodule N ρ ↔ ∀ n : N, ρ.act (n : G) m = m := Iff.rfl

lemma act_mem_invariantSubmodule (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) {m : M} (hm : m ∈ invariantSubmodule N ρ) :
    ρ.act g m ∈ invariantSubmodule N ρ := by
  intro n
  have hfixed : ρ.act (conjSubgroup N g n : G) m = m := hm (conjSubgroup N g n)
  calc
    ρ.act (n : G) (ρ.act g m) = ρ.act ((n : G) * g) m := (act_mul ρ (n : G) g m).symm
    _ = ρ.act (g * (conjSubgroup N g n : G)) m := by rw [mul_coe_conjSubgroup N g n]
    _ = ρ.act g (ρ.act (conjSubgroup N g n : G) m) := act_mul ρ g _ m
    _ = ρ.act g m := by rw [hfixed]

/-- Restriction of the $G$-action to $M^N$ when $N \trianglelefteq G$. -/
def invariantGroupAction (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    G →* (invariantSubmodule N ρ →ₗ[R] invariantSubmodule N ρ) where
  toFun g :=
    { toFun := fun m ↦ ⟨ρ.act g m.1, act_mem_invariantSubmodule N ρ g m.2⟩
      map_add' := fun m₁ m₂ ↦ Subtype.ext (map_add (ρ.act g) m₁.1 m₂.1)
      map_smul' := fun r m ↦ Subtype.ext (map_smul (ρ.act g) r m.1) }
  map_one' := LinearMap.ext fun m ↦ Subtype.ext (act_one ρ m.1)
  map_mul' g₁ g₂ := LinearMap.ext fun m ↦ Subtype.ext (act_mul ρ g₁ g₂ m.1)

@[scoped simp]
lemma coe_invariantGroupAction_apply (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) (m : invariantSubmodule N ρ) :
    (invariantGroupAction N ρ g m : M) = ρ.act g m.1 := rfl

lemma le_ker_invariantGroupAction (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    N ≤ (invariantGroupAction N ρ).ker := fun g hg ↦
  MonoidHom.mem_ker.mpr (LinearMap.ext fun m ↦ Subtype.ext (m.2 ⟨g, hg⟩))

/-- Residual twisted $(G / N)$-module structure on $M^N$. -/
def invariantQuotModule (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    TwistedGroupModule R (G ⧸ N) (invariantSubmodule N ρ) where
  act := QuotientGroup.lift N (invariantGroupAction N ρ) (le_ker_invariantGroupAction N ρ)

@[scoped simp]
lemma coe_invariantQuotModule_act_mk (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (g : G) (m : invariantSubmodule N ρ) :
    ((invariantQuotModule N ρ).act (QuotientGroup.mk g) m : M) = ρ.act g m.1 := rfl

/-- Inflation of $1$-cocycles from $Z^1(G / N, M^N)$ to $Z^1(G, M)$ along $G \twoheadrightarrow
G / N$ and $M^N \hookrightarrow M$. -/
def inflateCocycle (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    OneCocycleSubmodule (invariantQuotModule N ρ) →ₗ[R] OneCocycleSubmodule ρ where
  toFun cBar :=
    ⟨fun g ↦ (cBar.1 (QuotientGroup.mk g) : M), by
      intro g h
      have hcoc := cBar.2 (QuotientGroup.mk g) (QuotientGroup.mk h)
      rw [← QuotientGroup.mk_mul] at hcoc
      exact congrArg Subtype.val hcoc⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[scoped simp]
lemma inflateCocycle_apply (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (cBar : OneCocycleSubmodule (invariantQuotModule N ρ)) (g : G) :
    (inflateCocycle N ρ cBar : G → M) g = (cBar.1 (QuotientGroup.mk g) : M) := rfl

lemma coboundary_le_comap_inflateCocycle (N : Subgroup G) [N.Normal]
    (ρ : TwistedGroupModule R G M) :
    coboundaryInCocycle (invariantQuotModule N ρ) ≤
      (coboundaryInCocycle ρ).comap (inflateCocycle N ρ) := by
  rintro cBar ⟨m, hm⟩
  refine ⟨m.1, ?_⟩
  ext g
  have hmg := congrArg Subtype.val (congrFun hm (QuotientGroup.mk g))
  simpa only [coboundaryMap_apply, Submodule.coe_sub, coe_invariantQuotModule_act_mk,
    Submodule.coe_subtype, inflateCocycle_apply] using hmg

/-- The $R$-linear inflation homomorphism $\mathrm{inf} \colon H^1(G / N, M^N) \to H^1(G, M)$. -/
def infH1 (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    FirstCohomology (invariantQuotModule N ρ) →ₗ[R] FirstCohomology ρ :=
  Submodule.mapQ (coboundaryInCocycle (invariantQuotModule N ρ)) (coboundaryInCocycle ρ)
    (inflateCocycle N ρ) (coboundary_le_comap_inflateCocycle N ρ)

@[scoped simp]
lemma infH1_cocycleClass (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (cBar : OneCocycleSubmodule (invariantQuotModule N ρ)) :
    infH1 N ρ (cocycleClass (invariantQuotModule N ρ) cBar) =
      cocycleClass ρ (inflateCocycle N ρ cBar) := rfl

/-- The inflation map $\mathrm{inf} \colon H^1(G / N, M^N) \to H^1(G, M)$ is injective. -/
theorem infH1_injective (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    Function.Injective (infH1 N ρ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rcases cocycleClass_surjective (invariantQuotModule N ρ) x with ⟨cBar, rfl⟩
  rw [LinearMap.mem_ker, infH1_cocycleClass, cocycleClass_eq_zero_iff] at hx
  rcases hx with ⟨m, hm⟩
  have hmN : m ∈ invariantSubmodule N ρ := by
    intro n
    have hn : ρ.act (n : G) m - m = (cBar.1 (QuotientGroup.mk (n : G)) : M) :=
      congrFun hm (n : G)
    have hmk : QuotientGroup.mk (s := N) (n : G) = 1 :=
      (QuotientGroup.eq_one_iff (n : G)).mpr n.2
    rw [hmk, oneCocycle_eval_one (invariantQuotModule N ρ) cBar.2, Submodule.coe_zero] at hn
    exact sub_eq_zero.mp hn
  rw [cocycleClass_eq_zero_iff]
  refine ⟨⟨m, hmN⟩, ?_⟩
  ext σ
  induction σ using QuotientGroup.induction_on with
  | H g =>
    simpa only [coboundaryMap_apply, Submodule.coe_sub, coe_invariantQuotModule_act_mk,
      inflateCocycle_apply] using congrFun hm g

@[scoped simp]
lemma restrictCocycle_inflateCocycle (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M)
    (cBar : OneCocycleSubmodule (invariantQuotModule N ρ)) :
    restrictCocycle N.subtype ρ (inflateCocycle N ρ cBar) = 0 := by
  ext n
  have hmk : QuotientGroup.mk (s := N) (n : G) = 1 :=
    (QuotientGroup.eq_one_iff (n : G)).mpr n.2
  simp only [restrictCocycle_apply, Subgroup.coe_subtype, inflateCocycle_apply, hmk,
    oneCocycle_eval_one (invariantQuotModule N ρ) cBar.2, Submodule.coe_zero, Pi.zero_apply]

/-- The composite $\mathrm{res}_{N \le G} \circ \mathrm{inf}$ vanishes identically. -/
@[scoped simp]
theorem resH1_comp_infH1 (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    (resH1 N.subtype ρ).comp (infH1 N ρ) = 0 :=
  LinearMap.ext fun x ↦ by
    rcases cocycleClass_surjective (invariantQuotModule N ρ) x with ⟨cBar, rfl⟩
    simp only [LinearMap.comp_apply, infH1_cocycleClass, resH1_cocycleClass,
      restrictCocycle_inflateCocycle, map_zero, LinearMap.zero_apply]

/-- Exactness of inflation--restriction at $H^1(G, M)$:
$\mathrm{im}(\mathrm{inf}) = \mathrm{ker}(\mathrm{res}_{N \le G})$. -/
theorem range_infH1_eq_ker_resH1 (N : Subgroup G) [N.Normal] (ρ : TwistedGroupModule R G M) :
    LinearMap.range (infH1 N ρ) = LinearMap.ker (resH1 N.subtype ρ) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, resH1_comp_infH1, LinearMap.zero_apply]
  · intro x hx
    rcases cocycleClass_surjective ρ x with ⟨c, rfl⟩
    rw [LinearMap.mem_ker, resH1_cocycleClass, cocycleClass_eq_zero_iff] at hx
    rcases hx with ⟨m, hm⟩
    let c' : OneCocycleSubmodule ρ := c - coboundaryToCocycle ρ m
    have hc'Class : cocycleClass ρ c' = cocycleClass ρ c := by
      simp only [c', map_sub, cocycleClass_coboundaryToCocycle, sub_zero]
    have hc'Vanish : ∀ n : N, c'.1 (n : G) = 0 := by
      intro n
      have hmn : ρ.act (n : G) m - m = c.1 (n : G) := by
        simpa only [coboundaryMap_apply, restrict_act_apply, restrictCocycle_apply,
          Subgroup.coe_subtype] using congrFun hm n
      simp only [c', Submodule.coe_sub, coe_coboundaryToCocycle, Pi.sub_apply,
        coboundaryMap_apply, hmn, sub_self]
    have hc'Coset : ∀ g₁ g₂ : G, g₁⁻¹ * g₂ ∈ N → c'.1 g₁ = c'.1 g₂ := by
      intro g₁ g₂ hmem
      have hg₂ : g₂ = g₁ * (⟨g₁⁻¹ * g₂, hmem⟩ : N) := by simp only [mul_inv_cancel_left]
      rw [hg₂, c'.2 g₁ _, hc'Vanish ⟨g₁⁻¹ * g₂, hmem⟩, map_zero, add_zero]
    have hc'Inv : ∀ g : G, c'.1 g ∈ invariantSubmodule N ρ := by
      intro g n
      have hrel : c'.1 ((n : G) * g) = c'.1 (g * (conjSubgroup N g n : G)) :=
        congrArg c'.1 (mul_coe_conjSubgroup N g n).symm
      rw [c'.2 (n : G) g, c'.2 g (conjSubgroup N g n : G)] at hrel
      rw [hc'Vanish n, hc'Vanish (conjSubgroup N g n), zero_add, map_zero, add_zero] at hrel
      exact hrel
    let fInv : G → invariantSubmodule N ρ := fun g ↦ ⟨c'.1 g, hc'Inv g⟩
    let cBarFun : G ⧸ N → invariantSubmodule N ρ := fun σ ↦
      Quotient.liftOn' σ fInv fun g₁ g₂ hrel ↦
        Subtype.ext (hc'Coset g₁ g₂ (QuotientGroup.leftRel_apply.mp hrel))
    have hcBarMk : ∀ g : G, cBarFun (QuotientGroup.mk g) = fInv g := fun _ ↦ rfl
    have hcBarMem : cBarFun ∈ OneCocycleSubmodule (invariantQuotModule N ρ) := by
      intro σ₁ σ₂
      induction σ₁ using QuotientGroup.induction_on with
      | H g₁ =>
        induction σ₂ using QuotientGroup.induction_on with
        | H g₂ =>
          apply Subtype.ext
          rw [← QuotientGroup.mk_mul]
          simp only [hcBarMk, Submodule.coe_add, coe_invariantQuotModule_act_mk, fInv]
          exact c'.2 g₁ g₂
    refine ⟨cocycleClass (invariantQuotModule N ρ) ⟨cBarFun, hcBarMem⟩, ?_⟩
    rw [infH1_cocycleClass, ← hc'Class]
    congr 1

/-- Averaging theorem: if $Q$ is a finite group whose cardinality $d = |Q|$ maps to a unit in $R$,
every $1$-cocycle $c \in Z^1(Q, M_0)$ is the coboundary of
$m = -d^{-1} \sum_{\tau \in Q} c(\tau)$. -/
theorem oneCocycle_mem_coboundary_of_isUnit_card {Q M₀ : Type*} [Group Q] [Fintype Q]
    [AddCommGroup M₀] [Module R M₀] (ρQ : TwistedGroupModule R Q M₀)
    (hu : IsUnit ((Fintype.card Q : ℕ) : R)) {c : Q → M₀} (hc : c ∈ OneCocycleSubmodule ρQ) :
    c ∈ OneCoboundarySubmodule ρQ := by
  let u : Rˣ := hu.unit
  have hu_coe : (u : R) = ((Fintype.card Q : ℕ) : R) := IsUnit.unit_spec hu
  let S : M₀ := ∑ τ : Q, c τ
  let m : M₀ := -((↑u⁻¹ : R) • S)
  refine ⟨m, ?_⟩
  ext σ
  have hsum : S = ((Fintype.card Q : ℕ) : R) • c σ + ρQ.act σ S := by
    have hreindex : (∑ τ : Q, c (σ * τ)) = S := Equiv.sum_comp (Equiv.mulLeft σ) c
    calc
      S = ∑ τ : Q, c (σ * τ) := hreindex.symm
      _ = ∑ τ : Q, (c σ + ρQ.act σ (c τ)) := Finset.sum_congr rfl fun τ _ ↦ hc σ τ
      _ = (∑ _τ : Q, c σ) + ∑ τ : Q, ρQ.act σ (c τ) := Finset.sum_add_distrib
      _ = Fintype.card Q • c σ + ρQ.act σ S := by
          rw [Finset.sum_const, Finset.card_univ, map_sum]
      _ = ((Fintype.card Q : ℕ) : R) • c σ + ρQ.act σ S := by rw [Nat.cast_smul_eq_nsmul]
  have hdiff : ρQ.act σ (-S) - (-S) = (u : R) • c σ := by
    rw [map_neg, hu_coe]
    calc
      -ρQ.act σ S - -S = S - ρQ.act σ S := by abel
      _ = ((Fintype.card Q : ℕ) : R) • c σ := sub_eq_of_eq_add hsum
  simp only [coboundaryMap_apply]
  have hm_eq : m = (↑u⁻¹ : R) • (-S) := by simp only [m, smul_neg]
  rw [hm_eq, map_smul, ← smul_sub, hdiff, smul_smul, Units.inv_mul, one_smul]

/-- When $|Q|$ is invertible in $R$, $B^1(Q, M_0) = Z^1(Q, M_0)$. -/
theorem oneCoboundary_eq_oneCocycle_of_isUnit_card {Q M₀ : Type*} [Group Q] [Fintype Q]
    [AddCommGroup M₀] [Module R M₀] (ρQ : TwistedGroupModule R Q M₀)
    (hu : IsUnit ((Fintype.card Q : ℕ) : R)) :
    OneCoboundarySubmodule ρQ = OneCocycleSubmodule ρQ :=
  le_antisymm (coboundary_le_cocycle ρQ) fun _ hc ↦
    oneCocycle_mem_coboundary_of_isUnit_card ρQ hu hc

/-- Cohomological vanishing $H^1(Q, M_0) = 0$ for finite groups of order invertible in $R$. -/
theorem subsingleton_firstCohomology_of_isUnit_card {Q M₀ : Type*} [Group Q] [Fintype Q]
    [AddCommGroup M₀] [Module R M₀] (ρQ : TwistedGroupModule R Q M₀)
    (hu : IsUnit ((Fintype.card Q : ℕ) : R)) :
    Subsingleton (FirstCohomology ρQ) := by
  refine Subsingleton.intro fun x y ↦ ?_
  have hzero : ∀ z : FirstCohomology ρQ, z = 0 := fun z ↦ by
    rcases cocycleClass_surjective ρQ z with ⟨c, rfl⟩
    exact (cocycleClass_eq_zero_iff ρQ c).mpr
      (oneCocycle_mem_coboundary_of_isUnit_card ρQ hu c.2)
  rw [hzero x, hzero y]

/-- Coset-frame element $\eta(g, \tau) := s(\pi(g)\tau)^{-1} g s(\tau) \in N$ attached to a
set-theoretic section $s \colon G / N \to G$ of $\pi \colon G \twoheadrightarrow G / N$. -/
def cosetFrameElem (N : Subgroup G) [N.Normal] (s : G ⧸ N → G)
    (hs : ∀ τ : G ⧸ N, QuotientGroup.mk (s τ) = τ) (g : G) (τ : G ⧸ N) : N :=
  ⟨(s (QuotientGroup.mk g * τ))⁻¹ * (g * s τ), by
    rw [← QuotientGroup.eq, hs (QuotientGroup.mk g * τ), QuotientGroup.mk_mul, hs τ]⟩

@[scoped simp]
lemma coe_cosetFrameElem (N : Subgroup G) [N.Normal] (s : G ⧸ N → G)
    (hs : ∀ τ : G ⧸ N, QuotientGroup.mk (s τ) = τ) (g : G) (τ : G ⧸ N) :
    (cosetFrameElem N s hs g τ : G) = (s (QuotientGroup.mk g * τ))⁻¹ * (g * s τ) := rfl

lemma cosetFrameElem_mul (N : Subgroup G) [N.Normal] (s : G ⧸ N → G)
    (hs : ∀ τ : G ⧸ N, QuotientGroup.mk (s τ) = τ) (g₁ g₂ : G) (τ : G ⧸ N) :
    cosetFrameElem N s hs (g₁ * g₂) τ =
      cosetFrameElem N s hs g₁ (QuotientGroup.mk g₂ * τ) * cosetFrameElem N s hs g₂ τ := by
  ext
  simp only [Subgroup.coe_mul, coe_cosetFrameElem, QuotientGroup.mk_mul, mul_assoc]
  group

lemma cosetFrameElem_coe_subgroup (N : Subgroup G) [N.Normal] (s : G ⧸ N → G)
    (hs : ∀ τ : G ⧸ N, QuotientGroup.mk (s τ) = τ) (n : N) (τ : G ⧸ N) :
    cosetFrameElem N s hs (n : G) τ = conjSubgroup N (s τ) n := by
  have hmk : QuotientGroup.mk (s := N) (n : G) = 1 :=
    (QuotientGroup.eq_one_iff (n : G)).mpr n.2
  ext
  simp only [coe_cosetFrameElem, hmk, one_mul, coe_conjSubgroup, mul_assoc]

/-- Cocycle-level transfer $Z^1(N, M) \to Z^1(G, M)$ attached to a section $s \colon G / N \to G$
for a normal subgroup $N \trianglelefteq G$ of finite index. -/
def coresCocycleWithSection (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : TwistedGroupModule R G M) (s : G ⧸ N → G)
    (hs : ∀ τ : G ⧸ N, QuotientGroup.mk (s τ) = τ) :
    OneCocycleSubmodule (restrict N ρ) →ₗ[R] OneCocycleSubmodule ρ where
  toFun c :=
    ⟨fun g ↦
      ∑ τ : G ⧸ N, ρ.act (s (QuotientGroup.mk g * τ)) (c.1 (cosetFrameElem N s hs g τ)), by
      intro g₁ g₂
      have hstep :
          ∀ τ : G ⧸ N,
            ρ.act (s (QuotientGroup.mk (g₁ * g₂) * τ))
                (c.1 (cosetFrameElem N s hs (g₁ * g₂) τ)) =
              ρ.act (s (QuotientGroup.mk g₁ * (QuotientGroup.mk g₂ * τ)))
                (c.1 (cosetFrameElem N s hs g₁ (QuotientGroup.mk g₂ * τ))) +
              ρ.act g₁ (ρ.act (s (QuotientGroup.mk g₂ * τ))
                (c.1 (cosetFrameElem N s hs g₂ τ))) := by
        intro τ
        rw [cosetFrameElem_mul N s hs g₁ g₂ τ]
        rw [c.2 (cosetFrameElem N s hs g₁ (QuotientGroup.mk g₂ * τ))
            (cosetFrameElem N s hs g₂ τ)]
        rw [QuotientGroup.mk_mul, mul_assoc, map_add, restrict_act_apply]
        congr 1
        rw [← act_mul, ← act_mul]
        have hcancel :
            s (QuotientGroup.mk g₁ * (QuotientGroup.mk g₂ * τ)) *
              (cosetFrameElem N s hs g₁ (QuotientGroup.mk g₂ * τ) : G) =
            g₁ * s (QuotientGroup.mk g₂ * τ) := by
          simp only [coe_cosetFrameElem]
          group
        rw [hcancel]
      simp_rw [hstep]
      rw [Finset.sum_add_distrib, ← map_sum]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk g₂)) fun ω ↦
        ρ.act (s (QuotientGroup.mk g₁ * ω)) (c.1 (cosetFrameElem N s hs g₁ ω))⟩
  map_add' c₁ c₂ := by
    ext g
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r c := by
    ext g
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul, Finset.smul_sum,
      RingHom.id_apply]

lemma coboundary_le_comap_coresCocycleWithSection (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : TwistedGroupModule R G M) (s : G ⧸ N → G)
    (hs : ∀ τ : G ⧸ N, QuotientGroup.mk (s τ) = τ) :
    coboundaryInCocycle (restrict N ρ) ≤
      (coboundaryInCocycle ρ).comap (coresCocycleWithSection N ρ s hs) := by
  rintro c ⟨m, hm⟩
  refine ⟨∑ τ : G ⧸ N, ρ.act (s τ) m, ?_⟩
  ext g
  have hterm :
      ∀ τ : G ⧸ N,
        ρ.act (s (QuotientGroup.mk g * τ)) (c.1 (cosetFrameElem N s hs g τ)) =
          ρ.act g (ρ.act (s τ) m) - ρ.act (s (QuotientGroup.mk g * τ)) m := by
    intro τ
    have hc_val : c.1 (cosetFrameElem N s hs g τ) =
        ρ.act (cosetFrameElem N s hs g τ : G) m - m :=
      (congrFun hm (cosetFrameElem N s hs g τ)).symm
    rw [hc_val, map_sub, ← act_mul]
    have hcancel :
        s (QuotientGroup.mk g * τ) * (cosetFrameElem N s hs g τ : G) = g * s τ := by
      simp only [coe_cosetFrameElem]
      group
    rw [hcancel, act_mul]
  change (ρ.act g (∑ τ : G ⧸ N, ρ.act (s τ) m) - ∑ τ : G ⧸ N, ρ.act (s τ) m) =
    ∑ τ : G ⧸ N, ρ.act (s (QuotientGroup.mk g * τ)) (c.1 (cosetFrameElem N s hs g τ))
  simp_rw [hterm, Finset.sum_sub_distrib, map_sum]
  congr 1
  exact (Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk g)) fun ω ↦ ρ.act (s ω) m).symm

/-- Finite-index corestriction (transfer) homomorphism $\mathrm{cores}_{N \le G} \colon
H^1(N, M) \to H^1(G, M)$ for a normal subgroup $N \trianglelefteq G$. -/
noncomputable def coresH1 (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : TwistedGroupModule R G M) :
    FirstCohomology (restrict N ρ) →ₗ[R] FirstCohomology ρ :=
  Submodule.mapQ (coboundaryInCocycle (restrict N ρ)) (coboundaryInCocycle ρ)
    (coresCocycleWithSection N ρ Quotient.out Quotient.out_eq)
    (coboundary_le_comap_coresCocycleWithSection N ρ Quotient.out Quotient.out_eq)

/-- Double-coset / normal-subgroup Mackey formula $\mathrm{res}_{N \le G}(\mathrm{cores}(y)) =
\sum_{\tau \in G/N} \overline{\mathrm{conj}}(\tau)(y)$ on $H^1(N, M)$. -/
theorem resH1_coresH1_eq_sum_quotientGaloisAction (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : TwistedGroupModule R G M) (y : FirstCohomology (restrict N ρ)) :
    resH1 N.subtype ρ (coresH1 N ρ y) = ∑ τ : G ⧸ N, quotientGaloisAction N ρ τ y := by
  rcases cocycleClass_surjective (restrict N ρ) y with ⟨c, rfl⟩
  have hterm :
      ∀ τ : G ⧸ N,
        quotientGaloisAction N ρ τ (cocycleClass (restrict N ρ) c) =
          cocycleClass (restrict N ρ) (conjCocycleLinear N ρ (Quotient.out τ) c) := by
    intro τ
    conv_lhs => rw [← Quotient.out_eq τ]
    rfl
  simp_rw [hterm, ← map_sum]
  change cocycleClass (restrict N ρ)
      (restrictCocycle N.subtype ρ
        (coresCocycleWithSection N ρ Quotient.out Quotient.out_eq c)) =
    cocycleClass (restrict N ρ) (∑ τ : G ⧸ N, conjCocycleLinear N ρ (Quotient.out τ) c)
  congr 1
  ext n
  simp only [restrictCocycle_apply, Subgroup.coe_subtype, coresCocycleWithSection,
    LinearMap.coe_mk, AddHom.coe_mk, cosetFrameElem_coe_subgroup, Submodule.coe_sum,
    Finset.sum_apply, coe_conjCocycleLinear, conjCocycle_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hmk : QuotientGroup.mk (s := N) (n : G) = 1 :=
    (QuotientGroup.eq_one_iff (n : G)).mpr n.2
  rw [hmk, one_mul]

/-- Soulé's restriction injectivity criterion: when $[G : N] = |G / N|$ maps to a unit in $R$,
$\mathrm{res}_{N \le G} \colon H^1(G, M) \to H^1(N, M)$ is injective. -/
theorem resH1_injective_of_isUnit_quotient_card (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : TwistedGroupModule R G M) (hu : IsUnit ((Fintype.card (G ⧸ N) : ℕ) : R)) :
    Function.Injective (resH1 N.subtype ρ) := by
  rw [← LinearMap.ker_eq_bot, ← range_infH1_eq_ker_resH1, Submodule.eq_bot_iff]
  rintro _ ⟨z, rfl⟩
  have hsub : Subsingleton (FirstCohomology (invariantQuotModule N ρ)) :=
    subsingleton_firstCohomology_of_isUnit_card (invariantQuotModule N ρ) hu
  rw [Subsingleton.elim z 0, map_zero]

/-- When $|G / N|$ is invertible in $R$, the image of $\mathrm{res}_{N \le G}$ equals the full
submodule $H^1(N, M)^{G/N}$ of $(G / N)$-invariants. -/
theorem range_resH1_eq_galoisInvariantH1_of_isUnit_quotient_card (N : Subgroup G) [N.Normal]
    [Fintype (G ⧸ N)] (ρ : TwistedGroupModule R G M)
    (hu : IsUnit ((Fintype.card (G ⧸ N) : ℕ) : R)) :
    LinearMap.range (resH1 N.subtype ρ) = galoisInvariantH1 N ρ := by
  apply le_antisymm (range_resH1_le_galoisInvariantH1 N ρ)
  intro y hy
  let u : Rˣ := hu.unit
  have hu_coe : (u : R) = ((Fintype.card (G ⧸ N) : ℕ) : R) := IsUnit.unit_spec hu
  refine ⟨(↑u⁻¹ : R) • coresH1 N ρ y, ?_⟩
  rw [map_smul, resH1_coresH1_eq_sum_quotientGaloisAction]
  have hsum : (∑ τ : G ⧸ N, quotientGaloisAction N ρ τ y) = (u : R) • y := by
    calc
      (∑ τ : G ⧸ N, quotientGaloisAction N ρ τ y) = ∑ _τ : G ⧸ N, y :=
          Finset.sum_congr rfl fun τ _ ↦ hy τ
      _ = Fintype.card (G ⧸ N) • y := by rw [Finset.sum_const, Finset.card_univ]
      _ = ((Fintype.card (G ⧸ N) : ℕ) : R) • y := (Nat.cast_smul_eq_nsmul R _ y).symm
      _ = (u : R) • y := by rw [hu_coe]
  rw [hsum, smul_smul, Units.inv_mul, one_smul]

/-- Canonical Galois descent $R$-linear equivalence $H^1(G, M) \simeq_R H^1(N, M)^{G/N}$ when
$|G / N|$ is invertible in $R$. -/
noncomputable def resH1GaloisDescentEquiv (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : TwistedGroupModule R G M) (hu : IsUnit ((Fintype.card (G ⧸ N) : ℕ) : R)) :
    FirstCohomology ρ ≃ₗ[R] galoisInvariantH1 N ρ :=
  LinearEquiv.ofBijective
    ((resH1 N.subtype ρ).codRestrict (galoisInvariantH1 N ρ) fun x ↦
      range_resH1_le_galoisInvariantH1 N ρ ⟨x, rfl⟩)
    ⟨fun x₁ x₂ h ↦ resH1_injective_of_isUnit_quotient_card N ρ hu (congrArg Subtype.val h),
     fun y ↦ by
      have hy : y.1 ∈ LinearMap.range (resH1 N.subtype ρ) := by
        rw [range_resH1_eq_galoisInvariantH1_of_isUnit_quotient_card N ρ hu]
        exact y.2
      rcases hy with ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩⟩

/-- Every natural number coprime to $p$ projects to a unit in `ZMod (p ^ m)`. -/
lemma isUnit_natCast_zmod_pow_of_coprime {d p m : ℕ} (hcop : Nat.Coprime d p) :
    IsUnit ((d : ℕ) : ZMod (p ^ m)) := by
  rw [← ZMod.coe_unitOfCoprime d (hcop.pow_right m)]
  exact Units.isUnit _

/-- Prime-to-$p$ restriction injectivity over `ZMod (p ^ m)` (Soulé 1979, Section III.1): if
$\gcd(|G / N|, p) = 1$, then $\mathrm{res}_{N \le G} \colon H^1(G, M) \to H^1(N, M)$ is
injective. -/
theorem resH1_injective_zmod_pow_of_coprime {p m : ℕ} {Mₚ : Type*} [AddCommGroup Mₚ]
    [Module (ZMod (p ^ m)) Mₚ] (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : TwistedGroupModule (ZMod (p ^ m)) G Mₚ)
    (hcop : Nat.Coprime (Fintype.card (G ⧸ N)) p) :
    Function.Injective (resH1 N.subtype ρ) :=
  resH1_injective_of_isUnit_quotient_card N ρ (isUnit_natCast_zmod_pow_of_coprime hcop)

/-- Cyclotomic prime-to-$p$ descent specialization ($E = F(\mu_p)$ with $[E : F] \mid p - 1$): for
any prime $p$, if $|G / N| \mid (p - 1)$, then $\mathrm{res}_{N \le G}$ is injective over
`ZMod (p ^ m)`. -/
theorem resH1_injective_zmod_pow_of_dvd_pred_prime {p m : ℕ} {Mₚ : Type*} [AddCommGroup Mₚ]
    [Module (ZMod (p ^ m)) Mₚ] (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (ρ : TwistedGroupModule (ZMod (p ^ m)) G Mₚ)
    (hp : Nat.Prime p) (hdvd : Fintype.card (G ⧸ N) ∣ p - 1) :
    Function.Injective (resH1 N.subtype ρ) := by
  have hcop_pred : Nat.Coprime (p - 1) p := by
    rw [Nat.coprime_self_sub_left hp.one_lt.le]
    exact Nat.coprime_one_left p
  exact resH1_injective_zmod_pow_of_coprime N ρ (hcop_pred.coprime_dvd_left hdvd)

end InflationRestrictionAndDescent

/-! ### Concrete Tate-twisted ground representations and sharpness counterexamples -/

section ConcreteTateRepresentationsAndSharpness

private lemma zmod_two_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

/-- Normal subgroup $\{1\} \times \mathbb{Z}$ inside $(\mathbb{Z}/2\mathbb{Z}) \times \mathbb{Z}$,
realized as the kernel of the first projection. -/
def prodRightSubgroup : Subgroup (Multiplicative (ZMod 2) × Multiplicative ℤ) :=
  (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative ℤ)).ker

scoped instance instNormalProdRightSubgroup : prodRightSubgroup.Normal := MonoidHom.normal_ker _

/-- Group isomorphism from `(Multiplicative (ZMod 2) × Multiplicative ℤ) ⧸ prodRightSubgroup` to
`Multiplicative (ZMod 2)`. -/
noncomputable def quotientProdRightMulEquiv :
    (Multiplicative (ZMod 2) × Multiplicative ℤ) ⧸ prodRightSubgroup ≃* Multiplicative (ZMod 2) :=
  QuotientGroup.quotientKerEquivOfSurjective
    (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative ℤ)) fun a ↦ ⟨(a, 1), rfl⟩

/-- Canonical `Fintype` structure on the index-$2$ quotient by `prodRightSubgroup`. -/
noncomputable scoped instance instFintypeQuotientProdRightSubgroup :
    Fintype ((Multiplicative (ZMod 2) × Multiplicative ℤ) ⧸ prodRightSubgroup) :=
  Fintype.ofEquiv (ZMod 2) (quotientProdRightMulEquiv.toEquiv.trans Multiplicative.toAdd).symm

lemma card_quotientProdRightSubgroup :
    Fintype.card ((Multiplicative (ZMod 2) × Multiplicative ℤ) ⧸ prodRightSubgroup) = 2 := by
  rw [Fintype.card_congr (quotientProdRightMulEquiv.toEquiv.trans Multiplicative.toAdd)]
  exact ZMod.card 2

/-- Sign action of `Multiplicative (ZMod 2)` by $\pm \mathrm{id}$ on any $R$-module $M$. -/
def zmodTwoSignHom (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Multiplicative (ZMod 2) →* (M →ₗ[R] M) where
  toFun ε := if ε.toAdd = 0 then LinearMap.id else -LinearMap.id
  map_one' := by
    change (if (0 : ZMod 2) = 0 then LinearMap.id else -LinearMap.id) = LinearMap.id
    simp only [↓reduceIte]
  map_mul' x y := by
    change (if x.toAdd + y.toAdd = 0 then LinearMap.id else -LinearMap.id) =
      (if x.toAdd = 0 then LinearMap.id else -LinearMap.id) *
        (if y.toAdd = 0 then LinearMap.id else -LinearMap.id)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod_two_eq_zero_or_one x.toAdd with hx | hx
    · rcases zmod_two_eq_zero_or_one y.toAdd with hy | hy
      · rw [hx, hy, add_zero]
        exact LinearMap.ext fun _ ↦ by simp
      · rw [hx, hy, zero_add]
        exact LinearMap.ext fun _ ↦ by simp [h10]
    · rcases zmod_two_eq_zero_or_one y.toAdd with hy | hy
      · rw [hx, hy, add_zero]
        exact LinearMap.ext fun _ ↦ by simp [h10]
      · rw [hx, hy, h11]
        exact LinearMap.ext fun _ ↦ by simp [h10]

/-- Concrete $p = 3$ Tate-sign twisted representation over `ZMod 9` on
`Multiplicative (ZMod 2) × Multiplicative ℤ`. -/
def tateSignModNineProdRep :
    TwistedGroupModule (ZMod 9) (Multiplicative (ZMod 2) × Multiplicative ℤ) (ZMod 9) where
  act :=
    (zmodTwoSignHom (ZMod 9) (ZMod 9)).comp
      (MonoidHom.fst (Multiplicative (ZMod 2)) (Multiplicative ℤ))

/-- Prime-to-$3$ injectivity of subgroup restriction for `tateSignModNineProdRep` ($p = 3$,
$m = 2$, quotient order $2 \mid 3 - 1$). -/
theorem resH1_tateSignModNineProdRep_injective :
    Function.Injective (resH1 prodRightSubgroup.subtype tateSignModNineProdRep) := by
  apply resH1_injective_zmod_pow_of_dvd_pred_prime (p := 3) (m := 2) prodRightSubgroup
    tateSignModNineProdRep Nat.prime_three
  rw [card_quotientProdRightSubgroup]

/-- Canonical $1$-cocycle $(0, z) \mapsto (z : \mathrm{ZMod}\ 9)$ on `prodRightSubgroup`. -/
def prodRightProjCocycleMod9 :
    OneCocycleSubmodule (restrict prodRightSubgroup tateSignModNineProdRep) where
  val n := ((n.1.2.toAdd : ℤ) : ZMod 9)
  property n₁ n₂ := by
    have hn₁ : n₁.1.1 = 1 := n₁.2
    have hact : (restrict prodRightSubgroup tateSignModNineProdRep).act n₁ = LinearMap.id := by
      change zmodTwoSignHom (ZMod 9) (ZMod 9) n₁.1.1 = LinearMap.id
      rw [hn₁]
      exact map_one _
    rw [hact, LinearMap.id_apply]
    change (((n₁ * n₂).1.2.toAdd : ℤ) : ZMod 9) =
      ((n₁.1.2.toAdd : ℤ) : ZMod 9) + ((n₂.1.2.toAdd : ℤ) : ZMod 9)
    rw [Subgroup.coe_mul, Prod.snd_mul, toAdd_mul, Int.cast_add]

/-- Non-trivial Galois sign action on $H^1(N_3, \mathbb{Z}/9\mathbb{Z})$: the non-trivial quotient
coset negates `cocycleClass _ prodRightProjCocycleMod9` and does not fix it. -/
theorem quotientGaloisAction_tateSignModNine_neg :
    let σ : (Multiplicative (ZMod 2) × Multiplicative ℤ) ⧸ prodRightSubgroup :=
      QuotientGroup.mk (Multiplicative.ofAdd 1, 1)
    let y := cocycleClass (restrict prodRightSubgroup tateSignModNineProdRep)
      prodRightProjCocycleMod9
    quotientGaloisAction prodRightSubgroup tateSignModNineProdRep σ y = -y ∧
      quotientGaloisAction prodRightSubgroup tateSignModNineProdRep σ y ≠ y := by
  intro σ y
  have hconj :
      conjCocycleLinear prodRightSubgroup tateSignModNineProdRep
          (Multiplicative.ofAdd 1, 1) prodRightProjCocycleMod9 = -prodRightProjCocycleMod9 := by
    ext n
    simp only [coe_conjCocycleLinear, conjCocycle_apply, Submodule.coe_neg, Pi.neg_apply]
    have hconjN :
        conjSubgroup prodRightSubgroup
          (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative ℤ)) n = n := by
      apply Subtype.ext
      apply Prod.ext
      · simp only [coe_conjSubgroup, Prod.fst_mul, Prod.fst_inv]
        rw [mul_comm _ n.1.1, mul_assoc, inv_mul_cancel, mul_one]
      · simp only [coe_conjSubgroup, Prod.snd_mul, Prod.snd_inv, inv_one, one_mul, mul_one]
    rw [hconjN]
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    change (if (1 : ZMod 2) = 0 then LinearMap.id else -LinearMap.id)
        (prodRightProjCocycleMod9.1 n) = -prodRightProjCocycleMod9.1 n
    simp only [h1, ↓reduceIte, LinearMap.neg_apply, LinearMap.id_apply]
  have hact : quotientGaloisAction prodRightSubgroup tateSignModNineProdRep σ y = -y := by
    simp only [σ, y, quotientGaloisAction_mk, conjH1_cocycleClass, hconj, map_neg]
  refine ⟨hact, ?_⟩
  rw [hact]
  intro heq
  have hzero :
      (((-prodRightProjCocycleMod9 - prodRightProjCocycleMod9 :
        OneCocycleSubmodule _) : prodRightSubgroup → ZMod 9)) ∈
        OneCoboundarySubmodule (restrict prodRightSubgroup tateSignModNineProdRep) := by
    rw [← cocycleClass_eq_iff, map_neg]
    exact heq
  rcases hzero with ⟨m, hm⟩
  let nGen : prodRightSubgroup := ⟨(1, Multiplicative.ofAdd 1), rfl⟩
  have hmGen := congrFun hm nGen
  have hactGen : (restrict prodRightSubgroup tateSignModNineProdRep).act nGen m = m := by
    change zmodTwoSignHom (ZMod 9) (ZMod 9) (1 : Multiplicative (ZMod 2)) m = m
    rw [map_one]
    rfl
  simp only [coboundaryMap_apply, hactGen, sub_self, Submodule.coe_sub, Submodule.coe_neg,
    Pi.sub_apply, Pi.neg_apply] at hmGen
  change (0 : ZMod 9) = -(1 : ZMod 9) - (1 : ZMod 9) at hmGen
  exact absurd hmGen (by decide)

/-- Orientation parity homomorphism `DihedralGroup 0 →* Multiplicative (ZMod 2)`. -/
def dihedralParityHom : DihedralGroup 0 →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r _ => Multiplicative.ofAdd 0
    | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i
    · rcases y with j | j
      · rfl
      · rfl
    · rcases y with j | j
      · change Multiplicative.ofAdd (1 : ZMod 2) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 0
        rw [← ofAdd_add, add_zero]
      · change Multiplicative.ofAdd (0 : ZMod 2) = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1
        rw [← ofAdd_add]
        decide

/-- The normal index-$2$ subgroup of rotations inside `DihedralGroup 0`. -/
def rotationSubgroup : Subgroup (DihedralGroup 0) := dihedralParityHom.ker

scoped instance instNormalRotationSubgroup : rotationSubgroup.Normal := MonoidHom.normal_ker _

/-- Group isomorphism `DihedralGroup 0 ⧸ rotationSubgroup ≃* Multiplicative (ZMod 2)`. -/
noncomputable def quotientRotationMulEquiv :
    DihedralGroup 0 ⧸ rotationSubgroup ≃* Multiplicative (ZMod 2) :=
  QuotientGroup.quotientKerEquivOfSurjective dihedralParityHom fun ε ↦ by
    rcases zmod_two_eq_zero_or_one ε.toAdd with hε | hε
    · exact ⟨DihedralGroup.r 0, Multiplicative.toAdd.injective hε.symm⟩
    · exact ⟨DihedralGroup.sr 0, Multiplicative.toAdd.injective hε.symm⟩

/-- Canonical `Fintype` structure on `DihedralGroup 0 ⧸ rotationSubgroup`. -/
noncomputable scoped instance instFintypeQuotientRotationSubgroup :
    Fintype (DihedralGroup 0 ⧸ rotationSubgroup) :=
  Fintype.ofEquiv (ZMod 2) (quotientRotationMulEquiv.toEquiv.trans Multiplicative.toAdd).symm

lemma card_quotientRotationSubgroup :
    Fintype.card (DihedralGroup 0 ⧸ rotationSubgroup) = 2 := by
  rw [Fintype.card_congr (quotientRotationMulEquiv.toEquiv.trans Multiplicative.toAdd)]
  exact ZMod.card 2

/-- Orientation-twisted Kummer representation of `DihedralGroup 0` on any commutative ring $R$. -/
def dihedralKummerRep (R : Type*) [CommRing R] :
    TwistedGroupModule R (DihedralGroup 0) R where
  act := (zmodTwoSignHom R R).comp dihedralParityHom

/-- Concrete $p = 3$ Kummer-twisted representation of `DihedralGroup 0` over `ZMod 9`. -/
def tateKummerModNineDihedralRep : TwistedGroupModule (ZMod 9) (DihedralGroup 0) (ZMod 9) :=
  dihedralKummerRep (ZMod 9)

/-- Concrete $p = 5$ Kummer-twisted representation of `DihedralGroup 0` over `ZMod 25`. -/
def tateKummerModTwentyFiveDihedralRep :
    TwistedGroupModule (ZMod 25) (DihedralGroup 0) (ZMod 25) :=
  dihedralKummerRep (ZMod 25)

/-- Explicit Kummer $1$-cocycle $r(k) \mapsto k$, $s(k) \mapsto -k$ on `DihedralGroup 0`. -/
def dihedralKummerCocycle (R : Type*) [CommRing R] :
    OneCocycleSubmodule (dihedralKummerRep R) :=
  let castZ0 : ZMod 0 →+* R := Int.castRingHom R
  { val := fun
      | DihedralGroup.r k => castZ0 k
      | DihedralGroup.sr k => -castZ0 k
    property := by
      intro x y
      rcases x with i | i
      · have hact : (dihedralKummerRep R).act (DihedralGroup.r i) = LinearMap.id :=
          map_one (zmodTwoSignHom R R)
        rcases y with j | j
        · simp only [DihedralGroup.r_mul_r, hact, LinearMap.id_apply, map_add]
        · simp only [DihedralGroup.r_mul_sr, hact, LinearMap.id_apply, map_sub]
          abel
      · have h1 : (1 : ZMod 2) ≠ 0 := by decide
        have hact : (dihedralKummerRep R).act (DihedralGroup.sr i) = -LinearMap.id := by
          change (if (1 : ZMod 2) = 0 then LinearMap.id else -LinearMap.id) = -LinearMap.id
          simp only [h1, ↓reduceIte]
        rcases y with j | j
        · simp only [DihedralGroup.sr_mul_r, hact, LinearMap.neg_apply, LinearMap.id_apply,
            map_add]
          abel
        · simp only [DihedralGroup.sr_mul_sr, hact, LinearMap.neg_apply, LinearMap.id_apply,
            map_sub]
          abel }

/-- Concrete $p = 5$ Kummer $1$-cocycle on `DihedralGroup 0` valued in `ZMod 25`. -/
def dihedralKummerCocycleMod25 : OneCocycleSubmodule tateKummerModTwentyFiveDihedralRep :=
  dihedralKummerCocycle (ZMod 25)

/-- The cohomology class of `dihedralKummerCocycleMod25` in $H^1(D_\infty, \mathbb{Z}/25\mathbb{Z})$
is non-zero. -/
theorem dihedralKummerClassMod25_ne_zero :
    cocycleClass tateKummerModTwentyFiveDihedralRep dihedralKummerCocycleMod25 ≠ 0 := by
  rw [ne_eq, cocycleClass_eq_zero_iff]
  rintro ⟨m, hm⟩
  have hr1 := congrFun hm (DihedralGroup.r 1)
  have hact1 : tateKummerModTwentyFiveDihedralRep.act (DihedralGroup.r 1) m = m := by
    change zmodTwoSignHom (ZMod 25) (ZMod 25) 1 m = m
    rw [map_one]
    rfl
  simp only [coboundaryMap_apply, hact1, sub_self] at hr1
  have hval : dihedralKummerCocycleMod25.1 (DihedralGroup.r 1) = (1 : ZMod 25) :=
    map_one (Int.castRingHom (ZMod 25) : ZMod 0 →+* ZMod 25)
  rw [hval] at hr1
  exact absurd hr1 (by decide)

/-- Prime-to-$5$ injectivity of subgroup restriction for `tateKummerModTwentyFiveDihedralRep`
($p = 5$, $m = 2$, quotient order $2 \mid 5 - 1$). -/
theorem resH1_tateKummerModTwentyFive_injective :
    Function.Injective (resH1 rotationSubgroup.subtype tateKummerModTwentyFiveDihedralRep) := by
  apply resH1_injective_zmod_pow_of_dvd_pred_prime (p := 5) (m := 2) rotationSubgroup
    tateKummerModTwentyFiveDihedralRep (by decide)
  rw [card_quotientRotationSubgroup]
  exact ⟨2, rfl⟩

/-- Trivial twisted module over `ZMod 3` on `Multiplicative (ZMod 3)` of order $3$. -/
def modThreeTrivialCyclicRep :
    TwistedGroupModule (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3) :=
  trivialModule (ZMod 3) (Multiplicative (ZMod 3)) (ZMod 3)

/-- Restriction to `⊥` of `Multiplicative (ZMod 3)` vanishes identically. -/
theorem resH1_bot_modThree_eq_zero :
    resH1 (⊥ : Subgroup (Multiplicative (ZMod 3))).subtype modThreeTrivialCyclicRep = 0 :=
  LinearMap.ext fun x ↦ by
    rcases cocycleClass_surjective modThreeTrivialCyclicRep x with ⟨c, rfl⟩
    rw [resH1_cocycleClass, LinearMap.zero_apply, cocycleClass_eq_zero_iff]
    refine ⟨0, funext fun n ↦ ?_⟩
    rw [Subsingleton.elim n 1, coboundaryMap_apply, map_zero, sub_self]
    exact (oneCocycle_eval_one _ (restrictCocycle _ _ c).2).symm

/-- Non-trivial additive identity $1$-cocycle on `Multiplicative (ZMod 3)` valued in `ZMod 3`. -/
def modThreeIdCocycle : OneCocycleSubmodule modThreeTrivialCyclicRep where
  val g := g.toAdd
  property g h := by simp only [modThreeTrivialCyclicRep, trivialModule_act, toAdd_mul]

/-- First cohomology $H^1(\mathbb{Z}/3\mathbb{Z}, \mathbb{Z}/3\mathbb{Z})$ is non-trivial. -/
theorem nontrivial_firstCohomology_modThreeTrivialCyclicRep :
    Nontrivial (FirstCohomology modThreeTrivialCyclicRep) := by
  refine ⟨⟨cocycleClass modThreeTrivialCyclicRep modThreeIdCocycle, 0, ?_⟩⟩
  rw [ne_eq, cocycleClass_eq_zero_iff]
  rintro ⟨m, hm⟩
  have h1 := congrFun hm (Multiplicative.ofAdd 1)
  simp only [coboundaryMap_apply, modThreeTrivialCyclicRep, trivialModule_act, sub_self] at h1
  exact absurd (h1 : (0 : ZMod 3) = (1 : ZMod 3)) (by decide)

/-- Sharpness of Soulé's prime-to-$p$ index hypothesis: when $p = 3$ divides $[G : N] = 3$ ($G =
\mathbb{Z}/3\mathbb{Z}$, $N = \bot$), subgroup restriction $\mathrm{res}_{N \le G}$ is not
injective. -/
theorem not_injective_resH1_bot_modThree :
    ¬ Function.Injective
      (resH1 (⊥ : Subgroup (Multiplicative (ZMod 3))).subtype modThreeTrivialCyclicRep) := by
  intro hinj
  rcases nontrivial_firstCohomology_modThreeTrivialCyclicRep with ⟨x, y, hxy⟩
  exact hxy (hinj (by rw [resH1_bot_modThree_eq_zero, LinearMap.zero_apply, LinearMap.zero_apply]))

/-- Concrete $p = 3$ Kummer $1$-cocycle restricted to `⊤` of `DihedralGroup 0`. -/
def dihedralKummerCocycleMod9 :
    OneCocycleSubmodule (restrict (⊤ : Subgroup (DihedralGroup 0)) tateKummerModNineDihedralRep) :=
  restrictCocycle (⊤ : Subgroup (DihedralGroup 0)).subtype tateKummerModNineDihedralRep
    (dihedralKummerCocycle (ZMod 9))

/-- Sharpness of coboundary quotienting in $G / N$ descent: for the inner element
$n_0 = r(1) \in D_\infty$, raw cocycle conjugation ${}^{r(1)} c$ is strictly distinct from $c$ in
$Z^1(D_\infty, \mathbb{Z}/9\mathbb{Z})$, even though $\mathrm{conj}_{r(1)}([c]) = [c]$ in
$H^1(D_\infty, \mathbb{Z}/9\mathbb{Z})$. -/
theorem conjCocycle_inner_dihedralKummerMod9_ne :
    let N := (⊤ : Subgroup (DihedralGroup 0))
    let n₀ : N := ⟨DihedralGroup.r 1, trivial⟩
    conjCocycle N tateKummerModNineDihedralRep (n₀ : DihedralGroup 0)
        dihedralKummerCocycleMod9.1 ≠ dihedralKummerCocycleMod9.1 ∧
      conjH1 N tateKummerModNineDihedralRep (n₀ : DihedralGroup 0)
        (cocycleClass (restrict N tateKummerModNineDihedralRep) dihedralKummerCocycleMod9) =
        cocycleClass (restrict N tateKummerModNineDihedralRep) dihedralKummerCocycleMod9 := by
  intro N n₀
  refine ⟨?_, ?_⟩
  · intro heq
    let s₀ : N := ⟨DihedralGroup.sr 0, trivial⟩
    have evalEq := congrFun heq s₀
    have hconjS : conjSubgroup N (n₀ : DihedralGroup 0) s₀ = ⟨DihedralGroup.sr 2, trivial⟩ := by
      ext
      simp only [coe_conjSubgroup, n₀, s₀, DihedralGroup.inv_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r]
      congr 1
    rw [conjCocycle_apply, hconjS] at evalEq
    have hid : tateKummerModNineDihedralRep.act (DihedralGroup.r 1) = LinearMap.id :=
      map_one (zmodTwoSignHom (ZMod 9) (ZMod 9))
    change tateKummerModNineDihedralRep.act (DihedralGroup.r 1)
        (dihedralKummerCocycleMod9.1 ⟨DihedralGroup.sr 2, trivial⟩) =
      dihedralKummerCocycleMod9.1 s₀ at evalEq
    rw [hid, LinearMap.id_apply] at evalEq
    have hval2 : dihedralKummerCocycleMod9.1 ⟨DihedralGroup.sr 2, trivial⟩ = -(2 : ZMod 9) := by
      change -(Int.castRingHom (ZMod 9) : ZMod 0 →+* ZMod 9) 2 = -(2 : ZMod 9)
      rw [map_ofNat]
    have hval0 : dihedralKummerCocycleMod9.1 s₀ = 0 := by
      change -(Int.castRingHom (ZMod 9) : ZMod 0 →+* ZMod 9) 0 = 0
      rw [map_zero, neg_zero]
    rw [hval2, hval0] at evalEq
    exact absurd evalEq (by decide)
  · rw [conjH1_coe_subgroup_eq_id, LinearMap.id_apply]

end ConcreteTateRepresentationsAndSharpness

end NumberTheory.AlgebraicKTheory.SubgroupRestrictionMap
