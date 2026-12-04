module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

/-!
# Taylor–Wiles Coset-Shift Non-Vanishing and Chebotarev Auxiliary Prime Sieving

This module develops the group-cohomological coset-shift non-vanishing mechanism and the
inductive $r$-step greedy Chebotarev basis-killing construction of auxiliary prime sets $Q_N$ in
the Taylor–Wiles patching method over genuine group, linear-algebra, and finite-set carriers:

1. **Crossed homomorphisms and the 2-point coset-shift dichotomy**: For $G$ acting $k$-linearly on
   $W$ via $\rho$ and $H \le G$ acting trivially on $W$, every $1$-cocycle $\psi : G \to W$
   satisfies $\psi(h g) = \psi(h) + \psi(g)$ ($h \in H$); when $H \trianglelefteq G$ is normal,
   $\psi(g h g^{-1}) = \rho(g)(\psi(h))$ makes $\mathrm{span}_k \psi(H)$ $G$-invariant. Whenever
   $\mathrm{span}_k \psi(H) = \top$ (automatic if $W$ is irreducible and $\psi|_H \ne 0$) and
   $\pi \ne 0$, some $h \in H$ satisfies $\pi(\psi(h)) \ne 0$, so at least one of $\sigma_0$ or
   $h \sigma_0$ satisfies $\pi(\psi(\sigma)) \ne 0$ while preserving $q(h \sigma_0) = q(\sigma_0)$
   for every quotient $q : G \to^* \Gamma$ with $H \le \ker(q)$.
2. **Chebotarev candidate spaces and cocycle bridge**: Formulates `ChebotarevCandidateSpace`,
   proves automatic infinitude of `admissible` when `DualSelmer` is nontrivial, and bridges from
   coset-shift group cocycles under infinite Frobenius realization.
3. **Greedy basis-killing, irredundancy, and sharpness**: Constructs admissible $Q$ with
   $|Q| = \mathrm{finrank}_k(\mathrm{DualSelmer})$, bijective `jointEval`, and
   $\bigcap_{q \in Q} \ker(\mathrm{evalAt}_q) = \perp$, proves $1$-dimensional punctured lines on
   $Q \setminus \{q_0\}$, and establishes strict minimality
   (`cannot_kill_dual_selmer_with_fewer_primes`).
4. **Level-$N$ patching towers and modular witnesses**: Constructs uniform-cardinality (and
   mutually disjoint) patching sequences $(Q_N)_{N \ge 0}$ with $p^N \mid (\mathrm{N}(q) - 1)$,
   instantiated unconditionally over $\mathbb{Z}/5\mathbb{Z}$ ($r = 2$) and $\mathbb{Z}/7\mathbb{Z}$
   ($r = 3$).

## Literature

- R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*,
  Ann. of Math. 141, 553–572 (Proposition 4 and Lemma 3).
- F. Diamond (1997), *The Taylor-Wiles method for modules*, Invent. Math. 128, 379–391 (Section 3).
- H. Darmon, F. Diamond, and R. Taylor (1997), *Fermat's Last Theorem*, Current Developments in
  Math., 1–154 (Lemma 2.49 and Theorem 2.50).

## Main declarations

- `IsOneCocycle`, `coboundary`, `ActsTriviallyOnSubgroup`, `cocycleSubgroupSpan`, `dualConj`,
  `IsIrreducibleRep`, `coset_shift_nonvanishing_or`, `exists_coset_lift_nonvanishing`,
  `exists_coset_lift_nonvanishing_of_span_eq_top`.
- `ChebotarevCandidateSpace`, `chebotarevCandidateSpaceOfCocycleSpan`,
  `chebotarevCandidateSpaceOfIrreducibleCocycle`, `jointEval`, `strictDualSelmer`,
  `exists_killing_prime_finset_card_eq_finrank`, `finrank_strictDualSelmer_erase_eq_one`,
  `cannot_kill_dual_selmer_with_fewer_primes`.
- `LevelCandidateSpace`, `exists_uniform_card_killing_prime_sequence`,
  `exists_level_congruence_killing_sequence`, `exists_pairwise_disjoint_killing_prime_sequence`,
  `zmodFiveCandidateSpace`, `zmodSevenCandidateSpace`, `zmodFiveBridgeCandidateSpace`,
  `zmodSevenBridgeCandidateSpace`.

## Source correspondence

Corresponds to `ChebotarevPrimeSieving.tex` (`\label{sec:chebotarev-prime-sieving}`):
- `\label{def:chebotarev-one-cocycle}`: `IsOneCocycle`, `coboundary`, `ActsTriviallyOnSubgroup`,
  `cocycleSubgroupSpan`, `dualConj`.
- `\label{lem:chebotarev-cocycle-calculus}`: `isOneCocycle_coboundary`, `IsOneCocycle.map_one`,
  `IsOneCocycle.map_inv`, `IsOneCocycle.map_mul_of_mem_trivial`,
  `IsOneCocycle.restrictSubgroupAddHom`.
- `\label{lem:chebotarev-normal-conj-equivariance}`: `IsOneCocycle.map_conj_of_mem_normal`,
  `cocycleSubgroupSpan_map_le`, `cocycleSubgroupSpan_map_eq`.
- `\label{def:chebotarev-irreducible-rep}`: `IsIrreducibleRep`.
- `\label{prop:chebotarev-conjugate-functional-separation}`: `isIrreducibleRep_of_finrank_eq_one`,
  `cocycleSubgroupSpan_eq_top_of_irreducible`,
  `exists_mem_subgroup_functional_ne_zero_of_span_eq_top`,
  `exists_mem_subgroup_functional_ne_zero_of_irreducible`, `exists_dualConj_ne_zero_iff`.
- `\label{thm:chebotarev-coset-shift-dichotomy}`: `coset_shift_nonvanishing_or`,
  `quotient_apply_coset_shift`, `exists_coset_lift_nonvanishing`,
  `exists_coset_lift_nonvanishing_of_span_eq_top`, `exists_coset_lift_nonvanishing_of_irreducible`.
- `\label{def:chebotarev-candidate-space}`: `ChebotarevCandidateSpace`,
  `ChebotarevCandidateSpace.avoidFinset`, `admissibleOfQuotient`, `frobEval`.
- `\label{lem:chebotarev-admissible-infinite}`:
  `ChebotarevCandidateSpace.admissible_infinite_of_nontrivial`.
- `\label{thm:chebotarev-cocycle-bridge}`: `chebotarevCandidateSpaceOfCocycleSpan`,
  `chebotarevCandidateSpaceOfIrreducibleCocycle`.
- `\label{def:chebotarev-joint-eval-strict-selmer}`: `jointEval`, `strictDualSelmer`.
- `\label{lem:chebotarev-hyperplane-finrank-step}`: `strictDualSelmer_eq_biInf`,
  `finrank_DualSelmer_le_finrank_strictDualSelmer_add_card`,
  `finrank_strictDualSelmer_insert_add_one`.
- `\label{lem:chebotarev-partial-killing-induction}`: `exists_partial_killing_finset`.
- `\label{thm:chebotarev-killing-prime-finset}`: `exists_killing_prime_finset_card_eq_finrank`,
  `exists_killing_prime_linearEquiv`.
- `\label{cor:chebotarev-irredundancy-dual-line}`: `finrank_strictDualSelmer_erase_eq_one`,
  `strictDualSelmer_erase_ne_bot`, `strictDualSelmer_erase_eq_span_singleton`.
- `\label{thm:chebotarev-sharpness-fewer-primes}`: `cannot_kill_dual_selmer_with_fewer_primes`,
  `card_ge_finrank_of_strictDualSelmer_eq_bot`.
- `\label{def:chebotarev-level-candidate-space}`: `LevelCandidateSpace`.
- `\label{thm:chebotarev-patching-prime-sequence}`: `exists_uniform_card_killing_prime_sequence`,
  `exists_level_congruence_killing_sequence`, `exists_pairwise_disjoint_killing_prime_sequence`.
- `\label{prop:chebotarev-explicit-zmod-realizations}`: `primePowCyclicLevelSpace`,
  `zmodFiveLevelSpace`, `zmodFiveCandidateSpace`, `zmodFiveLevelCandidateSpace`,
  `exists_zmodFive_killing_finset_card_two`, `zmodSevenLevelSpace`, `zmodSevenCandidateSpace`,
  `zmodSevenLevelCandidateSpace`, `exists_zmodSeven_killing_finset_card_three`,
  `zmodPairBridgeSpace`, `zmodFiveBridgeCandidateSpace`, `zmodSevenBridgeCandidateSpace`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.ChebotarevPrimeSieving

/-! ### 1. Crossed Homomorphisms, Trivial-Action Subgroups, and Coset-Shift Non-Vanishing -/

section GroupCocycles

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

/-- A map $\psi : G \to W$ is a $1$-cocycle (crossed homomorphism) for a $k$-linear group
representation $\rho : G \to^* (W \simeq_k W)$ if $\psi(x y) = \psi(x) + \rho(x)(\psi(y))$ for all
$x, y \in G$. Corresponds to `\label{def:chebotarev-one-cocycle}`. -/
def IsOneCocycle (ρ : G →* (W ≃ₗ[k] W)) (ψ : G → W) : Prop :=
  ∀ x y : G, ψ (x * y) = ψ x + ρ x (ψ y)

/-- The $1$-coboundary $g \mapsto \rho(g)(w) - w$ associated with a vector $w \in W$ under a
$k$-linear group representation $\rho$. Corresponds to `\label{def:chebotarev-one-cocycle}`. -/
def coboundary (ρ : G →* (W ≃ₗ[k] W)) (w : W) : G → W :=
  fun g ↦ ρ g w - w

@[scoped simp]
theorem coboundary_apply (ρ : G →* (W ≃ₗ[k] W)) (w : W) (g : G) :
    coboundary ρ w g = ρ g w - w :=
  rfl

/-- Every $1$-coboundary $g \mapsto \rho(g)(w) - w$ is a $1$-cocycle for $\rho$. Corresponds to
`\label{lem:chebotarev-cocycle-calculus}`. -/
theorem isOneCocycle_coboundary (ρ : G →* (W ≃ₗ[k] W)) (w : W) :
    IsOneCocycle ρ (coboundary ρ w) := by
  intro x y
  simp only [coboundary_apply, map_mul, mul_apply_eq_comp, map_sub]
  abel

/-- The zero map $G \to W$ is a $1$-cocycle for $\rho$. -/
theorem IsOneCocycle.zero (ρ : G →* (W ≃ₗ[k] W)) : IsOneCocycle ρ (0 : G → W) := by
  intro x y
  simp

/-- Pointwise addition of two $1$-cocycles for $\rho$ is a $1$-cocycle for $\rho$. -/
theorem IsOneCocycle.add {ρ : G →* (W ≃ₗ[k] W)} {ψ₁ ψ₂ : G → W}
    (h₁ : IsOneCocycle ρ ψ₁) (h₂ : IsOneCocycle ρ ψ₂) : IsOneCocycle ρ (ψ₁ + ψ₂) := by
  intro x y
  simp only [Pi.add_apply, h₁ x y, h₂ x y, map_add]
  abel

/-- Pointwise negation of a $1$-cocycle for $\rho$ is a $1$-cocycle for $\rho$. -/
theorem IsOneCocycle.neg {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    (hψ : IsOneCocycle ρ ψ) : IsOneCocycle ρ (-ψ) := by
  intro x y
  simp only [Pi.neg_apply, hψ x y, map_neg]
  abel

/-- Scalar multiplication of a $1$-cocycle for $\rho$ by $c \in k$ yields a $1$-cocycle. -/
theorem IsOneCocycle.smul {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    (c : k) (hψ : IsOneCocycle ρ ψ) : IsOneCocycle ρ (c • ψ) := by
  intro x y
  simp only [Pi.smul_apply, hψ x y, map_smul, smul_add]

/-- The $k$-submodule $Z^1(G, W) \le (G \to W)$ of $1$-cocycles for $\rho$. -/
def oneCocycleSubmodule (ρ : G →* (W ≃ₗ[k] W)) : Submodule k (G → W) where
  carrier := {ψ : G → W | IsOneCocycle ρ ψ}
  zero_mem' := IsOneCocycle.zero ρ
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' c _ hψ := hψ.smul c

@[scoped simp]
theorem mem_oneCocycleSubmodule_iff (ρ : G →* (W ≃ₗ[k] W)) (ψ : G → W) :
    ψ ∈ oneCocycleSubmodule ρ ↔ IsOneCocycle ρ ψ := Iff.rfl

/-- A subgroup $H \le G$ acts trivially on $W$ under $\rho$ if $\rho(h) = 1$ for all $h \in H$,
modelling $H_N = \ker(\bar{\rho} \times \chi_{\mathrm{cyc}, p^N})$. Corresponds to
`\label{def:chebotarev-one-cocycle}`. -/
def ActsTriviallyOnSubgroup (ρ : G →* (W ≃ₗ[k] W)) (H : Subgroup G) : Prop :=
  ∀ ⦃h : G⦄, h ∈ H → ρ h = 1

/-- The trivial representation acts trivially on every subgroup $H \le G$. -/
theorem actsTriviallyOnSubgroup_one (H : Subgroup G) :
    ActsTriviallyOnSubgroup (1 : G →* (W ≃ₗ[k] W)) H := fun _ _ ↦ rfl

/-- Any representation $\rho$ acts trivially on its own kernel `ρ.ker`. -/
theorem actsTriviallyOnSubgroup_ker (ρ : G →* (W ≃ₗ[k] W)) :
    ActsTriviallyOnSubgroup ρ ρ.ker := fun _ hh ↦ MonoidHom.mem_ker.mp hh

/-- Subgroup triviality is downward-closed along subgroup inclusions $H_1 \le H_2$. -/
theorem ActsTriviallyOnSubgroup.mono {ρ : G →* (W ≃ₗ[k] W)} {H₁ H₂ : Subgroup G}
    (hTriv : ActsTriviallyOnSubgroup ρ H₂) (hle : H₁ ≤ H₂) :
    ActsTriviallyOnSubgroup ρ H₁ := fun _ hh ↦ hTriv (hle hh)

variable (k) in
/-- The $k$-linear span $\mathrm{span}_k(\psi(H)) \le W$ of $\psi(H)$. Corresponds to
`\label{def:chebotarev-one-cocycle}`. -/
def cocycleSubgroupSpan (ψ : G → W) (H : Subgroup G) : Submodule k W :=
  Submodule.span k (ψ '' (H : Set G))

/-- For $h \in H$, the cocycle value $\psi(h)$ lies in `cocycleSubgroupSpan k ψ H`. -/
theorem mem_cocycleSubgroupSpan_of_mem {ψ : G → W} {H : Subgroup G} {h : G} (hh : h ∈ H) :
    ψ h ∈ cocycleSubgroupSpan k ψ H := Submodule.subset_span ⟨h, hh, rfl⟩

/-- The contragredient action $(g \cdot \pi)(w) = \pi(\rho(g)^{-1}(w))$ on $\pi : W \to_k k$.
Corresponds to `\label{def:chebotarev-one-cocycle}`. -/
def dualConj (ρ : G →* (W ≃ₗ[k] W)) (g : G) (π : W →ₗ[k] k) : W →ₗ[k] k :=
  π.comp (ρ g).symm.toLinearMap

@[scoped simp]
theorem dualConj_apply (ρ : G →* (W ≃ₗ[k] W)) (g : G) (π : W →ₗ[k] k) (w : W) :
    dualConj ρ g π w = π ((ρ g).symm w) := rfl

/-- Evaluation of `dualConj ρ g π` expressed via $g^{-1}$. -/
theorem dualConj_apply_inv (ρ : G →* (W ≃ₗ[k] W)) (g : G) (π : W →ₗ[k] k) (w : W) :
    dualConj ρ g π w = π (ρ g⁻¹ w) := by
  rw [dualConj_apply, map_inv]
  rfl

/-- Contragredient conjugation preserves non-vanishing of functionals. -/
theorem dualConj_ne_zero_iff (ρ : G →* (W ≃ₗ[k] W)) (g : G) (π : W →ₗ[k] k) :
    dualConj ρ g π ≠ 0 ↔ π ≠ 0 := by
  refine ⟨fun hne hπ ↦ hne ?_, fun hne hzero ↦ hne ?_⟩
  · ext w
    simp [hπ]
  · ext w
    simpa [dualConj_apply] using LinearMap.congr_fun hzero (ρ g w)

/-- Every $1$-cocycle maps the group identity $1 \in G$ to $0 \in W$. Corresponds to
`\label{lem:chebotarev-cocycle-calculus}`. -/
theorem IsOneCocycle.map_one {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    (hψ : IsOneCocycle ρ ψ) : ψ 1 = 0 := by
  have h1 : ψ (1 * 1) = ψ 1 + ρ 1 (ψ 1) := hψ 1 1
  rw [mul_one, _root_.map_one ρ] at h1
  change ψ 1 = ψ 1 + ψ 1 at h1
  exact add_left_cancel (h1.symm.trans (add_zero (ψ 1)).symm)

/-- Cocycle inversion identity $\psi(x^{-1}) = -\rho(x^{-1})(\psi(x))$. Corresponds to
`\label{lem:chebotarev-cocycle-calculus}`. -/
theorem IsOneCocycle.map_inv {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    (hψ : IsOneCocycle ρ ψ) (x : G) : ψ x⁻¹ = -(ρ x⁻¹ (ψ x)) := by
  have h1 : ψ 1 = 0 := hψ.map_one
  have hx : ψ (x⁻¹ * x) = ψ x⁻¹ + ρ x⁻¹ (ψ x) := hψ x⁻¹ x
  rw [inv_mul_cancel, h1] at hx
  exact eq_neg_of_add_eq_zero_left hx.symm

/-- Left coset additivity: if $H$ acts trivially on $W$ and $h \in H$, then
$\psi(h g) = \psi(h) + \psi(g)$ for every $g \in G$. Corresponds to
`\label{lem:chebotarev-cocycle-calculus}`. -/
theorem IsOneCocycle.map_mul_of_mem_trivial {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} (hψ : IsOneCocycle ρ ψ) (hTriv : ActsTriviallyOnSubgroup ρ H)
    {h : G} (hh : h ∈ H) (g : G) :
    ψ (h * g) = ψ h + ψ g := by
  rw [hψ h g, hTriv hh]
  rfl

/-- Restriction of a $1$-cocycle $\psi : G \to W$ to a subgroup $H \le G$ acting trivially on $W$
is an additive group homomorphism `Additive H →+ W`. Corresponds to
`\label{lem:chebotarev-cocycle-calculus}`. -/
def IsOneCocycle.restrictSubgroupAddHom {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} (hψ : IsOneCocycle ρ ψ) (hTriv : ActsTriviallyOnSubgroup ρ H) :
    Additive H →+ W where
  toFun x := ψ (Additive.toMul x).1
  map_zero' := hψ.map_one
  map_add' x y := hψ.map_mul_of_mem_trivial hTriv (Additive.toMul x).2 (Additive.toMul y).1

@[scoped simp]
theorem IsOneCocycle.restrictSubgroupAddHom_apply {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} (hψ : IsOneCocycle ρ ψ) (hTriv : ActsTriviallyOnSubgroup ρ H)
    (x : Additive H) :
    hψ.restrictSubgroupAddHom hTriv x = ψ (Additive.toMul x).1 :=
  rfl

/-- Conjugation equivariance on a normal trivial-action subgroup: if $H \trianglelefteq G$ acts
trivially on $W$, then $\psi(g h g^{-1}) = \rho(g)(\psi(h))$ for all $g \in G$ and $h \in H$.
Corresponds to `\label{lem:chebotarev-normal-conj-equivariance}`. -/
theorem IsOneCocycle.map_conj_of_mem_normal {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} [H.Normal] (hψ : IsOneCocycle ρ ψ)
    (hTriv : ActsTriviallyOnSubgroup ρ H) (g : G) {h : G} (hh : h ∈ H) :
    ψ (g * h * g⁻¹) = ρ g (ψ h) := by
  have hconj_mem : g * h * g⁻¹ ∈ H := Subgroup.Normal.conj_mem h hh g
  have hleft : ψ ((g * h * g⁻¹) * g) = ψ (g * h * g⁻¹) + ψ g :=
    hψ.map_mul_of_mem_trivial hTriv hconj_mem g
  have hmul : (g * h * g⁻¹) * g = g * h := by simp [mul_assoc]
  rw [hmul, hψ g h, add_comm (ψ (g * h * g⁻¹)) (ψ g)] at hleft
  exact (add_left_cancel hleft).symm

/-- For a normal subgroup $H \trianglelefteq G$ acting trivially on $W$, the $k$-submodule
`cocycleSubgroupSpan k ψ H` is $G$-invariant under $\rho$. Corresponds to
`\label{lem:chebotarev-normal-conj-equivariance}`. -/
theorem cocycleSubgroupSpan_map_le {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} [H.Normal] (hψ : IsOneCocycle ρ ψ)
    (hTriv : ActsTriviallyOnSubgroup ρ H) (g : G) :
    (cocycleSubgroupSpan k ψ H).map (ρ g).toLinearMap ≤ cocycleSubgroupSpan k ψ H := by
  rw [cocycleSubgroupSpan, Submodule.map_span_le]
  rintro _ ⟨h, hh, rfl⟩
  have hconj : g * h * g⁻¹ ∈ H := Subgroup.Normal.conj_mem h hh g
  change ρ g (ψ h) ∈ cocycleSubgroupSpan k ψ H
  rw [← hψ.map_conj_of_mem_normal hTriv g hh]
  exact mem_cocycleSubgroupSpan_of_mem hconj

/-- Exact $G$-equivariance equality $(\mathrm{span}_k \psi(H)).\mathrm{map}(\rho(g)) =
\mathrm{span}_k \psi(H)$ for normal trivial-action subgroups $H \trianglelefteq G$. Corresponds to
`\label{lem:chebotarev-normal-conj-equivariance}`. -/
theorem cocycleSubgroupSpan_map_eq {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} [H.Normal] (hψ : IsOneCocycle ρ ψ)
    (hTriv : ActsTriviallyOnSubgroup ρ H) (g : G) :
    (cocycleSubgroupSpan k ψ H).map (ρ g).toLinearMap = cocycleSubgroupSpan k ψ H := by
  apply le_antisymm (cocycleSubgroupSpan_map_le hψ hTriv g)
  intro w hw
  have hw' : (ρ g⁻¹).toLinearMap w ∈ cocycleSubgroupSpan k ψ H :=
    cocycleSubgroupSpan_map_le hψ hTriv g⁻¹ (Submodule.mem_map_of_mem hw)
  refine ⟨(ρ g⁻¹) w, hw', ?_⟩
  change ρ g (ρ g⁻¹ w) = w
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- A $k$-linear representation $\rho : G \to^* (W \simeq_k W)$ is irreducible if $W$ is nontrivial
and every $G$-invariant $k$-submodule $U \le W$ satisfies $U = \perp$ or $U = \top$. Corresponds to
`\label{def:chebotarev-irreducible-rep}`. -/
def IsIrreducibleRep (ρ : G →* (W ≃ₗ[k] W)) : Prop :=
  Nontrivial W ∧ ∀ U : Submodule k W, (∀ g : G, U.map (ρ g).toLinearMap ≤ U) → U = ⊥ ∨ U = ⊤

/-- Every representation on a $1$-dimensional $k$-vector space is irreducible. Corresponds to
`\label{prop:chebotarev-conjugate-functional-separation}`. -/
theorem isIrreducibleRep_of_finrank_eq_one [FiniteDimensional k W]
    (ρ : G →* (W ≃ₗ[k] W)) (hdim : Module.finrank k W = 1) :
    IsIrreducibleRep ρ := by
  refine ⟨?_, ?_⟩
  · by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hzero : Module.finrank k W = 0 := Module.finrank_zero_of_subsingleton
    omega
  · intro U _
    have hle : Module.finrank k U ≤ 1 := by
      rw [← hdim]
      exact Submodule.finrank_le U
    rcases Nat.eq_zero_or_pos (Module.finrank k U) with h0 | hpos
    · left
      exact (Submodule.finrank_eq_zero).mp h0
    · right
      apply Submodule.eq_top_of_finrank_eq
      omega

/-- Automatic spanning on irreducible representations: if $H \trianglelefteq G$ acts trivially on an
irreducible $k[G]$-representation $W$ and $\psi|_H \ne 0$, then
`cocycleSubgroupSpan k ψ H = ⊤`. Corresponds to
`\label{prop:chebotarev-conjugate-functional-separation}`. -/
theorem cocycleSubgroupSpan_eq_top_of_irreducible {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} [H.Normal] (hψ : IsOneCocycle ρ ψ)
    (hTriv : ActsTriviallyOnSubgroup ρ H) (hIrr : IsIrreducibleRep ρ)
    (hNonzero : ∃ h ∈ H, ψ h ≠ 0) :
    cocycleSubgroupSpan k ψ H = ⊤ := by
  rcases hIrr with ⟨_, hSub⟩
  rcases hSub (cocycleSubgroupSpan k ψ H) (cocycleSubgroupSpan_map_le hψ hTriv) with hBot | hTop
  · exfalso
    rcases hNonzero with ⟨h, hh, hne⟩
    have hmem : ψ h ∈ cocycleSubgroupSpan k ψ H := mem_cocycleSubgroupSpan_of_mem hh
    rw [hBot, Submodule.mem_bot] at hmem
    exact hne hmem
  · exact hTop

/-- Unconditional spanning functional separation: if $\mathrm{span}_k(\psi(H)) = \top$ and
$\pi : W \to_k k$ is nonzero, then there exists $h \in H$ such that $\pi(\psi(h)) \ne 0$.
Corresponds to `\label{prop:chebotarev-conjugate-functional-separation}`. -/
theorem exists_mem_subgroup_functional_ne_zero_of_span_eq_top {ψ : G → W}
    {H : Subgroup G} (hSpan : Submodule.span k (ψ '' (H : Set G)) = ⊤)
    {π : W →ₗ[k] k} (hπ : π ≠ 0) :
    ∃ h ∈ H, π (ψ h) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hπ
  ext w
  have hw : w ∈ (⊤ : Submodule k W) := Submodule.mem_top
  rw [← hSpan] at hw
  have hker : Submodule.span k (ψ '' (H : Set G)) ≤ LinearMap.ker π := by
    rw [Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩
    exact hall h hh
  exact hker hw

/-- Functional separation on irreducible representations: if $H \trianglelefteq G$ acts trivially on
an irreducible $k[G]$-module $W$, $\psi|_H \ne 0$, and $\pi \ne 0$, then some $h \in H$ satisfies
$\pi(\psi(h)) \ne 0$. Corresponds to `\label{prop:chebotarev-conjugate-functional-separation}`. -/
theorem exists_mem_subgroup_functional_ne_zero_of_irreducible
    {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W} {H : Subgroup G} [H.Normal]
    (hψ : IsOneCocycle ρ ψ) (hTriv : ActsTriviallyOnSubgroup ρ H)
    (hIrr : IsIrreducibleRep ρ) (hNonzero : ∃ h ∈ H, ψ h ≠ 0) {π : W →ₗ[k] k} (hπ : π ≠ 0) :
    ∃ h ∈ H, π (ψ h) ≠ 0 :=
  exists_mem_subgroup_functional_ne_zero_of_span_eq_top
    (cocycleSubgroupSpan_eq_top_of_irreducible hψ hTriv hIrr hNonzero) hπ

/-- Conjugate functional orbit separation equivalence: for a normal trivial-action subgroup
$H \trianglelefteq G$, $\psi(H)$ is not annihilated by all $G$-conjugates of $\pi$ iff $\pi$ itself
is nonzero on $\psi(H)$. Corresponds to
`\label{prop:chebotarev-conjugate-functional-separation}`. -/
theorem exists_dualConj_ne_zero_iff {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} [H.Normal] (hψ : IsOneCocycle ρ ψ)
    (hTriv : ActsTriviallyOnSubgroup ρ H) (π : W →ₗ[k] k) :
    (∃ g : G, ∃ h ∈ H, dualConj ρ g π (ψ h) ≠ 0) ↔ (∃ h ∈ H, π (ψ h) ≠ 0) := by
  refine ⟨?_, fun ⟨h, hh, hne⟩ ↦ ⟨1, h, hh, by rwa [dualConj_apply, map_one]⟩⟩
  rintro ⟨g, h, hh, hne⟩
  refine ⟨g⁻¹ * h * g, by simpa [inv_inv] using Subgroup.Normal.conj_mem h hh g⁻¹, ?_⟩
  have heq : ψ (g⁻¹ * h * g) = ρ g⁻¹ (ψ h) := by
    simpa [inv_inv] using hψ.map_conj_of_mem_normal hTriv g⁻¹ hh
  rwa [heq, ← dualConj_apply_inv]

/-- Two-point coset-shift dichotomy (Taylor–Wiles 1995, Proposition 4): if $H$ acts trivially on
$W$ and $h \in H$ satisfies $\pi(\psi(h)) \ne 0$, then for every $\sigma_0 \in G$, **at least one**
of $\sigma_0$ or $h \sigma_0$ satisfies $\pi(\psi(\sigma)) \ne 0$. Corresponds to
`\label{thm:chebotarev-coset-shift-dichotomy}`. -/
theorem coset_shift_nonvanishing_or {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W}
    {H : Subgroup G} (hψ : IsOneCocycle ρ ψ) (hTriv : ActsTriviallyOnSubgroup ρ H)
    {h : G} (hh : h ∈ H) (σ₀ : G) {π : W →ₗ[k] k} (hne : π (ψ h) ≠ 0) :
    π (ψ σ₀) ≠ 0 ∨ π (ψ (h * σ₀)) ≠ 0 := by
  by_cases hσ : π (ψ σ₀) = 0
  · exact Or.inr (by rwa [hψ.map_mul_of_mem_trivial hTriv hh σ₀, map_add, hσ, add_zero])
  · exact Or.inl hσ

/-- Quotient invariance under left coset shifts: if $H \le \ker(q)$ and $h \in H$, then
$q(h \sigma_0) = q(\sigma_0)$. Corresponds to `\label{thm:chebotarev-coset-shift-dichotomy}`. -/
theorem quotient_apply_coset_shift {Γ : Type*} [Group Γ] {H : Subgroup G}
    (qMap : G →* Γ) (hKer : H ≤ qMap.ker) {h : G} (hh : h ∈ H) (σ₀ : G) :
    qMap (h * σ₀) = qMap σ₀ := by
  rw [map_mul, MonoidHom.mem_ker.mp (hKer hh), one_mul]

/-- Existential coset-shift lift (`exists_coset_lift_nonvanishing`): given $h \in H$ with
$\pi(\psi(h)) \ne 0$ and $H \le \ker(q)$, some $\sigma \in \{\sigma_0, h \sigma_0\}$ satisfies both
$q(\sigma) = q(\sigma_0)$ and $\pi(\psi(\sigma)) \ne 0$. Corresponds to
`\label{thm:chebotarev-coset-shift-dichotomy}`. -/
theorem exists_coset_lift_nonvanishing {Γ : Type*} [Group Γ]
    {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W} {H : Subgroup G}
    (hψ : IsOneCocycle ρ ψ) (hTriv : ActsTriviallyOnSubgroup ρ H)
    (qMap : G →* Γ) (hKer : H ≤ qMap.ker) (σ₀ : G) {π : W →ₗ[k] k}
    {h : G} (hh : h ∈ H) (hne : π (ψ h) ≠ 0) :
    ∃ σ : G, (σ = σ₀ ∨ σ = h * σ₀) ∧ qMap σ = qMap σ₀ ∧ π (ψ σ) ≠ 0 := by
  rcases coset_shift_nonvanishing_or hψ hTriv hh σ₀ hne with h0 | h1
  · exact ⟨σ₀, Or.inl rfl, rfl, h0⟩
  · exact ⟨h * σ₀, Or.inr rfl, quotient_apply_coset_shift qMap hKer hh σ₀, h1⟩

/-- Spanning coset-shift lift: if $\mathrm{span}_k(\psi(H)) = \top$, $H$ acts trivially on $W$,
$H \le \ker(q)$, and $\pi \ne 0$, then for every $\sigma_0 \in G$ there exist $h \in H$ and
$\sigma \in \{\sigma_0, h \sigma_0\}$ with $q(\sigma) = q(\sigma_0)$ and $\pi(\psi(\sigma)) \ne 0$.
Corresponds to `\label{thm:chebotarev-coset-shift-dichotomy}`. -/
theorem exists_coset_lift_nonvanishing_of_span_eq_top {Γ : Type*} [Group Γ]
    {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W} {H : Subgroup G}
    (hψ : IsOneCocycle ρ ψ) (hTriv : ActsTriviallyOnSubgroup ρ H)
    (hSpan : Submodule.span k (ψ '' (H : Set G)) = ⊤)
    (qMap : G →* Γ) (hKer : H ≤ qMap.ker) (σ₀ : G) {π : W →ₗ[k] k} (hπ : π ≠ 0) :
    ∃ h ∈ H, ∃ σ : G, (σ = σ₀ ∨ σ = h * σ₀) ∧ qMap σ = qMap σ₀ ∧ π (ψ σ) ≠ 0 := by
  rcases exists_mem_subgroup_functional_ne_zero_of_span_eq_top hSpan hπ with ⟨h, hh, hne⟩
  rcases exists_coset_lift_nonvanishing hψ hTriv qMap hKer σ₀ hh hne with ⟨σ, hσ_or, hq, hπσ⟩
  exact ⟨h, hh, σ, hσ_or, hq, hπσ⟩

/-- Irreducible-representation coset-shift lift: if $H \trianglelefteq G$ acts trivially on an
irreducible $k[G]$-module $W$, $\psi|_H \ne 0$, $H \le \ker(q)$, and $\pi \ne 0$, then some
$h \in H$ and $\sigma \in \{\sigma_0, h \sigma_0\}$ satisfy $q(\sigma) = q(\sigma_0)$ and
$\pi(\psi(\sigma)) \ne 0$. Corresponds to `\label{thm:chebotarev-coset-shift-dichotomy}`. -/
theorem exists_coset_lift_nonvanishing_of_irreducible {Γ : Type*} [Group Γ]
    {ρ : G →* (W ≃ₗ[k] W)} {ψ : G → W} {H : Subgroup G} [H.Normal]
    (hψ : IsOneCocycle ρ ψ) (hTriv : ActsTriviallyOnSubgroup ρ H)
    (hIrr : IsIrreducibleRep ρ) (hNonzero : ∃ h ∈ H, ψ h ≠ 0)
    (qMap : G →* Γ) (hKer : H ≤ qMap.ker) (σ₀ : G) {π : W →ₗ[k] k} (hπ : π ≠ 0) :
    ∃ h ∈ H, ∃ σ : G, (σ = σ₀ ∨ σ = h * σ₀) ∧ qMap σ = qMap σ₀ ∧ π (ψ σ) ≠ 0 :=
  exists_coset_lift_nonvanishing_of_span_eq_top hψ hTriv
    (cocycleSubgroupSpan_eq_top_of_irreducible hψ hTriv hIrr hNonzero) qMap hKer σ₀ hπ

end GroupCocycles

/-! ### 2. Chebotarev Candidate Spaces and the Frobenius Realization Bridge -/

section CandidateSpaces

/-- A Chebotarev candidate space on a $k$-vector space `DualSelmer` indexed by `PrimeIdx`,
consisting of an admissible prime set `admissible` and local Frobenius evaluation functionals
`evalAt` such that for every nonzero dual Selmer class $\psi \ne 0$ and every finite forbidden set
$B$, some admissible prime $q \notin B$ satisfies $\mathrm{evalAt}_q(\psi) \ne 0$. Corresponds to
`\label{def:chebotarev-candidate-space}`. -/
structure ChebotarevCandidateSpace (k : Type*) [Field k] (PrimeIdx : Type*)
    (DualSelmer : Type*) [AddCommGroup DualSelmer] [Module k DualSelmer] where
  /-- Locus of admissible Taylor–Wiles auxiliary primes at the given congruence level. -/
  admissible : Set PrimeIdx
  /-- Local Frobenius evaluation functional at each prime index $q$. -/
  evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)
  /-- Finite-avoidance Chebotarev non-vanishing property on nonzero dual Selmer classes. -/
  exists_admissible_notMem_ne_zero :
    ∀ ⦃ψ : DualSelmer⦄, ψ ≠ 0 → ∀ (B : Finset PrimeIdx),
      ∃ q ∈ admissible, q ∉ B ∧ evalAt q ψ ≠ 0

/-- Removing any finite forbidden prime set $F$ from `C.admissible` yields a refined
`ChebotarevCandidateSpace` with the same evaluation functionals. Corresponds to
`\label{def:chebotarev-candidate-space}`. -/
def ChebotarevCandidateSpace.avoidFinset {k PrimeIdx DualSelmer : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer]
    (C : ChebotarevCandidateSpace k PrimeIdx DualSelmer) (F : Finset PrimeIdx) :
    ChebotarevCandidateSpace k PrimeIdx DualSelmer where
  admissible := {q ∈ C.admissible | q ∉ F}
  evalAt := C.evalAt
  exists_admissible_notMem_ne_zero ψ hψ B := by
    classical
    rcases C.exists_admissible_notMem_ne_zero hψ (B ∪ F) with ⟨q, hq_adm, hq_not, hq_ne⟩
    rw [Finset.mem_union, not_or] at hq_not
    exact ⟨q, ⟨hq_adm, hq_not.2⟩, hq_not.1, hq_ne⟩

/-- Pullback of a `ChebotarevCandidateSpace` along $e : D_1 \simeq_k D_2$. -/
def ChebotarevCandidateSpace.comapLinearEquiv {k PrimeIdx D₁ D₂ : Type*} [Field k]
    [AddCommGroup D₁] [Module k D₁] [AddCommGroup D₂] [Module k D₂]
    (C : ChebotarevCandidateSpace k PrimeIdx D₂) (e : D₁ ≃ₗ[k] D₂) :
    ChebotarevCandidateSpace k PrimeIdx D₁ where
  admissible := C.admissible
  evalAt q := (C.evalAt q).comp e.toLinearMap
  exists_admissible_notMem_ne_zero ψ hψ B := by
    have heψ : e ψ ≠ 0 := fun h0 ↦ hψ (e.injective (h0.trans e.map_zero.symm))
    exact C.exists_admissible_notMem_ne_zero heψ B

/-- Whenever `DualSelmer` is nontrivial, `C.admissible` is automatically infinite.
Corresponds to `\label{lem:chebotarev-admissible-infinite}`. -/
theorem ChebotarevCandidateSpace.admissible_infinite_of_nontrivial
    {k PrimeIdx DualSelmer : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer] [Nontrivial DualSelmer]
    (C : ChebotarevCandidateSpace k PrimeIdx DualSelmer) : C.admissible.Infinite := by
  intro hfin
  rcases exists_ne (0 : DualSelmer) with ⟨ψ, hψ⟩
  rcases C.exists_admissible_notMem_ne_zero hψ hfin.toFinset with ⟨q, hq_adm, hq_not, _⟩
  exact hq_not (hfin.mem_toFinset.mpr hq_adm)

/-- Admissible prime set outside `ramified` matching $q(\mathrm{Frob}_v) = q(\sigma_0)$.
Corresponds to `\label{def:chebotarev-candidate-space}`. -/
def admissibleOfQuotient {PrimeIdx G Γ : Type*} [Group G] [Group Γ]
    (ramified : Finset PrimeIdx) (frob : PrimeIdx → G) (qMap : G →* Γ) (σ₀ : G) : Set PrimeIdx :=
  {q : PrimeIdx | q ∉ ramified ∧ qMap (frob q) = qMap σ₀}

@[scoped simp]
theorem mem_admissibleOfQuotient_iff {PrimeIdx G Γ : Type*} [Group G] [Group Γ]
    (ramified : Finset PrimeIdx) (frob : PrimeIdx → G) (qMap : G →* Γ) (σ₀ : G) (q : PrimeIdx) :
    q ∈ admissibleOfQuotient ramified frob qMap σ₀ ↔ q ∉ ramified ∧ qMap (frob q) = qMap σ₀ :=
  Iff.rfl

/-- Local Frobenius evaluation functional sending $\psi$ to
$\pi(\mathrm{cocycleOf}(\psi)(\mathrm{frob}(q)))$. Corresponds to
`\label{def:chebotarev-candidate-space}`. -/
def frobEval {k PrimeIdx DualSelmer G W : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer] [AddCommGroup W] [Module k W]
    (cocycleOf : DualSelmer →ₗ[k] (G → W)) (frob : PrimeIdx → G) (π : W →ₗ[k] k)
    (q : PrimeIdx) : DualSelmer →ₗ[k] k where
  toFun ψ := π (cocycleOf ψ (frob q))
  map_add' _ _ := by rw [map_add, Pi.add_apply, map_add]
  map_smul' _ _ := by rw [map_smul, Pi.smul_apply, map_smul, RingHom.id_apply]

@[scoped simp]
theorem frobEval_apply {k PrimeIdx DualSelmer G W : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer] [AddCommGroup W] [Module k W]
    (cocycleOf : DualSelmer →ₗ[k] (G → W)) (frob : PrimeIdx → G) (π : W →ₗ[k] k)
    (q : PrimeIdx) (ψ : DualSelmer) :
    frobEval cocycleOf frob π q ψ = π (cocycleOf ψ (frob q)) := rfl

/-- Bridge theorem constructing a `ChebotarevCandidateSpace` from a group-cocycle embedding with
spanning subgroup image and infinite Frobenius realization. Corresponds to
`\label{thm:chebotarev-cocycle-bridge}`. -/
def chebotarevCandidateSpaceOfCocycleSpan
    {k PrimeIdx DualSelmer G W Γ : Type*} [Field k] [AddCommGroup DualSelmer]
    [Module k DualSelmer] [Group G] [AddCommGroup W] [Module k W] [Group Γ]
    (ρ : G →* (W ≃ₗ[k] W)) (H : Subgroup G) (hTriv : ActsTriviallyOnSubgroup ρ H)
    (qMap : G →* Γ) (hKer : H ≤ qMap.ker) (σ₀ : G) (π : W →ₗ[k] k) (hπ : π ≠ 0)
    (cocycleOf : DualSelmer →ₗ[k] (G → W))
    (hCocycle : ∀ ψ : DualSelmer, IsOneCocycle ρ (cocycleOf ψ))
    (hSpan : ∀ ⦃ψ : DualSelmer⦄, ψ ≠ 0 → Submodule.span k ((cocycleOf ψ) '' (H : Set G)) = ⊤)
    (ramified : Finset PrimeIdx) (frob : PrimeIdx → G)
    (hCheb : ∀ (g : G) (B : Finset PrimeIdx), ∃ q : PrimeIdx, q ∉ B ∧ frob q = g) :
    ChebotarevCandidateSpace k PrimeIdx DualSelmer where
  admissible := admissibleOfQuotient ramified frob qMap σ₀
  evalAt := frobEval cocycleOf frob π
  exists_admissible_notMem_ne_zero ψ hψ B := by
    rcases exists_coset_lift_nonvanishing_of_span_eq_top
        (hCocycle ψ) hTriv (hSpan hψ) qMap hKer σ₀ hπ with ⟨_, _, σ, _, hqσ, hπσ⟩
    classical
    rcases hCheb σ (B ∪ ramified) with ⟨q, hq_not, hfq⟩
    rw [Finset.mem_union, not_or] at hq_not
    refine ⟨q, ?_, hq_not.1, ?_⟩
    · rw [mem_admissibleOfQuotient_iff, hfq]
      exact ⟨hq_not.2, hqσ⟩
    · rw [frobEval_apply, hfq]
      exact hπσ

/-- Bridge theorem constructing a `ChebotarevCandidateSpace` from an irreducible $k[G]$-module
with normal trivial-action subgroup $H \trianglelefteq G$ and infinite Frobenius realization.
Corresponds to `\label{thm:chebotarev-cocycle-bridge}`. -/
def chebotarevCandidateSpaceOfIrreducibleCocycle
    {k PrimeIdx DualSelmer G W Γ : Type*} [Field k] [AddCommGroup DualSelmer]
    [Module k DualSelmer] [Group G] [AddCommGroup W] [Module k W] [Group Γ]
    (ρ : G →* (W ≃ₗ[k] W)) (H : Subgroup G) [H.Normal]
    (hTriv : ActsTriviallyOnSubgroup ρ H) (hIrr : IsIrreducibleRep ρ)
    (qMap : G →* Γ) (hKer : H ≤ qMap.ker) (σ₀ : G) (π : W →ₗ[k] k) (hπ : π ≠ 0)
    (cocycleOf : DualSelmer →ₗ[k] (G → W))
    (hCocycle : ∀ ψ : DualSelmer, IsOneCocycle ρ (cocycleOf ψ))
    (hResNeZero : ∀ ⦃ψ : DualSelmer⦄, ψ ≠ 0 → ∃ h ∈ H, cocycleOf ψ h ≠ 0)
    (ramified : Finset PrimeIdx) (frob : PrimeIdx → G)
    (hCheb : ∀ (g : G) (B : Finset PrimeIdx), ∃ q : PrimeIdx, q ∉ B ∧ frob q = g) :
    ChebotarevCandidateSpace k PrimeIdx DualSelmer :=
  chebotarevCandidateSpaceOfCocycleSpan ρ H hTriv qMap hKer σ₀ π hπ cocycleOf hCocycle
    (fun _ hψ ↦ cocycleSubgroupSpan_eq_top_of_irreducible
      (hCocycle _) hTriv hIrr (hResNeZero hψ)) ramified frob hCheb

end CandidateSpaces

/-! ### 3. Inductive Greedy Basis-Killing, Dual Selmer Annihilation, and Irredundancy -/

section GreedyBasisKilling

variable {k PrimeIdx DualSelmer : Type*} [Field k]
  [AddCommGroup DualSelmer] [Module k DualSelmer]

/-- Joint evaluation linear map sending a dual Selmer class $\psi$ to the tuple
$(q \mapsto \mathrm{evalAt}_q(\psi))_{q \in Q} \in (Q \to k)$. Corresponds to
`\label{def:chebotarev-joint-eval-strict-selmer}`. -/
def jointEval (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx) :
    DualSelmer →ₗ[k] (Q → k) :=
  LinearMap.pi (fun q : Q ↦ evalAt q.1)

@[scoped simp]
theorem jointEval_apply (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    (ψ : DualSelmer) (q : Q) :
    jointEval evalAt Q ψ q = evalAt q.1 ψ :=
  rfl

/-- Strictified dual Selmer $k$-submodule $H^1_{\mathcal{L}^*(Q)} \le \mathrm{DualSelmer}$ cut out
as the joint kernel of local Frobenius evaluations across $q \in Q$. Corresponds to
`\label{def:chebotarev-joint-eval-strict-selmer}`. -/
def strictDualSelmer (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx) :
    Submodule k DualSelmer :=
  LinearMap.ker (jointEval evalAt Q)

@[scoped simp]
theorem mem_strictDualSelmer_iff (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k))
    (Q : Finset PrimeIdx) (ψ : DualSelmer) :
    ψ ∈ strictDualSelmer evalAt Q ↔ ∀ q ∈ Q, evalAt q ψ = 0 := by
  rw [strictDualSelmer, LinearMap.mem_ker, funext_iff]
  constructor
  · intro h q hq
    exact h ⟨q, hq⟩
  · rintro h ⟨q, hq⟩
    exact h q hq

@[scoped simp]
theorem strictDualSelmer_empty (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) :
    strictDualSelmer evalAt ∅ = ⊤ := by
  ext ψ
  simp

/-- Antitonicity of `strictDualSelmer` under finite prime-set inclusion $S_1 \subseteq S_2$. -/
theorem strictDualSelmer_anti (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k))
    {S₁ S₂ : Finset PrimeIdx} (hsub : S₁ ⊆ S₂) :
    strictDualSelmer evalAt S₂ ≤ strictDualSelmer evalAt S₁ := by
  intro ψ hψ
  rw [mem_strictDualSelmer_iff] at hψ ⊢
  intro q hq
  exact hψ q (hsub hq)

/-- Adding a prime $q$ intersects `strictDualSelmer evalAt Q` with the local hyperplane
`LinearMap.ker (evalAt q)`. -/
theorem strictDualSelmer_insert [DecidableEq PrimeIdx]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (q : PrimeIdx) (Q : Finset PrimeIdx) :
    strictDualSelmer evalAt (insert q Q) =
      LinearMap.ker (evalAt q) ⊓ strictDualSelmer evalAt Q := by
  ext ψ
  simp only [mem_strictDualSelmer_iff, Finset.mem_insert, forall_eq_or_imp,
    Submodule.mem_inf, LinearMap.mem_ker]

/-- Identification of `strictDualSelmer evalAt Q` with the indexed intersection
$\bigcap_{q \in Q} \ker(\mathrm{evalAt}_q)$. Corresponds to
`\label{lem:chebotarev-hyperplane-finrank-step}`. -/
theorem strictDualSelmer_eq_biInf (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k))
    (Q : Finset PrimeIdx) :
    strictDualSelmer evalAt Q = ⨅ q ∈ Q, LinearMap.ker (evalAt q) := by
  ext ψ
  simp only [mem_strictDualSelmer_iff, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Rank-nullity lower bound: for any finite prime set $S$, the ambient dimension of `DualSelmer`
is at most $\mathrm{finrank}_k(H^1_{\mathcal{L}^*(S)}) + |S|$. Corresponds to
`\label{lem:chebotarev-hyperplane-finrank-step}`. -/
theorem finrank_DualSelmer_le_finrank_strictDualSelmer_add_card
    [FiniteDimensional k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (S : Finset PrimeIdx) :
    Module.finrank k DualSelmer ≤
      Module.finrank k (strictDualSelmer evalAt S) + S.card := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (jointEval evalAt S)
  have hle : Module.finrank k (LinearMap.range (jointEval evalAt S)) ≤
      Module.finrank k (S → k) := Submodule.finrank_le _
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
  change _ + Module.finrank k (strictDualSelmer evalAt S) = _ at hrn
  omega

/-- Hyperplane-cutting dimension drop: if $\psi_0 \in H^1_{\mathcal{L}^*(Q)}$ satisfies
$\mathrm{evalAt}_q(\psi_0) \ne 0$, then adjoining $q$ decreases the strictified dual Selmer
dimension by exactly $1$. Corresponds to `\label{lem:chebotarev-hyperplane-finrank-step}`. -/
theorem finrank_strictDualSelmer_insert_add_one [DecidableEq PrimeIdx]
    [FiniteDimensional k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    {q : PrimeIdx} {ψ₀ : DualSelmer} (hψ₀ : ψ₀ ∈ strictDualSelmer evalAt Q)
    (hne : evalAt q ψ₀ ≠ 0) :
    Module.finrank k (strictDualSelmer evalAt (insert q Q)) + 1 =
      Module.finrank k (strictDualSelmer evalAt Q) := by
  set K := strictDualSelmer evalAt Q
  set f : K →ₗ[k] k := (evalAt q).domRestrict K
  have hf_surj : Function.Surjective f := by
    intro c
    refine ⟨(c * (evalAt q ψ₀)⁻¹) • ⟨ψ₀, hψ₀⟩, ?_⟩
    rw [map_smul, smul_eq_mul]
    change c * (evalAt q ψ₀)⁻¹ * evalAt q ψ₀ = c
    exact inv_mul_cancel_right₀ hne c
  have hrange_top : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
  have hrange_dim : Module.finrank k (LinearMap.range f) = 1 := by
    rw [hrange_top, finrank_top, Module.finrank_self]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange_dim] at hrn
  set K' := strictDualSelmer evalAt (insert q Q)
  have hsub : K' ≤ K := strictDualSelmer_anti evalAt (Finset.subset_insert q Q)
  let e : K' ≃ₗ[k] LinearMap.ker f :=
    { toFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, by
        rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]
        exact (mem_strictDualSelmer_iff evalAt (insert q Q) x.1).mp x.2 q
          (Finset.mem_insert_self q Q)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨y.1.1, by
        rw [mem_strictDualSelmer_iff]
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrQ
        · exact LinearMap.mem_ker.mp y.2
        · exact (mem_strictDualSelmer_iff evalAt Q y.1.1).mp y.1.2 r hrQ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hker_dim : Module.finrank k K' = Module.finrank k (LinearMap.ker f) :=
    LinearEquiv.finrank_eq e
  omega

/-- Inductive $t$-step greedy prime selection: for every
$t \le \mathrm{finrank}_k(\mathrm{DualSelmer})$, there exists an admissible finite prime set $Q$
of exact cardinality $t$ cutting the strictified dual Selmer dimension down to
$\mathrm{finrank}_k(\mathrm{DualSelmer}) - t$. Corresponds to
`\label{lem:chebotarev-partial-killing-induction}`. -/
theorem exists_partial_killing_finset [FiniteDimensional k DualSelmer]
    (C : ChebotarevCandidateSpace k PrimeIdx DualSelmer) :
    ∀ {t : ℕ}, t ≤ Module.finrank k DualSelmer →
      ∃ Q : Finset PrimeIdx, (∀ q ∈ Q, q ∈ C.admissible) ∧ Q.card = t ∧
        Module.finrank k (strictDualSelmer C.evalAt Q) + t =
          Module.finrank k DualSelmer
  | 0, _ => by
      refine ⟨∅, fun q hq ↦ False.elim (Finset.notMem_empty q hq), Finset.card_empty, ?_⟩
      rw [strictDualSelmer_empty, finrank_top, add_zero]
  | t + 1, ht => by
      classical
      rcases exists_partial_killing_finset C (Nat.le_of_succ_le ht) with
        ⟨Q, hQadm, hQcard, hQdim⟩
      have hpos : 0 < Module.finrank k (strictDualSelmer C.evalAt Q) := by omega
      have hne_bot : strictDualSelmer C.evalAt Q ≠ ⊥ := by
        intro hbot
        have hzero : Module.finrank k (strictDualSelmer C.evalAt Q) = 0 :=
          (Submodule.finrank_eq_zero).mpr hbot
        omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨ψ₀, hψ₀_mem, hψ₀_ne⟩
      rcases C.exists_admissible_notMem_ne_zero hψ₀_ne Q with ⟨q, hq_adm, hq_notMem, hq_ne⟩
      refine ⟨insert q Q, ?_,
        (Finset.card_insert_of_notMem hq_notMem).trans (congrArg (· + 1) hQcard), ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrQ
        · exact hq_adm
        · exact hQadm r hrQ
      · have hstep := finrank_strictDualSelmer_insert_add_one C.evalAt Q hψ₀_mem hq_ne
        omega

/-- **Main Theorem** (`exists_killing_prime_finset_card_eq_finrank`, Taylor–Wiles 1995 Lemma 3 and
Darmon–Diamond–Taylor 1997 Theorem 2.50): for any finite-dimensional dual Selmer space `DualSelmer`
of rank $r = \mathrm{finrank}_k(\mathrm{DualSelmer})$ and any `ChebotarevCandidateSpace`, there
exists an admissible prime set $Q$ of exact cardinality $|Q| = r$ whose joint evaluation map
`jointEval C.evalAt Q : DualSelmer →ₗ[k] (Q → k)` is bijective and whose strictified dual Selmer
kernel $\bigcap_{q \in Q} \ker(\mathrm{evalAt}_q)$ vanishes identically. Corresponds to
`\label{thm:chebotarev-killing-prime-finset}`. -/
theorem exists_killing_prime_finset_card_eq_finrank
    [FiniteDimensional k DualSelmer] (C : ChebotarevCandidateSpace k PrimeIdx DualSelmer) :
    ∃ Q : Finset PrimeIdx,
      (∀ q ∈ Q, q ∈ C.admissible) ∧
      Q.card = Module.finrank k DualSelmer ∧
      Function.Bijective (jointEval C.evalAt Q) ∧
      (⨅ q ∈ Q, LinearMap.ker (C.evalAt q)) = ⊥ := by
  rcases exists_partial_killing_finset C (le_refl (Module.finrank k DualSelmer)) with
    ⟨Q, hQadm, hQcard, hQdim⟩
  have hker_zero : Module.finrank k (strictDualSelmer C.evalAt Q) = 0 := by omega
  have hker_bot : strictDualSelmer C.evalAt Q = ⊥ :=
    (Submodule.finrank_eq_zero).mp hker_zero
  have hinj : Function.Injective (jointEval C.evalAt Q) :=
    LinearMap.ker_eq_bot.mp hker_bot
  have hdim_eq : Module.finrank k DualSelmer = Module.finrank k (Q → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hQcard]
  have hsurj : Function.Surjective (jointEval C.evalAt Q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp hinj
  refine ⟨Q, hQadm, hQcard, ⟨hinj, hsurj⟩, ?_⟩
  rw [← strictDualSelmer_eq_biInf]
  exact hker_bot

/-- Packaging of a bijective `jointEval` as an explicit $k$-linear isomorphism
`DualSelmer ≃ₗ[k] (Q → k)` (`LinearEquiv.ofBijective`). -/
noncomputable def killingPrimeLinearEquivOfBijective
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    (hbij : Function.Bijective (jointEval evalAt Q)) :
    DualSelmer ≃ₗ[k] (Q → k) :=
  LinearEquiv.ofBijective (jointEval evalAt Q) hbij

/-- Linear-isomorphism formulation of the main Chebotarev basis-killing theorem, producing an
admissible prime set $Q$ of cardinality $\mathrm{finrank}_k(\mathrm{DualSelmer})$ together with a
$k$-linear equivalence $e : \mathrm{DualSelmer} \simeq_k (Q \to k)$ agreeing with `jointEval`.
Corresponds to `\label{thm:chebotarev-killing-prime-finset}`. -/
theorem exists_killing_prime_linearEquiv
    [FiniteDimensional k DualSelmer] (C : ChebotarevCandidateSpace k PrimeIdx DualSelmer) :
    ∃ Q : Finset PrimeIdx,
      (∀ q ∈ Q, q ∈ C.admissible) ∧
      Q.card = Module.finrank k DualSelmer ∧
      ∃ e : DualSelmer ≃ₗ[k] (Q → k),
        e.toLinearMap = jointEval C.evalAt Q ∧
        (⨅ q ∈ Q, LinearMap.ker (C.evalAt q)) = ⊥ := by
  rcases exists_killing_prime_finset_card_eq_finrank C with ⟨Q, hQadm, hQcard, hbij, hbot⟩
  refine ⟨Q, hQadm, hQcard, killingPrimeLinearEquivOfBijective C.evalAt Q hbij, ?_, hbot⟩
  ext ψ q
  rfl

/-- Irredundancy of minimal killing prime sets: if `jointEval evalAt Q` is bijective and
$q_0 \in Q$, then removing $q_0$ leaves an exact $1$-dimensional strictified dual Selmer space
together with a unique normalized dual class $\psi_0$ satisfying $\mathrm{evalAt}_{q_0}(\psi_0) = 1$
and vanishing on $Q \setminus \{q_0\}$. Corresponds to
`\label{cor:chebotarev-irredundancy-dual-line}`. -/
theorem finrank_strictDualSelmer_erase_eq_one [DecidableEq PrimeIdx]
    [FiniteDimensional k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    (hbij : Function.Bijective (jointEval evalAt Q)) {q₀ : PrimeIdx} (hq₀ : q₀ ∈ Q) :
    Module.finrank k (strictDualSelmer evalAt (Q.erase q₀)) = 1 ∧
    ∃! ψ : DualSelmer, evalAt q₀ ψ = 1 ∧ ∀ q ∈ Q.erase q₀, evalAt q ψ = 0 := by
  let e : DualSelmer ≃ₗ[k] (Q → k) := LinearEquiv.ofBijective (jointEval evalAt Q) hbij
  let v₀ : Q → k := Pi.single ⟨q₀, hq₀⟩ 1
  let ψ₀ : DualSelmer := e.symm v₀
  have h_app : jointEval evalAt Q ψ₀ = v₀ := e.apply_symm_apply v₀
  have hψ₀_q₀ : evalAt q₀ ψ₀ = 1 := by
    have h1 := congrFun h_app ⟨q₀, hq₀⟩
    simpa [jointEval_apply, v₀] using h1
  have hψ₀_erase : ∀ q ∈ Q.erase q₀, evalAt q ψ₀ = 0 := by
    intro q hq
    rcases Finset.mem_erase.mp hq with ⟨hq_ne, hq_mem⟩
    have h1 := congrFun h_app ⟨q, hq_mem⟩
    have hsub_ne : (⟨q, hq_mem⟩ : Q) ≠ ⟨q₀, hq₀⟩ := by
      intro heq
      exact hq_ne (congrArg Subtype.val heq)
    simpa [jointEval_apply, v₀, Pi.single_eq_of_ne hsub_ne] using h1
  have hψ₀_mem : ψ₀ ∈ strictDualSelmer evalAt (Q.erase q₀) :=
    (mem_strictDualSelmer_iff evalAt (Q.erase q₀) ψ₀).mpr hψ₀_erase
  have hψ₀_eval_ne : evalAt q₀ ψ₀ ≠ 0 := by
    rw [hψ₀_q₀]
    exact one_ne_zero
  have hstep := finrank_strictDualSelmer_insert_add_one evalAt (Q.erase q₀) hψ₀_mem hψ₀_eval_ne
  rw [Finset.insert_erase hq₀] at hstep
  have hker_bot : strictDualSelmer evalAt Q = ⊥ := LinearMap.ker_eq_bot.mpr hbij.1
  have hker_zero : Module.finrank k (strictDualSelmer evalAt Q) = 0 :=
    (Submodule.finrank_eq_zero).mpr hker_bot
  refine ⟨by omega, ⟨ψ₀, ⟨hψ₀_q₀, hψ₀_erase⟩, ?_⟩⟩
  intro ψ ⟨h1, her⟩
  apply hbij.1
  rw [h_app]
  ext ⟨q, hq⟩
  by_cases hqq : q = q₀
  · subst hqq
    simpa [jointEval_apply, v₀] using h1
  · have hq_er : q ∈ Q.erase q₀ := Finset.mem_erase.mpr ⟨hqq, hq⟩
    have hsub_ne : (⟨q, hq⟩ : Q) ≠ ⟨q₀, hq₀⟩ := by
      intro heq
      exact hqq (congrArg Subtype.val heq)
    simpa [jointEval_apply, v₀, Pi.single_eq_of_ne hsub_ne] using her q hq_er

/-- Removing any prime $q_0 \in Q$ from a bijective killing prime set leaves a nontrivial
strictified dual Selmer intersection $\bigcap_{q \in Q \setminus \{q_0\}} \ker(\mathrm{evalAt}_q)
\ne \perp$. Corresponds to `\label{cor:chebotarev-irredundancy-dual-line}`. -/
theorem strictDualSelmer_erase_ne_bot [DecidableEq PrimeIdx] [FiniteDimensional k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    (hbij : Function.Bijective (jointEval evalAt Q)) {q₀ : PrimeIdx} (hq₀ : q₀ ∈ Q) :
    (⨅ q ∈ Q.erase q₀, LinearMap.ker (evalAt q)) ≠ ⊥ := by
  rcases finrank_strictDualSelmer_erase_eq_one evalAt Q hbij hq₀ with ⟨hdim, _⟩
  rw [← strictDualSelmer_eq_biInf]
  intro hbot
  have hzero : Module.finrank k (strictDualSelmer evalAt (Q.erase q₀)) = 0 :=
    (Submodule.finrank_eq_zero).mpr hbot
  omega

/-- Explicit $1$-dimensional line decomposition: when `jointEval evalAt Q` is bijective and
$\psi_0$ satisfies $\mathrm{evalAt}_{q_0}(\psi_0) = 1$ and vanishes on $Q \setminus \{q_0\}$, the
strictified dual Selmer submodule on $Q \setminus \{q_0\}$ equals $k \cdot \psi_0$. Corresponds to
`\label{cor:chebotarev-irredundancy-dual-line}`. -/
theorem strictDualSelmer_erase_eq_span_singleton [DecidableEq PrimeIdx]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    (hbij : Function.Bijective (jointEval evalAt Q)) {q₀ : PrimeIdx} (hq₀ : q₀ ∈ Q)
    {ψ₀ : DualSelmer} (h1 : evalAt q₀ ψ₀ = 1)
    (her : ∀ q ∈ Q.erase q₀, evalAt q ψ₀ = 0) :
    strictDualSelmer evalAt (Q.erase q₀) = Submodule.span k ({ψ₀} : Set DualSelmer) := by
  apply le_antisymm
  · intro ψ hψ
    rw [Submodule.mem_span_singleton]
    refine ⟨evalAt q₀ ψ, ?_⟩
    apply hbij.1
    ext ⟨q, hq⟩
    by_cases hqq : q = q₀
    · subst hqq
      simp [jointEval_apply, h1]
    · have hq_er : q ∈ Q.erase q₀ := Finset.mem_erase.mpr ⟨hqq, hq⟩
      have hψ_z : evalAt q ψ = 0 :=
        (mem_strictDualSelmer_iff evalAt (Q.erase q₀) ψ).mp hψ q hq_er
      simp [jointEval_apply, her q hq_er, hψ_z]
  · rw [Submodule.span_singleton_le_iff_mem, mem_strictDualSelmer_iff]
    exact her

/-- **Sharpness and Strict Minimality** (`cannot_kill_dual_selmer_with_fewer_primes`): for ANY
finite prime set $Q$ with $|Q| < \mathrm{finrank}_k(\mathrm{DualSelmer})$, the strictified dual
Selmer kernel has dimension at least $\mathrm{finrank}_k(\mathrm{DualSelmer}) - |Q| \ge 1$ and is
strictly nonzero. Corresponds to `\label{thm:chebotarev-sharpness-fewer-primes}`. -/
theorem cannot_kill_dual_selmer_with_fewer_primes [FiniteDimensional k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    (hcard : Q.card < Module.finrank k DualSelmer) :
    Module.finrank k DualSelmer - Q.card ≤
      Module.finrank k ↥(⨅ q ∈ Q, LinearMap.ker (evalAt q)) ∧
    (⨅ q ∈ Q, LinearMap.ker (evalAt q)) ≠ ⊥ ∧
    ∃ ψ : DualSelmer, ψ ≠ 0 ∧ ∀ q ∈ Q, evalAt q ψ = 0 := by
  have hdim := finrank_DualSelmer_le_finrank_strictDualSelmer_add_card evalAt Q
  rw [strictDualSelmer_eq_biInf] at hdim
  have hpos : 1 ≤ Module.finrank k ↥(⨅ q ∈ Q, LinearMap.ker (evalAt q)) := by omega
  have hne_bot : (⨅ q ∈ Q, LinearMap.ker (evalAt q)) ≠ ⊥ := by
    intro hbot
    have hzero : Module.finrank k ↥(⨅ q ∈ Q, LinearMap.ker (evalAt q)) = 0 :=
      (Submodule.finrank_eq_zero).mpr hbot
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨ψ, hψ_mem, hψ_ne⟩
  rw [← strictDualSelmer_eq_biInf, mem_strictDualSelmer_iff] at hψ_mem
  exact ⟨by omega, hne_bot, ⟨ψ, hψ_ne, hψ_mem⟩⟩

/-- Minimality lower bound: any finite prime set $Q$ annihilating the dual Selmer space satisfies
$\mathrm{finrank}_k(\mathrm{DualSelmer}) \le |Q|$. Corresponds to
`\label{thm:chebotarev-sharpness-fewer-primes}`. -/
theorem card_ge_finrank_of_strictDualSelmer_eq_bot [FiniteDimensional k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    (hbot : (⨅ q ∈ Q, LinearMap.ker (evalAt q)) = ⊥) :
    Module.finrank k DualSelmer ≤ Q.card := by
  by_contra hlt
  push Not at hlt
  exact (cannot_kill_dual_selmer_with_fewer_primes evalAt Q hlt).2.1 hbot

end GreedyBasisKilling

/-! ### 4. Uniform-Cardinality Patching Sequences and Explicit Modular Realizations -/

section PatchingTowersAndWitnesses

/-- An arithmetic level-$N$ tower of Chebotarev candidate spaces on a common `DualSelmer` space
associated with a prime/base $p$, equipped with an integer norm `normNat : PrimeIdx → ℕ` such that
every level-$N$ admissible prime $q$ satisfies $p^N \mid (\mathrm{normNat}(q) - 1)$. Corresponds to
`\label{def:chebotarev-level-candidate-space}`. -/
structure LevelCandidateSpace (k : Type*) [Field k] (PrimeIdx : Type*)
    (DualSelmer : Type*) [AddCommGroup DualSelmer] [Module k DualSelmer] (p : ℕ) where
  /-- Arithmetic norm $\mathrm{N}(q) \in \mathbb{N}$ attached to each prime index $q$. -/
  normNat : PrimeIdx → ℕ
  /-- Level-$N$ Chebotarev candidate space on the fixed `DualSelmer` space. -/
  atLevel : ℕ → ChebotarevCandidateSpace k PrimeIdx DualSelmer
  /-- Cyclotomic congruence law $p^N \mid (\mathrm{N}(q) - 1)$ at level $N$. -/
  pow_dvd_norm_sub_one :
    ∀ (N : ℕ) ⦃q : PrimeIdx⦄, q ∈ (atLevel N).admissible → p ^ N ∣ (normNat q - 1)

section PatchingLanguage

variable {k PrimeIdx DualSelmer : Type*} [Field k]
  [AddCommGroup DualSelmer] [Module k DualSelmer] [FiniteDimensional k DualSelmer]

/-- Simultaneous Taylor–Wiles patching sequence of uniform cardinality $r$: for any level-indexed
family of candidate spaces on a fixed finite-dimensional `DualSelmer` space, there exists a sequence
`Q_seq : ℕ → Finset PrimeIdx` such that at every level $N$, `(Q_seq N).card = r`, every $q \in Q_N$
is level-$N$ admissible, and `jointEval` gives `DualSelmer ≃ₗ[k] (Q_seq N → k)`.
Corresponds to `\label{thm:chebotarev-patching-prime-sequence}`. -/
theorem exists_uniform_card_killing_prime_sequence
    (family : ℕ → ChebotarevCandidateSpace k PrimeIdx DualSelmer) :
    ∃ Q_seq : ℕ → Finset PrimeIdx, ∀ N : ℕ,
      (∀ q ∈ Q_seq N, q ∈ (family N).admissible) ∧
      (Q_seq N).card = Module.finrank k DualSelmer ∧
      Function.Bijective (jointEval (family N).evalAt (Q_seq N)) ∧
      (⨅ q ∈ Q_seq N, LinearMap.ker ((family N).evalAt q)) = ⊥ ∧
      Nonempty (DualSelmer ≃ₗ[k] (Q_seq N → k)) := by
  have hall := fun N ↦ exists_killing_prime_finset_card_eq_finrank (family N)
  refine ⟨fun N ↦ Classical.choose (hall N), fun N ↦ ?_⟩
  rcases Classical.choose_spec (hall N) with ⟨hadm, hcard, hbij, hbot⟩
  exact ⟨hadm, hcard, hbij, hbot, ⟨LinearEquiv.ofBijective _ hbij⟩⟩

/-- Arithmetic congruence-level patching sequence: for a `LevelCandidateSpace` with base $p$,
constructs `Q_seq : ℕ → Finset PrimeIdx` of uniform cardinality $r$ where every $q \in Q_N$
satisfies $p^N \mid (\mathrm{normNat}(q) - 1)$ and `jointEval` induces an isomorphism
`DualSelmer ≃ₗ[k] (Q_seq N → k)`. Corresponds to
`\label{thm:chebotarev-patching-prime-sequence}`. -/
theorem exists_level_congruence_killing_sequence
    {p : ℕ} (L : LevelCandidateSpace k PrimeIdx DualSelmer p) :
    ∃ Q_seq : ℕ → Finset PrimeIdx, ∀ N : ℕ,
      (∀ q ∈ Q_seq N, q ∈ (L.atLevel N).admissible ∧ p ^ N ∣ (L.normNat q - 1)) ∧
      (Q_seq N).card = Module.finrank k DualSelmer ∧
      Function.Bijective (jointEval (L.atLevel N).evalAt (Q_seq N)) ∧
      Nonempty (DualSelmer ≃ₗ[k] (Q_seq N → k)) := by
  rcases exists_uniform_card_killing_prime_sequence L.atLevel with ⟨Q_seq, hseq⟩
  refine ⟨Q_seq, fun N ↦ ?_⟩
  rcases hseq N with ⟨hadm, hcard, hbij, _, hequiv⟩
  exact ⟨fun q hq ↦ ⟨hadm q hq, L.pow_dvd_norm_sub_one N (hadm q hq)⟩, hcard, hbij, hequiv⟩

private noncomputable def disjointPatchingState
    (family : ℕ → ChebotarevCandidateSpace k PrimeIdx DualSelmer) :
    ℕ → Finset PrimeIdx × Finset PrimeIdx
  | 0 =>
      let Q₀ := Classical.choose (exists_killing_prime_finset_card_eq_finrank (family 0))
      (Q₀, Q₀)
  | n + 1 =>
      let prev := disjointPatchingState family n
      let ex := exists_killing_prime_finset_card_eq_finrank ((family (n + 1)).avoidFinset prev.2)
      let Qnext := Classical.choose ex
      have hdisj : Disjoint prev.2 Qnext :=
        Finset.disjoint_right.mpr fun q hq ↦ ((Classical.choose_spec ex).1 q hq).2
      (Qnext, prev.2.disjUnion Qnext hdisj)

private theorem disjointPatchingState_fst_subset_snd
    (family : ℕ → ChebotarevCandidateSpace k PrimeIdx DualSelmer) :
    ∀ {m n : ℕ}, m ≤ n →
      (disjointPatchingState family m).1 ⊆ (disjointPatchingState family n).2
  | m, 0, hmn => by
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm0
      exact Finset.Subset.refl _
  | m, n + 1, hmn => by
      dsimp only [disjointPatchingState]
      rcases Nat.of_le_succ hmn with hle | rfl
      · intro q hq
        rw [Finset.mem_disjUnion]
        exact Or.inl (disjointPatchingState_fst_subset_snd family hle hq)
      · intro q hq
        rw [Finset.mem_disjUnion]
        exact Or.inr hq

/-- Mutually disjoint uniform-cardinality Taylor–Wiles patching sequence: constructs
`Q_seq : ℕ → Finset PrimeIdx` such that $Q_m \cap Q_n = \emptyset$ for all $m \ne n$, while every
$Q_N$ is level-$N$ admissible of exact cardinality $r$ with bijective `jointEval`. Corresponds to
`\label{thm:chebotarev-patching-prime-sequence}`. -/
theorem exists_pairwise_disjoint_killing_prime_sequence
    (family : ℕ → ChebotarevCandidateSpace k PrimeIdx DualSelmer) :
    ∃ Q_seq : ℕ → Finset PrimeIdx,
      Pairwise (fun m n ↦ Disjoint (Q_seq m) (Q_seq n)) ∧
      ∀ N : ℕ, (∀ q ∈ Q_seq N, q ∈ (family N).admissible) ∧
        (Q_seq N).card = Module.finrank k DualSelmer ∧
        Function.Bijective (jointEval (family N).evalAt (Q_seq N)) := by
  let Q_seq : ℕ → Finset PrimeIdx := fun N ↦ (disjointPatchingState family N).1
  have hdisj_lt : ∀ {m n : ℕ}, m < n → Disjoint (Q_seq m) (Q_seq n) := by
    intro m n hlt
    rcases n with _ | n
    · omega
    · have hsub := disjointPatchingState_fst_subset_snd family (Nat.lt_succ_iff.mp hlt)
      have hspec := Classical.choose_spec
        (exists_killing_prime_finset_card_eq_finrank
          ((family (n + 1)).avoidFinset (disjointPatchingState family n).2))
      exact Finset.disjoint_left.mpr fun q hqm hqn ↦ (hspec.1 q hqn).2 (hsub hqm)
  refine ⟨Q_seq, fun m n hmn ↦ ?_, fun N ↦ ?_⟩
  · rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hdisj_lt hlt
    · exact False.elim (hmn rfl)
    · exact (hdisj_lt hgt).symm
  · rcases N with _ | n
    · rcases Classical.choose_spec
        (exists_killing_prime_finset_card_eq_finrank (family 0)) with ⟨hadm, hcard, hbij, _⟩
      exact ⟨hadm, hcard, hbij⟩
    · rcases Classical.choose_spec
        (exists_killing_prime_finset_card_eq_finrank
          ((family (n + 1)).avoidFinset (disjointPatchingState family n).2)) with
        ⟨hadm, hcard, hbij, _⟩
      exact ⟨fun q hq ↦ (hadm q hq).1, hcard, hbij⟩

end PatchingLanguage

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- General unconditional level-$N$ cyclic Chebotarev candidate space over $\mathbb{Z}/p\mathbb{Z}$
of dual Selmer rank $r \ge 1$ (`Fin r → ZMod p`) with infinite prime index $\mathbb{N}$ and
cyclotomic congruence $p^N \mid (q - 1)$. Corresponds to
`\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def primePowCyclicLevelSpace (p r N : ℕ) [Fact (Nat.Prime p)] [NeZero r] :
    ChebotarevCandidateSpace (ZMod p) ℕ (Fin r → ZMod p) where
  admissible := {q : ℕ | p ^ N ∣ (q - 1) ∧ 1 < q}
  evalAt q := LinearMap.proj (⟨((q - 1) / p ^ N) % r, Nat.mod_lt _ (NeZero.pos r)⟩ : Fin r)
  exists_admissible_notMem_ne_zero := by
    intro ψ hψ B
    have hex : ∃ i : Fin r, ψ i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hψ
      ext i
      exact hall i
    rcases hex with ⟨i, hi⟩
    have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
    have hpow_pos : 0 < p ^ N := pow_pos hp_pos N
    have hr_pos : 0 < r := NeZero.pos r
    let M : ℕ := B.sup id + 1
    let m₀ : ℕ := r * (M + 1) + i.1
    let q : ℕ := p ^ N * m₀ + 1
    refine ⟨q, ⟨⟨m₀, by omega⟩, ?_⟩, ?_, ?_⟩
    · have hm_ge : 2 ≤ m₀ := by
        have h2 : 1 * 2 ≤ r * (M + 1) := Nat.mul_le_mul hr_pos (by omega)
        omega
      have hmul_ge : 1 * 2 ≤ p ^ N * m₀ := Nat.mul_le_mul hpow_pos hm_ge
      omega
    · intro hmem
      have hle : q ≤ B.sup id := Finset.le_sup (f := id) hmem
      have hm_ge : M ≤ m₀ := by
        have h1 : 1 * (M + 1) ≤ r * (M + 1) := Nat.mul_le_mul hr_pos (le_refl _)
        omega
      have hmul_ge : 1 * M ≤ p ^ N * m₀ := Nat.mul_le_mul hpow_pos hm_ge
      omega
    · have hdiv : (q - 1) / p ^ N = m₀ := by
        change (p ^ N * m₀ + 1 - 1) / p ^ N = m₀
        rw [Nat.add_sub_cancel, mul_comm, Nat.mul_div_cancel m₀ hpow_pos]
      have hmod : ((q - 1) / p ^ N) % r = i.1 := by
        rw [hdiv]
        change (r * (M + 1) + i.1) % r = i.1
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
      have hfin : (⟨((q - 1) / p ^ N) % r, Nat.mod_lt _ hr_pos⟩ : Fin r) = i := Fin.ext hmod
      simpa [hfin] using hi

/-- Explicit unconditional level-$N$ Chebotarev candidate space over $\mathbb{Z}/5\mathbb{Z}$ of
dual Selmer rank $r = 2$ (`Fin 2 → ZMod 5`). Corresponds to
`\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodFiveLevelSpace (N : ℕ) :
    ChebotarevCandidateSpace (ZMod 5) ℕ (Fin 2 → ZMod 5) :=
  primePowCyclicLevelSpace 5 2 N

/-- Level-$1$ Chebotarev candidate space over $\mathbb{Z}/5\mathbb{Z}$ on `Fin 2 → ZMod 5`.
Corresponds to `\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodFiveCandidateSpace : ChebotarevCandidateSpace (ZMod 5) ℕ (Fin 2 → ZMod 5) :=
  zmodFiveLevelSpace 1

/-- Unconditional `LevelCandidateSpace` tower over $\mathbb{Z}/5\mathbb{Z}$ ($p = 5$, $r = 2$).
Corresponds to `\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodFiveLevelCandidateSpace : LevelCandidateSpace (ZMod 5) ℕ (Fin 2 → ZMod 5) 5 where
  normNat := id
  atLevel := zmodFiveLevelSpace
  pow_dvd_norm_sub_one _ _ hq := hq.1

/-- Explicit verification of $|Q| = 2$ and bijective joint evaluation for
`zmodFiveCandidateSpace`. Corresponds to `\label{prop:chebotarev-explicit-zmod-realizations}`. -/
theorem exists_zmodFive_killing_finset_card_two :
    ∃ Q : Finset ℕ,
      (∀ q ∈ Q, 5 ∣ (q - 1) ∧ 1 < q) ∧
      Q.card = 2 ∧
      Function.Bijective (jointEval zmodFiveCandidateSpace.evalAt Q) ∧
      (⨅ q ∈ Q, LinearMap.ker (zmodFiveCandidateSpace.evalAt q)) = ⊥ := by
  rcases exists_killing_prime_finset_card_eq_finrank zmodFiveCandidateSpace with
    ⟨Q, hQadm, hQcard, hbij, hbot⟩
  have hrank : Module.finrank (ZMod 5) (Fin 2 → ZMod 5) = 2 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hrank] at hQcard
  refine ⟨Q, ?_, hQcard, hbij, hbot⟩
  intro q hq
  have hadm := hQadm q hq
  simpa [zmodFiveCandidateSpace, zmodFiveLevelSpace, primePowCyclicLevelSpace] using hadm

/-- Explicit unconditional level-$N$ Chebotarev candidate space over $\mathbb{Z}/7\mathbb{Z}$ of
dual Selmer rank $r = 3$ (`Fin 3 → ZMod 7`). Corresponds to
`\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodSevenLevelSpace (N : ℕ) :
    ChebotarevCandidateSpace (ZMod 7) ℕ (Fin 3 → ZMod 7) :=
  primePowCyclicLevelSpace 7 3 N

/-- Level-$1$ Chebotarev candidate space over $\mathbb{Z}/7\mathbb{Z}$ on `Fin 3 → ZMod 7`.
Corresponds to `\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodSevenCandidateSpace : ChebotarevCandidateSpace (ZMod 7) ℕ (Fin 3 → ZMod 7) :=
  zmodSevenLevelSpace 1

/-- Unconditional `LevelCandidateSpace` tower over $\mathbb{Z}/7\mathbb{Z}$ ($p = 7$, $r = 3$).
Corresponds to `\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodSevenLevelCandidateSpace : LevelCandidateSpace (ZMod 7) ℕ (Fin 3 → ZMod 7) 7 where
  normNat := id
  atLevel := zmodSevenLevelSpace
  pow_dvd_norm_sub_one _ _ hq := hq.1

/-- Explicit verification of $|Q| = 3$ and bijective joint evaluation for
`zmodSevenCandidateSpace`. Corresponds to `\label{prop:chebotarev-explicit-zmod-realizations}`. -/
theorem exists_zmodSeven_killing_finset_card_three :
    ∃ Q : Finset ℕ,
      (∀ q ∈ Q, 7 ∣ (q - 1) ∧ 1 < q) ∧
      Q.card = 3 ∧
      Function.Bijective (jointEval zmodSevenCandidateSpace.evalAt Q) ∧
      (⨅ q ∈ Q, LinearMap.ker (zmodSevenCandidateSpace.evalAt q)) = ⊥ := by
  rcases exists_killing_prime_finset_card_eq_finrank zmodSevenCandidateSpace with
    ⟨Q, hQadm, hQcard, hbij, hbot⟩
  have hrank : Module.finrank (ZMod 7) (Fin 3 → ZMod 7) = 3 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hrank] at hQcard
  refine ⟨Q, ?_, hQcard, hbij, hbot⟩
  intro q hq
  have hadm := hQadm q hq
  simpa [zmodSevenCandidateSpace, zmodSevenLevelSpace, primePowCyclicLevelSpace] using hadm

/-- Second-coordinate quotient homomorphism on `Multiplicative (ZMod p × ZMod p)`. -/
def zmodPairQuotientHom (p : ℕ) :
    Multiplicative (ZMod p × ZMod p) →* Multiplicative (ZMod p) where
  toFun g := Multiplicative.ofAdd (Multiplicative.toAdd g).2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- First-coordinate crossed homomorphism `Multiplicative (ZMod p × ZMod p) → ZMod p`. -/
def zmodPairFstCocycle (p : ℕ) (g : Multiplicative (ZMod p × ZMod p)) : ZMod p :=
  (Multiplicative.toAdd g).1

/-- Explicit `IsOneCocycle` producer on `Multiplicative (ZMod p × ZMod p)`. -/
theorem isOneCocycle_zmodPairFst (p : ℕ) [Fact (Nat.Prime p)] :
    IsOneCocycle (1 : Multiplicative (ZMod p × ZMod p) →* (ZMod p ≃ₗ[ZMod p] ZMod p))
      (zmodPairFstCocycle p) := fun _ _ ↦ rfl

/-- Explicit `IsOneCocycle` producer on `Multiplicative (ZMod 5 × ZMod 5)`. -/
theorem isOneCocycle_zmodFiveFst :
    IsOneCocycle (1 : Multiplicative (ZMod 5 × ZMod 5) →* (ZMod 5 ≃ₗ[ZMod 5] ZMod 5))
      (zmodPairFstCocycle 5) :=
  isOneCocycle_zmodPairFst 5

/-- Explicit `IsOneCocycle` producer on `Multiplicative (ZMod 7 × ZMod 7)`. -/
theorem isOneCocycle_zmodSevenFst :
    IsOneCocycle (1 : Multiplicative (ZMod 7 × ZMod 7) →* (ZMod 7 ≃ₗ[ZMod 7] ZMod 7))
      (zmodPairFstCocycle 7) :=
  isOneCocycle_zmodPairFst 7

/-- Explicit `ActsTriviallyOnSubgroup` producer on `(zmodPairQuotientHom 5).ker`. -/
theorem actsTriviallyOnSubgroup_zmodFiveKer :
    ActsTriviallyOnSubgroup
      (1 : Multiplicative (ZMod 5 × ZMod 5) →* (ZMod 5 ≃ₗ[ZMod 5] ZMod 5))
      (zmodPairQuotientHom 5).ker :=
  actsTriviallyOnSubgroup_one (zmodPairQuotientHom 5).ker

/-- Explicit `ActsTriviallyOnSubgroup` producer on `(zmodPairQuotientHom 7).ker`. -/
theorem actsTriviallyOnSubgroup_zmodSevenKer :
    ActsTriviallyOnSubgroup
      (1 : Multiplicative (ZMod 7 × ZMod 7) →* (ZMod 7 ≃ₗ[ZMod 7] ZMod 7))
      (zmodPairQuotientHom 7).ker :=
  actsTriviallyOnSubgroup_one (zmodPairQuotientHom 7).ker

/-- Explicit `IsIrreducibleRep` producer on the $1$-dimensional module $\mathbb{Z}/5\mathbb{Z}$. -/
theorem isIrreducibleRep_zmodFiveLine :
    IsIrreducibleRep
      (1 : Multiplicative (ZMod 5 × ZMod 5) →* (ZMod 5 ≃ₗ[ZMod 5] ZMod 5)) :=
  isIrreducibleRep_of_finrank_eq_one _ (Module.finrank_self (ZMod 5))

/-- Explicit `IsIrreducibleRep` producer on the $1$-dimensional module $\mathbb{Z}/7\mathbb{Z}$. -/
theorem isIrreducibleRep_zmodSevenLine :
    IsIrreducibleRep
      (1 : Multiplicative (ZMod 7 × ZMod 7) →* (ZMod 7 ≃ₗ[ZMod 7] ZMod 7)) :=
  isIrreducibleRep_of_finrank_eq_one _ (Module.finrank_self (ZMod 7))

/-- Periodic Frobenius realization map into `Multiplicative (ZMod p × ZMod p)`. -/
def zmodPairFrob (p n : ℕ) : Multiplicative (ZMod p × ZMod p) :=
  Multiplicative.ofAdd (((n % p : ℕ) : ZMod p), ((((n / p) % p : ℕ) : ZMod p)))

/-- Every element of `Multiplicative (ZMod p × ZMod p)` is realized infinitely often by
`zmodPairFrob p`. -/
theorem exists_zmodPairFrob_notMem (p : ℕ) [Fact (Nat.Prime p)]
    (g : Multiplicative (ZMod p × ZMod p)) (B : Finset ℕ) :
    ∃ q : ℕ, q ∉ B ∧ zmodPairFrob p q = g := by
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  let a : ℕ := (Multiplicative.toAdd g).1.val
  let b : ℕ := (Multiplicative.toAdd g).2.val
  have ha : a < p := ZMod.val_lt (Multiplicative.toAdd g).1
  have hb : b < p := ZMod.val_lt (Multiplicative.toAdd g).2
  let M : ℕ := B.sup id + 1
  let k₀ : ℕ := p * M + b
  let q : ℕ := p * k₀ + a
  refine ⟨q, ?_, ?_⟩
  · intro hmem
    have hle : q ≤ B.sup id := Finset.le_sup (f := id) hmem
    have hk_ge : 1 * M ≤ p * M := Nat.mul_le_mul hp_pos (le_refl _)
    have hq_ge : 1 * M ≤ p * k₀ := Nat.mul_le_mul hp_pos (by omega)
    omega
  · apply Multiplicative.toAdd.injective
    ext
    · have hmod : q % p = a := by
        change (p * k₀ + a) % p = a
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
      change ((q % p : ℕ) : ZMod p) = (Multiplicative.toAdd g).1
      rw [hmod]
      exact ZMod.natCast_zmod_val (Multiplicative.toAdd g).1
    · have hdiv : q / p = k₀ := by
        have heq : q = a + k₀ * p := by
          dsimp [q]
          ring
        rw [heq, Nat.add_mul_div_right a k₀ hp_pos, Nat.div_eq_of_lt ha, zero_add]
      have hmod2 : (q / p) % p = b := by
        rw [hdiv]
        change (p * M + b) % p = b
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
      change (((q / p) % p : ℕ) : ZMod p) = (Multiplicative.toAdd g).2
      rw [hmod2]
      exact ZMod.natCast_zmod_val (Multiplicative.toAdd g).2

/-- Linear cocycle embedding `ZMod p →ₗ[ZMod p] (Multiplicative (ZMod p × ZMod p) → ZMod p)`. -/
def zmodPairCocycleEmbedding (p : ℕ) [Fact (Nat.Prime p)] :
    ZMod p →ₗ[ZMod p] (Multiplicative (ZMod p × ZMod p) → ZMod p) where
  toFun c := c • zmodPairFstCocycle p
  map_add' c₁ c₂ := add_smul c₁ c₂ (zmodPairFstCocycle p)
  map_smul' c₁ c₂ := mul_smul c₁ c₂ (zmodPairFstCocycle p)

/-- General group-cocycle bridge candidate space over $\mathbb{Z}/p\mathbb{Z}$ constructed directly
via `chebotarevCandidateSpaceOfIrreducibleCocycle` at $\sigma_0 = (0, 1)$, where every cocycle in
the family initially vanishes prior to coset shifting. Corresponds to
`\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodPairBridgeSpace (p : ℕ) [Fact (Nat.Prime p)] :
    ChebotarevCandidateSpace (ZMod p) ℕ (ZMod p) :=
  chebotarevCandidateSpaceOfIrreducibleCocycle
    (1 : Multiplicative (ZMod p × ZMod p) →* (ZMod p ≃ₗ[ZMod p] ZMod p))
    (zmodPairQuotientHom p).ker (actsTriviallyOnSubgroup_one (zmodPairQuotientHom p).ker)
    (isIrreducibleRep_of_finrank_eq_one _ (Module.finrank_self (ZMod p)))
    (zmodPairQuotientHom p) (le_refl _) (Multiplicative.ofAdd (0, 1)) LinearMap.id
    (fun h0 ↦ one_ne_zero (LinearMap.congr_fun h0 (1 : ZMod p)))
    (zmodPairCocycleEmbedding p) (fun c ↦ (isOneCocycle_zmodPairFst p).smul c)
    (fun c hc ↦ ⟨Multiplicative.ofAdd (1, 0), rfl,
      by simpa [zmodPairCocycleEmbedding, zmodPairFstCocycle] using hc⟩)
    ∅ (zmodPairFrob p) (exists_zmodPairFrob_notMem p)

/-- Explicit `ChebotarevCandidateSpace` over $\mathbb{Z}/5\mathbb{Z}$ from the group-cocycle bridge.
Corresponds to `\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodFiveBridgeCandidateSpace : ChebotarevCandidateSpace (ZMod 5) ℕ (ZMod 5) :=
  zmodPairBridgeSpace 5

/-- Explicit `ChebotarevCandidateSpace` over $\mathbb{Z}/7\mathbb{Z}$ from the group-cocycle bridge.
Corresponds to `\label{prop:chebotarev-explicit-zmod-realizations}`. -/
def zmodSevenBridgeCandidateSpace : ChebotarevCandidateSpace (ZMod 7) ℕ (ZMod 7) :=
  zmodPairBridgeSpace 7

end PatchingTowersAndWitnesses

end NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.ChebotarevPrimeSieving
