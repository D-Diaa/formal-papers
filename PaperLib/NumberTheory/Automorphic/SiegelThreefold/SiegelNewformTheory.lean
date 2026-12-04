/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelParamodBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelParamodular
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelAtkinLehner

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Roberts--Schmidt Local-to-Global Paramodular Newform Theory for $\mathrm{GSp}_4$

Formalizes the local-to-global paramodular newform theory of Roberts and Schmidt for
$\mathrm{GSp}_4$ on top of `SiegelParamodBase`, `SiegelParamodular`, and `SiegelAtkinLehner`,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Minimal Local and Global Paramodular Conductors**: defines the minimal local conductor
   $a(\pi_p) = \min \{ n \ge 0 \mid V^{K(p^n)} \ne 0 \}$ (`paramodLocalConductor`), the global
   paramodular conductor $N_\pi = \prod_{p \in S} p^{a(\pi_p)}$ (`paramodGlobalConductor`), and
   the global Atkin--Lehner sign $\varepsilon(\pi) = \prod_{p \in S} \varepsilon_p$, proving exact
   prime-power factorization recovery, uniqueness of the conductor profile, disjoint-support
   multiplicativity, divisibility characterization $N_\pi \mid M$, and $\varepsilon(\pi) \in
   \{+1, -1\}$.
2. **Local and Global Multiplicity One (Newvector Uniqueness up to Scalar)**: proves that a
   $1$-dimensional minimal-level subspace $V^{K(p^a)}$ determines a unique newvector up to
   nonzero scalar $c \in K^\times$ which is automatically a simultaneous eigenvector of $u_a$
   (with sign $\varepsilon_p \in \{+1, -1\}$) and of every $K(p^a)$-preserving Hecke operator;
   lifts multiplicity one to finite tensor products at level $K(N_\pi)$ via
   `Module.finrank_tensorProduct`; and establishes the multiplicative global dimension formula
   $\dim V_\pi^{K(M)} = \prod_p \lfloor (v_p(M) - a(\pi_p) + 2)^2 / 4 \rfloor$ for $N_\pi \mid M$
   (vanishing whenever $N_\pi \nmid M$).
3. **Oldspace Decomposition via $\theta, \theta', \eta$ and Exact Formal Generating Series**:
   constructs the iterated level-raising operators $\eta^k$ and $\theta^i (\theta')^j \eta^k$,
   proves exact Atkin--Lehner intertwining ($u_{n + 2k} \circ \eta^k = \eta^k \circ u_n$ and
   $\theta \leftrightarrow \theta'$ exchange), and establishes exact formal power series
   identities in $\mathbb{Z}[[T]]$ (`PowerSeries ℤ`):
   - the $2$-generator Siegel / Saito--Kurokawa and generic first-difference series
     $\sum_{n \ge 0} (\lfloor n/2 \rfloor + 1) T^n = 1 / ((1 - T)(1 - T^2))$,
   - the $3$-generator ($\theta, \theta', \eta$) generic Roberts--Schmidt series
     $\sum_{n \ge 0} \lfloor (n + 2)^2 / 4 \rfloor T^n = 1 / ((1 - T)^2(1 - T^2))$,
   - the exact link $(1 - T) \cdot \sum \lfloor (n + 2)^2 / 4 \rfloor T^n = 1 / ((1 - T)(1 - T^2))$,
   - the Atkin--Lehner trace series $\sum_{n \ge 0} \mathrm{Tr}(u_{a+n} \mid V(a+n)) T^n =
     \varepsilon / (1 - T^2)^2$,
   - all five Iwahori-spherical Grothendieck-group series identities, and
   - exact Möbius inversion recovering local newform dimensions from total level dimensions.
4. **Global Paramodular Hecke Eigenform Decomposition**: proves linear independence
   (`iSupIndep`) of distinct simultaneous Hecke eigenspaces over any field $K$, finite-dimensional
   direct-sum dimension additivity, simultaneous Atkin--Lehner $\pm 1$ refinement whenever
   $2 \ne 0$ in $K$, and the multiplicative global Roberts--Schmidt oldspace--newspace dimension
   formula $D(N) = \sum_{M \mid N} \nu(M) \psi_{\mathrm{RS}}(N / M)$.
5. **Ground Realizations ($N \in \{1, 2, 3, 5, 6, 12, 30, 36\}$) and Four-Way Sharpness Suite**:
   verifies concrete global conductors, multiplicities, and power-series evaluations alongside
   four sharpness obstructions.

## Main definitions

* `ParamodHasFixed`, `paramodLocalConductor`, `paramodGlobalConductor`, `paramodGlobalALSign`,
  `paramodGlobalGenericDim`.
* `paramodEtaPowOp`, `paramodSiegelSeries`, `paramodGenericSeries`, `paramodALTraceSeries`,
  `paramodKlingenSeries`, `paramodIwahoriSeries`.
* `paramodJointEigenspace`, `paramodOldspaceMult`, `paramodGlobalTotalDim`.

## Main results

* `paramod_localConductor_spec`, `paramod_globalConductor_factorization_and_sign`.
* `paramod_local_multiplicity_one`, `paramod_global_newvector_uniqueness_and_dim`.
* `paramod_etaPow_intertwines_al`, `paramod_generating_series_exact`,
  `paramod_iwahori_series_identities`, `paramod_newform_dimension_inversion`.
* `paramod_hecke_eigenform_decomposition`, `paramod_oldspaceMult_multiplicative_and_totalDim`.
* `paramod_newform_ground_realizations`, `paramod_newform_sharpness_suite`.

## References

* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Mathematics
  **1918**, Springer-Verlag, Berlin, 2007, Ch. 2--5 and Ch. 7,
  doi:10.1007/978-3-540-73324-9.
* W. Casselman, *On some results of Atkin and Lehner*, Math. Ann. **201** (1973), 301--314,
  doi:10.1007/BF01428197.
* W.-C. W. Li, *Newforms and functional equations*, Math. Ann. **212** (1975), 285--315,
  doi:10.1007/BF01344466.
* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*,
  Russian Math. Surveys **29** (1974), 45--116, doi:10.1070/RM1974v029n03ABEH001285.
* I. I. Piatetski-Shapiro, *Multiplicity one theorems*, in *Automorphic Forms, Representations
  and $L$-Functions*, Proc. Sympos. Pure Math. **33** (1979), Part 1, 209--212,
  doi:10.1090/pspum/033.1/546599.

## Tags

paramodular newforms, conductor, multiplicity one, oldspace decomposition, generating series,
Hecke eigenform decomposition, Roberts-Schmidt, GSp(4)
-/

public section

open Finset PowerSeries
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Minimal Local and Global Paramodular Conductors -/

section MinimalParamodularConductors

/-- Non-vanishing predicate for $K(p^n)$-fixed vectors in a representation $\rho$ of
$\mathrm{GSp}_4(\mathbb{Q}_p)$. -/
@[expose]
def ParamodHasFixed {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) : Prop :=
  ∃ v : paramodFixedSubspace ρ n, v ≠ 0

/-- Minimal local paramodular conductor $a(\pi_p) = \min \{ n \in \mathbb{N} \mid V^{K(p^n)}
\ne 0 \}$ of a paramodular representation $\rho$. -/
@[expose]
noncomputable def paramodLocalConductor {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (h : ∃ n : ℕ, ParamodHasFixed ρ n) : ℕ :=
  @Nat.find (ParamodHasFixed ρ) (Classical.decPred _) h

/-- Characterization and uniqueness of the minimal local paramodular conductor $a(\pi_p)$:
$V(a(\pi_p))$ is nontrivial, $V(n) = 0$ (and $\dim_K V(n) = 0$) for every $n < a(\pi_p)$, and
any level $a$ satisfying these two properties equals $a(\pi_p)$. -/
theorem paramod_localConductor_spec {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (h : ∃ n : ℕ, ParamodHasFixed ρ n) :
    ParamodHasFixed ρ (paramodLocalConductor ρ h) ∧
      (∀ n < paramodLocalConductor ρ h,
        paramodFixedSubspace ρ n = ⊥ ∧ Module.finrank K (paramodFixedSubspace ρ n) = 0) ∧
      (∀ a : ℕ, ParamodHasFixed ρ a → (∀ n < a, ¬ ParamodHasFixed ρ n) →
        paramodLocalConductor ρ h = a) := by
  have hspec : ParamodHasFixed ρ (paramodLocalConductor ρ h) :=
    @Nat.find_spec (ParamodHasFixed ρ) (Classical.decPred _) h
  have hmin : ∀ n < paramodLocalConductor ρ h, ¬ ParamodHasFixed ρ n := fun n hn ↦
    @Nat.find_min (ParamodHasFixed ρ) (Classical.decPred _) h n hn
  refine ⟨hspec, ?_, ?_⟩
  · intro n hn
    have hzero : ∀ v : paramodFixedSubspace ρ n, v = 0 := fun v ↦
      by_contra fun hv ↦ hmin n hn ⟨v, hv⟩
    have hbot : paramodFixedSubspace ρ n = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      exact congrArg Subtype.val (hzero ⟨x, hx⟩)
    have hsub : Subsingleton (paramodFixedSubspace ρ n) :=
      ⟨fun x y ↦ (hzero x).trans (hzero y).symm⟩
    exact ⟨hbot, Module.finrank_zero_of_subsingleton⟩
  · intro a ha hlt
    exact le_antisymm (@Nat.find_min' (ParamodHasFixed ρ) (Classical.decPred _) h a ha)
      (not_lt.mp fun hbad ↦ hlt _ hbad hspec)

/-- Global paramodular conductor $N_\pi = \prod_{p \in S} p^{a(\pi_p)}$ attached to a finite set
of ramified primes $S$ and local conductor profile $a : \mathbb{N} \to \mathbb{N}$. -/
@[expose]
def paramodGlobalConductor (S : Finset ℕ) (a : ℕ → ℕ) : ℕ :=
  ∏ p ∈ S, p ^ a p

/-- Empty support gives global conductor $1$. -/
@[simp] theorem paramodGlobalConductor_empty (a : ℕ → ℕ) :
    paramodGlobalConductor ∅ a = 1 := rfl

/-- Singleton prime support gives prime-power global conductor $p^{a(p)}$. -/
@[simp] theorem paramodGlobalConductor_singleton (p : ℕ) (a : ℕ → ℕ) :
    paramodGlobalConductor {p} a = p ^ a p := by
  simp [paramodGlobalConductor]

/-- Global Atkin--Lehner sign $\varepsilon(\pi) = \prod_{p \in S} \varepsilon_p$ attached to
local Atkin--Lehner signs $\varepsilon : \mathbb{N} \to \mathbb{Z}$. -/
@[expose]
def paramodGlobalALSign (S : Finset ℕ) (ε : ℕ → ℤ) : ℤ :=
  ∏ p ∈ S, ε p

/-- Empty support gives global Atkin--Lehner sign $+1$. -/
@[simp] theorem paramodGlobalALSign_empty (ε : ℕ → ℤ) :
    paramodGlobalALSign ∅ ε = 1 := rfl

/-- Exact prime-power factorization, conductor recovery, disjoint multiplicativity, divisibility
criterion, and global Atkin--Lehner sign law for $N_\pi = \prod_{p \in S} p^{a(\pi_p)}$. -/
theorem paramod_globalConductor_factorization_and_sign (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℕ) :
    paramodGlobalConductor S a ≠ 0 ∧
      (∀ q : ℕ, (paramodGlobalConductor S a).factorization q = if q ∈ S then a q else 0) ∧
      (∀ b : ℕ → ℕ, paramodGlobalConductor S a = paramodGlobalConductor S b ↔
        ∀ p ∈ S, a p = b p) ∧
      (∀ S' : Finset ℕ, Disjoint S S' →
        paramodGlobalConductor (S ∪ S') a =
          paramodGlobalConductor S a * paramodGlobalConductor S' a) ∧
      (∀ M : ℕ, M ≠ 0 →
        (paramodGlobalConductor S a ∣ M ↔ ∀ p ∈ S, a p ≤ M.factorization p)) ∧
      (∀ ε : ℕ → ℤ, (∀ p ∈ S, ε p = 1 ∨ ε p = -1) →
        paramodGlobalALSign S ε = 1 ∨ paramodGlobalALSign S ε = -1) := by
  have hne : paramodGlobalConductor S a ≠ 0 := by
    rw [paramodGlobalConductor, Finset.prod_ne_zero_iff]
    intro p hp
    exact pow_ne_zero _ (hS p hp).ne_zero
  have hfac : ∀ q : ℕ, (paramodGlobalConductor S a).factorization q = if q ∈ S then a q else 0 := by
    intro q
    rw [paramodGlobalConductor, Nat.factorization_prod_apply (fun p hp ↦
      pow_ne_zero _ (hS p hp).ne_zero)]
    have hterm : ∀ p ∈ S, (p ^ a p).factorization q = if q = p then a p else 0 := by
      intro p hp
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS p hp).factorization,
        Finsupp.single_apply]
      by_cases hqp : p = q
      · subst hqp; simp
      · have hne' : q ≠ p := Ne.symm hqp
        simp [hqp, hne']
    rw [Finset.sum_congr rfl hterm]
    by_cases hq : q ∈ S
    · rw [ite_eq_left hq, Finset.sum_eq_single q]
      · simp
      · intro p _ hpq; simp [Ne.symm hpq]
      · intro hnot; exact absurd hq hnot
    · rw [ite_eq_right hq, Finset.sum_eq_zero]
      intro p hp
      exact ite_eq_right fun heq : q = p ↦ hq (heq ▸ hp)
  refine ⟨hne, hfac, ?_, ?_, ?_, ?_⟩
  · intro b
    constructor
    · intro heq p hp
      have hf := congrArg (fun n ↦ n.factorization p) heq
      have hfb : (paramodGlobalConductor S b).factorization p = if p ∈ S then b p else 0 := by
        rw [paramodGlobalConductor, Nat.factorization_prod_apply (fun r hr ↦
          pow_ne_zero _ (hS r hr).ne_zero)]
        have hterm : ∀ r ∈ S, (r ^ b r).factorization p = if p = r then b r else 0 := by
          intro r hr
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, (hS r hr).factorization,
            Finsupp.single_apply]
          by_cases hpr : r = p
          · subst hpr; simp
          · simp [hpr, Ne.symm hpr]
        rw [Finset.sum_congr rfl hterm, ite_eq_left hp, Finset.sum_eq_single p]
        · simp
        · intro r _ hrp; simp [Ne.symm hrp]
        · intro hnot; exact absurd hp hnot
      rw [hfac p, hfb, ite_eq_left hp, ite_eq_left hp] at hf
      exact hf
    · intro hab
      exact Finset.prod_congr rfl fun p hp ↦ by rw [hab p hp]
  · intro S' hdisj
    exact Finset.prod_union hdisj
  · intro M hM
    rw [← Nat.factorization_le_iff_dvd hne hM]
    constructor
    · intro hle p hp
      have := hle p
      rwa [hfac p, ite_eq_left hp] at this
    · intro hle q
      rw [hfac q]
      split_ifs with hq
      · exact hle q hq
      · exact Nat.zero_le _
  · intro ε hε
    have hsq : paramodGlobalALSign S ε * paramodGlobalALSign S ε = 1 := by
      rw [paramodGlobalALSign, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp ↦ ?_
      rcases hε p hp with h1 | h1 <;> simp [h1]
    have hfac1 : (paramodGlobalALSign S ε - 1) * (paramodGlobalALSign S ε + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac1 with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)

end MinimalParamodularConductors

/-! ### 2. Local and Global Multiplicity One (Uniqueness of the Newvector up to Scalar) -/

section LocalAndGlobalMultiplicityOne

/-- Local multiplicity one at the minimal paramodular level $K(p^a)$: whenever
$\dim_K V^{K(p^a)} = 1$, there is a nonzero newvector $v_0 \in V^{K(p^a)}$, unique up to a
unique nonzero scalar $c \in K^\times$, which is automatically an eigenvector of every
$K$-linear endomorphism of $V^{K(p^a)}$ (in particular $u_a$ with sign $\varepsilon \in \{+1, -1\}$
under trivial central character, and every commuting Hecke operator). -/
theorem paramod_local_multiplicity_one {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (a : ℕ)
    (hdim : Module.finrank K (paramodFixedSubspace ρ a) = 1) :
    ∃ v₀ : paramodFixedSubspace ρ a, v₀ ≠ 0 ∧
      (∀ v : paramodFixedSubspace ρ a, v ≠ 0 → ∃! c : Kˣ, v = (c : K) • v₀) ∧
      (∀ T : paramodFixedSubspace ρ a →ₗ[K] paramodFixedSubspace ρ a,
        ∃! lam : K, ∀ v : paramodFixedSubspace ρ a, T v = lam • v) ∧
      (ParamodTrivialCentralChar ρ →
        ∃! ε : K, (ε = 1 ∨ ε = -1) ∧
          ∀ v : paramodFixedSubspace ρ a, paramodALOp ρ a v = ε • v) := by
  have hpos : 0 < Module.finrank K (paramodFixedSubspace ρ a) := by omega
  have hfin : Module.Finite K (paramodFixedSubspace ρ a) := Module.finite_of_finrank_pos hpos
  have hnt : Nontrivial (paramodFixedSubspace ρ a) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : paramodFixedSubspace ρ a)
  have hspan : Submodule.span K ({v₀} : Set (paramodFixedSubspace ρ a)) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv₀).trans hdim.symm)
  have hcoord : ∀ v : paramodFixedSubspace ρ a, ∃ c : K, v = c • v₀ := fun v ↦ by
    have hv : v ∈ Submodule.span K ({v₀} : Set (paramodFixedSubspace ρ a)) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨c, hc.symm⟩
  have huniq : ∀ {c₁ c₂ : K}, c₁ • v₀ = c₂ • v₀ → c₁ = c₂ := fun {c₁ c₂} h ↦ by
    have hsub : (c₁ - c₂) • v₀ = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
  refine ⟨v₀, hv₀, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨c, rfl⟩ := hcoord v
    have hc : c ≠ 0 := fun hz ↦ hv (by simp [hz])
    refine ⟨Units.mk0 c hc, rfl, fun d hd ↦ ?_⟩
    exact Units.ext (huniq hd.symm)
  · intro T
    obtain ⟨lam, hlam⟩ := hcoord (T v₀)
    refine ⟨lam, fun w ↦ ?_, fun mu hmu ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := hcoord w
      rw [map_smul, hlam, smul_comm]
    · exact huniq ((hmu v₀).symm.trans hlam)
  · intro hcc
    obtain ⟨ε, hpm, hall⟩ := (paramod_alOp_newform_sign_and_splitting ρ hcc).1 a hdim
    exact ⟨ε, ⟨hpm, hall⟩, fun mu ⟨_, hmu⟩ ↦ huniq ((hmu v₀).symm.trans (hall v₀))⟩

/-- Global generic paramodular fixed-vector dimension at level $M$ for a global generic
representation with finite ramified prime set $S$ and local conductors $a : \mathbb{N} \to
\mathbb{N}$: equals $\prod_{p \in S \cup \mathrm{primeFactors}(M)}
\mathrm{paramodGenericDim}(a_p, v_p(M))$ for $M \ne 0$, and $0$ for $M = 0$. -/
@[expose]
def paramodGlobalGenericDim (S : Finset ℕ) (a : ℕ → ℕ) (M : ℕ) : ℕ :=
  if M = 0 then 0
  else ∏ p ∈ S ∪ M.primeFactors,
    paramodGenericDim (if p ∈ S then a p else 0) (M.factorization p)

/-- Global paramodular dimension at level $0$ vanishes. -/
@[simp] theorem paramodGlobalGenericDim_zero (S : Finset ℕ) (a : ℕ → ℕ) :
    paramodGlobalGenericDim S a 0 = 0 := by simp [paramodGlobalGenericDim]

/-- Global multiplicity one on finite tensor products and exact global paramodular dimension
formula:
(i) the tensor product of $1$-dimensional local newform lines $W_1 \otimes_K W_2$ has
$\dim_K (W_1 \otimes_K W_2) = 1$, giving a unique global newvector up to unique $c \in K^\times$;
(ii) at the minimal global conductor $M = N_\pi$, `paramodGlobalGenericDim S a N_\pi = 1`;
(iii) whenever $N_\pi \nmid M$, `paramodGlobalGenericDim S a M = 0`;
(iv) whenever $N_\pi \mid M$ ($M \ne 0$), `paramodGlobalGenericDim S a M` equals the exact
positive product $\prod_{p \in S \cup \mathrm{primeFactors}(M)} \lfloor (v_p(M) - a_p + 2)^2 / 4
\rfloor$. -/
theorem paramod_global_newvector_uniqueness_and_dim {K : Type*} [Field K] :
    (∀ {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂],
      Module.finrank K W₁ = 1 → Module.finrank K W₂ = 1 →
        Module.finrank K (W₁ ⊗[K] W₂) = 1 ∧
          ∃ w₀ : W₁ ⊗[K] W₂, w₀ ≠ 0 ∧ ∀ w : W₁ ⊗[K] W₂, w ≠ 0 → ∃! c : Kˣ, w = (c : K) • w₀) ∧
    (∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ (a : ℕ → ℕ),
      paramodGlobalGenericDim S a (paramodGlobalConductor S a) = 1 ∧
      (∀ M : ℕ, ¬ (paramodGlobalConductor S a ∣ M) → paramodGlobalGenericDim S a M = 0) ∧
      (∀ M : ℕ, M ≠ 0 → paramodGlobalConductor S a ∣ M →
        paramodGlobalGenericDim S a M =
          ∏ p ∈ S ∪ M.primeFactors,
            ((M.factorization p - (if p ∈ S then a p else 0) + 2) ^ 2) / 4 ∧
          0 < paramodGlobalGenericDim S a M)) := by
  refine ⟨?_, ?_⟩
  · intro W₁ W₂ _ _ _ _ h1 h2
    have hdim : Module.finrank K (W₁ ⊗[K] W₂) = 1 := by
      rw [Module.finrank_tensorProduct, h1, h2, mul_one]
    have hpos : 0 < Module.finrank K (W₁ ⊗[K] W₂) := by omega
    have hfin : Module.Finite K (W₁ ⊗[K] W₂) := Module.finite_of_finrank_pos hpos
    have hnt : Nontrivial (W₁ ⊗[K] W₂) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W₁ ⊗[K] W₂)
    have hspan : Submodule.span K ({w₀} : Set (W₁ ⊗[K] W₂)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hw₀).trans hdim.symm)
    refine ⟨hdim, w₀, hw₀, fun w hw ↦ ?_⟩
    have hmem : w ∈ Submodule.span K ({w₀} : Set (W₁ ⊗[K] W₂)) := by rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have hcne : c ≠ 0 := fun hz ↦ hw (by rw [← hc, hz, zero_smul])
    refine ⟨Units.mk0 c hcne, hc.symm, fun d hd ↦ Units.ext ?_⟩
    have hsub : ((d : K) - c) • w₀ = 0 := by rw [sub_smul, ← hd, hc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw₀)
  · intro S hS a
    have hspec := paramod_globalConductor_factorization_and_sign S hS a
    refine ⟨?_, ?_, ?_⟩
    · rw [paramodGlobalGenericDim, ite_eq_right hspec.1]
      refine Finset.prod_eq_one fun p _ ↦ ?_
      rw [hspec.2.1 p]
      exact paramodGenericDim_self _
    · intro M hndvd
      by_cases hM : M = 0
      · subst hM; simp
      · rw [paramodGlobalGenericDim, ite_eq_right hM]
        have hnot : ¬ ∀ p ∈ S, a p ≤ M.factorization p := by
          rwa [← hspec.2.2.2.2.1 M hM]
        push Not at hnot
        obtain ⟨p, hpS, hlt⟩ := hnot
        refine Finset.prod_eq_zero (Finset.mem_union_left _ hpS) ?_
        rw [ite_eq_left hpS]
        exact paramodGenericDim_of_lt hlt
    · intro M hM hdvd
      have hle : ∀ p ∈ S, a p ≤ M.factorization p := (hspec.2.2.2.2.1 M hM).mp hdvd
      rw [paramodGlobalGenericDim, ite_eq_right hM]
      have hterm : ∀ p ∈ S ∪ M.primeFactors,
          paramodGenericDim (if p ∈ S then a p else 0) (M.factorization p) =
            ((M.factorization p - (if p ∈ S then a p else 0) + 2) ^ 2) / 4 := by
        intro p _
        by_cases hp : p ∈ S
        · have hnot : ¬ M.factorization p < a p := not_lt.mpr (hle p hp)
          rw [ite_eq_left hp]
          exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot
        · rw [ite_eq_right hp]
          exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt_zero _)
      have heq := Finset.prod_congr rfl hterm
      refine ⟨heq, ?_⟩
      rw [heq]
      refine Finset.prod_pos fun p _ ↦ ?_
      set d := M.factorization p - (if p ∈ S then a p else 0)
      have h4 : 4 ≤ (d + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ d + 2) 2
      exact Nat.div_pos h4 (by norm_num)

end LocalAndGlobalMultiplicityOne

/-! ### 3. Oldspace Decomposition via $\theta, \theta', \eta$ and Exact Generating Series -/

section OldspaceAndGeneratingSeries

/-- Iterated level-2 raising operator $\eta^k : V(n) \to V(n + 2 k)$ on $K(p^n)$-fixed vectors. -/
@[expose]
noncomputable def paramodEtaPowOp {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (n : ℕ) :
    ∀ k : ℕ, paramodFixedSubspace ρ n →ₗ[K] paramodFixedSubspace ρ (n + 2 * k)
  | 0 => LinearMap.id
  | k + 1 => (paramodEtaOp ρ (n + 2 * k)).comp (paramodEtaPowOp ρ n k)

/-- Injectivity and exact Atkin--Lehner intertwining for iterated $\eta^k$, together with
Atkin--Lehner exchange of the level-1 raising operators $\theta$ and $\theta'$. -/
theorem paramod_etaPow_intertwines_al {p : ℕ} [Fact p.Prime] {K : Type*} {V : Type*}
    [Field K] [AddCommGroup V] [Module K V]
    (ρ : ParamodGSp4 ℚ_[p] →* (V →ₗ[K] V)) (hcc : ParamodTrivialCentralChar ρ) (n : ℕ) :
    (∀ k : ℕ, Function.Injective (paramodEtaPowOp ρ n k)) ∧
      (∀ k : ℕ,
        (paramodALOp ρ (n + 2 * k)).comp (paramodEtaPowOp ρ n k) =
          (paramodEtaPowOp ρ n k).comp (paramodALOp ρ n)) ∧
      (∀ (v : paramodFixedSubspace ρ n) (ε : K),
        paramodALOp ρ n v = ε • v →
          paramodALOp ρ (n + 1) (paramodThetaOp ρ n v) = ε • paramodThetaPrimeOp ρ n v ∧
          paramodALOp ρ (n + 1) (paramodThetaPrimeOp ρ n v) = ε • paramodThetaOp ρ n v ∧
          ∀ k : ℕ, paramodALOp ρ (n + 2 * k) (paramodEtaPowOp ρ n k v) =
            ε • paramodEtaPowOp ρ n k v) := by
  have hinj : ∀ k : ℕ, Function.Injective (paramodEtaPowOp ρ n k) := by
    intro k; induction k with
    | zero => exact Function.injective_id
    | succ k ih =>
      intro x y hxy
      exact ih (paramod_etaOp_injective ρ (n + 2 * k) hxy)
  have hinter : ∀ k : ℕ,
      (paramodALOp ρ (n + 2 * k)).comp (paramodEtaPowOp ρ n k) =
        (paramodEtaPowOp ρ n k).comp (paramodALOp ρ n) := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      apply LinearMap.ext; intro x
      have h1 := LinearMap.congr_fun
        (paramod_alOp_intertwines_level_raising ρ hcc (n + 2 * k)).2.2.2.1
        (paramodEtaPowOp ρ n k x)
      have h2 := congrArg (paramodEtaOp ρ (n + 2 * k)) (LinearMap.congr_fun ih x)
      exact h1.trans h2
  refine ⟨hinj, hinter, fun v ε hv ↦ ?_⟩
  have h1 := LinearMap.congr_fun (paramod_alOp_intertwines_level_raising ρ hcc n).2.2.2.2.2 v
  have h2 := LinearMap.congr_fun (paramod_alOp_intertwines_level_raising ρ hcc n).2.2.2.2.1 v
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · simpa [hv, map_smul] using h1
  · simpa [hv, map_smul] using h2
  · have hk := LinearMap.congr_fun (hinter k) v
    simpa [hv, map_smul] using hk

/-- Formal generating series $\sum_{n \ge 0} (\lfloor n/2 \rfloor + 1) T^n \in \mathbb{Z}[[T]]$
of the $2$-generator Siegel / Saito--Kurokawa oldspace (and generic first differences). -/
@[expose]
def paramodSiegelSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ ((n / 2 + 1 : ℕ) : ℤ)

/-- Coefficient formula for `paramodSiegelSeries`. -/
@[simp] theorem paramodSiegelSeries_coeff (n : ℕ) :
    PowerSeries.coeff n paramodSiegelSeries = ((n / 2 + 1 : ℕ) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Formal generating series $\sum_{n \ge 0} \lfloor (n + 2)^2 / 4 \rfloor T^n \in \mathbb{Z}[[T]]$
of the $3$-generator ($\theta, \theta', \eta$) Roberts--Schmidt generic oldspace. -/
@[expose]
def paramodGenericSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ ((((n + 2) ^ 2) / 4 : ℕ) : ℤ)

/-- Coefficient formula for `paramodGenericSeries`. -/
@[simp] theorem paramodGenericSeries_coeff (n : ℕ) :
    PowerSeries.coeff n paramodGenericSeries = ((((n + 2) ^ 2) / 4 : ℕ) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Formal generating series $\sum_{k \ge 0} (k + 1) T^{2k} \in \mathbb{Z}[[T]]$ of the
normalized Atkin--Lehner trace $\varepsilon_\pi^{-1} \mathrm{Tr}(u_{a + n} \mid V(a + n))$ on a
generic oldspace. -/
@[expose]
def paramodALTraceSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ if n % 2 = 0 then ((n / 2 + 1 : ℕ) : ℤ) else 0

/-- Coefficient formula for `paramodALTraceSeries`. -/
@[simp] theorem paramodALTraceSeries_coeff (n : ℕ) :
    PowerSeries.coeff n paramodALTraceSeries = if n % 2 = 0 then ((n / 2 + 1 : ℕ) : ℤ) else 0 :=
  PowerSeries.coeff_mk n _

/-- Formal generating series $\sum_{n \ge 0} (n + 1) T^n \in \mathbb{Z}[[T]]$ of the Klingen
oldspace. -/
@[expose]
def paramodKlingenSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ ((n + 1 : ℕ) : ℤ)

/-- Coefficient formula for `paramodKlingenSeries`. -/
@[simp] theorem paramodKlingenSeries_coeff (n : ℕ) :
    PowerSeries.coeff n paramodKlingenSeries = ((n + 1 : ℕ) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Formal paramodular Hilbert--Poincaré series $\sum_{n \ge 0} \dim \pi^{K(p^n)} T^n \in
\mathbb{Z}[[T]]$ for each of the $17$ Iwahori-spherical irreducible constituents. -/
@[expose]
def paramodIwahoriSeries (t : ParamodIwahoriType) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (paramodIwahoriDim t n : ℤ)

/-- Coefficient formula for `paramodIwahoriSeries`. -/
@[simp] theorem paramodIwahoriSeries_coeff (t : ParamodIwahoriType) (n : ℕ) :
    PowerSeries.coeff n (paramodIwahoriSeries t) = (paramodIwahoriDim t n : ℤ) :=
  PowerSeries.coeff_mk n _

private lemma ps_coeff_one_sub_X_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X) * f) =
      PowerSeries.coeff n f - if 1 ≤ n then PowerSeries.coeff (n - 1) f else 0 := by
  have h : (1 - PowerSeries.X) * f = f - (PowerSeries.X ^ 1) * f := by ring
  rw [h, map_sub, PowerSeries.coeff_X_pow_mul']

private lemma ps_coeff_one_sub_X2_mul (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ 2) * f) =
      PowerSeries.coeff n f - if 2 ≤ n then PowerSeries.coeff (n - 2) f else 0 := by
  have h : (1 - PowerSeries.X ^ 2) * f = f - (PowerSeries.X ^ 2) * f := by ring
  rw [h, map_sub, PowerSeries.coeff_X_pow_mul']

/-- Exact formal power series identities in $\mathbb{Z}[[T]]$ (`PowerSeries ℤ`):
(i) $2$-generator Siegel / Saito--Kurokawa and generic first-difference series:
$(1 - T)(1 - T^2) \cdot \sum_{n \ge 0} (\lfloor n/2 \rfloor + 1) T^n = 1$;
(ii) exact difference link $(1 - T) \cdot \sum_{n \ge 0} \lfloor (n + 2)^2 / 4 \rfloor T^n =
\sum_{n \ge 0} (\lfloor n/2 \rfloor + 1) T^n$;
(iii) $3$-generator ($\theta, \theta', \eta$) Roberts--Schmidt generic series:
$(1 - T)^2 (1 - T^2) \cdot \sum_{n \ge 0} \lfloor (n + 2)^2 / 4 \rfloor T^n = 1$;
(iv) Atkin--Lehner trace series: $(1 - T^2)^2 \cdot \sum_{k \ge 0} (k + 1) T^{2k} = 1$;
(v) Klingen series: $(1 - T)^2 \cdot \sum_{n \ge 0} (n + 1) T^n = 1$. -/
theorem paramod_generating_series_exact :
    ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) * paramodSiegelSeries = 1 ∧
      (1 - PowerSeries.X) * paramodGenericSeries = paramodSiegelSeries ∧
      ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) * paramodGenericSeries = 1 ∧
      ((1 - PowerSeries.X ^ 2) ^ 2) * paramodALTraceSeries = 1 ∧
      ((1 - PowerSeries.X) ^ 2) * paramodKlingenSeries = 1 := by
  have h1 : ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) * paramodSiegelSeries = 1 := by
    have hstep : (1 - PowerSeries.X ^ 2) * paramodSiegelSeries =
        PowerSeries.mk fun _ ↦ (1 : ℤ) := by
      apply PowerSeries.ext; intro n
      rw [ps_coeff_one_sub_X2_mul, paramodSiegelSeries_coeff, PowerSeries.coeff_mk]
      split_ifs with h2
      · rw [paramodSiegelSeries_coeff]; omega
      · omega
    rw [mul_assoc, hstep]
    apply PowerSeries.ext; intro n
    rw [ps_coeff_one_sub_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h1' h0
    · omega
    · rw [PowerSeries.coeff_mk]; omega
    · omega
    · omega
  have h2 : (1 - PowerSeries.X) * paramodGenericSeries = paramodSiegelSeries := by
    apply PowerSeries.ext; intro n
    rw [ps_coeff_one_sub_X_mul, paramodGenericSeries_coeff, paramodSiegelSeries_coeff]
    cases n with
    | zero => simp
    | succ m =>
      have hge : 1 ≤ m + 1 := by omega
      rw [ite_eq_left hge, Nat.add_sub_cancel, paramodGenericSeries_coeff]
      have hpar : (m + 1 + 2) ^ 2 / 4 = (m + 2) ^ 2 / 4 + ((m + 1) / 2 + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hL : (k + k + 1 + 2) ^ 2 = 4 * (k * k + 3 * k + 2) + 1 := by ring
          have hR : (k + k + 2) ^ 2 = 4 * (k * k + 2 * k + 1) := by ring
          rw [hL, hR]; omega
        · have hL : (2 * k + 1 + 1 + 2) ^ 2 = 4 * (k * k + 4 * k + 4) := by ring
          have hR : (2 * k + 1 + 2) ^ 2 = 4 * (k * k + 3 * k + 2) + 1 := by ring
          rw [hL, hR]; omega
      omega
  have h3 : ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) * paramodGenericSeries = 1 := by
    calc ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) * paramodGenericSeries
        = ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) *
            ((1 - PowerSeries.X) * paramodGenericSeries) := by ring
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) * paramodSiegelSeries := by rw [h2]
      _ = 1 := h1
  have h4 : ((1 - PowerSeries.X ^ 2) ^ 2) * paramodALTraceSeries = 1 := by
    have hstep : (1 - PowerSeries.X ^ 2) * paramodALTraceSeries =
        PowerSeries.mk fun n ↦ if n % 2 = 0 then (1 : ℤ) else 0 := by
      apply PowerSeries.ext; intro n
      rw [ps_coeff_one_sub_X2_mul, paramodALTraceSeries_coeff, PowerSeries.coeff_mk]
      by_cases hm : 2 ≤ n
      · rw [ite_eq_left hm, paramodALTraceSeries_coeff]
        by_cases h2' : n % 2 = 0
        · rw [ite_eq_left h2', ite_eq_left (by omega : (n - 2) % 2 = 0)]; omega
        · rw [ite_eq_right h2', ite_eq_right (by omega : ¬ (n - 2) % 2 = 0)]; omega
      · rw [ite_eq_right hm]
        by_cases h2' : n % 2 = 0
        · rw [ite_eq_left h2']; omega
        · rw [ite_eq_right h2']; omega
    rw [pow_two, mul_assoc, hstep]
    apply PowerSeries.ext; intro n
    rw [ps_coeff_one_sub_X2_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hm : 2 ≤ n
    · rw [ite_eq_left hm, PowerSeries.coeff_mk, ite_eq_right (by omega : n ≠ 0)]
      by_cases h2' : n % 2 = 0
      · rw [ite_eq_left h2', ite_eq_left (by omega : (n - 2) % 2 = 0)]; omega
      · rw [ite_eq_right h2', ite_eq_right (by omega : ¬ (n - 2) % 2 = 0)]; omega
    · rw [ite_eq_right hm]
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [ite_eq_right h0, ite_eq_right (by omega : ¬ n % 2 = 0)]; omega
  have h5 : ((1 - PowerSeries.X) ^ 2) * paramodKlingenSeries = 1 := by
    have hstep : (1 - PowerSeries.X) * paramodKlingenSeries = PowerSeries.mk fun _ ↦ (1 : ℤ) := by
      apply PowerSeries.ext; intro n
      rw [ps_coeff_one_sub_X_mul, paramodKlingenSeries_coeff, PowerSeries.coeff_mk]
      split_ifs with h1'
      · rw [paramodKlingenSeries_coeff]; omega
      · omega
    rw [pow_two, mul_assoc, hstep]
    apply PowerSeries.ext; intro n
    rw [ps_coeff_one_sub_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    split_ifs with h1' h0
    · omega
    · rw [PowerSeries.coeff_mk]; omega
    · omega
    · omega
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact formal power series identities for all $17$ Iwahori-spherical constituents in
$\mathbb{Z}[[T]]$: shifted generic series $X^a \cdot \mathrm{paramodGenericSeries}$ for all six
generic types (I, IIa, IIIa, IVa, Va, VIa) and all five Grothendieck-group series decompositions
(Groups II--VI). -/
theorem paramod_iwahori_series_identities :
    (paramodIwahoriSeries .typeI = paramodGenericSeries ∧
      paramodIwahoriSeries .typeIIa = PowerSeries.X ^ 1 * paramodGenericSeries ∧
      paramodIwahoriSeries .typeIIIa = PowerSeries.X ^ 2 * paramodGenericSeries ∧
      paramodIwahoriSeries .typeIVa = PowerSeries.X ^ 3 * paramodGenericSeries ∧
      paramodIwahoriSeries .typeVa = PowerSeries.X ^ 2 * paramodGenericSeries ∧
      paramodIwahoriSeries .typeVIa = PowerSeries.X ^ 2 * paramodGenericSeries) ∧
    (paramodIwahoriSeries .typeI =
      paramodIwahoriSeries .typeIIa + paramodIwahoriSeries .typeIIb) ∧
    (paramodIwahoriSeries .typeI =
      paramodIwahoriSeries .typeIIIa + paramodIwahoriSeries .typeIIIb) ∧
    (paramodIwahoriSeries .typeI =
      paramodIwahoriSeries .typeIVa + paramodIwahoriSeries .typeIVb +
        paramodIwahoriSeries .typeIVc + paramodIwahoriSeries .typeIVd) ∧
    (paramodIwahoriSeries .typeI =
      paramodIwahoriSeries .typeVa + paramodIwahoriSeries .typeVb +
        paramodIwahoriSeries .typeVc + paramodIwahoriSeries .typeVd) ∧
    (paramodIwahoriSeries .typeI =
      paramodIwahoriSeries .typeVIa + paramodIwahoriSeries .typeVIb +
        paramodIwahoriSeries .typeVIc + paramodIwahoriSeries .typeVId) := by
  have hshift : ∀ (t : ParamodIwahoriType) (a : ℕ),
      (∀ n : ℕ, paramodIwahoriDim t n = paramodGenericDim a n) →
        paramodIwahoriSeries t = PowerSeries.X ^ a * paramodGenericSeries := fun t a hdim ↦ by
    apply PowerSeries.ext; intro n
    rw [paramodIwahoriSeries_coeff, hdim n, PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · have hnot : ¬ n < a := not_lt.mpr hle
      rw [paramodGenericSeries_coeff]
      exact congrArg Nat.cast (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hnot)
    · have hlt : n < a := lt_of_not_ge hle
      simp [paramodGenericDim_of_lt hlt]
  have hdim : ∀ (t : ParamodIwahoriType) (a : ℕ), paramodIwahoriIsGeneric t = true →
      paramodIwahoriConductor t = some a → ∀ n : ℕ, paramodIwahoriDim t n = paramodGenericDim a n :=
    fun t a hg hc n ↦ by
      obtain ⟨a', ha', hdn, _⟩ := (paramod_iwahori_generic_and_grothendieck_additivity n).1 t hg
      cases hc.symm.trans ha'
      exact hdn
  refine ⟨⟨by simpa using hshift .typeI 0 (hdim .typeI 0 rfl rfl),
      hshift .typeIIa 1 (hdim .typeIIa 1 rfl rfl),
      hshift .typeIIIa 2 (hdim .typeIIIa 2 rfl rfl),
      hshift .typeIVa 3 (hdim .typeIVa 3 rfl rfl),
      hshift .typeVa 2 (hdim .typeVa 2 rfl rfl),
      hshift .typeVIa 2 (hdim .typeVIa 2 rfl rfl)⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply PowerSeries.ext; intro n
    simp only [map_add, paramodIwahoriSeries_coeff]
    have hadd := paramod_iwahori_generic_and_grothendieck_additivity n
    exact_mod_cast (by
      first | exact hadd.2.1 | exact hadd.2.2.1 | exact hadd.2.2.2.1 |
        exact hadd.2.2.2.2.1 | exact hadd.2.2.2.2.2)

/-- Exact local newform-dimension Möbius inversion in $\mathbb{Z}[[T]]$:
(i) for generic oldspace multiplicities $D(T) = \nu(T) \cdot \mathrm{paramodGenericSeries}$,
we recover $\nu(T) = (1 - T)^2 (1 - T^2) D(T)$, yielding the closed-form recurrence
$\nu(n) = d(n) - 2 d(n - 1) + 2 d(n - 3) - d(n - 4)$ for $n \ge 4$;
(ii) for $2$-generator Siegel oldspace multiplicities
$D_S(T) = \nu_S(T) \cdot \mathrm{paramodSiegelSeries}$, we recover
$\nu_S(T) = (1 - T)(1 - T^2) D_S(T)$, yielding
$\nu_S(n) = d_S(n) - d_S(n - 1) - d_S(n - 2) + d_S(n - 3)$ for $n \ge 3$. -/
theorem paramod_newform_dimension_inversion (d ν : ℕ → ℤ) :
    (PowerSeries.mk d = PowerSeries.mk ν * paramodGenericSeries ↔
      PowerSeries.mk ν = ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) * PowerSeries.mk d) ∧
    (PowerSeries.mk d = PowerSeries.mk ν * paramodGenericSeries →
      ∀ n : ℕ, 4 ≤ n → ν n = d n - 2 * d (n - 1) + 2 * d (n - 3) - d (n - 4)) ∧
    (PowerSeries.mk d = PowerSeries.mk ν * paramodSiegelSeries ↔
      PowerSeries.mk ν = ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) * PowerSeries.mk d) ∧
    (PowerSeries.mk d = PowerSeries.mk ν * paramodSiegelSeries →
      ∀ n : ℕ, 3 ≤ n → ν n = d n - d (n - 1) - d (n - 2) + d (n - 3)) := by
  have hgen := paramod_generating_series_exact.2.2.1
  have hsieg := paramod_generating_series_exact.1
  have heq_gen : PowerSeries.mk d = PowerSeries.mk ν * paramodGenericSeries ↔
      PowerSeries.mk ν = ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) * PowerSeries.mk d :=
    ⟨fun h ↦ by
        rw [h, ← mul_assoc, mul_comm ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)),
          mul_assoc, hgen, mul_one],
      fun h ↦ by
        rw [h, mul_comm _ (PowerSeries.mk d), mul_assoc, hgen, mul_one]⟩
  have heq_sieg : PowerSeries.mk d = PowerSeries.mk ν * paramodSiegelSeries ↔
      PowerSeries.mk ν = ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) * PowerSeries.mk d :=
    ⟨fun h ↦ by
        rw [h, ← mul_assoc, mul_comm ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)),
          mul_assoc, hsieg, mul_one],
      fun h ↦ by
        rw [h, mul_comm _ (PowerSeries.mk d), mul_assoc, hsieg, mul_one]⟩
  refine ⟨heq_gen, ?_, heq_sieg, ?_⟩
  · intro h n hn
    have hinv := heq_gen.mp h
    have hexp : ((1 - PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 2)) * PowerSeries.mk d =
        PowerSeries.mk d - 2 * (PowerSeries.X ^ 1 * PowerSeries.mk d) +
          2 * (PowerSeries.X ^ 3 * PowerSeries.mk d) - PowerSeries.X ^ 4 * PowerSeries.mk d := by
      ring
    have hc := congrArg (PowerSeries.coeff n) hinv
    rw [PowerSeries.coeff_mk, hexp, map_sub, map_add, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul'] at hc
    have h1 : 1 ≤ n := by omega
    have h3 : 3 ≤ n := by omega
    simpa [h1, h3, hn] using hc
  · intro h n hn
    have hinv := heq_sieg.mp h
    have hexp : ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2)) * PowerSeries.mk d =
        PowerSeries.mk d - PowerSeries.X ^ 1 * PowerSeries.mk d -
          PowerSeries.X ^ 2 * PowerSeries.mk d + PowerSeries.X ^ 3 * PowerSeries.mk d := by
      ring
    have hc := congrArg (PowerSeries.coeff n) hinv
    rw [PowerSeries.coeff_mk, hexp, map_add, map_sub, map_sub, PowerSeries.coeff_mk,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul'] at hc
    have h1 : 1 ≤ n := by omega
    have h2 : 2 ≤ n := by omega
    simpa [h1, h2, hn] using hc

end OldspaceAndGeneratingSeries

/-! ### 4. Global Paramodular Hecke Eigenform Decomposition -/

section GlobalHeckeEigenformDecomposition

/-- Simultaneous Hecke eigenspace $V(\lambda) = \bigcap_{i \in \iota} \ker(T_i - \lambda_i I)$
attached to a family of Hecke operators `T : ι → V →ₗ[K] V` and eigenvalue character
`lam : ι → K`. -/
@[expose]
def paramodJointEigenspace {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → V →ₗ[K] V) (lam : ι → K) : Submodule K V :=
  ⨅ i : ι, LinearMap.ker (T i - lam i • LinearMap.id)

/-- Membership in `paramodJointEigenspace T lam` is simultaneous eigenvector equality
$T_i v = \lambda_i v$ for all $i \in \iota$. -/
@[simp] theorem mem_paramodJointEigenspace {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (T : ι → V →ₗ[K] V) (lam : ι → K) (v : V) :
    v ∈ paramodJointEigenspace T lam ↔ ∀ i : ι, T i v = lam i • v := by
  simp [paramodJointEigenspace, Submodule.mem_iInf, sub_eq_zero]

private lemma jointEigenspace_disjoint_biSup {K V ι α : Type*} [Field K] [AddCommGroup V]
    [Module K V] (T : ι → V →ₗ[K] V) (χ : α → ι → K)
    (hinj : Function.Injective χ) (s : Finset α) :
    ∀ a : α, a ∉ s →
      Disjoint (paramodJointEigenspace T (χ a))
        (⨆ b ∈ s, paramodJointEigenspace T (χ b)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro a _; simp
  | @insert b s hbs ih =>
    intro a ha
    have hab : a ≠ b := fun h ↦ ha (h ▸ Finset.mem_insert_self b s)
    have has : a ∉ s := fun h ↦ ha (Finset.mem_insert_of_mem h)
    have hne_fn : χ a ≠ χ b := fun h ↦ hab (hinj h)
    have hex : ∃ i₀ : ι, χ a i₀ ≠ χ b i₀ := by
      by_contra hall; push Not at hall; exact hne_fn (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    rw [Finset.iSup_insert, Submodule.disjoint_def]
    intro v hva hvs
    rw [Submodule.mem_sup] at hvs
    obtain ⟨vb, hvb, vs, hvs', rfl⟩ := hvs
    have hT_v : T i₀ (vb + vs) = χ a i₀ • (vb + vs) := (mem_paramodJointEigenspace T _ _).mp hva i₀
    have hT_vb : T i₀ vb = χ b i₀ • vb := (mem_paramodJointEigenspace T _ _).mp hvb i₀
    have hcomb : (χ a i₀ - χ b i₀) • vb + (χ a i₀ • vs - T i₀ vs) = 0 := by
      have h1 : T i₀ vb + T i₀ vs = χ a i₀ • vb + χ a i₀ • vs := by
        simpa [map_add, smul_add] using hT_v
      rw [hT_vb] at h1
      calc (χ a i₀ - χ b i₀) • vb + (χ a i₀ • vs - T i₀ vs)
          = (χ a i₀ • vb + χ a i₀ • vs) - (χ b i₀ • vb + T i₀ vs) := by
            rw [sub_smul]; abel
        _ = 0 := by rw [← h1, sub_self]
    have hvs_mem : χ a i₀ • vs - T i₀ vs ∈ ⨆ c ∈ s, paramodJointEigenspace T (χ c) := by
      have hstab : ∀ W ∈ ({ paramodJointEigenspace T (χ c) | c ∈ s } : Set (Submodule K V)),
          Submodule.map (T i₀) W ≤ W := by
        rintro _ ⟨c, _, rfl⟩ _ ⟨x, hx, rfl⟩
        rw [(mem_paramodJointEigenspace T (χ c) x).mp hx i₀]
        exact Submodule.smul_mem _ _ hx
      have hT_vs : T i₀ vs ∈ ⨆ c ∈ s, paramodJointEigenspace T (χ c) := by
        have hmap : Submodule.map (T i₀) (⨆ c ∈ s, paramodJointEigenspace T (χ c)) ≤
            ⨆ c ∈ s, paramodJointEigenspace T (χ c) := by
          rw [Submodule.map_iSup]
          refine iSup_le fun c ↦ ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun hc ↦ ?_
          exact (hstab _ ⟨c, hc, rfl⟩).trans (le_biSup (fun d ↦ paramodJointEigenspace T (χ d)) hc)
        exact hmap ⟨vs, hvs', rfl⟩
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hvs') hT_vs
    have hvb_in_s : vb ∈ ⨆ c ∈ s, paramodJointEigenspace T (χ c) := by
      have hdiff_ne : χ a i₀ - χ b i₀ ≠ 0 := sub_ne_zero.mpr hi₀
      have heq_vb : (χ a i₀ - χ b i₀) • vb = -(χ a i₀ • vs - T i₀ vs) :=
        eq_neg_of_add_eq_zero_left hcomb
      have hmem1 : (χ a i₀ - χ b i₀) • vb ∈ ⨆ c ∈ s, paramodJointEigenspace T (χ c) := by
        rw [heq_vb]; exact Submodule.neg_mem _ hvs_mem
      have := Submodule.smul_mem _ (χ a i₀ - χ b i₀)⁻¹ hmem1
      rwa [smul_smul, inv_mul_cancel₀ hdiff_ne, one_smul] at this
    have hvb0 : vb = 0 := Submodule.disjoint_def.mp (ih b hbs) vb hvb hvb_in_s
    subst hvb0
    rw [zero_add] at hva ⊢
    exact Submodule.disjoint_def.mp (ih a has) vs hva hvs'

private lemma finrank_sup_of_disjoint {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (p q : Submodule K V) (hd : Disjoint p q) :
    Module.finrank K (p ⊔ q : Submodule K V) = Module.finrank K p + Module.finrank K q := by
  let f : (p × q) →ₗ[K] (p ⊔ q : Submodule K V) :=
    { toFun := fun xy ↦ ⟨xy.1.1 + xy.2.1, Submodule.add_mem_sup xy.1.2 xy.2.2⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun c a ↦ Subtype.ext (by simp [smul_add]) }
  have hinj : Function.Injective f := by
    rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ h
    have hval : x₁ + y₁ = x₂ + y₂ := congrArg Subtype.val h
    have hsub : x₁ - x₂ = y₂ - y₁ := by
      calc x₁ - x₂ = (x₁ + y₁) - (x₂ + y₁) := by abel
        _ = (x₂ + y₂) - (x₂ + y₁) := by rw [hval]
        _ = y₂ - y₁ := by abel
    have hpx : x₁ - x₂ ∈ p := Submodule.sub_mem _ hx₁ hx₂
    have hqx : x₁ - x₂ ∈ q := hsub ▸ Submodule.sub_mem _ hy₂ hy₁
    have hz : x₁ - x₂ = 0 := Submodule.disjoint_def.mp hd _ hpx hqx
    have hx : x₁ = x₂ := sub_eq_zero.mp hz
    have hy : y₁ = y₂ := (sub_eq_zero.mp (hsub.symm.trans hz)).symm
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
  have hsurj : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.symm.trans Module.finrank_prod

/-- Global paramodular Hecke eigenform decomposition over any field $K$:
(i) simultaneous Hecke eigenspaces for any family of distinct character profiles are linearly
independent (`iSupIndep`);
(ii) on any finite-dimensional space spanned by finitely many distinct Hecke eigenspaces, the
dimension equals the exact sum of the eigenspace dimensions;
(iii) whenever $2 \ne 0$ in $K$ and an involution $W$ commutes with every Hecke operator $T_i$,
each simultaneous Hecke eigenspace $V(\lambda)$ decomposes as the direct sum
$V(\lambda) = V(\lambda)_+ \oplus V(\lambda)_-$. -/
theorem paramod_hecke_eigenform_decomposition {K V ι α : Type*} [Field K] [AddCommGroup V]
    [Module K V] [DecidableEq α] (T : ι → V →ₗ[K] V) (χ : α → ι → K)
    (hinj : Function.Injective χ) :
    (∀ s : Finset α, ∀ a ∈ s,
      Disjoint (paramodJointEigenspace T (χ a))
        (⨆ b ∈ s.erase a, paramodJointEigenspace T (χ b))) ∧
    (∀ [Module.Finite K V] (s : Finset α),
      (⨆ a ∈ s, paramodJointEigenspace T (χ a)) = ⊤ →
        Module.finrank K V = ∑ a ∈ s, Module.finrank K (paramodJointEigenspace T (χ a))) ∧
    (∀ (W : V →ₗ[K] V), W.comp W = LinearMap.id →
      (∀ i : ι, W.comp (T i) = (T i).comp W) → (2 : K) ≠ 0 →
      ∀ lam : ι → K,
        (paramodJointEigenspace T lam ⊓ LinearMap.ker (W - LinearMap.id)) ⊔
          (paramodJointEigenspace T lam ⊓ LinearMap.ker (W + LinearMap.id)) =
            paramodJointEigenspace T lam ∧
        Disjoint (paramodJointEigenspace T lam ⊓ LinearMap.ker (W - LinearMap.id))
          (paramodJointEigenspace T lam ⊓ LinearMap.ker (W + LinearMap.id))) := by
  refine ⟨fun s a _ ↦ jointEigenspace_disjoint_biSup T χ hinj (s.erase a) a
    (Finset.notMem_erase a s), ?_, ?_⟩
  · intro _ s hspan
    have hsum : ∀ t : Finset α,
        Module.finrank K (⨆ a ∈ t, paramodJointEigenspace T (χ a) : Submodule K V) =
          ∑ a ∈ t, Module.finrank K (paramodJointEigenspace T (χ a)) := by
      intro t; induction t using Finset.induction_on with
      | empty => simp
      | @insert b t hbt ih =>
        rw [Finset.iSup_insert, Finset.sum_insert hbt]
        have hdisj := jointEigenspace_disjoint_biSup T χ hinj t b hbt
        rw [finrank_sup_of_disjoint _ _ hdisj, ih]
    have htop := hsum s
    rw [hspan, finrank_top] at htop
    exact htop
  · intro W hW2 hWcomm h2 lam
    have hw2 : ∀ v : V, W (W v) = v := fun v ↦ by simpa using LinearMap.congr_fun hW2 v
    have hWpres : ∀ v ∈ paramodJointEigenspace T lam, W v ∈ paramodJointEigenspace T lam := by
      intro v hv
      rw [mem_paramodJointEigenspace] at hv ⊢
      intro i
      calc T i (W v) = W (T i v) := (LinearMap.congr_fun (hWcomm i) v).symm
        _ = W (lam i • v) := by rw [hv i]
        _ = lam i • W v := map_smul W _ _
    refine ⟨le_antisymm (sup_le inf_le_left inf_le_left) fun v hv ↦ ?_, ?_⟩
    · let vp : V := (2 : K)⁻¹ • (v + W v)
      let vm : V := (2 : K)⁻¹ • (v - W v)
      have hvp : vp ∈ paramodJointEigenspace T lam ⊓ LinearMap.ker (W - LinearMap.id) := by
        refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hv (hWpres v hv)), ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          sub_eq_zero]
        simp only [vp, map_smul, map_add, hw2, add_comm]
      have hvm : vm ∈ paramodJointEigenspace T lam ⊓ LinearMap.ker (W + LinearMap.id) := by
        refine ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hv (hWpres v hv)), ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
        simp only [vm, map_smul, map_sub, hw2, ← smul_add]
        have : (W v - v) + (v - W v) = 0 := by abel
        rw [this, smul_zero]
      have hsum : vp + vm = v := by
        simp only [vp, vm, ← smul_add, add_add_sub_cancel, ← two_smul K v, smul_smul,
          inv_mul_cancel₀ h2, one_smul]
      rw [← hsum]
      exact Submodule.add_mem_sup hvp hvm
    · rw [Submodule.disjoint_def]
      intro v hv1 hv2
      have h1 : W v = v := by
        have := hv1.2
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
          sub_eq_zero] at this
        exact this
      have h2' : W v + v = 0 := by
        have := hv2.2
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at this
        exact this
      have htwo : (2 : K) • v = 0 := by
        calc (2 : K) • v = v + v := two_smul K v
          _ = W v + v := by rw [h1]
          _ = 0 := h2'
      exact (smul_eq_zero.mp htwo).resolve_left h2

/-- Global Roberts--Schmidt oldspace multiplicity $\psi_{\mathrm{RS}}(m) =
\prod_{p \in \mathrm{primeFactors}(m)} \lfloor (v_p(m) + 2)^2 / 4 \rfloor$ ($m \ge 1$). -/
@[expose]
def paramodOldspaceMult (m : ℕ) : ℕ :=
  if m = 0 then 0 else ∏ p ∈ m.primeFactors, ((m.factorization p + 2) ^ 2) / 4

/-- Global oldspace multiplicity at level ratio $1$ equals $1$. -/
@[simp] theorem paramodOldspaceMult_one : paramodOldspaceMult 1 = 1 := by
  simp [paramodOldspaceMult]

/-- Total global paramodular dimension $D(N) = \sum_{M \mid N} \nu(M) \psi_{\mathrm{RS}}(N / M)$
assembled from newspace dimensions $\nu(M)$ at divisors $M \mid N$. -/
@[expose]
def paramodGlobalTotalDim (ν : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ M ∈ N.divisors, ν M * paramodOldspaceMult (N / M)

/-- Exact prime-power evaluation, multiplicativity on coprime level ratios, and exact
oldspace--newspace splitting of `paramodGlobalTotalDim`. -/
theorem paramod_oldspaceMult_multiplicative_and_totalDim :
    (∀ p : ℕ, p.Prime → ∀ k : ℕ, paramodOldspaceMult (p ^ k) = ((k + 2) ^ 2) / 4) ∧
    (∀ m₁ m₂ : ℕ, Nat.Coprime m₁ m₂ →
      paramodOldspaceMult (m₁ * m₂) = paramodOldspaceMult m₁ * paramodOldspaceMult m₂) ∧
    (∀ (ν : ℕ → ℕ) (N : ℕ), N ≠ 0 →
      paramodGlobalTotalDim ν N =
        ν N + ∑ M ∈ N.properDivisors, ν M * paramodOldspaceMult (N / M)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp k
    cases k with
    | zero => simp [paramodOldspaceMult]
    | succ k' =>
      have hne : p ^ (k' + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
      rw [paramodOldspaceMult, ite_eq_right hne, Nat.primeFactors_pow _ (Nat.succ_ne_zero k'),
        hp.primeFactors, Finset.prod_singleton, Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul, hp.factorization_self, mul_one]
  · intro m₁ m₂ hcop
    by_cases h1 : m₁ = 0
    · subst h1; simp [paramodOldspaceMult]
    by_cases h2 : m₂ = 0
    · subst h2; simp [paramodOldspaceMult]
    have h12 : m₁ * m₂ ≠ 0 := mul_ne_zero h1 h2
    rw [paramodOldspaceMult, ite_eq_right h12, paramodOldspaceMult, ite_eq_right h1,
      paramodOldspaceMult, ite_eq_right h2, Nat.primeFactors_mul h1 h2,
      Finset.prod_union hcop.disjoint_primeFactors]
    congr 1
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.factorization_mul h1 h2, Finsupp.add_apply]
      have hnot : p ∉ m₂.primeFactors :=
        Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
      have h0 : m₂.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      rw [h0, add_zero]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.factorization_mul h1 h2, Finsupp.add_apply]
      have hnot : p ∉ m₁.primeFactors :=
        Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
      have h0 : m₁.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      rw [h0, zero_add]
  · intro ν N hN
    rw [paramodGlobalTotalDim, ← Nat.cons_self_properDivisors hN, Finset.sum_cons,
      Nat.div_self (Nat.pos_of_ne_zero hN), paramodOldspaceMult_one, mul_one]

end GlobalHeckeEigenformDecomposition

/-! ### 5. Ground Realizations ($N \in \{1, 2, 3, 5, 6, 12, 30, 36\}$) and Sharpness Suite -/

section GroundRealizationsAndSharpness

/-- Concrete global ground realizations across conductors $N \in \{1, 2, 3, 5, 6, 12, 30, 36\}$:
exact global conductors, multiplicities $\psi_{\mathrm{RS}}(N)$, and formal generating-series
coefficients. -/
theorem paramod_newform_ground_realizations :
    paramodGlobalConductor ({2, 3} : Finset ℕ) (fun p ↦ if p = 2 then 2 else 1) = 12 ∧
    paramodGlobalConductor ({2, 3, 5} : Finset ℕ) (fun _ ↦ 1) = 30 ∧
    paramodOldspaceMult 1 = 1 ∧
    paramodOldspaceMult 2 = 2 ∧
    paramodOldspaceMult 3 = 2 ∧
    paramodOldspaceMult 5 = 2 ∧
    paramodOldspaceMult 6 = 4 ∧
    paramodOldspaceMult 12 = 8 ∧
    paramodOldspaceMult 30 = 8 ∧
    paramodOldspaceMult 36 = 16 ∧
    (PowerSeries.coeff 0 paramodSiegelSeries = 1 ∧ PowerSeries.coeff 1 paramodSiegelSeries = 1 ∧
      PowerSeries.coeff 2 paramodSiegelSeries = 2 ∧ PowerSeries.coeff 3 paramodSiegelSeries = 2 ∧
      PowerSeries.coeff 4 paramodSiegelSeries = 3) ∧
    (PowerSeries.coeff 0 paramodGenericSeries = 1 ∧ PowerSeries.coeff 1 paramodGenericSeries = 2 ∧
      PowerSeries.coeff 2 paramodGenericSeries = 4 ∧ PowerSeries.coeff 3 paramodGenericSeries = 6 ∧
      PowerSeries.coeff 4 paramodGenericSeries = 9) := by
  have hm := paramod_oldspaceMult_multiplicative_and_totalDim
  have hp2 : paramodOldspaceMult 2 = 2 := by simpa using hm.1 2 (by norm_num) 1
  have hp3 : paramodOldspaceMult 3 = 2 := by simpa using hm.1 3 (by norm_num) 1
  have hp5 : paramodOldspaceMult 5 = 2 := by simpa using hm.1 5 (by norm_num) 1
  have hp4 : paramodOldspaceMult 4 = 4 := by simpa using hm.1 2 (by norm_num) 2
  have hp9 : paramodOldspaceMult 9 = 4 := by simpa using hm.1 3 (by norm_num) 2
  have hp6 : paramodOldspaceMult 6 = 4 := by
    have := hm.2.1 2 3 (by decide); norm_num [hp2, hp3] at this; exact this
  have hp12 : paramodOldspaceMult 12 = 8 := by
    have := hm.2.1 4 3 (by decide); norm_num [hp4, hp3] at this; exact this
  have hp30 : paramodOldspaceMult 30 = 8 := by
    have := hm.2.1 6 5 (by decide); norm_num [hp6, hp5] at this; exact this
  have hp36 : paramodOldspaceMult 36 = 16 := by
    have := hm.2.1 4 9 (by decide); norm_num [hp4, hp9] at this; exact this
  refine ⟨by decide, by decide, paramodOldspaceMult_one, hp2, hp3, hp5, hp6, hp12, hp30, hp36,
    by norm_num, by norm_num⟩

/-- Four-way sharpness obstructions for global paramodular newform theory:
(i) the $3$-generator generic series $1 / ((1 - T)^2 (1 - T^2))$ strictly disagrees with the
$2$-generator Siegel / Saito--Kurokawa series $1 / ((1 - T)(1 - T^2))$ already at degree $1$
($2 \ne 1$);
(ii) the global dimension vanishes whenever $N_\pi \nmid M$ (witnessed by $N_\pi = 6, M = 4$);
(iii) dropping primality of support elements breaks uniqueness of conductor profiles
(witnessed by $4^1 = 2^2$ on $\{2, 4\}$);
(iv) dropping distinctness of Hecke character profiles breaks disjointness of eigenspaces
whenever the eigenspace is nontrivial. -/
theorem paramod_newform_sharpness_suite :
    (PowerSeries.coeff 1 paramodGenericSeries ≠ PowerSeries.coeff 1 paramodSiegelSeries) ∧
    (paramodGlobalGenericDim ({2, 3} : Finset ℕ) (fun _ ↦ 1) 4 = 0) ∧
    (paramodGlobalConductor ({2, 4} : Finset ℕ) (fun p ↦ if p = 2 then 2 else 0) =
      paramodGlobalConductor ({2, 4} : Finset ℕ) (fun p ↦ if p = 4 then 1 else 0)) ∧
    (∀ (T : Unit → ℚ →ₗ[ℚ] ℚ) (lam : Unit → ℚ),
      paramodJointEigenspace T lam ≠ ⊥ →
        ¬ Disjoint (paramodJointEigenspace T lam) (paramodJointEigenspace T lam)) := by
  refine ⟨by norm_num, ?_, by decide, fun T lam hne hdisj ↦ hne (disjoint_self.mp hdisj)⟩
  have hS : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  have hcond : paramodGlobalConductor ({2, 3} : Finset ℕ) (fun _ ↦ 1) = 6 := by decide
  have hndvd : ¬ (paramodGlobalConductor ({2, 3} : Finset ℕ) (fun _ ↦ 1) ∣ 4) := by
    rw [hcond]; decide
  exact (paramod_global_newvector_uniqueness_and_dim.{0, 0, 0} (K := ℚ).2 {2, 3} hS
    (fun _ ↦ 1)).2.1 4 hndvd

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
