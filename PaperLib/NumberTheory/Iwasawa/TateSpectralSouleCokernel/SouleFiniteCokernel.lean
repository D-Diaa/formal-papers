module

public import PaperLib.Algebra.Group.SouleSerreClass
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Soulé's Finite-Cokernel Theorem for $p$-Adic Étale Chern Characters

This module formalizes the algebraic core of Soulé's descent argument for $p$-adic étale Chern
characters under standard Lean axioms. For a short exact sequence
$0 \to U \xrightarrow{\iota} H_1 \xrightarrow{\pi} H_2^{\mathrm{inv}} \to 0$ of
$\mathbb{Z}_p$-modules and a commutative square $\mathrm{ch} \circ \psi = p^c \cdot \iota$:

1. *Cokernel Exact Sequence*: Right-exact sequence
   $U / p^c U \to H_1 / \mathrm{im}(\mathrm{ch}) \to
   H_2^{\mathrm{inv}} / \pi(\mathrm{im}(\mathrm{ch})) \to 0$ and its $c = 0$ isomorphisms.
2. *Soulé's Finite-Cokernel Theorem*: `finite_coker_chern` and exact divisibility
   $|H_1 / \mathrm{im}(\mathrm{ch})| \mid |U / p^c U| \cdot |H_2^{\mathrm{inv}}|$.
3. *Surjectivity & $\mathbb{Q}_p$-Base Change*: Exact surjectivity for $c = 0$ and trivial
   $H_2^{\mathrm{inv}}$, torsion-free quotient surjectivity under torsion-lifting/splitting, and
   $\mathbb{Q}_p$-surjectivity from torsion/finite cokernel.
4. *Rank Control & Degree-$2$ Surjectivity*:
   `Finite H₂Inv ↔ Module.IsTorsion ℤ_[p] H₂Inv ↔ finrank_U = finrank_H₁` for finitely generated
   $H_1$, plus Tate-descent surjectivity for $\mathrm{ch}_2$.
5. *Soulé Serre Class & Witnesses*: Membership of finite $\mathbb{Z}_p$-modules in
   `AddCommGroup.IsInSouleSerreClass n` for $p = 2 \lor p < n$ (sharp at $n \le p$ for odd
   primes, e.g. $p = 37$) and regular, irregular, split-torsion, and non-split witnesses.

## Main declarations

- `PaperLib.Iwasawa.SouleCokernel.SouleChernDescent`,
  `PaperLib.Iwasawa.SouleCokernel.unitQuotToCoker`,
  `PaperLib.Iwasawa.SouleCokernel.cokerToInv`,
  `PaperLib.Iwasawa.SouleCokernel.coker_chern_exact_sequence`,
  `PaperLib.Iwasawa.SouleCokernel.cokerEquivInvQuotOfZero`,
  `PaperLib.Iwasawa.SouleCokernel.cokerEquivInvOfZero`
- `PaperLib.Iwasawa.SouleCokernel.finite_quotSMulTop_pow_prime_of_finite`,
  `PaperLib.Iwasawa.SouleCokernel.finite_coker_chern`,
  `PaperLib.Iwasawa.SouleCokernel.natCard_coker_chern_dvd`
- `PaperLib.Iwasawa.SouleCokernel.surjective_chern_of_subsingleton_inv`,
  `PaperLib.Iwasawa.SouleCokernel.surjective_chern_to_torsionFreeQuotient`,
  `PaperLib.Iwasawa.SouleCokernel.surjective_chern_baseChange_padic`
- `PaperLib.Iwasawa.SouleCokernel.finite_invariants_iff_rank_eq`,
  `PaperLib.Iwasawa.SouleCokernel.finite_invariants_of_rank_eq`,
  `PaperLib.Iwasawa.SouleCokernel.surjective_chern_h2_of_tate_descent`
- `PaperLib.Iwasawa.SouleCokernel.isInSouleSerreClass_of_finite_padicInt`,
  `PaperLib.Iwasawa.SouleCokernel.isInSouleSerreClass_coker_chern`,
  `PaperLib.Iwasawa.SouleCokernel.not_isInSouleSerreClass_zmod_of_le`
- `PaperLib.Iwasawa.SouleCokernel.regularDescentWitness`,
  `PaperLib.Iwasawa.SouleCokernel.irregularDescentWitness`,
  `PaperLib.Iwasawa.SouleCokernel.splitTorsionDescentWitness`
-/

public section

open scoped Pointwise TensorProduct

universe u v w z

namespace PaperLib.Iwasawa.SouleCokernel

/-! ### 1. Soulé's $p$-Adic Étale Chern Character Descent Square -/

/-- A Soulé $p$-adic étale Chern character descent diagram consisting of a short exact sequence
$0 \to U \xrightarrow{\iota} H_1 \xrightarrow{\pi} H_2^{\mathrm{inv}} \to 0$ of
$\mathbb{Z}_p$-modules and a commutative square $\mathrm{ch} \circ \psi = p^c \cdot \iota$. -/
structure SouleChernDescent (p : ℕ) [Fact p.Prime]
    (U : Type u) (K : Type v) (H₁ : Type w) (H₂Inv : Type z)
    [AddCommGroup U] [Module ℤ_[p] U] [AddCommGroup K] [Module ℤ_[p] K]
    [AddCommGroup H₁] [Module ℤ_[p] H₁] [AddCommGroup H₂Inv] [Module ℤ_[p] H₂Inv] where
  /-- Injection of the Iwasawa coinvariant / universal-norm submodule $U$ into $H_1$. -/
  ι : U →ₗ[ℤ_[p]] H₁
  /-- Surjection from $H_1$ onto the Tate-descent invariant quotient $H_2^{\mathrm{inv}}$. -/
  π : H₁ →ₗ[ℤ_[p]] H₂Inv
  /-- Comparison map from $U$ to the $p$-adic $K$-group $K$. -/
  ψ : U →ₗ[ℤ_[p]] K
  /-- The $p$-adic étale Chern character $\mathrm{ch} : K \to H_1$. -/
  ch : K →ₗ[ℤ_[p]] H₁
  /-- Power-of-$p$ scaling exponent in $\mathrm{ch} \circ \psi = p^c \iota$. -/
  c : ℕ
  /-- Injectivity of $\iota$. -/
  ι_injective : Function.Injective ι
  /-- Surjectivity of $\pi$. -/
  π_surjective : Function.Surjective π
  /-- Exactness at $H_1$: $\mathrm{im}(\iota) = \ker(\pi)$. -/
  exact_ι_π : Function.Exact ι π
  /-- Commutativity up to $p^c$: $\mathrm{ch}(\psi(u)) = p^c \cdot \iota(u)$ for all $u \in U$. -/
  comm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u

section DescentMaps

variable {p : ℕ} [Fact p.Prime]
variable {U : Type u} {K : Type v} {H₁ : Type w} {H₂Inv : Type z}
variable [AddCommGroup U] [Module ℤ_[p] U] [AddCommGroup K] [Module ℤ_[p] K]
variable [AddCommGroup H₁] [Module ℤ_[p] H₁] [AddCommGroup H₂Inv] [Module ℤ_[p] H₂Inv]
variable (ι : U →ₗ[ℤ_[p]] H₁) (π : H₁ →ₗ[ℤ_[p]] H₂Inv)
variable (ψ : U →ₗ[ℤ_[p]] K) (ch : K →ₗ[ℤ_[p]] H₁)

private lemma padicInt_prime_pow_ne_zero (c : ℕ) : ((p : ℤ_[p]) ^ c) ≠ 0 :=
  pow_ne_zero c (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

private lemma smul_top_le_ker_mkQ_comp (c : ℕ)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U) ≤
      LinearMap.ker ((LinearMap.range ch).mkQ.comp ι) := by
  intro x hx
  rw [Submodule.mem_smul_pointwise_iff_exists] at hx
  rcases hx with ⟨u, -, rfl⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, map_smul, ← hcomm u]
  exact LinearMap.mem_range_self ch (ψ u)

/-- Canonical $\mathbb{Z}_p$-linear map $U / p^c U \to H_1 / \mathrm{im}(\mathrm{ch})$ induced
by $\iota$ from $\mathrm{ch} \circ \psi = p^c \cdot \iota$. -/
noncomputable def unitQuotToCoker (c : ℕ)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    (U ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) →ₗ[ℤ_[p]] (H₁ ⧸ LinearMap.range ch) :=
  Submodule.liftQ ((p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U))
    ((LinearMap.range ch).mkQ.comp ι) (smul_top_le_ker_mkQ_comp ι ψ ch c hcomm)

/-- Evaluation of `unitQuotToCoker` on a coset representative. -/
@[simp]
theorem unitQuotToCoker_mk (c : ℕ)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) (u : U) :
    unitQuotToCoker ι ψ ch c hcomm (Submodule.Quotient.mk u) = Submodule.Quotient.mk (ι u) := by
  rfl

/-- Factorization of `unitQuotToCoker` along the quotient map $U \to U / p^c U$. -/
theorem unitQuotToCoker_comp_mkQ (c : ℕ) (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    (unitQuotToCoker ι ψ ch c hcomm).comp ((p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)).mkQ =
      (LinearMap.range ch).mkQ.comp ι := by
  ext u; rfl

/-- Canonical $\mathbb{Z}_p$-linear map
$H_1 / \mathrm{im}(\mathrm{ch}) \to H_2^{\mathrm{inv}} / \pi(\mathrm{im}(\mathrm{ch}))$
induced by $\pi$. -/
noncomputable def cokerToInv :
    (H₁ ⧸ LinearMap.range ch) →ₗ[ℤ_[p]] (H₂Inv ⧸ (LinearMap.range ch).map π) :=
  Submodule.mapQ (LinearMap.range ch) ((LinearMap.range ch).map π) π
    (Submodule.le_comap_map π (LinearMap.range ch))

/-- Definitional characterization of `cokerToInv`. -/
theorem cokerToInv_def :
    cokerToInv π ch = Submodule.mapQ (LinearMap.range ch) ((LinearMap.range ch).map π) π
      (Submodule.le_comap_map π (LinearMap.range ch)) := by
  rfl

/-- Evaluation of `cokerToInv` on a coset representative. -/
@[simp]
theorem cokerToInv_mk (h : H₁) :
    cokerToInv π ch (Submodule.Quotient.mk h) = Submodule.Quotient.mk (π h) := by
  rfl

/-- Surjectivity of `cokerToInv` whenever $\pi$ is surjective. -/
theorem cokerToInv_surjective (hπ : Function.Surjective π) :
    Function.Surjective (cokerToInv π ch) := fun q ↦ by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨h, rfl⟩ := hπ y
  exact ⟨Submodule.Quotient.mk h, cokerToInv_mk π ch h⟩

/-- Exactness and surjectivity of Soulé's cokernel descent sequence
$U / p^c U \to H_1 / \mathrm{im}(\mathrm{ch}) \to
H_2^{\mathrm{inv}} / \pi(\mathrm{im}(\mathrm{ch})) \to 0$. -/
theorem coker_chern_exact_sequence (c : ℕ)
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    Function.Exact (unitQuotToCoker ι ψ ch c hcomm) (cokerToInv π ch) ∧
      Function.Surjective (cokerToInv π ch) := by
  refine ⟨?_, cokerToInv_surjective π ch hπ⟩
  intro q
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [cokerToInv_mk, Submodule.Quotient.mk_eq_zero, Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, hk⟩
    obtain ⟨u, hu⟩ := (hex (h - ch k)).mp (by rw [map_sub, hk, sub_self])
    refine ⟨Submodule.Quotient.mk u, ?_⟩
    rw [unitQuotToCoker_mk, Submodule.Quotient.eq]
    have hdiff : ι u - h = -ch k := by rw [hu]; abel
    rw [hdiff]
    exact neg_mem (LinearMap.mem_range_self ch k)
  · rintro ⟨q', hq'⟩
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
    rw [unitQuotToCoker_mk, Submodule.Quotient.eq] at hq'
    rcases hq' with ⟨k, hk⟩
    refine ⟨ch (-k), ⟨-k, rfl⟩, ?_⟩
    have hπu : π (ι u) = 0 := (hex (ι u)).mpr ⟨u, rfl⟩
    have hπeq : π (ch k) = -π h := by rw [hk, map_sub, hπu, zero_sub]
    rw [map_neg, map_neg, hπeq, neg_neg]

/-- Dot-notation wrapper of `coker_chern_exact_sequence` for `SouleChernDescent`. -/
theorem SouleChernDescent.coker_chern_exact_sequence (D : SouleChernDescent p U K H₁ H₂Inv) :
    Function.Exact (unitQuotToCoker D.ι D.ψ D.ch D.c D.comm) (cokerToInv D.π D.ch) ∧
      Function.Surjective (cokerToInv D.π D.ch) :=
  PaperLib.Iwasawa.SouleCokernel.coker_chern_exact_sequence D.ι D.π D.ψ D.ch D.c
    D.π_surjective D.exact_ι_π D.comm

private lemma cokerToInv_bijective_of_zero
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ 0 : ℤ_[p]) • ι u) :
    Function.Bijective (cokerToInv π ch) := by
  have ⟨hEx, hSurj⟩ := coker_chern_exact_sequence ι π ψ ch 0 hπ hex hcomm
  refine ⟨?_, hSurj⟩
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨q', rfl⟩ := (hEx q).mp hq
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q'
  rw [unitQuotToCoker_mk, Submodule.Quotient.mk_eq_zero]
  exact ⟨ψ u, by simpa only [pow_zero, one_smul] using hcomm u⟩

/-- When $c = 0$, `cokerToInv` is a $\mathbb{Z}_p$-linear isomorphism
$H_1 / \mathrm{im}(\mathrm{ch}) \simeq H_2^{\mathrm{inv}} / \pi(\mathrm{im}(\mathrm{ch}))$. -/
noncomputable def cokerEquivInvQuotOfZero
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ 0 : ℤ_[p]) • ι u) :
    (H₁ ⧸ LinearMap.range ch) ≃ₗ[ℤ_[p]] (H₂Inv ⧸ (LinearMap.range ch).map π) :=
  LinearEquiv.ofBijective (cokerToInv π ch) (cokerToInv_bijective_of_zero ι π ψ ch hπ hex hcomm)

/-- Evaluation of `cokerEquivInvQuotOfZero` on a coset representative. -/
@[simp]
theorem cokerEquivInvQuotOfZero_mk
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ 0 : ℤ_[p]) • ι u) (h : H₁) :
    cokerEquivInvQuotOfZero ι π ψ ch hπ hex hcomm (Submodule.Quotient.mk h) =
      Submodule.Quotient.mk (π h) := by
  rfl

/-- When $c = 0$, $H_1 / \mathrm{im}(\mathrm{ch})$ is a quotient of $H_2^{\mathrm{inv}}$. -/
noncomputable def invToCokerOfZero
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ 0 : ℤ_[p]) • ι u) :
    H₂Inv →ₗ[ℤ_[p]] (H₁ ⧸ LinearMap.range ch) :=
  (cokerEquivInvQuotOfZero ι π ψ ch hπ hex hcomm).symm.toLinearMap.comp
    ((LinearMap.range ch).map π).mkQ

/-- Surjectivity of `invToCokerOfZero`. -/
theorem invToCokerOfZero_surjective
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ 0 : ℤ_[p]) • ι u) :
    Function.Surjective (invToCokerOfZero ι π ψ ch hπ hex hcomm) :=
  (cokerEquivInvQuotOfZero ι π ψ ch hπ hex hcomm).symm.surjective.comp (Submodule.mkQ_surjective _)

private lemma map_range_ch_eq_bot
    (hex : Function.Exact ι π) (hrange : LinearMap.range ch ≤ LinearMap.range ι) :
    (LinearMap.range ch).map π = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro y ⟨h, hh, rfl⟩
  obtain ⟨u, rfl⟩ := hrange hh
  exact (hex (ι u)).mpr ⟨u, rfl⟩

/-- When $c = 0$ and $\mathrm{im}(\mathrm{ch}) \le \mathrm{im}(\iota)$, we obtain a canonical
isomorphism $H_1 / \mathrm{im}(\mathrm{ch}) \simeq H_2^{\mathrm{inv}}$. -/
noncomputable def cokerEquivInvOfZero
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ 0 : ℤ_[p]) • ι u)
    (hrange : LinearMap.range ch ≤ LinearMap.range ι) :
    (H₁ ⧸ LinearMap.range ch) ≃ₗ[ℤ_[p]] H₂Inv :=
  (cokerEquivInvQuotOfZero ι π ψ ch hπ hex hcomm).trans <|
    (Submodule.quotEquivOfEq ((LinearMap.range ch).map π) ⊥
      (map_range_ch_eq_bot ι π ch hex hrange)).trans (Submodule.quotEquivOfEqBot ⊥ rfl)

/-- Evaluation of `cokerEquivInvOfZero` on a coset representative. -/
@[simp]
theorem cokerEquivInvOfZero_mk
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ 0 : ℤ_[p]) • ι u)
    (hrange : LinearMap.range ch ≤ LinearMap.range ι) (h : H₁) :
    cokerEquivInvOfZero ι π ψ ch hπ hex hcomm hrange (Submodule.Quotient.mk h) = π h := by
  rfl

end DescentMaps

/-! ### 2. Soulé's Finite-Cokernel Theorem and Exact Divisibility Bound -/

section FiniteCokernel

variable {p : ℕ} [Fact p.Prime]

/-- For any finitely generated $\mathbb{Z}_p$-module $U$ and $c \in \mathbb{N}$, $U / p^c U$ is
finite. -/
theorem finite_quotSMulTop_pow_prime_of_finite
    (U : Type u) [AddCommGroup U] [Module ℤ_[p] U] [Module.Finite ℤ_[p] U] (c : ℕ) :
    Finite (U ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) := by
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := U)
  let f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] U := Fintype.linearCombination ℤ_[p] v
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  have hfin_q : Finite (ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ c}) :=
    PadicInt.finite_quotient_span (padicInt_prime_pow_ne_zero (p := p) c)
  have : Finite (Fin n → ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ c}) := Pi.finite
  let φ : (Fin n → ℤ_[p] ⧸ Ideal.span {(p : ℤ_[p]) ^ c}) →
      (U ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) :=
    fun w ↦ Submodule.Quotient.mk (f (fun i ↦ Quotient.out (w i)))
  refine Finite.of_surjective φ fun q ↦ ?_
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨a, rfl⟩ := hf u
  refine ⟨fun i ↦ Ideal.Quotient.mk _ (a i), ?_⟩
  change Submodule.Quotient.mk (f (fun i ↦ Quotient.out (Ideal.Quotient.mk _ (a i)))) =
    Submodule.Quotient.mk (f a)
  rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  have hdiv : ∀ i : Fin n, ∃ r : ℤ_[p],
      Quotient.out (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ c}) (a i)) - a i =
        (p ^ c : ℤ_[p]) * r := fun i ↦
    Ideal.mem_span_singleton.mp (by rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out])
  choose r hr using hdiv
  refine ⟨f r, Submodule.mem_top, ?_⟩
  rw [← map_smul, ← map_sub]
  congr 1
  funext i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  exact (hr i).symm

private lemma finite_and_natCard_dvd_of_exact_surjective
    {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [Module ℤ_[p] A] [AddCommGroup B] [Module ℤ_[p] B]
    [AddCommGroup C] [Module ℤ_[p] C] {f : A →ₗ[ℤ_[p]] B} {g : B →ₗ[ℤ_[p]] C}
    (hex : Function.Exact f g) (hg : Function.Surjective g) [Finite A] [Finite C] :
    Finite B ∧ Nat.card B ∣ Nat.card A * Nat.card C := by
  have hker_eq : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp hex
  have hfin_ker : Finite (LinearMap.ker g) := by
    rw [hker_eq]
    exact Finite.of_surjective (LinearMap.rangeRestrict f) (LinearMap.surjective_rangeRestrict f)
  let eQuot : (B ⧸ LinearMap.ker g) ≃ₗ[ℤ_[p]] C := LinearMap.quotKerEquivOfSurjective g hg
  have : Finite (B ⧸ LinearMap.ker g) := Finite.of_equiv C eQuot.symm.toEquiv
  have hfin_B : Finite B := by
    let ψ : (B ⧸ LinearMap.ker g) × LinearMap.ker g → B := fun p ↦ Quotient.out p.1 + p.2.1
    refine Finite.of_surjective ψ fun b ↦ ?_
    have hmem : b - Quotient.out (Submodule.Quotient.mk (p := LinearMap.ker g) b) ∈
        LinearMap.ker g := by
      have hq : Submodule.Quotient.mk (p := LinearMap.ker g)
          (Quotient.out (Submodule.Quotient.mk (p := LinearMap.ker g) b)) =
          Submodule.Quotient.mk (p := LinearMap.ker g) b := Quotient.out_eq _
      rw [Submodule.Quotient.eq] at hq
      exact neg_mem_iff.mp (by simpa only [neg_sub] using hq)
    exact ⟨(Submodule.Quotient.mk b, ⟨_, hmem⟩), add_sub_cancel _ b⟩
  have hcard_B : Nat.card B = Nat.card (LinearMap.range f) * Nat.card C := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (LinearMap.ker g).toAddSubgroup
    have hq : Nat.card (B ⧸ (LinearMap.ker g).toAddSubgroup) = Nat.card C :=
      Nat.card_congr eQuot.toEquiv
    have hk : Nat.card (LinearMap.ker g).toAddSubgroup = Nat.card (LinearMap.range f) :=
      Nat.card_congr (LinearEquiv.ofEq (LinearMap.ker g) (LinearMap.range f) hker_eq).toEquiv
    rw [hlag, hq, hk, mul_comm]
  have hdvd_range : Nat.card (LinearMap.range f) ∣ Nat.card A := by
    have hlagA := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
      (LinearMap.ker f).toAddSubgroup
    have hqA : Nat.card (A ⧸ (LinearMap.ker f).toAddSubgroup) = Nat.card (LinearMap.range f) :=
      Nat.card_congr (LinearMap.quotKerEquivRange f).toEquiv
    rw [hqA] at hlagA
    exact ⟨Nat.card (LinearMap.ker f).toAddSubgroup, hlagA⟩
  exact ⟨hfin_B, by rw [hcard_B]; exact mul_dvd_mul_right hdvd_range (Nat.card C)⟩

variable {U : Type u} {K : Type v} {H₁ : Type w} {H₂Inv : Type z}
variable [AddCommGroup U] [Module ℤ_[p] U] [AddCommGroup K] [Module ℤ_[p] K]
variable [AddCommGroup H₁] [Module ℤ_[p] H₁] [AddCommGroup H₂Inv] [Module ℤ_[p] H₂Inv]
variable (ι : U →ₗ[ℤ_[p]] H₁) (π : H₁ →ₗ[ℤ_[p]] H₂Inv)
variable (ψ : U →ₗ[ℤ_[p]] K) (ch : K →ₗ[ℤ_[p]] H₁)

/-- **Soulé's Finite-Cokernel Theorem**: if $U$ is finitely generated over $\mathbb{Z}_p$ and
$H_2^{\mathrm{inv}}$ is finite, then $H_1 / \mathrm{im}(\mathrm{ch})$ is finite. -/
theorem finite_coker_chern (c : ℕ) [Module.Finite ℤ_[p] U] [Finite H₂Inv]
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    Finite (H₁ ⧸ LinearMap.range ch) := by
  have : Finite (U ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) :=
    finite_quotSMulTop_pow_prime_of_finite U c
  have : Finite (H₂Inv ⧸ (LinearMap.range ch).map π) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have ⟨hEx, hSurj⟩ := coker_chern_exact_sequence ι π ψ ch c hπ hex hcomm
  exact (finite_and_natCard_dvd_of_exact_surjective hEx hSurj).1

/-- Explicit divisibility bound: $|H_1 / \mathrm{im}(\mathrm{ch})|$ divides
$|U / p^c U| \cdot |H_2^{\mathrm{inv}}|$. -/
theorem natCard_coker_chern_dvd (c : ℕ) [Module.Finite ℤ_[p] U] [Finite H₂Inv]
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    Nat.card (H₁ ⧸ LinearMap.range ch) ∣
      Nat.card (U ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) * Nat.card H₂Inv := by
  have : Finite (U ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) :=
    finite_quotSMulTop_pow_prime_of_finite U c
  have : Finite (H₂Inv ⧸ (LinearMap.range ch).map π) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have ⟨hEx, hSurj⟩ := coker_chern_exact_sequence ι π ψ ch c hπ hex hcomm
  have hdvd₁ := (finite_and_natCard_dvd_of_exact_surjective hEx hSurj).2
  have hdvd₂ : Nat.card (H₂Inv ⧸ (LinearMap.range ch).map π) ∣ Nat.card H₂Inv :=
    ⟨Nat.card ((LinearMap.range ch).map π).toAddSubgroup,
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
        ((LinearMap.range ch).map π).toAddSubgroup⟩
  exact dvd_trans hdvd₁ (mul_dvd_mul_left _ hdvd₂)

/-- Explicit cardinality upper bound:
$|H_1 / \mathrm{im}(\mathrm{ch})| \le |U / p^c U| \cdot |H_2^{\mathrm{inv}}|$. -/
theorem natCard_coker_chern_le (c : ℕ) [Module.Finite ℤ_[p] U] [Finite H₂Inv]
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    Nat.card (H₁ ⧸ LinearMap.range ch) ≤
      Nat.card (U ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) * Nat.card H₂Inv := by
  have : Finite (U ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) :=
    finite_quotSMulTop_pow_prime_of_finite U c
  exact Nat.le_of_dvd (Nat.mul_pos Nat.card_pos Nat.card_pos)
    (natCard_coker_chern_dvd ι π ψ ch c hπ hex hcomm)

/-- Dot-notation wrapper of `finite_coker_chern` for `SouleChernDescent`. -/
theorem SouleChernDescent.finite_coker_chern
    (D : SouleChernDescent p U K H₁ H₂Inv) [Module.Finite ℤ_[p] U] [Finite H₂Inv] :
    Finite (H₁ ⧸ LinearMap.range D.ch) :=
  PaperLib.Iwasawa.SouleCokernel.finite_coker_chern D.ι D.π D.ψ D.ch D.c
    D.π_surjective D.exact_ι_π D.comm

/-- Dot-notation wrapper of `natCard_coker_chern_dvd` for `SouleChernDescent`. -/
theorem SouleChernDescent.natCard_coker_chern_dvd
    (D : SouleChernDescent p U K H₁ H₂Inv) [Module.Finite ℤ_[p] U] [Finite H₂Inv] :
    Nat.card (H₁ ⧸ LinearMap.range D.ch) ∣
      Nat.card (U ⧸ (p ^ D.c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] U)) * Nat.card H₂Inv :=
  PaperLib.Iwasawa.SouleCokernel.natCard_coker_chern_dvd D.ι D.π D.ψ D.ch D.c
    D.π_surjective D.exact_ι_π D.comm

end FiniteCokernel

/-! ### 3. Surjectivity Criteria and $\mathbb{Q}_p$-Base Change -/

section SurjectivityAndBaseChange

variable {p : ℕ} [Fact p.Prime]

/-- Every finite $\mathbb{Z}_p$-module is $\mathbb{Z}_p$-torsion. -/
theorem isTorsion_padicInt_of_finite (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [Finite M] :
    Module.IsTorsion ℤ_[p] M := fun m ↦ by
  have hne : ((Nat.card M : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨⟨((Nat.card M : ℕ) : ℤ_[p]), mem_nonZeroDivisors_of_ne_zero hne⟩, ?_⟩
  change ((Nat.card M : ℕ) : ℤ_[p]) • m = 0
  rw [Nat.cast_smul_eq_nsmul]
  have : Fintype M := Fintype.ofFinite M
  rw [Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

/-- Any $p$-power torsion $\mathbb{Z}_p$-module is $\mathbb{Z}_p$-torsion. -/
theorem isTorsion_padicInt_of_pPowerTorsion
    {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    (hM : ∀ m : M, ∃ n : ℕ, ((p : ℤ_[p]) ^ n) • m = 0) :
    Module.IsTorsion ℤ_[p] M := fun m ↦ by
  obtain ⟨n, hn⟩ := hM m
  exact ⟨⟨(p : ℤ_[p]) ^ n,
    mem_nonZeroDivisors_of_ne_zero (padicInt_prime_pow_ne_zero (p := p) n)⟩, hn⟩

variable {U : Type u} {K : Type v} {H₁ : Type w} {H₂Inv : Type z}
variable [AddCommGroup U] [Module ℤ_[p] U] [AddCommGroup K] [Module ℤ_[p] K]
variable [AddCommGroup H₁] [Module ℤ_[p] H₁] [AddCommGroup H₂Inv] [Module ℤ_[p] H₂Inv]
variable (ι : U →ₗ[ℤ_[p]] H₁) (π : H₁ →ₗ[ℤ_[p]] H₂Inv)
variable (ψ : U →ₗ[ℤ_[p]] K) (ch : K →ₗ[ℤ_[p]] H₁)

/-- Exact surjectivity at regular weights/primes: when $c = 0$ and $H_2^{\mathrm{inv}}$ is
trivial, $\mathrm{ch} : K \to H_1$ is surjective. -/
theorem surjective_chern_of_subsingleton_inv (c : ℕ) (hc : c = 0) [Subsingleton H₂Inv]
    (hex : Function.Exact ι π) (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    Function.Surjective ch := by
  subst hc
  intro h
  obtain ⟨u, rfl⟩ := (hex h).mp (Subsingleton.elim (π h) 0)
  exact ⟨ψ u, by simpa only [pow_zero, one_smul] using hcomm u⟩

/-- Surjectivity onto $H_1 / H_{1,\mathrm{tors}}$: when $c = 0$ and the torsion submodule of $H_1$
surjects onto $H_2^{\mathrm{inv}}$ via $\pi$, the map $K \to H_1 / H_{1,\mathrm{tors}}$ is
surjective. -/
theorem surjective_chern_to_torsionFreeQuotient (c : ℕ) (hc : c = 0)
    (hex : Function.Exact ι π) (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u)
    (htors : (Submodule.torsion ℤ_[p] H₁).map π = ⊤) :
    Function.Surjective ((Submodule.torsion ℤ_[p] H₁).mkQ.comp ch) := by
  subst hc
  intro q
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hmem : π h ∈ (Submodule.torsion ℤ_[p] H₁).map π := by rw [htors]; exact Submodule.mem_top
  rcases hmem with ⟨t, ht, hπt⟩
  obtain ⟨u, hu⟩ := (hex (h - t)).mp (by rw [map_sub, hπt, sub_self])
  refine ⟨ψ u, ?_⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have hchu : ch (ψ u) = ι u := by simpa only [pow_zero, one_smul] using hcomm u
  rw [hchu, hu]
  have heq : h - t - h = -t := by abel
  rw [heq]
  exact neg_mem ht

/-- Split torsion-free quotient surjectivity: when $c = 0$, $H_2^{\mathrm{inv}}$ is torsion, and
$\pi$ admits a $\mathbb{Z}_p$-linear section, $K \to H_1 / H_{1,\mathrm{tors}}$ is surjective. -/
theorem surjective_chern_to_torsionFreeQuotient_of_split (c : ℕ) (hc : c = 0)
    (hex : Function.Exact ι π) (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u)
    (hH₂ : Module.IsTorsion ℤ_[p] H₂Inv)
    (hsplit : ∃ s : H₂Inv →ₗ[ℤ_[p]] H₁, ∀ y : H₂Inv, π (s y) = y) :
    Function.Surjective ((Submodule.torsion ℤ_[p] H₁).mkQ.comp ch) := by
  rcases hsplit with ⟨s, hs⟩
  refine surjective_chern_to_torsionFreeQuotient ι π ψ ch c hc hex hcomm ?_
  rw [eq_top_iff]
  intro y _
  refine ⟨s y, ?_, hs y⟩
  rcases @hH₂ y with ⟨r, hr⟩
  rw [Submonoid.smul_def] at hr
  exact ⟨r, by rw [Submonoid.smul_def, ← map_smul, hr, map_zero]⟩

/-- Split finite-invariants corollary of `surjective_chern_to_torsionFreeQuotient_of_split`. -/
theorem surjective_chern_to_torsionFreeQuotient_of_split_finite (c : ℕ) (hc : c = 0)
    (hex : Function.Exact ι π) (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u)
    [Finite H₂Inv] (hsplit : ∃ s : H₂Inv →ₗ[ℤ_[p]] H₁, ∀ y : H₂Inv, π (s y) = y) :
    Function.Surjective ((Submodule.torsion ℤ_[p] H₁).mkQ.comp ch) :=
  surjective_chern_to_torsionFreeQuotient_of_split ι π ψ ch c hc hex hcomm
    (isTorsion_padicInt_of_finite H₂Inv) hsplit

/-- Unconditionally (for arbitrary $c$ and without splitting), if $H_2^{\mathrm{inv}}$ is torsion,
then the cokernel of $K \to H_1 / H_{1,\mathrm{tors}}$ is $\mathbb{Z}_p$-torsion. -/
theorem isTorsion_coker_chern_to_torsionFreeQuotient (c : ℕ)
    (hex : Function.Exact ι π) (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u)
    (hH₂ : Module.IsTorsion ℤ_[p] H₂Inv) :
    Module.IsTorsion ℤ_[p]
      ((H₁ ⧸ Submodule.torsion ℤ_[p] H₁) ⧸
        LinearMap.range ((Submodule.torsion ℤ_[p] H₁).mkQ.comp ch)) := fun q ↦ by
  obtain ⟨q₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨r, hr⟩ := @hH₂ (π h)
  rw [Submonoid.smul_def] at hr
  obtain ⟨u, hu⟩ := (hex ((r : ℤ_[p]) • h)).mp (by rw [map_smul, hr])
  let r' : nonZeroDivisors ℤ_[p] :=
    ⟨(p : ℤ_[p]) ^ c, mem_nonZeroDivisors_of_ne_zero (padicInt_prime_pow_ne_zero (p := p) c)⟩ * r
  refine ⟨r', ?_⟩
  rw [Submonoid.smul_def]
  change (((p : ℤ_[p]) ^ c) * (r : ℤ_[p])) •
    Submodule.Quotient.mk (p := LinearMap.range ((Submodule.torsion ℤ_[p] H₁).mkQ.comp ch))
      (Submodule.Quotient.mk (p := Submodule.torsion ℤ_[p] H₁) h) = 0
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨ψ u, by rw [LinearMap.comp_apply, Submodule.mkQ_apply, hcomm u, mul_smul, ← hu]⟩

/-- If $f : K \to H_1$ has $\mathbb{Z}_p$-torsion cokernel, then $f_{\mathbb{Q}_p}$ is
surjective. -/
theorem surjective_baseChange_padic_of_isTorsion_coker
    (f : K →ₗ[ℤ_[p]] H₁) (htors : Module.IsTorsion ℤ_[p] (H₁ ⧸ LinearMap.range f)) :
    Function.Surjective (f.baseChange ℚ_[p]) := fun z ↦ by
  change z ∈ LinearMap.range (f.baseChange ℚ_[p])
  refine TensorProduct.inductionOn z ?_ (fun _ _ hx hy ↦ add_mem hx hy)
  intro q h
  obtain ⟨r, hr⟩ := @htors (Submodule.Quotient.mk h)
  rw [Submonoid.smul_def] at hr
  obtain ⟨k, hk⟩ : (r : ℤ_[p]) • h ∈ LinearMap.range f := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]; exact hr
  have hr_cast_ne : algebraMap ℤ_[p] ℚ_[p] (r : ℤ_[p]) ≠ 0 := fun h0 ↦
    nonZeroDivisors.ne_zero r.2 (IsFractionRing.injective ℤ_[p] ℚ_[p] (by rw [h0, map_zero]))
  refine ⟨(q * (algebraMap ℤ_[p] ℚ_[p] (r : ℤ_[p]))⁻¹) ⊗ₜ[ℤ_[p]] k, ?_⟩
  rw [LinearMap.baseChange_tmul, hk, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    Algebra.smul_def, mul_comm (algebraMap ℤ_[p] ℚ_[p] (r : ℤ_[p])), mul_assoc,
    inv_mul_cancel₀ hr_cast_ne, mul_one]

/-- If $f : K \to H_1$ has $p$-power torsion cokernel, then $f_{\mathbb{Q}_p}$ is surjective. -/
theorem surjective_baseChange_padic_of_pPowerTorsion_coker (f : K →ₗ[ℤ_[p]] H₁)
    (htors : ∀ y : H₁ ⧸ LinearMap.range f, ∃ n : ℕ, ((p : ℤ_[p]) ^ n) • y = 0) :
    Function.Surjective (f.baseChange ℚ_[p]) :=
  surjective_baseChange_padic_of_isTorsion_coker f (isTorsion_padicInt_of_pPowerTorsion htors)

/-- If $f : K \to H_1$ has finite cokernel, then $f_{\mathbb{Q}_p}$ is surjective. -/
theorem surjective_baseChange_padic_of_finite_coker
    (f : K →ₗ[ℤ_[p]] H₁) [Finite (H₁ ⧸ LinearMap.range f)] :
    Function.Surjective (f.baseChange ℚ_[p]) :=
  surjective_baseChange_padic_of_isTorsion_coker f
    (isTorsion_padicInt_of_finite (H₁ ⧸ LinearMap.range f))

/-- **$\mathbb{Q}_p$-Surjectivity of Soulé's Chern Character**: under the hypotheses of
`finite_coker_chern`, $\mathrm{ch}_{\mathbb{Q}_p}$ is surjective. -/
theorem surjective_chern_baseChange_padic (c : ℕ) [Module.Finite ℤ_[p] U] [Finite H₂Inv]
    (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u) :
    Function.Surjective (ch.baseChange ℚ_[p]) := by
  have : Finite (H₁ ⧸ LinearMap.range ch) := finite_coker_chern ι π ψ ch c hπ hex hcomm
  exact surjective_baseChange_padic_of_finite_coker ch

end SurjectivityAndBaseChange

/-! ### 4. Soulé's Rank/Torsion Control and Degree-$2$ Surjectivity -/

section RankControlAndDegreeTwo

variable {p : ℕ} [Fact p.Prime]

/-- A finitely generated $\mathbb{Z}_p$-module is finite iff it is $\mathbb{Z}_p$-torsion. -/
theorem finite_iff_isTorsion_of_finite_padicInt
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [Module.Finite ℤ_[p] M] :
    Finite M ↔ Module.IsTorsion ℤ_[p] M := by
  refine ⟨fun _ ↦ isTorsion_padicInt_of_finite M, fun htors ↦ ?_⟩
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := ℤ_[p]) (M := M)
  let f : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] M := Fintype.linearCombination ℤ_[p] v
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  have hpow : ∀ i : Fin n, ∃ k : ℕ, ((p : ℤ_[p]) ^ k) • v i = 0 := by
    intro i
    obtain ⟨r, hr⟩ := @htors (v i)
    rw [Submonoid.smul_def] at hr
    obtain ⟨b, hb⟩ := PadicInt.dvd_pow_valuation (nonZeroDivisors.ne_zero r.2)
    exact ⟨(r : ℤ_[p]).valuation, by rw [hb, mul_comm, mul_smul, hr, smul_zero]⟩
  choose k hk using hpow
  let c : ℕ := Finset.univ.sup k
  have hann : ∀ m : M, ((p : ℤ_[p]) ^ c) • m = 0 := by
    intro m
    obtain ⟨a, rfl⟩ := hf m
    rw [Fintype.linearCombination_apply, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [smul_comm]
    have hle : k i ≤ c := Finset.le_sup (f := k) (Finset.mem_univ i)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, pow_add, mul_comm, mul_smul, hk i, smul_zero, smul_zero]
  have hbot : (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] M) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro m hm
    rw [Submodule.mem_smul_pointwise_iff_exists] at hm
    rcases hm with ⟨x, -, rfl⟩
    exact hann x
  have : Finite (M ⧸ (p ^ c : ℤ_[p]) • (⊤ : Submodule ℤ_[p] M)) :=
    finite_quotSMulTop_pow_prime_of_finite M c
  exact Finite.of_equiv _ (Submodule.quotEquivOfEqBot _ hbot).toEquiv

/-- For any $\mathbb{Z}_p$-module $M$, $\mathbb{Q}_p \otimes_{\mathbb{Z}_p} M$ vanishes iff $M$
is $\mathbb{Z}_p$-torsion. -/
theorem subsingleton_baseChange_padic_iff_isTorsion
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] :
    Subsingleton (ℚ_[p] ⊗[ℤ_[p]] M) ↔ Module.IsTorsion ℤ_[p] M := by
  constructor
  · intro _ m
    let S := nonZeroDivisors ℤ_[p]
    let eAlg : Localization S ≃ₐ[ℤ_[p]] ℚ_[p] :=
      IsLocalization.algEquiv S (Localization S) ℚ_[p]
    let eLoc : LocalizedModule S M ≃ₗ[ℤ_[p]] ℚ_[p] ⊗[ℤ_[p]] M :=
      ((LocalizedModule.equivTensorProduct S M).restrictScalars ℤ_[p]).trans
        (TensorProduct.congr eAlg.toLinearEquiv (LinearEquiv.refl ℤ_[p] M))
    have hzero : LocalizedModule.mk m (1 : S) = LocalizedModule.mk (0 : M) (1 : S) :=
      eLoc.injective (Subsingleton.elim _ _)
    rw [LocalizedModule.mk_eq] at hzero
    rcases hzero with ⟨r, hr⟩
    exact ⟨r, by simpa only [one_smul, smul_zero] using hr⟩
  · intro htors
    refine subsingleton_iff.mpr fun x y ↦ ?_
    have hzero : ∀ z : ℚ_[p] ⊗[ℤ_[p]] M, z = 0 := fun z ↦ by
      refine TensorProduct.inductionOn z ?_ (fun a b ha hb ↦ by rw [ha, hb, add_zero])
      intro q m
      obtain ⟨r, hr⟩ := @htors m
      rw [Submonoid.smul_def] at hr
      have hr_cast_ne : algebraMap ℤ_[p] ℚ_[p] (r : ℤ_[p]) ≠ 0 := fun h0 ↦
        nonZeroDivisors.ne_zero r.2 (IsFractionRing.injective ℤ_[p] ℚ_[p] (by rw [h0, map_zero]))
      calc q ⊗ₜ[ℤ_[p]] m
          = ((q * (algebraMap ℤ_[p] ℚ_[p] (r : ℤ_[p]))⁻¹) *
              algebraMap ℤ_[p] ℚ_[p] (r : ℤ_[p])) ⊗ₜ[ℤ_[p]] m := by
              rw [mul_assoc, inv_mul_cancel₀ hr_cast_ne, mul_one]
        _ = (q * (algebraMap ℤ_[p] ℚ_[p] (r : ℤ_[p]))⁻¹) ⊗ₜ[ℤ_[p]] ((r : ℤ_[p]) • m) := by
              rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
        _ = 0 := by rw [hr, TensorProduct.tmul_zero]
    rw [hzero x, hzero y]

variable {U : Type u} {H₁ : Type w} {H₂Inv : Type z}
variable [AddCommGroup U] [Module ℤ_[p] U]
variable [AddCommGroup H₁] [Module ℤ_[p] H₁] [AddCommGroup H₂Inv] [Module ℤ_[p] H₂Inv]
variable (ι : U →ₗ[ℤ_[p]] H₁) (π : H₁ →ₗ[ℤ_[p]] H₂Inv)

private lemma module_finite_of_injective_padicInt
    [Module.Finite ℤ_[p] H₁] (hι : Function.Injective ι) : Module.Finite ℤ_[p] U := by
  have : Module.Finite ℤ_[p] (LinearMap.range ι) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (LinearMap.range ι))
  exact Module.Finite.equiv (LinearEquiv.ofInjective ι hι).symm

/-- Additivity of $\mathbb{Q}_p$-dimension across a short exact sequence of finitely generated
$\mathbb{Z}_p$-modules. -/
theorem finrank_baseChange_padic_add_of_shortExact [Module.Finite ℤ_[p] H₁]
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] U) + Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] H₂Inv) =
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] H₁) := by
  have : Module.Flat ℤ_[p] ℚ_[p] := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])
  have : Module.Finite ℤ_[p] U := module_finite_of_injective_padicInt ι hι
  have : Module.Finite ℤ_[p] H₂Inv := Module.Finite.of_surjective π hπ
  have hι_inj : Function.Injective (ι.baseChange ℚ_[p]) :=
    Module.Flat.lTensor_preserves_injective_linearMap ι hι
  have hπ_surj : Function.Surjective (π.baseChange ℚ_[p]) :=
    LinearMap.baseChange_surjective ℚ_[p] hπ
  have hker_eq : LinearMap.ker (π.baseChange ℚ_[p]) = LinearMap.range (ι.baseChange ℚ_[p]) :=
    LinearMap.exact_iff.mp (Module.Flat.lTensor_exact ℚ_[p] hex)
  have hnull := LinearMap.finrank_range_add_finrank_ker (π.baseChange ℚ_[p])
  have h1 : Module.finrank ℚ_[p] (LinearMap.range (π.baseChange ℚ_[p])) =
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] H₂Inv) := by
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top]
  have h2 : Module.finrank ℚ_[p] (LinearMap.ker (π.baseChange ℚ_[p])) =
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] U) := by
    rw [hker_eq]
    exact (LinearEquiv.ofInjective (ι.baseChange ℚ_[p]) hι_inj).symm.finrank_eq
  rw [h1, h2, add_comm] at hnull
  exact hnull

/-- Equivalence between finiteness and $\mathbb{Z}_p$-torsion for $H_2^{\mathrm{inv}}$. -/
theorem finite_invariants_iff_isTorsion [Module.Finite ℤ_[p] H₁] (hπ : Function.Surjective π) :
    Finite H₂Inv ↔ Module.IsTorsion ℤ_[p] H₂Inv := by
  have : Module.Finite ℤ_[p] H₂Inv := Module.Finite.of_surjective π hπ
  exact finite_iff_isTorsion_of_finite_padicInt H₂Inv

/-- Equivalence between $H_2^{\mathrm{inv}}$ being $\mathbb{Z}_p$-torsion and equality of
$\mathbb{Q}_p$-ranks. -/
theorem isTorsion_invariants_iff_rank_eq [Module.Finite ℤ_[p] H₁]
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    Module.IsTorsion ℤ_[p] H₂Inv ↔
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] U) = Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] H₁) := by
  have : Module.Finite ℤ_[p] H₂Inv := Module.Finite.of_surjective π hπ
  have hadd := finrank_baseChange_padic_add_of_shortExact ι π hι hπ hex
  rw [← subsingleton_baseChange_padic_iff_isTorsion, ← Module.finrank_zero_iff (R := ℚ_[p])]
  constructor <;> intro h <;> omega

/-- Soulé's rank/torsion control: finiteness of $H_2^{\mathrm{inv}}$ is equivalent to equality of
$\mathbb{Q}_p$-ranks. -/
theorem finite_invariants_iff_rank_eq [Module.Finite ℤ_[p] H₁]
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π) :
    Finite H₂Inv ↔
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] U) = Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] H₁) :=
  (finite_invariants_iff_isTorsion π hπ).trans (isTorsion_invariants_iff_rank_eq ι π hι hπ hex)

/-- Direct rank-equality criterion for finiteness of $H_2^{\mathrm{inv}}$. -/
theorem finite_invariants_of_rank_eq [Module.Finite ℤ_[p] H₁]
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hrank : Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] U) =
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] H₁)) :
    Finite H₂Inv :=
  (finite_invariants_iff_rank_eq ι π hι hπ hex).mpr hrank

/-- If $H_1 / \mathrm{im}(\iota)$ is finite, then $H_2^{\mathrm{inv}}$ is finite. -/
theorem finite_invariants_of_finite_quotient
    (hπ : Function.Surjective π) (hex : Function.Exact ι π) [Finite (H₁ ⧸ LinearMap.range ι)] :
    Finite H₂Inv := by
  have hker : LinearMap.ker π = LinearMap.range ι := LinearMap.exact_iff.mp hex
  exact Finite.of_equiv _
    ((Submodule.quotEquivOfEq (LinearMap.range ι) (LinearMap.ker π) hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective π hπ)).toEquiv

/-- Surjectivity of $\mathrm{ch}_2 : K_2 \to H_2^{\mathrm{cont}}$ from Tate-descent isomorphism
$e_2 : H_{2,\mathrm{Iw},\mathrm{coinv}} \simeq H_2^{\mathrm{cont}}$ and surjective lifting
$q_2$. -/
theorem surjective_chern_h2_of_tate_descent
    {H₂IwCoinv : Type u} {H₂Cont : Type v} {K₂Lift : Type w} {K₂ : Type z}
    [AddCommGroup H₂IwCoinv] [Module ℤ_[p] H₂IwCoinv] [AddCommGroup H₂Cont] [Module ℤ_[p] H₂Cont]
    [AddCommGroup K₂Lift] [Module ℤ_[p] K₂Lift] [AddCommGroup K₂] [Module ℤ_[p] K₂]
    (e₂ : H₂IwCoinv ≃ₗ[ℤ_[p]] H₂Cont) (ψ₂ : K₂Lift →ₗ[ℤ_[p]] K₂)
    (ch₂ : K₂ →ₗ[ℤ_[p]] H₂Cont) (q₂ : K₂Lift →ₗ[ℤ_[p]] H₂IwCoinv)
    (hq₂ : Function.Surjective q₂) (hcomm : ∀ x : K₂Lift, ch₂ (ψ₂ x) = e₂ (q₂ x)) :
    Function.Surjective ch₂ := fun y ↦ by
  obtain ⟨x, hx⟩ := hq₂ (e₂.symm y)
  exact ⟨ψ₂ x, by rw [hcomm x, hx, e₂.apply_symm_apply]⟩

/-- Automatic surjectivity of any $\mathrm{ch}_2 : K_2 \to H_2^{\mathrm{cont}}$ whenever
$H_{2,\mathrm{Iw},\mathrm{coinv}}$ is trivial. -/
theorem surjective_chern_h2_of_subsingleton
    {H₂IwCoinv : Type u} {H₂Cont : Type v} {K₂ : Type z}
    [AddCommGroup H₂IwCoinv] [Module ℤ_[p] H₂IwCoinv] [AddCommGroup H₂Cont] [Module ℤ_[p] H₂Cont]
    [AddCommGroup K₂] [Module ℤ_[p] K₂] (e₂ : H₂IwCoinv ≃ₗ[ℤ_[p]] H₂Cont)
    [Subsingleton H₂IwCoinv] (ch₂ : K₂ →ₗ[ℤ_[p]] H₂Cont) :
    Function.Surjective ch₂ := by
  have : Subsingleton H₂Cont := e₂.symm.injective.subsingleton
  exact fun y ↦ ⟨0, Subsingleton.elim _ y⟩

end RankControlAndDegreeTwo

/-! ### 5. Bridge to Soulé's Bounded-Torsion Serre Class and Sharpness -/

section SerreClassBridge

variable {p : ℕ} [Fact p.Prime]

/-- Every finite $\mathbb{Z}_p$-module $M$ is annihilated by $p^{v_p(|M|)}$. -/
theorem pow_prime_nsmul_eq_zero_of_finite_padicInt
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [Finite M] (x : M) :
    (p ^ padicValNat p (Nat.card M)) • x = 0 := by
  have ha0 : ((Nat.card M : ℕ) : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨b, hb⟩ := PadicInt.dvd_pow_valuation ha0
  rw [PadicInt.valuation_natCast] at hb
  have hcard : ((Nat.card M : ℕ) : ℤ_[p]) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    have : Fintype M := Fintype.ofFinite M
    rw [Nat.card_eq_fintype_card]
    exact card_nsmul_eq_zero
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow, hb, mul_comm, mul_smul, hcard, smul_zero]

/-- Every finite $\mathbb{Z}_p$-module belongs to $\mathcal{S}_n$ whenever $p = 2$ or $p < n$. -/
theorem isInSouleSerreClass_of_finite_padicInt {n : ℕ} (hp : p = 2 ∨ p < n)
    (M : Type*) [AddCommGroup M] [Module ℤ_[p] M] [Finite M] :
    AddCommGroup.IsInSouleSerreClass n M := by
  rw [AddCommGroup.isInSouleSerreClass_iff_exists_pos_nat]
  refine ⟨p ^ padicValNat p (Nat.card M),
    Nat.pos_of_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
    fun q hq hdvd ↦ ?_, fun x ↦ pow_prime_nsmul_eq_zero_of_finite_padicInt M x⟩
  have hqp : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq (Fact.out : p.Prime)).mp (hq.dvd_of_dvd_pow hdvd)
  rwa [hqp]

/-- Under the hypotheses of `finite_coker_chern`, $H_1 / \mathrm{im}(\mathrm{ch})$ belongs to
Soulé's Serre class $\mathcal{S}_n$ whenever $p = 2$ or $p < n$. -/
theorem isInSouleSerreClass_coker_chern
    {U : Type u} {K : Type v} {H₁ : Type w} {H₂Inv : Type z}
    [AddCommGroup U] [Module ℤ_[p] U] [AddCommGroup K] [Module ℤ_[p] K]
    [AddCommGroup H₁] [Module ℤ_[p] H₁] [AddCommGroup H₂Inv] [Module ℤ_[p] H₂Inv]
    (ι : U →ₗ[ℤ_[p]] H₁) (π : H₁ →ₗ[ℤ_[p]] H₂Inv)
    (ψ : U →ₗ[ℤ_[p]] K) (ch : K →ₗ[ℤ_[p]] H₁) (c : ℕ)
    [Module.Finite ℤ_[p] U] [Finite H₂Inv] (hπ : Function.Surjective π)
    (hex : Function.Exact ι π) (hcomm : ∀ u : U, ch (ψ u) = (p ^ c : ℤ_[p]) • ι u)
    {n : ℕ} (hp : p = 2 ∨ p < n) :
    AddCommGroup.IsInSouleSerreClass n (H₁ ⧸ LinearMap.range ch) := by
  have : Finite (H₁ ⧸ LinearMap.range ch) := finite_coker_chern ι π ψ ch c hπ hex hcomm
  exact isInSouleSerreClass_of_finite_padicInt hp (H₁ ⧸ LinearMap.range ch)

/-- Sharpness: for any odd prime $p$ and $n \le p$, $\mathbb{Z}/p\mathbb{Z} \notin
\mathcal{S}_n$. -/
theorem not_isInSouleSerreClass_zmod_of_le {n : ℕ} (hp2 : p ≠ 2) (hn : n ≤ p) :
    ¬ AddCommGroup.IsInSouleSerreClass n (ZMod p) := by
  rw [AddCommGroup.isInSouleSerreClass_iff_exists_pos_nat]
  rintro ⟨m, -, hpr, hann⟩
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp
    (by simpa only [nsmul_eq_mul, mul_one] using hann (1 : ZMod p))
  rcases hpr p Fact.out hdvd with rfl | hlt
  · exact hp2 rfl
  · omega

/-- Irregular-prime sharpness witness: $\mathbb{Z}/37\mathbb{Z} \notin \mathcal{S}_{37}$. -/
theorem not_isInSouleSerreClass_37_zmod_37 : ¬ AddCommGroup.IsInSouleSerreClass 37 (ZMod 37) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact not_isInSouleSerreClass_zmod_of_le (p := 37) (by decide) (le_refl 37)

/-- Irregular-prime positive witness: $\mathbb{Z}/37\mathbb{Z} \in \mathcal{S}_{38}$. -/
theorem isInSouleSerreClass_38_zmod_37 : AddCommGroup.IsInSouleSerreClass 38 (ZMod 37) := by
  have : Fact (Nat.Prime 37) := ⟨by decide⟩
  rw [AddCommGroup.isInSouleSerreClass_iff_exists_pos_nat]
  refine ⟨37, by decide, fun q hq hdvd ↦ ?_,
    fun x ↦ by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩
  have hq37 : q = 37 := (Nat.prime_dvd_prime_iff_eq hq (Fact.out : Nat.Prime 37)).mp hdvd
  right; omega

end SerreClassBridge

/-! ### 6. Instantiated Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Scoped $\mathbb{Z}_p$-module structure on $\mathbb{Z}/p\mathbb{Z}$ via reduction mod $p$. -/
noncomputable scoped instance instModulePadicIntZMod (p : ℕ) [Fact p.Prime] :
    Module ℤ_[p] (ZMod p) :=
  Module.compHom (ZMod p) PadicInt.toZMod

/-- **Witness 1 (Regular exact-surjective case)**: $U = K = H_1 = \mathbb{Z}_p$,
$H_2^{\mathrm{inv}} = 0$, $c = 0$, $\iota = \psi = \mathrm{ch} = \mathrm{id}$. -/
noncomputable def regularDescentWitness (p : ℕ) [Fact p.Prime] :
    SouleChernDescent p ℤ_[p] ℤ_[p] ℤ_[p] PUnit.{1} where
  ι := LinearMap.id
  π := 0
  ψ := LinearMap.id
  ch := LinearMap.id
  c := 0
  ι_injective := Function.injective_id
  π_surjective := fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  exact_ι_π := fun x ↦ ⟨fun _ ↦ ⟨x, rfl⟩, fun _ ↦ rfl⟩
  comm := fun u ↦ by simp

/-- Verification of Witness 1: surjective $\mathrm{ch}$, trivial cokernel, and surjective
$\mathrm{ch}_{\mathbb{Q}_p}$. -/
theorem regularDescentWitness_properties (p : ℕ) [Fact p.Prime] :
    Function.Surjective (regularDescentWitness p).ch ∧
      Subsingleton (ℤ_[p] ⧸ LinearMap.range (regularDescentWitness p).ch) ∧
      Function.Surjective ((regularDescentWitness p).ch.baseChange ℚ_[p]) := by
  let D := regularDescentWitness p
  refine ⟨surjective_chern_of_subsingleton_inv D.ι D.π D.ψ D.ch D.c rfl D.exact_ι_π D.comm,
    subsingleton_iff.mpr fun a b ↦ ?_,
    surjective_chern_baseChange_padic D.ι D.π D.ψ D.ch D.c D.π_surjective D.exact_ι_π D.comm⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq]
  exact ⟨x - y, rfl⟩

/-- **Witness 2 (Irregular nontrivial finite-cokernel case)**: $U = K = \mathbb{Z}_p$,
$H_1 = \mathbb{Z}_p \times \mathbb{Z}/p\mathbb{Z}$, $H_2^{\mathrm{inv}} = \mathbb{Z}/p\mathbb{Z}$,
$c = 1$, $\mathrm{ch}(k) = (p k, 0)$. -/
noncomputable def irregularDescentWitness (p : ℕ) [Fact p.Prime] :
    SouleChernDescent p ℤ_[p] ℤ_[p] (ℤ_[p] × ZMod p) (ZMod p) where
  ι := LinearMap.inl ℤ_[p] ℤ_[p] (ZMod p)
  π := LinearMap.snd ℤ_[p] ℤ_[p] (ZMod p)
  ψ := LinearMap.id
  ch := (LinearMap.inl ℤ_[p] ℤ_[p] (ZMod p)).comp (LinearMap.lsmul ℤ_[p] ℤ_[p] (p : ℤ_[p]))
  c := 1
  ι_injective := fun _ _ h ↦ (Prod.mk.inj h).1
  π_surjective := fun y ↦ ⟨(0, y), rfl⟩
  exact_ι_π := fun ⟨x, y⟩ ↦
    ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, hu⟩ ↦ (Prod.mk.inj hu).2.symm⟩
  comm := fun u ↦ by ext <;> simp

/-- Witness 2 has cokernel cardinality exactly $p^2$. -/
theorem irregularDescentWitness_natCard (p : ℕ) [Fact p.Prime] :
    Nat.card ((ℤ_[p] × ZMod p) ⧸ LinearMap.range (irregularDescentWitness p).ch) = p ^ 2 := by
  let φ : (ℤ_[p] × ZMod p) →ₗ[ℤ_[p]] (ZMod p × ZMod p) :=
    { toFun := fun xy ↦ (PadicInt.toZMod xy.1, xy.2)
      map_add' := fun a b ↦ by ext <;> simp
      map_smul' := fun r a ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
        exact Prod.ext (map_mul PadicInt.toZMod r a.1) rfl }
  have hsurj : Function.Surjective φ := fun ⟨a, b⟩ ↦
    ⟨((a.val : ℤ_[p]), b), Prod.ext (by
      change PadicInt.toZMod (a.val : ℤ_[p]) = a
      rw [map_natCast, ZMod.natCast_zmod_val]) rfl⟩
  have hker : LinearMap.ker φ = LinearMap.range (irregularDescentWitness p).ch := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, irregularDescentWitness,
      LinearMap.comp_apply, LinearMap.lsmul_apply, LinearMap.inl_apply]
    change (PadicInt.toZMod x, y) = (0, 0) ↔ ∃ k : ℤ_[p], ((p : ℤ_[p]) * k, (0 : ZMod p)) = (x, y)
    simp only [Prod.mk.injEq]
    refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨k, h1, h2⟩ ↦
      ⟨(PadicInt.toZMod_eq_zero_iff_dvd x).mpr ⟨k, h1.symm⟩, h2.symm⟩⟩
    obtain ⟨k, hk⟩ := (PadicInt.toZMod_eq_zero_iff_dvd x).mp hx
    exact ⟨k, hk.symm, hy.symm⟩
  let e : ((ℤ_[p] × ZMod p) ⧸ LinearMap.range (irregularDescentWitness p).ch) ≃ₗ[ℤ_[p]]
      (ZMod p × ZMod p) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (LinearMap.quotKerEquivOfSurjective φ hsurj)
  rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, sq]

/-- Verification of Witness 2: finite cokernel of cardinality $p^2$, non-surjective $\mathrm{ch}$,
surjective $\mathrm{ch}_{\mathbb{Q}_p}$, and cokernel in $\mathcal{S}_{p+1}$. -/
theorem irregularDescentWitness_properties (p : ℕ) [Fact p.Prime] :
    Finite ((ℤ_[p] × ZMod p) ⧸ LinearMap.range (irregularDescentWitness p).ch) ∧
      Nat.card ((ℤ_[p] × ZMod p) ⧸ LinearMap.range (irregularDescentWitness p).ch) = p ^ 2 ∧
      ¬ Function.Surjective (irregularDescentWitness p).ch ∧
      Function.Surjective ((irregularDescentWitness p).ch.baseChange ℚ_[p]) ∧
      AddCommGroup.IsInSouleSerreClass (p + 1)
        ((ℤ_[p] × ZMod p) ⧸ LinearMap.range (irregularDescentWitness p).ch) := by
  let D := irregularDescentWitness p
  refine ⟨D.finite_coker_chern, irregularDescentWitness_natCard p, fun hsurj ↦ ?_,
    surjective_chern_baseChange_padic D.ι D.π D.ψ D.ch D.c D.π_surjective D.exact_ι_π D.comm,
    isInSouleSerreClass_coker_chern D.ι D.π D.ψ D.ch D.c D.π_surjective D.exact_ι_π D.comm
      (Or.inr (Nat.lt_succ_self p))⟩
  obtain ⟨_, hk⟩ := hsurj (0, (1 : ZMod p))
  exact zero_ne_one (Prod.mk.inj hk).2

/-- **Witness 3 (Split torsion-free quotient surjectivity at $c = 0$)**:
$U = K = \mathbb{Z}_p$, $H_1 = \mathbb{Z}_p \times \mathbb{Z}/p\mathbb{Z}$,
$H_2^{\mathrm{inv}} = \mathbb{Z}/p\mathbb{Z}$, $c = 0$, $\mathrm{ch}(k) = (k, 0)$. -/
noncomputable def splitTorsionDescentWitness (p : ℕ) [Fact p.Prime] :
    SouleChernDescent p ℤ_[p] ℤ_[p] (ℤ_[p] × ZMod p) (ZMod p) where
  ι := LinearMap.inl ℤ_[p] ℤ_[p] (ZMod p)
  π := LinearMap.snd ℤ_[p] ℤ_[p] (ZMod p)
  ψ := LinearMap.id
  ch := LinearMap.inl ℤ_[p] ℤ_[p] (ZMod p)
  c := 0
  ι_injective := fun _ _ h ↦ (Prod.mk.inj h).1
  π_surjective := fun y ↦ ⟨(0, y), rfl⟩
  exact_ι_π := fun ⟨x, y⟩ ↦
    ⟨fun hy ↦ ⟨x, Prod.ext rfl hy.symm⟩, fun ⟨_, hu⟩ ↦ (Prod.mk.inj hu).2.symm⟩
  comm := fun u ↦ by ext <;> simp

/-- Witness 3 is not surjective onto $H_1$, yet is surjective onto $H_1 / H_{1,\mathrm{tors}}$. -/
theorem splitTorsionDescentWitness_properties (p : ℕ) [Fact p.Prime] :
    ¬ Function.Surjective (splitTorsionDescentWitness p).ch ∧
      Function.Surjective
        ((Submodule.torsion ℤ_[p] (ℤ_[p] × ZMod p)).mkQ.comp
          (splitTorsionDescentWitness p).ch) := by
  let D := splitTorsionDescentWitness p
  refine ⟨fun hsurj ↦ ?_,
    surjective_chern_to_torsionFreeQuotient_of_split_finite D.ι D.π D.ψ D.ch D.c rfl
      D.exact_ι_π D.comm ⟨LinearMap.inr ℤ_[p] ℤ_[p] (ZMod p), fun _ ↦ rfl⟩⟩
  obtain ⟨_, hk⟩ := hsurj (0, (1 : ZMod p))
  exact zero_ne_one (Prod.mk.inj hk).2

/-- **Sharpness Witness 4 (Non-split $c = 0$ with $H_2^{\mathrm{inv}} = \mathbb{Z}/p\mathbb{Z}$)**:
for $0 \to \mathbb{Z}_p \xrightarrow{\cdot p} \mathbb{Z}_p \to \mathbb{Z}/p\mathbb{Z} \to 0$ with
$\mathrm{ch}(k) = p k$, the map $K \to H_1 / H_{1,\mathrm{tors}}$ is **not** surjective. -/
theorem nonSplitTorsionDescent_not_surjective_torsionFreeQuotient (p : ℕ) [Fact p.Prime] :
    let ch : ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p] := LinearMap.lsmul ℤ_[p] ℤ_[p] (p : ℤ_[p])
    ¬ Function.Surjective ((Submodule.torsion ℤ_[p] ℤ_[p]).mkQ.comp ch) := by
  intro ch hsurj
  obtain ⟨k, hk⟩ := hsurj (Submodule.Quotient.mk (1 : ℤ_[p]))
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hk
  rcases hk with ⟨r, hr⟩
  have hzero : (p : ℤ_[p]) * k - 1 = 0 :=
    (mul_eq_zero.mp hr).resolve_left (nonZeroDivisors.ne_zero r.2)
  have h01 : PadicInt.toZMod (1 : ℤ_[p]) = 0 :=
    (PadicInt.toZMod_eq_zero_iff_dvd 1).mpr ⟨k, (sub_eq_zero.mp hzero).symm⟩
  rw [map_one] at h01
  exact one_ne_zero h01

end Witnesses

end PaperLib.Iwasawa.SouleCokernel
