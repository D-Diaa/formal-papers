/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenBrumerSinnott
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFittingChar
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGaloisBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGaloisDescent
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenGreenbergBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenPseudoNull
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.FittingIdeal.Prod
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Prime-to-$\ell$ Subextension Transfer of Iwasawa Invariants and Odd-Character Eigenspaces

Formalizes the functoriality of Iwasawa invariants ($\mu, \lambda, \mathrm{char}, \mathrm{Fitt}_0$)
and odd-character characteristic ideals under finite prime-to-$\ell$ subextensions
$E \le \mathbb{Q}(\zeta_{M_0})$ ($\ell \nmid [\mathbb{Q}(\zeta_{M_0}) : E]$), proved strictly from
standard Lean axioms:

1. **Prime-to-$\ell$ Trace Projector $e_K$ and Exact Direct-Sum Splitting**:
   defines `subextTrTraceIdempotent` $e_K = |K|^{-1} \sum_{k \in K} [k]$ in
   $\Lambda[G_{\mathrm{big}}]$ for any finite subgroup
   $K = \ker(\pi : G_{\mathrm{big}} \twoheadrightarrow G)$ with $|K| \in \Lambda^\times$, proves
   $e_K^2 = e_K$, $[k] e_K = e_K$, $(1 - e_K) e_K = 0$, identifies $e_K \cdot M = M^K$ and
   $(1 - e_K) \cdot M = I_K M$, constructs the exact direct-sum splitting
   $M \simeq_\Lambda M^K \times I_K M$, and constructs the canonical $\Lambda[G]$-linear
   isomorphism $M^K \simeq_{\Lambda[G]} M_K = M / I_K M$.
2. **Functoriality of $(\mathrm{char}, \mathrm{Fitt}_0, \mu, \lambda)$ and Preservation of
   $\mu = 0$ & Pseudo-Null-Freeness**:
   proves that for every finitely generated torsion $\Lambda_{\mathcal{O}}[G_{\mathrm{big}}]$-module
   $M$, $M^K$, $M_K$, and $I_K M$ are finitely generated torsion over $\Lambda_{\mathcal{O}}$ with
   $\mathrm{char}(M) = \mathrm{char}(M^K) \cdot \mathrm{char}(I_K M)$,
   $\mathrm{Fitt}_0(M) = \mathrm{Fitt}_0(M^K) \cdot \mathrm{Fitt}_0(I_K M)$,
   $\mu(M) = \mu(M^K) + \mu(I_K M)$, $\lambda(M) = \lambda(M^K) + \lambda(I_K M)$,
   $\mathrm{charPoly}(M) = \mathrm{charPoly}(M^K) \cdot \mathrm{charPoly}(I_K M)$,
   exact equality of all invariants between $M^K$ and $M_K$, and unconditional downward transfer
   of $\mu = 0$, pseudo-null-freeness, $\mathrm{pd} \le 1$, and $\mathrm{Fitt}_0 = \mathrm{char}$.
3. **Odd-Character Eigenspace Splitting and Inflation/Restriction Isomorphism**:
   lifts characters $\psi : G \to^\times \mathcal{O}^\times$ to $\Lambda_{\mathcal{O}}$-valued
   idempotents $e_\psi \in \Lambda_{\mathcal{O}}[G]$, proves exact minus-part decomposition
   $M^- \simeq_{\Lambda_{\mathcal{O}}} \prod_{\psi \text{ odd}} M_\psi$ with product/sum
   formulas for $\mathrm{char}, \mathrm{Fitt}_0, \mu, \lambda, \mathrm{charPoly}$, and establishes
   the canonical inflation/restriction $\Lambda_{\mathcal{O}}$-linear isomorphisms
   $(M^K)_\psi \simeq_{\Lambda_{\mathcal{O}}} M_{\psi \circ \pi} \simeq_{\Lambda_{\mathcal{O}}}
   (M_K)_\psi$ preserving every Iwasawa invariant on odd-character eigenspaces.
4. **Prime-to-$\ell$ Cyclotomic Subextensions $E \le \mathbb{Q}(\zeta_{M_0})$, Ground Realization,
   and Sharpness**:
   applies the theory directly to intermediate fields $E \le \mathbb{Q}(\zeta_{M_0})$ with
   $\ell \nmid [\mathbb{Q}(\zeta_{M_0}) : E]$, gives zero-hypothesis ground realizations at
   $\ell = 11$ (both on a quadratic subextension $E \le \mathbb{Q}(\zeta_{15})$ of degree $2$
   and on $\mathbb{Z}/4\mathbb{Z} \twoheadrightarrow \mathbb{Z}/2\mathbb{Z}$ over
   $\mathbb{Z}_{11}[i]\llbracket X \rrbracket$), and proves sharpness when $\ell \mid |K|$.

## References

* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapters V, VIII, XI.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapters 10, 13.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) **131** (1990),
  493–540.
-/

public section

noncomputable section

open CategoryTheory IsCyclotomicExtension IsDiscreteValuationRing IsLocalRing PowerSeries Submodule
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
open TauCeti.Iwasawa
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

universe u

/-! ### 1. Prime-to-$\ell$ Trace Projector $e_K$ and Exact Direct-Sum Splitting -/

section TraceProjectorSplitting

variable {G_big G Λ : Type*} [CommGroup G_big] [CommGroup G] [CommRing Λ]

/-- Prime-to-$\ell$ trace idempotent $e_K = |K|^{-1} \sum_{k \in K} [k]$ in
$\Lambda[G_{\mathrm{big}}]$ for a finite subgroup $K \le G_{\mathrm{big}}$ with
$|K| \in \Lambda^\times$. -/
@[expose]
def subextTrTraceIdempotent (K : Subgroup G_big) [Fintype K] (hK : IsUnit (Fintype.card K : Λ)) :
    MonoidAlgebra Λ G_big :=
  ((hK.unit⁻¹ : Λˣ) : Λ) • ∑ k : K, MonoidAlgebra.single (k : G_big) (1 : Λ)

/-- **Algebraic Specification of the Trace Projector $e_K$**:
1. $[k] \cdot e_K = e_K$ for every $k \in K$;
2. $e_K^2 = e_K$, $(1 - e_K)^2 = 1 - e_K$, and $e_K (1 - e_K) = (1 - e_K) e_K = 0$;
3. $(1 - e_K) = -|K|^{-1} \sum_{k \in K} ([k] - 1)$. -/
theorem subextTr_traceIdempotent_spec (K : Subgroup G_big) [Fintype K]
    (hK : IsUnit (Fintype.card K : Λ)) :
    let eK := subextTrTraceIdempotent (Λ := Λ) K hK
    (∀ k ∈ K, MonoidAlgebra.single k (1 : Λ) * eK = eK) ∧
      eK * eK = eK ∧
      (1 - eK) * (1 - eK) = 1 - eK ∧
      eK * (1 - eK) = 0 ∧
      (1 - eK) * eK = 0 ∧
      1 - eK = -(((hK.unit⁻¹ : Λˣ) : Λ) •
        ∑ k : K, (MonoidAlgebra.single (k : G_big) (1 : Λ) - 1)) := by
  dsimp only
  let eK := subextTrTraceIdempotent (Λ := Λ) K hK
  have hmul_k : ∀ k ∈ K, MonoidAlgebra.single k (1 : Λ) * eK = eK := by
    intro k hk
    dsimp only [eK, subextTrTraceIdempotent]
    rw [mul_smul_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (⟨k, hk⟩ : K)) _ _ fun x ↦ ?_
    change MonoidAlgebra.single k (1 : Λ) * MonoidAlgebra.single (x : G_big) (1 : Λ) =
      MonoidAlgebra.single (k * (x : G_big)) (1 : Λ)
    rw [MonoidAlgebra.single_mul_single, one_mul]
  have hidem : eK * eK = eK := by
    calc eK * eK
        = (((hK.unit⁻¹ : Λˣ) : Λ) • ∑ k : K, MonoidAlgebra.single (k : G_big) (1 : Λ)) * eK := rfl
      _ = ((hK.unit⁻¹ : Λˣ) : Λ) • ∑ k : K, (MonoidAlgebra.single (k : G_big) (1 : Λ) * eK) := by
          rw [smul_mul_assoc, Finset.sum_mul]
      _ = ((hK.unit⁻¹ : Λˣ) : Λ) • ∑ _k : K, eK := by
          congr 1
          exact Finset.sum_congr rfl fun k _ ↦ hmul_k k.1 k.2
      _ = ((hK.unit⁻¹ : Λˣ) : Λ) • ((Fintype.card K : Λ) • eK) := by
          rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      _ = (((hK.unit⁻¹ : Λˣ) : Λ) * (Fintype.card K : Λ)) • eK := by rw [smul_smul]
      _ = (1 : Λ) • eK := by rw [hK.val_inv_mul]
      _ = eK := one_smul _ _
  have hcomp_idem : (1 - eK) * (1 - eK) = 1 - eK := by
    calc (1 - eK) * (1 - eK) = 1 - eK - eK + eK * eK := by ring
      _ = 1 - eK - eK + eK := by rw [hidem]
      _ = 1 - eK := by ring
  have horth1 : eK * (1 - eK) = 0 := by
    calc eK * (1 - eK) = eK - eK * eK := by ring
      _ = eK - eK := by rw [hidem]
      _ = 0 := sub_self _
  have horth2 : (1 - eK) * eK = 0 := by rw [mul_comm, horth1]
  have haug_form : 1 - eK = -(((hK.unit⁻¹ : Λˣ) : Λ) •
      ∑ k : K, (MonoidAlgebra.single (k : G_big) (1 : Λ) - 1)) := by
    have hsum : ∑ k : K, (MonoidAlgebra.single (k : G_big) (1 : Λ) - 1) =
        (∑ k : K, MonoidAlgebra.single (k : G_big) (1 : Λ)) -
          (Fintype.card K : Λ) • (1 : MonoidAlgebra Λ G_big) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_sub, smul_smul, hK.val_inv_mul, one_smul]
    change 1 - eK = -(eK - 1)
    ring
  exact ⟨hmul_k, hidem, hcomp_idem, horth1, horth2, haug_form⟩

/-- Idempotence of the trace projector $e_K \cdot e_K = e_K$. -/
@[simp]
theorem subextTr_traceIdempotent_mul_self (K : Subgroup G_big) [Fintype K]
    (hK : IsUnit (Fintype.card K : Λ)) :
    subextTrTraceIdempotent (Λ := Λ) K hK * subextTrTraceIdempotent (Λ := Λ) K hK =
      subextTrTraceIdempotent (Λ := Λ) K hK :=
  (subextTr_traceIdempotent_spec (Λ := Λ) K hK).2.1

variable {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra Λ G_big) M]
  [Module Λ M] [IsScalarTower Λ (MonoidAlgebra Λ G_big) M]

/-- **Characterization of $K$-Invariants and the Augmentation Submodule via $e_K$**:
when $|K| \in \Lambda^\times$ for $K = \ker(\pi : G_{\mathrm{big}} \to G)$:
1. $x \in M^K \iff e_K \cdot x = x$;
2. $x \in I_K M \iff e_K \cdot x = 0 \iff (1 - e_K) \cdot x = x$;
3. for every $x \in M$, $e_K \cdot x \in M^K$ and $(1 - e_K) \cdot x \in I_K M$. -/
theorem subextTr_invariants_and_augSubmodule_iff (π : G_big →* G) [Fintype π.ker]
    (hK : IsUnit (Fintype.card π.ker : Λ)) :
    let eK := subextTrTraceIdempotent (Λ := Λ) π.ker hK
    (∀ x : M, x ∈ galDescentInvariants (𝒪 := Λ) π M ↔ eK • x = x) ∧
      (∀ x : M, x ∈ galDescentAugSubmodule (𝒪 := Λ) π M ↔ eK • x = 0) ∧
      (∀ x : M, eK • x ∈ galDescentInvariants (𝒪 := Λ) π M) ∧
      (∀ x : M, (1 - eK) • x ∈ galDescentAugSubmodule (𝒪 := Λ) π M) := by
  dsimp only
  let eK := subextTrTraceIdempotent (Λ := Λ) π.ker hK
  obtain ⟨hmul_k, -, -, -, -, haug_form⟩ :=
    subextTr_traceIdempotent_spec (Λ := Λ) π.ker hK
  have hmem_inv_eK : ∀ x : M, eK • x ∈ galDescentInvariants (𝒪 := Λ) π M := fun x k hk ↦ by
    rw [← mul_smul, hmul_k k hk]
  have hinv_iff : ∀ x : M, x ∈ galDescentInvariants (𝒪 := Λ) π M ↔ eK • x = x := by
    intro x
    constructor
    · intro hx
      dsimp only [eK, subextTrTraceIdempotent]
      rw [smul_assoc, Finset.sum_smul]
      have hconst : ∑ k : π.ker, MonoidAlgebra.single (k : G_big) (1 : Λ) • x =
          ∑ _k : π.ker, x := Finset.sum_congr rfl fun k _ ↦ hx k.1 k.2
      rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul Λ,
        smul_smul, hK.val_inv_mul, one_smul]
    · intro hx
      rw [← hx]
      exact hmem_inv_eK x
  have haug_kill : ∀ z ∈ galDescentAugSubmodule (𝒪 := Λ) π M, eK • z = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ (smul_zero _)
      (fun u v _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
      (fun a u _ hu ↦ by rw [smul_smul, mul_comm, ← smul_smul, hu, smul_zero]) hz
    rintro _ ⟨k, hk, y, rfl⟩
    rw [smul_sub, ← mul_smul, mul_comm, hmul_k k hk, sub_self]
  have hmem_aug_one_sub : ∀ x : M, (1 - eK) • x ∈ galDescentAugSubmodule (𝒪 := Λ) π M := by
    intro x
    rw [haug_form, neg_smul, smul_assoc, Finset.sum_smul,
      ← algebraMap_smul (MonoidAlgebra Λ G_big)]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦ ?_))
    rw [sub_smul, one_smul]
    exact Submodule.subset_span ⟨k.1, k.2, x, rfl⟩
  have haug_iff : ∀ x : M, x ∈ galDescentAugSubmodule (𝒪 := Λ) π M ↔ eK • x = 0 := by
    intro x
    constructor
    · exact haug_kill x
    · intro h0
      have hx : x = (1 - eK) • x := by rw [sub_smul, one_smul, h0, sub_zero]
      rw [hx]
      exact hmem_aug_one_sub x
  exact ⟨hinv_iff, haug_iff, hmem_inv_eK, hmem_aug_one_sub⟩

/-- **Exact Direct-Sum Splitting via the Prime-to-$\ell$ Trace Projector**:
for any homomorphism $\pi : G_{\mathrm{big}} \to G$ with finite kernel $K = \ker\pi$ satisfying
$|K| \in \Lambda^\times$, every $\Lambda[G_{\mathrm{big}}]$-module $M$ splits canonically over
$\Lambda$ as $M \simeq_\Lambda M^K \times I_K M$ via $x \mapsto (e_K x, (1 - e_K) x)$. -/
def subextTrDirectSumEquiv (π : G_big →* G) [Fintype π.ker]
    (hK : IsUnit (Fintype.card π.ker : Λ)) :
    M ≃ₗ[Λ] (galDescentInvariants (𝒪 := Λ) π M ×
      (galDescentAugSubmodule (𝒪 := Λ) π M).restrictScalars Λ) := by
  let eK := subextTrTraceIdempotent (Λ := Λ) π.ker hK
  obtain ⟨hinv_iff, haug_iff, hmem_inv, hmem_aug⟩ :=
    subextTr_invariants_and_augSubmodule_iff (Λ := Λ) (M := M) π hK
  refine
    { toFun := fun x ↦ (⟨eK • x, hmem_inv x⟩, ⟨(1 - eK) • x, hmem_aug x⟩)
      invFun := fun p ↦ p.1.1 + p.2.1
      left_inv := fun x ↦ by
        change eK • x + (1 - eK) • x = x
        rw [← add_smul, add_sub_cancel, one_smul]
      right_inv := fun ⟨u, v⟩ ↦ by
        have hu : eK • u.1 = u.1 := (hinv_iff u.1).mp u.2
        have hv : eK • v.1 = 0 := (haug_iff v.1).mp v.2
        have hu0 : (1 - eK) • u.1 = 0 := by rw [sub_smul, one_smul, hu, sub_self]
        have hv1 : (1 - eK) • v.1 = v.1 := by rw [sub_smul, one_smul, hv, sub_zero]
        exact Prod.ext
          (Subtype.ext (by change eK • (u.1 + v.1) = u.1; rw [smul_add, hu, hv, add_zero]))
          (Subtype.ext (by
            change (1 - eK) • (u.1 + v.1) = v.1; rw [smul_add, hu0, hv1, zero_add]))
      map_add' := fun x y ↦ Prod.ext (Subtype.ext (smul_add _ x y)) (Subtype.ext (smul_add _ x y))
      map_smul' := fun r x ↦ by
        have hsmul : ∀ (a : MonoidAlgebra Λ G_big), a • (r • x) = r • (a • x) := fun a ↦ by
          rw [← algebraMap_smul (MonoidAlgebra Λ G_big) r x,
            ← algebraMap_smul (MonoidAlgebra Λ G_big) r (a • x), smul_smul, smul_smul, mul_comm]
        exact Prod.ext (Subtype.ext (hsmul eK)) (Subtype.ext (hsmul (1 - eK))) }

/-- **Canonical $\Lambda[G]$-Linear Isomorphism $M^K \simeq_{\Lambda[G]} M_K$**:
when $\pi : G_{\mathrm{big}} \twoheadrightarrow G$ is surjective with finite kernel $K$ satisfying
$|K| \in \Lambda^\times$, the natural map $M^K \to M_K = M / I_K M$ ($x \mapsto \bar{x}$) is a
$\Lambda[G]$-linear (and hence $\Lambda$-linear) isomorphism with inverse $\bar{x} \mapsto e_K x$.
-/
def subextTrInvariantsEquivCoinvariants (π : G_big →* G) (hπ : Function.Surjective π)
    [Fintype π.ker] (hK : IsUnit (Fintype.card π.ker : Λ)) :
    let _ : Module (MonoidAlgebra Λ G) (galDescentInvariants (𝒪 := Λ) π M) :=
      galDescentInvModule π hπ
    let _ : Module (MonoidAlgebra Λ G) (galDescentCoinvariants (𝒪 := Λ) π M) :=
      galDescentCoinvModule π hπ
    galDescentInvariants (𝒪 := Λ) π M ≃ₗ[MonoidAlgebra Λ G]
      galDescentCoinvariants (𝒪 := Λ) π M := by
  let _ : Module (MonoidAlgebra Λ G) (galDescentInvariants (𝒪 := Λ) π M) :=
    galDescentInvModule (𝒪 := Λ) (M_big := M) π hπ
  let _ : Module (MonoidAlgebra Λ G) (galDescentCoinvariants (𝒪 := Λ) π M) :=
    galDescentCoinvModule (𝒪 := Λ) (M_big := M) π hπ
  have _ := (galDescent_inv_smul_and_tower (𝒪 := Λ) (M_big := M) π hπ).1
  have _ := (galDescent_coinv_smul_and_tower (𝒪 := Λ) (M_big := M) π hπ).1
  have hinv_single := (galDescent_inv_smul_and_tower (𝒪 := Λ) (M_big := M) π hπ).2
  have hcoinv_single := (galDescent_coinv_smul_and_tower (𝒪 := Λ) (M_big := M) π hπ).2
  let eK := subextTrTraceIdempotent (Λ := Λ) π.ker hK
  obtain ⟨hinv_iff, haug_iff, hmem_inv, hmem_aug⟩ :=
    subextTr_invariants_and_augSubmodule_iff (Λ := Λ) (M := M) π hK
  let toInvAux : M →ₗ[Λ] galDescentInvariants (𝒪 := Λ) π M :=
    { toFun := fun x ↦ ⟨eK • x, hmem_inv x⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add eK x y)
      map_smul' := fun r x ↦ Subtype.ext (by
        change eK • (r • x) = r • (eK • x)
        rw [← algebraMap_smul (MonoidAlgebra Λ G_big) r x,
          ← algebraMap_smul (MonoidAlgebra Λ G_big) r (eK • x), smul_smul, smul_smul, mul_comm]) }
  let invMap : galDescentCoinvariants (𝒪 := Λ) π M →ₗ[Λ] galDescentInvariants (𝒪 := Λ) π M :=
    Submodule.liftQ ((galDescentAugSubmodule (𝒪 := Λ) π M).restrictScalars Λ) toInvAux
      (fun z hz ↦ by
        rw [LinearMap.mem_ker]
        exact Subtype.ext ((haug_iff z).mp hz))
  refine
    { toFun := fun u ↦ Submodule.Quotient.mk u.1
      invFun := invMap
      left_inv := fun u ↦ Subtype.ext ((hinv_iff u.1).mp u.2)
      right_inv := fun q ↦ by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change Submodule.Quotient.mk (eK • x) = Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        have hsub : eK • x - x = -((1 - eK) • x) := by rw [sub_smul, one_smul, neg_sub]
        rw [hsub]
        exact Submodule.neg_mem _ (hmem_aug x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a u ↦ by
        simp only [RingHom.id_apply]
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          obtain ⟨gb, rfl⟩ := hπ g
          rw [MonoidAlgebra.of_apply, hcoinv_single gb u.1]
          exact congrArg Submodule.Quotient.mk (hinv_single gb u)
        | add a₁ a₂ h₁ h₂ =>
          rw [add_smul, add_smul]
          change Submodule.Quotient.mk ((a₁ • u).1 + (a₂ • u).1) = _
          rw [Submodule.Quotient.mk_add, h₁, h₂]
        | smul r a ha =>
          rw [smul_assoc, smul_assoc]
          change Submodule.Quotient.mk (r • (a • u).1) = _
          rw [Submodule.Quotient.mk_smul, ha] }

/-- Underlying $\Lambda$-linear isomorphism $M^K \simeq_\Lambda M_K$ obtained by restricting
scalars from `subextTrInvariantsEquivCoinvariants`. -/
def subextTrInvariantsEquivCoinvariantsBase (π : G_big →* G) (hπ : Function.Surjective π)
    [Fintype π.ker] (hK : IsUnit (Fintype.card π.ker : Λ)) :
    galDescentInvariants (𝒪 := Λ) π M ≃ₗ[Λ] galDescentCoinvariants (𝒪 := Λ) π M :=
  let _ : Module (MonoidAlgebra Λ G) (galDescentInvariants (𝒪 := Λ) π M) :=
    galDescentInvModule (𝒪 := Λ) (M_big := M) π hπ
  let _ : Module (MonoidAlgebra Λ G) (galDescentCoinvariants (𝒪 := Λ) π M) :=
    galDescentCoinvModule (𝒪 := Λ) (M_big := M) π hπ
  have _ := (galDescent_inv_smul_and_tower (𝒪 := Λ) (M_big := M) π hπ).1
  have _ := (galDescent_coinv_smul_and_tower (𝒪 := Λ) (M_big := M) π hπ).1
  (subextTrInvariantsEquivCoinvariants (Λ := Λ) (M := M) π hπ hK).restrictScalars Λ

end TraceProjectorSplitting

/-! ### 2. Functoriality of Iwasawa Invariants and $\mu = 0$ / Pseudo-Null-Free Transfer -/

section IwasawaInvariantTransfer

variable {G_big G : Type*} [CommGroup G_big] [CommGroup G]
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma subextTr_isUnit_card_powerSeries {K : Type*} [Fintype K]
    (hK : IsUnit (Fintype.card K : O)) : IsUnit (Fintype.card K : O⟦X⟧) := by
  have h := hK.map (PowerSeries.C (R := O))
  rwa [map_natCast] at h

/-- **Finiteness, Torsion, and Exact Product/Sum Formulas for Iwasawa Invariants under $e_K$**:
let $M$ be a finitely generated torsion $\Lambda_{\mathcal{O}}[G_{\mathrm{big}}]$-module and
$\pi : G_{\mathrm{big}} \twoheadrightarrow G$ a surjection with finite kernel $K$ satisfying
$|K| \in \mathcal{O}^\times$. Then $M^K$, $M_K$, and $I_K M$ are all finitely generated torsion
$\Lambda_{\mathcal{O}}$-modules, $M^K \simeq_{\Lambda_{\mathcal{O}}} M_K$, and:
1. $\mathrm{char}(M) = \mathrm{char}(M^K) \cdot \mathrm{char}(I_K M)$ and
   $\mathrm{char}(M^K) = \mathrm{char}(M_K)$;
2. $\mathrm{Fitt}_0(M) = \mathrm{Fitt}_0(M^K) \cdot \mathrm{Fitt}_0(I_K M)$ and
   $\mathrm{Fitt}_0(M^K) = \mathrm{Fitt}_0(M_K)$;
3. $\mu(M) = \mu(M^K) + \mu(I_K M)$ and $\mu(M^K) = \mu(M_K)$;
4. $\lambda(M) = \lambda(M^K) + \lambda(I_K M)$ and $\lambda(M^K) = \lambda(M_K)$;
5. $\mathrm{charPoly}(M) = \mathrm{charPoly}(M^K) \cdot \mathrm{charPoly}(I_K M)$ and
   $\mathrm{charPoly}(M^K) = \mathrm{charPoly}(M_K)$. -/
theorem subextTr_iwasawaInvariants_splitting (π : G_big →* G) (hπ : Function.Surjective π)
    [Fintype π.ker] (hK : IsUnit (Fintype.card π.ker : O))
    {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra O⟦X⟧ G_big) M]
    [Module O⟦X⟧ M] [IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G_big) M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    let MK := galDescentInvariants (𝒪 := O⟦X⟧) π M
    let M_K := galDescentCoinvariants (𝒪 := O⟦X⟧) π M
    let IK := (galDescentAugSubmodule (𝒪 := O⟦X⟧) π M).restrictScalars O⟦X⟧
    Module.Finite O⟦X⟧ MK ∧ Module.IsTorsion O⟦X⟧ MK ∧
      Module.Finite O⟦X⟧ M_K ∧ Module.IsTorsion O⟦X⟧ M_K ∧
      Module.Finite O⟦X⟧ IK ∧ Module.IsTorsion O⟦X⟧ IK ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M =
        TauCeti.Iwasawa.charIdeal O⟦X⟧ MK * TauCeti.Iwasawa.charIdeal O⟦X⟧ IK ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ MK = TauCeti.Iwasawa.charIdeal O⟦X⟧ M_K ∧
      TauCeti.fittingIdeal O⟦X⟧ M 0 =
        TauCeti.fittingIdeal O⟦X⟧ MK 0 * TauCeti.fittingIdeal O⟦X⟧ IK 0 ∧
      TauCeti.fittingIdeal O⟦X⟧ MK 0 = TauCeti.fittingIdeal O⟦X⟧ M_K 0 ∧
      TauCeti.Iwasawa.muInvariant O M =
        TauCeti.Iwasawa.muInvariant O MK + TauCeti.Iwasawa.muInvariant O IK ∧
      TauCeti.Iwasawa.muInvariant O MK = TauCeti.Iwasawa.muInvariant O M_K ∧
      TauCeti.Iwasawa.lambdaInvariant O M =
        TauCeti.Iwasawa.lambdaInvariant O MK + TauCeti.Iwasawa.lambdaInvariant O IK ∧
      TauCeti.Iwasawa.lambdaInvariant O MK = TauCeti.Iwasawa.lambdaInvariant O M_K ∧
      TauCeti.Iwasawa.charPoly O M =
        TauCeti.Iwasawa.charPoly O MK * TauCeti.Iwasawa.charPoly O IK ∧
      TauCeti.Iwasawa.charPoly O MK = TauCeti.Iwasawa.charPoly O M_K := by
  dsimp only
  have hKΛ : IsUnit (Fintype.card π.ker : O⟦X⟧) := subextTr_isUnit_card_powerSeries hK
  let MK := galDescentInvariants (𝒪 := O⟦X⟧) π M
  let M_K := galDescentCoinvariants (𝒪 := O⟦X⟧) π M
  let IK := (galDescentAugSubmodule (𝒪 := O⟦X⟧) π M).restrictScalars O⟦X⟧
  let eSplit : M ≃ₗ[O⟦X⟧] (MK × IK) := subextTrDirectSumEquiv (Λ := O⟦X⟧) (M := M) π hKΛ
  let eIC : MK ≃ₗ[O⟦X⟧] M_K := subextTrInvariantsEquivCoinvariantsBase (Λ := O⟦X⟧) (M := M) π hπ hKΛ
  have _ : Module.Finite O⟦X⟧ (MK × IK) := Module.Finite.equiv eSplit
  have hfin_MK : Module.Finite O⟦X⟧ MK :=
    Module.Finite.of_surjective (LinearMap.fst O⟦X⟧ MK IK) Prod.fst_surjective
  have hfin_IK : Module.Finite O⟦X⟧ IK :=
    Module.Finite.of_surjective (LinearMap.snd O⟦X⟧ MK IK) Prod.snd_surjective
  have hfin_M_K : Module.Finite O⟦X⟧ M_K := Module.Finite.equiv eIC
  have htors_MK : Module.IsTorsion O⟦X⟧ MK := fun u ↦ by
    obtain ⟨r, hr⟩ := @hM u.1
    change (r : O⟦X⟧) • u.1 = 0 at hr
    exact ⟨r, Subtype.ext hr⟩
  have htors_IK : Module.IsTorsion O⟦X⟧ IK := fun v ↦ by
    obtain ⟨r, hr⟩ := @hM v.1
    change (r : O⟦X⟧) • v.1 = 0 at hr
    exact ⟨r, Subtype.ext hr⟩
  have htors_M_K : Module.IsTorsion O⟦X⟧ M_K := fun q ↦ by
    obtain ⟨u, rfl⟩ := eIC.surjective q
    obtain ⟨r, hr⟩ := @htors_MK u
    change (r : O⟦X⟧) • u = 0 at hr
    exact ⟨r, by change (r : O⟦X⟧) • eIC u = 0; rw [← map_smul, hr, map_zero]⟩
  have hprod_compat := (fittChar_prod_and_exact_compatibility (O := O)
    (M' := MK) (M := MK) (M'' := MK) htors_MK htors_IK).1
  have hchar_split : TauCeti.Iwasawa.charIdeal O⟦X⟧ M =
      TauCeti.Iwasawa.charIdeal O⟦X⟧ MK * TauCeti.Iwasawa.charIdeal O⟦X⟧ IK := by
    rw [eSplit.charIdeal_eq, hprod_compat.2.1]
  have hfit_split : TauCeti.fittingIdeal O⟦X⟧ M 0 =
      TauCeti.fittingIdeal O⟦X⟧ MK 0 * TauCeti.fittingIdeal O⟦X⟧ IK 0 := by
    rw [TauCeti.fittingIdeal_congr eSplit 0, hprod_compat.1]
  have hmu_split : TauCeti.Iwasawa.muInvariant O M =
      TauCeti.Iwasawa.muInvariant O MK + TauCeti.Iwasawa.muInvariant O IK := by
    rw [eSplit.muInvariant_eq, TauCeti.Iwasawa.muInvariant_prod]
  have hlam_split : TauCeti.Iwasawa.lambdaInvariant O M =
      TauCeti.Iwasawa.lambdaInvariant O MK + TauCeti.Iwasawa.lambdaInvariant O IK := by
    rw [eSplit.lambdaInvariant_eq, TauCeti.Iwasawa.lambdaInvariant_prod]
  have hpoly_split : TauCeti.Iwasawa.charPoly O M =
      TauCeti.Iwasawa.charPoly O MK * TauCeti.Iwasawa.charPoly O IK := by
    rw [eSplit.charPoly_eq, TauCeti.Iwasawa.charPoly_prod]
  exact ⟨hfin_MK, htors_MK, hfin_M_K, htors_M_K, hfin_IK, htors_IK,
    hchar_split, eIC.charIdeal_eq, hfit_split, TauCeti.fittingIdeal_congr eIC 0,
    hmu_split, eIC.muInvariant_eq, hlam_split, eIC.lambdaInvariant_eq,
    hpoly_split, eIC.charPoly_eq⟩

/-- **Downward Transfer of $\mu = 0$, Pseudo-Null-Freeness, $\mathrm{pd} \le 1$, and
$\mathrm{Fitt}_0 = \mathrm{char}$**:
under a prime-to-$\ell$ quotient $\pi : G_{\mathrm{big}} \twoheadrightarrow G$ ($|K| \in
\mathcal{O}^\times$):
1. $\mu_{\mathcal{O}}(M^K) = \mu_{\mathcal{O}}(M_K) \le \mu_{\mathcal{O}}(M)$ and
   $\lambda_{\mathcal{O}}(M^K) = \lambda_{\mathcal{O}}(M_K) \le \lambda_{\mathcal{O}}(M)$;
2. $\mu_{\mathcal{O}}(M) = 0$ transfers downward to $\mu_{\mathcal{O}}(M^K) =
   \mu_{\mathcal{O}}(M_K) = \mu_{\mathcal{O}}(I_K M) = 0$;
3. pseudo-null-freeness (equivalently $\mathrm{pd} \le 1$, equivalently
   $\mathrm{Fitt}_0 = \mathrm{char}$) transfers downward from $M$ to $M^K$, $M_K$, and $I_K M$;
4. for any pseudo-isomorphism $M_K \to X_E$, $\mu_{\mathcal{O}}(M) = 0$ transfers to
   $\mu_{\mathcal{O}}(X_E) = 0$ and $\mathrm{char}(M) \le \mathrm{char}(X_E)$. -/
theorem subextTr_mu_zero_and_pseudoNullFree_transfer (π : G_big →* G)
    (hπ : Function.Surjective π) [Fintype π.ker] (hK : IsUnit (Fintype.card π.ker : O))
    {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra O⟦X⟧ G_big) M]
    [Module O⟦X⟧ M] [IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G_big) M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    let MK := galDescentInvariants (𝒪 := O⟦X⟧) π M
    let M_K := galDescentCoinvariants (𝒪 := O⟦X⟧) π M
    let IK := (galDescentAugSubmodule (𝒪 := O⟦X⟧) π M).restrictScalars O⟦X⟧
    (TauCeti.Iwasawa.muInvariant O MK ≤ TauCeti.Iwasawa.muInvariant O M ∧
      TauCeti.Iwasawa.lambdaInvariant O MK ≤ TauCeti.Iwasawa.lambdaInvariant O M ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ MK) ∧
    (TauCeti.Iwasawa.muInvariant O M = 0 →
      TauCeti.Iwasawa.muInvariant O MK = 0 ∧
        TauCeti.Iwasawa.muInvariant O M_K = 0 ∧
        TauCeti.Iwasawa.muInvariant O IK = 0) ∧
    (TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M →
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ MK ∧
        TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M_K ∧
        TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ IK ∧
        HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ MK) 1 ∧
        HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M_K) 1 ∧
        TauCeti.fittingIdeal O⟦X⟧ MK 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ MK ∧
        TauCeti.fittingIdeal O⟦X⟧ M_K 0 = TauCeti.Iwasawa.charIdeal O⟦X⟧ M_K) ∧
    ∀ {XE : Type u} [AddCommGroup XE] [Module O⟦X⟧ XE] (φ : M_K →ₗ[O⟦X⟧] XE),
      TauCeti.Iwasawa.IsPseudoIsomorphism φ →
      TauCeti.Iwasawa.muInvariant O M = 0 →
        TauCeti.Iwasawa.muInvariant O XE = 0 ∧
          TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ XE := by
  dsimp only
  have hKΛ : IsUnit (Fintype.card π.ker : O⟦X⟧) := subextTr_isUnit_card_powerSeries hK
  let MK := galDescentInvariants (𝒪 := O⟦X⟧) π M
  let M_K := galDescentCoinvariants (𝒪 := O⟦X⟧) π M
  let IK := (galDescentAugSubmodule (𝒪 := O⟦X⟧) π M).restrictScalars O⟦X⟧
  let eSplit : M ≃ₗ[O⟦X⟧] (MK × IK) := subextTrDirectSumEquiv (Λ := O⟦X⟧) (M := M) π hKΛ
  let eIC : MK ≃ₗ[O⟦X⟧] M_K := subextTrInvariantsEquivCoinvariantsBase (Λ := O⟦X⟧) (M := M) π hπ hKΛ
  obtain ⟨hfin_MK, htors_MK, hfin_M_K, htors_M_K, hfin_IK, htors_IK,
    hchar_split, hchar_eq, _, _, hmu_split, hmu_eq, hlam_split, _, _, _⟩ :=
    subextTr_iwasawaInvariants_splitting (O := O) π hπ hK hM
  have hchar_le : TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ MK := by
    rw [hchar_split]
    exact Ideal.mul_le_left
  have hmu_le : TauCeti.Iwasawa.muInvariant O MK ≤ TauCeti.Iwasawa.muInvariant O M := by
    rw [hmu_split]
    exact Nat.le_add_right _ _
  have hlam_le : TauCeti.Iwasawa.lambdaInvariant O MK ≤ TauCeti.Iwasawa.lambdaInvariant O M := by
    rw [hlam_split]
    exact Nat.le_add_right _ _
  refine ⟨⟨hmu_le, hlam_le, hchar_le⟩, ?_, ?_, ?_⟩
  · intro hmu0
    rw [hmu_split] at hmu0
    have h1 : TauCeti.Iwasawa.muInvariant O MK = 0 := Nat.eq_zero_of_add_eq_zero_right hmu0
    have h2 : TauCeti.Iwasawa.muInvariant O IK = 0 := Nat.eq_zero_of_add_eq_zero_left hmu0
    exact ⟨h1, hmu_eq.symm.trans h1, h2⟩
  · intro hpnfM
    have hpnf_prod : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (MK × IK) := by
      refine ⟨fun N hN ↦ ?_⟩
      let N' : Submodule O⟦X⟧ M := N.map eSplit.symm.toLinearMap
      have hN'_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N' :=
        hN.of_surjective
          { toFun := fun x ↦ ⟨eSplit.symm x.1, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
          fun ⟨y, hy⟩ ↦ by rcases hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hN'_bot : N' = ⊥ := hpnfM.eq_bot_of_isPseudoNull N' hN'_pn
      rw [eq_bot_iff]
      intro z hz
      have hm : eSplit.symm z ∈ N' := ⟨z, hz, rfl⟩
      rw [hN'_bot, Submodule.mem_bot] at hm
      rw [Submodule.mem_bot]
      exact eSplit.symm.injective (hm.trans (map_zero _).symm)
    obtain ⟨hpnf_MK, hpnf_IK⟩ := (fittChar_prod_and_exact_compatibility (O := O)
      (M' := MK) (M := MK) (M'' := MK) htors_MK htors_IK).1.2.2.mp hpnf_prod
    have hpnf_M_K : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M_K := by
      refine ⟨fun N hN ↦ ?_⟩
      let N' : Submodule O⟦X⟧ MK := N.map eIC.symm.toLinearMap
      have hN'_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N' :=
        hN.of_surjective
          { toFun := fun x ↦ ⟨eIC.symm x.1, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
          fun ⟨y, hy⟩ ↦ by rcases hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hN'_bot : N' = ⊥ := hpnf_MK.eq_bot_of_isPseudoNull N' hN'_pn
      rw [eq_bot_iff]
      intro z hz
      have hm : eIC.symm z ∈ N' := ⟨z, hz, rfl⟩
      rw [hN'_bot, Submodule.mem_bot] at hm
      rw [Submodule.mem_bot]
      exact eIC.symm.injective (hm.trans (map_zero _).symm)
    have hpd_MK : HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ MK) 1 :=
      greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mpr hpnf_MK
    have hpd_M_K : HasProjectiveDimensionLE (ModuleCat.of O⟦X⟧ M_K) 1 :=
      greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mpr hpnf_M_K
    have hfit_MK := (fittChar_fitting_eq_char_of_pd_le_one htors_MK hpd_MK).1
    have hfit_M_K := (fittChar_fitting_eq_char_of_pd_le_one htors_M_K hpd_M_K).1
    exact ⟨hpnf_MK, hpnf_M_K, hpnf_IK, hpd_MK, hpd_M_K, hfit_MK, hfit_M_K⟩
  · intro XE _ _ φ hφ hmu0
    rw [hmu_split] at hmu0
    have hMK0 : TauCeti.Iwasawa.muInvariant O MK = 0 := Nat.eq_zero_of_add_eq_zero_right hmu0
    have hXE0 : TauCeti.Iwasawa.muInvariant O XE = 0 := by
      rw [← hφ.muInvariant_eq, ← hmu_eq, hMK0]
    have hchar_XE : TauCeti.Iwasawa.charIdeal O⟦X⟧ M ≤ TauCeti.Iwasawa.charIdeal O⟦X⟧ XE := by
      rw [← hφ.charIdeal_eq, ← hchar_eq]
      exact hchar_le
    exact ⟨hXE0, hchar_XE⟩

end IwasawaInvariantTransfer

/-! ### 3. Odd-Character Eigenspace Splitting and Inflation/Restriction Isomorphism -/

section OddCharacterEigenspaces

variable {G_big G : Type*} [CommGroup G_big] [CommGroup G]
variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Lift of a character $\psi : G \to^\times \mathcal{O}^\times$ to a $\Lambda_{\mathcal{O}}$-valued
character $C \circ \psi : G \to^\times \Lambda_{\mathcal{O}}^\times$. -/
@[expose]
def subextTrLiftChar (ψ : G →* Oˣ) : G →* O⟦X⟧ˣ :=
  (Units.map (PowerSeries.C (R := O)).toMonoidHom).comp ψ

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Evaluation of the lifted character `subextTrLiftChar ψ` in $\Lambda_{\mathcal{O}}$. -/
@[simp]
theorem subextTr_liftChar_apply (ψ : G →* Oˣ) (g : G) :
    ((subextTrLiftChar (O := O) ψ g : O⟦X⟧ˣ) : O⟦X⟧) = PowerSeries.C (ψ g : O) := rfl

/-- $\Lambda_{\mathcal{O}}$-submodule $\psi$-eigenspace $M_\psi$ of a
$\Lambda_{\mathcal{O}}[G]$-module $M$. -/
@[expose]
def subextTrEigenspace (ψ : G →* Oˣ) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra O⟦X⟧ G) M] [Module O⟦X⟧ M]
    [IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) M] : Submodule O⟦X⟧ M where
  carrier := {x | ∀ g : G, MonoidAlgebra.single g (1 : O⟦X⟧) • x = PowerSeries.C (ψ g : O) • x}
  add_mem' {x y} hx hy g := by
    change MonoidAlgebra.single g (1 : O⟦X⟧) • (x + y) = PowerSeries.C (ψ g : O) • (x + y)
    rw [smul_add, smul_add, hx g, hy g]
  zero_mem' g := by
    change MonoidAlgebra.single g (1 : O⟦X⟧) • (0 : M) = PowerSeries.C (ψ g : O) • (0 : M)
    rw [smul_zero, smul_zero]
  smul_mem' r {x} hx g := by
    change MonoidAlgebra.single g (1 : O⟦X⟧) • (r • x) = PowerSeries.C (ψ g : O) • (r • x)
    rw [← algebraMap_smul (MonoidAlgebra O⟦X⟧ G) r x, smul_smul, mul_comm, ← smul_smul,
      hx g, algebraMap_smul, smul_comm]
    rw [algebraMap_smul]

/-- Minus-part $\Lambda_{\mathcal{O}}$-submodule $M^- = \{x \in M \mid [c] \cdot x = -x\}$ attached
to a complex-conjugation element $c \in G$. -/
@[expose]
def subextTrMinusSubmodule (c : G) (M : Type*) [AddCommGroup M]
    [Module (MonoidAlgebra O⟦X⟧ G) M] [Module O⟦X⟧ M]
    [IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) M] : Submodule O⟦X⟧ M where
  carrier := {x | MonoidAlgebra.single c (1 : O⟦X⟧) • x = -x}
  add_mem' {x y} hx hy := by
    change MonoidAlgebra.single c (1 : O⟦X⟧) • (x + y) = -(x + y)
    rw [smul_add, hx, hy, neg_add]
  zero_mem' := by
    change MonoidAlgebra.single c (1 : O⟦X⟧) • (0 : M) = -(0 : M)
    rw [smul_zero, neg_zero]
  smul_mem' r {x} hx := by
    change MonoidAlgebra.single c (1 : O⟦X⟧) • (r • x) = -(r • x)
    rw [← algebraMap_smul (MonoidAlgebra O⟦X⟧ G) r x, smul_smul, mul_comm, ← smul_smul,
      hx, algebraMap_smul, smul_neg, algebraMap_smul]

private def subextTrMapC :
    MonoidAlgebra O G →+* MonoidAlgebra O⟦X⟧ G :=
  MonoidAlgebra.liftNCRingHom
    ((algebraMap O⟦X⟧ (MonoidAlgebra O⟦X⟧ G)).comp PowerSeries.C)
    (MonoidAlgebra.of O⟦X⟧ G)
    (fun _ _ ↦ Commute.all _ _)

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma subextTr_mapC_single (g : G) (r : O) :
    subextTrMapC (O := O) (G := G) (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (PowerSeries.C r) := by
  dsimp only [subextTrMapC]
  rw [MonoidAlgebra.liftNCRingHom_single, RingHom.comp_apply, MonoidAlgebra.of_apply,
    Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one, MonoidAlgebra.single_mul_single, one_mul, mul_one]

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma subextTr_eigenspace_smul_eq_charAlgHom (ψ : G →* Oˣ) {M : Type*}
    [AddCommGroup M] [Module (MonoidAlgebra O⟦X⟧ G) M] [Module O⟦X⟧ M]
    [IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) M] (a : MonoidAlgebra O⟦X⟧ G) {x : M}
    (hx : x ∈ subextTrEigenspace (O := O) ψ M) :
    a • x = brumerSinnottCharAlgHom (subextTrLiftChar (O := O) ψ) a • x := by
  refine MonoidAlgebra.induction_linear a ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂; rw [add_smul, map_add, add_smul, h₁, h₂]
  · intro g r
    rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : O⟦X⟧) by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
      smul_assoc, hx g, map_smul, smul_eq_mul, brumerSinnott_charAlgHom_single_one,
      subextTr_liftChar_apply, smul_smul, mul_comm, ← smul_smul]

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma subextTr_charAlgHom_mapC (ψ : G →* Oˣ) (a : MonoidAlgebra O G) :
    brumerSinnottCharAlgHom (subextTrLiftChar (O := O) ψ) (subextTrMapC (O := O) (G := G) a) =
      PowerSeries.C (brumerSinnottCharAlgHom ψ a) := by
  refine MonoidAlgebra.induction_linear a ?_ ?_ ?_
  · simp
  · intro f₁ f₂ h₁ h₂; rw [map_add, map_add, map_add, map_add, h₁, h₂]
  · intro g r
    rw [subextTr_mapC_single, brumerSinnott_charAlgHom_single, brumerSinnott_charAlgHom_single,
      map_mul, subextTr_liftChar_apply]

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma subextTr_mapC_charIdempotent [Fintype G] (hG : IsUnit (Fintype.card G : O))
    (ψ : G →* Oˣ) :
    subextTrMapC (O := O) (G := G) (brumerSinnottCharIdempotent hG ψ) =
      brumerSinnottCharIdempotent (subextTr_isUnit_card_powerSeries hG)
        (subextTrLiftChar (O := O) ψ) := by
  set a := subextTrMapC (O := O) (G := G) (brumerSinnottCharIdempotent hG ψ)
  set b := brumerSinnottCharIdempotent (subextTr_isUnit_card_powerSeries hG)
    (subextTrLiftChar (O := O) ψ)
  have ha_eig : a ∈ subextTrEigenspace (O := O) ψ (MonoidAlgebra O⟦X⟧ G) := fun g ↦ by
    change MonoidAlgebra.single g (1 : O⟦X⟧) * a = PowerSeries.C (ψ g : O) • a
    have h1 : MonoidAlgebra.single g (1 : O⟦X⟧) =
        subextTrMapC (O := O) (G := G) (MonoidAlgebra.single g (1 : O)) := by
      rw [subextTr_mapC_single, map_one]
    rw [h1, ← map_mul, brumerSinnott_single_mul_charIdempotent,
      ← algebraMap_smul (MonoidAlgebra O G), smul_eq_mul, map_mul]
    change subextTrMapC (O := O) (G := G) (MonoidAlgebra.single (1 : G) (ψ g : O)) * a = _
    rw [subextTr_mapC_single]
    change (algebraMap O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) (PowerSeries.C (ψ g : O))) * a = _
    rw [Algebra.smul_def]
  have hba : b * a = a := by
    change b • a = a
    rw [subextTr_eigenspace_smul_eq_charAlgHom ψ b ha_eig,
      brumerSinnott_charAlgHom_charIdempotent_self, one_smul]
  have hab : a * b = b := by
    rw [brumerSinnott_mul_charIdempotent, subextTr_charAlgHom_mapC,
      brumerSinnott_charAlgHom_charIdempotent_self, map_one, one_smul]
  rw [← hba, mul_comm, hab]

omit [IsDomain O] [IsDiscreteValuationRing O] in
private lemma subextTr_liftChar_injective :
    Function.Injective (subextTrLiftChar (G := G) (O := O)) := by
  intro ψ₁ ψ₂ h
  apply DFunLike.ext
  intro g
  have hg := congrArg (fun φ : G →* O⟦X⟧ˣ ↦ (φ g : O⟦X⟧)) h
  exact Units.ext (PowerSeries.C_injective hg)

/-- **Exact Odd-Character Eigenspace Direct-Product Splitting over $\Lambda_{\mathcal{O}}$**:
for a finite abelian group $G$ with involution $c \in G$ ($c^2 = 1$), $2, |G| \in
\mathcal{O}^\times$, splitting $\mathrm{card}(G \to^\times \mathcal{O}^\times) = |G|$, and the
finite set $S_{\mathrm{odd}}$ of odd characters $\psi(c) = -1$, every
$\Lambda_{\mathcal{O}}[G]$-module $M$ has a canonical $\Lambda_{\mathcal{O}}$-linear isomorphism
$M^- \simeq_{\Lambda_{\mathcal{O}}} \prod_{\psi \in S_{\mathrm{odd}}} M_\psi$. -/
def subextTrMinusEquivProdOdd [Fintype G]
    (hG : IsUnit (Fintype.card G : O)) (h2 : IsUnit (2 : O))
    (hchars : Nat.card (G →* Oˣ) = Fintype.card G) {c : G} (hc : c * c = 1)
    (S_odd : Finset (G →* Oˣ)) (hS_odd : ∀ ψ : G →* Oˣ, ψ ∈ S_odd ↔ ψ c = -1)
    (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra O⟦X⟧ G) M]
    [Module O⟦X⟧ M] [IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) M] :
    subextTrMinusSubmodule (O := O) c M ≃ₗ[O⟦X⟧]
      (∀ ψ : S_odd, subextTrEigenspace (O := O) ψ.1 M) := by
  classical
  have hfin_dual : Finite (G →* Oˣ) :=
    (finite_and_natCard_monoidHom_units_le (Q := G) (𝒪 := O)).1
  let _ : Fintype (G →* Oˣ) := Fintype.ofFinite (G →* Oˣ)
  have hGΛ : IsUnit (Fintype.card G : O⟦X⟧) := subextTr_isUnit_card_powerSeries hG
  let e : (G →* Oˣ) → MonoidAlgebra O⟦X⟧ G := fun ψ ↦
    brumerSinnottCharIdempotent hGΛ (subextTrLiftChar (O := O) ψ)
  have hmem_e : ∀ (ψ : G →* Oˣ) (x : M), e ψ • x ∈ subextTrEigenspace (O := O) ψ M := by
    intro ψ x g
    rw [← mul_smul, brumerSinnott_single_mul_charIdempotent, smul_assoc]
    rfl
  have he_on_eig : ∀ (ψ : G →* Oˣ) (x : M),
      x ∈ subextTrEigenspace (O := O) ψ M → e ψ • x = x := fun ψ x hx ↦ by
    rw [subextTr_eigenspace_smul_eq_charAlgHom ψ (e ψ) hx,
      brumerSinnott_charAlgHom_charIdempotent_self, one_smul]
  have he_orth : ∀ {χ ψ : G →* Oˣ}, χ ≠ ψ → e χ * e ψ = 0 := fun {χ ψ} hne ↦
    (brumerSinnott_charIdempotent_orthogonality hGΛ (subextTrLiftChar (O := O) ψ)).2
      (fun h ↦ hne (subextTr_liftChar_injective h))
  have he_sum : ∑ ψ : G →* Oˣ, e ψ = (1 : MonoidAlgebra O⟦X⟧ G) := by
    have hO := brumerSinnott_sum_charIdempotent (G := G) (𝒪 := O) hG hchars
    have hmap := congrArg (subextTrMapC (O := O) (G := G)) hO
    rw [map_sum, map_one] at hmap
    rw [← hmap]
    exact Finset.sum_congr rfl fun ψ _ ↦ (subextTr_mapC_charIdempotent hG ψ).symm
  have hodd_sign : ∀ ψ : G →* Oˣ, ψ c = 1 ∨ ψ c = -1 := fun ψ ↦ by
    have hsq : ((ψ c : O) - 1) * ((ψ c : O) + 1) = 0 := by
      have hc2 : (ψ c : O) * (ψ c : O) = 1 := by
        rw [← Units.val_mul, ← map_mul, hc, map_one, Units.val_one]
      linear_combination hc2
    rcases mul_eq_zero.mp hsq with h1 | hneg
    · exact Or.inl (Units.ext (sub_eq_zero.mp h1))
    · exact Or.inr (Units.ext (eq_neg_of_add_eq_zero_left hneg))
  have hkill_even : ∀ (ψ : G →* Oˣ) (u : subextTrMinusSubmodule (O := O) c M),
      ψ c = 1 → e ψ • u.1 = 0 := by
    intro ψ u hψ1
    have h1 : MonoidAlgebra.single c (1 : O⟦X⟧) • (e ψ • u.1) = e ψ • u.1 := by
      rw [← mul_smul, brumerSinnott_single_mul_charIdempotent, smul_assoc]
      change PowerSeries.C (ψ c : O) • (e ψ • u.1) = e ψ • u.1
      rw [hψ1, Units.val_one, map_one, one_smul]
    have hneg : MonoidAlgebra.single c (1 : O⟦X⟧) • (e ψ • u.1) = -(e ψ • u.1) := by
      rw [smul_smul, mul_comm, ← smul_smul, u.2, smul_neg]
    have htwo : (2 : O⟦X⟧) • (e ψ • u.1) = 0 := by
      have hadd : e ψ • u.1 + e ψ • u.1 = 0 := by
        rw [h1] at hneg
        exact add_eq_zero_iff_eq_neg.mpr hneg
      rw [show (2 : O⟦X⟧) = (1 : O⟦X⟧) + 1 by norm_num, add_smul, one_smul]
      exact hadd
    have h2Λ : IsUnit (2 : O⟦X⟧) := by
      have h := h2.map (PowerSeries.C (R := O))
      rwa [map_ofNat] at h
    calc e ψ • u.1 = ((h2Λ.unit⁻¹ : O⟦X⟧ˣ) : O⟦X⟧) • ((2 : O⟦X⟧) • (e ψ • u.1)) := by
          rw [smul_smul, h2Λ.val_inv_mul, one_smul]
      _ = 0 := by rw [htwo, smul_zero]
  have hsum_minus : ∀ u : subextTrMinusSubmodule (O := O) c M,
      ∑ ψ : S_odd, e ψ.1 • u.1 = u.1 := by
    intro u
    rw [Finset.univ_eq_attach, Finset.sum_attach S_odd (fun ψ ↦ e ψ • u.1)]
    have hfull : ∑ ψ : G →* Oˣ, e ψ • u.1 = u.1 := by
      rw [← Finset.sum_smul, he_sum, one_smul]
    conv_rhs => rw [← hfull]
    refine Finset.sum_subset (Finset.subset_univ _) fun ψ _ hnot ↦ ?_
    have hne : ψ c ≠ -1 := fun h ↦ hnot ((hS_odd ψ).mpr h)
    exact hkill_even ψ u ((hodd_sign ψ).resolve_right hne)
  have hodd_in_minus : ∀ (ψ : S_odd) (x : subextTrEigenspace (O := O) ψ.1 M),
      x.1 ∈ subextTrMinusSubmodule (O := O) c M := by
    intro ψ x
    change MonoidAlgebra.single c (1 : O⟦X⟧) • x.1 = -x.1
    rw [x.2 c, (hS_odd ψ.1).mp ψ.2, Units.val_neg, Units.val_one, map_neg, map_one,
      neg_smul, one_smul]
  refine
    { toFun := fun u ψ ↦ ⟨e ψ.1 • u.1, hmem_e ψ.1 u.1⟩
      invFun := fun f ↦ ⟨∑ ψ : S_odd, (f ψ).1,
        Submodule.sum_mem _ fun ψ _ ↦ hodd_in_minus ψ (f ψ)⟩
      left_inv := fun u ↦ Subtype.ext (hsum_minus u)
      right_inv := fun f ↦ funext fun ψ ↦ Subtype.ext (by
        change e ψ.1 • ∑ χ : S_odd, (f χ).1 = (f ψ).1
        rw [Finset.smul_sum, Finset.sum_eq_single ψ]
        · exact he_on_eig ψ.1 (f ψ).1 (f ψ).2
        · intro χ _ hne
          have hne' : ψ.1 ≠ χ.1 := fun h ↦ hne (Subtype.ext h.symm)
          rw [← he_on_eig χ.1 (f χ).1 (f χ).2, ← mul_smul, he_orth hne', zero_smul]
        · exact fun h ↦ absurd (Finset.mem_univ ψ) h)
      map_add' := fun u v ↦ funext fun ψ ↦ Subtype.ext (smul_add _ u.1 v.1)
      map_smul' := fun r u ↦ funext fun ψ ↦ Subtype.ext (by
        change e ψ.1 • (r • u.1) = r • (e ψ.1 • u.1)
        rw [← algebraMap_smul (MonoidAlgebra O⟦X⟧ G) r u.1,
          ← algebraMap_smul (MonoidAlgebra O⟦X⟧ G) r (e ψ.1 • u.1),
          smul_smul, smul_smul, mul_comm]) }

private lemma subextTr_charIdeal_pi {ι : Type*} [Fintype ι] (F : ι → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module O⟦X⟧ (F i)]
    [∀ i, Module.Finite O⟦X⟧ (F i)] (hF : ∀ i, Module.IsTorsion O⟦X⟧ (F i)) :
    TauCeti.Iwasawa.charIdeal O⟦X⟧ (∀ i, F i) =
      ∏ i : ι, TauCeti.Iwasawa.charIdeal O⟦X⟧ (F i) := by
  classical
  have hind : ∀ (s : Finset ι),
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (∀ i : s, F i.1) =
        ∏ i ∈ s, TauCeti.Iwasawa.charIdeal O⟦X⟧ (F i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Ideal.one_eq_top]
      have _ : Subsingleton (∀ i : (∅ : Finset ι), F i.1) :=
        ⟨fun _ _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)⟩
      exact TauCeti.Iwasawa.charIdeal_of_subsingleton
    | insert a s ha ih =>
      let e : (∀ i : ↥(insert a s), F i.1) ≃ₗ[O⟦X⟧] (F a × ∀ i : s, F i.1) :=
        { toFun := fun v ↦ (v ⟨a, Finset.mem_insert_self a s⟩,
            fun i ↦ v ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i ↦ if h : i.1 = a then cast (congrArg F h.symm) p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun v ↦ funext fun i ↦ by
            by_cases h : i.1 = a
            · rcases i with ⟨j, hj⟩; dsimp only at h; subst h; simp
            · simp [h]
          right_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp)
            (funext fun i ↦ by simp [show i.1 ≠ a from fun h ↦ ha (h ▸ i.2)])
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have htors_s : Module.IsTorsion O⟦X⟧ (∀ i : s, F i.1) := fun v ↦ by
        choose r hr using fun i : s ↦ @hF i.1 (v i)
        refine ⟨∏ i : s, r i, funext fun j ↦ ?_⟩
        change (((∏ i : s, r i : nonZeroDivisors O⟦X⟧) : O⟦X⟧) • v j) = 0
        have hcoe : ((∏ i : s, r i : nonZeroDivisors O⟦X⟧) : O⟦X⟧) = ∏ i : s, (r i : O⟦X⟧) :=
          map_prod (Submonoid.subtype (nonZeroDivisors O⟦X⟧)) r Finset.univ
        rw [hcoe,
          ← Finset.mul_prod_erase Finset.univ (fun i : s ↦ (r i : O⟦X⟧)) (Finset.mem_univ j),
          mul_comm, mul_smul, show (r j : O⟦X⟧) • v j = 0 from hr j, smul_zero]
      have htors_prod : Module.IsTorsion O⟦X⟧ (F a × ∀ i : s, F i.1) := fun ⟨x, y⟩ ↦ by
        obtain ⟨ra, hra⟩ := @hF a x
        obtain ⟨rs, hrs⟩ := @htors_s y
        refine ⟨ra * rs, Prod.ext ?_ ?_⟩
        · change ((ra : O⟦X⟧) * (rs : O⟦X⟧)) • x = 0
          rw [mul_comm, mul_smul, show (ra : O⟦X⟧) • x = 0 from hra, smul_zero]
        · change ((ra : O⟦X⟧) * (rs : O⟦X⟧)) • y = 0
          rw [mul_smul, show (rs : O⟦X⟧) • y = 0 from hrs, smul_zero]
      have hex : Function.Exact (LinearMap.inl O⟦X⟧ (F a) (∀ i : s, F i.1))
          (LinearMap.snd O⟦X⟧ (F a) (∀ i : s, F i.1)) := fun z ↦
        ⟨fun hz ↦ ⟨z.1, Prod.ext rfl hz.symm⟩, fun ⟨_, hx⟩ ↦ by rw [← hx]; rfl⟩
      rw [e.charIdeal_eq, TauCeti.Iwasawa.charIdeal_eq_mul_of_exact htors_prod hex
        LinearMap.inl_injective LinearMap.snd_surjective, ih, Finset.prod_insert ha]
  let eAll : (∀ i : ι, F i) ≃ₗ[O⟦X⟧] (∀ i : (Finset.univ : Finset ι), F i.1) :=
    { toFun := fun v i ↦ v i.1, invFun := fun v i ↦ v ⟨i, Finset.mem_univ i⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [eAll.charIdeal_eq, hind Finset.univ]

/-- **Odd-Character Product/Sum Formulas for Minus-Part Iwasawa Invariants**:
under the splitting hypotheses of `subextTrMinusEquivProdOdd`, for every finitely generated torsion
$\Lambda_{\mathcal{O}}[G]$-module $M$:
1. $\mathrm{char}(M^-) = \prod_{\psi \in S_{\mathrm{odd}}} \mathrm{char}(M_\psi)$;
2. $\mu(M^-) = \sum_{\psi \in S_{\mathrm{odd}}} \mu(M_\psi)$,
   $\lambda(M^-) = \sum_{\psi \in S_{\mathrm{odd}}} \lambda(M_\psi)$, and
   $\mathrm{charPoly}(M^-) = \prod_{\psi \in S_{\mathrm{odd}}} \mathrm{charPoly}(M_\psi)$;
3. $\mu(M^-) = 0 \iff \forall \psi \in S_{\mathrm{odd}},\, \mu(M_\psi) = 0$;
4. if $M$ is pseudo-null-free, then $M^-$ and every $M_\psi$ ($\psi \in S_{\mathrm{odd}}$) are
   pseudo-null-free with $\mathrm{Fitt}_0 = \mathrm{char}$. -/
theorem subextTr_minusSubmodule_iwasawaInvariants [Fintype G]
    (hG : IsUnit (Fintype.card G : O)) (h2 : IsUnit (2 : O))
    (hchars : Nat.card (G →* Oˣ) = Fintype.card G) {c : G} (hc : c * c = 1)
    (S_odd : Finset (G →* Oˣ)) (hS_odd : ∀ ψ : G →* Oˣ, ψ ∈ S_odd ↔ ψ c = -1)
    {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra O⟦X⟧ G) M]
    [Module O⟦X⟧ M] [IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    (∀ ψ : S_odd, Module.Finite O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M) ∧
        Module.IsTorsion O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M)) ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (subextTrMinusSubmodule (O := O) c M) =
        ∏ ψ : S_odd, TauCeti.Iwasawa.charIdeal O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M) ∧
      TauCeti.Iwasawa.muInvariant O (subextTrMinusSubmodule (O := O) c M) =
        ∑ ψ : S_odd, TauCeti.Iwasawa.muInvariant O (subextTrEigenspace (O := O) ψ.1 M) ∧
      TauCeti.Iwasawa.lambdaInvariant O (subextTrMinusSubmodule (O := O) c M) =
        ∑ ψ : S_odd, TauCeti.Iwasawa.lambdaInvariant O (subextTrEigenspace (O := O) ψ.1 M) ∧
      TauCeti.Iwasawa.charPoly O (subextTrMinusSubmodule (O := O) c M) =
        ∏ ψ : S_odd, TauCeti.Iwasawa.charPoly O (subextTrEigenspace (O := O) ψ.1 M) ∧
      (TauCeti.Iwasawa.muInvariant O (subextTrMinusSubmodule (O := O) c M) = 0 ↔
        ∀ ψ : S_odd, TauCeti.Iwasawa.muInvariant O (subextTrEigenspace (O := O) ψ.1 M) = 0) ∧
      (TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M →
        TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (subextTrMinusSubmodule (O := O) c M) ∧
        ∀ ψ : S_odd,
          TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M) ∧
          TauCeti.fittingIdeal O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M) 0 =
            TauCeti.Iwasawa.charIdeal O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M)) := by
  let eProd := subextTrMinusEquivProdOdd (O := O) hG h2 hchars hc S_odd hS_odd M
  have _ : Module.Finite O⟦X⟧ (subextTrMinusSubmodule (O := O) c M) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have _ : ∀ ψ : S_odd, Module.Finite O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M) :=
    fun _ ↦ Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have htors_eig : ∀ ψ : S_odd,
      Module.IsTorsion O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M) := fun ψ u ↦ by
    obtain ⟨r, hr⟩ := @hM u.1
    change (r : O⟦X⟧) • u.1 = 0 at hr
    exact ⟨r, Subtype.ext hr⟩
  have hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ (subextTrMinusSubmodule (O := O) c M) =
      ∏ ψ : S_odd, TauCeti.Iwasawa.charIdeal O⟦X⟧ (subextTrEigenspace (O := O) ψ.1 M) := by
    rw [eProd.charIdeal_eq]
    exact subextTr_charIdeal_pi (O := O)
      (fun ψ : S_odd ↦ subextTrEigenspace (O := O) ψ.1 M) htors_eig
  have hmu : TauCeti.Iwasawa.muInvariant O (subextTrMinusSubmodule (O := O) c M) =
      ∑ ψ : S_odd, TauCeti.Iwasawa.muInvariant O (subextTrEigenspace (O := O) ψ.1 M) := by
    rw [eProd.muInvariant_eq, TauCeti.Iwasawa.muInvariant_pi]
  have hlam : TauCeti.Iwasawa.lambdaInvariant O (subextTrMinusSubmodule (O := O) c M) =
      ∑ ψ : S_odd, TauCeti.Iwasawa.lambdaInvariant O (subextTrEigenspace (O := O) ψ.1 M) := by
    rw [eProd.lambdaInvariant_eq, TauCeti.Iwasawa.lambdaInvariant_pi]
  have hpoly : TauCeti.Iwasawa.charPoly O (subextTrMinusSubmodule (O := O) c M) =
      ∏ ψ : S_odd, TauCeti.Iwasawa.charPoly O (subextTrEigenspace (O := O) ψ.1 M) := by
    rw [eProd.charPoly_eq, TauCeti.Iwasawa.charPoly_pi]
  have hmu_iff : TauCeti.Iwasawa.muInvariant O (subextTrMinusSubmodule (O := O) c M) = 0 ↔
      ∀ ψ : S_odd, TauCeti.Iwasawa.muInvariant O (subextTrEigenspace (O := O) ψ.1 M) = 0 := by
    rw [hmu, Finset.sum_eq_zero_iff]
    exact ⟨fun h ψ ↦ h ψ (Finset.mem_univ ψ), fun h ψ _ ↦ h ψ⟩
  have hpnf_sub : ∀ (S : Submodule O⟦X⟧ M),
      TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M → TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ S := by
    intro S hpnfM
    refine ⟨fun N hN ↦ ?_⟩
    let N' : Submodule O⟦X⟧ M := N.map S.subtype
    have hN'_pn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ N' :=
      hN.of_surjective
        { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        fun ⟨y, hy⟩ ↦ by rcases hy with ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hN'_bot : N' = ⊥ := hpnfM.eq_bot_of_isPseudoNull N' hN'_pn
    rw [eq_bot_iff]
    intro z hz
    have hm : z.1 ∈ N' := ⟨z, hz, rfl⟩
    rw [hN'_bot, Submodule.mem_bot] at hm
    rw [Submodule.mem_bot]
    exact Subtype.ext hm
  refine ⟨fun ψ ↦ ⟨inferInstance, htors_eig ψ⟩, hchar, hmu, hlam, hpoly, hmu_iff, fun hpnfM ↦ ?_⟩
  refine ⟨hpnf_sub _ hpnfM, fun ψ ↦ ?_⟩
  have hpnf_ψ := hpnf_sub (subextTrEigenspace (O := O) ψ.1 M) hpnfM
  have hpd_ψ := greenbergBase_hasProjectiveDimensionLE_one_iff_isPseudoNullFree.mpr hpnf_ψ
  exact ⟨hpnf_ψ, (fittChar_fitting_eq_char_of_pd_le_one (htors_eig ψ) hpd_ψ).1⟩

/-- **Inflation/Restriction Isomorphism on Odd-Character Eigenspaces**:
for a surjective homomorphism $\pi : G_{\mathrm{big}} \twoheadrightarrow G$ of finite abelian
groups with $|G_{\mathrm{big}}| \in \mathcal{O}^\times$ (hence $|K|, |G| \in \mathcal{O}^\times$
for $K = \ker\pi$), every character $\psi : G \to^\times \mathcal{O}^\times$ with inflation
$\tilde{\psi} = \psi \circ \pi$ induces canonical $\Lambda_{\mathcal{O}}$-linear isomorphisms
$$(M^K)_\psi \simeq_{\Lambda_{\mathcal{O}}} M_{\psi \circ \pi} \simeq_{\Lambda_{\mathcal{O}}}
  (M_K)_\psi$$
preserving $\mathrm{char}_{\Lambda_{\mathcal{O}}}$, $\mathrm{Fitt}_0^{\Lambda_{\mathcal{O}}}$,
$\mu_{\mathcal{O}}$, $\lambda_{\mathcal{O}}$, $\mathrm{charPoly}_{\mathcal{O}}$, and
pseudo-null-freeness. -/
theorem subextTr_inflation_restriction_oddEigenspace [Fintype G_big]
    (π : G_big →* G) (hπ : Function.Surjective π)
    (hGbig : IsUnit (Fintype.card G_big : O))
    (ψ : G →* Oˣ)
    {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra O⟦X⟧ G_big) M]
    [Module O⟦X⟧ M] [IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G_big) M]
    [Module.Finite O⟦X⟧ M] :
    let _ : Module (MonoidAlgebra O⟦X⟧ G) (galDescentInvariants (𝒪 := O⟦X⟧) π M) :=
      galDescentInvModule π hπ
    let _ : IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) (galDescentInvariants (𝒪 := O⟦X⟧) π M) :=
      (galDescent_inv_smul_and_tower π hπ).1
    let _ : Module (MonoidAlgebra O⟦X⟧ G) (galDescentCoinvariants (𝒪 := O⟦X⟧) π M) :=
      galDescentCoinvModule π hπ
    let _ : IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) (galDescentCoinvariants (𝒪 := O⟦X⟧) π M) :=
      (galDescent_coinv_smul_and_tower π hπ).1
    let ψ_big := galDescentInflateChar π ψ
    let E_inv := subextTrEigenspace (O := O) ψ (galDescentInvariants (𝒪 := O⟦X⟧) π M)
    let E_coinv := subextTrEigenspace (O := O) ψ (galDescentCoinvariants (𝒪 := O⟦X⟧) π M)
    let E_big := subextTrEigenspace (O := O) ψ_big M
    Nonempty (E_inv ≃ₗ[O⟦X⟧] E_big) ∧
      Nonempty (E_coinv ≃ₗ[O⟦X⟧] E_big) ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ E_inv = TauCeti.Iwasawa.charIdeal O⟦X⟧ E_big ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ E_coinv = TauCeti.Iwasawa.charIdeal O⟦X⟧ E_big ∧
      TauCeti.fittingIdeal O⟦X⟧ E_inv 0 = TauCeti.fittingIdeal O⟦X⟧ E_big 0 ∧
      TauCeti.fittingIdeal O⟦X⟧ E_coinv 0 = TauCeti.fittingIdeal O⟦X⟧ E_big 0 ∧
      TauCeti.Iwasawa.muInvariant O E_inv = TauCeti.Iwasawa.muInvariant O E_big ∧
      TauCeti.Iwasawa.muInvariant O E_coinv = TauCeti.Iwasawa.muInvariant O E_big ∧
      TauCeti.Iwasawa.lambdaInvariant O E_inv = TauCeti.Iwasawa.lambdaInvariant O E_big ∧
      TauCeti.Iwasawa.lambdaInvariant O E_coinv = TauCeti.Iwasawa.lambdaInvariant O E_big ∧
      TauCeti.Iwasawa.charPoly O E_inv = TauCeti.Iwasawa.charPoly O E_big ∧
      TauCeti.Iwasawa.charPoly O E_coinv = TauCeti.Iwasawa.charPoly O E_big := by
  have _ : Finite G := Finite.of_surjective π hπ
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype π.ker := Fintype.ofFinite π.ker
  let _ : Module (MonoidAlgebra O⟦X⟧ G) (galDescentInvariants (𝒪 := O⟦X⟧) π M) :=
    galDescentInvModule (𝒪 := O⟦X⟧) (M_big := M) π hπ
  have _ : IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) (galDescentInvariants (𝒪 := O⟦X⟧) π M) :=
    (galDescent_inv_smul_and_tower (𝒪 := O⟦X⟧) (M_big := M) π hπ).1
  let _ : Module (MonoidAlgebra O⟦X⟧ G) (galDescentCoinvariants (𝒪 := O⟦X⟧) π M) :=
    galDescentCoinvModule (𝒪 := O⟦X⟧) (M_big := M) π hπ
  have _ : IsScalarTower O⟦X⟧ (MonoidAlgebra O⟦X⟧ G) (galDescentCoinvariants (𝒪 := O⟦X⟧) π M) :=
    (galDescent_coinv_smul_and_tower (𝒪 := O⟦X⟧) (M_big := M) π hπ).1
  have hinv_single := (galDescent_inv_smul_and_tower (𝒪 := O⟦X⟧) (M_big := M) π hπ).2
  have hK_unit : IsUnit (Fintype.card π.ker : O) := by
    have hcard : Fintype.card G_big = Fintype.card π.ker * Fintype.card G := by
      have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
      have heq : Nat.card (G_big ⧸ π.ker) = Nat.card G :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
      rw [Nat.card_eq_fintype_card, heq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        mul_comm] at hq
      exact hq
    have hmul : IsUnit ((Fintype.card π.ker : O) * (Fintype.card G : O)) := by
      rw [← Nat.cast_mul, ← hcard]
      exact hGbig
    exact (IsUnit.mul_iff.mp hmul).1
  let ψ_big := galDescentInflateChar π ψ
  let E_inv := subextTrEigenspace (O := O) ψ (galDescentInvariants (𝒪 := O⟦X⟧) π M)
  let E_coinv := subextTrEigenspace (O := O) ψ (galDescentCoinvariants (𝒪 := O⟦X⟧) π M)
  let E_big := subextTrEigenspace (O := O) ψ_big M
  have hbig_le_inv : ∀ x : E_big, x.1 ∈ galDescentInvariants (𝒪 := O⟦X⟧) π M := fun x k hk ↦ by
    have hx : ∀ g : G_big, MonoidAlgebra.single g (1 : O⟦X⟧) • x.1 =
        PowerSeries.C (ψ_big g : O) • x.1 := x.2
    rw [hx k]
    change PowerSeries.C (ψ (π k) : O) • x.1 = x.1
    rw [MonoidHom.mem_ker.mp hk, map_one, Units.val_one, map_one, one_smul]
  let eInvBig : E_inv ≃ₗ[O⟦X⟧] E_big :=
    { toFun := fun u ↦ ⟨u.1.1, fun gb ↦ by
        have hu : ∀ g : G, MonoidAlgebra.single g (1 : O⟦X⟧) • u.1 =
            PowerSeries.C (ψ g : O) • u.1 := u.2
        have h := congrArg Subtype.val (hu (π gb))
        rw [hinv_single gb u.1] at h
        exact h⟩
      invFun := fun x ↦ ⟨⟨x.1, hbig_le_inv x⟩, fun g ↦ by
        obtain ⟨gb, rfl⟩ := hπ g
        have hx : ∀ g' : G_big, MonoidAlgebra.single g' (1 : O⟦X⟧) • x.1 =
            PowerSeries.C (ψ_big g' : O) • x.1 := x.2
        apply Subtype.ext
        rw [hinv_single gb ⟨x.1, hbig_le_inv x⟩]
        exact hx gb⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hKΛ : IsUnit (Fintype.card π.ker : O⟦X⟧) := subextTr_isUnit_card_powerSeries hK_unit
  let eICG := subextTrInvariantsEquivCoinvariants (Λ := O⟦X⟧) (M := M) π hπ hKΛ
  let eInvCoinv : E_inv ≃ₗ[O⟦X⟧] E_coinv :=
    { toFun := fun u ↦ ⟨eICG u.1, fun g ↦ by
        have hu : ∀ g' : G, MonoidAlgebra.single g' (1 : O⟦X⟧) • u.1 =
            PowerSeries.C (ψ g' : O) • u.1 := u.2
        rw [← eICG.map_smul, hu g]
        exact (eICG.restrictScalars O⟦X⟧).map_smul _ _⟩
      invFun := fun v ↦ ⟨eICG.symm v.1, fun g ↦ by
        have hv : ∀ g' : G, MonoidAlgebra.single g' (1 : O⟦X⟧) • v.1 =
            PowerSeries.C (ψ g' : O) • v.1 := v.2
        rw [← eICG.symm.map_smul, hv g]
        exact (eICG.symm.restrictScalars O⟦X⟧).map_smul _ _⟩
      left_inv := fun u ↦ Subtype.ext (eICG.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (eICG.apply_symm_apply v.1)
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add eICG u₁.1 u₂.1)
      map_smul' := fun r u ↦ Subtype.ext ((eICG.restrictScalars O⟦X⟧).map_smul r u.1) }
  let eCoinvBig : E_coinv ≃ₗ[O⟦X⟧] E_big := eInvCoinv.symm.trans eInvBig
  exact ⟨⟨eInvBig⟩, ⟨eCoinvBig⟩, eInvBig.charIdeal_eq, eCoinvBig.charIdeal_eq,
    TauCeti.fittingIdeal_congr eInvBig 0, TauCeti.fittingIdeal_congr eCoinvBig 0,
    eInvBig.muInvariant_eq, eCoinvBig.muInvariant_eq,
    eInvBig.lambdaInvariant_eq, eCoinvBig.lambdaInvariant_eq,
    eInvBig.charPoly_eq, eCoinvBig.charPoly_eq⟩

end OddCharacterEigenspaces

/-! ### 4. Prime-to-$\ell$ Cyclotomic Subextensions, Ground Realization, & Sharpness -/

section CyclotomicSubextensionsAndSharpness

private lemma subextTr_isUnit_natCast_of_unramified {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 : Type*}
    [CommRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    {n : ℕ} (hnd : ¬ ℓ ∣ n) :
    IsUnit (n : 𝒪) := by
  have hunitZ : IsUnit (n : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.mpr hnd
  have hmap := hunitZ.map (algebraMap ℤ_[ℓ] 𝒪)
  rwa [map_natCast] at hmap

/-- **Prime-to-$\ell$ Cyclotomic Subextension Transfer Theorem**:
let $\ell$ be prime, $M_0 \ge 1$, $K / \mathbb{Q}$ any $M_0$-th cyclotomic field, and
$E : \mathrm{IntermediateField}\ \mathbb{Q}\ K$ any subextension with $\ell \nmid [K : E]$.
Then:
1. $E / \mathbb{Q}$ is Galois (`IsGalois ℚ E`) with commutative Galois group;
2. restriction $\pi = \mathrm{restrictNormalHom}\ E : \mathrm{Gal}(K/\mathbb{Q})
   \twoheadrightarrow \mathrm{Gal}(E/\mathbb{Q})$ is surjective with
   $|\ker\pi| = [K : E]$ and $\ell \nmid |\ker\pi|$;
3. for every unramified finite DVR extension $\mathcal{O} / \mathbb{Z}_\ell$,
   $|\ker\pi| \in \mathcal{O}^\times$, so every finitely generated torsion
   $\Lambda_{\mathcal{O}}[\mathrm{Gal}(K/\mathbb{Q})]$-module $M$ splits canonically via the
   prime-to-$\ell$ trace projector $e_K$, transfers $\mu = 0$ and pseudo-null-freeness down to
   $M^K \simeq_{\Lambda_{\mathcal{O}}} M_K$, and satisfies exact additivity of $\mu, \lambda$ and
   multiplicativity of $\mathrm{char}$ and $\mathrm{Fitt}_0$. -/
theorem subextTr_cyclotomic_subext_primeToEll_transfer {ℓ M₀ : ℕ} [Fact ℓ.Prime] [NeZero M₀]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M₀} ℚ K]
    (E : IntermediateField ℚ K) (hnd : ¬ ℓ ∣ Module.finrank E K)
    {𝒪 : Type} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪] :
    have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {M₀} ℚ K
    let eZMod : (K ≃ₐ[ℚ] K) ≃* (ZMod M₀)ˣ := IsCyclotomicExtension.Rat.galEquivZMod M₀ K
    have hcomm : ∀ a b : K ≃ₐ[ℚ] K, a * b = b * a := fun a b ↦
      eZMod.injective (by rw [map_mul, map_mul, mul_comm])
    have _ : E.fixingSubgroup.Normal :=
      ⟨fun g hg σ ↦ by rwa [hcomm σ g, mul_inv_cancel_right]⟩
    have _ : IsGalois ℚ E := by
      have hfix : IntermediateField.fixedField E.fixingSubgroup = E :=
        IsGalois.fixedField_fixingSubgroup E
      rw [← hfix]
      exact IsGalois.of_fixedField_normal_subgroup E.fixingSubgroup
    Function.Surjective (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E) ∧
      Nat.card (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E).ker = Module.finrank E K ∧
      IsUnit (Nat.card (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E).ker : 𝒪) ∧
      (let _ : CommGroup (K ≃ₐ[ℚ] K) := { mul_comm := hcomm }
       let _ : CommGroup (E ≃ₐ[ℚ] E) :=
         { mul_comm := fun a b ↦ by
             obtain ⟨a', rfl⟩ :=
               AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) (E := K) a
             obtain ⟨b', rfl⟩ :=
               AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) (E := K) b
             rw [← map_mul, ← map_mul, hcomm a' b'] }
       ∀ (M : Type) [AddCommGroup M] [Module (MonoidAlgebra 𝒪⟦X⟧ (K ≃ₐ[ℚ] K)) M]
         [Module 𝒪⟦X⟧ M] [IsScalarTower 𝒪⟦X⟧ (MonoidAlgebra 𝒪⟦X⟧ (K ≃ₐ[ℚ] K)) M]
         [Module.Finite 𝒪⟦X⟧ M],
         Module.IsTorsion 𝒪⟦X⟧ M →
         let π := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E
         let MK := galDescentInvariants (𝒪 := 𝒪⟦X⟧) π M
         let M_K := galDescentCoinvariants (𝒪 := 𝒪⟦X⟧) π M
         TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M ≤ TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ MK ∧
           TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ MK = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ M_K ∧
           (TauCeti.Iwasawa.muInvariant 𝒪 M = 0 →
             TauCeti.Iwasawa.muInvariant 𝒪 MK = 0 ∧ TauCeti.Iwasawa.muInvariant 𝒪 M_K = 0) ∧
           (TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M →
             TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ MK ∧
               TauCeti.Iwasawa.IsPseudoNullFree 𝒪⟦X⟧ M_K ∧
               TauCeti.fittingIdeal 𝒪⟦X⟧ MK 0 = TauCeti.Iwasawa.charIdeal 𝒪⟦X⟧ MK)) := by
  have _ : IsGalois ℚ K := IsCyclotomicExtension.isGalois {M₀} ℚ K
  let eZMod : (K ≃ₐ[ℚ] K) ≃* (ZMod M₀)ˣ := IsCyclotomicExtension.Rat.galEquivZMod M₀ K
  have hcomm : ∀ a b : K ≃ₐ[ℚ] K, a * b = b * a := fun a b ↦
    eZMod.injective (by rw [map_mul, map_mul, mul_comm])
  have _ : E.fixingSubgroup.Normal :=
    ⟨fun g hg σ ↦ by rwa [hcomm σ g, mul_inv_cancel_right]⟩
  have _ : IsGalois ℚ E := by
    have hfix : IntermediateField.fixedField E.fixingSubgroup = E :=
      IsGalois.fixedField_fixingSubgroup E
    rw [← hfix]
    exact IsGalois.of_fixedField_normal_subgroup E.fixingSubgroup
  have hsurj : Function.Surjective (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E) :=
    AlgEquiv.restrictNormalHom_surjective (F := ℚ) (K₁ := E) (E := K)
  have hker_eq : (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E).ker = E.fixingSubgroup :=
    IntermediateField.restrictNormalHom_ker E
  have hcard : Nat.card (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E).ker =
      Module.finrank E K := by
    rw [hker_eq]
    exact IsGalois.card_fixingSubgroup_eq_finrank E
  have hunit : IsUnit (Nat.card (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E).ker : 𝒪) := by
    rw [hcard]
    exact subextTr_isUnit_natCast_of_unramified (ℓ := ℓ) hnd
  refine ⟨hsurj, hcard, hunit, ?_⟩
  dsimp only
  let _ : CommGroup (K ≃ₐ[ℚ] K) := { mul_comm := hcomm }
  let _ : CommGroup (E ≃ₐ[ℚ] E) :=
    { mul_comm := fun a b ↦ by
        obtain ⟨a', rfl⟩ := hsurj a
        obtain ⟨b', rfl⟩ := hsurj b
        rw [← map_mul, ← map_mul, hcomm a' b'] }
  intro M _ _ _ _ _ hM
  let π := AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := K) E
  let _ : Fintype π.ker := Fintype.ofFinite π.ker
  have hK : IsUnit (Fintype.card π.ker : 𝒪) := by
    rwa [← Nat.card_eq_fintype_card]
  have hsplit := subextTr_iwasawaInvariants_splitting (O := 𝒪) π hsurj hK hM
  have htr := subextTr_mu_zero_and_pseudoNullFree_transfer (O := 𝒪) π hsurj hK hM
  exact ⟨htr.1.2.2, hsplit.2.2.2.2.2.2.2.1,
    fun hmu0 ↦ ⟨(htr.2.1 hmu0).1, (htr.2.1 hmu0).2.1⟩,
    fun hpnf ↦ ⟨(htr.2.2.1 hpnf).1, (htr.2.2.1 hpnf).2.1, (htr.2.2.1 hpnf).2.2.2.2.2.1⟩⟩

/-- Canonical quotient homomorphism
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \twoheadrightarrow
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
@[expose]
def subextTrZMod4ToZMod2 :
    Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd g))
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (0 : ZMod 4)) =
      Multiplicative.ofAdd (0 : ZMod 2)
    rw [map_zero]
  map_mul' a b := by
    change Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
      (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
      Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd a) +
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd b))
    rw [map_add]

/-- Unique nontrivial sign character $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \to^\times
\mathcal{O}^\times$. -/
@[expose]
def subextTrSignCharZMod2 (𝒪 : Type*) [CommRing 𝒪] :
    Multiplicative (ZMod 2) →* 𝒪ˣ where
  toFun g := if (Multiplicative.toAdd g : ZMod 2) = 0 then 1 else -1
  map_one' := by simp
  map_mul' a b := by
    change (if Multiplicative.toAdd a + Multiplicative.toAdd b = (0 : ZMod 2) then (1 : 𝒪ˣ) else -1)
      = (if Multiplicative.toAdd a = (0 : ZMod 2) then (1 : 𝒪ˣ) else -1) *
        (if Multiplicative.toAdd b = (0 : ZMod 2) then (1 : 𝒪ˣ) else -1)
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    generalize Multiplicative.toAdd a = x
    generalize Multiplicative.toAdd b = y
    have hx : x = 0 ∨ x = 1 := by fin_cases x <;> [left; right] <;> rfl
    have hy : y = 0 ∨ y = 1 := by fin_cases y <;> [left; right] <;> rfl
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · simp
    · simp [h10]
    · simp [h10]
    · simp [h10, h11]

/-- Evaluation of the sign character on the nontrivial generator of $\mathbb{Z}/2\mathbb{Z}$. -/
@[simp]
theorem subextTr_signCharZMod2_ofAdd_one (𝒪 : Type*) [CommRing 𝒪] :
    subextTrSignCharZMod2 𝒪 (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := by
  change (if (1 : ZMod 2) = 0 then (1 : 𝒪ˣ) else -1) = -1
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-- **Zero-Hypothesis Ground Realization at $\ell = 11$ (Cyclotomic Subextension & Odd-Character
Inflation/Restriction)**:
1. Constructs an explicit prime-to-$11$ subextension $E \le \mathbb{Q}(\zeta_{15})$ of index
   $[\mathbb{Q}(\zeta_{15}) : E] = 2$ ($11 \nmid 2$, $11 \nmid 15$), verifying surjectivity of
   restriction $\pi : \mathrm{Gal}(\mathbb{Q}(\zeta_{15})/\mathbb{Q}) \twoheadrightarrow
   \mathrm{Gal}(E/\mathbb{Q})$ and $|\ker\pi| = 2 \in \mathbb{Z}_{11}[i]^\times$.
2. Over $\Lambda = \mathbb{Z}_{11}[i]\llbracket X \rrbracket$ and $\pi :
   \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \twoheadrightarrow
   \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ ($|K| = 2$), builds an explicit torsion
   pseudo-null-free $\mu = 0$ $\Lambda[\mathbb{Z}/4\mathbb{Z}]$-module $M = \Lambda / (X + 11)$
   carrying the inflated odd character $\tilde{\psi} = \psi \circ \pi$, verifying
   $\mu(M^K) = 0$, $\lambda(M^K) = 1$, and $\mathrm{Fitt}_0(M^K) = \mathrm{char}(M^K) = (X + 11)$.
-/
theorem subextTr_ground_cyclotomic_ell11_and_zmod4 :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : IsCyclotomicExtension {15} ℚ (CyclotomicField 15 ℚ) :=
      condCoprime_cyclotomicField_isCyclotomic 15
    let _ : IsDomain (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
    let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
      brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
    (∃ E : IntermediateField ℚ (CyclotomicField 15 ℚ),
      Module.finrank E (CyclotomicField 15 ℚ) = 2 ∧
        ¬ 11 ∣ Module.finrank E (CyclotomicField 15 ℚ)) ∧
    (let 𝒪 := BrumerSinnottGaussian 11
     let Λ := 𝒪⟦X⟧
     let π := subextTrZMod4ToZMod2
     let ψ := subextTrSignCharZMod2 𝒪
     let f : Λ := PowerSeries.X + PowerSeries.C (11 : 𝒪)
     let M := Λ ⧸ Ideal.span {f}
     let _ : Module (MonoidAlgebra Λ (Multiplicative (ZMod 4))) M :=
       Module.compHom M (brumerSinnottCharAlgHom (subextTrLiftChar (O := 𝒪)
         (galDescentInflateChar π ψ))).toRingHom
     let _ : IsScalarTower Λ (MonoidAlgebra Λ (Multiplicative (ZMod 4))) M :=
       ⟨fun r a m ↦ by
         change (brumerSinnottCharAlgHom _ (r • a)) • m = r • ((brumerSinnottCharAlgHom _ a) • m)
         rw [map_smul, smul_eq_mul, mul_smul]⟩
     Function.Surjective π ∧
       Fintype.card π.ker = 2 ∧
       TauCeti.Iwasawa.muInvariant 𝒪 (galDescentInvariants (𝒪 := Λ) π M) = 0 ∧
       TauCeti.Iwasawa.lambdaInvariant 𝒪 (galDescentInvariants (𝒪 := Λ) π M) = 1 ∧
       TauCeti.Iwasawa.charIdeal Λ (galDescentInvariants (𝒪 := Λ) π M) = Ideal.span {f} ∧
       TauCeti.fittingIdeal Λ (galDescentInvariants (𝒪 := Λ) π M) 0 = Ideal.span {f}) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : IsCyclotomicExtension {15} ℚ (CyclotomicField 15 ℚ) :=
    condCoprime_cyclotomicField_isCyclotomic 15
  let _ : IsDomain (BrumerSinnottGaussian 11) :=
    brumerSinnott_gaussian_isDomain (by norm_num : 11 % 4 = 3)
  let _ : IsDiscreteValuationRing (BrumerSinnottGaussian 11) :=
    brumerSinnott_gaussian_isDvr (by norm_num : 11 % 4 = 3)
  constructor
  · have _ : IsGalois ℚ (CyclotomicField 15 ℚ) :=
      IsCyclotomicExtension.isGalois {15} ℚ (CyclotomicField 15 ℚ)
    let eZMod : (CyclotomicField 15 ℚ ≃ₐ[ℚ] CyclotomicField 15 ℚ) ≃* (ZMod 15)ˣ :=
      IsCyclotomicExtension.Rat.galEquivZMod 15 (CyclotomicField 15 ℚ)
    let u4 : (ZMod 15)ˣ := Units.mkOfMulEqOne (4 : ZMod 15) (4 : ZMod 15) (by decide)
    let σ : CyclotomicField 15 ℚ ≃ₐ[ℚ] CyclotomicField 15 ℚ := eZMod.symm u4
    let H : Subgroup (CyclotomicField 15 ℚ ≃ₐ[ℚ] CyclotomicField 15 ℚ) := Subgroup.zpowers σ
    let E : IntermediateField ℚ (CyclotomicField 15 ℚ) := IntermediateField.fixedField H
    have hord_u4 : orderOf u4 = 2 := by
      have hsq : u4 ^ 2 = 1 := Units.ext (by decide : (4 : ZMod 15) ^ 2 = 1)
      have hne1 : u4 ≠ 1 := fun h ↦ by
        have hv : (4 : ZMod 15) = 1 := congrArg Units.val h
        exact absurd hv (by decide)
      have hdvd : orderOf u4 ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact absurd (orderOf_eq_one_iff.mp h1) hne1
      · exact h2
    have hord_σ : orderOf σ = 2 := by
      change orderOf (eZMod.symm.toMonoidHom u4) = 2
      rw [orderOf_injective eZMod.symm.toMonoidHom eZMod.symm.injective u4, hord_u4]
    have hcardH : Nat.card H = 2 := by
      rw [Nat.card_zpowers, hord_σ]
    have hfinrank : Module.finrank E (CyclotomicField 15 ℚ) = 2 := by
      rw [IntermediateField.finrank_fixedField_eq_card, hcardH]
    exact ⟨E, hfinrank, by rw [hfinrank]; decide⟩
  · obtain ⟨hfin, _, _, _, hcomp, _, _, _⟩ :=
      fittChar_gaussian_complete_unramified_dvr (ℓ := 11) (by norm_num)
    have _ : Module.Finite ℤ_[11] (BrumerSinnottGaussian 11) := hfin
    have _ : IsAdicComplete (maximalIdeal (BrumerSinnottGaussian 11))
        (BrumerSinnottGaussian 11) := hcomp
    let 𝒪 := BrumerSinnottGaussian 11
    let Λ := 𝒪⟦X⟧
    let π := subextTrZMod4ToZMod2
    let ψ := subextTrSignCharZMod2 𝒪
    let f : Λ := PowerSeries.X + PowerSeries.C (11 : 𝒪)
    let M := Λ ⧸ Ideal.span {f}
    let _ : Module (MonoidAlgebra Λ (Multiplicative (ZMod 4))) M :=
      Module.compHom M (brumerSinnottCharAlgHom (subextTrLiftChar (O := 𝒪)
        (galDescentInflateChar π ψ))).toRingHom
    let _ : IsScalarTower Λ (MonoidAlgebra Λ (Multiplicative (ZMod 4))) M :=
      ⟨fun r a m ↦ by
        change (brumerSinnottCharAlgHom _ (r • a)) • m = r • ((brumerSinnottCharAlgHom _ a) • m)
        rw [map_smul, smul_eq_mul, mul_smul]⟩
    have hπ_surj : Function.Surjective π := fun g ↦ by
      have hg : Multiplicative.toAdd g = (0 : ZMod 2) ∨
          Multiplicative.toAdd g = (1 : ZMod 2) := by
        generalize Multiplicative.toAdd g = x
        fin_cases x <;> [left; right] <;> rfl
      rcases hg with h0 | h1
      · refine ⟨Multiplicative.ofAdd (0 : ZMod 4),
          Multiplicative.toAdd.injective (by rw [h0]; decide)⟩
      · refine ⟨Multiplicative.ofAdd (1 : ZMod 4),
          Multiplicative.toAdd.injective (by rw [h1]; decide)⟩
    have hcard_ker : Fintype.card π.ker = 2 := by
      have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
      have heq : Nat.card (Multiplicative (ZMod 4) ⧸ π.ker) =
          Nat.card (Multiplicative (ZMod 2)) :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv
      rw [Nat.card_eq_fintype_card, heq, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card] at hq
      rw [show Fintype.card (Multiplicative (ZMod 4)) = 4 by decide,
        show Fintype.card (Multiplicative (ZMod 2)) = 2 by decide] at hq
      omega
    have hP_dist : (Polynomial.X + Polynomial.C (11 : 𝒪)).IsDistinguishedAt (maximalIdeal 𝒪) := by
      have h11_mem : (11 : 𝒪) ∈ maximalIdeal 𝒪 := by
        rw [(brumerSinnott_gaussian_unramified_and_finite (ℓ := 11) (by norm_num)).1.symm]
        exact Ideal.mem_span_singleton_self _
      refine { toIsWeaklyEisensteinAt := ⟨fun {k} hk ↦ ?_⟩, monic := Polynomial.monic_X_add_C _ }
      rw [Polynomial.natDegree_X_add_C] at hk
      obtain rfl : k = 0 := by omega
      simpa using h11_mem
    have hH_f : f.IsWeierstrassFactorization (Polynomial.X + Polynomial.C (11 : 𝒪)) 1 := by
      rw [show f = ((Polynomial.X + Polynomial.C (11 : 𝒪) : 𝒪[X]) : Λ) by simp [f]]
      exact hP_dist.isWeierstrassFactorizationAt
    have hf_ne : f ≠ 0 := fun h0 ↦ by
      have hmu := hH_f.muInvariant_eq_zero
      rw [h0, PowerSeries.muInvariant_zero] at hmu
      exact ENat.top_ne_zero hmu
    obtain ⟨_, _, _, hfitM, hcharM⟩ :=
      fittChar_quotient_span_singleton_properties (O := 𝒪) hf_ne
    have hMK_top : galDescentInvariants (𝒪 := Λ) π M = ⊤ := eq_top_iff.mpr fun x _ k hk ↦ by
      change (brumerSinnottCharAlgHom (subextTrLiftChar (O := 𝒪) (galDescentInflateChar π ψ))
        (MonoidAlgebra.single k (1 : Λ))) • x = x
      rw [brumerSinnott_charAlgHom_single_one]
      change PowerSeries.C (ψ (π k) : 𝒪) • x = x
      rw [MonoidHom.mem_ker.mp hk, map_one, Units.val_one, map_one, one_smul]
    let eTop : galDescentInvariants (𝒪 := Λ) π M ≃ₗ[Λ] M :=
      (LinearEquiv.ofEq _ _ hMK_top).trans Submodule.topEquiv
    have hmuM : TauCeti.Iwasawa.muInvariant 𝒪 M = 0 := by
      rw [← TauCeti.Iwasawa.seriesMu_def]
      have hcoe := TauCeti.Iwasawa.coe_seriesMu_eq_powerSeries_muInvariant hf_ne
      rw [hH_f.muInvariant_eq_zero] at hcoe
      exact Nat.cast_injective hcoe
    have hlamM : TauCeti.Iwasawa.lambdaInvariant 𝒪 M = 1 := by
      rw [← TauCeti.Iwasawa.seriesLambda_def,
        TauCeti.Iwasawa.seriesLambda_eq_powerSeries_lambdaInvariant f,
        ← hH_f.natDegree_eq_lambdaInvariant, Polynomial.natDegree_X_add_C]
    exact ⟨hπ_surj, hcard_ker, eTop.muInvariant_eq.trans hmuM, eTop.lambdaInvariant_eq.trans hlamM,
      eTop.charIdeal_eq.trans hcharM, (TauCeti.fittingIdeal_congr eTop 0).trans hfitM⟩

/-- **Sharpness Counterexample ($\ell \mid |K|$ Destroys the Trace Projector)**:
at $\ell = 11$ with $K = \mathrm{Multiplicative}(\mathbb{Z}/11\mathbb{Z})$ ($|K| = 11$):
1. $|K| = 11$ is NOT a unit in $\Lambda = \mathbb{Z}_{11}\llbracket X \rrbracket$;
2. NO element $e \in \Lambda[K]$ satisfies simultaneously $[k] \cdot e = e$ for all $k \in K$ and
   augmentation $\varepsilon(e) = 1$, proving the prime-to-$\ell$ hypothesis $\ell \nmid |K|$ is
   strictly necessary for the trace projector splitting. -/
theorem subextTr_sharpness_ell_dvd_kernel_breaks_splitting :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let Λ := ℤ_[11]⟦X⟧
    let K := Multiplicative (ZMod 11)
    ¬ IsUnit (Fintype.card K : Λ) ∧
      ¬ ∃ e : MonoidAlgebra Λ K,
        (∀ k : K, MonoidAlgebra.single k (1 : Λ) * e = e) ∧
        brumerSinnottCharAlgHom (1 : K →* Λˣ) e = 1 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let Λ := ℤ_[11]⟦X⟧
  let K := Multiplicative (ZMod 11)
  have hcard : Fintype.card K = 11 := by decide
  have hnot_unit : ¬ IsUnit (Fintype.card K : Λ) := by
    intro hu
    rw [hcard] at hu
    have hconst : IsUnit (PowerSeries.constantCoeff ((11 : ℕ) : Λ)) :=
      hu.map PowerSeries.constantCoeff
    rw [map_natCast] at hconst
    exact PadicInt.irreducible_p.not_isUnit hconst
  refine ⟨hnot_unit, ?_⟩
  have hshift : ∀ (k : K) (a : MonoidAlgebra Λ K),
      (MonoidAlgebra.single k (1 : Λ) * a).coeff k = a.coeff (1 : K) := by
    intro k a
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
        MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single]
      by_cases hg : g = 1
      · subst hg; simp
      · simp [hg]
    | add a b ha hb =>
      rw [mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, ha, hb]
    | smul r a ha =>
      rw [mul_smul_comm, MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_smul,
        Finsupp.smul_apply, Finsupp.smul_apply, ha]
  rintro ⟨e, hinv, haug⟩
  have hcoeff_eq : ∀ k : K, e.coeff k = e.coeff (1 : K) := fun k ↦ by
    have hmul := congrArg (fun a : MonoidAlgebra Λ K ↦ a.coeff k) (hinv k)
    exact ((hshift k e).symm.trans hmul).symm
  have he_sum : e = ∑ k : K, MonoidAlgebra.single k (e.coeff (1 : K)) :=
    MonoidAlgebra.ext (Finsupp.ext fun k ↦ by
      change e.coeff k = (∑ k' : K, MonoidAlgebra.single k' (e.coeff (1 : K))).coeff k
      rw [brumerSinnott_coeff_sum_single]
      exact hcoeff_eq k)
  have haug_val : brumerSinnottCharAlgHom (1 : K →* Λˣ) e =
      (Fintype.card K : Λ) * e.coeff (1 : K) := by
    conv_lhs => rw [he_sum]
    rw [map_sum]
    have hterm : ∀ k : K,
        brumerSinnottCharAlgHom (1 : K →* Λˣ) (MonoidAlgebra.single k (e.coeff (1 : K))) =
          e.coeff (1 : K) := fun k ↦ by
      rw [brumerSinnott_charAlgHom_single, MonoidHom.one_apply, Units.val_one, mul_one]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [haug_val] at haug
  exact hnot_unit (IsUnit.of_mul_eq_one _ haug)

end CyclotomicSubextensionsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold

end
