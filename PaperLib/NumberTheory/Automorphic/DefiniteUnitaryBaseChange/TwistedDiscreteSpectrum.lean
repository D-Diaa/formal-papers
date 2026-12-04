/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange.Defs

import PaperLib.RepresentationTheory.ClassicalGroups.PlancherelFormalDegree.HilbertSchurLemma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Unitary Intertwiners, Swapped-Pair Vanishing Traces, and Conjugate-Contragredient Duality

This module develops representation-theoretic and adelic Satake foundations for $\theta$-twisted
spectral isolation on general linear groups over CM number fields:

1. **Unitary $\theta$-intertwiner Schur circle uniqueness and involutive sign dichotomy**:
   for a unitary topologically irreducible representation $\pi$ on a complete complex Hilbert space
   $H$ and $\theta : G \simeq_* G$, unitary $\theta$-intertwiners $I_1, I_2$ satisfy
   $I_2 = c \bullet I_1$ with $\|c\| = 1$, and $I_1^2 = I_2^2 = \mathrm{id}_H$ forces
   $I_2 = I_1 \lor I_2 = -I_1$.
2. **Block-swap trace vanishing and $\tau$-fixed trace localization**:
   swapped block operators on $M \times M$, $H \times H$, $\mathrm{Fin}\,d \times \mathrm{Fin}\,2$,
   $\mathrm{Fin}\,2 \to \mathrm{Fin}\,d \to R$, and non-$\tau$-fixed summands of
   $\prod_{i : \iota} M_i$ have trace $0$.
3. **Contragredient and conjugate-contragredient automorphisms on $\mathrm{GL}_m$**:
   `glContraEquiv` and `glConjContraEquiv`, compatible with `glOfAdicCompletion`,
   `glOfCompletion`, `diagonalGL`, `fundamentalCoweightDiag`, `revPermGL`, and
   `localHyperspecialSubgroup`.
4. **CM prime residue-norm invariance and shifted `unramifiedSatakeInvPoly` duality**:
   $\mathcal{O}_E / \bar{w} \simeq_{+*} \mathcal{O}_E / w$, `absNorm_conjPrime`, palindromic
   reciprocal coefficient duality, and shifted `unramifiedSatakeInvPoly` duality at `conjPrime E w`.
5. **Non-vacuity realizations and hypothesis-sharpness counterexamples**:
   explicit $2$-dimensional non-abelian realization and sharpness of each hypothesis.

## Main definitions

* `DefiniteUnitaryBaseChange.twistContRep`, `DefiniteUnitaryBaseChange.IsTwistedIntertwiner`,
  `DefiniteUnitaryBaseChange.IsUnitaryTwistedIntertwiner`,
  `DefiniteUnitaryBaseChange.IsInvolutiveUnitaryTwistedIntertwiner`.
* `DefiniteUnitaryBaseChange.blockSwapLinearMap`, `DefiniteUnitaryBaseChange.swapPermMatrix`,
  `DefiniteUnitaryBaseChange.finTwoBlockSwapLinearMap`,
  `DefiniteUnitaryBaseChange.permTwistedPiLinearMap`.
* `DefiniteUnitaryBaseChange.glContraEquiv`, `DefiniteUnitaryBaseChange.glRingEquiv`,
  `DefiniteUnitaryBaseChange.glConjContraEquiv`, `DefiniteUnitaryBaseChange.revPermGL`,
  `DefiniteUnitaryBaseChange.quotientComapRingEquiv`,
  `DefiniteUnitaryBaseChange.conjPrimeQuotientRingEquiv`.

## Main results

* `DefiniteUnitaryBaseChange.exists_norm_eq_one_smul_of_unitaryTwistedIntertwiner`,
  `DefiniteUnitaryBaseChange.sq_eq_one_of_involutive_smul`,
  `DefiniteUnitaryBaseChange.eq_or_eq_neg_of_involutiveUnitaryTwistedIntertwiner`,
  `DefiniteUnitaryBaseChange.exists_sign_twisted_trace_eq`.
* `DefiniteUnitaryBaseChange.trace_blockSwapLinearMap`,
  `DefiniteUnitaryBaseChange.trace_prodMap_comp_swap_clm`,
  `DefiniteUnitaryBaseChange.trace_blockDiagonal_mul_swapPermMatrix`,
  `DefiniteUnitaryBaseChange.trace_finTwoBlockSwapLinearMap`,
  `DefiniteUnitaryBaseChange.trace_permTwistedPiLinearMap_eq_sum_fixed`.
* `DefiniteUnitaryBaseChange.involutive_glContraEquiv`,
  `DefiniteUnitaryBaseChange.involutive_glConjContraEquiv`,
  `DefiniteUnitaryBaseChange.revPermGL_conj_glContraEquiv_fundamentalCoweightDiag`,
  `DefiniteUnitaryBaseChange.glContraEquiv_glOfAdicCompletion`,
  `DefiniteUnitaryBaseChange.glContraEquiv_mem_localHyperspecialSubgroup_iff`.
* `DefiniteUnitaryBaseChange.absNorm_conjPrime`,
  `DefiniteUnitaryBaseChange.coeff_unramifiedSatakeInvPoly_inv`,
  `DefiniteUnitaryBaseChange.shifted_unramifiedSatakeInvPoly_conjPrime_eq`,
  `DefiniteUnitaryBaseChange.prod_shifted_unramifiedSatakeInvPoly_conjPrime_eq`.

## References

* J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, Annals of Mathematics Studies, vol. 120, Princeton University Press, Princeton, NJ,
  1989, Chapters 1–2, ISBN 978-0-691-08517-3.
* C. Moeglin and J.-L. Waldspurger, *Le spectre résiduel de $\mathrm{GL}(n)$*, Annales
  Scientifiques de l'École Normale Supérieure (4) 22 (1989), no. 4, 605–674,
  doi:10.24033/asens.1595.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, Astérisque 336 (2011), Sections
  3.4–4.2, ISBN 978-2-85629-304-1.

## Tags

twisted trace, Schur lemma, unitary intertwiner, contragredient representation, CM field,
Satake polynomial, conjugate self-dual, base change
-/

public noncomputable section

namespace PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange

open Complex IsDedekindDomain Matrix NumberField Polynomial
open scoped BigOperators ComplexConjugate InnerProductSpace MatrixGroups NumberField
open scoped RestrictedProduct Topology WithZero

/-! ### 1. Unitary $\theta$-Intertwiners and Hilbert Schur Sign Dichotomy -/

section TwistedIntertwinerSchur

section BasicTwist

variable {G H : Type*} [Group G] [TopologicalSpace H] [AddCommGroup H]
  [IsTopologicalAddGroup H] [Module ℂ H]

/-- Pullback continuous representation $\pi^\theta(g) = \pi(\theta(g))$ along
$\theta : G \simeq_* G$. -/
@[expose]
def twistContRep (θ : G ≃* G) (π : ContRepresentation ℂ G H) : ContRepresentation ℂ G H :=
  ContRepresentation.ofMonoidHom (π.toMonoidHom.comp θ.toMonoidHom)

/-- Evaluation of `twistContRep θ π` at `g` and `v`. -/
@[simp]
theorem twistContRep_apply (θ : G ≃* G) (π : ContRepresentation ℂ G H) (g : G) (v : H) :
    twistContRep θ π g v = π (θ g) v := rfl

/-- Twisting by `MulEquiv.refl G` leaves `π` unchanged. -/
@[simp]
theorem twistContRep_refl (π : ContRepresentation ℂ G H) :
    twistContRep (MulEquiv.refl G) π = π := by cases π; rfl

/-- Contravariant functoriality of `twistContRep` under `MulEquiv.trans`. -/
theorem twistContRep_trans (θ₁ θ₂ : G ≃* G) (π : ContRepresentation ℂ G H) :
    twistContRep (θ₁.trans θ₂) π = twistContRep θ₁ (twistContRep θ₂ π) := rfl

/-- Twisting twice by an involutive automorphism $\theta$ recovers $\pi$. -/
theorem twistContRep_involutive {θ : G ≃* G} (hθ : Function.Involutive θ)
    (π : ContRepresentation ℂ G H) :
    twistContRep θ (twistContRep θ π) = π := by
  rw [← twistContRep_trans, show θ.trans θ = MulEquiv.refl G from MulEquiv.ext hθ,
    twistContRep_refl]

/-- Bounded $\theta$-intertwiner predicate $I \circ \pi(g) = \pi(\theta(g)) \circ I$ for all
$g \in G$. -/
@[expose]
def IsTwistedIntertwiner (π : ContRepresentation ℂ G H) (θ : G ≃* G) (I : H →L[ℂ] H) : Prop :=
  ∀ g : G, I.comp (π g) = (π (θ g)).comp I

/-- When $\theta$ is involutive, the composition $I_1 \circ I_2$ of two $\theta$-intertwiners
commutes with every $\pi(g)$ ($g \in G$). -/
theorem comp_twistedIntertwiner_commute_of_involutive {π : ContRepresentation ℂ G H} {θ : G ≃* G}
    (hθ : Function.Involutive θ) {I₁ I₂ : H →L[ℂ] H}
    (hI₁ : IsTwistedIntertwiner π θ I₁) (hI₂ : IsTwistedIntertwiner π θ I₂) (g : G) :
    (I₁.comp I₂).comp (π g) = (π g).comp (I₁.comp I₂) := by
  rw [ContinuousLinearMap.comp_assoc, hI₂ g, ← ContinuousLinearMap.comp_assoc, hI₁ (θ g),
    hθ g, ContinuousLinearMap.comp_assoc]

end BasicTwist

/-- Twisting by a group automorphism preserves `TopologicalGroup.IsTopologicallyIrreducible`. -/
theorem isTopologicallyIrreducible_twistContRep_iff {G H : Type*} [Group G]
    [NormedAddCommGroup H] [Module ℂ H] (θ : G ≃* G) (π : ContRepresentation ℂ G H) :
    TopologicalGroup.IsTopologicallyIrreducible (twistContRep θ π) ↔
      TopologicalGroup.IsTopologicallyIrreducible π := by
  refine ⟨fun h ↦ ⟨h.nontrivial, fun W hWc hWi ↦ h.eq_bot_or_eq_top W hWc fun g v hv ↦
      hWi (θ g) v hv⟩,
    fun h ↦ ⟨h.nontrivial, fun W hWc hWi ↦ h.eq_bot_or_eq_top W hWc fun g v hv ↦ ?_⟩⟩
  simpa only [twistContRep_apply, MulEquiv.apply_symm_apply] using hWi (θ.symm g) v hv

private lemma hsIrreducible_of_topologicallyIrreducible {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H}
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π) :
    PlancherelFormalDegree.HilbertSchurLemma.IsTopologicallyIrreducible π :=
  ⟨hirr.nontrivial, fun W hW ↦ hirr.eq_bot_or_eq_top W hW.1 hW.2⟩

section CompleteHilbert

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Twisting preserves membership in `unitary (H →L[ℂ] H)`. -/
theorem mem_unitary_twistContRep (θ : G ≃* G) {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H)) (g : G) :
    twistContRep θ π g ∈ unitary (H →L[ℂ] H) := hπ (θ g)

/-- Unitary $\theta$-intertwiner predicate: $I \in \mathrm{U}(H)$ and
`IsTwistedIntertwiner π θ I`. -/
@[expose]
def IsUnitaryTwistedIntertwiner (π : ContRepresentation ℂ G H) (θ : G ≃* G)
    (I : H →L[ℂ] H) : Prop :=
  I ∈ unitary (H →L[ℂ] H) ∧ IsTwistedIntertwiner π θ I

/-- Involutive unitary $\theta$-intertwiner predicate: $I \in \mathrm{U}(H)$,
$I \circ I = \mathrm{id}_H$, and $I \circ \pi(g) = \pi(\theta(g)) \circ I$ for all $g \in G$. -/
@[expose]
def IsInvolutiveUnitaryTwistedIntertwiner (π : ContRepresentation ℂ G H) (θ : G ≃* G)
    (I : H →L[ℂ] H) : Prop :=
  I ∈ unitary (H →L[ℂ] H) ∧ I.comp I = ContinuousLinearMap.id ℂ H ∧ IsTwistedIntertwiner π θ I

/-- Every involutive unitary $\theta$-intertwiner is a unitary $\theta$-intertwiner. -/
theorem IsInvolutiveUnitaryTwistedIntertwiner.toIsUnitaryTwistedIntertwiner
    {π : ContRepresentation ℂ G H} {θ : G ≃* G} {I : H →L[ℂ] H}
    (hI : IsInvolutiveUnitaryTwistedIntertwiner π θ I) :
    IsUnitaryTwistedIntertwiner π θ I := ⟨hI.1, hI.2.2⟩

/-- Negating an involutive unitary $\theta$-intertwiner preserves the predicate. -/
theorem IsInvolutiveUnitaryTwistedIntertwiner.neg {π : ContRepresentation ℂ G H} {θ : G ≃* G}
    {I : H →L[ℂ] H} (hI : IsInvolutiveUnitaryTwistedIntertwiner π θ I) :
    IsInvolutiveUnitaryTwistedIntertwiner π θ (-I) := by
  refine ⟨?_, ?_, fun g ↦ ?_⟩
  · rw [Unitary.mem_iff, star_neg, neg_mul_neg, neg_mul_neg]; exact Unitary.mem_iff.mp hI.1
  · rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, neg_neg]; exact hI.2.1
  · rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, hI.2.2 g]

/-- Scaling a unitary $\theta$-intertwiner by $c \in \mathbb{C}$ with $\|c\| = 1$ preserves
`IsUnitaryTwistedIntertwiner`. -/
theorem IsUnitaryTwistedIntertwiner.smul_of_norm_eq_one {π : ContRepresentation ℂ G H}
    {θ : G ≃* G} {I : H →L[ℂ] H} (hI : IsUnitaryTwistedIntertwiner π θ I)
    {c : ℂ} (hc : ‖c‖ = 1) :
    IsUnitaryTwistedIntertwiner π θ (c • I) := by
  have hc_unit : c ∈ unitary ℂ := by
    rw [Unitary.mem_iff, Complex.star_def, mul_comm (conj c) c, Complex.mul_conj', hc]; norm_num
  refine ⟨Unitary.smul_mem_of_mem hc_unit hI.1, fun g ↦ ?_⟩
  rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, hI.2 g]

/-- An involutive operator on a complete complex Hilbert space is unitary iff it is self-adjoint. -/
theorem mem_unitary_iff_isSelfAdjoint_of_comp_self_eq_id {I : H →L[ℂ] H}
    (hsq : I.comp I = ContinuousLinearMap.id ℂ H) :
    I ∈ unitary (H →L[ℂ] H) ↔ IsSelfAdjoint I := by
  have hmul : I * I = 1 := hsq
  refine ⟨fun hu ↦ isSelfAdjoint_iff.mpr ?_, fun hsa ↦ ?_⟩
  · calc
      star I = star I * (I * I) := by rw [hmul, mul_one]
      _ = (star I * I) * I := (mul_assoc _ _ _).symm
      _ = I := by rw [Unitary.star_mul_self_of_mem hu, one_mul]
  · rw [Unitary.mem_iff, hsa.star_eq, hmul]; exact ⟨rfl, rfl⟩

/-- Every involutive unitary $\theta$-intertwiner on a complete Hilbert space is self-adjoint. -/
theorem IsInvolutiveUnitaryTwistedIntertwiner.isSelfAdjoint {π : ContRepresentation ℂ G H}
    {θ : G ≃* G} {I : H →L[ℂ] H} (hI : IsInvolutiveUnitaryTwistedIntertwiner π θ I) :
    IsSelfAdjoint I :=
  (mem_unitary_iff_isSelfAdjoint_of_comp_self_eq_id hI.2.1).mp hI.1

/-- For any unitary representation $\pi$ and $\theta$-intertwiners $I_1, I_2$, the composition
$I_1^* \circ I_2$ commutes with every $\pi(g)$ ($g \in G$). -/
theorem adjoint_comp_twistedIntertwiner_commute {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H)) {θ : G ≃* G} {I₁ I₂ : H →L[ℂ] H}
    (hI₁ : IsTwistedIntertwiner π θ I₁) (hI₂ : IsTwistedIntertwiner π θ I₂) (g : G) :
    ((ContinuousLinearMap.adjoint I₁).comp I₂).comp (π g) =
      (π g).comp ((ContinuousLinearMap.adjoint I₁).comp I₂) := by
  have hπ_unit : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hπ
  have hπθ_unit : (twistContRep θ π).IsUnitary :=
    (ContRepresentation.isUnitary_iff_mem_unitary (twistContRep θ π)).mpr
      (mem_unitary_twistContRep θ hπ)
  have hadj : (ContinuousLinearMap.adjoint I₁).comp (π (θ g)) =
      (π g).comp (ContinuousLinearMap.adjoint I₁) :=
    PlancherelFormalDegree.HilbertSchurLemma.adjoint_intertwining
      (π₁ := π) (π₂ := twistContRep θ π) hπ_unit hπθ_unit I₁ hI₁ g
  rw [ContinuousLinearMap.comp_assoc, hI₂ g, ← ContinuousLinearMap.comp_assoc, hadj,
    ContinuousLinearMap.comp_assoc]

/-- **Unitary $\theta$-Intertwiner Schur Scalar Theorem**: for any unitary topologically
irreducible representation $\pi$ on a complete complex Hilbert space $H$ and unitary
$\theta$-intertwiners $I_1, I_2$, there exists $c \in \mathbb{C}$ with $\|c\| = 1$ and
$I_2 = c \bullet I_1$. -/
theorem exists_norm_eq_one_smul_of_unitaryTwistedIntertwiner {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {θ : G ≃* G} {I₁ I₂ : H →L[ℂ] H}
    (hI₁ : IsUnitaryTwistedIntertwiner π θ I₁) (hI₂ : IsUnitaryTwistedIntertwiner π θ I₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ I₂ = c • I₁ := by
  have hπ_unit : π.IsUnitary := (ContRepresentation.isUnitary_iff_mem_unitary π).mpr hπ
  obtain ⟨c, hc, _⟩ :=
    PlancherelFormalDegree.HilbertSchurLemma.unitary_schur_scalar_of_topologicallyIrreducible
      hπ_unit (hsIrreducible_of_topologicallyIrreducible hirr)
      ((ContinuousLinearMap.adjoint I₁).comp I₂)
      (adjoint_comp_twistedIntertwiner_commute hπ hI₁.2 hI₂.2)
  have hI₁_right : I₁.comp (ContinuousLinearMap.adjoint I₁) = ContinuousLinearMap.id ℂ H := by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint]
    exact Unitary.mul_star_self_of_mem hI₁.1
  have hI₂_eq : I₂ = c • I₁ := by
    calc I₂ = (I₁.comp (ContinuousLinearMap.adjoint I₁)).comp I₂ := by
          rw [hI₁_right, ContinuousLinearMap.id_comp]
      _ = I₁.comp (c • ContinuousLinearMap.id ℂ H) := by rw [ContinuousLinearMap.comp_assoc, hc]
      _ = c • I₁ := by rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have h1 : (1 : H →L[ℂ] H) = (star c * c) • (1 : H →L[ℂ] H) := by
    calc (1 : H →L[ℂ] H) = star I₂ * I₂ := (Unitary.star_mul_self_of_mem hI₂.1).symm
      _ = (star c • star I₁) * (c • I₁) := by rw [hI₂_eq, star_smul]
      _ = (star c * c) • (star I₁ * I₁) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = (star c * c) • 1 := by rw [Unitary.star_mul_self_of_mem hI₁.1]
  have _ : Nontrivial H := hirr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have happ : v₀ = (star c * c) • v₀ := congrArg (fun L : H →L[ℂ] H ↦ L v₀) h1
  have hsc : star c * c = 1 := (smul_left_injective ℂ hv₀ ((one_smul ℂ v₀).trans happ)).symm
  rw [Complex.star_def, mul_comm (conj c) c, Complex.mul_conj'] at hsc
  have hn : ‖c‖ ^ 2 = 1 := by exact_mod_cast hsc
  exact ⟨c, (sq_eq_sq₀ (norm_nonneg c) zero_le_one).mp (hn.trans (one_pow 2).symm), hI₂_eq⟩

/-- Unique-scalar refinement of `exists_norm_eq_one_smul_of_unitaryTwistedIntertwiner`. -/
theorem existsUnique_smul_of_unitaryTwistedIntertwiner {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {θ : G ≃* G} {I₁ I₂ : H →L[ℂ] H}
    (hI₁ : IsUnitaryTwistedIntertwiner π θ I₁)
    (hI₂ : IsUnitaryTwistedIntertwiner π θ I₂) :
    ∃! c : ℂ, ‖c‖ = 1 ∧ I₂ = c • I₁ := by
  obtain ⟨c, hc_norm, hc_eq⟩ :=
    exists_norm_eq_one_smul_of_unitaryTwistedIntertwiner hπ hirr hI₁ hI₂
  refine ⟨c, ⟨hc_norm, hc_eq⟩, fun c' ⟨_, hc'_eq⟩ ↦ ?_⟩
  have _ : Nontrivial H := hirr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have hI₁v₀ : I₁ v₀ ≠ 0 := fun h0 ↦ hv₀ <| by
    have hleft : (star I₁ * I₁) v₀ = v₀ := by rw [Unitary.star_mul_self_of_mem hI₁.1]; rfl
    rw [mul_apply_eq_comp, h0, map_zero] at hleft; exact hleft.symm
  have happ := congrArg (fun L : H →L[ℂ] H ↦ L v₀) (hc'_eq.symm.trans hc_eq)
  simp only [smul_apply] at happ
  exact smul_left_injective ℂ hI₁v₀ happ

/-- On a nontrivial complex normed space, if two involutive bounded operators satisfy
$I_2 = c \bullet I_1$, then $c^2 = 1$. -/
theorem sq_eq_one_of_involutive_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [Nontrivial V] {I₁ I₂ : V →L[ℂ] V}
    (hI₁ : I₁.comp I₁ = ContinuousLinearMap.id ℂ V)
    (hI₂ : I₂.comp I₂ = ContinuousLinearMap.id ℂ V)
    {c : ℂ} (hc : I₂ = c • I₁) :
    c ^ 2 = 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hsq : ContinuousLinearMap.id ℂ V = (c ^ 2) • ContinuousLinearMap.id ℂ V := by
    calc
      ContinuousLinearMap.id ℂ V = I₂.comp I₂ := hI₂.symm
      _ = (c ^ 2) • ContinuousLinearMap.id ℂ V := by
          rw [hc, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
            ← sq, hI₁]
  have happ : v₀ = (c ^ 2) • v₀ := congrArg (fun L : V →L[ℂ] V ↦ L v₀) hsq
  exact (smul_left_injective ℂ hv₀ ((one_smul ℂ v₀).trans happ)).symm

/-- **Involutive Unitary $\theta$-Intertwiner Sign Dichotomy**: for any unitary topologically
irreducible representation $\pi$ on a complete complex Hilbert space $H$ and involutive unitary
$\theta$-intertwiners $I_1, I_2$, either $I_2 = I_1$ or $I_2 = -I_1$. -/
theorem eq_or_eq_neg_of_involutiveUnitaryTwistedIntertwiner {π : ContRepresentation ℂ G H}
    (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π)
    {θ : G ≃* G} {I₁ I₂ : H →L[ℂ] H}
    (hI₁ : IsInvolutiveUnitaryTwistedIntertwiner π θ I₁)
    (hI₂ : IsInvolutiveUnitaryTwistedIntertwiner π θ I₂) :
    I₂ = I₁ ∨ I₂ = -I₁ := by
  have _ : Nontrivial H := hirr.nontrivial
  obtain ⟨c, _, hc_eq⟩ := exists_norm_eq_one_smul_of_unitaryTwistedIntertwiner hπ hirr
    hI₁.toIsUnitaryTwistedIntertwiner hI₂.toIsUnitaryTwistedIntertwiner
  rcases sq_eq_one_iff.mp (sq_eq_one_of_involutive_smul hI₁.2.1 hI₂.2.1 hc_eq) with rfl | rfl
  · exact Or.inl (hc_eq.trans (one_smul ℂ I₁))
  · exact Or.inr (hc_eq.trans (neg_one_smul ℂ I₁))

/-- On a nontrivial complete Hilbert space, no unitary operator equals its own negation. -/
theorem ne_neg_self_of_mem_unitary [Nontrivial H] {I : H →L[ℂ] H}
    (hI : I ∈ unitary (H →L[ℂ] H)) :
    I ≠ -I := fun heq ↦ by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : H)
  have h2 : (2 : ℂ) • I v₀ = 0 := by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp (congrArg (fun L : H →L[ℂ] H ↦ L v₀) heq)
  have hIv₀ : I v₀ = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hleft : (star I * I) v₀ = v₀ := by rw [Unitary.star_mul_self_of_mem hI]; rfl
  rw [mul_apply_eq_comp, hIv₀, map_zero] at hleft
  exact hv₀ hleft.symm

end CompleteHilbert

/-- **Sign Rigidity of $\theta$-Twisted Trace**: on a finite-dimensional unitary irreducible
representation $\pi$, changing an involutive unitary $\theta$-intertwiner from $I_1$ to $I_2$
multiplies $\mathrm{tr}(T \circ I)$ by a universal sign $\varepsilon \in \{1, -1\}$. -/
theorem exists_sign_twisted_trace_eq {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {π : ContRepresentation ℂ G H} (hπ : ∀ g : G, π g ∈ unitary (H →L[ℂ] H))
    (hirr : TopologicalGroup.IsTopologicallyIrreducible π) {θ : G ≃* G} {I₁ I₂ : H →L[ℂ] H}
    (hI₁ : IsInvolutiveUnitaryTwistedIntertwiner π θ I₁)
    (hI₂ : IsInvolutiveUnitaryTwistedIntertwiner π θ I₂) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ T : H →L[ℂ] H,
      LinearMap.trace ℂ H (T.comp I₂).toLinearMap =
        ε * LinearMap.trace ℂ H (T.comp I₁).toLinearMap := by
  rcases eq_or_eq_neg_of_involutiveUnitaryTwistedIntertwiner hπ hirr hI₁ hI₂ with rfl | rfl
  · exact ⟨1, Or.inl rfl, fun _ ↦ (one_mul _).symm⟩
  · refine ⟨-1, Or.inr rfl, fun T ↦ ?_⟩
    rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.toLinearMap_neg, map_neg, neg_one_mul]

end TwistedIntertwinerSchur

/-! ### 2. Swapped-Pair Vanishing Trace and $\tau$-Fixed Spectral Localization -/

section SwappedPairVanishingTrace

/-- Block-diagonal operator $(x, y) \mapsto (A x, B y)$ composed with the swap involution
$(x, y) \mapsto (y, x)$ on $M \times M$, sending $(x, y) \mapsto (A y, B x)$. -/
@[expose]
def blockSwapLinearMap {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (A B : M →ₗ[R] M) : (M × M) →ₗ[R] (M × M) :=
  (LinearMap.prodMap A B).comp (LinearEquiv.prodComm R M M).toLinearMap

/-- Pointwise action of `blockSwapLinearMap A B` on $(x, y) \in M \times M$. -/
@[simp]
theorem blockSwapLinearMap_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (A B : M →ₗ[R] M) (p : M × M) : blockSwapLinearMap A B p = (A p.2, B p.1) := rfl

/-- Decomposition of `blockSwapLinearMap A B` into off-diagonal injection-projection summands. -/
theorem blockSwapLinearMap_eq_inl_comp_snd_add_inr_comp_fst {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] (A B : M →ₗ[R] M) :
    blockSwapLinearMap A B = (LinearMap.inl R M M).comp (A.comp (LinearMap.snd R M M)) +
      (LinearMap.inr R M M).comp (B.comp (LinearMap.fst R M M)) :=
  LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)

/-- **Swapped-Pair Vanishing Trace Law on $M \times M$**: for any finite free module $M$ over a
commutative ring $R$ and endomorphisms $A, B : M \to_l[R] M$, `blockSwapLinearMap A B` has trace
identically $0$. -/
@[simp]
theorem trace_blockSwapLinearMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (A B : M →ₗ[R] M) :
    LinearMap.trace R (M × M) (blockSwapLinearMap A B) = 0 := by
  rw [blockSwapLinearMap_eq_inl_comp_snd_add_inr_comp_fst, map_add,
    LinearMap.trace_comp_comm' (A.comp (LinearMap.snd R M M)) (LinearMap.inl R M M),
    LinearMap.trace_comp_comm' (B.comp (LinearMap.fst R M M)) (LinearMap.inr R M M)]
  have h1 : (A.comp (LinearMap.snd R M M)).comp (LinearMap.inl R M M) = 0 := by ext; simp
  have h2 : (B.comp (LinearMap.fst R M M)).comp (LinearMap.inr R M M) = 0 := by ext; simp
  rw [h1, h2, map_zero, add_zero]

/-- **Reverse-Order Swapped-Pair Vanishing Trace on $M \times M$**: composing the swap involution
on the left with $(x, y) \mapsto (A x, B y)$ also has trace $0$. -/
@[simp]
theorem trace_swap_comp_prodMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (A B : M →ₗ[R] M) :
    LinearMap.trace R (M × M)
      ((LinearEquiv.prodComm R M M).toLinearMap.comp (LinearMap.prodMap A B)) = 0 := by
  rw [show (LinearEquiv.prodComm R M M).toLinearMap.comp (LinearMap.prodMap A B) =
    blockSwapLinearMap B A from LinearMap.ext fun _ ↦ rfl, trace_blockSwapLinearMap]

/-- **Continuous-Linear Swapped-Pair Vanishing Trace on $H \times H$**: for any finite-dimensional
complex normed space $H$ and $A, B : H \to_L[\mathbb{C}] H$, composing `A.prodMap B` with the swap
involution $(x, y) \mapsto (y, x)$ has trace $0$. -/
theorem trace_prodMap_comp_swap_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] (A B : H →L[ℂ] H) :
    LinearMap.trace ℂ (H × H)
      (((A.prodMap B).comp
        (ContinuousLinearEquiv.prodComm ℂ H H).toContinuousLinearMap).toLinearMap) = 0 := by
  rw [show (((A.prodMap B).comp
    (ContinuousLinearEquiv.prodComm ℂ H H).toContinuousLinearMap).toLinearMap) =
    blockSwapLinearMap A.toLinearMap B.toLinearMap from LinearMap.ext fun _ ↦ rfl,
    trace_blockSwapLinearMap]

/-- Block-swap permutation matrix on $\mathrm{Fin}\,d \times \mathrm{Fin}\,2$ over $R$, exchanging
the two $\mathrm{Fin}\,d$ blocks via $(k, s) \mapsto (k, \mathrm{swap}(0, 1)(s))$. -/
def swapPermMatrix (R : Type*) [Zero R] [One R] (d : ℕ) :
    Matrix (Fin d × Fin 2) (Fin d × Fin 2) R :=
  Matrix.of fun p q ↦ if p.1 = q.1 ∧ p.2 = Equiv.swap (0 : Fin 2) 1 q.2 then 1 else 0

/-- `swapPermMatrix R d` is involutive: `swapPermMatrix R d * swapPermMatrix R d = 1`. -/
@[simp]
theorem swapPermMatrix_mul_self (R : Type*) [Semiring R] (d : ℕ) :
    swapPermMatrix R d * swapPermMatrix R d = 1 := by
  ext ⟨k₁, s₁⟩ ⟨k₂, s₂⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (k₁, Equiv.swap 0 1 s₁)]
  · have hleft : swapPermMatrix R d (k₁, s₁) (k₁, Equiv.swap 0 1 s₁) = 1 := by simp [swapPermMatrix]
    rw [hleft, one_mul]; dsimp only [swapPermMatrix, Matrix.of_apply]
    by_cases h : (k₁, s₁) = (k₂, s₂)
    · injection h with hk hs; subst hk hs; simp
    · rw [Matrix.one_apply_ne h, ite_eq_right_iff]; rintro ⟨hk, hs⟩
      exact False.elim (h (Prod.ext hk (by simpa using congrArg (Equiv.swap (0 : Fin 2) 1) hs)))
  · intro x _ hx
    have h0 : swapPermMatrix R d (k₁, s₁) x = 0 := by
      dsimp only [swapPermMatrix, Matrix.of_apply]; rw [ite_eq_right_iff]; rintro ⟨hk, hs⟩
      exact False.elim (hx (Prod.ext hk.symm
        (by simpa using (congrArg (Equiv.swap (0 : Fin 2) 1) hs).symm)))
    rw [h0, zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- **Matrix Block-Swap Vanishing Trace**: for any $M : \mathrm{Fin}\,2 \to M_d(R)$ over a semiring
$R$, `Matrix.blockDiagonal M * swapPermMatrix R d` has matrix trace $0$. -/
@[simp]
theorem trace_blockDiagonal_mul_swapPermMatrix {R : Type*} [Semiring R] {d : ℕ}
    (M : Fin 2 → Matrix (Fin d) (Fin d) R) :
    Matrix.trace (Matrix.blockDiagonal M * swapPermMatrix R d) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun ⟨k, s⟩ _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨k', s'⟩ _ ↦ ?_
  by_cases hs : s = s'
  · subst hs
    have hsw : swapPermMatrix R d (k', s) (k, s) = 0 := by
      dsimp only [swapPermMatrix, Matrix.of_apply]; rw [ite_eq_right_iff]
      rintro ⟨_, hswap⟩; fin_cases s <;> simp at hswap
    rw [hsw, mul_zero]
  · simp [Matrix.blockDiagonal_apply, hs]

/-- Left-multiplied matrix block-swap trace vanishing `trace (swap * blockDiagonal M) = 0`. -/
@[simp]
theorem trace_swapPermMatrix_mul_blockDiagonal {R : Type*} [CommSemiring R] {d : ℕ}
    (M : Fin 2 → Matrix (Fin d) (Fin d) R) :
    Matrix.trace (swapPermMatrix R d * Matrix.blockDiagonal M) = 0 := by
  rw [Matrix.trace_mul_comm, trace_blockDiagonal_mul_swapPermMatrix]

/-- Concrete swapped-pair linear operator on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,d \to R$, sending
$v \mapsto \bigl(s \mapsto M_s \cdot v_{\mathrm{swap}(s)}\bigr)$ with $M_0 = A$ and $M_1 = B$. -/
def finTwoBlockSwapLinearMap {R : Type*} [CommRing R] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) R) :
    (Fin 2 → Fin d → R) →ₗ[R] (Fin 2 → Fin d → R) where
  toFun v s := (if s = 0 then A else B).mulVec (v (Equiv.swap 0 1 s))
  map_add' v w := by ext s k; simp [Matrix.mulVec_add]
  map_smul' c v := by ext s k; simp [Matrix.mulVec_smul]

/-- **Vanishing Trace on $\mathrm{Fin}\,2 \to \mathrm{Fin}\,d \to R$**: for any commutative ring
$R$ and $d \times d$ matrices $A, B$, `finTwoBlockSwapLinearMap A B` has linear trace $0$. -/
@[simp]
theorem trace_finTwoBlockSwapLinearMap {R : Type*} [CommRing R] {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) R) :
    LinearMap.trace R (Fin 2 → Fin d → R) (finTwoBlockSwapLinearMap A B) = 0 := by
  let e : (Fin 2 → Fin d → R) ≃ₗ[R] ((Fin d → R) × (Fin d → R)) :=
    { toFun := fun v ↦ (v 0, v 1)
      invFun := fun p s ↦ if s = 0 then p.1 else p.2
      left_inv := fun v ↦ by ext s k; fin_cases s <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [← LinearMap.trace_conj' (finTwoBlockSwapLinearMap A B) e]
  have hconj : e.conj (finTwoBlockSwapLinearMap A B) =
      blockSwapLinearMap (Matrix.toLin' A) (Matrix.toLin' B) := LinearMap.ext fun _ ↦ rfl
  rw [hconj, trace_blockSwapLinearMap]

/-- Permutation-twisted block operator on $\prod_{i : \iota} M_i$, sending $v$ to
$i \mapsto F_i(v_{\tau^{-1}(i)})$ for linear maps $F_i : M_{\tau^{-1}(i)} \to_l[R] M_i$. -/
def permTwistedPiLinearMap {R ι : Type*} [CommSemiring R]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (τ : Equiv.Perm ι) (F : ∀ i : ι, M (τ.symm i) →ₗ[R] M i) :
    (∀ i : ι, M i) →ₗ[R] (∀ i : ι, M i) where
  toFun v i := F i (v (τ.symm i))
  map_add' v w := funext fun i ↦ map_add (F i) (v (τ.symm i)) (w (τ.symm i))
  map_smul' c v := funext fun i ↦ map_smul (F i) c (v (τ.symm i))

/-- **Arthur–Clozel / Moeglin–Waldspurger $\tau$-Fixed Trace Localization**: on a finite direct
product $\prod_{i : \iota} M_i$ of finite free $R$-modules, every non-$\tau$-fixed index
$\tau(i) \neq i$ contributes $0$ to the trace of `permTwistedPiLinearMap τ F`. -/
theorem trace_permTwistedPiLinearMap_eq_sum_fixed {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (τ : Equiv.Perm ι) (F : ∀ i : ι, M (τ.symm i) →ₗ[R] M i) :
    LinearMap.trace R (∀ i : ι, M i) (permTwistedPiLinearMap τ F) =
      ∑ i : ι, LinearMap.trace R (M i)
        ((LinearMap.proj i).comp ((permTwistedPiLinearMap τ F).comp (LinearMap.single R M i))) ∧
      ∀ i : ι, τ i ≠ i → LinearMap.trace R (M i)
        ((LinearMap.proj i).comp ((permTwistedPiLinearMap τ F).comp (LinearMap.single R M i))) =
          0 := by
  have hsum : permTwistedPiLinearMap τ F =
      ∑ i : ι, (LinearMap.single R M i).comp
        ((LinearMap.proj i).comp (permTwistedPiLinearMap τ F)) := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · exact fun i _ hij ↦ Pi.single_eq_of_ne (M := M) hij.symm _
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  refine ⟨?_, fun i hi ↦ ?_⟩
  · conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.trace_comp_comm'
      ((LinearMap.proj i).comp (permTwistedPiLinearMap τ F)) (LinearMap.single R M i),
      LinearMap.comp_assoc]
  · have hzero : (LinearMap.proj i).comp
        ((permTwistedPiLinearMap τ F).comp (LinearMap.single R M i)) = 0 := by
      ext x; change F i (Pi.single (M := M) i x (τ.symm i)) = 0
      have hne : τ.symm i ≠ i := fun h ↦ hi (by simpa using (congrArg τ h).symm)
      rw [Pi.single_eq_of_ne (M := M) hne, map_zero]
    rw [hzero, map_zero]

/-- If $\tau : \mathrm{Perm}(\iota)$ has no fixed points, `permTwistedPiLinearMap τ F` has trace
identically $0$. -/
theorem trace_permTwistedPiLinearMap_eq_zero_of_forall_ne {R ι : Type*} [CommRing R] [Finite ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (τ : Equiv.Perm ι) (hfix : ∀ i : ι, τ i ≠ i) (F : ∀ i : ι, M (τ.symm i) →ₗ[R] M i) :
    LinearMap.trace R (∀ i : ι, M i) (permTwistedPiLinearMap τ F) = 0 := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨htr, hvan⟩ := trace_permTwistedPiLinearMap_eq_sum_fixed τ F
  rw [htr]; exact Finset.sum_eq_zero fun i _ ↦ hvan i (hfix i)

end SwappedPairVanishingTrace

/-! ### 3. Contragredient and Ring-Conjugate-Contragredient Automorphisms on $\mathrm{GL}_m$ -/

section GLContragredientAutomorphisms

/-- Involutive contragredient group automorphism $g \mapsto (g^{-1})^{\mathsf{T}}$ of
$\mathrm{GL}_m(R)$ over any commutative ring $R$. -/
@[expose]
def glContraEquiv (R : Type*) [CommRing R] (m : ℕ) : GL (Fin m) R ≃* GL (Fin m) R :=
  let f : GL (Fin m) R → GL (Fin m) R := fun g ↦
    { val := (g⁻¹ : GL (Fin m) R).valᵀ, inv := g.valᵀ
      val_inv := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one] }
  { toFun := f, invFun := f
    left_inv := fun g ↦ Units.ext (Matrix.transpose_transpose g.val)
    right_inv := fun g ↦ Units.ext (Matrix.transpose_transpose g.val)
    map_mul' := fun g h ↦ Units.ext <| by
      change ((g * h)⁻¹ : GL (Fin m) R).valᵀ =
        (g⁻¹ : GL (Fin m) R).valᵀ * (h⁻¹ : GL (Fin m) R).valᵀ
      rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul] }

/-- Underlying matrix `(g⁻¹).valᵀ` of `glContraEquiv R m g`. -/
@[simp]
theorem coe_glContraEquiv (R : Type*) [CommRing R] (m : ℕ) (g : GL (Fin m) R) :
    (glContraEquiv R m g : Matrix (Fin m) (Fin m) R) = (g⁻¹ : GL (Fin m) R).valᵀ := rfl

/-- Underlying matrix `g.valᵀ` of `(glContraEquiv R m g)⁻¹`. -/
@[simp]
theorem coe_inv_glContraEquiv (R : Type*) [CommRing R] (m : ℕ) (g : GL (Fin m) R) :
    ((glContraEquiv R m g)⁻¹ : GL (Fin m) R).val = g.valᵀ := rfl

/-- `glContraEquiv R m` is an involution on `GL (Fin m) R`. -/
@[simp]
theorem glContraEquiv_apply_apply (R : Type*) [CommRing R] (m : ℕ) (g : GL (Fin m) R) :
    glContraEquiv R m (glContraEquiv R m g) = g := (glContraEquiv R m).left_inv g

/-- `Function.Involutive` packaging of `glContraEquiv R m`. -/
theorem involutive_glContraEquiv (R : Type*) [CommRing R] (m : ℕ) :
    Function.Involutive (glContraEquiv R m) := glContraEquiv_apply_apply R m

/-- `glContraEquiv R m` equals its own inverse `MulEquiv`. -/
@[simp]
theorem glContraEquiv_symm (R : Type*) [CommRing R] (m : ℕ) :
    (glContraEquiv R m).symm = glContraEquiv R m := rfl

/-- Determinant of `glContraEquiv R m g` is `(det g)⁻¹`. -/
@[simp]
theorem det_glContraEquiv (R : Type*) [CommRing R] (m : ℕ) (g : GL (Fin m) R) :
    Matrix.GeneralLinearGroup.det (glContraEquiv R m g) =
      (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  apply Units.ext
  change Matrix.det ((g⁻¹ : GL (Fin m) R).valᵀ) = (((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ) : R)
  rw [Matrix.det_transpose, ← map_inv (Matrix.GeneralLinearGroup.det : GL (Fin m) R →* Rˣ)]; rfl

/-- Naturality of `glContraEquiv` with respect to any ring homomorphism $\varphi : R \to_{+*} S$. -/
theorem map_glContraEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ)
    (g : GL (Fin m) R) :
    Matrix.GeneralLinearGroup.map φ (glContraEquiv R m g) =
      glContraEquiv S m (Matrix.GeneralLinearGroup.map φ g) := by
  apply Units.ext; ext i j
  change φ ((g⁻¹ : GL (Fin m) R).val j i) =
    (((Matrix.GeneralLinearGroup.map φ g)⁻¹ : GL (Fin m) S).val) j i
  rw [← map_inv (Matrix.GeneralLinearGroup.map φ) g]; rfl

/-- Canonical group isomorphism $\mathrm{GL}_m(R) \simeq_* \mathrm{GL}_m(S)$ induced entrywise by
$\sigma : R \simeq_{+*} S$. -/
@[expose]
def glRingEquiv {R S : Type*} [CommRing R] [CommRing S] (σ : R ≃+* S) (m : ℕ) :
    GL (Fin m) R ≃* GL (Fin m) S where
  toFun := Matrix.GeneralLinearGroup.map σ.toRingHom
  invFun := Matrix.GeneralLinearGroup.map σ.symm.toRingHom
  left_inv g := Units.ext (Matrix.ext fun i j ↦ σ.symm_apply_apply (g.val i j))
  right_inv g := Units.ext (Matrix.ext fun i j ↦ σ.apply_symm_apply (g.val i j))
  map_mul' := map_mul (Matrix.GeneralLinearGroup.map σ.toRingHom)

/-- Underlying matrix of `glRingEquiv σ m g`. -/
@[simp]
theorem coe_glRingEquiv {R S : Type*} [CommRing R] [CommRing S] (σ : R ≃+* S) (m : ℕ)
    (g : GL (Fin m) R) :
    (glRingEquiv σ m g : Matrix (Fin m) (Fin m) S) = g.val.map σ := rfl

/-- Conjugate-contragredient group automorphism $g \mapsto \sigma((g^{-1})^{\mathsf{T}})$ of
$\mathrm{GL}_m(R)$ associated to $\sigma : R \simeq_{+*} R$. -/
@[expose]
def glConjContraEquiv {R : Type*} [CommRing R] (σ : R ≃+* R) (m : ℕ) :
    GL (Fin m) R ≃* GL (Fin m) R :=
  (glRingEquiv σ m).trans (glContraEquiv R m)

/-- Underlying matrix `((g⁻¹).valᵀ).map σ` of `glConjContraEquiv σ m g`. -/
@[simp]
theorem coe_glConjContraEquiv {R : Type*} [CommRing R] (σ : R ≃+* R) (m : ℕ) (g : GL (Fin m) R) :
    (glConjContraEquiv σ m g : Matrix (Fin m) (Fin m) R) = ((g⁻¹ : GL (Fin m) R).valᵀ).map σ :=
  (congrArg Units.val (map_glContraEquiv σ.toRingHom m g)).symm

/-- Entrywise ring action and contragredient commute on $\mathrm{GL}_m(R)$. -/
theorem glConjContraEquiv_eq_contra_trans_ring {R : Type*} [CommRing R] (σ : R ≃+* R) (m : ℕ) :
    glConjContraEquiv σ m = (glContraEquiv R m).trans (glRingEquiv σ m) := by
  ext g i j; exact congrFun (congrFun (coe_glConjContraEquiv σ m g) i) j

/-- For `RingEquiv.refl R`, `glConjContraEquiv` reduces to `glContraEquiv`. -/
@[simp]
theorem glConjContraEquiv_refl (R : Type*) [CommRing R] (m : ℕ) :
    glConjContraEquiv (RingEquiv.refl R) m = glContraEquiv R m := by
  ext g i j; simp

/-- Composing two conjugate-contragredient automorphisms cancels the contragredient and composes
the ring automorphisms. -/
theorem glConjContraEquiv_trans {R : Type*} [CommRing R] (σ₁ σ₂ : R ≃+* R) (m : ℕ) :
    (glConjContraEquiv σ₁ m).trans (glConjContraEquiv σ₂ m) = glRingEquiv (σ₁.trans σ₂) m := by
  ext g i j
  change (((((glConjContraEquiv σ₁ m g)⁻¹ : GL (Fin m) R).valᵀ).map σ₂) i j) = σ₂ (σ₁ (g.val i j))
  have hinv : ((glConjContraEquiv σ₁ m g)⁻¹ : GL (Fin m) R).val = (g.valᵀ).map σ₁ :=
    coe_inv_glContraEquiv R m (glRingEquiv σ₁ m g)
  rw [hinv, Matrix.map_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.transpose_apply]

/-- When $\sigma : R \simeq_{+*} R$ is involutive, `glConjContraEquiv σ m` is involutive on
`GL (Fin m) R`. -/
theorem glConjContraEquiv_apply_apply {R : Type*} [CommRing R] {σ : R ≃+* R}
    (hσ : Function.Involutive σ) (m : ℕ) (g : GL (Fin m) R) :
    glConjContraEquiv σ m (glConjContraEquiv σ m g) = g := by
  change (glConjContraEquiv σ m).trans (glConjContraEquiv σ m) g = g
  rw [glConjContraEquiv_trans]
  exact Units.ext (Matrix.ext fun i j ↦ hσ (g.val i j))

/-- `Function.Involutive` packaging of `glConjContraEquiv σ m` for involutive $\sigma$. -/
theorem involutive_glConjContraEquiv {R : Type*} [CommRing R] {σ : R ≃+* R}
    (hσ : Function.Involutive σ) (m : ℕ) :
    Function.Involutive (glConjContraEquiv σ m) :=
  glConjContraEquiv_apply_apply hσ m

/-- Determinant formula $\det(\mathrm{glConjContraEquiv}\,\sigma\,m\,g) = \sigma(\det g)^{-1}$. -/
theorem det_glConjContraEquiv {R : Type*} [CommRing R] (σ : R ≃+* R) (m : ℕ) (g : GL (Fin m) R) :
    Matrix.GeneralLinearGroup.det (glConjContraEquiv σ m g) =
      Units.map σ.toRingHom.toMonoidHom (Matrix.GeneralLinearGroup.det g)⁻¹ := by
  change Matrix.GeneralLinearGroup.det (glContraEquiv R m (glRingEquiv σ m g)) = _
  rw [det_glContraEquiv, map_inv]; congr 1
  exact Units.ext (RingHom.map_det σ.toRingHom g.val).symm

private lemma inv_diagonalGL_eq {R : Type*} [CommRing R] {m : ℕ} (d : Fin m → Rˣ) :
    (AutomorphicForm.diagonalGL d)⁻¹ = AutomorphicForm.diagonalGL (fun k ↦ (d k)⁻¹) := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  rw [Units.val_mul, AutomorphicForm.coe_diagonalGL, AutomorphicForm.coe_diagonalGL,
    Matrix.diagonal_mul_diagonal]
  simp

/-- Compatibility of `glContraEquiv` with `AutomorphicForm.diagonalGL`. -/
@[simp]
theorem glContraEquiv_diagonalGL {R : Type*} [CommRing R] {m : ℕ} (d : Fin m → Rˣ) :
    glContraEquiv R m (AutomorphicForm.diagonalGL d) =
      AutomorphicForm.diagonalGL (fun k ↦ (d k)⁻¹) := by
  apply Units.ext
  rw [coe_glContraEquiv, inv_diagonalGL_eq, AutomorphicForm.coe_diagonalGL,
    Matrix.diagonal_transpose]

/-- Compatibility of `glConjContraEquiv` with `AutomorphicForm.diagonalGL`. -/
@[simp]
theorem glConjContraEquiv_diagonalGL {R : Type*} [CommRing R] (σ : R ≃+* R) {m : ℕ}
    (d : Fin m → Rˣ) :
    glConjContraEquiv σ m (AutomorphicForm.diagonalGL d) =
      AutomorphicForm.diagonalGL (fun k ↦ Units.map σ.toRingHom.toMonoidHom (d k)⁻¹) := by
  rw [glConjContraEquiv_eq_contra_trans_ring]
  change glRingEquiv σ m (glContraEquiv R m (AutomorphicForm.diagonalGL d)) = _
  rw [glContraEquiv_diagonalGL]; apply Units.ext; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Compatibility of `glContraEquiv` with `AutomorphicForm.fundamentalCoweightDiag`:
$\mathrm{glContraEquiv}(t_r(\varpi)) = t_r(\varpi^{-1}) = t_r(\varpi)^{-1}$. -/
theorem glContraEquiv_fundamentalCoweightDiag {F : Type*} [Field F] [NumberField F]
    {m : ℕ} {v : HeightOneSpectrum (𝓞 F)} (ϖ : (v.adicCompletion F)ˣ) (r : ℕ) :
    glContraEquiv (v.adicCompletion F) m (AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ r) =
      AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ⁻¹ r ∧
    glContraEquiv (v.adicCompletion F) m (AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ r) =
      (AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ r)⁻¹ := by
  have hinv : (AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ r)⁻¹ =
      AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ⁻¹ r := by
    refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
    rw [Units.val_mul, AutomorphicForm.coe_fundamentalCoweightDiag,
      AutomorphicForm.coe_fundamentalCoweightDiag, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; by_cases hi : i.1 < r <;> simp [hi]
    · simp [hij]
  have h1 : glContraEquiv (v.adicCompletion F) m
      (AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ r) =
      AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ⁻¹ r := Units.ext <| by
    rw [coe_glContraEquiv, hinv, AutomorphicForm.coe_fundamentalCoweightDiag,
      Matrix.diagonal_transpose]
  exact ⟨h1, h1.trans hinv.symm⟩

private lemma revPermMatrix_mul_self (R : Type*) [CommRing R] (m : ℕ) :
    (Matrix.of fun i j : Fin m ↦ if j = Fin.rev i then (1 : R) else 0) *
      (Matrix.of fun i j : Fin m ↦ if j = Fin.rev i then (1 : R) else 0) = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · simp only [Matrix.of_apply, ↓reduceIte, one_mul, Fin.rev_rev]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij, ite_eq_right_iff]; exact fun h ↦ False.elim (hij h.symm)
  · exact fun _ _ hk ↦ by simp [hk]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

/-- Anti-diagonal order-reversing Weyl element $w_0 \in \mathrm{GL}_m(R)$ sending standard basis
index $i$ to $\mathrm{Fin.rev}\,i$. -/
def revPermGL (R : Type*) [CommRing R] (m : ℕ) : GL (Fin m) R where
  val := Matrix.of fun i j : Fin m ↦ if j = Fin.rev i then 1 else 0
  inv := Matrix.of fun i j : Fin m ↦ if j = Fin.rev i then 1 else 0
  val_inv := revPermMatrix_mul_self R m
  inv_val := revPermMatrix_mul_self R m

/-- Conjugation by `revPermGL R m` reverses the entries of `AutomorphicForm.diagonalGL`. -/
theorem revPermGL_conj_diagonalGL {R : Type*} [CommRing R] {m : ℕ} (d : Fin m → Rˣ) :
    revPermGL R m * AutomorphicForm.diagonalGL d * (revPermGL R m)⁻¹ =
      AutomorphicForm.diagonalGL (fun i ↦ d (Fin.rev i)) := by
  apply Units.ext; ext i j; simp only [Units.val_mul, AutomorphicForm.coe_diagonalGL]
  have hleft : ((revPermGL R m).val * Matrix.diagonal (fun k ↦ (d k : R))) i =
      fun k ↦ if k = Fin.rev i then (d (Fin.rev i) : R) else 0 := by
    ext k; rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · change (if k = Fin.rev i then (1 : R) else 0) * Matrix.diagonal (fun l ↦ (d l : R)) k k = _
      by_cases hk : k = Fin.rev i
      · subst hk; simp
      · simp [hk]
    · exact fun l _ hlk ↦ by rw [Matrix.diagonal_apply_ne _ hlk, mul_zero]
    · exact fun h ↦ False.elim (h (Finset.mem_univ _))
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.rev i)]
  · have hl := congrFun hleft (Fin.rev i); simp only [↓reduceIte] at hl; rw [hl]
    change (d (Fin.rev i) : R) * (if j = Fin.rev (Fin.rev i) then (1 : R) else 0) =
      Matrix.diagonal (fun k ↦ (d (Fin.rev k) : R)) i j
    rw [Fin.rev_rev]; by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]; simp [Ne.symm hij]
  · intro k _ hk; have hl := congrFun hleft k; simp only [hk, ↓reduceIte] at hl; rw [hl, zero_mul]
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma scalar_eq_diagonalGL {R : Type*} [CommRing R] {m : ℕ} (u : Rˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin m) u =
      AutomorphicForm.diagonalGL (fun _ : Fin m ↦ u) := by
  apply Units.ext; ext i j; by_cases hij : i = j
  · subst hij; simp [AutomorphicForm.coe_diagonalGL]
  · simp [AutomorphicForm.coe_diagonalGL, hij]

/-- **Satake Coweight Contragredient Identity**: for $r \le m$, conjugating
`glContraEquiv _ m (fundamentalCoweightDiag ϖ r)` by `revPermGL` yields
$\varpi^{-1} I_m \cdot \mathrm{fundamentalCoweightDiag}\,\varpi\,(m - r)$. -/
theorem revPermGL_conj_glContraEquiv_fundamentalCoweightDiag {F : Type*} [Field F] [NumberField F]
    {m : ℕ} {v : HeightOneSpectrum (𝓞 F)} (ϖ : (v.adicCompletion F)ˣ) {r : ℕ} (hr : r ≤ m) :
    revPermGL (v.adicCompletion F) m * glContraEquiv (v.adicCompletion F) m
        (AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ r) *
        (revPermGL (v.adicCompletion F) m)⁻¹ =
      Matrix.GeneralLinearGroup.scalar (Fin m) ϖ⁻¹ *
        AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ (m - r) := by
  have hdiag : AutomorphicForm.fundamentalCoweightDiag (n := m) ϖ⁻¹ r =
      AutomorphicForm.diagonalGL (fun i : Fin m ↦ if i.1 < r then ϖ⁻¹ else 1) :=
    Units.ext (by rw [AutomorphicForm.coe_fundamentalCoweightDiag, AutomorphicForm.coe_diagonalGL])
  rw [(glContraEquiv_fundamentalCoweightDiag ϖ r).1, hdiag, revPermGL_conj_diagonalGL,
    scalar_eq_diagonalGL ϖ⁻¹]
  apply Units.ext
  rw [Units.val_mul, AutomorphicForm.coe_diagonalGL, AutomorphicForm.coe_diagonalGL,
    AutomorphicForm.coe_fundamentalCoweightDiag, Matrix.diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq]; rw [Fin.val_rev]
    have hi_lt : i.1 < m := i.2
    by_cases hi : i.1 < m - r
    · rw [ite_eq_right (by omega : ¬ m - (i.1 + 1) < r), ite_eq_left hi, Units.val_one,
        Units.inv_mul]
    · rw [ite_eq_left (by omega : m - (i.1 + 1) < r), ite_eq_right hi, Units.val_one, mul_one]
  · simp [hij]

/-- `revPermGL` lies in `AutomorphicForm.localHyperspecialSubgroup F m v`. -/
theorem revPermGL_mem_localHyperspecialSubgroup (F : Type*) [Field F] [NumberField F]
    (m : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    revPermGL (v.adicCompletion F) m ∈ AutomorphicForm.localHyperspecialSubgroup F m v := by
  rw [AutomorphicForm.localHyperspecialSubgroup_def]
  refine ⟨revPermGL (v.adicCompletionIntegers F) m, Units.ext (Matrix.ext fun i j ↦ ?_)⟩
  dsimp [revPermGL]; by_cases h : j = Fin.rev i <;> simp [h]

private lemma one_matrix_symm {R : Type*} [Zero R] [One R] {m : ℕ} (i j : Fin m) :
    (1 : Matrix (Fin m) (Fin m) R) j i = (1 : Matrix (Fin m) (Fin m) R) i j := by
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Matrix.one_apply_ne (Ne.symm hij), Matrix.one_apply_ne hij]

private lemma sub_one_transpose_eq {R : Type*} [CommRing R] {m : ℕ} (g : GL (Fin m) R)
    (i j : Fin m) :
    ((g⁻¹ : GL (Fin m) R).val - 1) j i = ((glContraEquiv R m g).val - 1) i j := by
  rw [Matrix.sub_apply, Matrix.sub_apply, coe_glContraEquiv, Matrix.transpose_apply,
    one_matrix_symm i j]

/-- `glContraEquiv` commutes with `AutomorphicForm.glOfAdicCompletion`. -/
theorem glContraEquiv_glOfAdicCompletion (F : Type*) [Field F] [NumberField F]
    (m : ℕ) (v : HeightOneSpectrum (𝓞 F)) (g : GL (Fin m) (v.adicCompletion F)) :
    glContraEquiv (AdeleRing (𝓞 F) F) m (AutomorphicForm.glOfAdicCompletion F m v g) =
      AutomorphicForm.glOfAdicCompletion F m v (glContraEquiv (v.adicCompletion F) m g) := by
  apply Units.ext; ext i j
  rw [coe_glContraEquiv, ← map_inv (AutomorphicForm.glOfAdicCompletion F m v),
    Matrix.transpose_apply, AutomorphicForm.glOfAdicCompletion_val_apply,
    AutomorphicForm.glOfAdicCompletion_val_apply, one_matrix_symm i j, sub_one_transpose_eq g i j]

/-- `glContraEquiv` commutes with `AutomorphicForm.glOfCompletion`. -/
theorem glContraEquiv_glOfCompletion (F : Type*) [Field F] [NumberField F]
    (m : ℕ) (w : InfinitePlace F) (g : GL (Fin m) w.Completion) :
    glContraEquiv (AdeleRing (𝓞 F) F) m (AutomorphicForm.glOfCompletion F m w g) =
      AutomorphicForm.glOfCompletion F m w (glContraEquiv w.Completion m g) := by
  apply Units.ext; ext i j
  rw [coe_glContraEquiv, ← map_inv (AutomorphicForm.glOfCompletion F m w),
    Matrix.transpose_apply, AutomorphicForm.glOfCompletion_val_apply,
    AutomorphicForm.glOfCompletion_val_apply, one_matrix_symm i j, sub_one_transpose_eq g i j]

/-- `AutomorphicForm.localHyperspecialSubgroup F m v` is stable under `glContraEquiv`. -/
theorem glContraEquiv_mem_localHyperspecialSubgroup_iff {F : Type*} [Field F] [NumberField F]
    {m : ℕ} {v : HeightOneSpectrum (𝓞 F)} (k : GL (Fin m) (v.adicCompletion F)) :
    glContraEquiv (v.adicCompletion F) m k ∈ AutomorphicForm.localHyperspecialSubgroup F m v ↔
      k ∈ AutomorphicForm.localHyperspecialSubgroup F m v := by
  have himp : ∀ g : GL (Fin m) (v.adicCompletion F),
      g ∈ AutomorphicForm.localHyperspecialSubgroup F m v →
        glContraEquiv (v.adicCompletion F) m g ∈
          AutomorphicForm.localHyperspecialSubgroup F m v := by
    intro g hg; rw [AutomorphicForm.localHyperspecialSubgroup_def] at hg ⊢
    rcases hg with ⟨k₀, rfl⟩
    exact ⟨glContraEquiv (v.adicCompletionIntegers F) m k₀,
      map_glContraEquiv (v.adicCompletionIntegers F).subtype m k₀⟩
  exact ⟨fun h ↦ by simpa only [glContraEquiv_apply_apply] using himp _ h, himp k⟩

end GLContragredientAutomorphisms

/-! ### 4. CM-Prime Residue Cardinality and Shifted `unramifiedSatakeInvPoly` Duality -/

section CMSatakeShiftDuality

private lemma eq_map_comap_ringEquiv {S : Type*} [CommRing S] (σ : S ≃+* S) (I : Ideal S) :
    I = (I.comap σ.toRingHom).map (σ : S →+* S) := by
  ext y; rw [Ideal.mem_map_iff_of_surjective (σ : S →+* S) σ.surjective]
  refine ⟨fun hy ↦ ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩, ?_⟩
  · change σ (σ.symm y) ∈ I; rwa [σ.apply_symm_apply]
  · rintro ⟨x, hx, rfl⟩; exact hx

/-- Canonical ring isomorphism $S / \sigma^{-1}(I) \simeq_{+*} S / I$ induced by any
$\sigma : S \simeq_{+*} S$. -/
def quotientComapRingEquiv {S : Type*} [CommRing S] (σ : S ≃+* S) (I : Ideal S) :
    S ⧸ (I.comap σ.toRingHom) ≃+* S ⧸ I :=
  Ideal.quotientEquiv (I.comap σ.toRingHom) I σ (eq_map_comap_ringEquiv σ I)

/-- `Ideal.absNorm` is invariant under preimage along any ring automorphism of a Dedekind domain. -/
theorem absNorm_comap_ringEquiv {S : Type*} [CommRing S] [IsDedekindDomain S]
    (σ : S ≃+* S) (I : Ideal S) :
    Ideal.absNorm (I.comap σ.toRingHom) = Ideal.absNorm I := by
  by_cases hI : I = ⊥
  · subst hI; have hbot : (⊥ : Ideal S).comap σ.toRingHom = ⊥ := by ext x; simp
    rw [hbot]
  · have hcomap : I.comap σ.toRingHom ≠ ⊥ := fun hc ↦ by
      obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
      have hmem : σ.symm x ∈ I.comap σ.toRingHom := by change σ (σ.symm x) ∈ I; simpa using hxI
      rw [hc, Ideal.mem_bot] at hmem
      exact hx0 (σ.symm.injective (hmem.trans (map_zero _).symm))
    rw [Ideal.absNorm_of_ne_bot hcomap, Ideal.absNorm_of_ne_bot hI, Submodule.cardQuot_apply,
      Submodule.cardQuot_apply]
    exact Nat.card_congr (quotientComapRingEquiv σ I).toEquiv

private lemma asIdeal_conjPrime_eq (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    (conjPrime E w).asIdeal =
      w.asIdeal.comap (IsCMField.ringOfIntegersComplexConj E).toRingEquiv.toRingHom :=
  Ideal.ext fun x ↦ mem_asIdeal_conjPrime_iff E w x

/-- Canonical residue-field ring isomorphism $\mathcal{O}_E / \bar{w} \simeq_{+*} \mathcal{O}_E / w$
for any prime $w$ of a CM number field $E$, induced by `IsCMField.ringOfIntegersComplexConj E`. -/
def conjPrimeQuotientRingEquiv (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    (𝓞 E) ⧸ (conjPrime E w).asIdeal ≃+* (𝓞 E) ⧸ w.asIdeal :=
  (Ideal.quotEquivOfEq (asIdeal_conjPrime_eq E w)).trans
    (quotientComapRingEquiv (IsCMField.ringOfIntegersComplexConj E).toRingEquiv w.asIdeal)

/-- Action of `conjPrimeQuotientRingEquiv E w` on `Ideal.Quotient.mk _ x`. -/
@[simp]
theorem conjPrimeQuotientRingEquiv_mk (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (x : 𝓞 E) :
    conjPrimeQuotientRingEquiv E w (Ideal.Quotient.mk (conjPrime E w).asIdeal x) =
      Ideal.Quotient.mk w.asIdeal (IsCMField.ringOfIntegersComplexConj E x) := by
  rw [conjPrimeQuotientRingEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    quotientComapRingEquiv, Ideal.quotientEquiv_mk]; rfl

/-- **CM-Conjugate Prime Residue Norm Equality**: for any CM number field $E$ and height-one prime
$w$ of $\mathcal{O}_E$, the conjugate prime `conjPrime E w` has the same `Ideal.absNorm` as `w`. -/
theorem absNorm_conjPrime (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) :
    Ideal.absNorm (conjPrime E w).asIdeal = Ideal.absNorm w.asIdeal := by
  rw [Ideal.absNorm_of_ne_bot (conjPrime E w).ne_bot,
    Ideal.absNorm_of_ne_bot w.ne_bot, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (conjPrimeQuotientRingEquiv E w).toEquiv

private lemma mem_conjPrime_pow_iff (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (n : ℕ) (r : 𝓞 E) :
    r ∈ (conjPrime E w).asIdeal ^ n ↔
      IsCMField.ringOfIntegersComplexConj E r ∈ w.asIdeal ^ n := by
  let σ : 𝓞 E ≃+* 𝓞 E := (IsCMField.ringOfIntegersComplexConj E).toRingEquiv
  have hmap : (conjPrime E w).asIdeal = w.asIdeal.map σ.symm.toRingHom := by
    ext x; rw [mem_asIdeal_conjPrime_iff,
      Ideal.mem_map_iff_of_surjective σ.symm.toRingHom σ.symm.surjective]
    refine ⟨fun hx ↦ ⟨σ x, hx, σ.symm_apply_apply x⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    subst hxy; change σ (σ.symm y) ∈ w.asIdeal; rwa [σ.apply_symm_apply]
  rw [hmap, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective σ.symm.toRingHom σ.symm.surjective]
  refine ⟨fun ⟨y, hy, hry⟩ ↦ ?_, fun hr ↦ ⟨σ r, hr, σ.symm_apply_apply r⟩⟩
  subst hry; change σ (σ.symm y) ∈ w.asIdeal ^ n; rwa [σ.apply_symm_apply]

private lemma intValuation_conjPrime_apply (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (r : 𝓞 E) :
    (conjPrime E w).intValuation r =
      w.intValuation (IsCMField.ringOfIntegersComplexConj E r) := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hσr : IsCMField.ringOfIntegersComplexConj E r ≠ 0 := fun h0 ↦
      hr ((IsCMField.ringOfIntegersComplexConj E).injective (h0.trans (map_zero _).symm))
    obtain ⟨a, ha⟩ := (⟨_, (conjPrime E w).intValuation_if_neg hr⟩ :
      ∃ a : ℕ, (conjPrime E w).intValuation r = WithZero.exp (-(a : ℤ)))
    obtain ⟨b, hb⟩ := (⟨_, w.intValuation_if_neg hσr⟩ : ∃ b : ℕ,
      w.intValuation (IsCMField.ringOfIntegersComplexConj E r) = WithZero.exp (-(b : ℤ)))
    exact le_antisymm
      (by rw [hb, HeightOneSpectrum.intValuation_le_pow_iff_mem, mem_conjPrime_pow_iff,
            ← HeightOneSpectrum.intValuation_le_pow_iff_mem, hb])
      (by rw [ha, HeightOneSpectrum.intValuation_le_pow_iff_mem, ← mem_conjPrime_pow_iff,
            ← HeightOneSpectrum.intValuation_le_pow_iff_mem, ha])

/-- Valuation identity `(conjPrime E w).valuation E x = w.valuation E (complexConj E x)` on $E$. -/
theorem valuation_conjPrime_apply (E : Type*) [Field E] [NumberField E] [IsCMField E]
    (w : HeightOneSpectrum (𝓞 E)) (x : E) :
    (conjPrime E w).valuation E x =
      w.valuation E (IsCMField.complexConj E x) := by
  obtain ⟨⟨r, s⟩, hs_eq⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 E)) x
  have hx_eq : x = algebraMap (𝓞 E) E r / algebraMap (𝓞 E) E s := by
    rw [eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2)]
    simpa [mul_comm] using hs_eq
  rw [hx_eq, map_div₀, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_conjPrime_apply,
    intValuation_conjPrime_apply, ← IsCMField.coe_ringOfIntegersComplexConj E r,
    ← IsCMField.coe_ringOfIntegersComplexConj E s, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]

/-- Scaling a Satake tuple by $c \in \mathbb{C}$ composes `unramifiedSatakeInvPoly` with $c X$. -/
theorem unramifiedSatakeInvPoly_mul_const {n : ℕ} (c : ℂ) (α : Fin n → ℂ) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ c * α k) =
      (AutomorphicForm.unramifiedSatakeInvPoly α).comp (C c * X) := by
  rw [AutomorphicForm.unramifiedSatakeInvPoly_def, AutomorphicForm.unramifiedSatakeInvPoly_def,
    Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, map_mul]; ring

/-- Equality of `unramifiedSatakeInvPoly` is preserved under simultaneous scalar multiplication of
two Satake tuples (across arbitrary `Fin` index ranks). -/
theorem unramifiedSatakeInvPoly_mul_const_congr {n₁ n₂ : ℕ} (c : ℂ)
    {α : Fin n₁ → ℂ} {β : Fin n₂ → ℂ}
    (h : AutomorphicForm.unramifiedSatakeInvPoly α =
      AutomorphicForm.unramifiedSatakeInvPoly β) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ c * α k) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ c * β k) := by
  rw [unramifiedSatakeInvPoly_mul_const, unramifiedSatakeInvPoly_mul_const, h]

/-- Elementary symmetric polynomial identity for inverted unit Satake parameters:
$e_r(\alpha^{-1}) = (\prod_j \alpha_j)^{-1} e_{m - r}(\alpha)$ for $r \le m$. -/
theorem esymm_inv_units {m : ℕ} (α : Fin m → ℂˣ) {r : ℕ} (hr : r ≤ m) :
    MvPolynomial.aeval (fun k : Fin m ↦ (((α k)⁻¹ : ℂˣ) : ℂ))
        (MvPolynomial.esymm (Fin m) ℂ r) =
      (((∏ k : Fin m, α k)⁻¹ : ℂˣ) : ℂ) *
        MvPolynomial.aeval (fun k : Fin m ↦ (α k : ℂ))
          (MvPolynomial.esymm (Fin m) ℂ (m - r)) := by
  rw [MvPolynomial.esymm, MvPolynomial.esymm, map_sum, map_sum, Finset.mul_sum]
  simp only [map_prod, MvPolynomial.aeval_X]
  let complEquiv : (Finset.univ : Finset (Fin m)).powersetCard r ≃
      (Finset.univ : Finset (Fin m)).powersetCard (m - r) :=
    { toFun := fun s ↦ ⟨s.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp s.2).2]⟩⟩
      invFun := fun t ↦ ⟨t.1ᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp t.2).2]; omega⟩⟩
      left_inv := fun s ↦ Subtype.ext (compl_compl s.1)
      right_inv := fun t ↦ Subtype.ext (compl_compl t.1) }
  rw [← Finset.sum_attach, ← Finset.sum_attach (s := Finset.powersetCard (m - r) Finset.univ)]
  refine Fintype.sum_equiv complEquiv _ _ fun s ↦ ?_
  change (∏ k ∈ s.1, (((α k)⁻¹ : ℂˣ) : ℂ)) =
    (((∏ k : Fin m, α k)⁻¹ : ℂˣ) : ℂ) * (∏ k ∈ s.1ᶜ, (α k : ℂ))
  have hpart : (∏ k : Fin m, (α k : ℂ)) =
      (∏ k ∈ s.1, (α k : ℂ)) * (∏ k ∈ s.1ᶜ, (α k : ℂ)) :=
    (Finset.prod_mul_prod_compl s.1 (fun k : Fin m ↦ (α k : ℂ))).symm
  have hcompl_ne : (∏ k ∈ s.1ᶜ, (α k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (α k).ne_zero
  have hall_inv : (((∏ k : Fin m, α k)⁻¹ : ℂˣ) : ℂ) = (∏ k : Fin m, (α k : ℂ))⁻¹ := by
    rw [Units.val_inv_eq_inv_val]; exact congrArg Inv.inv (map_prod (Units.coeHom ℂ) α Finset.univ)
  have hinv_s : (∏ k ∈ s.1, (((α k)⁻¹ : ℂˣ) : ℂ)) = (∏ k ∈ s.1, (α k : ℂ))⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Finset.prod_inv_distrib]
  rw [hinv_s, hall_inv, hpart, mul_inv, mul_assoc, inv_mul_cancel₀ hcompl_ne, mul_one]

/-- **Palindromic Reciprocal Coefficient Duality for `unramifiedSatakeInvPoly`**: for any unit
tuple $\alpha : \mathrm{Fin}\,m \to \mathbb{C}^\times$ and $r \le m$, the degree-$r$ coefficient of
`unramifiedSatakeInvPoly (α⁻¹)` equals $(-1)^m (\prod_k \alpha_k)^{-1}$ times the degree-$(m - r)$
coefficient of `unramifiedSatakeInvPoly α`. -/
theorem coeff_unramifiedSatakeInvPoly_inv {m : ℕ} (α : Fin m → ℂˣ) {r : ℕ} (hr : r ≤ m) :
    (AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ (((α k)⁻¹ : ℂˣ) : ℂ))).coeff r =
      (-1 : ℂ) ^ m * (((∏ k : Fin m, α k)⁻¹ : ℂˣ) : ℂ) *
        (AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ (α k : ℂ))).coeff (m - r) := by
  rw [AutomorphicForm.coeff_unramifiedSatakeInvPoly, AutomorphicForm.coeff_unramifiedSatakeInvPoly,
    esymm_inv_units α hr]
  set d := m - r
  have hm : m = r + d := (Nat.add_sub_cancel' hr).symm
  have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ d = (-1 : ℂ) ^ r := by
    rw [hm, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [← hsign]; ring

/-- **Exact Shifted Satake Polynomial Conjugate-Contragredient Duality**: for a CM number field
$E$, prime $w$ of $\mathcal{O}_E$, shift profile $\sigma$ with $\sigma(\tau(i)) = -\sigma(i)$, and
unshifted conjugate-reciprocal Satake polynomial equality at `conjPrime E w`, the norm-shifted
inverse Satake polynomial at `conjPrime E w` equals that of the inverted shifted tuple at $w$. -/
theorem shifted_unramifiedSatakeInvPoly_conjPrime_eq
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {m : Fin r → ℕ}
    (σ : Fin r → ℝ) (τ_perm : Equiv.Perm (Fin r))
    (α_E : ∀ i : Fin r, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ)
    (i : Fin r) (w : HeightOneSpectrum (𝓞 E)) (hσ : σ (τ_perm i) = -σ i)
    (h_sat : AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) :
    AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
        ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^ (-(σ (τ_perm i) : ℂ))) *
          (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
        (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))⁻¹) := by
  have hexp : -((σ (τ_perm i) : ℂ)) = (σ i : ℂ) := by rw [hσ, Complex.ofReal_neg, neg_neg]
  rw [absNorm_conjPrime E w, hexp]
  refine (unramifiedSatakeInvPoly_mul_const_congr
    ((Ideal.absNorm w.asIdeal : ℂ) ^ (σ i : ℂ)) h_sat).trans ?_
  congr 1; ext k; rw [Units.val_inv_eq_inv_val, mul_inv, Complex.cpow_neg, inv_inv]

/-- **Full Isobaric Product Shifted Satake Conjugate-Self-Duality at $\bar{w}$**: reindexing the
product over $i \in \mathrm{Fin}\,r$ by $\tau_{\mathrm{perm}}$ identifies the full norm-shifted
isobaric inverse Satake polynomial at `conjPrime E w` with the reciprocal shifted product at $w$. -/
theorem prod_shifted_unramifiedSatakeInvPoly_conjPrime_eq
    {E : Type*} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {m : Fin r → ℕ}
    (σ : Fin r → ℝ) (τ_perm : Equiv.Perm (Fin r))
    (α_E : ∀ i : Fin r, HeightOneSpectrum (𝓞 E) → Fin (m i) → ℂˣ) (w : HeightOneSpectrum (𝓞 E))
    (hσ : ∀ i : Fin r, σ (τ_perm i) = -σ i)
    (h_sat : ∀ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly
        (fun k ↦ (α_E (τ_perm i) (conjPrime E w) k : ℂ)) =
      AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ (((α_E i w k)⁻¹ : ℂˣ) : ℂ))) :
    (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
        ((Ideal.absNorm (conjPrime E w).asIdeal : ℂ) ^ (-(σ i : ℂ))) *
          (α_E i (conjPrime E w) k : ℂ))) =
    (∏ i : Fin r, AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦
        (((Ideal.absNorm w.asIdeal : ℂ) ^ (-(σ i : ℂ))) * (α_E i w k : ℂ))⁻¹)) := by
  rw [← Equiv.prod_comp τ_perm]
  exact Finset.prod_congr rfl fun i _ ↦
    shifted_unramifiedSatakeInvPoly_conjPrime_eq σ τ_perm α_E i w (hσ i) (h_sat i)

end CMSatakeShiftDuality

/-! ### 5. Concrete Non-Vacuity Realizations and Hypothesis-Sharpness Counterexamples -/

section RealizationsAndSharpness

private lemma dihedralConj_involutive (g : DihedralGroup 4) :
    DihedralGroup.sr 0 * (DihedralGroup.sr 0 * g * (DihedralGroup.sr 0)⁻¹) *
      (DihedralGroup.sr 0)⁻¹ = g := by
  have hsr : (DihedralGroup.sr (0 : ZMod 4))⁻¹ = DihedralGroup.sr 0 := rfl
  have hsq : DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 0 = 1 := by simp
  calc
    DihedralGroup.sr (0 : ZMod 4) * (DihedralGroup.sr 0 * g * (DihedralGroup.sr 0)⁻¹) *
        (DihedralGroup.sr 0)⁻¹
      = (DihedralGroup.sr 0 * DihedralGroup.sr 0) * g *
          (DihedralGroup.sr 0 * DihedralGroup.sr 0) := by rw [hsr]; group
    _ = g := by rw [hsq, one_mul, mul_one]

private def dihedralConjAut : DihedralGroup 4 ≃* DihedralGroup 4 where
  toFun g := DihedralGroup.sr 0 * g * (DihedralGroup.sr 0)⁻¹
  invFun g := DihedralGroup.sr 0 * g * (DihedralGroup.sr 0)⁻¹
  left_inv := dihedralConj_involutive
  right_inv := dihedralConj_involutive
  map_mul' _ _ := by group

private lemma topIrred_of_hsIrred {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {π : ContRepresentation ℂ G H}
    (h : PlancherelFormalDegree.HilbertSchurLemma.IsTopologicallyIrreducible π) :
    TopologicalGroup.IsTopologicallyIrreducible π :=
  ⟨h.1, fun W hWc hWi ↦ h.2 W ⟨hWc, hWi⟩⟩

private lemma not_topIrred_of_forall_smul_id {G : Type*} [Group G]
    {π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin 2))}
    (hsc : ∀ g : G, ∃ a : ℂ, π g = a • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) :
    ¬ TopologicalGroup.IsTopologicallyIrreducible π := fun hirr ↦ by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hWi : ∀ g v, v ∈ W → π g v ∈ W := fun g v hv ↦ by
    obtain ⟨a, ha⟩ := hsc g
    rw [ha, smul_apply, ContinuousLinearMap.id_apply]
    exact W.smul_mem a hv
  rcases hirr.eq_bot_or_eq_top W (EuclideanSpace.proj (1 : Fin 2)).isClosed_ker hWi with hb | ht
  · have hm : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈ W := by
      rw [LinearMap.mem_ker]; change (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1 = 0; simp
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      ((Submodule.mem_bot ℂ).mp (hb ▸ hm))
    simp at h0
  · have hm : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ∈ W := ht.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hm
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) 1 = 0 at hm; simp at hm

private lemma dihedralTwoDimRep_sr_zero_ne_smul_id (c : ℂ) :
    PlancherelFormalDegree.HilbertSchurLemma.dihedralTwoDimRep (DihedralGroup.sr 0) ≠
      c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := fun hc ↦ by
  let π := PlancherelFormalDegree.HilbertSchurLemma.dihedralTwoDimRep
  have hr_comm : ∀ i : ZMod 4, (π (DihedralGroup.r 1)).comp (π (DihedralGroup.r i)) =
      (π (DihedralGroup.r i)).comp (π (DihedralGroup.r 1)) := fun i ↦ by
    rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul,
      DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]
  have hcomm : ∀ g : DihedralGroup 4, (π (DihedralGroup.r 1)).comp (π g) =
      (π g).comp (π (DihedralGroup.r 1)) := fun g ↦ by
    rcases g with i | i
    · exact hr_comm i
    · have hsr : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r i := by simp
      have hπsr : π (DihedralGroup.sr i) = c • π (DihedralGroup.r i) := by
        rw [hsr, map_mul, hc, smul_mul_assoc, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.id_comp]
      rw [hπsr, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, hr_comm i]
  obtain ⟨d, hd, _⟩ :=
    PlancherelFormalDegree.HilbertSchurLemma.unitary_schur_scalar_of_topologicallyIrreducible
      PlancherelFormalDegree.HilbertSchurLemma.isUnitary_dihedralTwoDimRep
      PlancherelFormalDegree.HilbertSchurLemma.isTopologicallyIrreducible_dihedralTwoDimRep
      (π (DihedralGroup.r 1)) hcomm
  have hr_pow : ∀ n : ℕ, π (DihedralGroup.r (n : ZMod 4)) =
      (d ^ n) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := fun n ↦ by
    induction n with
    | zero => change π 1 = (1 : ℂ) • 1; rw [map_one, one_smul]
    | succ n ih =>
      have hstep : DihedralGroup.r ((n + 1 : ℕ) : ZMod 4) =
          DihedralGroup.r (n : ZMod 4) * DihedralGroup.r 1 := by
        rw [DihedralGroup.r_mul_r, Nat.cast_add, Nat.cast_one]
      rw [hstep, map_mul, ih, hd, ContinuousLinearMap.mul_def, ContinuousLinearMap.smul_comp,
        ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp, smul_smul, pow_succ]
  refine not_topIrred_of_forall_smul_id (fun g ↦ ?_)
    (topIrred_of_hsIrred
      PlancherelFormalDegree.HilbertSchurLemma.isTopologicallyIrreducible_dihedralTwoDimRep)
  rcases g with i | i
  · exact ⟨d ^ i.val, by simpa using hr_pow i.val⟩
  · refine ⟨c * d ^ i.val, ?_⟩
    have hsr : DihedralGroup.sr i = DihedralGroup.sr 0 * DihedralGroup.r (i.val : ZMod 4) := by
      simp
    rw [hsr, map_mul, hc, hr_pow i.val, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.id_comp,
      smul_smul]

/-- **Non-Vacuity of Involutive Unitary $\theta$-Intertwiners in Dimension $2$**: there exist a
non-abelian group $G$, a $2$-dimensional irreducible unitary representation $\pi$ on $\mathbb{C}^2$,
a nontrivial involutive automorphism $\theta : G \simeq_* G$, and a non-scalar involutive unitary
$\theta$-intertwiner $I_1$ whose involutive unitary $\theta$-intertwiner class is $\{I_1, -I_1\}$
with $I_1 \neq -I_1$. -/
theorem exists_nonabelian_twoDim_involutiveUnitaryTwistedIntertwiner :
    ∃ (G : Type) (hG : Group G), let _ := hG
      ∃ (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin 2))) (θ : G ≃* G)
        (I₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        (∃ g₁ g₂ : G, g₁ * g₂ ≠ g₂ * g₁) ∧
        (∀ g, π g ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
        TopologicalGroup.IsTopologicallyIrreducible π ∧ Function.Involutive θ ∧
        θ ≠ MulEquiv.refl G ∧ IsInvolutiveUnitaryTwistedIntertwiner π θ I₁ ∧
        (∀ c : ℂ, I₁ ≠ c • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) ∧ I₁ ≠ -I₁ ∧
        ∀ I₂, IsInvolutiveUnitaryTwistedIntertwiner π θ I₂ ↔ (I₂ = I₁ ∨ I₂ = -I₁) := by
  refine ⟨DihedralGroup 4, inferInstance, ?_⟩
  let π := PlancherelFormalDegree.HilbertSchurLemma.dihedralTwoDimRep
  let θ := dihedralConjAut
  let I₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := π (DihedralGroup.sr 0)
  have hnonab : ∃ g₁ g₂ : DihedralGroup 4, g₁ * g₂ ≠ g₂ * g₁ := by
    refine ⟨DihedralGroup.r 1, DihedralGroup.sr 0, fun heq ↦ ?_⟩
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at heq
    injection heq with h31
    have hv : ((0 - 1 : ZMod 4).val) = ((0 + 1 : ZMod 4).val) := congrArg ZMod.val h31
    rw [zero_add, show (1 : ZMod 4).val = 1 from rfl] at hv; norm_num at hv
  have hπ_mem : ∀ g, π g ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    (ContRepresentation.isUnitary_iff_mem_unitary π).mp
      PlancherelFormalDegree.HilbertSchurLemma.isUnitary_dihedralTwoDimRep
  have hirr : TopologicalGroup.IsTopologicallyIrreducible π :=
    topIrred_of_hsIrred
      PlancherelFormalDegree.HilbertSchurLemma.isTopologicallyIrreducible_dihedralTwoDimRep
  have hI₁_sq : I₁.comp I₁ = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
    change π (DihedralGroup.sr 0) * π (DihedralGroup.sr 0) = 1
    rw [← map_mul, show DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.sr 0 = 1 by simp, map_one]
  have hI₁_int : IsInvolutiveUnitaryTwistedIntertwiner π θ I₁ := by
    refine ⟨hπ_mem (DihedralGroup.sr 0), hI₁_sq, fun g ↦ ?_⟩
    change π (DihedralGroup.sr 0) * π g =
      π (DihedralGroup.sr 0 * g * (DihedralGroup.sr 0)⁻¹) * π (DihedralGroup.sr 0)
    rw [← map_mul, ← map_mul]; congr 1; group
  have hθ_ne : θ ≠ MulEquiv.refl (DihedralGroup 4) := fun heq ↦ by
    have happ := congrArg (fun e : DihedralGroup 4 ≃* DihedralGroup 4 ↦ e (DihedralGroup.r 1)) heq
    change DihedralGroup.sr 0 * DihedralGroup.r 1 * (DihedralGroup.sr 0)⁻¹ =
      DihedralGroup.r 1 at happ
    simp only [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr] at happ
    injection happ with h13
    have hv : ((0 - (0 + 1) : ZMod 4).val) = (1 : ZMod 4).val := congrArg ZMod.val h13
    rw [show (1 : ZMod 4).val = 1 from rfl] at hv; norm_num at hv
  refine ⟨π, θ, I₁, hnonab, hπ_mem, hirr, θ.left_inv, hθ_ne, hI₁_int,
    dihedralTwoDimRep_sr_zero_ne_smul_id, ne_neg_self_of_mem_unitary hI₁_int.1, fun I₂ ↦ ⟨?_, ?_⟩⟩
  · exact eq_or_eq_neg_of_involutiveUnitaryTwistedIntertwiner hπ_mem hirr hI₁_int
  · rintro (rfl | rfl)
    · exact hI₁_int
    · exact hI₁_int.neg

/-- **Sharpness of Involutivity ($I^2 = \mathrm{id}_H$) in the $\theta$-Intertwiner Sign
Dichotomy**: without $I_2 \circ I_2 = \mathrm{id}_H$, a unitary topologically irreducible
representation has unitary $\theta$-intertwiners $I_1, I_2$ with $I_1^2 = \mathrm{id}_H$,
$I_2 \neq I_1$, and $I_2 \neq -I_1$. -/
theorem exists_unitaryTwistedIntertwiner_ne_self_and_ne_neg :
    ∃ (G : Type) (hG : Group G), let _ := hG
      ∃ (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin 2))) (θ : G ≃* G)
        (I₁ I₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        (∀ g, π g ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
        TopologicalGroup.IsTopologicallyIrreducible π ∧ Function.Involutive θ ∧
        IsInvolutiveUnitaryTwistedIntertwiner π θ I₁ ∧ IsUnitaryTwistedIntertwiner π θ I₂ ∧
        I₂ ≠ I₁ ∧ I₂ ≠ -I₁ := by
  obtain ⟨G, hG, π, θ, I₁, _, hπ, hirr, hθ, _, hI₁, _, _, _⟩ :=
    exists_nonabelian_twoDim_involutiveUnitaryTwistedIntertwiner
  let _ := hG
  let I₂ := Complex.I • I₁
  have hI₂ : IsUnitaryTwistedIntertwiner π θ I₂ :=
    hI₁.toIsUnitaryTwistedIntertwiner.smul_of_norm_eq_one Complex.norm_I
  have _ : Nontrivial (EuclideanSpace ℂ (Fin 2)) := hirr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin 2))
  have hI₁v₀ : I₁ v₀ ≠ 0 := fun h0 ↦ hv₀ <| by
    have hv := congrArg (fun L ↦ L v₀) hI₁.2.1
    simp only [ContinuousLinearMap.comp_apply, h0, map_zero, ContinuousLinearMap.id_apply] at hv
    exact hv.symm
  refine ⟨G, hG, π, θ, I₁, I₂, hπ, hirr, hθ, hI₁, hI₂, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have happ := congrArg (fun L ↦ L v₀) heq; simp only [I₂, smul_apply] at happ
    have him := congrArg Complex.im
      (smul_left_injective ℂ hI₁v₀ (happ.trans (one_smul ℂ (I₁ v₀)).symm))
    norm_num at him
  · have happ := congrArg (fun L ↦ L v₀) heq
    simp only [I₂, smul_apply, neg_apply, ← neg_one_smul ℂ (I₁ v₀)] at happ
    have him := congrArg Complex.im (smul_left_injective ℂ hI₁v₀ happ)
    norm_num at him

private def localDiagSign : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj (0 : Fin 2), -EuclideanSpace.proj (1 : Fin 2)])

/-- **Sharpness of Topological Irreducibility in $\theta$-Intertwiner Uniqueness**: on
$\mathbb{C}^2$, there exists a reducible unitary representation possessing two involutive unitary
$\theta$-intertwiners $I_1, I_2$ with $I_2 \neq c \bullet I_1$ for every $c \in \mathbb{C}$. -/
theorem exists_reducible_involutiveUnitaryTwistedIntertwiner_not_smul :
    ∃ (G : Type) (hG : Group G), let _ := hG
      ∃ (π : ContRepresentation ℂ G (EuclideanSpace ℂ (Fin 2))) (θ : G ≃* G)
        (I₁ I₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
        (∀ g, π g ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
        ¬ TopologicalGroup.IsTopologicallyIrreducible π ∧ Function.Involutive θ ∧
        IsInvolutiveUnitaryTwistedIntertwiner π θ I₁ ∧
        IsInvolutiveUnitaryTwistedIntertwiner π θ I₂ ∧ ∀ c : ℂ, I₂ ≠ c • I₁ := by
  refine ⟨PUnit, inferInstance, ?_⟩
  let π : ContRepresentation ℂ PUnit (EuclideanSpace ℂ (Fin 2)) := ContRepresentation.ofMonoidHom 1
  let I₁ := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))
  have hsq : localDiagSign.comp localDiagSign = I₁ := by
    ext v j; fin_cases j <;> simp [localDiagSign, I₁]
  have hsa : IsSelfAdjoint localDiagSign := by
    rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint, eq_comm,
      ContinuousLinearMap.eq_adjoint_iff]
    intro v w
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, localDiagSign]
  have hunit : localDiagSign ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    (mem_unitary_iff_isSelfAdjoint_of_comp_self_eq_id hsq).mpr hsa
  have hne : ∀ c : ℂ, localDiagSign ≠ c • I₁ := fun c hc ↦ by
    have he0 := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      L (EuclideanSpace.single 0 1) 0) hc
    have he1 := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      L (EuclideanSpace.single 1 1) 1) hc
    have hc1 : (1 : ℂ) = c := by simpa [localDiagSign, I₁] using he0
    have hcm1 : (-1 : ℂ) = c := by simpa [localDiagSign, I₁] using he1
    have h1m1 : (1 : ℂ) = -1 := hc1.trans hcm1.symm; norm_num at h1m1
  exact ⟨π, MulEquiv.refl PUnit, I₁, localDiagSign, fun _ ↦ (unitary _).one_mem,
    not_topIrred_of_forall_smul_id (fun _ ↦ ⟨1, (one_smul ℂ I₁).symm⟩), fun _ ↦ rfl,
    ⟨(unitary _).one_mem, rfl, fun _ ↦ rfl⟩,
    ⟨hunit, hsq, fun _ ↦
      (ContinuousLinearMap.comp_id _).trans (ContinuousLinearMap.id_comp _).symm⟩, hne⟩

/-- **Sharpness of the Swap Involution in Block Trace Vanishing**: without composing with the swap
involution $(x, y) \mapsto (y, x)$, block-diagonal operators $(x, y) \mapsto (A x, B y)$ on
$\mathbb{C}^2 \times \mathbb{C}^2$ can have nonzero trace ($4 \neq 0$). -/
theorem exists_blockDiag_trace_ne_zero_without_swap :
    ∃ A B : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ),
      LinearMap.trace ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)) (LinearMap.prodMap A B) ≠ 0 ∧
      LinearMap.trace ℂ ((Fin 2 → ℂ) × (Fin 2 → ℂ)) (blockSwapLinearMap A B) = 0 := by
  refine ⟨LinearMap.id, LinearMap.id, ?_, trace_blockSwapLinearMap LinearMap.id LinearMap.id⟩
  rw [LinearMap.trace_prodMap', LinearMap.trace_id, Module.finrank_fin_fun]; norm_num

private def complexConjRingEquiv : ℂ ≃+* ℂ :=
  { toFun := starRingEnd ℂ, invFun := starRingEnd ℂ
    left_inv := Complex.conj_conj, right_inv := Complex.conj_conj
    map_mul' := map_mul (starRingEnd ℂ), map_add' := map_add (starRingEnd ℂ) }

/-- **Rank-$2$ Non-Commuting `glConjContraEquiv` and Shifted Satake Realization**: on
$\mathrm{GL}_2(\mathbb{C})$ with complex conjugation, the upper-triangular shear
$g = \begin{pmatrix} 1 & i \\ 0 & 1 \end{pmatrix}$ satisfies
`glConjContraEquiv σC 2 g ≠ glContraEquiv ℂ 2 g` and `glConjContraEquiv σC 2 g ≠ g`, while for the
rank-$2$ Satake pair $\alpha_0 = (2, 3)$, $\alpha_1 = (2^{-1}, 3^{-1})$ with opposite shifts
$\sigma = (1/2, -1/2)$, the norm-shifted inverse Satake polynomials match identically. -/
theorem exists_rank_two_glConjContraEquiv_noncomm_and_shiftedSatake :
    ∃ (σC : ℂ ≃+* ℂ) (g : GL (Fin 2) ℂ), Function.Involutive σC ∧
      glConjContraEquiv σC 2 g ≠ glContraEquiv ℂ 2 g ∧ glConjContraEquiv σC 2 g ≠ g ∧
      glConjContraEquiv σC 2 (glConjContraEquiv σC 2 g) = g ∧
      AutomorphicForm.unramifiedSatakeInvPoly (fun k : Fin 2 ↦
          ((5 : ℂ) ^ (-((- (1 / 2 : ℝ) : ℝ) : ℂ))) * (![(2⁻¹ : ℂ), (3⁻¹ : ℂ)] k)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun k : Fin 2 ↦
          (((5 : ℂ) ^ (-((1 / 2 : ℝ) : ℂ)) * (![(2 : ℂ), (3 : ℂ)] k))⁻¹)) := by
  let Mpos : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then Complex.I else if i = j then 1 else 0
  let Mneg : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -Complex.I else if i = j then 1 else 0
  let g : GL (Fin 2) ℂ :=
    { val := Mpos, inv := Mneg
      val_inv := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [Mpos, Mneg]
      inv_val := by
        ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp [Mpos, Mneg] }
  have hσC : Function.Involutive complexConjRingEquiv := fun z ↦ Complex.conj_conj z
  refine ⟨complexConjRingEquiv, g, hσC, fun heq ↦ ?_, fun heq ↦ ?_,
    glConjContraEquiv_apply_apply hσC 2 g, ?_⟩
  · have hmat : (glConjContraEquiv complexConjRingEquiv 2 g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (glContraEquiv ℂ 2 g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by rw [heq]
    rw [coe_glConjContraEquiv, coe_glContraEquiv, Matrix.map_apply, Matrix.transpose_apply] at hmat
    have hinv01 : (g⁻¹ : GL (Fin 2) ℂ).val 0 1 = -Complex.I := by simp [g, Mneg]
    rw [hinv01] at hmat; change starRingEnd ℂ (-Complex.I) = -Complex.I at hmat
    simp only [map_neg, Complex.conj_I, neg_neg] at hmat
    have him := congrArg Complex.im hmat; norm_num at him
  · have hmat : (glConjContraEquiv complexConjRingEquiv 2 g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by rw [heq]
    rw [coe_glConjContraEquiv, Matrix.map_apply, Matrix.transpose_apply] at hmat
    have hinv01 : (g⁻¹ : GL (Fin 2) ℂ).val 0 1 = -Complex.I := by simp [g, Mneg]
    have hg10 : (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by simp [g, Mpos]
    rw [hinv01, hg10] at hmat; change starRingEnd ℂ (-Complex.I) = 0 at hmat
    simp only [map_neg, Complex.conj_I, neg_neg] at hmat
    exact Complex.I_ne_zero hmat
  · congr 1; ext k; rw [Complex.ofReal_neg, neg_neg, mul_inv, Complex.cpow_neg, inv_inv]
    fin_cases k <;> simp

/-- **Sharpness of Shift Anti-Symmetry $\sigma(\tau(i)) = -\sigma(i)$ in Shifted Satake Duality**:
when $\sigma(\tau(i)) \neq -\sigma(i)$, even if the unshifted Satake tuples satisfy exact
reciprocal duality $\alpha_{\tau(i)} = \alpha_i^{-1}$ at a prime of norm $2$, the shifted inverse
Satake polynomials at $\tau(i)$ and $i$ fail to match. -/
theorem exists_shifted_unramifiedSatakeInvPoly_ne_of_shift_sum_ne_zero :
    ∃ (σ : Fin 2 → ℝ) (τ_perm : Equiv.Perm (Fin 2)) (α : Fin 2 → Fin 1 → ℂˣ),
      σ (τ_perm 0) ≠ -σ 0 ∧
      AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ (α (τ_perm 0) k : ℂ)) =
        AutomorphicForm.unramifiedSatakeInvPoly (fun k ↦ (((α 0 k)⁻¹ : ℂˣ) : ℂ)) ∧
      AutomorphicForm.unramifiedSatakeInvPoly
          (fun k ↦ ((2 : ℂ) ^ (-(σ (τ_perm 0) : ℂ))) * (α (τ_perm 0) k : ℂ)) ≠
        AutomorphicForm.unramifiedSatakeInvPoly
          (fun k ↦ (((2 : ℂ) ^ (-(σ 0 : ℂ)) * (α 0 k : ℂ))⁻¹)) := by
  refine ⟨fun _ ↦ 1, Equiv.swap 0 1, fun _ _ ↦ 1, by norm_num, by simp, fun heq ↦ ?_⟩
  have hc1 := congrArg (fun p : ℂ[X] ↦ p.coeff 1) heq
  simp only [AutomorphicForm.unramifiedSatakeInvPoly_def, Fin.prod_univ_one, Units.val_one,
    mul_one, Complex.ofReal_one, Complex.cpow_neg_one] at hc1
  have h1 : (1 - C (2⁻¹ : ℂ) * X).coeff 1 = -(2⁻¹ : ℂ) := by simp [Polynomial.coeff_one]
  have h2 : (1 - C ((2⁻¹ : ℂ)⁻¹) * X).coeff 1 = -2 := by simp [Polynomial.coeff_one]
  rw [h1, h2] at hc1
  have hre := congrArg Complex.re hc1; norm_num at hre

end RealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.DefiniteUnitaryBaseChange
