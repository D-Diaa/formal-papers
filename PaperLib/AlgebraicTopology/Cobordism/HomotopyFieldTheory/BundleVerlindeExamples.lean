/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.BundleVerlinde
public import PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian

/-!
# Worked Finite-Group Examples for Cohomological Crossed $G$-Algebras and Bundle Verlinde Formulas

This module provides concrete finite-group worked examples (all proved under standard Lean axioms)
illustrating `PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.BundleVerlinde` and
`PaperLib.RepresentationTheory.ProjectiveRepresentation.Abelian` on $S_3$, $C_3$, $V_4$, and $Q_8$:

1. **Symmetric group $S_3$ (`Equiv.Perm (Fin 3)`)**: non-commutative multiplication and nontrivial
   inner-conjugation action in $K_1[S_3]$ over any nontrivial commutative semiring or ring $K$.
2. **Cyclic group $C_3$ (`Multiplicative (ZMod 3)`)**: nontrivial twisted crossed $C_3$-algebra
   $\mathbb{Z}_\theta[C_3]$ for `PaperLib.groupCohomology.cyclicThreeCrossedCocycle`, exhibiting
   twisted multiplication $u_g^2 = -u_{g^2}$ alongside trivial handle commutator elements
   $H_\theta(\alpha, \beta) = 1$ and unit handle trace.
3. **Klein four-group $V_4$ (`TauCeti.KleinFour`)**: evaluation of the Pauli cocycle handle
   element $H_{\alpha_{\mathrm{Klein}}}(e_1, e_2) = (-1_K) \cdot 1$, nontrivial abelian genus-$1$
   torus Verlinde phase $-\lvert S \rvert \cdot 1_K$, and separation from the untwisted torus count.
4. **Quaternion group $Q_8$ (`QuaternionGroup 2`)**: non-abelian genus-$1$ monodromy obstruction
   ($Z_{\mathrm{HQFT}} = 0$ on $[(a(1), x a(0))]$ for every factor set) contrasted with flat total
   commutator holonomy at genus $2$ on $[(a(1), x a(0)), (a(1), x a(0))]$, yielding the twisted
   surface-cocycle Verlinde formula and untwisted $Z_{\mathrm{Ver}}(\lambda, 2)$ recovery.

## Main results

* `PaperLib.TwistedMonoidAlgebra.untwisted_perm_mul_ne_comm`,
  `PaperLib.TwistedMonoidAlgebra.untwisted_perm_conjAct_ne_self`,
  `PaperLib.CrossedGroupAlgebra.untwistedTwistedGroupAlgebra_perm_conjAct_ne_self`: non-abelian
  multiplication and inner-conjugation witnesses on $S_3$ in $K_1[S_3]$.
* `PaperLib.TwistedMonoidAlgebra.handleElem_cyclicThreeCrossedCocycle`,
  `PaperLib.TwistedMonoidAlgebra.of_mul_of_cyclicThreeCrossedCocycle`,
  `PaperLib.CrossedGroupAlgebra.exists_nontrivial_twistedGroupAlgebra`,
  `PaperLib.CrossedGroupAlgebra.twistedGroupAlgebra_cyclicThree_handleElem_eq_one`: nontrivial
  twisted crossed $C_3$-algebra witness and handle element triviality for a symmetric
  $2$-coboundary.
* `PaperLib.TwistedMonoidAlgebra.handleElem_kleinFour`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_kleinFour_genus_one`,
  `PaperLib.CrossedGroupAlgebra.exists_nontrivial_bundleVerlindePartition_commGroup`: Klein
  four-group Pauli cocycle handle element and nontrivial abelian genus-$1$ Verlinde sum.
* `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_quaternionGroup_genus_one`,
  `PaperLib.CrossedGroupAlgebra.totalCommutatorHolonomy_quaternionGroup_genus_two`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_quaternionGroup_genus_two`,
  `PaperLib.CrossedGroupAlgebra.bundleVerlindePartition_quaternionGroup_genus_two_one`:
  quaternion-group genus-$1$ monodromy obstruction and genus-$2$ Verlinde evaluations.

## References

* Vladimir Turaev, *Homotopy field theory in dimension 2 and group-algebras*, 1999,
  `arXiv:math/9910010`, DOI `10.48550/arXiv.math/9910010`.
* Vladimir Turaev, *Homotopy Quantum Field Theory*, EMS Tracts in Mathematics, Vol. 10,
  European Mathematical Society, 2010, DOI `10.4171/086`.
* Robbert Dijkgraaf and Edward Witten, *Topological gauge theories and group cohomology*,
  Comm. Math. Phys. 129 (1990), no. 2, 393–429, DOI `10.1007/BF02096988`.
* Joachim Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Cambridge
  University Press, 2003, DOI `10.1017/cbo9780511615443`.
-/

public section

open scoped commutatorElement PaperLib.groupCohomology

namespace PaperLib

namespace TwistedMonoidAlgebra

open TauCeti
open TauCeti.TwistedMonoidAlgebra

section SymmetricGroupExamples

/-- Non-abelian multiplication witness on $S_3$: in $K_1[S_3]$ over any nontrivial commutative
semiring $K$, the transpositions $(0\,1)$ and $(1\,2)$ satisfy $u_{(0\,1)} u_{(1\,2)} \ne
u_{(1\,2)} u_{(0\,1)}$. -/
theorem untwisted_perm_mul_ne_comm (K : Type*) [CommSemiring K] [Nontrivial K] :
    (of (Equiv.swap (0 : Fin 3) 1) : twistedMonoidAlgebra K (Equiv.Perm (Fin 3)) 1) *
        of (Equiv.swap (1 : Fin 3) 2) ≠
      (of (Equiv.swap (1 : Fin 3) 2) : twistedMonoidAlgebra K (Equiv.Perm (Fin 3)) 1) *
        of (Equiv.swap (0 : Fin 3) 1) := by
  intro h
  have hc := congr_arg
    (fun z : twistedMonoidAlgebra K (Equiv.Perm (Fin 3)) 1 ↦
      coeff z (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) h
  have hne : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 ≠
      Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  simp only [of_mul_of, Pi.one_apply, Units.val_one, one_smul] at hc
  rw [coeff_of_self, coeff_of_ne hne] at hc
  exact one_ne_zero hc

/-- Non-abelian inner-conjugation witness on $S_3$: in $K_1[S_3]$ over any nontrivial commutative
semiring $K$, conjugation by $(1\,2)$ moves $u_{(0\,1)}$ to a distinct sector:
$\varphi_{(1\,2)}(u_{(0\,1)}) \ne u_{(0\,1)}$. -/
theorem untwisted_perm_conjAct_ne_self (K : Type*) [CommSemiring K] [Nontrivial K] :
    conjAct K (Equiv.Perm (Fin 3)) 1 (Equiv.swap (1 : Fin 3) 2)
        (of (Equiv.swap (0 : Fin 3) 1)) ≠
      of (Equiv.swap (0 : Fin 3) 1) := by
  intro h
  have hc := congr_arg
    (fun z : twistedMonoidAlgebra K (Equiv.Perm (Fin 3)) 1 ↦
      coeff z (Equiv.swap (0 : Fin 3) 1)) h
  have hne : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ ≠
      Equiv.swap 0 1 := by decide
  simp only [conjAct_of, Pi.one_apply, inv_one, mul_one, Units.val_one, one_smul] at hc
  rw [coeff_of_ne hne, coeff_of_self] at hc
  exact zero_ne_one hc

end SymmetricGroupExamples

section CyclicThreeExamples

/-- For the cyclic-$3$ crossed $2$-coboundary `PaperLib.groupCohomology.cyclicThreeCrossedCocycle`,
every single-handle element $H_\theta(\alpha, \beta)$ in $\mathbb{Z}_\theta[C_3]$ equals $1$. -/
theorem handleElem_cyclicThreeCrossedCocycle (α β : Multiplicative (ZMod 3)) :
    handleElem ℤ (Multiplicative (ZMod 3)) groupCohomology.cyclicThreeCrossedCocycle α β = 1 := by
  have hsym : groupCohomology.cyclicThreeCrossedCocycle α β =
      groupCohomology.cyclicThreeCrossedCocycle β α := by
    simp only [groupCohomology.cyclicThreeCrossedCocycle_apply, mul_comm]
  rw [handleElem_of_commute ℤ (Multiplicative (ZMod 3))
    groupCohomology.cyclicThreeCrossedCocycle (Commute.all α β), hsym, mul_inv_cancel,
    Units.val_one, one_smul]

/-- In $\mathbb{Z}_\theta[C_3]$ for `PaperLib.groupCohomology.cyclicThreeCrossedCocycle`, the
generator basis element satisfies $u_g u_g = -u_{g^2}$, exhibiting a nontrivial cocycle twist. -/
theorem of_mul_of_cyclicThreeCrossedCocycle :
    (of (Multiplicative.ofAdd (1 : ZMod 3)) :
        twistedMonoidAlgebra ℤ (Multiplicative (ZMod 3))
          groupCohomology.cyclicThreeCrossedCocycle) *
        of (Multiplicative.ofAdd (1 : ZMod 3)) =
      -(of (Multiplicative.ofAdd (2 : ZMod 3))) := by
  have hval : groupCohomology.cyclicThreeCrossedCocycle
      (Multiplicative.ofAdd (1 : ZMod 3)) (Multiplicative.ofAdd (1 : ZMod 3)) = -1 := by decide
  have hmul : (Multiplicative.ofAdd (1 : ZMod 3)) * Multiplicative.ofAdd (1 : ZMod 3) =
      Multiplicative.ofAdd (2 : ZMod 3) := by decide
  rw [of_mul_of, hval, hmul, Units.val_neg, Units.val_one, neg_one_smul]

end CyclicThreeExamples

section KleinFourExamples

private lemma kleinFourCocycle_skew_unit (K : Type*) [CommRing K] :
    TauCeti.kleinFourCocycle K (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) *
        (TauCeti.kleinFourCocycle K (Multiplicative.ofAdd (0, 1))
          (Multiplicative.ofAdd (1, 0)))⁻¹ = -1 := by
  have h12 : TauCeti.kleinFourCocycle K (Multiplicative.ofAdd (1, 0))
      (Multiplicative.ofAdd (0, 1)) = 1 := by
    rw [TauCeti.kleinFourCocycle_ofAdd, ite_eq_right_iff]
    exact fun h ↦ absurd h (by decide)
  have h21 : TauCeti.kleinFourCocycle K (Multiplicative.ofAdd (0, 1))
      (Multiplicative.ofAdd (1, 0)) = -1 := by
    rw [TauCeti.kleinFourCocycle_ofAdd, ite_eq_left_iff]
    exact fun h ↦ absurd h (by decide)
  rw [h12, h21, one_mul, inv_neg, inv_one]

/-- Evaluation of the single-handle element in $K_{\alpha_{\mathrm{Klein}}}[V_4]$ at the standard
Klein four-group generator pair $((1, 0), (0, 1))$:
$H_{\alpha_{\mathrm{Klein}}}((1, 0), (0, 1)) = (-1_K) \cdot 1$. -/
theorem handleElem_kleinFour (K : Type*) [CommRing K] :
    handleElem K TauCeti.KleinFour (TauCeti.kleinFourCocycle K)
        (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) =
      (-1 : K) • 1 := by
  rw [handleElem_of_commute K TauCeti.KleinFour (TauCeti.kleinFourCocycle K)
    (Commute.all _ _), kleinFourCocycle_skew_unit K, Units.val_neg, Units.val_one]

end KleinFourExamples

end TwistedMonoidAlgebra

namespace CrossedGroupAlgebra

section SymmetricGroupExamples

/-- Non-abelian crossed-action witness on $S_3$ in the bundled untwisted crossed $G$-algebra
`untwistedTwistedGroupAlgebra K (Equiv.Perm (Fin 3))` ($K_1[S_3]$) over any nontrivial commutative
ring $K$: $\varphi_{(1\,2)}(u_{(0\,1)}) \ne u_{(0\,1)}$. -/
theorem untwistedTwistedGroupAlgebra_perm_conjAct_ne_self (K : Type*) [CommRing K]
    [Nontrivial K] :
    (untwistedTwistedGroupAlgebra K (Equiv.Perm (Fin 3))).act (Equiv.swap (1 : Fin 3) 2)
        (TauCeti.TwistedMonoidAlgebra.of (Equiv.swap (0 : Fin 3) 1)) ≠
      TauCeti.TwistedMonoidAlgebra.of (Equiv.swap (0 : Fin 3) 1) := by
  rw [twistedGroupAlgebra_act]
  exact TwistedMonoidAlgebra.untwisted_perm_conjAct_ne_self K

end SymmetricGroupExamples

section CyclicThreeExamples

/-- Existence of a nontrivial, nondegenerate cohomological crossed $G$-algebra `twistedGroupAlgebra`
with non-constant normalized factor set $\theta \ne 1$, witnessed by $G = C_3$ and
`PaperLib.groupCohomology.cyclicThreeCrossedCocycle`. -/
theorem exists_nontrivial_twistedGroupAlgebra :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (θ : G → G → ℤˣ)
      (_ : TauCeti.IsFactorSet θ),
      θ ≠ 1 ∧
        Nontrivial (TauCeti.twistedMonoidAlgebra ℤ G θ) ∧
        (twistedGroupAlgebra ℤ G θ).IsNondegenerate := by
  refine ⟨Multiplicative (ZMod 3), inferInstance, inferInstance,
    groupCohomology.cyclicThreeCrossedCocycle, inferInstance, ?_, inferInstance, inferInstance⟩
  exact fun h ↦
    groupCohomology.cyclicThreeCrossedCocycle_ne_one (congr_fun (congr_fun h _) _)

/-- On the twisted crossed $C_3$-algebra `twistedGroupAlgebra` for
`PaperLib.groupCohomology.cyclicThreeCrossedCocycle`, the Frobenius trace of every single-handle
element equals $1$. -/
theorem twistedGroupAlgebra_cyclicThree_handleElem_eq_one (α β : Multiplicative (ZMod 3)) :
    (twistedGroupAlgebra ℤ (Multiplicative (ZMod 3))
      groupCohomology.cyclicThreeCrossedCocycle).trace
        (TwistedMonoidAlgebra.handleElem ℤ (Multiplicative (ZMod 3))
          groupCohomology.cyclicThreeCrossedCocycle α β) = 1 := by
  rw [TwistedMonoidAlgebra.handleElem_cyclicThreeCrossedCocycle, twistedGroupAlgebra_trace_apply,
    TwistedMonoidAlgebra.coeff_one_self]

end CyclicThreeExamples

section KleinFourExamples

/-- Genus-$1$ Klein four-group Dijkgraaf--Witten phase: for any finite index set $S$, unit
weights $\lambda : S \to K^\times$, and constant factor set `TauCeti.kleinFourCocycle K`, the
bundle Verlinde partition function on $[((1, 0), (0, 1))]$ evaluates to $-\lvert S \rvert \cdot
1_K$. -/
theorem bundleVerlindePartition_kleinFour_genus_one {K S : Type*} [CommRing K] [Fintype S]
    (lam : S → Kˣ) :
    bundleVerlindePartition (fun _ : S ↦ TauCeti.kleinFourCocycle K) lam
        [(Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1))] =
      -(Fintype.card S : K) := by
  rw [bundleVerlindePartition_singleton_of_commGroup,
    TwistedMonoidAlgebra.kleinFourCocycle_skew_unit K, Units.val_neg, Units.val_one,
    Finset.sum_const, Finset.card_univ, smul_neg, nsmul_one]

/-- Separation witness for abelian genus-$1$ twisted bundle Verlinde partition functions: there
exist a finite abelian group $G$, a normalized factor set $\theta : G \to G \to \mathbb{Z}^\times$,
and torus holonomies $(\alpha, \beta)$ giving $-1 \ne \lvert \mathrm{Fin}\,1 \rvert$. -/
theorem exists_nontrivial_bundleVerlindePartition_commGroup :
    ∃ (G : Type) (_ : CommGroup G) (_ : Fintype G) (θ : G → G → ℤˣ)
      (_ : TauCeti.IsFactorSet θ) (α β : G),
      bundleVerlindePartition (S := Fin 1) (fun _ ↦ θ) (fun _ ↦ 1) [(α, β)] = (-1 : ℤ) ∧
        bundleVerlindePartition (S := Fin 1) (fun _ ↦ θ) (fun _ ↦ 1) [(α, β)] ≠
          (Fintype.card (Fin 1) : ℤ) := by
  refine ⟨TauCeti.KleinFour, inferInstance, inferInstance, TauCeti.kleinFourCocycle ℤ,
    inferInstance, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1), ?_, ?_⟩
  · rw [bundleVerlindePartition_kleinFour_genus_one, Fintype.card_fin, Nat.cast_one]
  · rw [bundleVerlindePartition_kleinFour_genus_one, Fintype.card_fin, Nat.cast_one]
    decide

end KleinFourExamples

section QuaternionGroupExamples

/-- Non-abelian genus-$1$ obstruction for the quaternion group $Q_8 = \mathrm{QuaternionGroup}\,2$:
because $[a(1), x a(0)] = a(2) \ne 1$, `bundleVerlindePartition` vanishes identically on
$[(a(1), x a(0))]$ for every family of normalized factor sets and unit weights. -/
theorem bundleVerlindePartition_quaternionGroup_genus_one {K S : Type*} [CommRing K]
    [Fintype S] (θ : S → QuaternionGroup 2 → QuaternionGroup 2 → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) :
    bundleVerlindePartition θ lam [(QuaternionGroup.a 1, QuaternionGroup.xa 0)] = 0 := by
  have hne : groupCohomology.totalCommutatorHolonomy
      [(QuaternionGroup.a (n := 2) 1, QuaternionGroup.xa (n := 2) 0)] ≠ 1 := by decide
  exact bundleVerlindePartition_of_ne_one θ lam hne

/-- Genus-$2$ flat total commutator holonomy in $Q_8$: duplicating the non-commuting handle pair
$(a(1), x a(0))$ cancels the central order-$2$ commutator $a(2)$ to $1$. -/
theorem totalCommutatorHolonomy_quaternionGroup_genus_two :
    groupCohomology.totalCommutatorHolonomy
        [(QuaternionGroup.a (n := 2) 1, QuaternionGroup.xa (n := 2) 0),
          (QuaternionGroup.a (n := 2) 1, QuaternionGroup.xa (n := 2) 0)] = 1 := by
  decide

/-- Twisted genus-$2$ bundle Verlinde formula on $Q_8$ for the duplicated non-commuting handle
pair $u_2 = [(a(1), x a(0)), (a(1), x a(0))]$: since $\gamma(u_2) = 1$,
$Z_{\mathrm{HQFT}}(\theta, \lambda, u_2) = \sum_{s \in S} \lambda_s^{-1} \langle \theta_s,
u_2 \rangle$. -/
theorem bundleVerlindePartition_quaternionGroup_genus_two {K S : Type*} [CommRing K]
    [Fintype S] (θ : S → QuaternionGroup 2 → QuaternionGroup 2 → Kˣ)
    [∀ s, TauCeti.IsFactorSet (θ s)] (lam : S → Kˣ) :
    bundleVerlindePartition θ lam
        [(QuaternionGroup.a 1, QuaternionGroup.xa 0),
          (QuaternionGroup.a 1, QuaternionGroup.xa 0)] =
      ∑ s : S, (((lam s)⁻¹ : Kˣ) : K) *
        ((TwistedMonoidAlgebra.surfaceCocycle (θ s)
          [(QuaternionGroup.a 1, QuaternionGroup.xa 0),
            (QuaternionGroup.a 1, QuaternionGroup.xa 0)] : Kˣ) : K) := by
  rw [bundleVerlindePartition_of_eq_one θ lam totalCommutatorHolonomy_quaternionGroup_genus_two]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hwt : (lam s : K) * (((lam s)⁻¹ : Kˣ) : K) ^
      [(QuaternionGroup.a (n := 2) 1, QuaternionGroup.xa (n := 2) 0),
        (QuaternionGroup.a (n := 2) 1, QuaternionGroup.xa (n := 2) 0)].length =
      (((lam s)⁻¹ : Kˣ) : K) := by
    rw [List.length_cons, List.length_singleton, sq, ← mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_mul]
  rw [hwt]

/-- Untwisted genus-$2$ Verlinde recovery on $Q_8$: at trivial $2$-cocycles $\theta_s \equiv 1$
along $[(a(1), x a(0)), (a(1), x a(0))]$, `bundleVerlindePartition` recovers
`PaperLib.ExtendedFrobeniusAlgebra.verlindePartition lam 2`. -/
theorem bundleVerlindePartition_quaternionGroup_genus_two_one {K S : Type*} [CommRing K]
    [Fintype S] (lam : S → Kˣ) :
    bundleVerlindePartition
        (fun _ : S ↦ (1 : QuaternionGroup 2 → QuaternionGroup 2 → Kˣ)) lam
        [(QuaternionGroup.a 1, QuaternionGroup.xa 0),
          (QuaternionGroup.a 1, QuaternionGroup.xa 0)] =
      ExtendedFrobeniusAlgebra.verlindePartition lam 2 :=
  bundleVerlindePartition_one_of_eq_one lam totalCommutatorHolonomy_quaternionGroup_genus_two

end QuaternionGroupExamples

end CrossedGroupAlgebra

end PaperLib

end
