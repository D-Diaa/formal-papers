/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.ReducedHomology
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone

/-!
# Cone Acyclicity and Discrete and Full-Simplex Simplicial Homology

Specializations of canonical cone acyclicity
(`AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone`) and degree-`0`
connected-component homology (`AbstractSimplicialComplex.simplicialHomologyZeroLinearEquiv`) to
the cone construction `K.cone`, the discrete complex `⊥` (including the `0`-sphere on `Bool`), and
the full simplex `⊤` on a nonempty vertex type. All results in this module are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `AbstractSimplicialComplex.simplicialHomologyZeroConeEquiv`: `R`-linear isomorphism
  `K.cone.SimplicialHomology R 0 ≃ₗ[R] R` sending a `0`-cycle class to its augmentation.
* `AbstractSimplicialComplex.simplicialHomologyBotZero`: `R`-linear isomorphism
  `(⊥ : AbstractSimplicialComplex ι).SimplicialHomology R 0 ≃ₗ[R] (ι → R)` for finite `ι`.
* `AbstractSimplicialComplex.reducedSimplicialHomologyBotBoolZero`: `R`-linear isomorphism
  `(⊥ : AbstractSimplicialComplex Bool).ReducedSimplicialHomology R 0 ≃ₗ[R] R` for the `0`-sphere.
* `AbstractSimplicialComplex.simplicialHomologyTopZero`: `R`-linear isomorphism
  `(⊤ : AbstractSimplicialComplex ι).SimplicialHomology R 0 ≃ₗ[R] R` for nonempty `ι`.

## Main results

* `AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_cone`: vanishing of reduced
  simplicial homology of `K.cone` in all degrees `n : ℕ`.
* `AbstractSimplicialComplex.simplicialHomologyZeroConeEquiv_mk`: action of
  `simplicialHomologyZeroConeEquiv` on a `0`-cycle class equals its augmentation.
* `AbstractSimplicialComplex.subsingleton_simplicialHomology_cone_succ`: vanishing of positive-
  degree simplicial homology of `K.cone`.
* `AbstractSimplicialComplex.subsingleton_simplicialHomology_bot_succ`: vanishing of positive-
  degree simplicial homology of the discrete complex `⊥`.
* `AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_bot_bool_succ`: vanishing of
  positive-degree reduced simplicial homology of the `0`-sphere on `Bool`.
* `AbstractSimplicialComplex.simplicialHomologyTopZero_mk`: action of `simplicialHomologyTopZero`
  on a `0`-cycle class equals its augmentation.
* `AbstractSimplicialComplex.subsingleton_simplicialHomology_top_succ`: vanishing of positive-
  degree simplicial homology of the full simplex `⊤` on a nonempty vertex type.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 2.1,
  ISBN `0-521-79540-0`.
* J. R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018, Sections 8 and 13,
  DOI `10.1201/9780429493911`.
* E. H. Spanier, *Algebraic Topology*, Springer, 1981, Chapter 4,
  DOI `10.1007/978-1-4684-9322-1`.
* V. V. Prasolov, *Elements of Combinatorial and Differential Topology*, Graduate Studies in
  Mathematics **74**, American Mathematical Society, 2006, Chapter 3, ISBN `0-8218-3809-1`.

## Tags

simplicial complex, simplicial homology, reduced homology, cone acyclicity, full simplex,
discrete complex
-/

public section

noncomputable section

universe u v w

namespace AbstractSimplicialComplex

/-! ### 1. Cone acyclicity for `K.cone` -/

section ConeAcyclicity

private def simplicialHomologyZeroEquivOfSubsingleton {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (v₀ : ι)
    [Subsingleton (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R 0)] :
    K.SimplicialHomology R 0 ≃ₗ[R] R :=
  (K.simplicialHomologyZeroSplitting R v₀).trans
    { toFun := Prod.snd
      invFun := fun r ↦ (0, r)
      left_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem simplicialHomologyZeroEquivOfSubsingleton_mk {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] (v₀ : ι)
    [Subsingleton (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K R 0)]
    (z : LinearMap.ker (K.orderedOutBoundary R 0)) :
    simplicialHomologyZeroEquivOfSubsingleton K R v₀ (Submodule.Quotient.mk z) =
      K.orderedAugmentation R z.1 := by
  simp only [simplicialHomologyZeroEquivOfSubsingleton, LinearEquiv.trans_apply]
  exact K.snd_simplicialHomologyZeroSplitting_mk R v₀ z

/-- Every cone `K.cone` has trivial canonical reduced simplicial homology in all degrees `n : ℕ`. -/
theorem subsingleton_reducedSimplicialHomology_cone {ι : Type u} (K : AbstractSimplicialComplex ι)
    [LinearOrder (ι ⊕ PUnit.{w + 1})] (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K.cone R n) :=
  PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone K.cone R
    (v₀ := Sum.inr PUnit.unit)
    (fun σ hσ ↦ by
      rw [mem_cone_iff] at hσ ⊢
      refine ⟨Finset.insert_nonempty _ _, ?_⟩
      have hleft : (insert (Sum.inr PUnit.unit) σ).toLeft = σ.toLeft := by
        ext v; simp
      rw [hleft]; exact hσ.2) n

/-- Degree-`0` simplicial homology of a cone `K.cone` is `R`-linearly isomorphic to `R`. -/
def simplicialHomologyZeroConeEquiv {ι : Type u} (K : AbstractSimplicialComplex ι)
    [LinearOrder (ι ⊕ PUnit.{w + 1})] (R : Type v) [Ring R] :
    K.cone.SimplicialHomology R 0 ≃ₗ[R] R :=
  have : Subsingleton (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K.cone R 0) :=
    subsingleton_reducedSimplicialHomology_cone K R 0
  simplicialHomologyZeroEquivOfSubsingleton K.cone R (Sum.inr PUnit.unit)

/-- Action of `simplicialHomologyZeroConeEquiv` on a `0`-cycle class equals its augmentation. -/
@[simp] theorem simplicialHomologyZeroConeEquiv_mk {ι : Type u} (K : AbstractSimplicialComplex ι)
    [LinearOrder (ι ⊕ PUnit.{w + 1})] (R : Type v) [Ring R]
    (z : LinearMap.ker (K.cone.orderedOutBoundary R 0)) :
    simplicialHomologyZeroConeEquiv K R (Submodule.Quotient.mk z) =
      K.cone.orderedAugmentation R z.1 := by
  have : Subsingleton (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K.cone R 0) :=
    subsingleton_reducedSimplicialHomology_cone K R 0
  exact simplicialHomologyZeroEquivOfSubsingleton_mk K.cone R (Sum.inr PUnit.unit) z

/-- Positive-degree simplicial homology of a cone `K.cone` vanishes. -/
theorem subsingleton_simplicialHomology_cone_succ {ι : Type u} (K : AbstractSimplicialComplex ι)
    [LinearOrder (ι ⊕ PUnit.{w + 1})] (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton (K.cone.SimplicialHomology R (n + 1)) :=
  have : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology K.cone R (n + 1)) :=
    subsingleton_reducedSimplicialHomology_cone K R (n + 1)
  (K.cone.reducedSimplicialHomologySuccEquiv R n).symm.toEquiv.subsingleton

end ConeAcyclicity

/-! ### 2. Discrete and full-simplex base cases -/

section BaseCases

private theorem isEmpty_realizationCell_bot_succ {ι : Type u} (n : ℕ) :
    IsEmpty (RealizationCell (⊥ : AbstractSimplicialComplex ι) (n + 1)) :=
  ⟨fun c ↦ by
    obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp c.1.2
    have hcard := c.2
    rw [hv, Finset.card_singleton] at hcard
    omega⟩

private theorem oneSkeleton_bot_eq_bot {ι : Type u} :
    (⊥ : AbstractSimplicialComplex ι).oneSkeleton = ⊥ := by
  classical
  ext u v
  rw [oneSkeleton_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨huv, hpair⟩
  obtain ⟨w, hw⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hpair
  have hu : u = w := Finset.mem_singleton.mp (hw ▸ Finset.mem_insert_self u {v})
  have hv : v = w := Finset.mem_singleton.mp
    (hw ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  exact huv (hu.trans hv.symm)

private def connectedComponentBotEquiv {ι : Type u} :
    (⊥ : AbstractSimplicialComplex ι).oneSkeleton.ConnectedComponent ≃ ι where
  toFun C := C.lift id fun u v hwalk _ ↦ by
    cases hwalk with
    | nil => rfl
    | cons hadj _ =>
      rw [oneSkeleton_bot_eq_bot] at hadj
      exact False.elim hadj
  invFun v := (⊥ : AbstractSimplicialComplex ι).oneSkeleton.connectedComponentMk v
  left_inv C := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v => rfl
  right_inv _ := rfl

/-- Degree-`0` simplicial homology of the discrete complex `⊥` on a finite vertex type `ι` is
`R`-linearly isomorphic to `ι → R`, obtained from `simplicialHomologyZeroLinearEquiv`. -/
def simplicialHomologyBotZero {ι : Type u} [Fintype ι] [LinearOrder ι] (R : Type v) [Ring R] :
    (⊥ : AbstractSimplicialComplex ι).SimplicialHomology R 0 ≃ₗ[R] (ι → R) :=
  ((PaperLib.AbstractSimplicialComplex.simplicialHomologyZeroLinearEquiv
      (⊥ : AbstractSimplicialComplex ι) R).trans
    (Finsupp.domLCongr connectedComponentBotEquiv)).trans
    (Finsupp.linearEquivFunOnFinite R R ι)

/-- Positive-degree simplicial homology of the discrete complex `⊥` vanishes. -/
theorem subsingleton_simplicialHomology_bot_succ {ι : Type u} [LinearOrder ι] (R : Type v)
    [Ring R] (n : ℕ) :
    Subsingleton ((⊥ : AbstractSimplicialComplex ι).SimplicialHomology R (n + 1)) := by
  have : IsEmpty (RealizationCell (⊥ : AbstractSimplicialComplex ι) (n + 1)) :=
    isEmpty_realizationCell_bot_succ n
  have : Subsingleton (LinearMap.ker
      ((⊥ : AbstractSimplicialComplex ι).orderedOutBoundary R (n + 1))) :=
    ⟨fun a b ↦ Subtype.ext (Finsupp.ext fun c ↦ IsEmpty.elim ‹_› c)⟩
  infer_instance

private def kerOrderedAugmentationBotBoolEquiv (R : Type v) [Ring R] :
    (LinearMap.ker ((⊥ : AbstractSimplicialComplex Bool).orderedAugmentation R) : Type v) ≃ₗ[R]
      R :=
  let K : AbstractSimplicialComplex Bool := ⊥
  let cF : RealizationCell K 0 := RealizationCell.vertex K false
  let cT : RealizationCell K 0 := RealizationCell.vertex K true
  have hcell : ∀ c : RealizationCell K 0, c = cF ∨ c = cT := fun c ↦ by
    rw [c.eq_vertex]
    cases c.vertexEmbedding 0 with
    | false => exact Or.inl rfl
    | true => exact Or.inr rfl
  have hne : cF ≠ cT := fun h ↦ by
    have h0 := congrArg (fun c : RealizationCell K 0 ↦ c.vertexEmbedding 0) h
    simp [cF, cT] at h0
  have hsum : ∀ z : TauCeti.OrderedSimplicialChain K R 0,
      K.orderedAugmentation R z = z cF + z cT := fun z ↦ by
    have hz : z = Finsupp.single cF (z cF) + Finsupp.single cT (z cT) := by
      ext c
      rcases hcell c with rfl | rfl
      · simp [hne.symm]
      · simp [hne]
    conv_lhs => rw [hz]
    rw [map_add, orderedAugmentation_single, orderedAugmentation_single]
  { toFun := fun z ↦ z.1 cT
    invFun := fun r ↦ ⟨Finsupp.single cT r - Finsupp.single cF r, by
      rw [LinearMap.mem_ker, map_sub, orderedAugmentation_single, orderedAugmentation_single,
        sub_self]⟩
    left_inv := fun z ↦ Subtype.ext (by
      have h0 : z.1 cF + z.1 cT = 0 := by rw [← hsum]; exact LinearMap.mem_ker.mp z.2
      have hF : z.1 cF = -z.1 cT := eq_neg_of_add_eq_zero_left h0
      ext c
      rcases hcell c with rfl | rfl
      · simp [hne.symm, hF]
      · simp [hne])
    right_inv := fun r ↦ by simp [hne]
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- Degree-`0` canonical reduced simplicial homology of the `0`-sphere
`(⊥ : AbstractSimplicialComplex Bool)` is `R`-linearly isomorphic to `R`. -/
def reducedSimplicialHomologyBotBoolZero (R : Type v) [Ring R] :
    PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
      (⊥ : AbstractSimplicialComplex Bool) R 0 ≃ₗ[R] R :=
  let K : AbstractSimplicialComplex Bool := ⊥
  have : IsEmpty (RealizationCell K 1) := isEmpty_realizationCell_bot_succ 0
  have hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0) = ⊥ :=
    eq_bot_iff.mpr fun _ ⟨y, hy⟩ ↦ by
      have hy0 : y = 0 := Finsupp.ext fun c ↦ IsEmpty.elim ‹_› c
      rw [hy0, map_zero] at hy
      exact hy.symm
  have hcomap : (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) R 0)).comap
      (LinearMap.ker (K.orderedAugmentation R)).subtype = ⊥ := by
    rw [hrange, Submodule.comap_bot, Submodule.ker_subtype]
  (K.reducedSimplicialHomologyZeroEquivAugQuot R).trans
    ((Submodule.quotEquivOfEqBot _ hcomap).trans (kerOrderedAugmentationBotBoolEquiv R))

/-- Positive-degree canonical reduced simplicial homology of the `0`-sphere
`(⊥ : AbstractSimplicialComplex Bool)` vanishes. -/
theorem subsingleton_reducedSimplicialHomology_bot_bool_succ (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (⊥ : AbstractSimplicialComplex Bool) R (n + 1)) :=
  have : Subsingleton ((⊥ : AbstractSimplicialComplex Bool).SimplicialHomology R (n + 1)) :=
    subsingleton_simplicialHomology_bot_succ R n
  ((⊥ : AbstractSimplicialComplex Bool).reducedSimplicialHomologySuccEquiv R n).toEquiv.subsingleton

private theorem subsingleton_reducedSimplicialHomology_top {ι : Type u} [Nonempty ι]
    [LinearOrder ι] (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (⊤ : AbstractSimplicialComplex ι) R n) :=
  PaperLib.AbstractSimplicialComplex.subsingleton_reducedSimplicialHomology_of_cone
    (⊤ : AbstractSimplicialComplex ι) R
    (v₀ := Classical.arbitrary ι) (fun _ _ ↦ Finset.insert_nonempty _ _) n

/-- Degree-`0` simplicial homology of the full simplex `⊤` on a nonempty vertex type is
`R`-linearly isomorphic to `R`. -/
def simplicialHomologyTopZero {ι : Type u} [Nonempty ι] [LinearOrder ι] (R : Type v) [Ring R] :
    (⊤ : AbstractSimplicialComplex ι).SimplicialHomology R 0 ≃ₗ[R] R :=
  have : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (⊤ : AbstractSimplicialComplex ι) R 0) :=
    subsingleton_reducedSimplicialHomology_top R 0
  simplicialHomologyZeroEquivOfSubsingleton (⊤ : AbstractSimplicialComplex ι) R
    (Classical.arbitrary ι)

/-- Action of `simplicialHomologyTopZero` on a `0`-cycle class equals its augmentation. -/
@[simp] theorem simplicialHomologyTopZero_mk {ι : Type u} [Nonempty ι] [LinearOrder ι]
    (R : Type v) [Ring R]
    (z : LinearMap.ker ((⊤ : AbstractSimplicialComplex ι).orderedOutBoundary R 0)) :
    simplicialHomologyTopZero R (Submodule.Quotient.mk z) =
      (⊤ : AbstractSimplicialComplex ι).orderedAugmentation R z.1 := by
  have : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (⊤ : AbstractSimplicialComplex ι) R 0) :=
    subsingleton_reducedSimplicialHomology_top R 0
  exact simplicialHomologyZeroEquivOfSubsingleton_mk (⊤ : AbstractSimplicialComplex ι) R
    (Classical.arbitrary ι) z

/-- Positive-degree simplicial homology of the full simplex `⊤` on a nonempty vertex type vanishes.
-/
theorem subsingleton_simplicialHomology_top_succ {ι : Type u} [Nonempty ι] [LinearOrder ι]
    (R : Type v) [Ring R] (n : ℕ) :
    Subsingleton ((⊤ : AbstractSimplicialComplex ι).SimplicialHomology R (n + 1)) :=
  have : Subsingleton
      (PaperLib.AbstractSimplicialComplex.ReducedSimplicialHomology
        (⊤ : AbstractSimplicialComplex ι) R (n + 1)) :=
    subsingleton_reducedSimplicialHomology_top R (n + 1)
  ((⊤ : AbstractSimplicialComplex ι).reducedSimplicialHomologySuccEquiv R
    n).symm.toEquiv.subsingleton

end BaseCases

end AbstractSimplicialComplex
