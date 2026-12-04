module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Basic
public import TauCeti.AlgebraicTopology.LocalCoefficient.Covering

import TauCeti.Topology.Covering.Degree
import TauCeti.Topology.Homotopy.Monodromy.Basic

/-!
# Finite-Sheeted Transfer–Augmentation Identity and Maschke Splitting

This module establishes fibre cardinality invariance along paths and the Maschke-style
transfer–augmentation splitting for finite-sheeted covering maps:

- **Fibre cardinality invariance along paths** (`IsCoveringMap.finite_fiber_iff_of_path`,
  `IsCoveringMap.natCard_fiber_eq_of_path`, `IsCoveringMap.natCard_fiber_eq`): covering monodromy
  induces fibre bijections along path homotopy classes, preserving finiteness and `Nat.card`
  along paths and globally on preconnected base spaces.
- **Finite-sheeted transfer–augmentation identity and Maschke splitting**
  (`IsCoveringMap.permutationLocalSystemTransfer_comp_augmentation_app`,
  `IsCoveringMap.permutationLocalSystemTransfer_comp_augmentation_eq_nsmul`,
  `IsCoveringMap.permutationLocalSystemNormalizedTransfer`,
  `IsCoveringMap.reducedPermutationLocalSystem`,
  `IsCoveringMap.permutationLocalSystemSplittingIso`,
  `IsCoveringMap.isSplitMono_cohomologyCoefficientMap_normalizedTransfer`,
  `IsCoveringMap.isSplitEpi_twistedHomologyCoefficientMap_augmentation`): on finite fibres,
  transfer followed by augmentation acts at `x` as multiplication by `Nat.card (p ⁻¹' {x})`, and
  globally as `n • 𝟙 _` on `n`-sheeted covers. When `(n : R)` is invertible in a general ring `R`,
  normalizing transfer splits augmentation, decomposing
  `permutationLocalSystem R ≅ R̲ ⊞ reducedPermutationLocalSystem R` and inducing split
  monomorphisms on direct twisted cohomology and split epimorphisms on twisted singular homology
  in all degrees.

## Main declarations

- `IsCoveringMap.natCard_fiber_eq_of_path`, `IsCoveringMap.natCard_fiber_eq`
- `IsCoveringMap.permutationLocalSystemTransfer_comp_augmentation_app`,
  `IsCoveringMap.permutationLocalSystemTransfer_comp_augmentation_eq_nsmul`,
  `IsCoveringMap.permutationLocalSystemNormalizedTransfer`,
  `IsCoveringMap.permutationLocalSystemNormalizedTransfer_comp_augmentation`,
  `IsCoveringMap.isSplitEpi_permutationLocalSystemAugmentation`,
  `IsCoveringMap.reducedPermutationLocalSystem`,
  `IsCoveringMap.permutationLocalSystemSplittingIso`,
  `IsCoveringMap.isSplitMono_cohomologyCoefficientMap_normalizedTransfer`,
  `IsCoveringMap.isSplitEpi_twistedHomologyCoefficientMap_augmentation`
-/

public section

noncomputable section

open CategoryTheory Limits TauCeti

universe u

namespace IsCoveringMap

/-! ### Fibre cardinality invariance along paths -/

section FiberCardinality

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  (hp : IsCoveringMap p)

include hp in
/-- Finiteness of covering fibres is invariant along path homotopy classes. -/
theorem finite_fiber_iff_of_path {x y : B} (γ : Path.Homotopic.Quotient x y) :
    Finite (p ⁻¹' {x}) ↔ Finite (p ⁻¹' {y}) :=
  (coveringFiberEquiv hp γ).finite_iff

include hp in
/-- Cardinality (`Nat.card`) of covering fibres is invariant along path homotopy classes. -/
theorem natCard_fiber_eq_of_path {x y : B} (γ : Path.Homotopic.Quotient x y) :
    Nat.card (p ⁻¹' {x}) = Nat.card (p ⁻¹' {y}) :=
  Nat.card_congr (coveringFiberEquiv hp γ)

include hp in
/-- On a preconnected base space, all fibres of a covering map have equal `Nat.card`. -/
theorem natCard_fiber_eq [PreconnectedSpace B] (x y : B) :
    Nat.card (p ⁻¹' {x}) = Nat.card (p ⁻¹' {y}) :=
  hp.isLocallyConstant_natCard_fiber.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial

end FiberCardinality

/-! ### Finite-sheeted transfer–augmentation identity and Maschke splitting -/

section TransferSplitting

variable {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsCoveringMap p) (R : Type u) [Ring R]

/-- Evaluating the augmentation morphism on a single sheet basis vector returns its coefficient. -/
@[simp, grind =]
theorem permutationLocalSystemAugmentation_app_single (x : FundamentalGroupoid B)
    (e : p ⁻¹' {x.as}) (r : R) :
    ModuleCat.Hom.hom (B := ModuleCat.of R R)
      ((hp.permutationLocalSystemAugmentation R).app x) (Finsupp.single e r) = r := by
  have h := congrArg
    (fun f : ModuleCat.of R R ⟶
        ((LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of R R)).obj x ↦ f.hom r)
    (hp.permutationLocalSystemSingle_augmentation_app R x e)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, hp.permutationLocalSystemSingle_hom_apply] at h
  exact h

/-- At each point `x`, transfer followed by augmentation on finite fibres equals scalar
multiplication by `Nat.card (p ⁻¹' {x.as})` on `ModuleCat.of R R`. -/
theorem permutationLocalSystemTransfer_augmentation_app (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (x : FundamentalGroupoid B) :
    (hp.permutationLocalSystemTransfer R hfin ≫ hp.permutationLocalSystemAugmentation R).app x =
      Nat.card (p ⁻¹' {x.as}) • 𝟙 (((LocalCoefficientSystem.constantFunctor B).obj
        (ModuleCat.of R R)).obj x) := by
  classical
  have := hfin x.as
  let _ := Fintype.ofFinite (p ⁻¹' {x.as})
  let tr : ModuleCat.of R R ⟶ (hp.permutationLocalSystem R).obj x :=
    (hp.permutationLocalSystemTransfer R hfin).app x
  let aug : (hp.permutationLocalSystem R).obj x ⟶ ModuleCat.of R R :=
    (hp.permutationLocalSystemAugmentation R).app x
  have htr : tr = ∑ e, hp.permutationLocalSystemSingle R x e :=
    hp.permutationLocalSystemTransfer_app R hfin x
  change tr ≫ aug = Nat.card (p ⁻¹' {x.as}) • 𝟙 (ModuleCat.of R R)
  rw [htr, Preadditive.sum_comp]
  have hsingle (e : p ⁻¹' {x.as}) :
      hp.permutationLocalSystemSingle R x e ≫ aug = 𝟙 (ModuleCat.of R R) :=
    hp.permutationLocalSystemSingle_augmentation_app R x e
  simp only [hsingle, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]

/-- **Pointwise transfer–augmentation formula**: at `x : FundamentalGroupoid B`, transfer followed
by augmentation sends `r : R` to `(Nat.card (p ⁻¹' {x.as}) : R) * r`. -/
@[grind =]
theorem permutationLocalSystemTransfer_comp_augmentation_app (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (x : FundamentalGroupoid B) (r : R) :
    ((hp.permutationLocalSystemTransfer R hfin ≫
        hp.permutationLocalSystemAugmentation R).app x).hom r =
      (Nat.card (p ⁻¹' {x.as}) : R) * r := by
  have h : ((hp.permutationLocalSystemTransfer R hfin ≫
      hp.permutationLocalSystemAugmentation R).app x :
        ModuleCat.of R R ⟶ ModuleCat.of R R) =
    Nat.card (p ⁻¹' {x.as}) • 𝟙 (ModuleCat.of R R) :=
    hp.permutationLocalSystemTransfer_augmentation_app R hfin x
  have hr := congrArg (fun f : ModuleCat.of R R ⟶ ModuleCat.of R R ↦ f.hom r) h
  rw [ModuleCat.hom_nsmul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
    nsmul_eq_mul] at hr
  exact hr

/-- **Global `n`-sheeted transfer–augmentation identity**: when every fibre of `p` has finite
cardinality `n`, `permutationLocalSystemTransfer ≫ permutationLocalSystemAugmentation = n • 𝟙 _`. -/
theorem permutationLocalSystemTransfer_comp_augmentation_eq_nsmul
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) :
    hp.permutationLocalSystemTransfer R hfin ≫ hp.permutationLocalSystemAugmentation R =
      n • 𝟙 ((LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of R R)) := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [hp.permutationLocalSystemTransfer_augmentation_app R hfin x, hn x.as]
  simp only [NatTrans.app_nsmul, NatTrans.id_app]

/-- **Normalized transfer morphism** `R̲ ⟶ hp.permutationLocalSystem R` for a finite-sheeted
covering over a ring `R` with `[Invertible (n : R)]`, scaling the constant fibre by the central
unit `⅟(n : R)` via left-linear right multiplication `LinearMap.mulRight R (⅟(n : R))` before
applying `permutationLocalSystemTransfer`. -/
def permutationLocalSystemNormalizedTransfer (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ)
    [Invertible (n : R)] :
    (LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of R R) ⟶
      hp.permutationLocalSystem R :=
  (LocalCoefficientSystem.constantFunctor B).map
      (ModuleCat.ofHom (LinearMap.mulRight R (⅟(n : R)))) ≫
    hp.permutationLocalSystemTransfer R hfin

/-- Definitional unfolding of `permutationLocalSystemNormalizedTransfer`. -/
theorem permutationLocalSystemNormalizedTransfer_def (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ)
    [Invertible (n : R)] :
    hp.permutationLocalSystemNormalizedTransfer R hfin n =
      (LocalCoefficientSystem.constantFunctor B).map
          (ModuleCat.ofHom (LinearMap.mulRight R (⅟(n : R)))) ≫
        hp.permutationLocalSystemTransfer R hfin := by
  rfl

/-- Explicit `Finsupp` formula for `permutationLocalSystemNormalizedTransfer` at `x`: sends `r` to
the constant sheet function `e ↦ r * ⅟(n : R)`. -/
@[simp, grind =]
theorem permutationLocalSystemNormalizedTransfer_app_hom_apply
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) [Invertible (n : R)]
    (x : FundamentalGroupoid B) (r : R) :
    ModuleCat.Hom.hom (A := ModuleCat.of R R)
      ((hp.permutationLocalSystemNormalizedTransfer R hfin n).app x) r =
      have := hfin x.as
      (Finsupp.linearEquivFunOnFinite R R (p ⁻¹' {x.as})).symm (fun _ ↦ r * ⅟(n : R)) := by
  classical
  have := hfin x.as
  let _ := Fintype.ofFinite (p ⁻¹' {x.as})
  have htr := congrArg
    (fun (f : ModuleCat.of R R ⟶ (hp.permutationLocalSystem R).obj x) ↦ f.hom (r * ⅟(n : R)))
    (hp.permutationLocalSystemTransfer_app R hfin x)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply] at htr
  have hsum :
      (∑ d, (hp.permutationLocalSystemSingle R x d).hom (r * ⅟(n : R)) : (p ⁻¹' {x.as}) →₀ R) =
        ∑ d, Finsupp.single d (r * ⅟(n : R)) :=
    Finset.sum_congr rfl fun d _ ↦
      hp.permutationLocalSystemSingle_hom_apply R x d (r * ⅟(n : R))
  have heqv :
      ((Finsupp.linearEquivFunOnFinite R R (p ⁻¹' {x.as})).symm (fun _ ↦ r * ⅟(n : R)) :
          (p ⁻¹' {x.as}) →₀ R) =
        ∑ d, Finsupp.single d (r * ⅟(n : R)) :=
    Finsupp.equivFunOnFinite_symm_eq_sum _
  exact htr.trans (hsum.trans heqv.symm)

/-- Evaluating `permutationLocalSystemNormalizedTransfer` at any sheet `u` returns
`r * ⅟(n : R)`. -/
@[simp]
theorem permutationLocalSystemNormalizedTransfer_app_hom_apply_apply
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) [Invertible (n : R)]
    (x : FundamentalGroupoid B) (r : R) (u : p ⁻¹' {x.as}) :
    DFunLike.coe (F := (p ⁻¹' {x.as}) →₀ R)
      (ModuleCat.Hom.hom (A := ModuleCat.of R R)
        ((hp.permutationLocalSystemNormalizedTransfer R hfin n).app x) r) u =
      r * ⅟(n : R) := by
  have := hfin x.as
  rw [permutationLocalSystemNormalizedTransfer_app_hom_apply]
  simp [Finsupp.linearEquivFunOnFinite]

/-- **Normalized transfer–augmentation splitting identity**: on an `n`-sheeted covering with
`[Invertible (n : R)]`, `permutationLocalSystemNormalizedTransfer` is a right inverse (section) to
`permutationLocalSystemAugmentation`. -/
@[reassoc (attr := simp)]
theorem permutationLocalSystemNormalizedTransfer_comp_augmentation
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) [Invertible (n : R)]
    (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) :
    hp.permutationLocalSystemNormalizedTransfer R hfin n ≫
        hp.permutationLocalSystemAugmentation R =
      𝟙 ((LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of R R)) := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun (r : R) ↦ ?_)
  change ((hp.permutationLocalSystemTransfer R hfin ≫
      hp.permutationLocalSystemAugmentation R).app x).hom (r * ⅟(n : R)) = r
  rw [hp.permutationLocalSystemTransfer_comp_augmentation_app R hfin x, hn x.as,
    ← mul_assoc, (Nat.cast_commute n r).eq, mul_assoc, mul_invOf_self, mul_one]

/-- Explicit `SplitEpi` structure on `hp.permutationLocalSystemAugmentation R` with section
`hp.permutationLocalSystemNormalizedTransfer R hfin n`. -/
def permutationLocalSystemSplitEpi (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ)
    [Invertible (n : R)] (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) :
    SplitEpi (hp.permutationLocalSystemAugmentation R) where
  section_ := hp.permutationLocalSystemNormalizedTransfer R hfin n
  id := hp.permutationLocalSystemNormalizedTransfer_comp_augmentation R hfin n hn

/-- On an `n`-sheeted covering with `[Invertible (n : R)]`, `permutationLocalSystemAugmentation`
is a split epimorphism in `LocalCoefficientSystem R B`. -/
theorem isSplitEpi_permutationLocalSystemAugmentation (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ)
    [Invertible (n : R)] (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) :
    IsSplitEpi (hp.permutationLocalSystemAugmentation R) :=
  ⟨⟨hp.permutationLocalSystemSplitEpi R hfin n hn⟩⟩

/-- **Reduced permutation local system**: the kernel of `hp.permutationLocalSystemAugmentation R`
in `LocalCoefficientSystem R B`, consisting over each point of formal sums of sheets whose
coefficients sum to `0`. -/
abbrev reducedPermutationLocalSystem : LocalCoefficientSystem R B :=
  Limits.kernel (hp.permutationLocalSystemAugmentation R)

/-- Definitional equality identifying `reducedPermutationLocalSystem` with the kernel of
`permutationLocalSystemAugmentation`. -/
theorem reducedPermutationLocalSystem_def :
    hp.reducedPermutationLocalSystem R = Limits.kernel (hp.permutationLocalSystemAugmentation R) :=
  rfl

/-- **Maschke biproduct decomposition of the permutation local system**: on an `n`-sheeted covering
with `[Invertible (n : R)]`, `hp.permutationLocalSystem R` splits canonically as the direct sum
(biproduct) of the constant local system `R̲` and `hp.reducedPermutationLocalSystem R`. -/
def permutationLocalSystemSplittingIso (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ)
    [Invertible (n : R)] (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) :
    hp.permutationLocalSystem R ≅
      ((LocalCoefficientSystem.constantFunctor B).obj (ModuleCat.of R R)) ⊞
        hp.reducedPermutationLocalSystem R where
  hom := Limits.biprod.lift (hp.permutationLocalSystemAugmentation R)
    (Limits.kernel.lift (hp.permutationLocalSystemAugmentation R)
      (𝟙 _ - hp.permutationLocalSystemAugmentation R ≫
        hp.permutationLocalSystemNormalizedTransfer R hfin n)
      (by simp [hp.permutationLocalSystemNormalizedTransfer_comp_augmentation R hfin n hn]))
  inv := Limits.biprod.desc (hp.permutationLocalSystemNormalizedTransfer R hfin n)
    (Limits.kernel.ι (hp.permutationLocalSystemAugmentation R))
  hom_inv_id := by
    rw [Limits.biprod.lift_desc, Limits.kernel.lift_ι, add_sub_cancel]
  inv_hom_id := by
    have hs := hp.permutationLocalSystemNormalizedTransfer_comp_augmentation R hfin n hn
    apply Limits.biprod.hom_ext'
    · apply Limits.biprod.hom_ext
      · simp [hs]
      · simp only [Category.assoc, Limits.biprod.inl_desc_assoc, Limits.biprod.lift_snd,
          Category.id_comp, Limits.biprod.inl_snd]
        rw [← cancel_mono (Limits.kernel.ι (hp.permutationLocalSystemAugmentation R)),
          Category.assoc, Limits.kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
          ← Category.assoc, hs, Category.id_comp, sub_self, Limits.zero_comp]
    · apply Limits.biprod.hom_ext
      · simp
      · simp only [Category.assoc, Limits.biprod.inr_desc_assoc, Limits.biprod.lift_snd,
          Category.id_comp, Limits.biprod.inr_snd]
        rw [← cancel_mono (Limits.kernel.ι (hp.permutationLocalSystemAugmentation R)),
          Category.assoc, Limits.kernel.lift_ι, Preadditive.comp_sub, Category.comp_id,
          Limits.kernel.condition_assoc, Limits.zero_comp, sub_zero, Category.id_comp]

/-- The first biproduct projection after `permutationLocalSystemSplittingIso.hom` recovers the
augmentation morphism `hp.permutationLocalSystemAugmentation R`. -/
@[reassoc (attr := simp)]
theorem permutationLocalSystemSplittingIso_hom_fst (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ)
    [Invertible (n : R)] (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) :
    (hp.permutationLocalSystemSplittingIso R hfin n hn).hom ≫ Limits.biprod.fst =
      hp.permutationLocalSystemAugmentation R :=
  Limits.biprod.lift_fst _ _

/-- Composing the first biproduct inclusion with `permutationLocalSystemSplittingIso.inv` recovers
the normalized transfer morphism `hp.permutationLocalSystemNormalizedTransfer R hfin n`. -/
@[reassoc (attr := simp)]
theorem biprod_inl_permutationLocalSystemSplittingIso_inv (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (n : ℕ) [Invertible (n : R)] (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) :
    Limits.biprod.inl ≫ (hp.permutationLocalSystemSplittingIso R hfin n hn).inv =
      hp.permutationLocalSystemNormalizedTransfer R hfin n :=
  Limits.biprod.inl_desc _ _

/-- Composing the second biproduct inclusion with `permutationLocalSystemSplittingIso.inv` recovers
the kernel inclusion of `hp.permutationLocalSystemAugmentation R`. -/
@[reassoc (attr := simp)]
theorem biprod_inr_permutationLocalSystemSplittingIso_inv (hfin : ∀ b, Finite ↥(p ⁻¹' {b}))
    (n : ℕ) [Invertible (n : R)] (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) :
    Limits.biprod.inr ≫ (hp.permutationLocalSystemSplittingIso R hfin n hn).inv =
      Limits.kernel.ι (hp.permutationLocalSystemAugmentation R) :=
  Limits.biprod.inr_desc _ _

/-- Normalized transfer followed by augmentation induces the identity on direct singular
cohomology in every degree `q`. -/
@[reassoc (attr := simp)]
theorem cohomologyCoefficientMap_normalizedTransfer_augmentation
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) [Invertible (n : R)]
    (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) (q : ℕ) :
    LocalCoefficientSystem.cohomologyCoefficientMap
        (hp.permutationLocalSystemNormalizedTransfer R hfin n) q ≫
      LocalCoefficientSystem.cohomologyCoefficientMap
        (hp.permutationLocalSystemAugmentation R) q = 𝟙 _ := by
  rw [← LocalCoefficientSystem.cohomologyCoefficientMap_comp,
    hp.permutationLocalSystemNormalizedTransfer_comp_augmentation R hfin n hn,
    LocalCoefficientSystem.cohomologyCoefficientMap_id]

/-- Explicit `SplitMono` structure on the direct cohomology map induced by
`permutationLocalSystemNormalizedTransfer`, with retraction induced by
`permutationLocalSystemAugmentation`. -/
def cohomologyNormalizedTransferSplitMono (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ)
    [Invertible (n : R)] (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) (q : ℕ) :
    SplitMono (LocalCoefficientSystem.cohomologyCoefficientMap
      (hp.permutationLocalSystemNormalizedTransfer R hfin n) q) where
  retraction := LocalCoefficientSystem.cohomologyCoefficientMap
    (hp.permutationLocalSystemAugmentation R) q
  id := hp.cohomologyCoefficientMap_normalizedTransfer_augmentation R hfin n hn q

/-- In every degree `q`, `permutationLocalSystemNormalizedTransfer` induces a split monomorphism
on direct singular cohomology `H^q(B; R̲) ⟶ H^q(B; hp.permutationLocalSystem R)`. -/
theorem isSplitMono_cohomologyCoefficientMap_normalizedTransfer
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) [Invertible (n : R)]
    (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) (q : ℕ) :
    IsSplitMono (LocalCoefficientSystem.cohomologyCoefficientMap
      (hp.permutationLocalSystemNormalizedTransfer R hfin n) q) :=
  ⟨⟨hp.cohomologyNormalizedTransferSplitMono R hfin n hn q⟩⟩

/-- Normalized transfer followed by augmentation induces the identity on twisted singular homology
in every degree `q`. -/
@[reassoc (attr := simp)]
theorem twistedHomologyCoefficientMap_normalizedTransfer_augmentation
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) [Invertible (n : R)]
    (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) (q : ℕ) :
    LocalCoefficientSystem.twistedHomologyCoefficientMap
        (hp.permutationLocalSystemNormalizedTransfer R hfin n) q ≫
      LocalCoefficientSystem.twistedHomologyCoefficientMap
        (hp.permutationLocalSystemAugmentation R) q = 𝟙 _ := by
  rw [← LocalCoefficientSystem.twistedHomologyCoefficientMap_comp,
    hp.permutationLocalSystemNormalizedTransfer_comp_augmentation R hfin n hn,
    LocalCoefficientSystem.twistedHomologyCoefficientMap_id]

/-- Explicit `SplitEpi` structure on the twisted homology map induced by
`permutationLocalSystemAugmentation`, with section induced by
`permutationLocalSystemNormalizedTransfer`. -/
def twistedHomologyAugmentationSplitEpi (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ)
    [Invertible (n : R)] (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) (q : ℕ) :
    SplitEpi (LocalCoefficientSystem.twistedHomologyCoefficientMap
      (hp.permutationLocalSystemAugmentation R) q) where
  section_ := LocalCoefficientSystem.twistedHomologyCoefficientMap
    (hp.permutationLocalSystemNormalizedTransfer R hfin n) q
  id := hp.twistedHomologyCoefficientMap_normalizedTransfer_augmentation R hfin n hn q

/-- In every degree `q`, `permutationLocalSystemAugmentation` induces a split epimorphism on
twisted singular homology `H_q(B; hp.permutationLocalSystem R) ⟶ H_q(B; R̲)`. -/
theorem isSplitEpi_twistedHomologyCoefficientMap_augmentation
    (hfin : ∀ b, Finite ↥(p ⁻¹' {b})) (n : ℕ) [Invertible (n : R)]
    (hn : ∀ b : B, Nat.card ↥(p ⁻¹' {b}) = n) (q : ℕ) :
    IsSplitEpi (LocalCoefficientSystem.twistedHomologyCoefficientMap
      (hp.permutationLocalSystemAugmentation R) q) :=
  ⟨⟨hp.twistedHomologyAugmentationSplitEpi R hfin n hn q⟩⟩

end TransferSplitting

end IsCoveringMap
