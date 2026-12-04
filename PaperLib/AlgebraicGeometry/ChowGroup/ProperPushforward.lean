module

public import PaperLib.AlgebraicGeometry.AlgebraicCycle.FinitePushforward
public import PaperLib.AlgebraicGeometry.ChowGroup.Cycles
public import PaperLib.AlgebraicGeometry.ChowGroup.RationalEquivalence
public import PaperLib.AlgebraicGeometry.Chow.HigherChow.Excision
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine

import PaperLib.AlgebraicGeometry.ChowGroup.ProperDivisorPushforward
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Proper Pushforward on Chow Groups and Proper Zero-Cycle Degree

General proper pushforward of rational equivalence and Chow groups `CH_n(X)` and `CH_n(X)_ℚ`,
together with the general zero-cycle degree homomorphism on proper schemes over a field
(Fulton, *Intersection Theory*, §1.4; Stacks Project, Tag `02R3`).

## Main declarations

- `AlgebraicGeometry.Chow.specOverSpec_self_eq_id`, `isOver_structureMorphism`,
  `cyclesMap_mem_ratEquiv_of_isProper`, `properPushforward`, `rationalProperPushforward`.
- `AlgebraicGeometry.Chow.isProper_specOverSpec_self`,
  `cyclesDegree_eq_zero_of_mem_ratEquiv_of_isProper`, `chowDegree`, `rationalChowDegree`.
- `AlgebraicGeometry.Chow.properPushforward_projectiveLine_fundamentalClass`,
  `chowDegree_projectiveLine_infinity`, `chowDegree_spec_field_extension`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

universe u

/-! ### 1. General Proper Pushforward on `CH_n` and `CH_n(X)_ℚ` -/

namespace AlgebraicGeometry.Chow

open PaperLib.AlgebraicGeometry.HigherChow

/-- The canonical structure morphism `Spec k ↘ Spec k` is the identity morphism. -/
theorem specOverSpec_self_eq_id (k : Type u) [Field k] :
    (Spec (.of k) ↘ Spec (.of k)) = 𝟙 (Spec (.of k)) := by
  change Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k))
  rw [show CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) from by ext; rfl, Spec.map_id]

/-- Every structure morphism `X ↘ Spec k` is a morphism over `Spec k`. -/
theorem isOver_structureMorphism (k : Type u) [Field k] (X : Scheme.{u})
    [Scheme.Over X (Spec (.of k))] : Scheme.Hom.IsOver (X ↘ Spec (.of k)) (Spec (.of k)) :=
  ⟨by rw [specOverSpec_self_eq_id, Category.comp_id]⟩

private lemma finsum_subtype_eq_of_zero_off {ι : Type*} {p : ι → Prop}
    {g : {m : ι // p m} → ℤ} {f : ι → ℤ} (hfin : (Function.support f).Finite)
    (heq : ∀ m, g m = f m.1) (hoff : ∀ m, ¬ p m → f m = 0) :
    (∑ᶠ m : {m : ι // p m}, g m) = ∑ᶠ m : ι, f m := by
  classical
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset.subtype p) (fun m hm ↦ by
      rw [Finset.mem_coe, Finset.mem_subtype, Set.Finite.mem_toFinset]
      rwa [Function.mem_support, heq] at hm),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (fun _ hm ↦ hfin.mem_toFinset.mpr hm)]
  exact Finset.sum_bij (fun m _ ↦ m.1) (fun _ hm ↦ Finset.mem_subtype.mp hm)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun m hm ↦ ⟨⟨m, by by_contra hnot; exact (hfin.mem_toFinset.mp hm) (hoff m hnot)⟩,
      Finset.mem_subtype.mpr hm, rfl⟩) fun m _ ↦ heq m

private lemma rationalChowGroup_ext {X : Scheme.{u}} [IsLocallyNoetherian X] {n : ℤ}
    {V : Type*} [AddCommGroup V] [Module ℚ V] {f g : rationalChowGroup X n →ₗ[ℚ] V}
    (h : ∀ (q : ℚ) (α : cyclesOfDimension X n),
      f (q ⊗ₜ[ℤ] cycleClass α) = g (q ⊗ₜ[ℤ] cycleClass α)) : f = g :=
  rationalHom_ext <| LinearMap.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul q α => simp only [LinearMap.comp_apply, rationalCycleClass_tmul]; exact h q α
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]

section ProperPushforward

variable (k : Type u) [Field k] {X Y Z : Scheme.{u}}
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [Scheme.Over Z (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [LocallyOfFiniteType (Z ↘ Spec (.of k))]

/-- **Proper pushforward preserves rational equivalence (Fulton §1.4 / Stacks 02R3).**
For any proper morphism `f : X ⟶ Y` of schemes locally of finite type over `Spec k`, cycle
pushforward `cyclesMap k f` sends `RatEquiv X n` into `RatEquiv Y n`. -/
theorem cyclesMap_mem_ratEquiv_of_isProper (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsProper f] {n : ℤ} {α : cyclesOfDimension X n} (hα : α ∈ RatEquiv X n) :
    cyclesMap k f α ∈ RatEquiv Y n := by
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  let ξ (j : F.ι) : Y := f (F.i j (genericPoint (F.W j)))
  let Z_cl (j : F.ι) : Closeds Y := ⟨closure {ξ j}, isClosed_closure⟩
  let V (j : F.ι) : Scheme.{u} := (Scheme.IdealSheafData.vanishingIdeal (Z_cl j)).subscheme
  let i' (j : F.ι) : V j ⟶ Y := (Scheme.IdealSheafData.vanishingIdeal (Z_cl j)).subschemeι
  have _ (j : F.ι) : IsLocallyNoetherian (V j) := LocallyOfFiniteType.isLocallyNoetherian (i' j)
  let _ (j : F.ι) : Scheme.Over (F.W j) (Spec (.of k)) := ⟨F.i j ≫ (X ↘ Spec (.of k))⟩
  have _ (j : F.ι) : Scheme.Hom.IsOver (F.i j) (Spec (.of k)) := ⟨rfl⟩
  have _ (j : F.ι) : LocallyOfFiniteType ((F.W j) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (F.i j ≫ (X ↘ Spec (.of k))))
  let _ (j : F.ι) : Scheme.Over (V j) (Spec (.of k)) := ⟨i' j ≫ (Y ↘ Spec (.of k))⟩
  have _ (j : F.ι) : Scheme.Hom.IsOver (i' j) (Spec (.of k)) := ⟨rfl⟩
  have _ (j : F.ι) : LocallyOfFiniteType ((V j) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i' j ≫ (Y ↘ Spec (.of k))))
  have hrange_eq (j : F.ι) : Set.range (F.i j ≫ f) = closure {ξ j} := subset_antisymm
    (fun _ ⟨w, hw⟩ ↦ hw ▸ ((genericPoint_specializes w).map (F.i j ≫ f).continuous).mem_closed
      isClosed_closure (subset_closure rfl))
    ((F.i j ≫ f).isClosedMap.isClosed_range.closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr ⟨genericPoint (F.W j), rfl⟩))
  have hker (j : F.ι) : (i' j).ker ≤ (F.i j ≫ f).ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.vanishingIdeal_le_ker_of_range_subset (F.i j ≫ f)
      (hrange_eq j ▸ Set.Subset.rfl)
  let g (j : F.ι) : F.W j ⟶ V j := IsClosedImmersion.lift (i' j) (F.i j ≫ f) (hker j)
  have hg_fac (j : F.ι) : g j ≫ i' j = F.i j ≫ f := IsClosedImmersion.lift_fac _ _ _
  have _ (j : F.ι) : Scheme.Hom.IsOver (g j) (Spec (.of k)) := ⟨by
    change g j ≫ (i' j ≫ (Y ↘ Spec (.of k))) = F.i j ≫ (X ↘ Spec (.of k))
    rw [← Category.assoc, hg_fac, Category.assoc, comp_over]⟩
  have _ (j : F.ι) : IsProper (g j) :=
    have : IsProper (g j ≫ i' j) := by rw [hg_fac]; infer_instance
    IsProper.of_comp (g j) (i' j)
  have _ (j : F.ι) : Surjective (g j) := ⟨fun v ↦ by
    have hv : i' j v ∈ Set.range (F.i j ≫ f) := by
      rw [hrange_eq]; have hmem : i' j v ∈ Set.range (i' j) := ⟨v, rfl⟩
      rwa [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
    obtain ⟨w, hw⟩ := hv
    exact ⟨w, (i' j).isClosedEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hg_fac, hw])⟩⟩
  let ι' := {j : F.ι // topologicalKrullDim (V j) = topologicalKrullDim (F.W j)}
  have hV_gen (j : ι') : genericPoint (V j.1) ∈ pointsOfDimension (V j.1) (n + 1) := by
    have hht : Order.height (genericPoint (V j.1)) = Order.height (genericPoint (F.W j.1)) := by
      have hV := coheight_add_height_eq_topologicalKrullDim k (genericPoint (V j.1))
      have hW := coheight_add_height_eq_topologicalKrullDim k (genericPoint (F.W j.1))
      simp only [Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint,
        WithBot.coe_zero, zero_add] at hV hW
      exact WithBot.coe_injective ((hV.trans j.2).trans hW.symm)
    have hmem := F.genericPoint_mem j.1
    rwa [mem_pointsOfDimension, ← hht, ← mem_pointsOfDimension] at hmem
  have hlocFin : LocallyFinite fun j : F.ι ↦ Set.range (i' j) := by
    have heq : (fun j ↦ Set.range (i' j)) = fun j ↦ f '' Set.range (F.i j) := funext fun j ↦ by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal, Closeds.coe_mk, ← hrange_eq]; ext; simp
    rw [heq]; exact Scheme.Hom.locallyFinite_image_of_isProper f F.locallyFinite
  let F' : RatEquivFamily Y n :=
    { ι := ι', W j := V j.1, i j := i' j.1, genericPoint_mem := hV_gen
      r j := (g j.1).functionFieldNorm (F.r j.1)
      locallyFinite := hlocFin.comp_injective Subtype.val_injective }
  refine mem_ratEquiv_iff.mpr ⟨F', ?_⟩
  have hmap_congr : ∀ {j : F.ι} (h₁ h₂ : F.W j ⟶ Y) [QuasiCompact h₁] [QuasiCompact h₂], h₁ = h₂ →
      AlgebraicCycle.map h₁ height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (F.r j)) =
      AlgebraicCycle.map h₂ height height (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (F.r j)) :=
    by rintro _ h _ _ _ rfl; rfl
  have hcomp_eq (j : F.ι) : AlgebraicCycle.map f height height (F.component j) =
      AlgebraicCycle.map (i' j) height height (AlgebraicCycle.map (g j) height height
        (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (F.r j))) := by
    rw [RatEquivFamily.component_def, ← AlgebraicCycle.map_height_comp k (F.i j) f,
      hmap_congr _ _ (hg_fac j).symm, AlgebraicCycle.map_height_comp k (g j) (i' j)]
  rw [coe_cyclesMap, ← hF, show F.cycle = Function.locallyFinsupp.locallyFiniteSum F.component
    F.locallyFinite_support_component from by ext; simp,
    AlgebraicCycle.map_locallyFiniteSum f height height F.component
      F.locallyFinite_support_component]
  ext y; rw [RatEquivFamily.cycle_apply, Function.locallyFinsupp.locallyFiniteSum_apply]
  refine finsum_subtype_eq_of_zero_off
    ((AlgebraicCycle.locallyFinite_support_map f height height
      F.component F.locallyFinite_support_component).point_finite y) (fun j ↦ ?_) (fun j hne ↦ ?_)
  · have heq_j : F'.component j = AlgebraicCycle.map f height height (F.component j.1) := by
      rw [hcomp_eq j.1, RatEquivFamily.component_def,
        Scheme.Hom.map_height_div_eq_div_functionFieldNorm_of_isProper k (g j.1) j.2 (F.r j.1)]
    exact congr($heq_j y)
  · have hlt := lt_of_le_of_ne (Scheme.Hom.topologicalKrullDim_le_of_isDominant k (g j)) hne
    have h0 : AlgebraicCycle.map f height height (F.component j) = 0 := by
      rw [hcomp_eq j,
        Scheme.Hom.map_height_div_eq_zero_of_isProper_of_dim_lt k (g j) hlt (F.r j)]
      ext; simp [AlgebraicCycle.map]
    exact congr($h0 y)

/-- The `ℤ`-linear proper pushforward `f_* : CH_n(X) →ₗ[ℤ] CH_n(Y)` induced by a proper morphism
`f : X ⟶ Y` of schemes locally of finite type over `Spec k`. -/
noncomputable def properPushforward (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsProper f] {n : ℤ} : ChowGroup X n →ₗ[ℤ] ChowGroup Y n :=
  liftLinear ((cycleClassLinear Y n).comp (cyclesMapLinear k f)) fun _ hα ↦ by
    simp [cyclesMap_mem_ratEquiv_of_isProper k f hα]

/-- Unfolding lemma for `properPushforward`. -/
theorem properPushforward_def (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsProper f] {n : ℤ} : properPushforward k f (n := n) =
      liftLinear ((cycleClassLinear Y n).comp (cyclesMapLinear k f))
        (fun _ hα ↦ by simp [cyclesMap_mem_ratEquiv_of_isProper k f hα]) := by rfl

/-- Proper pushforward sends `[α]` to `[f_* α]`. -/
@[simp, grind =] theorem properPushforward_cycleClass (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [IsProper f] {n : ℤ} (α : cyclesOfDimension X n) :
    properPushforward k f (cycleClass α) = cycleClass (cyclesMap k f α) := by
  simp [properPushforward_def]

/-- Proper pushforward along the identity morphism is the identity linear map on `CH_n(X)`. -/
@[simp] theorem properPushforward_id {n : ℤ} :
    properPushforward k (X := X) (n := n) (𝟙 X) = LinearMap.id :=
  linearHom_ext (by ext α; simp)

/-- Covariant functoriality `(g ∘ f)_* = g_* ∘ f_*` of proper pushforward on `CH_n`. -/
theorem properPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Scheme.Hom.IsOver f (Spec (.of k))]
    [Scheme.Hom.IsOver g (Spec (.of k))] [IsProper f] [IsProper g] {n : ℤ} :
    properPushforward k (f ≫ g) (n := n) = (properPushforward k g).comp (properPushforward k f) :=
  linearHom_ext (by ext α; simp [cyclesMap_comp])

/-- Proper pushforward along a closed immersion agrees with `pushforwardLinear`. -/
theorem properPushforward_eq_pushforward (i : X ⟶ Y) [Scheme.Hom.IsOver i (Spec (.of k))]
    [IsClosedImmersion i] {n : ℤ} : properPushforward k i (n := n) = pushforwardLinear i n :=
  linearHom_ext (by ext α; simp [cyclesMap_eq_cyclesPushforward])

/-- Proper pushforward along a finite morphism agrees with `ChowGroup.finitePushforward`. -/
theorem properPushforward_eq_finitePushforward (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsFinite f] {n : ℤ} :
    properPushforward k f (n := n) = (ChowGroup.finitePushforward k f (n := n)).toIntLinearMap :=
  linearHom_ext (by ext α; simp)

/-- The `ℚ`-linear proper pushforward `f_* : CH_n(X)_ℚ →ₗ[ℚ] CH_n(Y)_ℚ` obtained by base change
along `ℤ → ℚ`. -/
noncomputable def rationalProperPushforward (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [IsProper f] {n : ℤ} :
    rationalChowGroup X n →ₗ[ℚ] rationalChowGroup Y n :=
  (properPushforward k f (n := n)).baseChange ℚ

/-- Unfolding lemma for `rationalProperPushforward`. -/
theorem rationalProperPushforward_def (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [IsProper f] {n : ℤ} :
    rationalProperPushforward k f (n := n) = (properPushforward k f (n := n)).baseChange ℚ := by rfl

/-- Evaluation of `rationalProperPushforward` on pure tensors `q ⊗ₜ[ℤ] c`. -/
@[simp, grind =] theorem rationalProperPushforward_tmul (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [IsProper f] {n : ℤ} (q : ℚ) (c : ChowGroup X n) :
    rationalProperPushforward k f (q ⊗ₜ[ℤ] c) = q ⊗ₜ[ℤ] properPushforward k f c :=
  LinearMap.baseChange_tmul (properPushforward k f) q c

/-- Rational proper pushforward along the identity morphism is the identity on `CH_n(X)_ℚ`. -/
@[simp] theorem rationalProperPushforward_id {n : ℤ} :
    rationalProperPushforward k (X := X) (n := n) (𝟙 X) = LinearMap.id :=
  rationalChowGroup_ext fun _ _ ↦ by simp; rfl

/-- Covariant functoriality of rational proper pushforward on `CH_n(X)_ℚ`. -/
theorem rationalProperPushforward_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [Scheme.Hom.IsOver f (Spec (.of k))] [Scheme.Hom.IsOver g (Spec (.of k))]
    [IsProper f] [IsProper g] {n : ℤ} :
    rationalProperPushforward k (f ≫ g) (n := n) =
      (rationalProperPushforward k g).comp (rationalProperPushforward k f) :=
  rationalChowGroup_ext fun q α ↦ by
    change rationalProperPushforward k (f ≫ g) (q ⊗ₜ[ℤ] cycleClass α) =
      rationalProperPushforward k g (rationalProperPushforward k f (q ⊗ₜ[ℤ] cycleClass α))
    simp [properPushforward_comp]; rfl

/-- Rational proper pushforward along a closed immersion agrees with `rationalPushforward`. -/
theorem rationalProperPushforward_eq_rationalPushforward (i : X ⟶ Y)
    [Scheme.Hom.IsOver i (Spec (.of k))] [IsClosedImmersion i] {n : ℤ} :
    rationalProperPushforward k i (n := n) = rationalPushforward i n := by
  rw [rationalProperPushforward_def, properPushforward_eq_pushforward, rationalPushforward_def]
  congr 1; ext a; exact pushforwardLinear_apply i n a

end ProperPushforward

/-! ### 2. General Proper Zero-Cycle Degree and Degree Compatibility -/

section ProperDegree

variable (k : Type u) [Field k]

/-- The canonical structure morphism `Spec k ↘ Spec k` is proper. -/
theorem isProper_specOverSpec_self : IsProper (Spec (.of k) ↘ Spec (.of k)) := by
  rw [specOverSpec_self_eq_id]; infer_instance

private lemma cyclesDegree_spec_eq_equivIntOfUnique (β : cyclesOfDimension (Spec (.of k)) 0) :
    cyclesDegree k (Spec (.of k)) β = ChowGroup.equivIntOfUnique (Spec (.of k)) (cycleClass β) := by
  rw [cyclesDegree_apply, ChowGroup.equivIntOfUnique_cycleClass,
    finsum_eq_single (a := (default : Spec (.of k))) (f := fun x ↦ _)
      (fun x hx ↦ absurd (Unique.eq_default x) hx),
    specOverSpec_self_eq_id, Scheme.Hom.residueDegree_id, one_smul]

/-- On any proper scheme `X` over `Spec k`, every zero-cycle rationally equivalent to zero has
degree zero. -/
theorem cyclesDegree_eq_zero_of_mem_ratEquiv_of_isProper (X : Scheme.{u})
    [IsLocallyNoetherian X] [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [CompactSpace X] {α : cyclesOfDimension X 0} (hα : α ∈ RatEquiv X 0) :
    cyclesDegree k X α = 0 := by
  have := isOver_structureMorphism k X
  rw [← cyclesDegree_cyclesMap k (X ↘ Spec (.of k)) α, cyclesDegree_spec_eq_equivIntOfUnique,
    cycleClass_eq_zero_iff.mpr (cyclesMap_mem_ratEquiv_of_isProper k (X ↘ Spec (.of k)) hα),
    map_zero]

/-- The integral zero-cycle degree map `deg_k : CH_0(X) →ₗ[ℤ] ℤ` on any proper scheme `X` over
`Spec k`, defined as proper pushforward to `Spec k` followed by `CH_0(Spec k) ≃ ℤ`. -/
noncomputable def chowDegree (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] : ChowGroup X 0 →ₗ[ℤ] ℤ :=
  have := isOver_structureMorphism k X
  (ChowGroup.equivIntOfUnique (Spec (.of k))).toAddMonoidHom.toIntLinearMap.comp
    (properPushforward k (X ↘ Spec (.of k)))

/-- Unfolding lemma for `chowDegree`. -/
theorem chowDegree_def (X : Scheme.{u}) [IsLocallyNoetherian X] [Scheme.Over X (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] :
    chowDegree k X = have := isOver_structureMorphism k X
      (ChowGroup.equivIntOfUnique (Spec (.of k))).toAddMonoidHom.toIntLinearMap.comp
        (properPushforward k (X ↘ Spec (.of k))) := by rfl

/-- Evaluating `chowDegree` on the class of a zero-cycle recovers `cyclesDegree k X α`. -/
@[simp, grind =] theorem chowDegree_cycleClass (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [CompactSpace X]
    (α : cyclesOfDimension X 0) : chowDegree k X (cycleClass α) = cyclesDegree k X α := by
  have := isOver_structureMorphism k X
  rw [chowDegree_def, LinearMap.comp_apply, properPushforward_cycleClass]
  exact (cyclesDegree_spec_eq_equivIntOfUnique k _).symm.trans (cyclesDegree_cyclesMap k _ α)

/-- **Degree compatibility of proper pushforward:** for any proper morphism `f : X ⟶ Y` between
proper schemes over `Spec k`, `deg_k(f_* α) = deg_k(α)` for all `α ∈ CH_0(X)`. -/
@[simp] theorem chowDegree_properPushforward {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [IsProper f] (α : ChowGroup X 0) :
    chowDegree k Y (properPushforward k f α) = chowDegree k X α := by
  have := isOver_structureMorphism k X; have := isOver_structureMorphism k Y
  obtain ⟨β, rfl⟩ := cycleClass_surjective α
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of k))
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of k))
  rw [properPushforward_cycleClass, chowDegree_cycleClass, chowDegree_cycleClass,
    cyclesDegree_cyclesMap]

/-- On a proper integral curve satisfying the hypotheses of `ChowGroup.curveDegree`, `chowDegree`
agrees with `ChowGroup.curveDegree`. -/
theorem chowDegree_eq_curveDegree (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    [IsIntegral X] [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    (hdim : topologicalKrullDim X = 1) (α : ChowGroup X 0) :
    chowDegree k X α = ChowGroup.curveDegree k X hdim α := by
  obtain ⟨β, rfl⟩ := cycleClass_surjective α
  rw [chowDegree_cycleClass, ChowGroup.curveDegree_cycleClass]

/-- On `Spec k`, `chowDegree` is the canonical identification `CH_0(Spec k) ≃ ℤ`. -/
@[simp] theorem chowDegree_spec_field [IsProper (Spec (.of k) ↘ Spec (.of k))]
    (α : ChowGroup (Spec (.of k)) 0) :
    chowDegree k (Spec (.of k)) α = ChowGroup.equivIntOfUnique (Spec (.of k)) α := by
  obtain ⟨β, rfl⟩ := cycleClass_surjective α
  rw [chowDegree_cycleClass, cyclesDegree_spec_eq_equivIntOfUnique]

/-- The rationalized zero-cycle degree functional `deg_k : CH_0(X)_ℚ →ₗ[ℚ] ℚ` on any proper scheme
`X` over `Spec k`. -/
noncomputable def rationalChowDegree (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] :
    rationalChowGroup X 0 →ₗ[ℚ] ℚ :=
  have := isOver_structureMorphism k X
  (rationalChowGroupEquivRatOfUnique (Spec (.of k))).toLinearMap.comp
    (rationalProperPushforward k (X ↘ Spec (.of k)))

/-- Unfolding lemma for `rationalChowDegree`. -/
theorem rationalChowDegree_def (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] :
    rationalChowDegree k X = have := isOver_structureMorphism k X
      (rationalChowGroupEquivRatOfUnique (Spec (.of k))).toLinearMap.comp
        (rationalProperPushforward k (X ↘ Spec (.of k))) := by rfl

/-- Evaluation of `rationalChowDegree` on pure tensors `q ⊗ₜ[ℤ] α`. -/
@[simp, grind =] theorem rationalChowDegree_tmul (X : Scheme.{u}) [IsLocallyNoetherian X]
    [Scheme.Over X (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (q : ℚ) (α : ChowGroup X 0) :
    rationalChowDegree k X (q ⊗ₜ[ℤ] α) = q * (chowDegree k X α : ℚ) := by
  have := isOver_structureMorphism k X; obtain ⟨β, rfl⟩ := cycleClass_surjective α
  change rationalChowGroupEquivRatOfUnique (Spec (.of k))
    (rationalProperPushforward k (X ↘ Spec (.of k)) (q ⊗ₜ[ℤ] cycleClass β)) = _
  rw [rationalProperPushforward_tmul, properPushforward_cycleClass,
    rationalChowGroupEquivRatOfUnique_tmul, chowDegree_def, LinearMap.comp_apply,
    properPushforward_cycleClass]
  exact congrArg (fun z : ℤ ↦ q * (z : ℚ)) (ChowGroup.equivIntOfUnique_cycleClass _ _).symm

/-- Degree compatibility of rational proper pushforward on `CH_0(X)_ℚ`. -/
@[simp] theorem rationalChowDegree_rationalProperPushforward {X Y : Scheme.{u}}
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [IsProper f] (α : rationalChowGroup X 0) :
    rationalChowDegree k Y (rationalProperPushforward k f α) = rationalChowDegree k X α :=
  LinearMap.congr_fun
    (f := (rationalChowDegree k Y).comp (rationalProperPushforward k f))
    (g := rationalChowDegree k X)
    (rationalChowGroup_ext fun q β ↦ by
      change rationalChowDegree k Y (rationalProperPushforward k f (q ⊗ₜ[ℤ] cycleClass β)) =
        rationalChowDegree k X (q ⊗ₜ[ℤ] cycleClass β)
      rw [rationalProperPushforward_tmul, rationalChowDegree_tmul, rationalChowDegree_tmul,
        chowDegree_properPushforward]) α

/-- On `Spec k`, `rationalChowDegree` is `rationalChowGroupEquivRatOfUnique (Spec k)`. -/
@[simp] theorem rationalChowDegree_spec_field [IsProper (Spec (.of k) ↘ Spec (.of k))]
    (α : rationalChowGroup (Spec (.of k)) 0) :
    rationalChowDegree k (Spec (.of k)) α = rationalChowGroupEquivRatOfUnique (Spec (.of k)) α :=
  LinearMap.congr_fun (rationalChowGroup_ext fun q β ↦ by
    rw [rationalChowDegree_tmul, chowDegree_spec_field, ChowGroup.equivIntOfUnique_cycleClass,
      LinearEquiv.coe_coe, rationalChowGroupEquivRatOfUnique_tmul]) α

end ProperDegree

/-! ### 3. Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- **Non-finite proper witness on `ℙ¹_k ⟶ Spec k`.** The structure morphism `π : ℙ¹_k ⟶ Spec k`
is proper of relative dimension `1` and is NOT finite; the fundamental class `[ℙ¹_k] ∈ CH_1(ℙ¹_k)`
is nonzero, while `π_*([ℙ¹_k]) = 0` in `CH_1(Spec k)`. -/
theorem properPushforward_projectiveLine_fundamentalClass (k : Type u) [Field k] :
    let π : projectiveLine k ⟶ Spec (.of k) := projectiveLine k ↘ Spec (.of k)
    have : Scheme.Hom.IsOver π (Spec (.of k)) := isOver_structureMorphism k (projectiveLine k)
    have hdim : ∀ x : projectiveLine k, Order.coheight x = 0 →
        x ∈ pointsOfDimension (projectiveLine k) (1 : ℕ) := fun x hx ↦ by
      rw [TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint.mp
        (Order.coheight_eq_zero.mp hx), ← AlgebraicCycle.primeCycle_mem_cyclesOfDimension_iff]
      exact primeCycle_genericPoint_mem_cyclesOfDimension k (n := 1)
        (by exact_mod_cast Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine k) k)
    ¬ IsFinite π ∧ fundamentalClass (projectiveLine k) hdim ≠ 0 ∧
    properPushforward k π (fundamentalClass (projectiveLine k) hdim) = 0 := by
  intro π _ hdim
  have hdim1 : topologicalKrullDim (projectiveLine k) = (1 : ℕ) := by
    exact_mod_cast Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine k) k
  refine ⟨fun hfin ↦ ?_, fun h0 ↦ ?_, ?_⟩
  · have : IsFinite π := hfin
    have hht := height_apply_eq_height_of_residueDegree_ne_zero k π
      ((π.residueDegree_ne_zero_iff (genericPoint _)).mpr (π.finite_residueField _))
    have h0 : Order.height (π (genericPoint (projectiveLine k))) = 0 :=
      Order.height_eq_zero.mpr fun _ _ ↦ le_of_eq (Subsingleton.elim _ _)
    have h1 : Order.height (genericPoint (projectiveLine k)) = 1 := by
      have h := coheight_add_height_eq_topologicalKrullDim k (genericPoint (projectiveLine k))
      simp only [Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint,
        WithBot.coe_zero, zero_add, hdim1] at h; exact WithBot.coe_injective h
    rw [h0, h1] at hht; exact zero_ne_one hht
  · exact (zero_ne_one (α := ℤ)) <| by
      simpa [h0] using chowGroupTopEquivInt_fundamentalClass_of_isIntegral k hdim1 hdim
  · have : Subsingleton (ChowGroup (Spec (.of k)) (1 : ℕ)) :=
      ChowGroup.subsingleton_of_pointsOfDimension_eq_empty (Set.eq_empty_iff_forall_notMem.mpr
        fun p hp ↦ by
          obtain ⟨m, hm1, hm2⟩ := mem_pointsOfDimension.mp hp
          rw [Order.height_eq_zero.mpr fun _ _ ↦ le_of_eq (Subsingleton.elim _ _)] at hm1
          have hm0 : (0 : ℤ) = m := by exact_mod_cast hm1
          exact zero_ne_one (hm0.trans hm2))
    exact Subsingleton.elim _ _

/-- **Zero-cycle degree witness on `ℙ¹_k`.** Pushing forward the fundamental class of `Spec k`
along the infinity section `∞ : Spec k ↪ ℙ¹_k` yields a zero-cycle class of degree `1`,
witnessing surjectivity of `chowDegree k (projectiveLine k)` and nontriviality of `CH_0(ℙ¹_k)`. -/
theorem chowDegree_projectiveLine_infinity (k : Type u) [Field k] :
    let i : Spec (.of k) ⟶ projectiveLine k := projectiveLine.infinitySection k
    have : Scheme.Hom.IsOver i (Spec (.of k)) :=
      ⟨(projectiveLine.infinitySection_over k).trans (specOverSpec_self_eq_id k).symm⟩
    have hdim0 : ∀ x : Spec (.of k), Order.coheight x = 0 →
        x ∈ pointsOfDimension (Spec (.of k)) 0 := fun x ↦ mem_pointsOfDimension_zero_of_unique x
    chowDegree k (projectiveLine k)
      (properPushforward k i (fundamentalClass (Spec (.of k)) hdim0)) = 1 ∧
    Function.Surjective (chowDegree k (projectiveLine k)) ∧
    Nontrivial (ChowGroup (projectiveLine k) 0) := by
  intro i _ hdim0; have := isProper_specOverSpec_self k
  have hdeg1 : chowDegree k (projectiveLine k)
      (properPushforward k i (fundamentalClass (Spec (.of k)) hdim0)) = 1 := by
    rw [chowDegree_properPushforward k i, chowDegree_spec_field,
      fundamentalClass_eq_primeCycle_of_isIntegral, ChowGroup.equivIntOfUnique_cycleClass]
    simp [Unique.eq_default (genericPoint (Spec (.of k)))]
  refine ⟨hdeg1, fun m ↦ ⟨m • properPushforward k i (fundamentalClass (Spec (.of k)) hdim0), by
      simp [hdeg1]⟩,
    ⟨⟨properPushforward k i (fundamentalClass (Spec (.of k)) hdim0), 0, fun h0 ↦ by
      rw [h0, map_zero] at hdeg1; exact zero_ne_one hdeg1⟩⟩⟩

/-- **Finite field extension witness for proper pushforward and degree.** For any finite field
extension `L / k`, the morphism `π_L : Spec L ⟶ Spec k` is proper, `properPushforward k π_L`
agrees with `ChowGroup.finitePushforward k π_L`, and both multiply zero-cycle degrees by
`[L : k] > 0`. -/
theorem chowDegree_spec_field_extension (k L : Type u) [Field k] [Field L]
    [Algebra k L] [FiniteDimensional k L] :
    let π_L : Spec (.of L) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k L))
    have : IsProper (Spec (.of k) ↘ Spec (.of k)) := isProper_specOverSpec_self k
    0 < Module.finrank k L ∧
    properPushforward k π_L (n := 0) =
      (ChowGroup.finitePushforward k π_L (n := 0)).toIntLinearMap ∧
    ∀ m : ℤ,
      chowDegree k (Spec (.of k))
        (properPushforward k π_L ((ChowGroup.equivIntOfUnique (Spec (.of L))).symm m)) =
      (Module.finrank k L : ℤ) * m := by
  intro π_L _
  have huniq : ∀ {α : Type u} (u₁ u₂ : Unique α), u₁ = u₂ := by
    rintro α ⟨⟨d₁⟩, h₁⟩ ⟨⟨d₂⟩, h₂⟩; congr; exact (h₁ d₂).symm
  have hw := ChowGroup.equivIntOfUnique_finitePushforward_spec k L
  refine ⟨hw.1, properPushforward_eq_finitePushforward k π_L, fun m ↦ ?_⟩
  rw [chowDegree_spec_field, properPushforward_eq_finitePushforward, ← hw.2.2.2 m]
  change ChowGroup.equivIntOfUnique (Spec (.of k))
    (ChowGroup.finitePushforward k π_L ((ChowGroup.equivIntOfUnique (Spec (.of L))).symm m)) = _
  exact congr (congrArg (fun e : ChowGroup (Spec (.of k)) 0 ≃+ ℤ ↦ (e : _ → _))
      (congrArg (@ChowGroup.equivIntOfUnique (Spec (.of k)) _) (huniq _ _)))
    (congrArg (fun e : ChowGroup (Spec (.of L)) 0 ≃+ ℤ ↦
        ChowGroup.finitePushforward k π_L (e.symm m))
      (congrArg (@ChowGroup.equivIntOfUnique (Spec (.of L)) _) (huniq _ _)))

end Witnesses

end AlgebraicGeometry.Chow
