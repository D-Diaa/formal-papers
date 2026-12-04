module

public import PaperLib.GroupTheory.Amenable.FixedPoint
public import PaperLib.GroupTheory.Amenable.UEB
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Algebra.Group.Perm

import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Compact-Space Fixed-Point Characterization of Extreme Amenability

This module formalizes the dynamical fixed-point characterization of extreme amenability for
general topological groups under standard Lean axioms. First, we endow the Samuel compactification
`WeakDual.characterSpace ℂ (ComplexUCB G)` with the jointly continuous left translation action
`(g • χ) f = χ (ComplexUCB.leftTranslation g⁻¹ f)` (equivalently `χ (f ∘ λ_g)`), matching the dual
action on `ComplexMean G` via the closed embedding `ComplexUCB.characterToComplexMean`.

Next, we prove the universe-polymorphic forward direction
`TopologicalGroup.IsExtremelyAmenable.exists_fixedPoint`: every continuous action of an extremely
amenable topological group `G` on a nonempty compact Hausdorff space `X` has a global fixed point.
Pulling back a left-invariant character on `ComplexUCB G` along the orbit homomorphism
`UCB.orbitAlgHom x₀ : C(X, ℝ) →ₐ[ℝ] UCB G` produces a unital `ℝ`-algebra homomorphism
`C(X, ℝ) →ₐ[ℝ] ℝ`; by compactness of `X`, the common locus of point-evaluation agreement with
this homomorphism is nonempty, and Urysohn's lemma on compact Hausdorff spaces upgrades invariance
of every continuous real-valued function to a global fixed point. Evaluating the converse on
`WeakDual.characterSpace ℂ (ComplexUCB G)` yields the full equivalence
`TopologicalGroup.isExtremelyAmenable_iff_forall_compact_exists_fixedPoint`, the contrapositive
obstruction `TopologicalGroup.not_isExtremelyAmenable_of_continuousAction_no_fixedPoint`, the
corollary that no nontrivial compact Hausdorff group is extremely amenable, and invariance of
extreme amenability under topological group isomorphisms `ContinuousMulEquiv`.

## Main declarations

- `TopologicalGroup.characterSpaceSMul`, `TopologicalGroup.instSMulCharacterSpace`,
  `TopologicalGroup.instMulActionCharacterSpace`,
  `TopologicalGroup.instContinuousSMulCharacterSpace`,
  `TopologicalGroup.characterSpace_smul_def`,
  `TopologicalGroup.characterSpace_smul_apply`,
  `TopologicalGroup.characterToComplexMean_smul`,
  `TopologicalGroup.smul_diracCharacter`,
  `TopologicalGroup.forall_smul_characterSpace_eq_self_iff`,
  `TopologicalGroup.mem_fixedPoints_characterSpace_iff`,
  `TopologicalGroup.isExtremelyAmenable_iff_nonempty_fixedPoints_characterSpace`:
  jointly continuous left action of `G` on its Samuel compactification
  `WeakDual.characterSpace ℂ (ComplexUCB G)` (scoped in `TopologicalGroup.SamuelAction`) and
  fixed-point characterization of extreme amenability.
- `TopologicalGroup.exists_forall_apply_eq_of_algHom`,
  `TopologicalGroup.IsExtremelyAmenable.exists_fixedPoint`,
  `TopologicalGroup.isExtremelyAmenable_of_forall_compact_exists_fixedPoint`,
  `TopologicalGroup.isExtremelyAmenable_iff_forall_compact_exists_fixedPoint`,
  `TopologicalGroup.not_isExtremelyAmenable_of_continuousAction_no_fixedPoint`,
  `TopologicalGroup.IsExtremelyAmenable.exists_isInvariantState_dirac`,
  `TopologicalGroup.IsExtremelyAmenable.of_subsingleton`,
  `TopologicalGroup.not_isExtremelyAmenable_of_compactSpace_of_t2Space_of_nontrivial`,
  `TopologicalGroup.IsExtremelyAmenable.of_continuousMulEquiv`,
  `TopologicalGroup.isExtremelyAmenable_iff_of_continuousMulEquiv`:
  compact-space evaluation representation, fixed-point characterization of extreme amenability,
  compact-group obstruction, and invariance under topological group isomorphisms.
- `TopologicalGroup.exists_fixedPoint_multiplicative_int_top`,
  `TopologicalGroup.isExtremelyAmenable_ulift_multiplicative_int_top`,
  `TopologicalGroup.not_isExtremelyAmenable_multiplicative_zmod_two_bool`,
  `TopologicalGroup.not_isExtremelyAmenable_perm_fin_two`,
  `TopologicalGroup.amenable_and_not_isExtremelyAmenable_circle`:
  concrete domain-authentic witnesses on indiscrete `Multiplicative ℤ` (and `ULift`), discrete
  `Multiplicative (ZMod 2)` acting on `Bool` by negation, `Equiv.Perm (Fin 2)` acting on `Fin 2`,
  and the compact connected abelian Lie group `Circle`.
-/

@[expose] public section

noncomputable section

open Complex Filter Set TauCeti Topology
open scoped BoundedContinuousFunction

universe u v

/-! ### Continuous `G`-action on the Samuel compactification -/

namespace TopologicalGroup

section CharacterSpaceAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Left translation action of `g : G` on `χ : WeakDual.characterSpace ℂ (ComplexUCB G)`,
defined pointwise by `(characterSpaceSMul g χ) f = χ (ComplexUCB.leftTranslation g⁻¹ f)`. -/
def characterSpaceSMul (g : G) (χ : WeakDual.characterSpace ℂ (ComplexUCB G)) :
    WeakDual.characterSpace ℂ (ComplexUCB G) :=
  ⟨StrongDual.toWeakDual
      ((WeakDual.CharacterSpace.toCLM χ).comp
        (ComplexUCB.leftTranslation g⁻¹).toLinearIsometry.toContinuousLinearMap), by
    rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
    refine ⟨?_, fun f₁ f₂ ↦ ?_⟩
    · change χ (ComplexUCB.leftTranslation g⁻¹ 1) = 1
      rw [ComplexUCB.leftTranslation_apply_one, map_one]
    · change χ (ComplexUCB.leftTranslation g⁻¹ (f₁ * f₂)) =
        χ (ComplexUCB.leftTranslation g⁻¹ f₁) * χ (ComplexUCB.leftTranslation g⁻¹ f₂)
      rw [ComplexUCB.leftTranslation_mul, map_mul]⟩

/-- Evaluation of `characterSpaceSMul g χ` at `f : ComplexUCB G`:
`characterSpaceSMul g χ f = χ (ComplexUCB.leftTranslation g⁻¹ f)`. -/
@[simp, grind =]
theorem characterSpaceSMul_apply (g : G) (χ : WeakDual.characterSpace ℂ (ComplexUCB G))
    (f : ComplexUCB G) : characterSpaceSMul g χ f = χ (ComplexUCB.leftTranslation g⁻¹ f) := rfl

/-- Scoped left scalar action of a topological group `G` on its Samuel compactification
`WeakDual.characterSpace ℂ (ComplexUCB G)` (activate via
`open scoped TopologicalGroup.SamuelAction`). -/
@[instance_reducible]
def instSMulCharacterSpace : SMul G (WeakDual.characterSpace ℂ (ComplexUCB G)) :=
  ⟨characterSpaceSMul⟩

namespace SamuelAction
attribute [scoped instance] TopologicalGroup.instSMulCharacterSpace
end SamuelAction

open scoped TopologicalGroup.SamuelAction

/-- Definitional expansion of `g • χ` on `WeakDual.characterSpace ℂ (ComplexUCB G)`. -/
theorem characterSpace_smul_def (g : G) (χ : WeakDual.characterSpace ℂ (ComplexUCB G)) :
    g • χ = characterSpaceSMul g χ := rfl

/-- Evaluation of `g • χ` at `f : ComplexUCB G`:
`(g • χ) f = χ (ComplexUCB.leftTranslation g⁻¹ f)`. -/
theorem characterSpace_smul_apply (g : G) (χ : WeakDual.characterSpace ℂ (ComplexUCB G))
    (f : ComplexUCB G) : (g • χ) f = χ (ComplexUCB.leftTranslation g⁻¹ f) := rfl

/-- Scoped left multiplicative group action of `G` on its Samuel compactification (activate via
`open scoped TopologicalGroup.SamuelAction`). -/
@[instance_reducible]
def instMulActionCharacterSpace : MulAction G (WeakDual.characterSpace ℂ (ComplexUCB G)) where
  one_smul _ := WeakDual.CharacterSpace.ext fun _ ↦ by
    simp [characterSpace_smul_apply]
  mul_smul _ _ _ := WeakDual.CharacterSpace.ext fun _ ↦ by
    simp [characterSpace_smul_apply, mul_inv_rev, map_mul]

namespace SamuelAction
attribute [scoped instance] TopologicalGroup.instMulActionCharacterSpace
end SamuelAction

/-- `ComplexUCB.characterToComplexMean` is `G`-equivariant for the left dual translation
actions. -/
theorem characterToComplexMean_smul (g : G) (χ : WeakDual.characterSpace ℂ (ComplexUCB G)) :
    ComplexUCB.characterToComplexMean (g • χ) = g • ComplexUCB.characterToComplexMean χ :=
  ComplexMean.ext fun _ ↦ rfl

/-- Left translation of a Dirac character shifts the basepoint by left multiplication. -/
theorem smul_diracCharacter (g x : G) :
    g • ComplexUCB.diracCharacter x = ComplexUCB.diracCharacter (g * x) :=
  WeakDual.CharacterSpace.ext fun _ ↦ by simp [characterSpace_smul_apply, -map_inv]

/-- Scoped joint continuity of the left action
`G × WeakDual.characterSpace ℂ (ComplexUCB G) → WeakDual.characterSpace ℂ (ComplexUCB G)` for the
weak-$*$ topology (activate via `open scoped TopologicalGroup.SamuelAction`). -/
theorem instContinuousSMulCharacterSpace :
    ContinuousSMul G (WeakDual.characterSpace ℂ (ComplexUCB G)) where
  continuous_smul := by
    refine ComplexUCB.isClosedEmbedding_characterToComplexMean.isEmbedding.continuous_iff.2 ?_
    have hcomp :
        (ComplexUCB.characterToComplexMean ∘
            fun p : G × WeakDual.characterSpace ℂ (ComplexUCB G) ↦ p.1 • p.2) =
          fun p : G × WeakDual.characterSpace ℂ (ComplexUCB G) ↦
            p.1 • ComplexUCB.characterToComplexMean p.2 :=
      funext fun p ↦ characterToComplexMean_smul p.1 p.2
    rw [hcomp]
    exact continuous_fst.smul (ComplexUCB.continuous_characterToComplexMean.comp continuous_snd)

namespace SamuelAction
attribute [scoped instance] TopologicalGroup.instContinuousSMulCharacterSpace
end SamuelAction

/-- A character `χ` in the Samuel compactification is fixed by every `g : G` if and only if
`χ (ComplexUCB.leftTranslation g f) = χ f` for all `g : G` and `f : ComplexUCB G`. -/
theorem forall_smul_characterSpace_eq_self_iff
    {χ : WeakDual.characterSpace ℂ (ComplexUCB G)} :
    (∀ g : G, g • χ = χ) ↔
      ∀ (g : G) (f : ComplexUCB G), χ (ComplexUCB.leftTranslation g f) = χ f := by
  refine ⟨fun h g f ↦ ?_, fun h g ↦ WeakDual.CharacterSpace.ext fun f ↦ ?_⟩
  · simpa [characterSpace_smul_apply, -map_inv] using DFunLike.congr_fun (h g⁻¹) f
  · rw [characterSpace_smul_apply, h g⁻¹ f]

/-- Membership in `MulAction.fixedPoints G (WeakDual.characterSpace ℂ (ComplexUCB G))` is
equivalent to left invariance of `χ` under `ComplexUCB.leftTranslation`. -/
theorem mem_fixedPoints_characterSpace_iff
    {χ : WeakDual.characterSpace ℂ (ComplexUCB G)} :
    χ ∈ MulAction.fixedPoints G (WeakDual.characterSpace ℂ (ComplexUCB G)) ↔
      ∀ (g : G) (f : ComplexUCB G), χ (ComplexUCB.leftTranslation g f) = χ f :=
  forall_smul_characterSpace_eq_self_iff

end CharacterSpaceAction

open scoped TopologicalGroup.SamuelAction

/-- A topological group `G` is extremely amenable if and only if the fixed-point set of `G` in
its Samuel compactification `WeakDual.characterSpace ℂ (ComplexUCB G)` is nonempty. -/
theorem isExtremelyAmenable_iff_nonempty_fixedPoints_characterSpace {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    IsExtremelyAmenable G ↔
      (MulAction.fixedPoints G (WeakDual.characterSpace ℂ (ComplexUCB G))).Nonempty := by
  rw [isExtremelyAmenable_iff]
  exact ⟨fun ⟨χ, hχ⟩ ↦ ⟨χ, mem_fixedPoints_characterSpace_iff.2 hχ⟩,
    fun ⟨χ, hχ⟩ ↦ ⟨χ, mem_fixedPoints_characterSpace_iff.1 hχ⟩⟩

/-! ### Compact-space fixed-point characterization of extreme amenability -/

section CompactFixedPoint

/-- Every unital `ℝ`-algebra homomorphism `μ : C(X, ℝ) →ₐ[ℝ] ℝ` on a compact topological space `X`
is given by point evaluation at some `x : X`. -/
theorem exists_forall_apply_eq_of_algHom {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (μ : C(X, ℝ) →ₐ[ℝ] ℝ) : ∃ x : X, ∀ f : C(X, ℝ), f x = μ f := by
  classical
  let Z : C(X, ℝ) → Set X := fun f ↦ {x : X | f x = μ f}
  have hZ_closed : ∀ f : C(X, ℝ), IsClosed (Z f) := fun f ↦
    isClosed_eq f.continuous continuous_const
  have hfip : ∀ F : Finset C(X, ℝ), (Set.univ ∩ ⋂ f ∈ F, Z f).Nonempty := by
    intro F
    by_contra hemp
    let s : C(X, ℝ) := ∑ f ∈ F, (f - ContinuousMap.const X (μ f)) ^ 2
    have hs_pos : ∀ y : X, 0 < s y := fun y ↦ by
      have hy_not : y ∉ Set.univ ∩ ⋂ f ∈ F, Z f := fun hy ↦ hemp ⟨y, hy⟩
      simp only [Set.mem_inter_iff, Set.mem_univ, Set.mem_iInter, true_and, Z,
        Set.mem_ofPred_eq] at hy_not
      push Not at hy_not
      obtain ⟨f₀, hf₀, hf₀_ne⟩ := hy_not
      have hterm_pos : 0 < ((f₀ - ContinuousMap.const X (μ f₀)) ^ 2) y := by
        simpa [sub_ne_zero] using sq_pos_of_ne_zero (sub_ne_zero.2 hf₀_ne)
      have hterm_le : ((f₀ - ContinuousMap.const X (μ f₀)) ^ 2) y ≤ s y := by
        change (f₀ y - μ f₀) ^ 2 ≤ (∑ f ∈ F, (f - ContinuousMap.const X (μ f)) ^ 2) y
        simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_pow,
          ContinuousMap.coe_sub]
        exact Finset.single_le_sum (fun g _ ↦ sq_nonneg (g y - μ g)) hf₀
      exact hterm_pos.trans_le hterm_le
    let t : C(X, ℝ) := ⟨fun y ↦ (s y)⁻¹, s.continuous.inv₀ fun y ↦ (hs_pos y).ne'⟩
    have hst : s * t = 1 := by
      ext y
      exact mul_inv_cancel₀ (hs_pos y).ne'
    have hμs : μ s = 0 := by
      simp only [s, map_sum, map_pow, map_sub]
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      have hconst : ContinuousMap.const X (μ f) = (μ f) • (1 : C(X, ℝ)) := by ext; simp
      have hc : μ (ContinuousMap.const X (μ f)) = μ f := by
        rw [hconst, map_smul, map_one, smul_eq_mul, mul_one]
      rw [hc, sub_self, sq, mul_zero]
    have h10 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = μ 1 := (map_one μ).symm
        _ = μ (s * t) := by rw [hst]
        _ = μ s * μ t := map_mul μ s t
        _ = 0 := by rw [hμs, zero_mul]
    exact one_ne_zero h10
  obtain ⟨x, -, hx⟩ := isCompact_univ.inter_iInter_nonempty Z hZ_closed hfip
  exact ⟨x, fun f ↦ Set.mem_iInter.1 hx f⟩

/-- **Universal compact fixed-point property of extremely amenable groups** (forward direction,
universe-polymorphic): every jointly continuous action of an extremely amenable topological group
`G` on a nonempty compact Hausdorff space `X` admits a global fixed point `x : X`. -/
theorem IsExtremelyAmenable.exists_fixedPoint {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (hEA : IsExtremelyAmenable G) {X : Type v} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousSMul G X] :
    ∃ x : X, ∀ g : G, g • x = x := by
  obtain ⟨χ, hχ⟩ := hEA.exists_character_leftTranslation_eq
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let M : ComplexMean G := ComplexUCB.characterToComplexMean χ
  have hM_inv : M.toMean.IsLeftInvariant :=
    ComplexMean.isLeftInvariant_toMean_iff.2 (ComplexMean.isLeftInvariant_iff.2 hχ)
  let μ : C(X, ℝ) →ₐ[ℝ] ℝ :=
    { toFun := fun f ↦ M.toMean (UCB.orbitAlgHom x₀ f)
      map_one' := by simp
      map_mul' := fun f₁ f₂ ↦ by
        rw [← Complex.ofReal_inj, Complex.ofReal_mul]
        calc ((M.toMean (UCB.orbitAlgHom x₀ (f₁ * f₂)) : ℝ) : ℂ)
            = M (ComplexUCB.ofReal (UCB.orbitAlgHom x₀ (f₁ * f₂))) := (M.apply_ofReal _).symm
          _ = χ (ComplexUCB.ofReal (UCB.orbitAlgHom x₀ f₁) *
                ComplexUCB.ofReal (UCB.orbitAlgHom x₀ f₂)) := by
              rw [map_mul, map_mul]; rfl
          _ = χ (ComplexUCB.ofReal (UCB.orbitAlgHom x₀ f₁)) *
                χ (ComplexUCB.ofReal (UCB.orbitAlgHom x₀ f₂)) := map_mul χ _ _
          _ = ((M.toMean (UCB.orbitAlgHom x₀ f₁) : ℝ) : ℂ) *
                ((M.toMean (UCB.orbitAlgHom x₀ f₂) : ℝ) : ℂ) := by
              rw [← ComplexUCB.characterToComplexMean_apply,
                ← ComplexUCB.characterToComplexMean_apply, M.apply_ofReal, M.apply_ofReal]
      map_zero' := by simp
      map_add' := fun f₁ f₂ ↦ by simp
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one, Mean.map_one, smul_eq_mul,
          mul_one] }
  obtain ⟨x, hx⟩ := exists_forall_apply_eq_of_algHom μ
  refine ⟨x, fun g ↦ ?_⟩
  by_contra hne
  obtain ⟨f, hfgx, hfx, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (x := g • x)) (isClosed_singleton (x := x)) (Set.disjoint_singleton.2 hne)
  have h0 : f (g • x) = 0 := hfgx rfl
  have h1 : f x = 1 := hfx rfl
  have heq : f (g • x) = f x := by
    calc f (g • x) = (f.comp ⟨(g • ·), continuous_const_smul g⟩) x := rfl
      _ = μ (f.comp ⟨(g • ·), continuous_const_smul g⟩) := hx _
      _ = M.toMean (UCB.leftTranslation g⁻¹ (UCB.orbitAlgHom x₀ f)) := by
          change M.toMean (UCB.orbitAlgHom x₀ (f.comp ⟨(g • ·), continuous_const_smul g⟩)) = _
          rw [UCB.orbitAlgHom_comp_smul]
      _ = M.toMean (UCB.orbitAlgHom x₀ f) := hM_inv.apply_leftTranslation g⁻¹ _
      _ = μ f := rfl
      _ = f x := (hx f).symm
  exact zero_ne_one (h0.symm.trans (heq.trans h1))

/-- **Converse compact fixed-point criterion**: if every continuous action of `G : Type u` on a
nonempty compact Hausdorff space `X : Type u` has a global fixed point, then `G` is extremely
amenable (applying the hypothesis to the Samuel compactification
`WeakDual.characterSpace ℂ (ComplexUCB G)`). -/
theorem isExtremelyAmenable_of_forall_compact_exists_fixedPoint {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    (h : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
      [MulAction G X] [ContinuousSMul G X], ∃ x : X, ∀ g : G, g • x = x) :
    IsExtremelyAmenable G := by
  obtain ⟨χ, hχ⟩ := h (X := WeakDual.characterSpace ℂ (ComplexUCB G))
  exact ⟨⟨χ, forall_smul_characterSpace_eq_self_iff.1 hχ⟩⟩

/-- **Compact-space fixed-point characterization of extreme amenability**: a topological group
`G : Type u` is extremely amenable if and only if every continuous action of `G` on a nonempty
compact Hausdorff space `X : Type u` has a global fixed point. -/
theorem isExtremelyAmenable_iff_forall_compact_exists_fixedPoint {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    IsExtremelyAmenable G ↔
      ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
        [MulAction G X] [ContinuousSMul G X], ∃ x : X, ∀ g : G, g • x = x :=
  ⟨fun hEA {_} _ _ _ _ _ _ ↦ IsExtremelyAmenable.exists_fixedPoint hEA,
    isExtremelyAmenable_of_forall_compact_exists_fixedPoint⟩

/-- **Fixed-point-free obstruction to extreme amenability**: if `G` admits a continuous action on
some nonempty compact Hausdorff space `X` with no global fixed point, then `G` is not extremely
amenable. -/
theorem not_isExtremelyAmenable_of_continuousAction_no_fixedPoint {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {X : Type v} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousSMul G X]
    (hno : ∀ x : X, ∃ g : G, g • x ≠ x) : ¬ IsExtremelyAmenable G := by
  intro hG
  obtain ⟨x, hx⟩ := IsExtremelyAmenable.exists_fixedPoint hG (X := X)
  obtain ⟨g, hg⟩ := hno x
  exact hg (hx g)

/-- Every continuous action of an extremely amenable group on a nonempty compact Hausdorff space `X`
carries a multiplicative `G`-invariant state given by point evaluation at a fixed point. -/
theorem IsExtremelyAmenable.exists_isInvariantState_dirac {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (hEA : IsExtremelyAmenable G) {X : Type v}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousSMul G X] :
    ∃ x : X, ∃ Λ : C(X, ℝ) →ₚ[ℝ] ℝ,
      (∀ f : C(X, ℝ), Λ f = f x) ∧ ContinuousMap.IsInvariantState G Λ := by
  obtain ⟨x, hx⟩ := IsExtremelyAmenable.exists_fixedPoint hEA (X := X)
  let Λ : C(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      monotone' := fun _ _ hfg ↦ hfg x }
  refine ⟨x, Λ, fun _ ↦ rfl, ContinuousMap.isInvariantState_iff.2 ⟨rfl, fun g f ↦ ?_⟩⟩
  change f (g • x) = f x
  rw [hx g]

/-- Every subsingleton (in particular, trivial) topological group is extremely amenable. -/
theorem IsExtremelyAmenable.of_subsingleton {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton G] : IsExtremelyAmenable G :=
  ⟨⟨ComplexUCB.diracCharacter 1, fun g _ ↦ by rw [Subsingleton.elim g 1, map_one]; rfl⟩⟩

/-- **Compact-group obstruction**: no nontrivial compact Hausdorff topological group is extremely
amenable, because its left-translation action on itself is continuous and fixed-point-free. -/
theorem not_isExtremelyAmenable_of_compactSpace_of_t2Space_of_nontrivial {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Nontrivial G] :
    ¬ IsExtremelyAmenable G := by
  refine not_isExtremelyAmenable_of_continuousAction_no_fixedPoint (G := G) (X := G) fun x ↦ ?_
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact ⟨g, fun h ↦ hg (mul_right_cancel ((show g * x = x from h).trans (one_mul x).symm))⟩

/-- Extreme amenability transfers along a continuous multiplicative isomorphism `e : G ≃ₜ* H`
between topological groups (across arbitrary universes). -/
theorem IsExtremelyAmenable.of_continuousMulEquiv {G : Type u} {H : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (hEA : IsExtremelyAmenable G) (e : G ≃ₜ* H) :
    IsExtremelyAmenable H :=
  @TauCeti.IsExtremelyAmenable.of_denseRange G _ _ _ H _ _ _ hEA (e : G →ₜ* H)
    e.surjective.denseRange

/-- Extreme amenability is invariant under topological group isomorphisms `G ≃ₜ* H`. -/
theorem isExtremelyAmenable_iff_of_continuousMulEquiv {G : Type u} {H : Type v} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (e : G ≃ₜ* H) : IsExtremelyAmenable G ↔ IsExtremelyAmenable H :=
  ⟨fun hEA ↦ IsExtremelyAmenable.of_continuousMulEquiv hEA e,
    fun hEA ↦ IsExtremelyAmenable.of_continuousMulEquiv hEA e.symm⟩

end CompactFixedPoint

/-! ### Domain-authentic witnesses -/

section Witnesses

/-- **Positive witness on a nontrivial group**: indiscrete `Multiplicative ℤ` is nontrivial and
extremely amenable, so every continuous action of it on a nonempty compact Hausdorff space `X`
(and in particular on `Bool`) admits a global fixed point. -/
theorem exists_fixedPoint_multiplicative_int_top {X : Type v} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [Nonempty X] [MulAction (Multiplicative ℤ) X] :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊤
    have _ : IsTopologicalGroup (Multiplicative ℤ) :=
      { toContinuousMul := ⟨continuous_top⟩, toContinuousInv := ⟨continuous_top⟩ }
    ContinuousSMul (Multiplicative ℤ) X →
      Nontrivial (Multiplicative ℤ) ∧ IsExtremelyAmenable (Multiplicative ℤ) ∧
        ∃ x : X, ∀ g : Multiplicative ℤ, g • x = x := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊤
  have _ : IsTopologicalGroup (Multiplicative ℤ) :=
    { toContinuousMul := ⟨continuous_top⟩, toContinuousInv := ⟨continuous_top⟩ }
  dsimp only
  intro _
  have hint := isExtremelyAmenable_multiplicative_int_top
  exact ⟨hint.1, hint.2, @IsExtremelyAmenable.exists_fixedPoint (Multiplicative ℤ) _ _ _ hint.2
    X _ _ _ _ _ _⟩

/-- **Universe-lifting isomorphism witness**: `ULift.{v} (Multiplicative ℤ)` equipped with the
lifted indiscrete topology is nontrivial and extremely amenable via
`IsExtremelyAmenable.of_continuousMulEquiv`. -/
theorem isExtremelyAmenable_ulift_multiplicative_int_top :
    let _ : TopologicalSpace (Multiplicative ℤ) := ⊤
    have _ : IsTopologicalGroup (Multiplicative ℤ) :=
      { toContinuousMul := ⟨continuous_top⟩, toContinuousInv := ⟨continuous_top⟩ }
    have _ : IsTopologicalGroup (ULift.{v} (Multiplicative ℤ)) :=
      { toContinuousMul := ⟨continuous_induced_rng.2
          ((continuous_uliftDown.comp continuous_fst).mul
            (continuous_uliftDown.comp continuous_snd))⟩
        toContinuousInv := ⟨continuous_induced_rng.2 continuous_uliftDown.inv⟩ }
    Nontrivial (ULift.{v} (Multiplicative ℤ)) ∧
      IsExtremelyAmenable (ULift.{v} (Multiplicative ℤ)) := by
  let _ : TopologicalSpace (Multiplicative ℤ) := ⊤
  have _ : IsTopologicalGroup (Multiplicative ℤ) :=
    { toContinuousMul := ⟨continuous_top⟩, toContinuousInv := ⟨continuous_top⟩ }
  have _ : IsTopologicalGroup (ULift.{v} (Multiplicative ℤ)) :=
    { toContinuousMul := ⟨continuous_induced_rng.2
        ((continuous_uliftDown.comp continuous_fst).mul
          (continuous_uliftDown.comp continuous_snd))⟩
      toContinuousInv := ⟨continuous_induced_rng.2 continuous_uliftDown.inv⟩ }
  exact ⟨⟨⟨ULift.up (Multiplicative.ofAdd 1), ULift.up 1, fun h ↦ by cases h⟩⟩,
    IsExtremelyAmenable.of_continuousMulEquiv
      isExtremelyAmenable_multiplicative_int_top.2 ContinuousMulEquiv.ulift.symm⟩

/-- **Fixed-point-free witness on `Bool`**: discrete `Multiplicative (ZMod 2)` is nontrivial and
amenable, yet acting on `Bool` by negation (`0 ↦ id`, `1 ↦ Bool.not`) is continuous with no fixed
point, yielding `¬ IsExtremelyAmenable (Multiplicative (ZMod 2))` directly via
`not_isExtremelyAmenable_of_continuousAction_no_fixedPoint`. -/
theorem not_isExtremelyAmenable_multiplicative_zmod_two_bool :
    let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
    have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
    Nontrivial (Multiplicative (ZMod 2)) ∧ Amenable (Multiplicative (ZMod 2)) ∧
      ¬ IsExtremelyAmenable (Multiplicative (ZMod 2)) := by
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have _ : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have hxor : ∀ a b : ZMod 2,
      decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by decide
  let act : MulAction (Multiplicative (ZMod 2)) Bool :=
    { smul := fun g b ↦ xor b (decide (Multiplicative.toAdd g = 1))
      one_smul := fun b ↦ by cases b <;> decide
      mul_smul := fun g h b ↦ by
        change xor b (decide (Multiplicative.toAdd (g * h) = 1)) =
          xor (xor b (decide (Multiplicative.toAdd h = 1))) (decide (Multiplicative.toAdd g = 1))
        rw [toAdd_mul, hxor]
        cases b <;> cases decide (Multiplicative.toAdd g = 1) <;>
          cases decide (Multiplicative.toAdd h = 1) <;> rfl }
  have hc : @ContinuousSMul (Multiplicative (ZMod 2)) Bool act.toSMul _ _ :=
    ⟨continuous_of_discreteTopology⟩
  refine ⟨inferInstance, inferInstance,
    @not_isExtremelyAmenable_of_continuousAction_no_fixedPoint (Multiplicative (ZMod 2)) _ _ _
      Bool _ _ _ _ act hc fun b ↦ ?_⟩
  refine ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
  change xor b (decide (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 1)) ≠ b
  cases b <;> decide

/-- **Permutation witness on `Fin 2`**: the finite symmetric group `Equiv.Perm (Fin 2)` with the
pointwise-convergence topology is nontrivial and acts continuously without fixed points on `Fin 2`,
hence is not extremely amenable. -/
theorem not_isExtremelyAmenable_perm_fin_two :
    Nontrivial (Equiv.Perm (Fin 2)) ∧ ¬ IsExtremelyAmenable (Equiv.Perm (Fin 2)) :=
  ⟨⟨⟨Equiv.swap 0 1, 1, by decide⟩⟩,
    not_isExtremelyAmenable_of_continuousAction_no_fixedPoint (X := Fin 2) fun i ↦
      ⟨Equiv.swap 0 1, by fin_cases i <;> decide⟩⟩

/-- **Connected compact Lie group witness**: the unit circle `Circle` is nontrivial, compact
Hausdorff, and abelian (hence amenable), yet not extremely amenable by the compact-group
obstruction `not_isExtremelyAmenable_of_compactSpace_of_t2Space_of_nontrivial`. -/
theorem amenable_and_not_isExtremelyAmenable_circle :
    Nontrivial Circle ∧ Amenable Circle ∧ ¬ IsExtremelyAmenable Circle := by
  have hnt : Nontrivial Circle := ⟨⟨-1, 1, Circle.neg_ne_self 1⟩⟩
  exact ⟨hnt, inferInstance, not_isExtremelyAmenable_of_compactSpace_of_t2Space_of_nontrivial⟩

end Witnesses

end TopologicalGroup

end
