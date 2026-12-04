module

public import PaperLib.Dynamics.Algebraic.Expansive
public import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.ZMod

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.InfinitePi

/-!
# Haar Probability Measure and Strong Mixing for Algebraic Dynamical Systems

Normalized Haar probability measure invariance under continuous group automorphisms, strong mixing
along the cofinite filter for measure-preserving and algebraic dynamical systems, isomorphism
invariance, and unconditional strong mixing of full shift spaces over compact second-countable
Borel groups.

## Main declarations

- `Dynamics.haarProbMeasure`, `Dynamics.addHaarProbMeasure`, `Dynamics.haarProbMeasure_unique`,
  `Dynamics.addHaarProbMeasure_unique`: normalized Haar probability measure on a compact topological
  (additive) group and uniqueness in the Hausdorff case.
- `Dynamics.haarProbMeasure_map_continuousMulEquiv`,
  `Dynamics.addHaarProbMeasure_map_continuousAddEquiv`, `Dynamics.haarProbMeasure_preimage_smul`,
  `Dynamics.haarProbMeasure_image_smul`, `Dynamics.addHaarProbMeasure_preimage_smul`,
  `Dynamics.addHaarProbMeasure_image_smul`: invariance of Haar probability measure under continuous
  group isomorphisms and algebraic dynamical actions.
- `Dynamics.IsMeasureMixing`, `Dynamics.IsMixing`, `Dynamics.IsAddMixing`,
  `Dynamics.IsMixing.of_equivariant_continuousMulEquiv`,
  `Dynamics.IsAddMixing.of_equivariant_continuousAddEquiv`,
  `Dynamics.isMixing_iff_of_equivariant_continuousMulEquiv`,
  `Dynamics.isAddMixing_iff_of_equivariant_continuousAddEquiv`: strong mixing along the cofinite
  filter on $\Gamma$ and invariance under equivariant continuous group isomorphisms.
- `Dynamics.ShiftSpace.productMeasure`, `Dynamics.haarProbMeasure_shiftSpace_eq_infinitePi`,
  `Dynamics.addHaarProbMeasure_shiftSpace_eq_infinitePi`,
  `Dynamics.isMeasureMixing_shiftSpace_productMeasure`, `Dynamics.isMixing_shiftSpace`,
  `Dynamics.isAddMixing_shiftSpace`: identification of the Haar probability measure on
  `ShiftSpace Γ S` with `Measure.infinitePi` and unconditional strong mixing of full
  $\Gamma$-shifts.
- `Dynamics.not_isMeasureMixing_of_trivial_smul`, `Dynamics.not_isMixing_of_trivial_smul`,
  `Dynamics.not_isAddMixing_of_trivial_smul`, `Dynamics.isAddMixing_shiftSpace_int_zmod2`,
  `Dynamics.isMixing_shiftSpace_int_circle`, `Dynamics.not_isAddMixing_zmod2_trivial`: nontrivial
  positive and negative witnesses for strong mixing.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology symmDiff

namespace Dynamics

section HaarProbMeasure

variable {G H : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [Group G]
  [IsTopologicalGroup G] [CompactSpace G]

variable (G) in
/-- The normalized Haar probability measure $\lambda_G$ on a compact topological group $G$. -/
@[to_additive
/-- The normalized additive Haar probability measure $\lambda_G$ on a compact topological additive
group $G$. -/]
noncomputable def haarProbMeasure : Measure G :=
  Measure.haarMeasure (⊤ : PositiveCompacts G)

variable (G) in
@[to_additive]
lemma haarProbMeasure_def :
    haarProbMeasure G = Measure.haarMeasure (⊤ : PositiveCompacts G) := rfl

/-- `haarProbMeasure G` is a Haar measure on $G$. -/
@[to_additive /-- `addHaarProbMeasure G` is an additive Haar measure on $G$. -/]
instance instIsHaarMeasureHaarProbMeasure : Measure.IsHaarMeasure (haarProbMeasure G) :=
  Measure.isHaarMeasure_haarMeasure (⊤ : PositiveCompacts G)

/-- `haarProbMeasure G` is a probability measure on $G$. -/
@[to_additive /-- `addHaarProbMeasure G` is a probability measure on $G$. -/]
instance instIsProbabilityMeasureHaarProbMeasure : IsProbabilityMeasure (haarProbMeasure G) :=
  ⟨by rw [haarProbMeasure_def, ← PositiveCompacts.coe_top, Measure.haarMeasure_self]⟩

/-- Uniqueness of the normalized Haar probability measure on a compact topological group $G$:
every probability Haar measure coincides with `haarProbMeasure G`. -/
@[to_additive
/-- Uniqueness of the normalized additive Haar probability measure on a compact topological
additive group $G$: every probability additive Haar measure coincides with
`addHaarProbMeasure G`. -/]
theorem haarProbMeasure_unique (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsHaarMeasure μ] : μ = haarProbMeasure G :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (haarProbMeasure G)

/-- Every continuous group isomorphism $\varphi : G \simeqₜ* H$ between compact topological groups
pushes `haarProbMeasure G` forward to `haarProbMeasure H`. -/
@[to_additive
/-- Every continuous additive group isomorphism $\varphi : G \simeqₜ+ H$ between compact topological
additive groups pushes `addHaarProbMeasure G` forward to `addHaarProbMeasure H`. -/]
theorem haarProbMeasure_map_continuousMulEquiv [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [Group H] [IsTopologicalGroup H] [CompactSpace H]
    (φ : G ≃ₜ* H) : Measure.map φ (haarProbMeasure G) = haarProbMeasure H :=
  haarProbMeasure_unique (Measure.map φ (haarProbMeasure G))

/-- Preimage invariance of `haarProbMeasure` under a continuous group isomorphism. -/
@[to_additive
/-- Preimage invariance of `addHaarProbMeasure` under a continuous additive group isomorphism. -/]
theorem haarProbMeasure_preimage_continuousMulEquiv [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [Group H] [IsTopologicalGroup H] [CompactSpace H]
    (φ : G ≃ₜ* H) (A : Set H) :
    haarProbMeasure G (φ ⁻¹' A) = haarProbMeasure H A := by
  rw [← haarProbMeasure_map_continuousMulEquiv φ]
  exact (φ.toHomeomorph.toMeasurableEquiv.map_apply A).symm

/-- Image invariance of `haarProbMeasure` under a continuous group isomorphism. -/
@[to_additive
/-- Image invariance of `addHaarProbMeasure` under a continuous additive group isomorphism. -/]
theorem haarProbMeasure_image_continuousMulEquiv [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] [Group H] [IsTopologicalGroup H] [CompactSpace H]
    (φ : G ≃ₜ* H) (A : Set G) :
    haarProbMeasure H (φ '' A) = haarProbMeasure G A := by
  rw [show φ '' A = φ.symm ⁻¹' A from Equiv.image_eq_preimage_symm φ.toEquiv A]
  exact haarProbMeasure_preimage_continuousMulEquiv φ.symm A

/-- For any continuous action of a group $\Gamma$ by group automorphisms of a compact topological
group $G$, `haarProbMeasure G` is preimage-invariant:
$\lambda_G((\gamma \cdot)^{-1}(A)) = \lambda_G(A)$ for every $A \subseteq G$. -/
theorem haarProbMeasure_preimage_smul {Γ : Type*} [Group Γ] [MulDistribMulAction Γ G]
    [ContinuousConstSMul Γ G] (γ : Γ) (A : Set G) :
    haarProbMeasure G ((γ • ·) ⁻¹' A) = haarProbMeasure G A := by
  let φ : G ≃ₜ* G :=
    { MulDistribMulAction.toMulEquiv G γ with
      continuous_toFun := continuous_const_smul γ
      continuous_invFun := continuous_const_smul γ⁻¹ }
  exact haarProbMeasure_preimage_continuousMulEquiv φ A

/-- For any continuous action of a group $\Gamma$ by group automorphisms of a compact topological
group $G$, `haarProbMeasure G` is $\Gamma$-invariant:
$\lambda_G(\gamma A) = \lambda_G(A)$ for every $A \subseteq G$. -/
theorem haarProbMeasure_image_smul {Γ : Type*} [Group Γ] [MulDistribMulAction Γ G]
    [ContinuousConstSMul Γ G] (γ : Γ) (A : Set G) :
    haarProbMeasure G ((γ • ·) '' A) = haarProbMeasure G A := by
  let φ : G ≃ₜ* G :=
    { MulDistribMulAction.toMulEquiv G γ with
      continuous_toFun := continuous_const_smul γ
      continuous_invFun := continuous_const_smul γ⁻¹ }
  exact haarProbMeasure_image_continuousMulEquiv φ A

end HaarProbMeasure

section AddHaarProbMeasureSmul

variable {Γ A : Type*} [Group Γ] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [AddGroup A] [IsTopologicalAddGroup A] [CompactSpace A]
  [DistribMulAction Γ A] [ContinuousConstSMul Γ A]

/-- For any continuous action of a group $\Gamma$ by additive group automorphisms of a compact
topological additive group $A$, `addHaarProbMeasure A` is preimage-invariant:
$\lambda_A((\gamma \cdot)^{-1}(S)) = \lambda_A(S)$ for every $S \subseteq A$. -/
theorem addHaarProbMeasure_preimage_smul (γ : Γ) (S : Set A) :
    addHaarProbMeasure A ((γ • ·) ⁻¹' S) = addHaarProbMeasure A S := by
  let φ : A ≃ₜ+ A :=
    { DistribMulAction.toAddEquiv A γ with
      continuous_toFun := continuous_const_smul γ
      continuous_invFun := continuous_const_smul γ⁻¹ }
  exact addHaarProbMeasure_preimage_continuousAddEquiv φ S

/-- For any continuous action of a group $\Gamma$ by additive group automorphisms of a compact
topological additive group $A$, `addHaarProbMeasure A` is $\Gamma$-invariant:
$\lambda_A(\gamma S) = \lambda_A(S)$ for every $S \subseteq A$. -/
theorem addHaarProbMeasure_image_smul (γ : Γ) (S : Set A) :
    addHaarProbMeasure A ((γ • ·) '' S) = addHaarProbMeasure A S := by
  let φ : A ≃ₜ+ A :=
    { DistribMulAction.toAddEquiv A γ with
      continuous_toFun := continuous_const_smul γ
      continuous_invFun := continuous_const_smul γ⁻¹ }
  exact addHaarProbMeasure_image_continuousAddEquiv φ S

end AddHaarProbMeasureSmul

section StrongMixing

variable (Γ X : Type*)

/-- A measure $\mu$ on a measurable space $X$ equipped with a $\Gamma$-action is *mixing*
(strongly mixing) if it is a probability measure and
$\lim_{\gamma \to \infty} \mu(A_1 \cap \gamma A_2) = \mu(A_1) \cdot \mu(A_2)$
along the cofinite filter on $\Gamma$ for all measurable subsets $A_1, A_2 \subseteq X$. -/
def IsMeasureMixing [MeasurableSpace X] [SMul Γ X] (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ A₁ A₂ : Set X, MeasurableSet A₁ → MeasurableSet A₂ →
      Tendsto (fun γ : Γ ↦ μ (A₁ ∩ (γ • ·) '' A₂)) cofinite (𝓝 (μ A₁ * μ A₂))

/-- An algebraic dynamical system $(X, \Gamma)$ on a compact topological group $X$ is *mixing* if
its normalized Haar probability measure $\lambda_X$ is strongly mixing for the $\Gamma$-action. -/
def IsMixing [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Group X]
    [IsTopologicalGroup X] [CompactSpace X] [SMul Γ X] : Prop :=
  IsMeasureMixing Γ X (haarProbMeasure X)

/-- An algebraic dynamical system $(X, \Gamma)$ on a compact topological additive group $X$ is
*mixing* if its normalized additive Haar probability measure $\lambda_X$ is strongly mixing for the
$\Gamma$-action. -/
def IsAddMixing [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] [CompactSpace X] [SMul Γ X] : Prop :=
  IsMeasureMixing Γ X (addHaarProbMeasure X)

variable {Γ X}

@[simp]
lemma isMeasureMixing_iff [MeasurableSpace X] [SMul Γ X] (μ : Measure X)
    [IsProbabilityMeasure μ] :
    IsMeasureMixing Γ X μ ↔
      ∀ A₁ A₂ : Set X, MeasurableSet A₁ → MeasurableSet A₂ →
        Tendsto (fun γ : Γ ↦ μ (A₁ ∩ (γ • ·) '' A₂))
          cofinite (𝓝 (μ A₁ * μ A₂)) :=
  and_iff_right inferInstance

lemma isMixing_def [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Group X]
    [IsTopologicalGroup X] [CompactSpace X] [SMul Γ X] :
    IsMixing Γ X ↔ IsMeasureMixing Γ X (haarProbMeasure X) :=
  Iff.rfl

lemma isAddMixing_def [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] [CompactSpace X] [SMul Γ X] :
    IsAddMixing Γ X ↔ IsMeasureMixing Γ X (addHaarProbMeasure X) :=
  Iff.rfl

@[simp]
lemma isMixing_iff [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Group X]
    [IsTopologicalGroup X] [CompactSpace X] [SMul Γ X] :
    IsMixing Γ X ↔
      ∀ A₁ A₂ : Set X, MeasurableSet A₁ → MeasurableSet A₂ →
        Tendsto (fun γ : Γ ↦ haarProbMeasure X (A₁ ∩ (γ • ·) '' A₂)) cofinite
          (𝓝 (haarProbMeasure X A₁ * haarProbMeasure X A₂)) :=
  isMeasureMixing_iff (haarProbMeasure X)

@[simp]
lemma isAddMixing_iff [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [AddGroup X]
    [IsTopologicalAddGroup X] [CompactSpace X] [SMul Γ X] :
    IsAddMixing Γ X ↔
      ∀ A₁ A₂ : Set X, MeasurableSet A₁ → MeasurableSet A₂ →
        Tendsto (fun γ : Γ ↦ addHaarProbMeasure X (A₁ ∩ (γ • ·) '' A₂)) cofinite
          (𝓝 (addHaarProbMeasure X A₁ * addHaarProbMeasure X A₂)) :=
  isMeasureMixing_iff (addHaarProbMeasure X)

/-- Measure-theoretic strong mixing respects equality of measures. -/
theorem IsMeasureMixing.congr [MeasurableSpace X] [SMul Γ X] {μ ν : Measure X}
    (h : μ = ν) (hmix : IsMeasureMixing Γ X μ) : IsMeasureMixing Γ X ν := by
  subst h; exact hmix

/-- Measure-theoretic strong mixing transfers along any $\Gamma$-equivariant measure-preserving
measurable equivalence. -/
theorem IsMeasureMixing.of_equivariant_measurableEquiv {Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [SMul Γ X] [SMul Γ Y] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (hequiv : IsEquivariant Γ e) (hmap : Measure.map e μ = ν)
    (hmix : IsMeasureMixing Γ X μ) : IsMeasureMixing Γ Y ν := by
  have : IsProbabilityMeasure μ := hmix.1
  have hprobν : IsProbabilityMeasure ν :=
    ⟨by rw [← hmap, e.map_apply, preimage_univ, measure_univ]⟩
  refine ⟨hprobν, fun B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  have hmeas : ∀ S : Set Y, μ (e ⁻¹' S) = ν S := fun S ↦ by
    rw [← hmap, e.map_apply]
  have hinter : ∀ γ : Γ, e ⁻¹' (B₁ ∩ (γ • ·) '' B₂) =
      (e ⁻¹' B₁) ∩ (γ • ·) '' (e ⁻¹' B₂) := by
    intro γ; ext x
    simp only [mem_preimage, mem_inter_iff, mem_image]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨y, hyB₂, hyx⟩
      refine ⟨e.symm y, by simpa using hyB₂, e.injective ?_⟩
      rw [hequiv γ (e.symm y), e.apply_symm_apply, hyx]
    · rintro ⟨z, hz, rfl⟩
      exact ⟨e z, hz, (hequiv γ z).symm⟩
  simpa only [← hmeas, hinter] using
    hmix.2 (e ⁻¹' B₁) (e ⁻¹' B₂) (e.measurable hB₁) (e.measurable hB₂)

/-- Strong mixing of algebraic dynamical systems is preserved by $\Gamma$-equivariant continuous
group isomorphisms. -/
theorem IsMixing.of_equivariant_continuousMulEquiv {Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [Group X] [IsTopologicalGroup X] [CompactSpace X]
    [SMul Γ X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Group Y]
    [IsTopologicalGroup Y] [CompactSpace Y] [SMul Γ Y] (φ : X ≃ₜ* Y)
    (hequiv : IsEquivariant Γ φ) (hmix : IsMixing Γ X) : IsMixing Γ Y :=
  IsMeasureMixing.of_equivariant_measurableEquiv φ.toHomeomorph.toMeasurableEquiv hequiv
    (haarProbMeasure_map_continuousMulEquiv φ) hmix

/-- Strong mixing of additive algebraic dynamical systems is preserved by $\Gamma$-equivariant
continuous additive group isomorphisms. -/
theorem IsAddMixing.of_equivariant_continuousAddEquiv {Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddGroup X] [IsTopologicalAddGroup X] [CompactSpace X]
    [SMul Γ X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [AddGroup Y]
    [IsTopologicalAddGroup Y] [CompactSpace Y] [SMul Γ Y] (φ : X ≃ₜ+ Y)
    (hequiv : IsEquivariant Γ φ) (hmix : IsAddMixing Γ X) : IsAddMixing Γ Y :=
  IsMeasureMixing.of_equivariant_measurableEquiv φ.toHomeomorph.toMeasurableEquiv hequiv
    (addHaarProbMeasure_map_continuousAddEquiv φ) hmix

/-- Strong mixing of algebraic dynamical systems is invariant under $\Gamma$-equivariant continuous
group isomorphisms. -/
theorem isMixing_iff_of_equivariant_continuousMulEquiv {Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [Group X] [IsTopologicalGroup X] [CompactSpace X]
    [SMul Γ X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Group Y]
    [IsTopologicalGroup Y] [CompactSpace Y] [SMul Γ Y] (φ : X ≃ₜ* Y)
    (hequiv : IsEquivariant Γ φ) : IsMixing Γ X ↔ IsMixing Γ Y :=
  ⟨fun h ↦ h.of_equivariant_continuousMulEquiv φ hequiv,
    fun h ↦ h.of_equivariant_continuousMulEquiv φ.symm (hequiv.symm (e := φ.toEquiv))⟩

/-- Strong mixing of additive algebraic dynamical systems is invariant under $\Gamma$-equivariant
continuous additive group isomorphisms. -/
theorem isAddMixing_iff_of_equivariant_continuousAddEquiv {Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [AddGroup X] [IsTopologicalAddGroup X] [CompactSpace X]
    [SMul Γ X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [AddGroup Y]
    [IsTopologicalAddGroup Y] [CompactSpace Y] [SMul Γ Y] (φ : X ≃ₜ+ Y)
    (hequiv : IsEquivariant Γ φ) : IsAddMixing Γ X ↔ IsAddMixing Γ Y :=
  ⟨fun h ↦ h.of_equivariant_continuousAddEquiv φ hequiv,
    fun h ↦ h.of_equivariant_continuousAddEquiv φ.symm (hequiv.symm (e := φ.toEquiv))⟩

end StrongMixing

section ShiftSpaceMixing

/-- The infinite product measure on `ShiftSpace Γ S` induced by a measure $\nu$ on the alphabet
$S$. -/
noncomputable def ShiftSpace.productMeasure (Γ : Type*) {S : Type*} [MeasurableSpace S]
    (ν : Measure S) : Measure (ShiftSpace Γ S) :=
  Measure.infinitePi (fun _ : Γ ↦ ν)

lemma ShiftSpace.productMeasure_def (Γ : Type*) {S : Type*} [MeasurableSpace S] (ν : Measure S) :
    ShiftSpace.productMeasure Γ ν = Measure.infinitePi (fun _ : Γ ↦ ν) := rfl

/-- The infinite product measure on `ShiftSpace Γ S` is a probability measure whenever $\nu$ is. -/
instance ShiftSpace.instIsProbabilityMeasureProductMeasure (Γ : Type*) {S : Type*}
    [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (ShiftSpace.productMeasure Γ ν) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : Γ ↦ ν)))

/-- The normalized Haar probability measure on `ShiftSpace Γ S` coincides with the infinite product
measure `Measure.infinitePi (fun _ : Γ ↦ haarProbMeasure S)`. -/
theorem haarProbMeasure_shiftSpace_eq_infinitePi {Γ S : Type*} [Countable Γ] [Group S]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [IsTopologicalGroup S]
    [CompactSpace S] [SecondCountableTopology S] :
    haarProbMeasure (ShiftSpace Γ S) = Measure.infinitePi (fun _ : Γ ↦ haarProbMeasure S) := by
  let μ : Measure (ShiftSpace Γ S) := ShiftSpace.productMeasure Γ (haarProbMeasure S)
  have hmul : Measure.IsMulLeftInvariant μ := ⟨fun x ↦ by
    change (Measure.infinitePi (fun _ : Γ ↦ haarProbMeasure S)).map
      (fun y γ ↦ x γ * y γ) = _
    rw [Measure.infinitePi_map_pi (fun _ : Γ ↦ haarProbMeasure S)
      (fun γ ↦ measurable_const_mul (x γ))]
    congr 1; funext γ
    exact map_mul_left_eq_self (haarProbMeasure S) (x γ)⟩
  have hhaar : Measure.IsHaarMeasure μ :=
    Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  exact (haarProbMeasure_unique μ).symm

/-- The normalized additive Haar probability measure on `ShiftSpace Γ S` coincides with the
infinite product measure `Measure.infinitePi (fun _ : Γ ↦ addHaarProbMeasure S)`. -/
theorem addHaarProbMeasure_shiftSpace_eq_infinitePi {Γ S : Type*} [Countable Γ] [AddGroup S]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [IsTopologicalAddGroup S]
    [CompactSpace S] [SecondCountableTopology S] :
    addHaarProbMeasure (ShiftSpace Γ S) =
      Measure.infinitePi (fun _ : Γ ↦ addHaarProbMeasure S) := by
  let μ : Measure (ShiftSpace Γ S) := ShiftSpace.productMeasure Γ (addHaarProbMeasure S)
  have hadd : Measure.IsAddLeftInvariant μ := ⟨fun x ↦ by
    change (Measure.infinitePi (fun _ : Γ ↦ addHaarProbMeasure S)).map
      (fun y γ ↦ x γ + y γ) = _
    rw [Measure.infinitePi_map_pi (fun _ : Γ ↦ addHaarProbMeasure S)
      (fun γ ↦ measurable_const_add (x γ))]
    congr 1; funext γ
    exact map_add_left_eq_self (addHaarProbMeasure S) (x γ)⟩
  have hhaar : Measure.IsAddHaarMeasure μ :=
    Measure.isAddHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ
      (by simp) (by simp) (by simp)
  exact (addHaarProbMeasure_unique μ).symm

section InfinitePiMixing

private lemma infinitePi_inter_cylinder_of_disjoint {Γ S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsProbabilityMeasure ν] {s₁ s₂ : Finset Γ} (hdisj : Disjoint s₁ s₂)
    {B₁ : Set (s₁ → S)} {B₂ : Set (s₂ → S)}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) :
    Measure.infinitePi (fun _ : Γ ↦ ν) (cylinder s₁ B₁ ∩ cylinder s₂ B₂) =
      Measure.infinitePi (fun _ : Γ ↦ ν) (cylinder s₁ B₁) *
        Measure.infinitePi (fun _ : Γ ↦ ν) (cylinder s₂ B₂) := by
  have hind : iIndepFun (fun (γ : Γ) (x : Γ → S) ↦ x γ)
      (Measure.infinitePi (fun _ : Γ ↦ ν)) :=
    iIndepFun_infinitePi (X := fun _ s ↦ s) (fun _ ↦ measurable_id)
  exact (hind.indepFun_finset s₁ s₂ hdisj (fun γ ↦ measurable_pi_apply γ))
    |>.measure_inter_preimage_eq_mul B₁ B₂ hB₁ hB₂

variable {Γ S : Type*} [Group Γ] [MeasurableSpace S]

private lemma productMeasure_preimage_smul (ν : Measure S) [IsProbabilityMeasure ν] (γ : Γ)
    (A : Set (ShiftSpace Γ S)) :
    ShiftSpace.productMeasure Γ ν ((γ • ·) ⁻¹' A) = ShiftSpace.productMeasure Γ ν A := by
  let e : (Γ → S) ≃ᵐ (Γ → S) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ S) (Equiv.mulLeft γ)
  let A' : Set (Γ → S) := ShiftSpace.ofFun ⁻¹' A
  have hpre : ShiftSpace.ofFun ⁻¹' ((γ • ·) ⁻¹' A) = e ⁻¹' A' := by
    ext f
    have he : ShiftSpace.ofFun (e f) = γ • ShiftSpace.ofFun f := by
      ext γ'
      change e f γ' = f (γ⁻¹ * γ')
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    change γ • ShiftSpace.ofFun f ∈ A ↔ ShiftSpace.ofFun (e f) ∈ A
    rw [he]
  have hmap : Measure.map e (Measure.infinitePi (fun _ : Γ ↦ ν)) =
      Measure.infinitePi (fun _ : Γ ↦ ν) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : Γ ↦ ν) (Equiv.mulLeft γ)
  change Measure.infinitePi (fun _ : Γ ↦ ν) (ShiftSpace.ofFun ⁻¹' ((γ • ·) ⁻¹' A)) =
    Measure.infinitePi (fun _ : Γ ↦ ν) A'
  rw [hpre, ← e.map_apply A', hmap]

private lemma productMeasure_image_smul (ν : Measure S) [IsProbabilityMeasure ν] (γ : Γ)
    (A : Set (ShiftSpace Γ S)) :
    ShiftSpace.productMeasure Γ ν ((γ • ·) '' A) = ShiftSpace.productMeasure Γ ν A := by
  have himg : (γ • ·) '' A = (γ⁻¹ • ·) ⁻¹' A := by
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
      fun hx ↦ ⟨γ⁻¹ • x, hx, by simp⟩⟩
  rw [himg]
  exact productMeasure_preimage_smul ν γ⁻¹ A

private lemma image_smul_cylinder (γ : Γ) (s : Finset Γ) {B : Set (s → S)}
    (hB : MeasurableSet B) :
    ∃ B' : Set ((s.map (Equiv.mulLeft γ).toEmbedding : Finset Γ) → S), MeasurableSet B' ∧
      (γ • ·) '' (ShiftSpace.toFun ⁻¹' cylinder s B) =
        ShiftSpace.toFun ⁻¹' cylinder (s.map (Equiv.mulLeft γ).toEmbedding) B' := by
  let s' : Finset Γ := s.map (Equiv.mulLeft γ).toEmbedding
  let e : s ≃ s' :=
    { toFun := fun j ↦ ⟨γ * j.1, Finset.mem_map_equiv.mpr (by simp)⟩
      invFun := fun i ↦ ⟨γ⁻¹ * i.1, by simpa [s', Finset.mem_map_equiv] using i.2⟩
      left_inv := fun j ↦ Subtype.ext (inv_mul_cancel_left γ j.1)
      right_inv := fun i ↦ Subtype.ext (mul_inv_cancel_left γ i.1) }
  let ψ : (s' → S) → (s → S) := fun y j ↦ y (e j)
  have hψ : Measurable ψ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)
  refine ⟨ψ ⁻¹' B, hψ hB, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hres :
        ψ (s'.restrict (ShiftSpace.toFun (γ • y))) = s.restrict (ShiftSpace.toFun y) := by
      funext j
      change (γ • y) (γ * j.1) = y j.1
      simp
    change s'.restrict (ShiftSpace.toFun (γ • y)) ∈ ψ ⁻¹' B
    rw [mem_preimage, hres]
    exact hy
  · intro hx
    refine ⟨γ⁻¹ • x, ?_, by simp⟩
    have hres :
        s.restrict (ShiftSpace.toFun (γ⁻¹ • x)) = ψ (s'.restrict (ShiftSpace.toFun x)) := by
      funext j
      change (γ⁻¹ • x) j.1 = x (γ * j.1)
      simp
    change s.restrict (ShiftSpace.toFun (γ⁻¹ • x)) ∈ B
    rw [hres]
    exact hx

private lemma eventually_disjoint_map_mulLeft (s₁ s₂ : Finset Γ) :
    ∀ᶠ γ : Γ in cofinite, Disjoint s₁ (s₂.map (Equiv.mulLeft γ).toEmbedding) := by
  have hfin : ({γ : Γ | ¬ Disjoint s₁ (s₂.map (Equiv.mulLeft γ).toEmbedding)}).Finite := by
    refine ((s₁.finite_toSet.prod s₂.finite_toSet).image
      (fun p : Γ × Γ ↦ p.1 * p.2⁻¹)).subset ?_
    intro γ hγ
    rw [mem_ofPred_eq, Finset.not_disjoint_iff] at hγ
    rcases hγ with ⟨g, hg₁, hg₂⟩
    rw [Finset.mem_map_equiv] at hg₂
    exact ⟨(g, γ⁻¹ * g), ⟨hg₁, hg₂⟩, by simp⟩
  have hmem : {γ : Γ | Disjoint s₁ (s₂.map (Equiv.mulLeft γ).toEmbedding)} ∈ cofinite := by
    simpa only [compl_ofPred, not_not] using hfin.compl_mem_cofinite
  exact hmem

private lemma eventually_productMeasure_inter_smul_cylinder (ν : Measure S)
    [IsProbabilityMeasure ν] {C₁ C₂ : Set (Γ → S)}
    (hC₁ : C₁ ∈ measurableCylinders (fun _ : Γ ↦ S))
    (hC₂ : C₂ ∈ measurableCylinders (fun _ : Γ ↦ S)) :
    ∀ᶠ γ : Γ in cofinite,
      ShiftSpace.productMeasure Γ ν
          (ShiftSpace.toFun ⁻¹' C₁ ∩ (γ • ·) '' (ShiftSpace.toFun ⁻¹' C₂)) =
        ShiftSpace.productMeasure Γ ν (ShiftSpace.toFun ⁻¹' C₁) *
          ShiftSpace.productMeasure Γ ν (ShiftSpace.toFun ⁻¹' C₂) := by
  rcases (mem_measurableCylinders C₁).mp hC₁ with ⟨s₁, B₁, hB₁, rfl⟩
  rcases (mem_measurableCylinders C₂).mp hC₂ with ⟨s₂, B₂, hB₂, rfl⟩
  filter_upwards [eventually_disjoint_map_mulLeft s₁ s₂] with γ hdisj
  rcases image_smul_cylinder γ s₂ hB₂ with ⟨B₂', hB₂', hshift⟩
  rw [hshift]
  have hinter : ShiftSpace.productMeasure Γ ν
        (ShiftSpace.toFun ⁻¹' cylinder s₁ B₁ ∩
          ShiftSpace.toFun ⁻¹' cylinder (s₂.map (Equiv.mulLeft γ).toEmbedding) B₂') =
      ShiftSpace.productMeasure Γ ν (ShiftSpace.toFun ⁻¹' cylinder s₁ B₁) *
        ShiftSpace.productMeasure Γ ν
          (ShiftSpace.toFun ⁻¹' cylinder (s₂.map (Equiv.mulLeft γ).toEmbedding) B₂') :=
    infinitePi_inter_cylinder_of_disjoint ν hdisj hB₁ hB₂'
  rw [hinter, ← hshift, productMeasure_image_smul ν γ]

private lemma abs_measureReal_sub_le_measureReal_symmDiff {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B : Set α) :
    |μ.real A - μ.real B| ≤ μ.real (A ∆ B) := by
  have hle : ∀ X Y : Set α, μ.real X - μ.real Y ≤ μ.real (X ∆ Y) := fun X Y ↦ by
    have hμ : μ X ≤ μ Y + μ (X ∆ Y) :=
      (measure_mono (fun x hx ↦ by
        by_cases hy : x ∈ Y
        · exact Or.inl hy
        · exact Or.inr (Or.inl ⟨hx, hy⟩))).trans (measure_union_le _ _)
    have hne : μ Y + μ (X ∆ Y) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top μ Y, measure_ne_top μ _⟩
    have hr := ENNReal.toReal_mono hne hμ
    rw [ENNReal.toReal_add (measure_ne_top μ Y) (measure_ne_top μ _)] at hr
    linarith [show μ.real X = (μ X).toReal from rfl, show μ.real Y = (μ Y).toReal from rfl,
      show μ.real (X ∆ Y) = (μ (X ∆ Y)).toReal from rfl]
  rw [abs_sub_le_iff]
  exact ⟨hle A B, by rw [symmDiff_comm]; exact hle B A⟩

/-- For any group $\Gamma$ and any probability measure $\nu$ on a measurable space $S$, the
infinite product measure `ShiftSpace.productMeasure Γ ν` on `ShiftSpace Γ S` is strongly mixing
under the left shift action of $\Gamma$. -/
theorem isMeasureMixing_shiftSpace_productMeasure (ν : Measure S) [IsProbabilityMeasure ν] :
    IsMeasureMixing Γ (ShiftSpace Γ S) (ShiftSpace.productMeasure Γ ν) := by
  let μ : Measure (ShiftSpace Γ S) := ShiftSpace.productMeasure Γ ν
  refine ⟨inferInstance, fun A₁ A₂ hA₁ hA₂ ↦ ?_⟩
  have hreal : Tendsto (fun γ : Γ ↦ μ.real (A₁ ∩ (γ • ·) '' A₂)) cofinite
      (𝓝 (μ.real A₁ * μ.real A₂)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) :=
      ENNReal.ofReal_pos.mpr (by linarith)
    have hcov : ∃ D : Set (Set (Γ → S)), D.Countable ∧
        D ⊆ measurableCylinders (fun _ : Γ ↦ S) ∧
        Measure.infinitePi (fun _ : Γ ↦ ν) (⋃₀ D)ᶜ = 0 :=
      ⟨{Set.univ}, Set.countable_singleton _,
        Set.singleton_subset_iff.mpr (univ_mem_measurableCylinders _), by simp⟩
    obtain ⟨C₁, hC₁, hμC₁⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := Measure.infinitePi (fun _ : Γ ↦ ν)) isSetRing_measurableCylinders hcov
      generateFrom_measurableCylinders.symm (s := ShiftSpace.ofFun ⁻¹' A₁) hA₁ hδ
    obtain ⟨C₂, hC₂, hμC₂⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
      (μ := Measure.infinitePi (fun _ : Γ ↦ ν)) isSetRing_measurableCylinders hcov
      generateFrom_measurableCylinders.symm (s := ShiftSpace.ofFun ⁻¹' A₂) hA₂ hδ
    let D₁ : Set (ShiftSpace Γ S) := ShiftSpace.toFun ⁻¹' C₁
    let D₂ : Set (ShiftSpace Γ S) := ShiftSpace.toFun ⁻¹' C₂
    have hrC₁ : μ.real (A₁ ∆ D₁) < ε / 4 := by
      rw [symmDiff_comm]
      exact ENNReal.toReal_lt_of_lt_ofReal hμC₁
    have hrC₂ : μ.real (A₂ ∆ D₂) < ε / 4 := by
      rw [symmDiff_comm]
      exact ENNReal.toReal_lt_of_lt_ofReal hμC₂
    filter_upwards [eventually_productMeasure_inter_smul_cylinder ν hC₁ hC₂] with γ hγ
    rw [Real.dist_eq]
    have hγr : μ.real (D₁ ∩ (γ • ·) '' D₂) = μ.real D₁ * μ.real D₂ := by
      change (μ (D₁ ∩ (γ • ·) '' D₂)).toReal = (μ D₁).toReal * (μ D₂).toReal
      rw [hγ, ENNReal.toReal_mul]
    have hdiff_inter :
        |μ.real (A₁ ∩ (γ • ·) '' A₂) - μ.real (D₁ ∩ (γ • ·) '' D₂)| ≤
          μ.real (A₁ ∆ D₁) + μ.real (A₂ ∆ D₂) := by
      refine (abs_measureReal_sub_le_measureReal_symmDiff μ _ _).trans ?_
      have hsub : (A₁ ∩ (γ • ·) '' A₂) ∆ (D₁ ∩ (γ • ·) '' D₂) ⊆
          (A₁ ∆ D₁) ∪ (γ • ·) '' (A₂ ∆ D₂) := by
        intro x hx
        by_cases hx₁ : x ∈ A₁ ∆ D₁
        · exact Or.inl hx₁
        · right
          refine ⟨γ⁻¹ • x, ?_, by simp⟩
          have hmem : ∀ B : Set (ShiftSpace Γ S),
              x ∈ (γ • ·) '' B ↔ γ⁻¹ • x ∈ B := fun B ↦
            ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
              fun h ↦ ⟨γ⁻¹ • x, h, by simp⟩⟩
          simp only [mem_symmDiff, mem_inter_iff, hmem] at hx hx₁ ⊢
          tauto
      have hμ_le : μ ((A₁ ∩ (γ • ·) '' A₂) ∆ (D₁ ∩ (γ • ·) '' D₂)) ≤
          μ (A₁ ∆ D₁) + μ (A₂ ∆ D₂) := by
        calc μ ((A₁ ∩ (γ • ·) '' A₂) ∆ (D₁ ∩ (γ • ·) '' D₂))
            ≤ μ ((A₁ ∆ D₁) ∪ (γ • ·) '' (A₂ ∆ D₂)) := measure_mono hsub
          _ ≤ μ (A₁ ∆ D₁) + μ ((γ • ·) '' (A₂ ∆ D₂)) := measure_union_le _ _
          _ = μ (A₁ ∆ D₁) + μ (A₂ ∆ D₂) := by rw [productMeasure_image_smul ν γ]
      have := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hμ_le
      rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at this
    have hdiff_prod : |μ.real D₁ * μ.real D₂ - μ.real A₁ * μ.real A₂| ≤
        μ.real (A₁ ∆ D₁) + μ.real (A₂ ∆ D₂) := by
      have h1 : |μ.real D₁ - μ.real A₁| ≤ μ.real (A₁ ∆ D₁) := by
        rw [abs_sub_comm]; exact abs_measureReal_sub_le_measureReal_symmDiff μ A₁ D₁
      have h2 : |μ.real D₂ - μ.real A₂| ≤ μ.real (A₂ ∆ D₂) := by
        rw [abs_sub_comm]; exact abs_measureReal_sub_le_measureReal_symmDiff μ A₂ D₂
      have hA₁_nonneg : 0 ≤ μ.real A₁ := measureReal_nonneg
      have hD₂_nonneg : 0 ≤ μ.real D₂ := measureReal_nonneg
      have hA₁_le : μ.real A₁ ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := A₁))).trans_eq
          ENNReal.toReal_one
      have hD₂_le : μ.real D₂ ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := μ) (s := D₂))).trans_eq
          ENNReal.toReal_one
      calc |μ.real D₁ * μ.real D₂ - μ.real A₁ * μ.real A₂|
          = |(μ.real D₁ - μ.real A₁) * μ.real D₂ +
              μ.real A₁ * (μ.real D₂ - μ.real A₂)| := by ring_nf
        _ ≤ |(μ.real D₁ - μ.real A₁) * μ.real D₂| +
              |μ.real A₁ * (μ.real D₂ - μ.real A₂)| := abs_add_le _ _
        _ = |μ.real D₁ - μ.real A₁| * μ.real D₂ +
              μ.real A₁ * |μ.real D₂ - μ.real A₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hD₂_nonneg, abs_of_nonneg hA₁_nonneg]
        _ ≤ |μ.real D₁ - μ.real A₁| * 1 + 1 * |μ.real D₂ - μ.real A₂| := by gcongr
        _ ≤ μ.real (A₁ ∆ D₁) + μ.real (A₂ ∆ D₂) := by linarith
    calc |μ.real (A₁ ∩ (γ • ·) '' A₂) - μ.real A₁ * μ.real A₂|
        = |(μ.real (A₁ ∩ (γ • ·) '' A₂) - μ.real (D₁ ∩ (γ • ·) '' D₂)) +
            (μ.real D₁ * μ.real D₂ - μ.real A₁ * μ.real A₂)| := by rw [hγr]; ring_nf
      _ ≤ |μ.real (A₁ ∩ (γ • ·) '' A₂) - μ.real (D₁ ∩ (γ • ·) '' D₂)| +
            |μ.real D₁ * μ.real D₂ - μ.real A₁ * μ.real A₂| := abs_add_le _ _
      _ ≤ (μ.real (A₁ ∆ D₁) + μ.real (A₂ ∆ D₂)) +
            (μ.real (A₁ ∆ D₁) + μ.real (A₂ ∆ D₂)) := by gcongr
      _ < ε := by linarith
  have hofReal := (ENNReal.continuous_ofReal.tendsto (μ.real A₁ * μ.real A₂)).comp hreal
  have hlim : ENNReal.ofReal (μ.real A₁ * μ.real A₂) = μ A₁ * μ A₂ := by
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ A₁),
      ENNReal.ofReal_toReal (measure_ne_top μ A₂)]
  rw [hlim] at hofReal
  refine hofReal.congr fun γ ↦ ?_
  rw [Function.comp_apply, measureReal_def]
  exact ENNReal.ofReal_toReal (measure_ne_top μ _)

end InfinitePiMixing

/-- For any countable group $\Gamma$ and any compact second-countable Borel topological group $S$,
the full $\Gamma$-shift $(S^\Gamma, \Gamma)$ is unconditionally mixing. -/
theorem isMixing_shiftSpace {Γ S : Type*} [Group Γ] [Countable Γ] [Group S] [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [IsTopologicalGroup S] [CompactSpace S]
    [SecondCountableTopology S] : IsMixing Γ (ShiftSpace Γ S) := by
  have heq : ShiftSpace.productMeasure Γ (haarProbMeasure S) = haarProbMeasure (ShiftSpace Γ S) :=
    haarProbMeasure_shiftSpace_eq_infinitePi.symm
  exact (isMeasureMixing_shiftSpace_productMeasure (haarProbMeasure S)).congr heq

/-- For any countable group $\Gamma$ and any compact second-countable Borel topological additive
group $S$, the full $\Gamma$-shift $(S^\Gamma, \Gamma)$ is unconditionally mixing. -/
theorem isAddMixing_shiftSpace {Γ S : Type*} [Group Γ] [Countable Γ] [AddGroup S]
    [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] [IsTopologicalAddGroup S]
    [CompactSpace S] [SecondCountableTopology S] :
    IsAddMixing Γ (ShiftSpace Γ S) := by
  have heq : ShiftSpace.productMeasure Γ (addHaarProbMeasure S) =
      addHaarProbMeasure (ShiftSpace Γ S) :=
    addHaarProbMeasure_shiftSpace_eq_infinitePi.symm
  exact (isMeasureMixing_shiftSpace_productMeasure (addHaarProbMeasure S)).congr heq

end ShiftSpaceMixing

section MixingWitnesses

/-- A trivial action of an infinite type $\Gamma$ on a probability space $(X, \mu)$ possessing a
measurable set of strictly intermediate measure $0 < \mu(A) < 1$ is not mixing. -/
theorem not_isMeasureMixing_of_trivial_smul {Γ X : Type*} [Infinite Γ] [MeasurableSpace X]
    [SMul Γ X] (μ : Measure X) [IsProbabilityMeasure μ]
    (htriv : ∀ (γ : Γ) (x : X), γ • x = x) {A : Set X} (hA : MeasurableSet A)
    (hpos : 0 < μ A) (hlt : μ A < 1) : ¬ IsMeasureMixing Γ X μ := by
  intro hmix
  have hconst : (fun γ : Γ ↦ μ (A ∩ (γ • ·) '' A)) = fun _ ↦ μ A := by
    funext γ
    have himg : (γ • ·) '' A = A := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
        dsimp only at hyx; rw [htriv γ y] at hyx; exact hyx ▸ hy,
        fun hx ↦ ⟨x, hx, htriv γ x⟩⟩
    rw [himg, inter_self]
  have htend : Tendsto (fun _ : Γ ↦ μ A) cofinite (𝓝 (μ A * μ A)) := by
    simpa only [hconst] using hmix.2 A A hA hA
  have heq : μ A = μ A * μ A := tendsto_nhds_unique tendsto_const_nhds htend
  have hlt' : μ A * μ A < 1 * μ A :=
    ENNReal.mul_lt_mul_left hpos.ne' (measure_ne_top μ A) hlt
  rw [one_mul, ← heq] at hlt'
  exact lt_irrefl _ hlt'

private lemma not_isMeasureMixing_of_finite_nontrivial_eq_singleton {Γ X : Type*} [Infinite Γ]
    [Finite X] [Nontrivial X] [MeasurableSpace X] [MeasurableSingletonClass X] [SMul Γ X]
    (μ : Measure X) [IsProbabilityMeasure μ] (htriv : ∀ (γ : Γ) (x : X), γ • x = x)
    (x₀ : X) (hconst : ∀ x : X, μ {x} = μ {x₀}) : ¬ IsMeasureMixing Γ X μ := by
  have : Fintype X := Fintype.ofFinite X
  have hsum : (Fintype.card X : ℝ≥0∞) * μ {x₀} = 1 := by
    have h1 : μ Set.univ = ∑ x : X, μ {x} := by
      rw [← Set.iUnion_of_singleton (α := X),
        measure_iUnion (fun x y hxy ↦ disjoint_singleton.mpr hxy)
          (fun _ ↦ measurableSet_singleton _), tsum_fintype]
    simp only [measure_univ, hconst] at h1
    simpa [Finset.sum_const, nsmul_eq_mul] using h1.symm
  have hcard_gt : 1 < Fintype.card X := Fintype.one_lt_card
  have hpos : 0 < μ {x₀} := by
    by_contra h0
    have hz : μ {x₀} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [hz, mul_zero] at hsum
    exact zero_ne_one hsum
  have hlt : μ {x₀} < 1 := by
    have h2 : (2 : ℝ≥0∞) ≤ Fintype.card X := by exact_mod_cast hcard_gt
    by_contra hge
    have h1le : 1 ≤ μ {x₀} := not_lt.mp hge
    have hle : (2 : ℝ≥0∞) * 1 ≤ (Fintype.card X : ℝ≥0∞) * μ {x₀} :=
      mul_le_mul' h2 h1le
    rw [mul_one, hsum] at hle
    exact absurd hle (by norm_num)
  exact not_isMeasureMixing_of_trivial_smul μ htriv (measurableSet_singleton x₀) hpos hlt

/-- A trivial action of an infinite type $\Gamma$ on a finite nontrivial compact Hausdorff
topological group $X$ is not mixing. -/
theorem not_isMixing_of_trivial_smul {Γ X : Type*} [Infinite Γ] [Finite X] [Nontrivial X]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [Group X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [SMul Γ X] (htriv : ∀ (γ : Γ) (x : X), γ • x = x) :
    ¬ IsMixing Γ X :=
  not_isMeasureMixing_of_finite_nontrivial_eq_singleton (haarProbMeasure X) htriv 1
    (fun x ↦ Measure.haar_singleton (haarProbMeasure X) x)

/-- A trivial action of an infinite type $\Gamma$ on a finite nontrivial compact Hausdorff
topological additive group $X$ is not mixing. -/
theorem not_isAddMixing_of_trivial_smul {Γ X : Type*} [Infinite Γ] [Finite X] [Nontrivial X]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [AddGroup X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [SMul Γ X] (htriv : ∀ (γ : Γ) (x : X), γ • x = x) :
    ¬ IsAddMixing Γ X :=
  not_isMeasureMixing_of_finite_nontrivial_eq_singleton (addHaarProbMeasure X) htriv 0
    (fun x ↦ Measure.addHaar_singleton (addHaarProbMeasure X) x)

/-- Positive nontrivial witness: the full $\mathbb{Z}$-shift on
$(\mathbb{Z}/2\mathbb{Z})^\mathbb{Z}$ is mixing. -/
theorem isAddMixing_shiftSpace_int_zmod2 :
    @IsAddMixing (Multiplicative ℤ) (ShiftSpace (Multiplicative ℤ) (ZMod 2)) _ _
      (@ShiftSpace.instBorelSpace _ _
        ((Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance) _ _ _ _) _ _ _ _ := by
  have : Countable (Multiplicative ℤ) :=
    (Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance
  exact isAddMixing_shiftSpace

/-- Positive nontrivial witness: the full $\mathbb{Z}$-shift on $\mathbb{T}^\mathbb{Z}$ (where
$\mathbb{T}$ is the unit circle) is mixing. -/
theorem isMixing_shiftSpace_int_circle :
    @IsMixing (Multiplicative ℤ) (ShiftSpace (Multiplicative ℤ) Circle) _ _
      (@ShiftSpace.instBorelSpace _ _
        ((Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance) _ _ _ _) _ _ _ _ := by
  have : Countable (Multiplicative ℤ) :=
    (Equiv.countable_iff Multiplicative.toAdd).mpr inferInstance
  exact isMixing_shiftSpace

/-- Negative nontrivial witness: $\mathbb{Z}/2\mathbb{Z}$ equipped with the trivial action of
$\mathbb{Z}$ is not mixing. -/
theorem not_isAddMixing_zmod2_trivial :
    ¬ @IsAddMixing (Multiplicative ℤ) (ZMod 2) _ _ _ _ _ _ ⟨fun _ x ↦ x⟩ :=
  @not_isAddMixing_of_trivial_smul (Multiplicative ℤ) (ZMod 2) _ _ _ _ _ _ _ _ _ _
    ⟨fun _ x ↦ x⟩ (fun _ _ ↦ rfl)

end MixingWitnesses

end Dynamics
