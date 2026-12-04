module

public import PaperLib.Topology.Category.DirectedInverseLimit
public import PaperLib.Topology.Coarse.HigsonFunction
public import PaperLib.Topology.Compactification.Basic
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Topology.Maps.Proper
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.UrysohnsLemma

/-!
# Gelfand Compactifications, Corona Quotients, and Metrizability

This module develops the Gelfand compactification
$\Delta(A) = \mathrm{characterSpace}\ \mathbb{C}\ A$
of a norm-closed unital $C^*$-subalgebra $A \subseteq C_b(X, \mathbb{C})$, separation criteria for
Hausdorff compactifications, coarse corona quotient identifications, inclusion and pullback
functoriality, and second-countability / metrizability transfer for compactifications and
countable inverse limits.

## Main declarations

- **Core & extension**: `TopologicalSpace.GelfandCompactification`,
  `TopologicalSpace.gelfandEvalMap`, `TopologicalSpace.gelfandUnit`,
  `TopologicalSpace.gelfandRemainder`, `TopologicalSpace.gelfandExtension`,
  `TopologicalSpace.denseRange_gelfandUnit`,
  `TopologicalSpace.eq_gelfandExtension_of_comp_gelfandUnit`,
  `TopologicalSpace.mem_iff_exists_continuous_extension`.
- **Separation & Hausdorff compactifications**: `TopologicalSpace.isInducing_gelfandUnit`,
  `TopologicalSpace.injective_gelfandUnit`,
  `TopologicalSpace.isHausdorffCompactification_gelfandUnit`,
  `TopologicalSpace.gelfandHausdorffCompactification`,
  `TopologicalSpace.isHausdorffCompactification_gelfandUnit_of_coarseVanishingIdeal`,
  `TopologicalSpace.isHausdorffCompactification_gelfandUnit_higson`.
- **Corona & quotient**: `TopologicalSpace.isOpen_range_gelfandUnit`,
  `TopologicalSpace.isClosed_gelfandRemainder`, `TopologicalSpace.isCompact_gelfandRemainder`,
  `TopologicalSpace.tendsto_cocompact_zero_iff_eq_zero_on_gelfandRemainder`,
  `TopologicalSpace.vanishesAtCoarseInfinity_iff_eq_zero_on_gelfandRemainder`,
  `TopologicalSpace.quotientCharacterSpaceHomeomorph`,
  `TopologicalSpace.gelfandRemainderHomeomorph`.
- **Functoriality**: `TopologicalSpace.gelfandInclusionMap`,
  `TopologicalSpace.surjective_gelfandInclusionMap`, `TopologicalSpace.gelfandInclusionHom`,
  `TopologicalSpace.gelfandInclusionRemainderMap`, `TopologicalSpace.gelfandPullbackStarAlgHom`,
  `TopologicalSpace.gelfandCompactificationMap`,
  `TopologicalSpace.range_gelfandCompactificationMap`,
  `TopologicalSpace.injective_gelfandCompactificationMap`,
  `TopologicalSpace.isClosedEmbedding_gelfandCompactificationMap`.
- **Metrizability**: `TopologicalSpace.secondCountableTopology_of_continuous_surjective`,
  `TopologicalSpace.metrizableSpace_of_continuous_surjective`,
  `TopologicalSpace.metrizableSpace_of_iUnion_secondCountable`,
  `TopologicalSpace.IsHausdorffCompactification.metrizableSpace_of_remainder`,
  `TopologicalSpace.IsHausdorffCompactification.secondCountableTopology_of_remainder`,
  `Topology.DirectedInverseLimit.instSecondCountableTopology_nat`,
  `Topology.DirectedInverseLimit.metrizableSpace_directedInverseLimit_nat`.
-/

public section

open Filter Function Set Topology WeakDual
open scoped BoundedContinuousFunction

universe u v w

namespace TopologicalSpace

/-! ### 1. Gelfand compactification, unit map, remainder, and extension isomorphism -/

section Core

variable {X : Type u} [TopologicalSpace X]

/-- The **Gelfand compactification** $\Delta(A) = \mathrm{characterSpace}\ \mathbb{C}\ A$
associated with a $C^*$-subalgebra $A \subseteq C_b(X, \mathbb{C})$, equipped with the
weak-$\star$ topology. When `A` is norm-closed, `GelfandCompactification A` is automatically compact
and Hausdorff. -/
abbrev GelfandCompactification (A : StarSubalgebra ℂ (X →ᵇ ℂ)) : Type u :=
  WeakDual.characterSpace ℂ A

/-- Point evaluation at `x : X` as a character in `GelfandCompactification A`, bundled as a
continuous map `C(X, GelfandCompactification A)`. -/
noncomputable def gelfandEvalMap (A : StarSubalgebra ℂ (X →ᵇ ℂ)) :
    C(X, GelfandCompactification A) where
  toFun x :=
    ⟨StrongDual.toWeakDual
      (({ toFun := fun f ↦ (f : X →ᵇ ℂ) x
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl } : A →ₗ[ℂ] ℂ).mkContinuous 1 fun f ↦ by
            change ‖(f : X →ᵇ ℂ) x‖ ≤ 1 * ‖(f : X →ᵇ ℂ)‖
            simpa only [one_mul] using (f : X →ᵇ ℂ).norm_coe_le_norm x),
      by
        rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
        exact ⟨rfl, fun _ _ ↦ rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact WeakDual.continuous_of_continuous_eval fun f ↦ (f : X →ᵇ ℂ).continuous

/-- Definitional unfolding of `TopologicalSpace.gelfandEvalMap`. -/
theorem gelfandEvalMap_def (A : StarSubalgebra ℂ (X →ᵇ ℂ)) (x : X) (f : A) :
    gelfandEvalMap A x f = (f : X →ᵇ ℂ) x := by rfl

@[simp, grind =]
theorem gelfandEvalMap_apply_apply (A : StarSubalgebra ℂ (X →ᵇ ℂ)) (x : X) (f : A) :
    gelfandEvalMap A x f = (f : X →ᵇ ℂ) x := by rfl

/-- The canonical evaluation unit map `gelfandUnit A : X → GelfandCompactification A` sending
`x : X` to evaluation at `x`. -/
noncomputable def gelfandUnit (A : StarSubalgebra ℂ (X →ᵇ ℂ)) : X → GelfandCompactification A :=
  gelfandEvalMap A

/-- Definitional unfolding of `TopologicalSpace.gelfandUnit`. -/
theorem gelfandUnit_def (A : StarSubalgebra ℂ (X →ᵇ ℂ)) :
    gelfandUnit A = gelfandEvalMap A := by rfl

/-- Pointwise evaluation of `gelfandUnit A` agrees with `gelfandEvalMap A`. -/
theorem gelfandUnit_apply (A : StarSubalgebra ℂ (X →ᵇ ℂ)) (x : X) :
    gelfandUnit A x = gelfandEvalMap A x := by rfl

@[simp, grind =]
theorem gelfandUnit_apply_apply (A : StarSubalgebra ℂ (X →ᵇ ℂ)) (x : X) (f : A) :
    gelfandUnit A x f = (f : X →ᵇ ℂ) x := by rfl

/-- The canonical unit map `TopologicalSpace.gelfandUnit A` is continuous. -/
@[continuity, fun_prop]
theorem continuous_gelfandUnit (A : StarSubalgebra ℂ (X →ᵇ ℂ)) : Continuous (gelfandUnit A) :=
  (gelfandEvalMap A).continuous

/-- The remainder (corona) $\Delta(A) \setminus \eta_A(X)$ of the Gelfand compactification of
`A`. -/
noncomputable def gelfandRemainder (A : StarSubalgebra ℂ (X →ᵇ ℂ)) :
    Set (GelfandCompactification A) :=
  compactificationRemainder (gelfandUnit A)

/-- Definitional unfolding of `TopologicalSpace.gelfandRemainder`. -/
theorem gelfandRemainder_def (A : StarSubalgebra ℂ (X →ᵇ ℂ)) :
    gelfandRemainder A = compactificationRemainder (gelfandUnit A) := by rfl

@[simp, grind =]
theorem mem_gelfandRemainder_iff (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    {ω : GelfandCompactification A} :
    ω ∈ gelfandRemainder A ↔ ω ∉ Set.range (gelfandUnit A) :=
  Iff.rfl

/-- No point in the image of `gelfandUnit A` belongs to `gelfandRemainder A`. -/
theorem gelfandUnit_notMem_gelfandRemainder (A : StarSubalgebra ℂ (X →ᵇ ℂ)) (x : X) :
    gelfandUnit A x ∉ gelfandRemainder A := by
  rw [gelfandRemainder_def]
  exact apply_notMem_compactificationRemainder (gelfandUnit A) x

section Closed

variable (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]

/-- The **Gelfand extension isomorphism**
`A ≃⋆ₐ[ℂ] C(GelfandCompactification A, ℂ)`, given by `gelfandStarTransform A`. -/
noncomputable def gelfandExtension : A ≃⋆ₐ[ℂ] C(GelfandCompactification A, ℂ) :=
  gelfandStarTransform A

/-- Definitional unfolding of `TopologicalSpace.gelfandExtension`. -/
theorem gelfandExtension_def : gelfandExtension A = gelfandStarTransform A := by rfl

@[simp, grind =]
theorem gelfandExtension_apply (f : A) (ω : GelfandCompactification A) :
    gelfandExtension A f ω = ω f := by rfl

/-- Evaluating `gelfandExtension A f` on `gelfandUnit A x` recovers `(f : X →ᵇ ℂ) x`. -/
@[grind =]
theorem gelfandExtension_gelfandUnit (f : A) (x : X) :
    gelfandExtension A f (gelfandUnit A x) = (f : X →ᵇ ℂ) x := by
  rw [gelfandExtension_apply, gelfandUnit_apply_apply]

/-- Composition of `gelfandExtension A f` with `gelfandUnit A` recovers `f` pointwise on `X`. -/
theorem gelfandExtension_comp_gelfandUnit (f : A) :
    (gelfandExtension A f : GelfandCompactification A → ℂ) ∘ gelfandUnit A = (f : X →ᵇ ℂ) := by
  ext x
  exact gelfandExtension_gelfandUnit A f x

@[simp, grind =]
theorem gelfandExtension_symm_gelfandUnit (g : C(GelfandCompactification A, ℂ)) (x : X) :
    ((gelfandExtension A).symm g : X →ᵇ ℂ) x = g (gelfandUnit A x) := by
  have h := congrArg (fun k : C(GelfandCompactification A, ℂ) ↦ k (gelfandUnit A x))
    ((gelfandExtension A).apply_symm_apply g)
  simpa only [gelfandExtension_gelfandUnit] using h

/-- The Gelfand extension map `gelfandExtension A` is an isometry. -/
theorem isometry_gelfandExtension : Isometry (gelfandExtension A) :=
  StarAlgEquiv.isometry (gelfandExtension A)

/-- The Gelfand extension map `gelfandExtension A` preserves norms. -/
theorem norm_gelfandExtension (f : A) : ‖gelfandExtension A f‖ = ‖f‖ :=
  StarAlgEquiv.norm_map (gelfandExtension A) f

/-- For every norm-closed unital $C^*$-subalgebra `A` of `X →ᵇ ℂ`, the evaluation unit
`gelfandUnit A` has dense range in `GelfandCompactification A`. -/
theorem denseRange_gelfandUnit : DenseRange (gelfandUnit A) := by
  rw [DenseRange, dense_iff_closure_eq]
  by_contra hne
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : GelfandCompactification A,
      ω₀ ∉ closure (Set.range (gelfandUnit A)) := by
    by_contra! hall
    exact hne (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨g₀, hg₀_cl, hg₀_ω₀, -⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_singleton
      (Set.disjoint_singleton_right.mpr hω₀)
  let g : C(GelfandCompactification A, ℂ) :=
    ⟨fun ω ↦ (g₀ ω : ℂ), Complex.continuous_ofReal.comp g₀.continuous⟩
  let f : A := (gelfandExtension A).symm g
  have hf_zero : f = 0 := by
    apply Subtype.ext
    ext x
    have hx : gelfandUnit A x ∈ closure (Set.range (gelfandUnit A)) :=
      subset_closure (Set.mem_range_self x)
    have hg0x : g₀ (gelfandUnit A x) = 0 := hg₀_cl hx
    calc
      (f : X →ᵇ ℂ) x = g (gelfandUnit A x) := gelfandExtension_symm_gelfandUnit A g x
      _ = (g₀ (gelfandUnit A x) : ℂ) := rfl
      _ = 0 := by simp [hg0x]
  have hg_zero : g = 0 := by
    have h0 := congrArg (gelfandExtension A) hf_zero
    simpa [f] using h0
  have hg_ω₀ : g ω₀ = 1 := by
    change (g₀ ω₀ : ℂ) = 1
    simp [hg₀_ω₀ (Set.mem_singleton ω₀)]
  have hg_ω₀_zero : g ω₀ = 0 := by simp [hg_zero]
  exact one_ne_zero (hg_ω₀.symm.trans hg_ω₀_zero)

variable {A}

/-- Any continuous function on `GelfandCompactification A` extending `f : A` along `gelfandUnit A`
equals `gelfandExtension A f`. -/
theorem eq_gelfandExtension_of_comp_gelfandUnit {f : A}
    {g : C(GelfandCompactification A, ℂ)}
    (h : (g : GelfandCompactification A → ℂ) ∘ gelfandUnit A = (f : X →ᵇ ℂ)) :
    g = gelfandExtension A f := by
  apply DFunLike.coe_injective
  refine g.continuous.ext_on (denseRange_gelfandUnit A) (gelfandExtension A f).continuous ?_
  rintro _ ⟨x, rfl⟩
  exact (congrFun h x).trans (gelfandExtension_gelfandUnit A f x).symm

/-- Pointwise variant of `TopologicalSpace.eq_gelfandExtension_of_comp_gelfandUnit`. -/
theorem eq_gelfandExtension_of_forall_gelfandUnit {f : A}
    {g : C(GelfandCompactification A, ℂ)}
    (h : ∀ x : X, g (gelfandUnit A x) = (f : X →ᵇ ℂ) x) :
    g = gelfandExtension A f :=
  eq_gelfandExtension_of_comp_gelfandUnit (funext h)

variable (A)

/-- **Universal extension characterization**: a bounded continuous function `f : X →ᵇ ℂ`
belongs to `A` if and only if it extends continuously across `gelfandUnit A` to
`GelfandCompactification A`. -/
theorem mem_iff_exists_continuous_extension (f : X →ᵇ ℂ) :
    f ∈ A ↔
      ∃ g : C(GelfandCompactification A, ℂ),
        (g : GelfandCompactification A → ℂ) ∘ gelfandUnit A = f := by
  refine ⟨fun hf ↦ ⟨gelfandExtension A ⟨f, hf⟩, gelfandExtension_comp_gelfandUnit A ⟨f, hf⟩⟩, ?_⟩
  rintro ⟨g, hg⟩
  have heq : ((gelfandExtension A).symm g : X →ᵇ ℂ) = f := by
    ext x
    calc
      ((gelfandExtension A).symm g : X →ᵇ ℂ) x = g (gelfandUnit A x) :=
        gelfandExtension_symm_gelfandUnit A g x
      _ = f x := congrFun hg x
  exact heq ▸ ((gelfandExtension A).symm g).2

/-- Pointwise variant of `TopologicalSpace.mem_iff_exists_continuous_extension`. -/
theorem mem_iff_exists_forall_continuous_extension (f : X →ᵇ ℂ) :
    f ∈ A ↔ ∃ g : C(GelfandCompactification A, ℂ), ∀ x : X, g (gelfandUnit A x) = f x := by
  rw [mem_iff_exists_continuous_extension]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrFun hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, funext hg⟩⟩

end Closed

end Core

/-! ### 2. Point-closed separation, Hausdorff compactification, and coarse criteria -/

section Separation

variable {X : Type u} [TopologicalSpace X]

/-- If `A` separates points from closed sets (equivalently, every open neighborhood of `x` admits
`f ∈ A` with `f x = 1` and `f = 0` outside the neighborhood), then `gelfandUnit A` is
topologically inducing. -/
theorem isInducing_gelfandUnit (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    IsInducing (gelfandUnit A) := by
  rw [isInducing_iff_nhds]
  intro x
  refine le_antisymm ((continuous_gelfandUnit A).tendsto x).le_comap ?_
  intro U hU
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hV_open, hxV⟩
  obtain ⟨f, hfA, hfx, hfV⟩ := hsep x V hV_open hxV
  let W : Set (GelfandCompactification A) := {ω | ω ⟨f, hfA⟩ ≠ 0}
  have hW_open : IsOpen W :=
    isOpen_ne.preimage (gelfandTransform ℂ A ⟨f, hfA⟩).continuous
  have hxW : gelfandUnit A x ∈ W := by
    change gelfandUnit A x ⟨f, hfA⟩ ≠ 0
    rw [gelfandUnit_apply_apply, hfx]
    exact one_ne_zero
  refine mem_comap.mpr ⟨W, hW_open.mem_nhds hxW, fun z hz ↦ hVU ?_⟩
  by_contra hzV
  exact hz (by rw [gelfandUnit_apply_apply]; exact hfV z hzV)

/-- On a `T0Space`, point-closed separation by `A` makes `gelfandUnit A` injective. -/
theorem injective_gelfandUnit [T0Space X] (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    Function.Injective (gelfandUnit A) :=
  (isInducing_gelfandUnit A hsep).injective

/-- On a `T0Space`, point-closed separation by `A` makes `gelfandUnit A` a topological
embedding. -/
theorem isEmbedding_gelfandUnit [T0Space X] (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    IsEmbedding (gelfandUnit A) :=
  ⟨isInducing_gelfandUnit A hsep, injective_gelfandUnit A hsep⟩

/-- On a `T0Space`, point-closed separation by a norm-closed $C^*$-subalgebra `A` makes
`gelfandUnit A` a dense topological embedding. -/
theorem isDenseEmbedding_gelfandUnit [T0Space X] (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    IsDenseEmbedding (gelfandUnit A) :=
  { isInducing_gelfandUnit A hsep with
    injective := injective_gelfandUnit A hsep
    dense := denseRange_gelfandUnit A }

/-- **Gelfand Hausdorff compactification theorem**: if `X` is `T₀` and `A` is a norm-closed
$C^*$-subalgebra of `X →ᵇ ℂ` separating points from closed sets, then `gelfandUnit A` is a
Hausdorff compactification of `X`. -/
theorem isHausdorffCompactification_gelfandUnit [T0Space X] (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    IsHausdorffCompactification (gelfandUnit A) :=
  ⟨inferInstance, inferInstance, isDenseEmbedding_gelfandUnit A hsep⟩

/-- The Gelfand compactification packaged as a bundled `TopologicalSpace.HausdorffCompactification
X`. -/
noncomputable def gelfandHausdorffCompactification [T0Space X] (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    HausdorffCompactification X :=
  HausdorffCompactification.ofIsHausdorffCompactification
    (isHausdorffCompactification_gelfandUnit A hsep)

/-- Definitional unfolding of `TopologicalSpace.gelfandHausdorffCompactification`. -/
theorem gelfandHausdorffCompactification_def [T0Space X] (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    gelfandHausdorffCompactification A hsep =
      HausdorffCompactification.ofIsHausdorffCompactification
        (isHausdorffCompactification_gelfandUnit A hsep) := by
  rfl

/-- Canonical homeomorphism identifying the carrier of `gelfandHausdorffCompactification A hsep`
with `GelfandCompactification A`. -/
noncomputable def gelfandHausdorffCompactificationHomeomorph [T0Space X]
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    gelfandHausdorffCompactification A hsep ≃ₜ GelfandCompactification A := by
  rw [gelfandHausdorffCompactification_def]
  exact Homeomorph.refl _

@[simp, grind =]
theorem gelfandHausdorffCompactificationHomeomorph_emb [T0Space X]
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) (x : X) :
    gelfandHausdorffCompactificationHomeomorph A hsep
        ((gelfandHausdorffCompactification A hsep).emb x) =
      gelfandUnit A x := by
  rfl

@[simp, grind =]
theorem gelfandHausdorffCompactificationHomeomorph_symm_gelfandUnit [T0Space X]
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) (x : X) :
    (gelfandHausdorffCompactificationHomeomorph A hsep).symm (gelfandUnit A x) =
      (gelfandHausdorffCompactification A hsep).emb x := by
  rfl

/-- Monotonicity of point-closed separation under subalgebra inclusion `A₁ ≤ A₂`. -/
theorem pointClosedSeparation_mono {A₁ A₂ : StarSubalgebra ℂ (X →ᵇ ℂ)} (h : A₁ ≤ A₂)
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A₁, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A₂, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0 := by
  intro x U hU hx
  obtain ⟨f, hfA₁, hfx, hfU⟩ := hsep x U hU hx
  exact ⟨f, h hfA₁, hfx, hfU⟩

/-- On a locally compact Hausdorff proper coarse space, any subalgebra containing
$C_0^{\mathcal{E}}(X, \mathbb{C})$ satisfies point-closed separation. -/
theorem pointClosedSeparation_of_coarseVanishingIdeal_subset
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [LocallyCompactSpace X] [T2Space X]
    [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A) :
    ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0 := by
  intro x U hU hx
  obtain ⟨θ, hθ_van, _, hθx, hθU, _⟩ :=
    CoarseSpace.exists_vanishesAtCoarseInfinity_one_zero_complex
      isCompact_singleton hU (Set.singleton_subset_iff.mpr hx)
  exact ⟨θ, hsub hθ_van, hθx x (Set.mem_singleton x), hθU⟩

/-- On a locally compact Hausdorff proper coarse space, every closed $C^*$-subalgebra `A` of
`X →ᵇ ℂ` containing $C_0^{\mathcal{E}}(X, \mathbb{C})$ yields a Hausdorff compactification via
`gelfandUnit A`. -/
theorem isHausdorffCompactification_gelfandUnit_of_coarseVanishingIdeal
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A) :
    IsHausdorffCompactification (gelfandUnit A) :=
  isHausdorffCompactification_gelfandUnit A
    (pointClosedSeparation_of_coarseVanishingIdeal_subset A hsub)

end Separation

/-- The Higson $C^*$-subalgebra `CoarseSpace.higsonStarSubalgebra X` of a locally compact
Hausdorff proper coarse space induces a Hausdorff compactification `gelfandUnit` (the **Higson
compactification**). -/
theorem isHausdorffCompactification_gelfandUnit_higson (X : Type u) [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X] :
    IsHausdorffCompactification (gelfandUnit (CoarseSpace.higsonStarSubalgebra X)) :=
  isHausdorffCompactification_gelfandUnit_of_coarseVanishingIdeal
    (CoarseSpace.higsonStarSubalgebra X)
    (CoarseSpace.coarseVanishingIdeal_subset_higsonSubalgebra X ℂ)

/-! ### 3. Local compactness, corona vanishing, and quotient character space -/

section Corona

variable {X : Type u} [TopologicalSpace X]

/-- When `X` is locally compact, the image of `gelfandUnit A` is open in
`GelfandCompactification A`. -/
theorem isOpen_range_gelfandUnit [T0Space X] [LocallyCompactSpace X]
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    IsOpen (Set.range (gelfandUnit A)) :=
  (isHausdorffCompactification_gelfandUnit A hsep).isOpen_range_iff_locallyCompactSpace.mpr
    inferInstance

/-- When `X` is locally compact, `gelfandRemainder A` is closed in `GelfandCompactification A`. -/
theorem isClosed_gelfandRemainder [T0Space X] [LocallyCompactSpace X]
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    IsClosed (gelfandRemainder A) := by
  rw [gelfandRemainder_def]
  exact
    (isHausdorffCompactification_gelfandUnit A hsep).locallyCompactSpace_iff_isClosed_remainder.mp
      inferInstance

/-- When `X` is locally compact, `gelfandRemainder A` is compact in `GelfandCompactification A`.
-/
theorem isCompact_gelfandRemainder [T0Space X] [LocallyCompactSpace X]
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    (hsep : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) :
    IsCompact (gelfandRemainder A) := by
  rw [gelfandRemainder_def]
  have hι := isHausdorffCompactification_gelfandUnit A hsep
  exact hι.isCompact_remainder_iff_locallyCompactSpace.mpr inferInstance

/-- **Topological corona vanishing criterion**: for any Hausdorff Gelfand compactification,
`f : A` tends to `0` along `Filter.cocompact X` if and only if `gelfandExtension A f` vanishes on
`gelfandRemainder A`. -/
theorem tendsto_cocompact_zero_iff_eq_zero_on_gelfandRemainder
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    (hι : IsHausdorffCompactification (gelfandUnit A)) (f : A) :
    Tendsto (f : X → ℂ) (Filter.cocompact X) (𝓝 0) ↔
      ∀ ω ∈ gelfandRemainder A, gelfandExtension A f ω = 0 := by
  constructor
  · intro htend ω hω
    by_contra hne
    have hε : 0 < ‖ω f‖ / 2 := half_pos (norm_pos_iff.mpr hne)
    obtain ⟨K, hKc, hK⟩ := (Filter.hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).mp
      htend (‖ω f‖ / 2) hε
    have himg_closed : IsClosed (gelfandUnit A '' K) :=
      (hKc.image (continuous_gelfandUnit A)).isClosed
    let V : Set (GelfandCompactification A) :=
      (gelfandUnit A '' K)ᶜ ∩ {ξ | ‖ω f‖ / 2 < ‖gelfandExtension A f ξ‖}
    have hV_open : IsOpen V :=
      himg_closed.isOpen_compl.inter
        (isOpen_lt continuous_const (gelfandExtension A f).continuous.norm)
    have hωV : ω ∈ V := by
      refine ⟨?_, ?_⟩
      · rintro ⟨x, _, hEq⟩
        exact (mem_gelfandRemainder_iff A).mp hω ⟨x, hEq⟩
      · change ‖ω f‖ / 2 < ‖gelfandExtension A f ω‖
        rw [gelfandExtension_apply]
        exact half_lt_self (norm_pos_iff.mpr hne)
    obtain ⟨_, ⟨hxV_left, hxV_right⟩, x, rfl⟩ :=
      hι.denseRange.inter_open_nonempty V hV_open ⟨ω, hωV⟩
    have hxK : x ∉ K := fun hx ↦ hxV_left ⟨x, hx, rfl⟩
    have hlt : ‖(f : X →ᵇ ℂ) x‖ < ‖ω f‖ / 2 := by
      simpa [Metric.mem_ball, dist_zero_right] using hK x hxK
    have hgt : ‖ω f‖ / 2 < ‖(f : X →ᵇ ℂ) x‖ := by
      simpa [gelfandExtension_gelfandUnit] using hxV_right
    exact (lt_asymm hlt hgt).elim
  · intro hvan
    refine (Filter.hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).mpr fun ε hε ↦ ?_
    let g := gelfandExtension A f
    let Kg : Set (GelfandCompactification A) := {ω | ε ≤ ‖g ω‖}
    have hKg_compact : IsCompact Kg :=
      (isClosed_le continuous_const g.continuous.norm).isCompact
    have hKg_range : Kg ⊆ Set.range (gelfandUnit A) := by
      intro ω hω
      by_contra hrem
      have h0 : g ω = 0 := hvan ω hrem
      have hle : ε ≤ ‖g ω‖ := hω
      rw [h0, norm_zero] at hle
      exact hε.not_ge hle
    let K : Set X := gelfandUnit A ⁻¹' Kg
    have hK_img : gelfandUnit A '' K = Kg := Set.image_preimage_eq_iff.mpr hKg_range
    have hK_compact : IsCompact K := by
      rw [hι.isEmbedding.isInducing.isCompact_iff, hK_img]
      exact hKg_compact
    refine ⟨K, hK_compact, fun x hxK ↦ ?_⟩
    have hlt : ‖g (gelfandUnit A x)‖ < ε := not_le.mp hxK
    simpa [Metric.mem_ball, dist_zero_right, g, gelfandExtension_gelfandUnit] using hlt

/-- **Coarse corona vanishing characterization**: on a locally compact Hausdorff proper coarse
space, for any closed $C^*$-subalgebra `A` containing $C_0^{\mathcal{E}}(X, \mathbb{C})$, an
element `f : A` vanishes at coarse infinity if and only if `gelfandExtension A f` vanishes on
`gelfandRemainder A`. -/
theorem vanishesAtCoarseInfinity_iff_eq_zero_on_gelfandRemainder
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A) (f : A) :
    CoarseSpace.VanishesAtCoarseInfinity (f : X →ᵇ ℂ) ↔
      ∀ ω ∈ gelfandRemainder A, gelfandExtension A f ω = 0 := by
  rw [CoarseSpace.IsProperCoarseSpace.vanishesAtCoarseInfinity_iff_tendsto_cocompact]
  exact tendsto_cocompact_zero_iff_eq_zero_on_gelfandRemainder A
    (isHausdorffCompactification_gelfandUnit_of_coarseVanishingIdeal A hsub) f

/-- Characterization of membership in the comap ideal
`(CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype` via vanishing of `gelfandExtension A`
on `gelfandRemainder A`. -/
theorem mem_comap_coarseVanishingIdeal_iff_eq_zero_on_gelfandRemainder
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A) (f : A) :
    f ∈ (CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype ↔
      ∀ ω ∈ gelfandRemainder A, gelfandExtension A f ω = 0 :=
  vanishesAtCoarseInfinity_iff_eq_zero_on_gelfandRemainder A hsub f

/-- The comap of `CoarseSpace.coarseVanishingIdeal X ℂ` into a closed $C^*$-subalgebra `A` is
norm-closed in `A`. -/
instance isClosed_comap_coarseVanishingIdeal [CoarseSpace X]
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) :
    IsClosed (((CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype : Ideal A) : Set A) :=
  (CoarseSpace.isClosed_coarseVanishingIdeal X ℂ).preimage continuous_subtype_val

/-- **General quotient character space homeomorphism**: for any closed ideal `I` of a commutative
complex Banach algebra `A`, pullback along `Ideal.Quotient.mkₐ ℂ I` identifies
`WeakDual.characterSpace ℂ (A ⧸ I)` homeomorphically with `{ω : characterSpace ℂ A // ∀ a ∈ I,
ω a = 0}`. -/
noncomputable def quotientCharacterSpaceHomeomorph {A : Type u} [NormedCommRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (I : Ideal A) [IsClosed (I : Set A)] :
    WeakDual.characterSpace ℂ (A ⧸ I) ≃ₜ
      {ω : WeakDual.characterSpace ℂ A // ∀ a ∈ I, ω a = 0} := by
  let mkCLM : A →L[ℂ] A ⧸ I :=
    (Ideal.Quotient.mkₐ ℂ I).toLinearMap.mkContinuous 1 fun a ↦ by
      simpa only [one_mul, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk] using
        Ideal.Quotient.norm_mk_le I a
  let fwd : WeakDual.characterSpace ℂ (A ⧸ I) →
      {ω : WeakDual.characterSpace ℂ A // ∀ a ∈ I, ω a = 0} := fun ψ ↦
    ⟨⟨StrongDual.toWeakDual ((WeakDual.CharacterSpace.toCLM ψ).comp mkCLM), by
      rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
      refine ⟨?_, fun x y ↦ ?_⟩
      · change ψ (Ideal.Quotient.mk I 1) = 1
        rw [map_one, map_one]
      · change ψ (Ideal.Quotient.mk I (x * y)) =
          ψ (Ideal.Quotient.mk I x) * ψ (Ideal.Quotient.mk I y)
        rw [map_mul, map_mul]⟩, fun a ha ↦ by
      change ψ (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]⟩
  have hcont : Continuous fwd := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine WeakDual.continuous_of_continuous_eval fun a ↦ ?_
    change Continuous fun ψ : WeakDual.characterSpace ℂ (A ⧸ I) ↦
      (ψ : WeakDual ℂ (A ⧸ I)) (Ideal.Quotient.mk I a)
    exact (WeakDual.eval_continuous (Ideal.Quotient.mk I a)).comp continuous_subtype_val
  have hinj : Function.Injective fwd := by
    intro ψ₁ ψ₂ hEq
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun ξ : {ω : WeakDual.characterSpace ℂ A // ∀ a ∈ I, ω a = 0} ↦ ξ.1 a) hEq
  have hsurj : Function.Surjective fwd := by
    rintro ⟨ω, hω⟩
    let g : A ⧸ I →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ I (WeakDual.CharacterSpace.toAlgHom ω) hω
    have hg_bound : ∀ x : A ⧸ I, ‖g x‖ ≤ ‖(1 : A)‖ * ‖x‖ := fun x ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := ε / (‖(1 : A)‖ + 1)
      have hδ : 0 < δ := div_pos hε (by positivity)
      obtain ⟨a, rfl, ha⟩ := Ideal.Quotient.norm_mk_lt x hδ
      have h1 : ‖ω a‖ ≤ ‖(1 : A)‖ * ‖a‖ := by
        calc
          ‖ω a‖ ≤ ‖WeakDual.toStrongDual (ω : WeakDual ℂ A)‖ * ‖a‖ :=
            (WeakDual.toStrongDual (ω : WeakDual ℂ A)).le_opNorm a
          _ ≤ ‖(1 : A)‖ * ‖a‖ :=
            mul_le_mul_of_nonneg_right (WeakDual.CharacterSpace.norm_le_norm_one ω)
              (norm_nonneg a)
      have h2 : g (Ideal.Quotient.mk I a) = ω a := rfl
      calc
        ‖g (Ideal.Quotient.mk I a)‖ = ‖ω a‖ := by rw [h2]
        _ ≤ ‖(1 : A)‖ * ‖a‖ := h1
        _ ≤ ‖(1 : A)‖ * (‖Ideal.Quotient.mk I a‖ + δ) :=
            mul_le_mul_of_nonneg_left ha.le (norm_nonneg _)
        _ = ‖(1 : A)‖ * ‖Ideal.Quotient.mk I a‖ + ‖(1 : A)‖ * δ := by ring
        _ ≤ ‖(1 : A)‖ * ‖Ideal.Quotient.mk I a‖ + ε := by
            gcongr
            rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < ‖(1 : A)‖ + 1)]
            nlinarith [norm_nonneg (1 : A)]
    let gCLM : A ⧸ I →L[ℂ] ℂ := g.toLinearMap.mkContinuous ‖(1 : A)‖ hg_bound
    let ψ : WeakDual.characterSpace ℂ (A ⧸ I) :=
      ⟨StrongDual.toWeakDual gCLM, by
        rw [WeakDual.CharacterSpace.eq_set_map_one_map_mul]
        exact ⟨map_one g, fun x y ↦ map_mul g x y⟩⟩
    refine ⟨ψ, Subtype.ext (WeakDual.CharacterSpace.ext fun a ↦ ?_)⟩
    change g (Ideal.Quotient.mk I a) = ω a
    rfl
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd ⟨hinj, hsurj⟩) hcont

@[simp, grind =]
theorem coe_quotientCharacterSpaceHomeomorph_apply {A : Type u} [NormedCommRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (I : Ideal A) [IsClosed (I : Set A)]
    (ψ : WeakDual.characterSpace ℂ (A ⧸ I)) (a : A) :
    (quotientCharacterSpaceHomeomorph I ψ : WeakDual.characterSpace ℂ A) a =
      ψ (Ideal.Quotient.mk I a) := by
  rfl

@[simp, grind =]
theorem quotientCharacterSpaceHomeomorph_symm_apply_mk {A : Type u} [NormedCommRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (I : Ideal A) [IsClosed (I : Set A)]
    (ω : {ω : WeakDual.characterSpace ℂ A // ∀ a ∈ I, ω a = 0}) (a : A) :
    (quotientCharacterSpaceHomeomorph I).symm ω (Ideal.Quotient.mk I a) =
      (ω : WeakDual.characterSpace ℂ A) a := by
  have h := congrArg (fun ξ : {ω : WeakDual.characterSpace ℂ A // ∀ a ∈ I, ω a = 0} ↦ ξ.1 a)
    ((quotientCharacterSpaceHomeomorph I).apply_symm_apply ω)
  simpa only [coe_quotientCharacterSpaceHomeomorph_apply] using h

/-- Identification of `gelfandRemainder A` with the zero hull of the coarse vanishing ideal
`(CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype`. -/
theorem gelfandRemainder_eq_hull_coarseVanishingIdeal
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A) :
    gelfandRemainder A =
      {ω : GelfandCompactification A |
        ∀ a ∈ (CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype, ω a = 0} := by
  ext ω
  constructor
  · intro hω a ha
    rw [← gelfandExtension_apply]
    exact (mem_comap_coarseVanishingIdeal_iff_eq_zero_on_gelfandRemainder A hsub a).mp ha ω hω
  · intro hkill
    rw [mem_gelfandRemainder_iff]
    rintro ⟨x, rfl⟩
    obtain ⟨θ, hθ_van, _, hθx, _, _⟩ :=
      CoarseSpace.exists_vanishesAtCoarseInfinity_one_zero_complex
        isCompact_singleton isOpen_univ (Set.subset_univ {x})
    have h1 : gelfandUnit A x ⟨θ, hsub hθ_van⟩ = 0 := hkill ⟨θ, hsub hθ_van⟩ hθ_van
    rw [gelfandUnit_apply_apply, hθx x (Set.mem_singleton x)] at h1
    exact one_ne_zero h1

/-- **Corona character space homeomorphism**: for any closed $C^*$-subalgebra `A` of `X →ᵇ ℂ`
containing $C_0^{\mathcal{E}}(X, \mathbb{C})$ on a locally compact Hausdorff proper coarse space,
`WeakDual.characterSpace ℂ (A ⧸ A₀)` (where `A₀ = (CoarseSpace.coarseVanishingIdeal X ℂ).comap
A.subtype`) is canonically homeomorphic to `gelfandRemainder A`. -/
noncomputable def gelfandRemainderHomeomorph
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A) :
    WeakDual.characterSpace ℂ
        (A ⧸ (CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype) ≃ₜ
      gelfandRemainder A :=
  (quotientCharacterSpaceHomeomorph
      ((CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype)).trans
    (Homeomorph.setCongr (gelfandRemainder_eq_hull_coarseVanishingIdeal A hsub).symm)

/-- Definitional unfolding of `TopologicalSpace.gelfandRemainderHomeomorph`. -/
theorem gelfandRemainderHomeomorph_def
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A) :
    gelfandRemainderHomeomorph A hsub =
      (quotientCharacterSpaceHomeomorph
          ((CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype)).trans
        (Homeomorph.setCongr (gelfandRemainder_eq_hull_coarseVanishingIdeal A hsub).symm) := by
  rfl

@[simp, grind =]
theorem coe_gelfandRemainderHomeomorph_apply
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A)
    (ψ : WeakDual.characterSpace ℂ
      (A ⧸ (CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype)) (a : A) :
    ((gelfandRemainderHomeomorph A hsub ψ : gelfandRemainder A) : GelfandCompactification A) a =
      ψ (Ideal.Quotient.mk ((CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype) a) := by
  rfl

@[simp, grind =]
theorem gelfandRemainderHomeomorph_symm_apply_mk
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [LocallyCompactSpace X] [T2Space X] [CoarseSpace X] [CoarseSpace.IsProperCoarseSpace X]
    (hsub : (CoarseSpace.coarseVanishingIdeal X ℂ : Set (X →ᵇ ℂ)) ⊆ A)
    (ω : gelfandRemainder A) (a : A) :
    (gelfandRemainderHomeomorph A hsub).symm ω
        (Ideal.Quotient.mk ((CoarseSpace.coarseVanishingIdeal X ℂ).comap A.subtype) a) =
      (ω : GelfandCompactification A) a := by
  have h := congrArg (fun ξ : gelfandRemainder A ↦ (ξ : GelfandCompactification A) a)
    ((gelfandRemainderHomeomorph A hsub).apply_symm_apply ω)
  simpa only [coe_gelfandRemainderHomeomorph_apply] using h

end Corona

/-! ### 4. Inclusion functoriality (`A₁ ≤ A₂`) -/

section Inclusion

variable {X : Type u} [TopologicalSpace X]

section InclusionMaps

variable {A B : StarSubalgebra ℂ (X →ᵇ ℂ)} [CompleteSpace A] [CompleteSpace B]

/-- Contravariant continuous map `C(GelfandCompactification B, GelfandCompactification A)`
induced by a subalgebra inclusion `A ≤ B`. -/
noncomputable def gelfandInclusionMap (h : A ≤ B) :
    C(GelfandCompactification B, GelfandCompactification A) :=
  WeakDual.CharacterSpace.compContinuousMap (StarSubalgebra.inclusion h)

/-- Definitional unfolding of `TopologicalSpace.gelfandInclusionMap`. -/
theorem gelfandInclusionMap_def (h : A ≤ B) :
    gelfandInclusionMap h =
      WeakDual.CharacterSpace.compContinuousMap (StarSubalgebra.inclusion h) := by
  rfl

@[simp, grind =]
theorem gelfandInclusionMap_apply_apply (h : A ≤ B)
    (ω : GelfandCompactification B) (f : A) :
    gelfandInclusionMap h ω f = ω ⟨f.1, h f.2⟩ := by
  rfl

@[simp, grind =]
theorem gelfandInclusionMap_gelfandUnit (h : A ≤ B) (x : X) :
    gelfandInclusionMap h (gelfandUnit B x) = gelfandUnit A x := by
  ext f
  simp

/-- Commutativity of `gelfandInclusionMap` with `gelfandUnit`. -/
theorem gelfandInclusionMap_comp_gelfandUnit (h : A ≤ B) :
    (gelfandInclusionMap h : GelfandCompactification B → GelfandCompactification A) ∘
        gelfandUnit B =
      gelfandUnit A :=
  funext (gelfandInclusionMap_gelfandUnit h)

/-- Every inclusion-induced map `gelfandInclusionMap h` is Bourbaki-proper. -/
theorem isProperMap_gelfandInclusionMap (h : A ≤ B) :
    IsProperMap (gelfandInclusionMap h) :=
  (gelfandInclusionMap h).continuous.isProperMap

end InclusionMaps

section InclusionSurjective

variable {A B : StarSubalgebra ℂ (X →ᵇ ℂ)}
  [IsClosed (A : Set (X →ᵇ ℂ))] [CompleteSpace B]

/-- Every inclusion-induced map `gelfandInclusionMap h` is surjective. -/
theorem surjective_gelfandInclusionMap (h : A ≤ B) :
    Function.Surjective (gelfandInclusionMap h) := by
  rw [← Set.range_eq_univ]
  have hclosed : IsClosed (Set.range (gelfandInclusionMap h)) :=
    (isCompact_range (gelfandInclusionMap h).continuous).isClosed
  have hsub : Set.range (gelfandUnit A) ⊆ Set.range (gelfandInclusionMap h) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨gelfandUnit B x, gelfandInclusionMap_gelfandUnit h x⟩
  exact Set.univ_subset_iff.mp
    ((denseRange_gelfandUnit A).closure_range ▸ hclosed.closure_subset_iff.mpr hsub)

/-- Every inclusion-induced map `gelfandInclusionMap h` is a topological quotient map. -/
theorem isQuotientMap_gelfandInclusionMap (h : A ≤ B) :
    Topology.IsQuotientMap (gelfandInclusionMap h) :=
  .of_surjective_continuous (surjective_gelfandInclusionMap h)
    (gelfandInclusionMap h).continuous

end InclusionSurjective

/-- Identity law for `gelfandInclusionMap`. -/
@[simp]
theorem gelfandInclusionMap_refl (A : StarSubalgebra ℂ (X →ᵇ ℂ)) [CompleteSpace A] :
    gelfandInclusionMap (le_refl A) = ContinuousMap.id (GelfandCompactification A) := by
  ext ω f
  rfl

section InclusionTrans

variable {A₁ A₂ A₃ : StarSubalgebra ℂ (X →ᵇ ℂ)}
  [CompleteSpace A₁] [CompleteSpace A₂] [CompleteSpace A₃]

/-- Composition law for `gelfandInclusionMap`. -/
theorem gelfandInclusionMap_trans (h₁₂ : A₁ ≤ A₂) (h₂₃ : A₂ ≤ A₃) :
    gelfandInclusionMap (h₁₂.trans h₂₃) =
      (gelfandInclusionMap h₁₂).comp (gelfandInclusionMap h₂₃) := by
  ext ω f
  rfl

end InclusionTrans

section InclusionHom

variable [T0Space X] {A₁ A₂ : StarSubalgebra ℂ (X →ᵇ ℂ)}
  [IsClosed (A₁ : Set (X →ᵇ ℂ))] [IsClosed (A₂ : Set (X →ᵇ ℂ))]
  (hsep₁ : ∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ f ∈ A₁, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0)
  (h : A₁ ≤ A₂)

/-- Bundled `HausdorffCompactification.Hom` induced by a subalgebra inclusion `A₁ ≤ A₂` when `A₁`
separates points from closed sets. -/
noncomputable def gelfandInclusionHom :
    HausdorffCompactification.Hom
      (gelfandHausdorffCompactification A₂ (pointClosedSeparation_mono h hsep₁))
      (gelfandHausdorffCompactification A₁ hsep₁) where
  toContinuousMap :=
    { toFun := fun ω ↦
        (gelfandHausdorffCompactificationHomeomorph A₁ hsep₁).symm
          (gelfandInclusionMap h
            (gelfandHausdorffCompactificationHomeomorph A₂
              (pointClosedSeparation_mono h hsep₁) ω))
      continuous_toFun :=
        (gelfandHausdorffCompactificationHomeomorph A₁ hsep₁).symm.continuous.comp
          ((gelfandInclusionMap h).continuous.comp
            (gelfandHausdorffCompactificationHomeomorph A₂
              (pointClosedSeparation_mono h hsep₁)).continuous) }
  map_emb' x := by
    dsimp
    rw [gelfandHausdorffCompactificationHomeomorph_emb, gelfandInclusionMap_gelfandUnit,
      gelfandHausdorffCompactificationHomeomorph_symm_gelfandUnit]

/-- Definitional unfolding of `TopologicalSpace.gelfandInclusionHom`. -/
theorem gelfandInclusionHom_def :
    (gelfandInclusionHom hsep₁ h :
        gelfandHausdorffCompactification A₂ (pointClosedSeparation_mono h hsep₁) →
        gelfandHausdorffCompactification A₁ hsep₁) =
      fun ω ↦
        (gelfandHausdorffCompactificationHomeomorph A₁ hsep₁).symm
          (gelfandInclusionMap h
            (gelfandHausdorffCompactificationHomeomorph A₂
              (pointClosedSeparation_mono h hsep₁) ω)) := by
  rfl

@[simp, grind =]
theorem coe_gelfandInclusionHom_apply (ω : GelfandCompactification A₂) :
    gelfandHausdorffCompactificationHomeomorph A₁ hsep₁
        (gelfandInclusionHom hsep₁ h
          ((gelfandHausdorffCompactificationHomeomorph A₂
            (pointClosedSeparation_mono h hsep₁)).symm ω)) =
      gelfandInclusionMap h ω := by
  simp [gelfandInclusionHom_def]

/-- Dominance inequality `C₁ ≤ C₂` induced by subalgebra inclusion `A₁ ≤ A₂`. -/
theorem gelfandHausdorffCompactification_le_of_le :
    gelfandHausdorffCompactification A₁ hsep₁ ≤
      gelfandHausdorffCompactification A₂ (pointClosedSeparation_mono h hsep₁) :=
  ⟨gelfandInclusionHom hsep₁ h⟩

section
include hsep₁

/-- Preimage of `gelfandRemainder A₁` under `gelfandInclusionMap h` is `gelfandRemainder A₂`. -/
@[simp]
theorem preimage_gelfandRemainder_gelfandInclusionMap :
    gelfandInclusionMap h ⁻¹' gelfandRemainder A₁ = gelfandRemainder A₂ := by
  rw [gelfandRemainder_def, gelfandRemainder_def]
  exact (isHausdorffCompactification_gelfandUnit A₂
      (pointClosedSeparation_mono h hsep₁)).preimage_compactificationRemainder_eq
    (isHausdorffCompactification_gelfandUnit A₁ hsep₁) (gelfandInclusionMap h).continuous
    (gelfandInclusionMap_comp_gelfandUnit h)

/-- Image of `gelfandRemainder A₂` under `gelfandInclusionMap h` is `gelfandRemainder A₁`. -/
@[simp]
theorem image_gelfandRemainder_gelfandInclusionMap :
    gelfandInclusionMap h '' gelfandRemainder A₂ = gelfandRemainder A₁ := by
  rw [gelfandRemainder_def, gelfandRemainder_def]
  exact (isHausdorffCompactification_gelfandUnit A₂
      (pointClosedSeparation_mono h hsep₁)).image_compactificationRemainder_eq
    (isHausdorffCompactification_gelfandUnit A₁ hsep₁) (gelfandInclusionMap h).continuous
    (gelfandInclusionMap_comp_gelfandUnit h)

end

/-- Continuous map between remainders `C(gelfandRemainder A₂, gelfandRemainder A₁)` induced by a
subalgebra inclusion `A₁ ≤ A₂`. -/
noncomputable def gelfandInclusionRemainderMap :
    C(gelfandRemainder A₂, gelfandRemainder A₁) where
  toFun ω :=
    ⟨gelfandInclusionMap h ω.1,
      (preimage_gelfandRemainder_gelfandInclusionMap hsep₁ h).symm.subset ω.2⟩
  continuous_toFun :=
    Continuous.subtype_mk ((gelfandInclusionMap h).continuous.comp continuous_subtype_val) _

/-- Definitional unfolding of `TopologicalSpace.gelfandInclusionRemainderMap`. -/
theorem gelfandInclusionRemainderMap_def (ω : gelfandRemainder A₂) :
    (gelfandInclusionRemainderMap hsep₁ h ω : GelfandCompactification A₁) =
      gelfandInclusionMap h ω.1 := by
  rfl

@[simp, grind =]
theorem coe_gelfandInclusionRemainderMap_apply (ω : gelfandRemainder A₂) :
    (gelfandInclusionRemainderMap hsep₁ h ω : GelfandCompactification A₁) =
      gelfandInclusionMap h ω.1 := by
  rfl

/-- The induced remainder map `gelfandInclusionRemainderMap hsep₁ h` is surjective. -/
theorem surjective_gelfandInclusionRemainderMap :
    Function.Surjective (gelfandInclusionRemainderMap hsep₁ h) := by
  rintro ⟨η, hη⟩
  have hmem : η ∈ gelfandInclusionMap h '' gelfandRemainder A₂ := by
    rw [image_gelfandRemainder_gelfandInclusionMap hsep₁ h]
    exact hη
  obtain ⟨ω, hω, hEq⟩ := hmem
  exact ⟨⟨ω, hω⟩, Subtype.ext hEq⟩

/-- The induced remainder map `gelfandInclusionRemainderMap hsep₁ h` is Bourbaki-proper. -/
theorem isProperMap_gelfandInclusionRemainderMap :
    IsProperMap (gelfandInclusionRemainderMap hsep₁ h) := by
  let e₂ : gelfandRemainder A₂ ≃ₜ compactificationRemainder (gelfandUnit A₂) :=
    Homeomorph.setCongr (gelfandRemainder_def A₂)
  let e₁ : compactificationRemainder (gelfandUnit A₁) ≃ₜ gelfandRemainder A₁ :=
    Homeomorph.setCongr (gelfandRemainder_def A₁).symm
  have hproper :
      IsProperMap
        ((isHausdorffCompactification_gelfandUnit A₂
          (pointClosedSeparation_mono h hsep₁)).remainderRestrict
          (isHausdorffCompactification_gelfandUnit A₁ hsep₁) (gelfandInclusionMap h).continuous
          (gelfandInclusionMap_comp_gelfandUnit h)) :=
    (isHausdorffCompactification_gelfandUnit A₂
        (pointClosedSeparation_mono h hsep₁)).isProperMap_remainderRestrict
      (isHausdorffCompactification_gelfandUnit A₁ hsep₁) (gelfandInclusionMap h).continuous
      (gelfandInclusionMap_comp_gelfandUnit h)
  have hcomp :
      (gelfandInclusionRemainderMap hsep₁ h : gelfandRemainder A₂ → gelfandRemainder A₁) =
        e₁ ∘
          ((isHausdorffCompactification_gelfandUnit A₂
            (pointClosedSeparation_mono h hsep₁)).remainderRestrict
            (isHausdorffCompactification_gelfandUnit A₁ hsep₁) (gelfandInclusionMap h).continuous
            (gelfandInclusionMap_comp_gelfandUnit h) ∘ e₂) := by
    ext ω
    rfl
  rw [hcomp]
  exact e₁.isProperMap.comp (hproper.comp e₂.isProperMap)

end InclusionHom

end Inclusion

/-! ### 5. Pullback functoriality along continuous maps -/

section Pullback

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unital $C^*$-algebra pullback `B →⋆ₐ[ℂ] A` along a continuous map `φ : C(X, Y)` whose
precomposition maps `B` into `A`. -/
noncomputable def gelfandPullbackStarAlgHom (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) : B →⋆ₐ[ℂ] A where
  toFun g := ⟨(g : Y →ᵇ ℂ).compContinuous φ, hφ g.1 g.2⟩
  map_one' := by ext x; rfl
  map_mul' g₁ g₂ := by ext x; rfl
  map_zero' := by ext x; rfl
  map_add' g₁ g₂ := by ext x; rfl
  commutes' c := by ext x; rfl
  map_star' g := by ext x; rfl

/-- Definitional unfolding of `TopologicalSpace.gelfandPullbackStarAlgHom`. -/
theorem gelfandPullbackStarAlgHom_def (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) (g : B) :
    (gelfandPullbackStarAlgHom A B φ hφ g : X →ᵇ ℂ) = (g : Y →ᵇ ℂ).compContinuous φ := by
  rfl

@[simp, grind =]
theorem coe_gelfandPullbackStarAlgHom_apply (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) (g : B) :
    (gelfandPullbackStarAlgHom A B φ hφ g : X →ᵇ ℂ) = (g : Y →ᵇ ℂ).compContinuous φ := by
  rfl

/-- Pointwise evaluation of `TopologicalSpace.gelfandPullbackStarAlgHom`. -/
@[grind =]
theorem gelfandPullbackStarAlgHom_apply_apply (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) (g : B) (x : X) :
    (gelfandPullbackStarAlgHom A B φ hφ g : X →ᵇ ℂ) x = (g : Y →ᵇ ℂ) (φ x) := by
  rfl

/-- Functorial continuous map `C(GelfandCompactification A, GelfandCompactification B)` induced
by a continuous map `φ : C(X, Y)` preserving `B → A` under pullback. -/
noncomputable def gelfandCompactificationMap (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) :
    C(GelfandCompactification A, GelfandCompactification B) :=
  WeakDual.CharacterSpace.compContinuousMap (gelfandPullbackStarAlgHom A B φ hφ)

/-- Definitional unfolding of `TopologicalSpace.gelfandCompactificationMap`. -/
theorem gelfandCompactificationMap_def (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) :
    gelfandCompactificationMap A B φ hφ =
      WeakDual.CharacterSpace.compContinuousMap (gelfandPullbackStarAlgHom A B φ hφ) := by
  rfl

@[simp, grind =]
theorem gelfandCompactificationMap_apply_apply (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A)
    (ω : GelfandCompactification A) (g : B) :
    gelfandCompactificationMap A B φ hφ ω g = ω (gelfandPullbackStarAlgHom A B φ hφ g) := by
  rfl

@[simp, grind =]
theorem gelfandCompactificationMap_gelfandUnit (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) (x : X) :
    gelfandCompactificationMap A B φ hφ (gelfandUnit A x) = gelfandUnit B (φ x) := by
  ext g
  simp

/-- Commutativity of `gelfandCompactificationMap` with `gelfandUnit`. -/
theorem gelfandCompactificationMap_comp_gelfandUnit (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) :
    (gelfandCompactificationMap A B φ hφ :
        GelfandCompactification A → GelfandCompactification B) ∘ gelfandUnit A =
      gelfandUnit B ∘ φ :=
  funext (gelfandCompactificationMap_gelfandUnit A B φ hφ)

/-- Identity law for `gelfandCompactificationMap`. -/
@[simp]
theorem gelfandCompactificationMap_id (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    [IsClosed (A : Set (X →ᵇ ℂ))]
    (hid : ∀ f ∈ A, (f : X →ᵇ ℂ).compContinuous (ContinuousMap.id X) ∈ A := fun f hf ↦ by
      have heq : (f : X →ᵇ ℂ).compContinuous (ContinuousMap.id X) = f := by ext x; rfl
      exact heq ▸ hf) :
    gelfandCompactificationMap A A (ContinuousMap.id X) hid =
      ContinuousMap.id (GelfandCompactification A) := by
  ext ω f
  simp only [gelfandCompactificationMap_apply_apply, ContinuousMap.id_apply]
  exact congrArg ω (Subtype.ext (by ext x; rfl))

/-- Composition law for `gelfandCompactificationMap`. -/
theorem gelfandCompactificationMap_comp {Z : Type w} [TopologicalSpace Z]
    (A : StarSubalgebra ℂ (X →ᵇ ℂ)) (B : StarSubalgebra ℂ (Y →ᵇ ℂ))
    (C : StarSubalgebra ℂ (Z →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] [IsClosed (C : Set (Z →ᵇ ℂ))]
    (φ : C(X, Y)) (ψ : C(Y, Z))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A)
    (hψ : ∀ h ∈ C, (h : Z →ᵇ ℂ).compContinuous ψ ∈ B)
    (hcomp : ∀ h ∈ C, (h : Z →ᵇ ℂ).compContinuous (ψ.comp φ) ∈ A) :
    gelfandCompactificationMap A C (ψ.comp φ) hcomp =
      (gelfandCompactificationMap B C ψ hψ).comp (gelfandCompactificationMap A B φ hφ) := by
  ext ω h
  rfl

/-- Exact image formula for `gelfandCompactificationMap`: its range is always the closure of
`gelfandUnit B '' Set.range φ`. -/
theorem range_gelfandCompactificationMap (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A) :
    Set.range (gelfandCompactificationMap A B φ hφ) = closure (gelfandUnit B '' Set.range φ) := by
  let F := gelfandCompactificationMap A B φ hφ
  have himg : F '' Set.range (gelfandUnit A) = gelfandUnit B '' Set.range φ := by
    ext η
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨φ x, ⟨x, rfl⟩, (gelfandCompactificationMap_gelfandUnit A B φ hφ x).symm⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨gelfandUnit A x, ⟨x, rfl⟩, gelfandCompactificationMap_gelfandUnit A B φ hφ x⟩
  refine le_antisymm ?_ ?_
  · calc
      Set.range F = F '' Set.univ := Set.image_univ.symm
      _ = F '' closure (Set.range (gelfandUnit A)) := by
          rw [(denseRange_gelfandUnit A).closure_range]
      _ ⊆ closure (F '' Set.range (gelfandUnit A)) :=
          image_closure_subset_closure_image F.continuous
      _ = closure (gelfandUnit B '' Set.range φ) := by rw [himg]
  · refine (isCompact_range F.continuous).isClosed.closure_subset_iff.mpr ?_
    rw [← himg]
    exact Set.image_subset_range F (Set.range (gelfandUnit A))

/-- When the pullback `*`-homomorphism `gelfandPullbackStarAlgHom A B φ hφ` is surjective,
`gelfandCompactificationMap A B φ hφ` is injective. -/
theorem injective_gelfandCompactificationMap (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A)
    (hsurj : Function.Surjective (gelfandPullbackStarAlgHom A B φ hφ)) :
    Function.Injective (gelfandCompactificationMap A B φ hφ) := by
  intro ω₁ ω₂ hEq
  ext f
  obtain ⟨g, rfl⟩ := hsurj f
  have h1 := congrArg (fun ω : GelfandCompactification B ↦ ω g) hEq
  simpa only [gelfandCompactificationMap_apply_apply] using h1

/-- When the pullback `*`-homomorphism is surjective, `gelfandCompactificationMap A B φ hφ` is a
closed topological embedding onto `closure (gelfandUnit B '' Set.range φ)`. -/
theorem isClosedEmbedding_gelfandCompactificationMap (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A)
    (hsurj : Function.Surjective (gelfandPullbackStarAlgHom A B φ hφ)) :
    IsClosedEmbedding (gelfandCompactificationMap A B φ hφ) :=
  (gelfandCompactificationMap A B φ hφ).continuous.isClosedEmbedding
    (injective_gelfandCompactificationMap A B φ hφ hsurj)

/-- When the pullback `*`-homomorphism is surjective, `gelfandCompactification A` is homeomorphic
to `closure (gelfandUnit B '' Set.range φ)`. -/
noncomputable def gelfandCompactificationClosureHomeomorph (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A)
    (hsurj : Function.Surjective (gelfandPullbackStarAlgHom A B φ hφ)) :
    GelfandCompactification A ≃ₜ closure (gelfandUnit B '' Set.range φ) := by
  let emb := isClosedEmbedding_gelfandCompactificationMap A B φ hφ hsurj
  exact emb.toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_gelfandCompactificationMap A B φ hφ))

@[simp, grind =]
theorem coe_gelfandCompactificationClosureHomeomorph_apply (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A)
    (hsurj : Function.Surjective (gelfandPullbackStarAlgHom A B φ hφ))
    (ω : GelfandCompactification A) :
    (gelfandCompactificationClosureHomeomorph A B φ hφ hsurj ω : GelfandCompactification B) =
      gelfandCompactificationMap A B φ hφ ω := by
  rfl

@[simp, grind =]
theorem gelfandCompactificationClosureHomeomorph_symm_apply (A : StarSubalgebra ℂ (X →ᵇ ℂ))
    (B : StarSubalgebra ℂ (Y →ᵇ ℂ)) [IsClosed (A : Set (X →ᵇ ℂ))]
    [IsClosed (B : Set (Y →ᵇ ℂ))] (φ : C(X, Y))
    (hφ : ∀ g ∈ B, (g : Y →ᵇ ℂ).compContinuous φ ∈ A)
    (hsurj : Function.Surjective (gelfandPullbackStarAlgHom A B φ hφ))
    (ω : GelfandCompactification A) :
    (gelfandCompactificationClosureHomeomorph A B φ hφ hsurj).symm
        ⟨gelfandCompactificationMap A B φ hφ ω,
          (range_gelfandCompactificationMap A B φ hφ).subset (Set.mem_range_self ω)⟩ =
      ω :=
  (gelfandCompactificationClosureHomeomorph A B φ hφ hsurj).symm_apply_eq.mpr (Subtype.ext rfl)

end Pullback

/-! ### 6. Metrizability and second-countability transfer -/

section Metrizability

/-- A continuous surjection from a compact second-countable space onto a Hausdorff space yields a
second-countable codomain. -/
theorem secondCountableTopology_of_continuous_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) :
    SecondCountableTopology Y :=
  hf.isProperMap.secondCountableTopology hsurj

/-- A continuous surjection from a compact second-countable space onto a Hausdorff space yields a
metrizable (compact Hausdorff second-countable) codomain. -/
theorem metrizableSpace_of_continuous_surjective {X : Type u} {Y : Type v}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hsurj : Function.Surjective f) :
    MetrizableSpace Y := by
  have : CompactSpace Y := isCompact_univ_iff.mp (hsurj.range_eq ▸ isCompact_range hf)
  have : SecondCountableTopology Y := secondCountableTopology_of_continuous_surjective hf hsurj
  exact metrizableSpace_of_t3_secondCountable Y

/-- A compact Hausdorff space covered by countably many second-countable subspaces is metrizable,
proved by constructing a countable separating family of Urysohn functions into `ℝ`. -/
theorem metrizableSpace_of_iUnion_secondCountable {Y : Type u} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι : Type v} [Countable ι] (S : ι → Set Y)
    (hS : ⋃ i, S i = Set.univ) [∀ i, SecondCountableTopology (S i)] :
    MetrizableSpace Y := by
  let B : ∀ i : ι, Set (Set (S i)) := fun i ↦ countableBasis (S i)
  have hB_basis : ∀ i : ι, IsTopologicalBasis (B i) := fun i ↦ isBasis_countableBasis (S i)
  have : ∀ i : ι, Countable (B i) := fun i ↦ (countable_countableBasis (S i)).to_subtype
  let Idx := Σ i : ι, B i
  let net : Idx → Set Y := fun ⟨i, V⟩ ↦ Subtype.val '' V.1
  have hnet :
      ∀ (y : Y) {U : Set Y}, IsOpen U → y ∈ U → ∃ p : Idx, y ∈ net p ∧ net p ⊆ U := by
    intro y U hU hyU
    have hy_mem : y ∈ ⋃ i, S i := hS.symm ▸ Set.mem_univ y
    rcases Set.mem_iUnion.mp hy_mem with ⟨i, hySi⟩
    obtain ⟨V, hVB, hyV, hVU⟩ := (hB_basis i).exists_subset_of_mem_open
      (show (⟨y, hySi⟩ : S i) ∈ Subtype.val ⁻¹' U from hyU)
      (hU.preimage continuous_subtype_val)
    exact ⟨⟨i, ⟨V, hVB⟩⟩, ⟨⟨y, hySi⟩, hyV, rfl⟩, fun z ⟨w, hwV, hwz⟩ ↦ hwz ▸ hVU hwV⟩
  let Pairs := {pq : Idx × Idx | Disjoint (closure (net pq.1)) (closure (net pq.2))}
  let _ : Encodable Pairs := Encodable.ofCountable Pairs
  choose f hf0 hf1 _ using fun pq : Pairs ↦
    exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure pq.2
  refine Metric.PiNatEmbed.TopologicalSpace.MetrizableSpace.of_countable_separating
    (fun pq : Pairs ↦ (f pq : Y → ℝ)) (fun pq ↦ (f pq).continuous) ?_
  intro y₁ y₂ hne
  rcases (closed_nhds_basis y₁).mem_iff.mp (isOpen_compl_singleton.mem_nhds hne) with
    ⟨F₁, ⟨hF₁_nhds, hF₁_closed⟩, hF₁_sub⟩
  have hy₂F₁ : y₂ ∉ F₁ := fun hy₂ ↦ hF₁_sub hy₂ rfl
  rcases (closed_nhds_basis y₂).mem_iff.mp (hF₁_closed.isOpen_compl.mem_nhds hy₂F₁) with
    ⟨F₂, ⟨hF₂_nhds, hF₂_closed⟩, hF₂_sub⟩
  obtain ⟨p₁, hp₁, hp₁_sub⟩ := hnet y₁ isOpen_interior (mem_interior_iff_mem_nhds.mpr hF₁_nhds)
  obtain ⟨p₂, hp₂, hp₂_sub⟩ := hnet y₂ isOpen_interior (mem_interior_iff_mem_nhds.mpr hF₂_nhds)
  have hdisj : Disjoint (closure (net p₁)) (closure (net p₂)) := by
    have hcl₁ : closure (net p₁) ⊆ F₁ :=
      hF₁_closed.closure_subset_iff.mpr (hp₁_sub.trans interior_subset)
    have hcl₂ : closure (net p₂) ⊆ F₂ :=
      hF₂_closed.closure_subset_iff.mpr (hp₂_sub.trans interior_subset)
    exact disjoint_compl_right.mono hcl₁ (hcl₂.trans hF₂_sub)
  refine ⟨⟨(p₁, p₂), hdisj⟩, ?_⟩
  rw [hf0 ⟨(p₁, p₂), hdisj⟩ (subset_closure hp₁), hf1 ⟨(p₁, p₂), hdisj⟩ (subset_closure hp₂)]
  exact zero_ne_one

/-- A compact Hausdorff space covered by countably many second-countable subspaces is
second-countable. -/
theorem secondCountableTopology_of_iUnion_secondCountable {Y : Type u} [TopologicalSpace Y]
    [CompactSpace Y] [T2Space Y] {ι : Type v} [Countable ι] (S : ι → Set Y)
    (hS : ⋃ i, S i = Set.univ) [∀ i, SecondCountableTopology (S i)] :
    SecondCountableTopology Y := by
  have : MetrizableSpace Y := metrizableSpace_of_iUnion_secondCountable S hS
  infer_instance

namespace IsHausdorffCompactification

/-- A Hausdorff compactification `(Y, ι)` whose domain `X` and remainder
`compactificationRemainder ι` are both second-countable is metrizable. -/
theorem metrizableSpace_of_remainder {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hι : IsHausdorffCompactification ι)
    [SecondCountableTopology X] [SecondCountableTopology (compactificationRemainder ι)] :
    MetrizableSpace Y := by
  have := hι.compactSpace
  have := hι.t2Space
  have : SecondCountableTopology (Set.range ι) :=
    hι.isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  let S : Bool → Set Y := fun b ↦ if b then Set.range ι else compactificationRemainder ι
  have hS : ⋃ b : Bool, S b = Set.univ := by
    rw [Set.iUnion_eq_univ_iff]
    intro y
    by_cases hy : y ∈ Set.range ι
    · exact ⟨true, hy⟩
    · exact ⟨false, hy⟩
  have : ∀ b : Bool, SecondCountableTopology (S b) := fun b ↦ by
    cases b <;> dsimp [S] <;> infer_instance
  exact metrizableSpace_of_iUnion_secondCountable S hS

/-- A Hausdorff compactification `(Y, ι)` whose domain `X` and remainder
`compactificationRemainder ι` are both second-countable is second-countable. -/
theorem secondCountableTopology_of_remainder {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {ι : X → Y} (hι : IsHausdorffCompactification ι)
    [SecondCountableTopology X] [SecondCountableTopology (compactificationRemainder ι)] :
    SecondCountableTopology Y := by
  have := hι.compactSpace
  have : MetrizableSpace Y := hι.metrizableSpace_of_remainder
  infer_instance

end IsHausdorffCompactification

/-- A bundled `HausdorffCompactification X` whose domain `X` and remainder `C.remainder` are both
second-countable is metrizable. -/
theorem HausdorffCompactification.metrizableSpace_of_remainder {X : Type u} [TopologicalSpace X]
    (C : HausdorffCompactification X) [SecondCountableTopology X]
    [SecondCountableTopology C.remainder] :
    MetrizableSpace C := by
  have : SecondCountableTopology (compactificationRemainder C.emb) :=
    ‹SecondCountableTopology C.remainder›
  exact C.isHausdorffCompactification_emb.metrizableSpace_of_remainder

/-- A bundled `HausdorffCompactification X` whose domain `X` and remainder `C.remainder` are both
second-countable is second-countable. -/
theorem HausdorffCompactification.secondCountableTopology_of_remainder {X : Type u}
    [TopologicalSpace X] (C : HausdorffCompactification X) [SecondCountableTopology X]
    [SecondCountableTopology C.remainder] :
    SecondCountableTopology C := by
  have : SecondCountableTopology (compactificationRemainder C.emb) :=
    ‹SecondCountableTopology C.remainder›
  exact C.isHausdorffCompactification_emb.secondCountableTopology_of_remainder

end Metrizability

/-! ### 7. Concrete Higson, metrizability, and separation witnesses -/

section Witnesses

/-- Non-vacuity witness: on `ℝ` equipped with `CoarseSpace.ofPseudoMetricSpace ℝ`, the Higson
remainder `gelfandRemainder (CoarseSpace.higsonStarSubalgebra ℝ)` is nonempty, witnessed by the
signed ratio `CoarseSpace.realSignedRatioComplex`. -/
theorem nonempty_gelfandRemainder_higson_real :
    @Set.Nonempty (GelfandCompactification
        (@CoarseSpace.higsonStarSubalgebra ℝ _ (CoarseSpace.ofPseudoMetricSpace ℝ)))
      (gelfandRemainder
        (@CoarseSpace.higsonStarSubalgebra ℝ _ (CoarseSpace.ofPseudoMetricSpace ℝ))) := by
  let _ : CoarseSpace ℝ := CoarseSpace.ofPseudoMetricSpace ℝ
  have : CoarseSpace.IsProperCoarseSpace ℝ := CoarseSpace.isProperCoarseSpace_real
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  let f : CoarseSpace.higsonStarSubalgebra ℝ :=
    ⟨CoarseSpace.realSignedRatioComplex,
      CoarseSpace.realSignedRatioComplex_mem_higsonStarSubalgebra⟩
  have hvan : CoarseSpace.VanishesAtCoarseInfinity (f : ℝ →ᵇ ℂ) := by
    refine (vanishesAtCoarseInfinity_iff_eq_zero_on_gelfandRemainder
      (CoarseSpace.higsonStarSubalgebra ℝ)
      (CoarseSpace.coarseVanishingIdeal_subset_higsonSubalgebra ℝ ℂ) f).mpr ?_
    intro ω hω
    rw [hempty] at hω
    exact False.elim hω
  exact CoarseSpace.not_exists_vanishesAtCoarseInfinity_add_const_realSignedRatioComplex
    ⟨CoarseSpace.realSignedRatioComplex, 0, hvan, by ext x; simp⟩

/-- Metrizability of the one-point compactification `OnePoint ℝ` deduced via its remainder. -/
theorem metrizableSpace_onePoint_real : MetrizableSpace (OnePoint ℝ) := by
  have : Subsingleton (compactificationRemainder ((↑) : ℝ → OnePoint ℝ)) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    have ha_eq : (a : OnePoint ℝ) = OnePoint.infty :=
      OnePoint.rec (C := fun z ↦ z ∉ Set.range ((↑) : ℝ → OnePoint ℝ) → z = OnePoint.infty)
        (fun _ ↦ rfl) (fun x hx ↦ False.elim (hx ⟨x, rfl⟩)) (a : OnePoint ℝ) a.2
    have hb_eq : (b : OnePoint ℝ) = OnePoint.infty :=
      OnePoint.rec (C := fun z ↦ z ∉ Set.range ((↑) : ℝ → OnePoint ℝ) → z = OnePoint.infty)
        (fun _ ↦ rfl) (fun x hx ↦ False.elim (hx ⟨x, rfl⟩)) (b : OnePoint ℝ) b.2
    exact ha_eq.trans hb_eq.symm
  have : SecondCountableTopology (compactificationRemainder ((↑) : ℝ → OnePoint ℝ)) :=
    inferInstance
  exact isHausdorffCompactification_onePoint_real.metrizableSpace_of_remainder

/-- Second-countability of `OnePoint ℝ` deduced via its remainder. -/
theorem secondCountableTopology_onePoint_real : SecondCountableTopology (OnePoint ℝ) :=
  have : MetrizableSpace (OnePoint ℝ) := metrizableSpace_onePoint_real
  inferInstance

/-- Sharpness witness for `isHausdorffCompactification_gelfandUnit`: on the indiscrete space
`WithTopology (Fin 2) ⊤`, the full algebra `⊤ : StarSubalgebra ℂ (WithTopology (Fin 2) ⊤ →ᵇ ℂ)`
satisfies point-closed separation, yet `gelfandUnit ⊤` is not a Hausdorff compactification
because `T0Space` fails. -/
theorem not_isHausdorffCompactification_gelfandUnit_indiscrete_fin_two :
    let X := WithTopology (Fin 2) ⊤
    let A : StarSubalgebra ℂ (X →ᵇ ℂ) := ⊤
    (∀ x : X, ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ f ∈ A, (f : X →ᵇ ℂ) x = 1 ∧ ∀ z ∉ U, (f : X →ᵇ ℂ) z = 0) ∧
      ¬ IsHausdorffCompactification (gelfandUnit A) := by
  intro X A
  refine ⟨fun x U hU hxU ↦ ?_, fun hι ↦ not_t35Space_indiscrete_fin_two hι.t35Space⟩
  rw [WithTopology.isOpen_iff, isOpen_top_iff] at hU
  rcases hU with h_empty | h_univ
  · have hm : WithTopology.ofTopology x ∈ WithTopology.toTopology (X := Fin 2) ⊤ ⁻¹' U := hxU
    rw [h_empty] at hm
    exact False.elim hm
  · refine ⟨1, A.one_mem, rfl, fun z hzU ↦ False.elim (hzU ?_)⟩
    change WithTopology.ofTopology z ∈ WithTopology.toTopology (X := Fin 2) ⊤ ⁻¹' U
    rw [h_univ]
    trivial

end Witnesses

end TopologicalSpace

namespace Topology.DirectedInverseLimit

section Metrizability

/-- Any inverse limit indexed by a `Countable` preorder of second-countable spaces is
second-countable. -/
instance instSecondCountableTopology {Γ : Type u} [Preorder Γ] [Countable Γ]
    {P : Γ → Type v} {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    [∀ γ, TopologicalSpace (P γ)] [∀ γ, SecondCountableTopology (P γ)] :
    SecondCountableTopology (DirectedInverseLimit P f) :=
  DirectedInverseLimit.isEmbedding_val.secondCountableTopology

/-- Countable inverse limit over `ℕ` of second-countable spaces is second-countable. -/
theorem instSecondCountableTopology_nat {P : ℕ → Type u}
    {f : ∀ ⦃m n : ℕ⦄, m ≤ n → P n → P m} [∀ n, TopologicalSpace (P n)]
    [∀ n, SecondCountableTopology (P n)] :
    SecondCountableTopology (DirectedInverseLimit P f) :=
  inferInstance

/-- Any inverse limit indexed by a `Countable` preorder of second-countable `T₃` spaces is
metrizable. -/
theorem metrizableSpace {Γ : Type u} [Preorder Γ] [Countable Γ]
    {P : Γ → Type v} {f : ∀ ⦃γ₁ γ₂ : Γ⦄, γ₁ ≤ γ₂ → P γ₂ → P γ₁}
    [∀ γ, TopologicalSpace (P γ)] [∀ γ, T3Space (P γ)] [∀ γ, SecondCountableTopology (P γ)] :
    TopologicalSpace.MetrizableSpace (DirectedInverseLimit P f) :=
  have : T3Space (DirectedInverseLimit P f) := DirectedInverseLimit.isEmbedding_val.t3Space
  TopologicalSpace.metrizableSpace_of_t3_secondCountable (DirectedInverseLimit P f)

/-- A countable inverse limit over `ℕ` of second-countable `T₃` spaces is metrizable. -/
theorem metrizableSpace_directedInverseLimit_nat {P : ℕ → Type u}
    {f : ∀ ⦃m n : ℕ⦄, m ≤ n → P n → P m} [∀ n, TopologicalSpace (P n)]
    [∀ n, T3Space (P n)] [∀ n, SecondCountableTopology (P n)] :
    TopologicalSpace.MetrizableSpace (DirectedInverseLimit P f) :=
  metrizableSpace

/-- A countable inverse limit over `ℕ` of finite discrete spaces is metrizable. -/
theorem metrizableSpace_directedInverseLimit_nat_finite_discrete {P : ℕ → Type u}
    {f : ∀ ⦃m n : ℕ⦄, m ≤ n → P n → P m} [∀ n, TopologicalSpace (P n)]
    [∀ n, Finite (P n)] [∀ n, DiscreteTopology (P n)] :
    TopologicalSpace.MetrizableSpace (DirectedInverseLimit P f) :=
  metrizableSpace_directedInverseLimit_nat

/-- A countable inverse limit over `ℕ` of compact Hausdorff second-countable spaces is
metrizable. -/
theorem metrizableSpace_directedInverseLimit_nat_compact_t2 {P : ℕ → Type u}
    {f : ∀ ⦃m n : ℕ⦄, m ≤ n → P n → P m} [∀ n, TopologicalSpace (P n)]
    [∀ n, CompactSpace (P n)] [∀ n, T2Space (P n)] [∀ n, SecondCountableTopology (P n)] :
    TopologicalSpace.MetrizableSpace (DirectedInverseLimit P f) :=
  metrizableSpace_directedInverseLimit_nat

end Metrizability

end Topology.DirectedInverseLimit
