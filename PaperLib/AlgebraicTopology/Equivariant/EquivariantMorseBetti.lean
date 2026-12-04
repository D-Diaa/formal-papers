module

public import PaperLib.AlgebraicTopology.MorseTheory.DiscreteMorseCW
public import PaperLib.AlgebraicTopology.MorseTheory.MorseBettiInequalities
public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteGradientField
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic

import Mathlib.Logic.Relation
import TauCeti.AlgebraicTopology.SimplicialComplex.ElementaryCollapse

/-!
# Equivariant Discrete Morse Theory and Simplicial Collapses

Develops $G$-equivariant discrete Morse theory on abstract simplicial complexes under standard Lean
axioms only (building on `DiscreteMorseCW` and `MorseBettiInequalities`):

1. **Equivariant simplicial actions and Bredon/Freij admissibility**: group actions on faces and
   primitive vector-field pairs, pointwise $G$-fixed subcomplexes $K^G$, equivariant discrete
   gradient fields, and restriction of an equivariant gradient field to $K^G$ with preservation of
   acyclicity and critical cells.
2. **Equivariant discrete Morse collapse**: $G$-equivariant elementary collapses deleting entire
   $G$-orbits of free pairs, the main $G$-equivariant discrete Morse collapse theorem for finite
   simplicial complexes with admissible $G$-actions, and induced collapses and homotopy
   equivalences on both ambient realizations $|K|$ and fixed-point realizations $|K^G|$.
3. **Concrete witnesses**: a $\mathbb{Z}/2\mathbb{Z}$-equivariant collapse of a subdivided
   suspension onto its fixed center vertex (preserving its fixed equator subcomplex and verifying
   critical counts), together with a negative sharpness witness showing that Bredon/Freij
   admissibility is necessary.

## Main definitions

- `PaperLib.AlgebraicTopology.EquivariantMorseBetti.smulFinset`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.IsSimplicialAction`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.IsAdmissibleAction`: simplicial and
  Bredon--Freij admissible $G$-actions on abstract simplicial complexes.
- `PaperLib.AlgebraicTopology.EquivariantMorseBetti.fixedSubcomplex`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.IsEquivariantGradientField`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.fixedVectorField`: pointwise $G$-fixed
  subcomplex $K^G$, equivariant discrete gradient fields, and restriction to $K^G$.
- `PaperLib.AlgebraicTopology.EquivariantMorseBetti.EquivariantElementaryCollapse`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.EquivariantCollapsesTo`: $G$-equivariant
  elementary collapses and equivariant collapse relation.
- `PaperLib.AlgebraicTopology.EquivariantMorseBetti.subdividedSuspension`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.suspFullGradientField`: concrete
  $\mathbb{Z}/2\mathbb{Z}$-equivariant subdivided suspension witness.

## Main results

- `PaperLib.AlgebraicTopology.EquivariantMorseBetti.mem_fixedSubcomplex_iff_of_mem_pairs`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.fixedVectorField_isGradient`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.isCritical_fixedVectorField_iff`:
  non-straddling and restriction of equivariant discrete gradient fields to $K^G$.
- `PaperLib.AlgebraicTopology.EquivariantMorseBetti.EquivariantCollapsesTo.collapsesTo`,
  `PaperLib.AlgebraicTopology.EquivariantMorseBetti.EquivariantCollapsesTo.fixed_collapsesTo`:
  ordinary ambient and fixed-point collapses induced by an equivariant collapse.
- `PaperLib.AlgebraicTopology.EquivariantMorseBetti.equivariantCollapsesTo_of_gradientField`:
  main $G$-equivariant discrete Morse collapse theorem.
- `PaperLib.AlgebraicTopology.EquivariantMorseBetti` ambient and fixed-point corollaries
  `collapsesTo_of_equivariantGradientField`,
  `fixedSubcomplex_collapsesTo_of_equivariantGradientField`, and
  `fixedSubcomplex_preRealization_homotopyEquiv_of_equivariantGradientField`.
- `PaperLib.AlgebraicTopology.EquivariantMorseBetti` concrete witnesses:
  `subdividedSuspension_equivariantCollapsesTo_center` (positive $\mathbb{Z}/2\mathbb{Z}$-collapse)
  and `simplicial_not_admissible_edgeSwap` (negative admissibility witness).

## References

- R. Freij (2009), *Equivariant discrete Morse theory*, Discrete Math. **309** (12), 3821–3829,
  `doi:10.1016/j.disc.2008.10.029`.
- R. Forman (1998), *Morse theory for cell complexes*, Adv. Math. **134** (1), 90–145,
  `doi:10.1006/aima.1997.1650`.
- D. N. Kozlov (2008), *Combinatorial Algebraic Topology*, Springer-Verlag, Berlin,
  `doi:10.1007/978-3-540-71962-5`.
- G. E. Bredon (1993), *Topology and Geometry*, Springer-Verlag, New York,
  `doi:10.1007/978-1-4757-6848-0`.
-/

public section

open AbstractSimplicialComplex PreAbstractSimplicialComplex
  PreAbstractSimplicialComplex.DiscreteVectorField CategoryTheory Limits TauCeti.SetLike
  PaperLib.AlgebraicTopology PaperLib.AlgebraicTopology.MorseBettiInequalities
  PaperLib.AlgebraicTopology.MorseTheory
open scoped ContinuousMap

universe u w

namespace PaperLib.AlgebraicTopology.EquivariantMorseBetti

/-! ### Section 1: G-Equivariant Simplicial Complexes, Acyclic Matchings & Equivariant Collapse -/

section EquivariantCollapse

variable {G : Type w} [Group G] {ι : Type u} [MulAction G ι]

/-- Action of `g : G` on `σ : Finset ι` via `MulAction.toPerm g` (no `DecidableEq ι` needed). -/
def smulFinset (g : G) (σ : Finset ι) : Finset ι :=
  σ.map (MulAction.toPerm g).toEmbedding

/-- Definitional unfolding of `smulFinset`. -/
theorem smulFinset_def (g : G) (σ : Finset ι) :
    smulFinset g σ = σ.map (MulAction.toPerm g).toEmbedding := by rfl

/-- Membership in `smulFinset g σ`. -/
@[simp, grind =] theorem mem_smulFinset {g : G} {σ : Finset ι} {x : ι} :
    x ∈ smulFinset g σ ↔ g⁻¹ • x ∈ σ := by
  rw [smulFinset_def, Finset.mem_map]
  exact ⟨fun ⟨_, hy, h⟩ ↦ by simpa [MulAction.toPerm_apply, ← h] using hy,
    fun hx ↦ ⟨g⁻¹ • x, hx, by simp [MulAction.toPerm_apply]⟩⟩

/-- Translated membership in `smulFinset g σ`. -/
theorem smul_mem_smulFinset {g : G} {σ : Finset ι} {x : ι} :
    g • x ∈ smulFinset g σ ↔ x ∈ σ := by simp [mem_smulFinset]

/-- The identity acts trivially on finite sets. -/
@[simp] theorem smulFinset_one (σ : Finset ι) : smulFinset (1 : G) σ = σ := by ext _; simp

/-- Associativity of `smulFinset`. -/
@[simp] theorem smulFinset_mul (g h : G) (σ : Finset ι) :
    smulFinset (g * h) σ = smulFinset g (smulFinset h σ) := by ext _; simp [mul_smul]

/-- Left inverse cancellation of `smulFinset`. -/
@[simp] theorem smulFinset_inv_smul (g : G) (σ : Finset ι) :
    smulFinset g⁻¹ (smulFinset g σ) = σ := by
  rw [← smulFinset_mul, inv_mul_cancel, smulFinset_one]

/-- Right inverse cancellation of `smulFinset`. -/
@[simp] theorem smulFinset_smul_inv (g : G) (σ : Finset ι) :
    smulFinset g (smulFinset g⁻¹ σ) = σ := by
  rw [← smulFinset_mul, mul_inv_cancel, smulFinset_one]

/-- `smulFinset g` preserves cardinality. -/
@[simp] theorem card_smulFinset (g : G) (σ : Finset ι) : (smulFinset g σ).card = σ.card := by
  rw [smulFinset_def, Finset.card_map]

/-- `smulFinset g` is injective. -/
theorem smulFinset_injective (g : G) :
    Function.Injective (smulFinset g : Finset ι → Finset ι) :=
  fun _ _ h ↦ by simpa using congrArg (smulFinset g⁻¹) h

/-- `smulFinset g` preserves and reflects inclusion. -/
@[simp] theorem smulFinset_subset_iff (g : G) {σ τ : Finset ι} :
    smulFinset g σ ⊆ smulFinset g τ ↔ σ ⊆ τ :=
  ⟨fun h _ hx ↦ (smul_mem_smulFinset (g := g)).mp (h ((smul_mem_smulFinset (g := g)).mpr hx)),
   fun h _ hx ↦ mem_smulFinset.mpr (h (mem_smulFinset.mp hx))⟩

/-- `smulFinset g` preserves and reflects strict inclusion. -/
@[simp] theorem smulFinset_ssubset_iff (g : G) {σ τ : Finset ι} :
    smulFinset g σ ⊂ smulFinset g τ ↔ σ ⊂ τ := by
  simp only [Finset.ssubset_iff_subset_ne, smulFinset_subset_iff,
    (smulFinset_injective g).ne_iff]

/-- `smulFinset g` acts on singletons by `g • v`. -/
@[simp] theorem smulFinset_singleton (g : G) (v : ι) :
    smulFinset g ({v} : Finset ι) = {g • v} := by ext _; simp [eq_comm, eq_inv_smul_iff]

/-- When `[DecidableEq ι]` is available, `smulFinset g σ` coincides with `σ.image (g • ·)`. -/
theorem smulFinset_eq_image [DecidableEq ι] (g : G) (σ : Finset ι) :
    smulFinset g σ = σ.image (g • ·) := by rw [smulFinset_def, Finset.map_eq_image]; rfl

variable (G)

/-- A group action on `ι` is simplicial on a precomplex `P` if every `g : G` preserves faces. -/
def IsPreSimplicialAction (P : PreAbstractSimplicialComplex ι) : Prop :=
  ∀ (g : G) (σ : Finset ι), σ ∈ P → smulFinset g σ ∈ P

/-- Characterization of `IsPreSimplicialAction`. -/
theorem isPreSimplicialAction_iff (P : PreAbstractSimplicialComplex ι) :
    IsPreSimplicialAction G P ↔ ∀ (g : G) (σ : Finset ι), σ ∈ P → smulFinset g σ ∈ P :=
  Iff.rfl

/-- A group action on `ι` is simplicial on `K` if every `g : G` preserves faces of `K`. -/
def IsSimplicialAction (K : AbstractSimplicialComplex ι) : Prop :=
  IsPreSimplicialAction G K.toPreAbstractSimplicialComplex

/-- Characterization of `IsSimplicialAction`. -/
theorem isSimplicialAction_def (K : AbstractSimplicialComplex ι) :
    IsSimplicialAction G K = ∀ (g : G) (σ : Finset ι), σ ∈ K → smulFinset g σ ∈ K := by rfl

/-- Characterization of `IsSimplicialAction` via `Finset.image`. -/
theorem isSimplicialAction_iff_image [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    IsSimplicialAction G K ↔ ∀ (g : G) (σ : Finset ι), σ ∈ K → σ.image (g • ·) ∈ K := by
  simp only [isSimplicialAction_def, smulFinset_eq_image]

/-- Bredon/Freij admissibility on a precomplex `P`: the action is simplicial and any group element
stabilizing a simplex setwise fixes it pointwise. -/
def IsPreAdmissibleAction (P : PreAbstractSimplicialComplex ι) : Prop :=
  IsPreSimplicialAction G P ∧
    ∀ (g : G) (σ : Finset ι), σ ∈ P → smulFinset g σ = σ → ∀ v ∈ σ, g • v = v

/-- Characterization of `IsPreAdmissibleAction`. -/
theorem isPreAdmissibleAction_iff (P : PreAbstractSimplicialComplex ι) :
    IsPreAdmissibleAction G P ↔
      IsPreSimplicialAction G P ∧
        ∀ (g : G) (σ : Finset ι), σ ∈ P → smulFinset g σ = σ → ∀ v ∈ σ, g • v = v :=
  Iff.rfl

/-- Bredon/Freij admissibility on an abstract simplicial complex `K`. -/
def IsAdmissibleAction (K : AbstractSimplicialComplex ι) : Prop :=
  IsPreAdmissibleAction G K.toPreAbstractSimplicialComplex

/-- Definitional unfolding of `IsAdmissibleAction`. -/
theorem isAdmissibleAction_def (K : AbstractSimplicialComplex ι) :
    IsAdmissibleAction G K =
      (IsSimplicialAction G K ∧
        ∀ (g : G) (σ : Finset ι), σ ∈ K → smulFinset g σ = σ → ∀ v ∈ σ, g • v = v) := by rfl

/-- Characterization of `IsAdmissibleAction` via `Finset.image`. -/
theorem isAdmissibleAction_iff_image [DecidableEq ι] (K : AbstractSimplicialComplex ι) :
    IsAdmissibleAction G K ↔
      (∀ (g : G) (σ : Finset ι), σ ∈ K → σ.image (g • ·) ∈ K) ∧
      (∀ (g : G) (σ : Finset ι), σ ∈ K → σ.image (g • ·) = σ → ∀ v ∈ σ, g • v = v) := by
  simp only [isAdmissibleAction_def, isSimplicialAction_iff_image, smulFinset_eq_image]

/-- Induced action of `g : G` on faces of `K`. -/
def smulFace (K : AbstractSimplicialComplex ι) (hact : IsSimplicialAction G K)
    (g : G) (σ : Face K) : Face K :=
  ⟨smulFinset g σ.1, hact g σ.1 σ.2⟩

/-- Induced action of `g : G` on primitive vector-field pairs of `K`. -/
def smulPrimitivePair (K : AbstractSimplicialComplex ι) (hact : IsSimplicialAction G K)
    (g : G) (p : K.PrimitiveVectorField) : K.PrimitiveVectorField where
  lower := smulFace G K hact g p.lower
  upper := smulFace G K hact g p.upper
  subset := (smulFinset_subset_iff g).mpr p.subset
  card_eq := by simp [smulFace, p.card_eq]

section ImplicitGroupLemmas

variable {G}

/-- Every admissible action on `K` is a simplicial action on `K`. -/
theorem IsAdmissibleAction.isSimplicial {K : AbstractSimplicialComplex ι}
    (hadm : IsAdmissibleAction G K) : IsSimplicialAction G K :=
  (isAdmissibleAction_def G K ▸ hadm).1

/-- Value of `smulFace`. -/
@[simp] theorem smulFace_val {K : AbstractSimplicialComplex ι}
    (hact : IsSimplicialAction G K) (g : G) (σ : Face K) :
    (smulFace G K hact g σ).1 = smulFinset g σ.1 := by rfl

/-- Lower face of `smulPrimitivePair`. -/
@[simp] theorem smulPrimitivePair_lower {K : AbstractSimplicialComplex ι}
    (hact : IsSimplicialAction G K) (g : G) (p : K.PrimitiveVectorField) :
    (smulPrimitivePair G K hact g p).lower = smulFace G K hact g p.lower := by rfl

/-- Upper face of `smulPrimitivePair`. -/
@[simp] theorem smulPrimitivePair_upper {K : AbstractSimplicialComplex ι}
    (hact : IsSimplicialAction G K) (g : G) (p : K.PrimitiveVectorField) :
    (smulPrimitivePair G K hact g p).upper = smulFace G K hact g p.upper := by rfl

/-- Equality characterization for `smulPrimitivePair`. -/
theorem smulPrimitivePair_eq_iff {K : AbstractSimplicialComplex ι}
    (hact : IsSimplicialAction G K) (g : G) (p q : K.PrimitiveVectorField) :
    smulPrimitivePair G K hact g p = q ↔
      q.lower = smulFace G K hact g p.lower ∧ q.upper = smulFace G K hact g p.upper := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  cases q; simp only at h1 h2
  change ({ lower := _, upper := _, subset := _, card_eq := _ } : K.PrimitiveVectorField) = _
  congr 1
  · exact h1.symm
  · exact h2.symm

end ImplicitGroupLemmas

/-- The pointwise $G$-fixed subcomplex of a precomplex `P`. -/
def fixedPreSubcomplex (P : PreAbstractSimplicialComplex ι) : PreAbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ ∈ P ∧ ∀ (g : G) (v : ι), v ∈ σ → g • v = v}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨(P.isRelLowerSet_faces hσ.1).1, fun _ hτσ hτne ↦
      ⟨(P.isRelLowerSet_faces hσ.1).2 hτσ hτne, fun g v hv ↦ hσ.2 g v (hτσ hv)⟩⟩

/-- Membership characterization for `fixedPreSubcomplex`. -/
@[grind =] theorem mem_fixedPreSubcomplex_iff {P : PreAbstractSimplicialComplex ι}
    {σ : Finset ι} :
    σ ∈ fixedPreSubcomplex G P ↔ σ ∈ P ∧ ∀ (g : G) (v : ι), v ∈ σ → g • v = v := by rfl

/-- `fixedPreSubcomplex G P` is a subcomplex of `P`. -/
theorem fixedPreSubcomplex_le (P : PreAbstractSimplicialComplex ι) :
    fixedPreSubcomplex G P ≤ P := fun _ hσ ↦ hσ.1

/-- Under an admissible action, a face lies in `fixedPreSubcomplex G P` iff it is setwise
$G$-invariant. -/
theorem mem_fixedPreSubcomplex_iff_invariant {P : PreAbstractSimplicialComplex ι}
    (hadm : IsPreAdmissibleAction G P) {σ : Finset ι} :
    σ ∈ fixedPreSubcomplex G P ↔ σ ∈ P ∧ ∀ g : G, smulFinset g σ = σ := by
  rw [mem_fixedPreSubcomplex_iff]
  refine ⟨fun ⟨hσ, hfix⟩ ↦ ⟨hσ, fun g ↦ ?_⟩,
    fun ⟨hσ, hinv⟩ ↦ ⟨hσ, fun g v hv ↦ hadm.2 g σ hσ (hinv g) v hv⟩⟩
  ext x; rw [mem_smulFinset]
  exact ⟨fun hx ↦ by have h1 := hfix g (g⁻¹ • x) hx; rw [smul_inv_smul] at h1; rwa [h1],
    fun hx ↦ by rwa [hfix g⁻¹ x hx]⟩

/-- The pointwise $G$-fixed subcomplex $K^G$ of an abstract simplicial complex `K`. -/
def fixedSubcomplex (K : AbstractSimplicialComplex ι) : PreAbstractSimplicialComplex ι :=
  fixedPreSubcomplex G K.toPreAbstractSimplicialComplex

/-- Membership characterization for `fixedSubcomplex`. -/
@[grind =] theorem mem_fixedSubcomplex_iff {K : AbstractSimplicialComplex ι} {σ : Finset ι} :
    σ ∈ fixedSubcomplex G K ↔ σ ∈ K ∧ ∀ (g : G) (v : ι), v ∈ σ → g • v = v := by rfl

/-- `fixedSubcomplex G K` is a subcomplex of `K`. -/
theorem fixedSubcomplex_le (K : AbstractSimplicialComplex ι) :
    fixedSubcomplex G K ≤ K.toPreAbstractSimplicialComplex :=
  fixedPreSubcomplex_le G K.toPreAbstractSimplicialComplex

/-- Under an admissible action on `K`, a face lies in `fixedSubcomplex G K` iff it is setwise
$G$-invariant. -/
theorem mem_fixedSubcomplex_iff_invariant {K : AbstractSimplicialComplex ι}
    (hadm : IsAdmissibleAction G K) {σ : Finset ι} :
    σ ∈ fixedSubcomplex G K ↔ σ ∈ K ∧ ∀ g : G, smulFinset g σ = σ :=
  mem_fixedPreSubcomplex_iff_invariant G hadm

/-- A discrete gradient field `V` on `K` is $G$-equivariant if `V.pairs` is closed under the
induced $G$-action on primitive pairs. -/
def IsEquivariantGradientField (K : AbstractSimplicialComplex ι) (hact : IsSimplicialAction G K)
    (V : K.DiscreteGradientField) : Prop :=
  ∀ (g : G) (p : K.PrimitiveVectorField),
    p ∈ V.pairs → smulPrimitivePair G K hact g p ∈ V.pairs

/-- Definitional unfolding of `IsEquivariantGradientField`. -/
theorem isEquivariantGradientField_def (K : AbstractSimplicialComplex ι)
    (hact : IsSimplicialAction G K) (V : K.DiscreteGradientField) :
    IsEquivariantGradientField G K hact V =
      ∀ (g : G) (p : K.PrimitiveVectorField),
        p ∈ V.pairs → smulPrimitivePair G K hact g p ∈ V.pairs := by rfl

/-- For an admissible $G$-action and a $G$-equivariant discrete gradient field `V`, no matched pair
straddles the fixed subcomplex $K^G$. -/
theorem mem_fixedSubcomplex_iff_of_mem_pairs {K : AbstractSimplicialComplex ι}
    (hadm : IsAdmissibleAction G K) {V : K.DiscreteGradientField}
    (hV : IsEquivariantGradientField G K hadm.isSimplicial V)
    {p : K.PrimitiveVectorField} (hp : p ∈ V.pairs) :
    p.lower.1 ∈ fixedSubcomplex G K ↔ p.upper.1 ∈ fixedSubcomplex G K := by
  refine ⟨fun hlow ↦ ?_, fun hup ↦
    ((fixedSubcomplex G K).isRelLowerSet_faces hup).2 p.subset
      (K.isRelLowerSet_faces.prop_of_mem p.lower.2)⟩
  rw [mem_fixedSubcomplex_iff_invariant G hadm] at hlow ⊢
  exact ⟨p.upper.2, fun g ↦ congrArg (fun q : K.PrimitiveVectorField ↦ q.upper.1)
    (V.isMatching.eq_of_lower_eq (hV g p hp) hp (Subtype.ext (hlow.2 g)))⟩

/-- Restriction of a discrete gradient field `V` on `K` to a precomplex discrete vector field
on $K^G$. -/
def fixedVectorField (K : AbstractSimplicialComplex ι) (V : K.DiscreteGradientField) :
    DiscreteVectorField (fixedSubcomplex G K) where
  pairs := {q | q ∈ DiscreteMorseCW.toPreVectorField V ∧
    q.1 ∈ fixedSubcomplex G K ∧ q.2 ∈ fixedSubcomplex G K}
  fst_memAug := fun _ _ hq ↦ memAug_of_mem hq.2.1
  snd_memAug := fun _ _ hq ↦ memAug_of_mem hq.2.2
  ssubset_of_mem := fun _ _ hq ↦ (DiscreteMorseCW.toPreVectorField V).ssubset_of_mem hq.1
  card_eq_succ := fun _ _ hq ↦ (DiscreteMorseCW.toPreVectorField V).card_eq_succ hq.1
  unique_mem := fun _ _ _ _ h1 h2 hdisj ↦
    (DiscreteMorseCW.toPreVectorField V).unique_mem h1.1 h2.1 hdisj

/-- Membership characterization for `fixedVectorField`. -/
@[grind =] theorem mem_fixedVectorField_iff {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : Finset ι × Finset ι} :
    q ∈ fixedVectorField G K V ↔
      q ∈ DiscreteMorseCW.toPreVectorField V ∧
        q.1 ∈ fixedSubcomplex G K ∧ q.2 ∈ fixedSubcomplex G K := by rfl

/-- The restricted discrete vector field on $K^G$ is a gradient field. -/
theorem fixedVectorField_isGradient {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) :
    (fixedVectorField G K V).IsGradient := by
  rw [isGradient_def]; intro k γ hclosed
  let γ' : (DiscreteMorseCW.toPreVectorField V).VPath k :=
    { alpha := γ.alpha, beta := γ.beta,
      paired := fun i ↦ ((mem_fixedVectorField_iff G).mp (γ.paired i)).1,
      next_ssubset := γ.next_ssubset, next_ne := γ.next_ne, next_card := γ.next_card }
  have hgrad := DiscreteMorseCW.toPreVectorField_isGradient V
  rw [isGradient_def] at hgrad
  exact hgrad k γ' (by rw [VPath.isClosed_iff] at hclosed ⊢; exact hclosed)

/-- Critical simplices of `fixedVectorField` are precisely the faces of $K^G$ that are $V$-critical
in `K`. -/
theorem isCritical_fixedVectorField_iff {K : AbstractSimplicialComplex ι}
    (hadm : IsAdmissibleAction G K) {V : K.DiscreteGradientField}
    (hV : IsEquivariantGradientField G K hadm.isSimplicial V) (σ : Finset ι) :
    (fixedVectorField G K V).IsCritical σ ↔
      σ ∈ fixedSubcomplex G K ∧ ∃ hσ : σ ∈ K, K.IsCriticalFace V ⟨σ, hσ⟩ := by
  rw [isCritical_def]
  constructor
  · rintro ⟨hσG, hnot⟩
    refine ⟨hσG, hσG.1, K.isCriticalFace_iff.mpr fun p hp ↦ ?_⟩
    rcases hnot with hnp | ⟨_, hempty⟩
    · rw [isPaired_def, isTail_def, isHead_def, not_or] at hnp
      refine ⟨fun hlow ↦ ?_, fun hup ↦ ?_⟩
      · have hp1 : p.lower.1 = σ := congrArg Subtype.val hlow.symm
        exact hnp.1 ⟨p.upper.1, ⟨DiscreteMorseCW.mem_toPreVectorField_iff.mpr ⟨p, hp, hp1, rfl⟩,
          hσG, (mem_fixedSubcomplex_iff_of_mem_pairs G hadm hV hp).mp (hp1 ▸ hσG)⟩⟩
      · have hp2 : p.upper.1 = σ := congrArg Subtype.val hup.symm
        exact hnp.2 ⟨p.lower.1, ⟨DiscreteMorseCW.mem_toPreVectorField_iff.mpr ⟨p, hp, rfl, hp2⟩,
          (mem_fixedSubcomplex_iff_of_mem_pairs G hadm hV hp).mpr (hp2 ▸ hσG), hσG⟩⟩
    · exact absurd rfl (DiscreteMorseCW.fst_ne_empty_of_mem_toPreVectorField hempty.1)
  · rintro ⟨hσG, _, hcrit⟩
    refine ⟨hσG, .inl ?_⟩
    rw [isPaired_def, isTail_def, isHead_def, not_or]
    have hc := K.isCriticalFace_iff.mp hcrit
    exact ⟨fun ⟨_, hτ⟩ ↦ let ⟨p, hp, h1, _⟩ := DiscreteMorseCW.mem_toPreVectorField_iff.mp hτ.1
        (hc p hp).1 (Subtype.ext h1.symm),
      fun ⟨_, hτ⟩ ↦ let ⟨p, hp, _, h2⟩ := DiscreteMorseCW.mem_toPreVectorField_iff.mp hτ.1
        (hc p hp).2 (Subtype.ext h2.symm)⟩

/-- A $G$-equivariant elementary collapse deletes the entire $G$-orbit of a free pair `(σ, τ)`
from a finite precomplex `K₁` carrying an admissible $G$-action. -/
def EquivariantElementaryCollapse (K₁ K₂ : PreAbstractSimplicialComplex ι) : Prop :=
  IsPreAdmissibleAction G K₁ ∧ IsPreSimplicialAction G K₂ ∧ K₁.faces.Finite ∧
    ∃ (σ τ : Finset ι), K₁.IsFreePair σ τ ∧
      ∀ ω : Finset ι, ω ∈ K₂ ↔ ω ∈ K₁ ∧ ∀ g : G, ω ≠ smulFinset g σ ∧ ω ≠ smulFinset g τ

/-- Characterization of `EquivariantElementaryCollapse`. -/
theorem equivariantElementaryCollapse_iff {K₁ K₂ : PreAbstractSimplicialComplex ι} :
    EquivariantElementaryCollapse G K₁ K₂ ↔
      IsPreAdmissibleAction G K₁ ∧ IsPreSimplicialAction G K₂ ∧ K₁.faces.Finite ∧
        ∃ (σ τ : Finset ι), K₁.IsFreePair σ τ ∧
          ∀ ω : Finset ι, ω ∈ K₂ ↔
            ω ∈ K₁ ∧ ∀ g : G, ω ≠ smulFinset g σ ∧ ω ≠ smulFinset g τ :=
  Iff.rfl

/-- Reflexive-transitive closure of `EquivariantElementaryCollapse G`. -/
def EquivariantCollapsesTo (K₁ K₂ : PreAbstractSimplicialComplex ι) : Prop :=
  Relation.ReflTransGen (EquivariantElementaryCollapse G) K₁ K₂

/-- Characterization of `EquivariantCollapsesTo`. -/
theorem equivariantCollapsesTo_iff {K₁ K₂ : PreAbstractSimplicialComplex ι} :
    EquivariantCollapsesTo G K₁ K₂ ↔
      Relation.ReflTransGen (EquivariantElementaryCollapse G) K₁ K₂ :=
  Iff.rfl

variable {G}

/-- Reflexivity of `EquivariantCollapsesTo`. -/
theorem EquivariantCollapsesTo.refl (K : PreAbstractSimplicialComplex ι) :
    EquivariantCollapsesTo G K K := Relation.ReflTransGen.refl

/-- Single step of `EquivariantCollapsesTo`. -/
theorem EquivariantCollapsesTo.single {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (h : EquivariantElementaryCollapse G K₁ K₂) : EquivariantCollapsesTo G K₁ K₂ :=
  Relation.ReflTransGen.single h

/-- Transitivity of `EquivariantCollapsesTo`. -/
theorem EquivariantCollapsesTo.trans {K₁ K₂ K₃ : PreAbstractSimplicialComplex ι}
    (h12 : EquivariantCollapsesTo G K₁ K₂) (h23 : EquivariantCollapsesTo G K₂ K₃) :
    EquivariantCollapsesTo G K₁ K₃ := Relation.ReflTransGen.trans h12 h23

/-- Head step of `EquivariantCollapsesTo`. -/
theorem EquivariantCollapsesTo.head {K₁ K₂ K₃ : PreAbstractSimplicialComplex ι}
    (h12 : EquivariantElementaryCollapse G K₁ K₂) (h23 : EquivariantCollapsesTo G K₂ K₃) :
    EquivariantCollapsesTo G K₁ K₃ := Relation.ReflTransGen.head h12 h23

private lemma isFreePair_smulFinset {K : PreAbstractSimplicialComplex ι}
    (hact : IsPreSimplicialAction G K) {σ τ : Finset ι} (hfree : K.IsFreePair σ τ) (g : G) :
    K.IsFreePair (smulFinset g σ) (smulFinset g τ) :=
  ⟨hact g σ hfree.lower_mem, hact g τ hfree.upper_mem,
    (smulFinset_ssubset_iff g).mpr hfree.lower_ssubset_upper, fun ω hω hsub ↦ by
      have hsub' : σ ⊆ smulFinset g⁻¹ ω := by
        rw [← smulFinset_subset_iff g, smulFinset_smul_inv]; exact hsub
      rcases hfree.eq_lower_or_eq_upper (hact g⁻¹ ω hω) hsub' with h | h
      · exact .inl (by simpa using congrArg (smulFinset g) h)
      · exact .inr (by simpa using congrArg (smulFinset g) h)⟩

private lemma smulFinset_upper_eq_iff_lower_eq {K : PreAbstractSimplicialComplex ι}
    (hadm : IsPreAdmissibleAction G K) {σ τ : Finset ι} (hfree : K.IsFreePair σ τ) (g₁ g₂ : G) :
    smulFinset g₁ τ = smulFinset g₂ τ ↔ smulFinset g₁ σ = smulFinset g₂ σ := by
  constructor
  · intro hτ
    have hfix := hadm.2 (g₂⁻¹ * g₁) τ hfree.upper_mem
      (by rw [smulFinset_mul, hτ, smulFinset_inv_smul])
    have hσinv : smulFinset (g₂⁻¹ * g₁) σ = σ := by
      ext x; rw [mem_smulFinset]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have h1 := hfix ((g₂⁻¹ * g₁)⁻¹ • x) (hfree.lower_ssubset_upper.subset hx)
        rw [smul_inv_smul] at h1; rwa [h1]
      · have h1 := congrArg ((g₂⁻¹ * g₁)⁻¹ • ·)
          (hfix x (hfree.lower_ssubset_upper.subset hx)).symm
        rw [inv_smul_smul] at h1; rwa [h1]
    simpa [← smulFinset_mul] using congrArg (smulFinset g₂) hσinv
  · intro hσ
    have hsub : smulFinset g₁ σ ⊆ smulFinset g₂ τ := by
      rw [hσ, smulFinset_subset_iff]; exact hfree.lower_ssubset_upper.subset
    rcases (isFreePair_smulFinset hadm.1 hfree g₁).eq_lower_or_eq_upper
        (hadm.1 g₂ τ hfree.upper_mem) hsub with h | h
    · exfalso; have hc := congrArg Finset.card h; simp only [card_smulFinset] at hc
      have := Finset.card_lt_card hfree.lower_ssubset_upper; omega
    · exact h.symm

/-- Every $G$-equivariant elementary collapse induces a standard finite sequence of elementary
simplicial collapses `K₁.CollapsesTo K₂`. -/
theorem EquivariantElementaryCollapse.collapsesTo {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (h : EquivariantElementaryCollapse G K₁ K₂) : K₁.CollapsesTo K₂ := by
  classical
  obtain ⟨hadm, _, hfin, σ, τ, hfree, hK₂⟩ := h
  have horbFin : {η | ∃ g : G, η = smulFinset g σ}.Finite :=
    hfin.subset fun _ ⟨g, hg⟩ ↦ hg ▸ hadm.1 g σ hfree.lower_mem
  let S : Finset (Finset ι) := horbFin.toFinset
  have hmemS : ∀ η, η ∈ S ↔ ∃ g : G, η = smulFinset g σ := fun _ ↦ horbFin.mem_toFinset
  have hdel : ∀ T : Finset (Finset ι), T ⊆ S →
      ∃ P : PreAbstractSimplicialComplex ι,
        (∀ ω, ω ∈ P ↔ ω ∈ K₁ ∧ ∀ g : G, smulFinset g σ ∈ T →
          ω ≠ smulFinset g σ ∧ ω ≠ smulFinset g τ) ∧ K₁.CollapsesTo P := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; exact ⟨K₁, fun _ ↦ by simp, CollapsesTo.refl K₁⟩
    | insert a T ha ih =>
      intro hTS
      obtain ⟨P, hP, hcol⟩ := ih (Finset.Subset.trans (Finset.subset_insert a T) hTS)
      obtain ⟨g₀, rfl⟩ := (hmemS a).mp (hTS (Finset.mem_insert_self a T))
      have hcard_lt := Finset.card_lt_card hfree.lower_ssubset_upper
      have hlowP : smulFinset g₀ σ ∈ P := (hP _).mpr ⟨hadm.1 g₀ σ hfree.lower_mem, fun g hg ↦
        ⟨fun heq ↦ ha (heq ▸ hg), fun heq ↦ by
          have := congrArg Finset.card heq; simp only [card_smulFinset] at this; omega⟩⟩
      have hupP : smulFinset g₀ τ ∈ P := (hP _).mpr ⟨hadm.1 g₀ τ hfree.upper_mem, fun g hg ↦
        ⟨fun heq ↦ by have := congrArg Finset.card heq; simp only [card_smulFinset] at this; omega,
         fun heq ↦ ha (((smulFinset_upper_eq_iff_lower_eq hadm hfree g₀ g).mp heq) ▸ hg)⟩⟩
      have hfree0 : P.IsFreePair (smulFinset g₀ σ) (smulFinset g₀ τ) :=
        ⟨hlowP, hupP, (smulFinset_ssubset_iff g₀).mpr hfree.lower_ssubset_upper,
          fun ω hω hsub ↦ (isFreePair_smulFinset hadm.1 hfree g₀).eq_lower_or_eq_upper
            ((hP ω).mp hω).1 hsub⟩
      refine ⟨P.deletion (smulFinset g₀ σ), fun ω ↦ ?_,
        hcol.tail (ElementaryCollapsesTo.of_isFreePair hfree0 rfl)⟩
      rw [PreAbstractSimplicialComplex.mem_deletion, P.mem_deletion_of_isFreePair hfree0, hP]
      refine ⟨fun ⟨⟨hωK₁, hωT⟩, hne1, hne2⟩ ↦ ⟨hωK₁, fun g hg ↦ ?_⟩,
        fun ⟨hωK₁, hωins⟩ ↦ ⟨⟨hωK₁, fun g hgT ↦ hωins g (Finset.mem_insert_of_mem hgT)⟩,
          (hωins g₀ (Finset.mem_insert_self _ T)).1,
          (hωins g₀ (Finset.mem_insert_self _ T)).2⟩⟩
      rcases Finset.mem_insert.mp hg with hga | hgT
      · exact ⟨hga ▸ hne1, ((smulFinset_upper_eq_iff_lower_eq hadm hfree g g₀).mpr hga) ▸ hne2⟩
      · exact hωT g hgT
  obtain ⟨P, hP, hcol⟩ := hdel S Finset.Subset.rfl
  have hPK₂ : P = K₂ := by
    ext ω; change ω ∈ P ↔ ω ∈ K₂; rw [hP, hK₂]
    exact and_congr_right fun _ ↦ forall_congr' fun g ↦
      ⟨fun hg ↦ hg ((hmemS _).mpr ⟨g, rfl⟩), fun hg _ ↦ hg⟩
  exact hPK₂ ▸ hcol

/-- Every $G$-equivariant elementary collapse induces a simplicial collapse on $G$-fixed
subcomplexes. -/
theorem EquivariantElementaryCollapse.fixed_collapsesTo {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (h : EquivariantElementaryCollapse G K₁ K₂) :
    (fixedPreSubcomplex G K₁).CollapsesTo (fixedPreSubcomplex G K₂) := by
  obtain ⟨hadm, _, _, σ, τ, hfree, hK₂⟩ := h
  by_cases hσG : σ ∈ fixedPreSubcomplex G K₁
  · have hσinv : ∀ g : G, smulFinset g σ = σ :=
      ((mem_fixedPreSubcomplex_iff_invariant G hadm).mp hσG).2
    have hτinv : ∀ g : G, smulFinset g τ = τ := fun g ↦ by
      simpa using (smulFinset_upper_eq_iff_lower_eq hadm hfree g 1).mpr (by simp [hσinv g])
    have hfreeG : (fixedPreSubcomplex G K₁).IsFreePair σ τ :=
      ⟨hσG, (mem_fixedPreSubcomplex_iff_invariant G hadm).mpr ⟨hfree.upper_mem, hτinv⟩,
        hfree.lower_ssubset_upper, fun ω hω hsub ↦ hfree.eq_lower_or_eq_upper hω.1 hsub⟩
    refine CollapsesTo.single (ElementaryCollapsesTo.of_isFreePair hfreeG ?_)
    ext ω; change ω ∈ fixedPreSubcomplex G K₂ ↔ ω ∈ (fixedPreSubcomplex G K₁).deletion σ
    rw [PreAbstractSimplicialComplex.mem_deletion,
      (fixedPreSubcomplex G K₁).mem_deletion_of_isFreePair hfreeG,
      mem_fixedPreSubcomplex_iff, mem_fixedPreSubcomplex_iff, hK₂]
    exact ⟨fun ⟨⟨hωK₁, hωne⟩, hfix⟩ ↦
        ⟨⟨hωK₁, hfix⟩, by simpa using (hωne 1).1, by simpa using (hωne 1).2⟩,
      fun ⟨⟨hωK₁, hfix⟩, hne1, hne2⟩ ↦
        ⟨⟨hωK₁, fun g ↦ by rw [hσinv g, hτinv g]; exact ⟨hne1, hne2⟩⟩, hfix⟩⟩
  · have heq : fixedPreSubcomplex G K₁ = fixedPreSubcomplex G K₂ := by
      ext ω; change ω ∈ fixedPreSubcomplex G K₁ ↔ ω ∈ fixedPreSubcomplex G K₂
      rw [mem_fixedPreSubcomplex_iff, mem_fixedPreSubcomplex_iff, hK₂]
      refine ⟨fun ⟨hωK₁, hfix⟩ ↦ ⟨⟨hωK₁, fun g ↦ ?_⟩, hfix⟩,
        fun ⟨⟨hωK₁, _⟩, hfix⟩ ↦ ⟨hωK₁, hfix⟩⟩
      have hωinv : ∀ h : G, smulFinset h ω = ω :=
        ((mem_fixedPreSubcomplex_iff_invariant G hadm).mp ⟨hωK₁, hfix⟩).2
      have hpull : ∀ {η : Finset ι}, ω = smulFinset g η → ∀ h : G, smulFinset h η = η :=
        fun heq h ↦ by
          have hs := hωinv (g * h * g⁻¹); rw [heq] at hs
          simpa [← smulFinset_mul] using congrArg (smulFinset g⁻¹) hs
      exact ⟨fun h1 ↦ hσG ((mem_fixedPreSubcomplex_iff_invariant G hadm).mpr
          ⟨hfree.lower_mem, hpull h1⟩),
        fun h2 ↦ hσG (((fixedPreSubcomplex G K₁).isRelLowerSet_faces
          ((mem_fixedPreSubcomplex_iff_invariant G hadm).mpr ⟨hfree.upper_mem, hpull h2⟩)).2
          hfree.lower_ssubset_upper.subset
          (K₁.isRelLowerSet_faces.prop_of_mem hfree.lower_mem))⟩
    rw [heq]

/-- Every $G$-equivariant collapse sequence induces a simplicial collapse `K₁.CollapsesTo K₂`. -/
theorem EquivariantCollapsesTo.collapsesTo {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (h : EquivariantCollapsesTo G K₁ K₂) : K₁.CollapsesTo K₂ := by
  induction h with
  | refl => exact CollapsesTo.refl _
  | tail _ hstep ih => exact ih.trans hstep.collapsesTo

/-- Every $G$-equivariant collapse sequence preserves $G$-fixed subcomplexes up to simplicial
collapse. -/
theorem EquivariantCollapsesTo.fixed_collapsesTo {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (h : EquivariantCollapsesTo G K₁ K₂) :
    (fixedPreSubcomplex G K₁).CollapsesTo (fixedPreSubcomplex G K₂) := by
  induction h with
  | refl => exact CollapsesTo.refl _
  | tail _ hstep ih => exact ih.trans hstep.fixed_collapsesTo

/-- Every $G$-equivariant collapse induces a homotopy equivalence on ambient precomplex
realizations. -/
theorem EquivariantCollapsesTo.preRealization_homotopyEquiv
    {K₁ K₂ : PreAbstractSimplicialComplex ι} (h : EquivariantCollapsesTo G K₁ K₂) :
    Nonempty
      ({x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K₁} ≃ₕ
        {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ K₂}) :=
  DiscreteMorseCW.collapsesTo_preRealization_homotopyEquiv h.collapsesTo

/-- Every $G$-equivariant collapse induces a homotopy equivalence on $G$-fixed precomplex
realizations. -/
theorem EquivariantCollapsesTo.fixed_preRealization_homotopyEquiv
    {K₁ K₂ : PreAbstractSimplicialComplex ι} (h : EquivariantCollapsesTo G K₁ K₂) :
    Nonempty
      ({x : Realization (⊤ : AbstractSimplicialComplex ι) //
          x.1.support ∈ fixedPreSubcomplex G K₁} ≃ₕ
        {x : Realization (⊤ : AbstractSimplicialComplex ι) //
          x.1.support ∈ fixedPreSubcomplex G K₂}) :=
  DiscreteMorseCW.collapsesTo_preRealization_homotopyEquiv h.fixed_collapsesTo

private lemma exists_minimal_of_irrefl_transGen {α : Type*} {S : Finset α} (hS : S.Nonempty)
    (R : α → α → Prop) (hirr : ∀ x ∈ S, ¬ Relation.TransGen R x x) :
    ∃ a ∈ S, ∀ b ∈ S, ¬ R b a := by
  classical
  have hstrong : ∀ T : Finset α, T ⊆ S → T.Nonempty →
      ∃ a ∈ T, ∀ b ∈ T, ¬ Relation.TransGen R b a := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ hT; exact (Finset.not_nonempty_empty hT).elim
    | insert x T hx ih =>
      intro hTS _
      by_cases hT : T.Nonempty
      · obtain ⟨a, haT, hamin⟩ := ih (Finset.Subset.trans (Finset.subset_insert x T) hTS) hT
        by_cases hxa : Relation.TransGen R x a
        · refine ⟨x, Finset.mem_insert_self x T, fun b hb hbx ↦ ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact hirr b (hTS (Finset.mem_insert_self b T)) hbx
          · exact hamin b hbT (hbx.trans hxa)
        · refine ⟨a, Finset.mem_insert_of_mem haT, fun b hb hba ↦ ?_⟩
          rcases Finset.mem_insert.mp hb with rfl | hbT
          · exact hxa hba
          · exact hamin b hbT hba
      · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT
        exact ⟨x, Finset.mem_singleton_self x, fun b hb hbx ↦
          hirr x (hTS (Finset.mem_singleton_self x)) ((Finset.mem_singleton.mp hb) ▸ hbx)⟩
  obtain ⟨a, ha, hamin⟩ := hstrong S Finset.Subset.rfl hS
  exact ⟨a, ha, fun b hb hba ↦ hamin b hb (Relation.TransGen.single hba)⟩

private lemma exists_freePair_in_sdiff {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (V : K.DiscreteGradientField)
    {L M : PreAbstractSimplicialComplex ι}
    (hLM : L ≤ M) (hMK : M ≤ K.toPreAbstractSimplicialComplex)
    (hcrit : ∀ σ : Face K, K.IsCriticalFace V σ → σ.1 ∈ L)
    (hLsat : ∀ p ∈ V.pairs, p.lower.1 ∈ L ↔ p.upper.1 ∈ L)
    (hMsat : ∀ p ∈ V.pairs, p.lower.1 ∈ M ↔ p.upper.1 ∈ M)
    (hne : ∃ ω, ω ∈ M ∧ ω ∉ L) :
    ∃ p ∈ V.pairs, p.lower.1 ∈ M ∧ p.lower.1 ∉ L ∧ p.upper.1 ∈ M ∧ p.upper.1 ∉ L ∧
      M.IsFreePair p.lower.1 p.upper.1 := by
  classical
  have hMfin := hfin.subset hMK; have hLfin := hfin.subset (hLM.trans hMK)
  let Sfin : Finset (Finset ι) := hMfin.toFinset \ hLfin.toFinset
  have hmemS : ∀ ω, ω ∈ Sfin ↔ ω ∈ M ∧ ω ∉ L := fun _ ↦ by
    simp only [Sfin, Finset.mem_sdiff, hMfin.mem_toFinset, hLfin.mem_toFinset]; rfl
  have hSfin_ne : Sfin.Nonempty := let ⟨ω, h1, h2⟩ := hne; ⟨ω, (hmemS ω).mpr ⟨h1, h2⟩⟩
  let m : ℕ := Sfin.sup Finset.card
  obtain ⟨τm, hτmS, hτmC⟩ := Finset.exists_mem_eq_sup Sfin hSfin_ne Finset.card
  let Stop : Finset (Finset ι) := Sfin.filter (fun σ ↦ σ.card = m)
  have hStop_upper : ∀ τ ∈ Stop, ∃ p ∈ V.pairs, p.upper.1 = τ ∧ p.lower.1 ∈ Sfin := by
    intro τ hτ
    obtain ⟨hτS, hτcard⟩ := Finset.mem_filter.mp hτ; obtain ⟨hτM, hτL⟩ := (hmemS τ).mp hτS
    have hnc : ¬ K.IsCriticalFace V ⟨τ, hMK hτM⟩ := fun hc ↦ hτL (hcrit ⟨τ, hMK hτM⟩ hc)
    rw [K.isCriticalFace_iff] at hnc; push Not at hnc; obtain ⟨p, hpV, hp⟩ := hnc
    by_cases hlow : (⟨τ, hMK hτM⟩ : Face K) = p.lower
    · exfalso; have h1 : p.lower.1 = τ := congrArg Subtype.val hlow.symm
      have hupS : p.upper.1 ∈ Sfin := (hmemS _).mpr
        ⟨(hMsat p hpV).mp (h1.symm ▸ hτM), fun h ↦ hτL (h1 ▸ (hLsat p hpV).mpr h)⟩
      have hle : p.upper.1.card ≤ m := Finset.le_sup (f := Finset.card) hupS
      have hpc : p.upper.1.card = τ.card + 1 := h1 ▸ p.card_eq
      omega
    · have h1 : p.upper.1 = τ := congrArg Subtype.val (hp hlow).symm
      exact ⟨p, hpV, h1, (hmemS _).mpr
        ⟨(hMsat p hpV).mpr (h1.symm ▸ hτM), fun h ↦ hτL (h1 ▸ (hLsat p hpV).mp h)⟩⟩
  let Slow : Finset (Finset ι) :=
    Sfin.filter (fun α ↦ ∃ p ∈ V.pairs, p.lower.1 = α ∧ p.upper.1 ∈ Stop)
  have hSlow_ne : Slow.Nonempty := by
    obtain ⟨p, hpV, hpup, hplowS⟩ := hStop_upper τm (Finset.mem_filter.mpr ⟨hτmS, hτmC.symm⟩)
    exact ⟨p.lower.1, Finset.mem_filter.mpr
      ⟨hplowS, p, hpV, rfl, hpup.symm ▸ Finset.mem_filter.mpr ⟨hτmS, hτmC.symm⟩⟩⟩
  let R : Finset ι → Finset ι → Prop := fun α₁ α₂ ↦
    ∃ p ∈ V.pairs, p.lower.1 = α₁ ∧ α₂ ∈ K ∧ α₂ ⊂ p.upper.1 ∧ α₂ ≠ α₁ ∧ α₂.card = α₁.card
  have hstepWalk : ∀ {α₁ α₂ : Finset ι}, R α₁ α₂ →
      ∀ (h1 : α₁ ∈ K) (h2 : α₂ ∈ K),
        ∃ u : Face K, (K.hasseGradientDigraph V.pairs).Adj ⟨α₁, h1⟩ u ∧
          (K.hasseGradientDigraph V.pairs).Adj u ⟨α₂, h2⟩ := by
    rintro α₁ α₂ ⟨p, hpV, hlow, _, hssub, hne12, hcard12⟩ h1 h2
    refine ⟨p.upper,
      (Subtype.ext hlow : p.lower = ⟨α₁, h1⟩) ▸ K.hasseGradientDigraph_adj_of_mem hpV,
      K.hasseGradientDigraph_adj_down hssub.subset (by rw [p.card_eq, hlow, hcard12])
        fun ⟨q, hqV, hqlow, hqup⟩ ↦ by
          obtain rfl := V.isMatching.eq_of_upper_eq hqV hpV hqup
          exact hne12 ((congrArg Subtype.val hqlow.symm).trans hlow)⟩
  have hwalk : ∀ {α₁ α₂ : Finset ι}, Relation.TransGen R α₁ α₂ →
      ∃ (h1 : α₁ ∈ K) (h2 : α₂ ∈ K)
        (w : TauCeti.ArrowWalk (K.hasseGradientDigraph V.pairs).AdjHom ⟨α₁, h1⟩ ⟨α₂, h2⟩),
        0 < w.length := by
    intro α₁ α₂ htr
    induction htr with
    | @single b hR =>
      have ⟨p, _, hlow, h2K, _⟩ := hR
      obtain ⟨u, h1, h2⟩ := hstepWalk hR (hlow ▸ p.lower.2) h2K
      let w₀ : TauCeti.ArrowWalk (K.hasseGradientDigraph V.pairs).AdjHom
          ⟨α₁, hlow ▸ p.lower.2⟩ ⟨α₁, hlow ▸ p.lower.2⟩ :=
        TauCeti.ArrowWalk.nil (⟨α₁, hlow ▸ p.lower.2⟩ : Face K)
      exact ⟨_, h2K, (w₀.cons ⟨h1⟩).cons ⟨h2⟩, by change 0 < w₀.length + 1 + 1; omega⟩
    | @tail b c _ hR ih =>
      obtain ⟨h1K, hmidK, w₁, _⟩ := ih; have ⟨_, _, _, h2K, _⟩ := hR
      obtain ⟨u, h1, h2⟩ := hstepWalk hR hmidK h2K
      exact ⟨h1K, h2K, (w₁.cons ⟨h1⟩).cons ⟨h2⟩, by change 0 < w₁.length + 1 + 1; omega⟩
  have hirr : ∀ x ∈ Slow, ¬ Relation.TransGen R x x := fun x _ htr ↦ by
    obtain ⟨h1K, _, w, hpos⟩ := hwalk htr
    have := (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp V.isAcyclic) ⟨x, h1K⟩ w
    omega
  obtain ⟨α₀, hα₀Slow, hα₀min⟩ := exists_minimal_of_irrefl_transGen hSlow_ne R hirr
  obtain ⟨hα₀S, p₀, hp₀V, hp₀low, hp₀upStop⟩ := Finset.mem_filter.mp hα₀Slow
  obtain ⟨hp₀upS, hp₀upCard⟩ := Finset.mem_filter.mp hp₀upStop
  obtain ⟨hα₀M, hα₀L⟩ := (hmemS α₀).mp hα₀S
  obtain ⟨hτ₀M, hτ₀L⟩ := (hmemS p₀.upper.1).mp hp₀upS
  refine ⟨p₀, hp₀V, hp₀low.symm ▸ hα₀M, hp₀low.symm ▸ hα₀L, hτ₀M, hτ₀L,
    hp₀low.symm ▸ hα₀M, hτ₀M, p₀.lower_ssubset_upper, fun ω hωM hsub ↦ ?_⟩
  have hωL : ω ∉ L := fun hL ↦ hα₀L <| hp₀low ▸
    (L.isRelLowerSet_faces hL).2 hsub (K.isRelLowerSet_faces.prop_of_mem p₀.lower.2)
  have hωS : ω ∈ Sfin := (hmemS ω).mpr ⟨hωM, hωL⟩
  have hωle : ω.card ≤ m := Finset.le_sup (f := Finset.card) hωS
  have hlowCard : p₀.lower.1.card + 1 = m := by rw [← p₀.card_eq, hp₀upCard]
  have hcard_le := Finset.card_le_card hsub
  by_cases hceq : ω.card = p₀.lower.1.card
  · exact .inl (Finset.eq_of_subset_of_card_le hsub hceq.le).symm
  · right
    have hωStop : ω ∈ Stop := Finset.mem_filter.mpr ⟨hωS, by omega⟩
    obtain ⟨p, hpV, hpup, hplowS⟩ := hStop_upper ω hωStop
    by_contra hne_up
    have hne_p : p ≠ p₀ := fun h ↦ hne_up (hpup ▸ congrArg (fun q ↦ q.upper.1) h)
    have hne_low : p₀.lower.1 ≠ p.lower.1 := fun h ↦
      hne_p (V.isMatching.eq_of_lower_eq hpV hp₀V (Subtype.ext h.symm))
    exact hα₀min p.lower.1 (Finset.mem_filter.mpr ⟨hplowS, p, hpV, rfl, hpup.symm ▸ hωStop⟩)
      ⟨p, hpV, rfl, hMK hα₀M, by
          rw [hpup, ← hp₀low]
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ by
            have := congrArg Finset.card h; omega⟩,
        hp₀low ▸ hne_low, by have := p.card_eq; rw [hpup] at this; rw [← hp₀low]; omega⟩

/-- **Main $G$-Equivariant Discrete Morse Collapse Theorem**: for a finite abstract simplicial
complex `K` with an admissible $G$-action, a $G$-equivariant discrete gradient field `V`, and a
$G$-invariant $V$-saturated subcomplex `L ≤ K` containing all $V$-critical faces, `K` collapses
$G$-equivariantly to `L`. -/
theorem equivariantCollapsesTo_of_gradientField {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (hadm : IsAdmissibleAction G K)
    {V : K.DiscreteGradientField} (hV : IsEquivariantGradientField G K hadm.isSimplicial V)
    {L : PreAbstractSimplicialComplex ι}
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hLact : IsPreSimplicialAction G L)
    (hcrit : ∀ σ : Face K, K.IsCriticalFace V σ → σ.1 ∈ L)
    (hsat : ∀ p ∈ V.pairs, p.lower.1 ∈ L ↔ p.upper.1 ∈ L) :
    EquivariantCollapsesTo G K.toPreAbstractSimplicialComplex L := by
  classical
  have hLfin : L.faces.Finite := hfin.subset hLK
  have hmain : ∀ (n : ℕ) (M : PreAbstractSimplicialComplex ι),
      L ≤ M → (hMK : M ≤ K.toPreAbstractSimplicialComplex) → IsPreSimplicialAction G M →
      (∀ p ∈ V.pairs, p.lower.1 ∈ M ↔ p.upper.1 ∈ M) →
      ((hfin.subset hMK).toFinset \ hLfin.toFinset).card ≤ n → EquivariantCollapsesTo G M L := by
    intro n
    induction n with
    | zero =>
      intro M hLM hMK _ _ hcard
      have hemp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hML : M = L := by
        ext ω; change ω ∈ M ↔ ω ∈ L
        refine ⟨fun hωM ↦ by_contra fun hωL ↦ ?_, fun hωL ↦ hLM hωL⟩
        have : ω ∈ (hfin.subset hMK).toFinset \ hLfin.toFinset :=
          Finset.mem_sdiff.mpr ⟨(hfin.subset hMK).mem_toFinset.mpr hωM,
            fun h ↦ hωL (hLfin.mem_toFinset.mp h)⟩
        rw [hemp] at this; simp at this
      rw [hML]; exact EquivariantCollapsesTo.refl L
    | succ n ih =>
      intro M hLM hMK hMact hMsat hcard
      by_cases hne : ∃ ω, ω ∈ M ∧ ω ∉ L
      · obtain ⟨p₀, hp₀V, hlowM, hlowL, _hupM, hupL, hfree⟩ :=
          exists_freePair_in_sdiff hfin V hLM hMK hcrit hsat hMsat hne
        let M' : PreAbstractSimplicialComplex ι :=
          { faces := {ω | ω ∈ M ∧
              ∀ g : G, ω ≠ smulFinset g p₀.lower.1 ∧ ω ≠ smulFinset g p₀.upper.1}
            isRelLowerSet_faces := fun {_} hω ↦
              ⟨(M.isRelLowerSet_faces hω.1).1, fun _ hηω hηne ↦
                ⟨(M.isRelLowerSet_faces hω.1).2 hηω hηne, fun g ↦
                  let hfg := isFreePair_smulFinset hMact hfree g
                  ⟨fun h1 ↦ (hfg.eq_lower_or_eq_upper hω.1 (h1 ▸ hηω)).elim (hω.2 g).1 (hω.2 g).2,
                   fun h2 ↦ (hfg.eq_lower_or_eq_upper hω.1 (Finset.Subset.trans
                    ((smulFinset_ssubset_iff g).mpr p₀.lower_ssubset_upper).subset
                    (h2 ▸ hηω))).elim (hω.2 g).1 (hω.2 g).2⟩⟩⟩ }
        have hM'M : M' ≤ M := fun _ hω ↦ hω.1
        have hM'K : M' ≤ K.toPreAbstractSimplicialComplex := hM'M.trans hMK
        have hLM' : L ≤ M' := fun ω hωL ↦ ⟨hLM hωL, fun g ↦
          ⟨fun h1 ↦ hlowL (by
            have h := hLact g⁻¹ ω hωL; rw [h1, smulFinset_inv_smul] at h; exact h),
           fun h2 ↦ hupL (by
            have h := hLact g⁻¹ ω hωL; rw [h2, smulFinset_inv_smul] at h; exact h)⟩⟩
        have hM'act : IsPreSimplicialAction G M' := fun g ω hω ↦
          ⟨hMact g ω hω.1, fun h ↦
            ⟨fun h1 ↦ (hω.2 (g⁻¹ * h)).1
              (by simpa [← smulFinset_mul] using congrArg (smulFinset g⁻¹) h1),
             fun h2 ↦ (hω.2 (g⁻¹ * h)).2
              (by simpa [← smulFinset_mul] using congrArg (smulFinset g⁻¹) h2)⟩⟩
        have hstep : EquivariantElementaryCollapse G M M' :=
          ⟨⟨hMact, fun g σ hσ ↦ hadm.2 g σ (hMK hσ)⟩, hM'act, hfin.subset hMK,
            p₀.lower.1, p₀.upper.1, hfree, fun _ ↦ Iff.rfl⟩
        have hM'sat : ∀ p ∈ V.pairs, p.lower.1 ∈ M' ↔ p.upper.1 ∈ M' := fun p hpV ↦ by
          have hpair : ∀ g : G, (p.lower.1 ≠ smulFinset g p₀.lower.1 ∧
              p.lower.1 ≠ smulFinset g p₀.upper.1) ↔
              (p.upper.1 ≠ smulFinset g p₀.lower.1 ∧ p.upper.1 ≠ smulFinset g p₀.upper.1) :=
            fun g ↦ by
              have hgp₀ := hV g p₀ hp₀V
              have h1 : p.lower.1 ≠ smulFinset g p₀.upper.1 := fun h ↦
                V.isMatching.lower_ne_upper hpV hgp₀ (Subtype.ext h)
              have h2 : p.upper.1 ≠ smulFinset g p₀.lower.1 := fun h ↦
                V.isMatching.lower_ne_upper hgp₀ hpV (Subtype.ext h.symm)
              have h3 : p.lower.1 = smulFinset g p₀.lower.1 ↔
                  p.upper.1 = smulFinset g p₀.upper.1 :=
                ⟨fun h ↦ congrArg (fun q : K.PrimitiveVectorField ↦ q.upper.1)
                    (V.isMatching.eq_of_lower_eq hpV hgp₀ (Subtype.ext h)),
                 fun h ↦ congrArg (fun q : K.PrimitiveVectorField ↦ q.lower.1)
                    (V.isMatching.eq_of_upper_eq hpV hgp₀ (Subtype.ext h))⟩
              tauto
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hMsat p hpV).mp h1, fun g ↦ (hpair g).mp (h2 g)⟩,
            fun ⟨h1, h2⟩ ↦ ⟨(hMsat p hpV).mpr h1, fun g ↦ (hpair g).mpr (h2 g)⟩⟩
        have hlt : ((hfin.subset hM'K).toFinset \ hLfin.toFinset).card <
            ((hfin.subset hMK).toFinset \ hLfin.toFinset).card := by
          refine Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨fun ω hω ↦ ?_, fun heq ↦ ?_⟩)
          · simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset] at hω ⊢; exact ⟨hM'M hω.1, hω.2⟩
          · have hmem : p₀.lower.1 ∈ (hfin.subset hMK).toFinset \ hLfin.toFinset :=
              Finset.mem_sdiff.mpr ⟨(hfin.subset hMK).mem_toFinset.mpr hlowM,
                fun h ↦ hlowL (hLfin.mem_toFinset.mp h)⟩
            rw [← heq] at hmem
            exact (((hfin.subset hM'K).mem_toFinset.mp (Finset.mem_sdiff.mp hmem).1).2 1).1
              (by simp)
        exact EquivariantCollapsesTo.head hstep (ih M' hLM' hM'K hM'act hM'sat (by omega))
      · have hML : M = L := by
          ext ω; change ω ∈ M ↔ ω ∈ L
          exact ⟨fun hωM ↦ by_contra fun hωL ↦ hne ⟨ω, hωM, hωL⟩, fun hωL ↦ hLM hωL⟩
        rw [hML]; exact EquivariantCollapsesTo.refl L
  exact hmain ((hfin.toFinset \ hLfin.toFinset).card) K.toPreAbstractSimplicialComplex hLK le_rfl
    hadm.isSimplicial (fun p _ ↦ ⟨fun _ ↦ p.upper.2, fun _ ↦ p.lower.2⟩) le_rfl

/-- Ambient simplicial collapse corollary of the $G$-equivariant discrete Morse collapse theorem.
-/
theorem collapsesTo_of_equivariantGradientField {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) (hadm : IsAdmissibleAction G K)
    {V : K.DiscreteGradientField} (hV : IsEquivariantGradientField G K hadm.isSimplicial V)
    {L : PreAbstractSimplicialComplex ι}
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hLact : IsPreSimplicialAction G L)
    (hcrit : ∀ σ : Face K, K.IsCriticalFace V σ → σ.1 ∈ L)
    (hsat : ∀ p ∈ V.pairs, p.lower.1 ∈ L ↔ p.upper.1 ∈ L) :
    K.toPreAbstractSimplicialComplex.CollapsesTo L :=
  (equivariantCollapsesTo_of_gradientField hfin hadm hV hLK hLact hcrit hsat).collapsesTo

/-- Fixed-subcomplex collapse corollary: a $G$-equivariant discrete Morse collapse of `K` onto `L`
simultaneously collapses $K^G$ onto $L^G$. -/
theorem fixedSubcomplex_collapsesTo_of_equivariantGradientField
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (hadm : IsAdmissibleAction G K)
    {V : K.DiscreteGradientField} (hV : IsEquivariantGradientField G K hadm.isSimplicial V)
    {L : PreAbstractSimplicialComplex ι}
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hLact : IsPreSimplicialAction G L)
    (hcrit : ∀ σ : Face K, K.IsCriticalFace V σ → σ.1 ∈ L)
    (hsat : ∀ p ∈ V.pairs, p.lower.1 ∈ L ↔ p.upper.1 ∈ L) :
    (fixedSubcomplex G K).CollapsesTo (fixedPreSubcomplex G L) :=
  (equivariantCollapsesTo_of_gradientField hfin hadm hV hLK hLact hcrit hsat).fixed_collapsesTo

/-- Homotopy equivalence on $G$-fixed realizations induced by a $G$-equivariant discrete gradient
field. -/
theorem fixedSubcomplex_preRealization_homotopyEquiv_of_equivariantGradientField
    {K : AbstractSimplicialComplex ι} (hfin : K.faces.Finite) (hadm : IsAdmissibleAction G K)
    {V : K.DiscreteGradientField} (hV : IsEquivariantGradientField G K hadm.isSimplicial V)
    {L : PreAbstractSimplicialComplex ι}
    (hLK : L ≤ K.toPreAbstractSimplicialComplex) (hLact : IsPreSimplicialAction G L)
    (hcrit : ∀ σ : Face K, K.IsCriticalFace V σ → σ.1 ∈ L)
    (hsat : ∀ p ∈ V.pairs, p.lower.1 ∈ L ↔ p.upper.1 ∈ L) :
    Nonempty
      ({x : Realization (⊤ : AbstractSimplicialComplex ι) //
          x.1.support ∈ fixedSubcomplex G K} ≃ₕ
        {x : Realization (⊤ : AbstractSimplicialComplex ι) //
          x.1.support ∈ fixedPreSubcomplex G L}) :=
  (equivariantCollapsesTo_of_gradientField hfin hadm hV hLK hLact hcrit
    hsat).fixed_preRealization_homotopyEquiv

end EquivariantCollapse

/-! ### Section 2: ℤ/2ℤ-Equivariant Subdivided Suspension & Non-Admissibility Witness -/

section EquivariantWitness

/-- Five-vertex set for the subdivided suspension of an interval, with two poles (`north`, `south`)
and a three-vertex subdivided equator (`west`, `center`, `east`). -/
inductive SuspVertex : Type
  | north | south | west | center | east
  deriving DecidableEq, Repr

/-- Pole-swapping involution on `SuspVertex` fixing the equator `west, center, east`. -/
def swapSusp : SuspVertex → SuspVertex
  | .north => .south | .south => .north | v => v

/-- Evaluation of `swapSusp` on vertices. -/
theorem swapSusp_apply (v : SuspVertex) :
    swapSusp v = match v with | .north => .south | .south => .north | x => x := by
  cases v <;> rfl

/-- `swapSusp` sends `north` to `south`. -/
@[simp] theorem swapSusp_north : swapSusp .north = .south := by rfl

/-- `swapSusp` sends `south` to `north`. -/
@[simp] theorem swapSusp_south : swapSusp .south = .north := by rfl

/-- `swapSusp` fixes `west`. -/
@[simp] theorem swapSusp_west : swapSusp .west = .west := by rfl

/-- `swapSusp` fixes `center`. -/
@[simp] theorem swapSusp_center : swapSusp .center = .center := by rfl

/-- `swapSusp` fixes `east`. -/
@[simp] theorem swapSusp_east : swapSusp .east = .east := by rfl

/-- $\mathbb{Z}/2\mathbb{Z}$-action on `SuspVertex` swapping `north ↔ south` and fixing
`west, center, east`. -/
instance instMulActionSuspVertex : MulAction (Multiplicative (ZMod 2)) SuspVertex where
  smul g v := if Multiplicative.toAdd g = 0 then v else swapSusp v
  one_smul v := by
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then v else swapSusp v) = v
    simp [toAdd_one]
  mul_smul g h v := by
    change (if Multiplicative.toAdd (g * h) = 0 then v else swapSusp v) =
      if Multiplicative.toAdd g = 0 then
        (if Multiplicative.toAdd h = 0 then v else swapSusp v)
      else swapSusp (if Multiplicative.toAdd h = 0 then v else swapSusp v)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with hg | hg <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd h) with hh | hh <;>
      cases v <;> simp [swapSusp, toAdd_mul, hg, hh, h11]

/-- Generating triangles of the subdivided suspension complex on `SuspVertex`. -/
def suspTriangles : Finset (Finset SuspVertex) :=
  {{.north, .west, .center}, {.north, .center, .east},
   {.south, .west, .center}, {.south, .center, .east}}

/-- Membership characterization for `suspTriangles`. -/
theorem mem_suspTriangles_iff {t : Finset SuspVertex} :
    t ∈ suspTriangles ↔
      t = {.north, .west, .center} ∨ t = {.north, .center, .east} ∨
        t = {.south, .west, .center} ∨ t = {.south, .center, .east} := by
  simp only [suspTriangles, Finset.mem_insert, Finset.mem_singleton]

/-- The subdivided suspension of a 2-edge interval, carrying a $\mathbb{Z}/2\mathbb{Z}$ reflection
across its fixed equator `west — center — east`. -/
def subdividedSuspension : AbstractSimplicialComplex SuspVertex where
  faces := {σ | σ.Nonempty ∧ ∃ t ∈ suspTriangles, σ ⊆ t}
  isRelLowerSet_faces := fun {_} ⟨hσ, t, ht, hsub⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, t, ht, hτσ.trans hsub⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    cases v
    · exact ⟨{.north, .west, .center}, by simp [suspTriangles], by decide⟩
    · exact ⟨{.south, .west, .center}, by simp [suspTriangles], by decide⟩
    · exact ⟨{.north, .west, .center}, by simp [suspTriangles], by decide⟩
    · exact ⟨{.north, .west, .center}, by simp [suspTriangles], by decide⟩
    · exact ⟨{.north, .center, .east}, by simp [suspTriangles], by decide⟩⟩

/-- Membership characterization for `subdividedSuspension`. -/
@[grind =] theorem mem_subdividedSuspension_iff {σ : Finset SuspVertex} :
    σ ∈ subdividedSuspension ↔ σ.Nonempty ∧ ∃ t ∈ suspTriangles, σ ⊆ t := by rfl

private def suspFaces : Finset (Finset SuspVertex) :=
  {{.north}, {.south}, {.west}, {.center}, {.east},
   {.north, .west}, {.north, .center}, {.north, .east},
   {.south, .west}, {.south, .center}, {.south, .east},
   {.west, .center}, {.center, .east},
   {.north, .west, .center}, {.north, .center, .east},
   {.south, .west, .center}, {.south, .center, .east}}

private lemma mem_susp_iff_faces {σ : Finset SuspVertex} :
    σ ∈ subdividedSuspension ↔ σ ∈ suspFaces := by
  rw [mem_subdividedSuspension_iff]
  constructor
  · rintro ⟨hne, t, ht, hsub⟩
    have hpow : ∀ r ∈ suspTriangles, ∀ s ∈ r.powerset, s.Nonempty → s ∈ suspFaces := by decide
    exact hpow t ht σ (Finset.mem_powerset.mpr hsub) hne
  · exact (by decide : ∀ s ∈ suspFaces, s.Nonempty ∧ ∃ t ∈ suspTriangles, s ⊆ t) σ

/-- `subdividedSuspension` has finitely many faces. -/
theorem finite_faces_subdividedSuspension : subdividedSuspension.faces.Finite :=
  (suspFaces : Set (Finset SuspVertex)).toFinite.subset fun _ h ↦ mem_susp_iff_faces.mp h

private lemma smul_suspVertex_eq (g : Multiplicative (ZMod 2)) (v : SuspVertex) :
    g • v = if Multiplicative.toAdd g = 0 then v else swapSusp v := rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-action on `subdividedSuspension` is admissible. -/
theorem isAdmissibleAction_subdividedSuspension :
    IsAdmissibleAction (Multiplicative (ZMod 2)) subdividedSuspension := by
  rw [isAdmissibleAction_iff_image]
  constructor
  · intro g σ hσ
    obtain ⟨hne, t, ht, hsub⟩ := mem_subdividedSuspension_iff.mp hσ
    refine mem_subdividedSuspension_iff.mpr ⟨hne.image _, ?_⟩
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with hg | hg
    · have himg : σ.image (g • ·) = σ := by ext v; simp [smul_suspVertex_eq, hg]
      exact ⟨t, ht, himg.symm ▸ hsub⟩
    · refine ⟨t.image (g • ·), ?_, Finset.image_subset_image hsub⟩
      have hact : ∀ s : Finset SuspVertex, s.image (g • ·) = s.image swapSusp := fun s ↦ by
        ext v; simp [smul_suspVertex_eq, hg]
      rw [hact]
      exact (by decide : ∀ r ∈ suspTriangles, r.image swapSusp ∈ suspTriangles) t ht
  · intro g σ hσ hinv v hv
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with hg | hg
    · simp [smul_suspVertex_eq, hg]
    · obtain ⟨_, t, ht, hsub⟩ := mem_subdividedSuspension_iff.mp hσ
      have hact : g • v = swapSusp v := by simp [smul_suspVertex_eq, hg]
      have hmem : swapSusp v ∈ σ := by rw [← hinv]; exact Finset.mem_image.mpr ⟨v, hv, hact⟩
      have hv_t := hsub hv; have hsv_t := hsub hmem
      simp only [suspTriangles, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> cases v <;>
        first | (simp [swapSusp] at hv_t hsv_t; done) | (simpa [swapSusp] using hact)

private def suspFullRawPairs : Finset (Finset SuspVertex × Finset SuspVertex) :=
  {({.north, .west}, {.north, .west, .center}), ({.south, .west}, {.south, .west, .center}),
   ({.north, .east}, {.north, .center, .east}), ({.south, .east}, {.south, .center, .east}),
   ({.north}, {.north, .center}), ({.south}, {.south, .center}),
   ({.west}, {.west, .center}), ({.east}, {.center, .east})}

private def suspRank (σ : Finset SuspVertex) : ℕ :=
  if σ = {.center} then 0
  else if σ ∈ ({ {.west, .center}, {.center, .east} } : Finset (Finset SuspVertex)) then 1
  else if σ ∈ ({ {.west}, {.east} } : Finset (Finset SuspVertex)) then 2
  else if σ ∈ ({ {.north, .center}, {.south, .center} } : Finset (Finset SuspVertex)) then 3
  else if σ ∈ ({ {.north}, {.south} } : Finset (Finset SuspVertex)) then 4
  else if σ ∈ suspTriangles then 5 else 6

/-- $\mathbb{Z}/2\mathbb{Z}$-equivariant discrete gradient field on `subdividedSuspension` whose
unique critical face is the fixed center vertex `{.center}`. -/
def suspFullGradientField : subdividedSuspension.DiscreteGradientField where
  pairs := {p | (p.lower.1, p.upper.1) ∈ suspFullRawPairs}
  isMatching := subdividedSuspension.isMatching_iff.mpr fun p hp q hq hne ↦ by
    have hneq : (p.lower.1, p.upper.1) ≠ (q.lower.1, q.upper.1) := fun h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h; cases p; cases q; simp only at h1 h2
      exact hne (by congr 1 <;> exact Subtype.ext (by assumption))
    obtain ⟨h1, h2, h3, h4⟩ := (by decide : ∀ a ∈ suspFullRawPairs, ∀ b ∈ suspFullRawPairs,
      a ≠ b → a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2) _ hp _ hq hneq
    exact ⟨fun h ↦ h1 (congrArg Subtype.val h), fun h ↦ h2 (congrArg Subtype.val h),
      fun h ↦ h3 (congrArg Subtype.val h), fun h ↦ h4 (congrArg Subtype.val h)⟩
  isAcyclic := isAcyclic_hasseGradientDigraph_of_rank _ suspRank fun {u v} hadj ↦ by
    have hup : ∀ p ∈ suspFullRawPairs, suspRank p.2 < suspRank p.1 := by decide
    have hdn : ∀ u ∈ suspFaces, ∀ v ∈ suspFaces,
        v ⊆ u → u.card = v.card + 1 → (v, u) ∉ suspFullRawPairs →
          suspRank v < suspRank u := by decide
    rcases subdividedSuspension.hasseGradientDigraph_adj.mp hadj with
      ⟨p, hp, h1, h2⟩ | ⟨hsub, hcard, hnot⟩
    · simpa [h1, h2] using hup _ hp
    · exact hdn u.1 (mem_susp_iff_faces.mp u.2) v.1 (mem_susp_iff_faces.mp v.2)
        hsub hcard fun hm ↦ hnot ⟨⟨v, u, hsub, hcard⟩, hm, rfl, rfl⟩

/-- Explicit characterization of the matched pairs in `suspFullGradientField`. -/
theorem mem_suspFullGradientField_pairs_iff
    {p : subdividedSuspension.PrimitiveVectorField} :
    p ∈ suspFullGradientField.pairs ↔
      (p.lower.1, p.upper.1) = ({.north, .west}, {.north, .west, .center}) ∨
      (p.lower.1, p.upper.1) = ({.south, .west}, {.south, .west, .center}) ∨
      (p.lower.1, p.upper.1) = ({.north, .east}, {.north, .center, .east}) ∨
      (p.lower.1, p.upper.1) = ({.south, .east}, {.south, .center, .east}) ∨
      (p.lower.1, p.upper.1) = ({.north}, {.north, .center}) ∨
      (p.lower.1, p.upper.1) = ({.south}, {.south, .center}) ∨
      (p.lower.1, p.upper.1) = ({.west}, {.west, .center}) ∨
      (p.lower.1, p.upper.1) = ({.east}, {.center, .east}) := by
  change (p.lower.1, p.upper.1) ∈ suspFullRawPairs ↔ _
  simp only [suspFullRawPairs, Finset.mem_insert, Finset.mem_singleton]

/-- Characterization of criticality for `suspFullGradientField`. -/
theorem isCriticalFace_suspFullGradientField_iff (σ : Face subdividedSuspension) :
    subdividedSuspension.IsCriticalFace suspFullGradientField σ ↔ σ.1 = {.center} := by
  have hdec : ∀ τ ∈ suspFaces, (∀ q ∈ suspFullRawPairs, τ ≠ q.1 ∧ τ ≠ q.2) ↔ τ = {.center} := by
    decide
  have hpm : ∀ r ∈ suspFullRawPairs,
      r.1 ∈ suspFaces ∧ r.2 ∈ suspFaces ∧ r.1 ⊆ r.2 ∧ r.2.card = r.1.card + 1 := by decide
  rw [subdividedSuspension.isCriticalFace_iff, ← hdec σ.1 (mem_susp_iff_faces.mp σ.2)]
  refine ⟨fun h q hq ↦ ?_, fun h p hp ↦
    let hq := h (p.lower.1, p.upper.1) hp
    ⟨fun heq ↦ hq.1 (congrArg Subtype.val heq), fun heq ↦ hq.2 (congrArg Subtype.val heq)⟩⟩
  obtain ⟨h1, h2, hsub, hcard⟩ := hpm q hq
  have hp := h ⟨⟨q.1, mem_susp_iff_faces.mpr h1⟩,
    ⟨q.2, mem_susp_iff_faces.mpr h2⟩, hsub, hcard⟩ hq
  exact ⟨fun heq ↦ hp.1 (Subtype.ext heq), fun heq ↦ hp.2 (Subtype.ext heq)⟩

/-- `suspFullGradientField` is $\mathbb{Z}/2\mathbb{Z}$-equivariant. -/
theorem isEquivariant_suspFullGradientField :
    IsEquivariantGradientField (Multiplicative (ZMod 2)) subdividedSuspension
      isAdmissibleAction_subdividedSuspension.isSimplicial suspFullGradientField := by
  intro g p hp
  change (smulFinset g p.lower.1, smulFinset g p.upper.1) ∈ suspFullRawPairs
  rw [smulFinset_eq_image, smulFinset_eq_image]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with hg | hg
  · have h1 : p.lower.1.image (g • ·) = p.lower.1 := by ext v; simp [smul_suspVertex_eq, hg]
    have h2 : p.upper.1.image (g • ·) = p.upper.1 := by ext v; simp [smul_suspVertex_eq, hg]
    rw [h1, h2]; exact hp
  · have h1 : p.lower.1.image (g • ·) = p.lower.1.image swapSusp := by
      ext v; simp [smul_suspVertex_eq, hg]
    have h2 : p.upper.1.image (g • ·) = p.upper.1.image swapSusp := by
      ext v; simp [smul_suspVertex_eq, hg]
    rw [h1, h2]
    exact (by decide : ∀ q ∈ suspFullRawPairs,
      (q.1.image swapSusp, q.2.image swapSusp) ∈ suspFullRawPairs) (p.lower.1, p.upper.1) hp

/-- `subdividedSuspension` has $c_0 = 1$ critical vertex and $c_q = 0$ for every $q \ge 1$ under
`suspFullGradientField`. -/
theorem criticalCount_suspFullGradientField :
    criticalCount subdividedSuspension suspFullGradientField 0 = 1 ∧
      ∀ q : ℕ, 0 < q → criticalCount subdividedSuspension suspFullGradientField q = 0 := by
  constructor
  · let c0 : subdividedSuspension.CriticalCell suspFullGradientField 0 :=
      ⟨⟨⟨{.center}, mem_susp_iff_faces.mpr (by decide)⟩, by decide⟩,
        (isCriticalFace_suspFullGradientField_iff _).mpr rfl⟩
    have : Unique (subdividedSuspension.CriticalCell suspFullGradientField 0) :=
      ⟨⟨c0⟩, fun c ↦ by
        apply CriticalCell.ext
        exact (isCriticalFace_suspFullGradientField_iff c.1.1).mp c.2⟩
    simp [criticalCount_def]
  · intro q hq
    have : IsEmpty (subdividedSuspension.CriticalCell suspFullGradientField q) :=
      ⟨fun c ↦ by
        have hval := (isCriticalFace_suspFullGradientField_iff c.1.1).mp c.2
        have hcard := c.1.2
        rw [hval] at hcard; simp at hcard; omega⟩
    simp [criticalCount_def]

/-- `subdividedSuspension` collapses $\mathbb{Z}/2\mathbb{Z}$-equivariantly onto the single fixed
center vertex `{.center}`, simultaneously collapsing its fixed equator subcomplex onto
`{.center}`. -/
theorem subdividedSuspension_equivariantCollapsesTo_center :
    EquivariantCollapsesTo (Multiplicative (ZMod 2))
      subdividedSuspension.toPreAbstractSimplicialComplex
      (PreAbstractSimplicialComplex.point SuspVertex.center) ∧
    (fixedSubcomplex (Multiplicative (ZMod 2)) subdividedSuspension).CollapsesTo
      (PreAbstractSimplicialComplex.point SuspVertex.center) := by
  have hfixC : ∀ g : Multiplicative (ZMod 2), g • SuspVertex.center = SuspVertex.center :=
    fun g ↦ by rw [smul_suspVertex_eq]; split_ifs <;> rfl
  have hLact : IsPreSimplicialAction (Multiplicative (ZMod 2))
      (PreAbstractSimplicialComplex.point SuspVertex.center) := fun g σ hσ ↦ by
    rw [PreAbstractSimplicialComplex.mem_point] at hσ ⊢
    rw [hσ, smulFinset_singleton, hfixC g]
  have hcrit : ∀ σ : Face subdividedSuspension,
      subdividedSuspension.IsCriticalFace suspFullGradientField σ →
      σ.1 ∈ PreAbstractSimplicialComplex.point SuspVertex.center := fun σ hσ ↦
    (PreAbstractSimplicialComplex.mem_point).mpr
      ((isCriticalFace_suspFullGradientField_iff σ).mp hσ)
  have hsat : ∀ p ∈ suspFullGradientField.pairs,
      p.lower.1 ∈ PreAbstractSimplicialComplex.point SuspVertex.center ↔
      p.upper.1 ∈ PreAbstractSimplicialComplex.point SuspVertex.center := fun p hp ↦ by
    simp only [PreAbstractSimplicialComplex.mem_point]
    have hno := (by decide : ∀ q ∈ suspFullRawPairs,
      q.1 ≠ {.center} ∧ q.2 ≠ {.center}) (p.lower.1, p.upper.1) hp
    exact ⟨fun h ↦ (hno.1 h).elim, fun h ↦ (hno.2 h).elim⟩
  have heq := equivariantCollapsesTo_of_gradientField finite_faces_subdividedSuspension
    isAdmissibleAction_subdividedSuspension isEquivariant_suspFullGradientField
    (PreAbstractSimplicialComplex.point_le_iff.mpr (subdividedSuspension.singleton_mem .center))
    hLact hcrit hsat
  have hfix_pt : fixedPreSubcomplex (Multiplicative (ZMod 2))
      (PreAbstractSimplicialComplex.point SuspVertex.center) =
      PreAbstractSimplicialComplex.point SuspVertex.center := by
    ext σ; change σ ∈ fixedPreSubcomplex _ _ ↔ σ ∈ PreAbstractSimplicialComplex.point _
    rw [mem_fixedPreSubcomplex_iff, PreAbstractSimplicialComplex.mem_point]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun g v hv ↦ by
      rw [h, Finset.mem_singleton] at hv; subst hv; exact hfixC g⟩⟩
  exact ⟨heq, hfix_pt ▸ heq.fixed_collapsesTo⟩

/-- Two-vertex type for the negative sharpness witness showing that admissibility is necessary. -/
inductive EdgeVertex : Type
  | left | right
  deriving DecidableEq, Repr

/-- Swap involution on `EdgeVertex`. -/
def swapEdge : EdgeVertex → EdgeVertex
  | .left => .right | .right => .left

/-- Evaluation of `swapEdge` on vertices. -/
theorem swapEdge_apply (v : EdgeVertex) :
    swapEdge v = match v with | .left => .right | .right => .left := by
  cases v <;> rfl

/-- Evaluation of `swapEdge` on `EdgeVertex.left`. -/
@[simp] theorem swapEdge_left : swapEdge .left = .right := by rfl

/-- Evaluation of `swapEdge` on `EdgeVertex.right`. -/
@[simp] theorem swapEdge_right : swapEdge .right = .left := by rfl

/-- Swap $\mathbb{Z}/2\mathbb{Z}$-action on `EdgeVertex`. -/
instance instMulActionEdgeVertex : MulAction (Multiplicative (ZMod 2)) EdgeVertex where
  smul g v := if Multiplicative.toAdd g = 0 then v else swapEdge v
  one_smul v := by
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then v else swapEdge v) = v
    simp [toAdd_one]
  mul_smul g h v := by
    change (if Multiplicative.toAdd (g * h) = 0 then v else swapEdge v) =
      if Multiplicative.toAdd g = 0 then
        (if Multiplicative.toAdd h = 0 then v else swapEdge v)
      else swapEdge (if Multiplicative.toAdd h = 0 then v else swapEdge v)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with hg | hg <;>
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd h) with hh | hh <;>
      cases v <;> simp [swapEdge, toAdd_mul, hg, hh, h11]

/-- **Negative sharpness witness**: the swap $\mathbb{Z}/2\mathbb{Z}$-action on the 1-simplex
`⊤ : AbstractSimplicialComplex EdgeVertex` is simplicial but fails Bredon/Freij admissibility
because `{.left, .right}` is stabilized setwise without being fixed pointwise. -/
theorem simplicial_not_admissible_edgeSwap :
    IsSimplicialAction (Multiplicative (ZMod 2)) (⊤ : AbstractSimplicialComplex EdgeVertex) ∧
      ¬ IsAdmissibleAction (Multiplicative (ZMod 2))
          (⊤ : AbstractSimplicialComplex EdgeVertex) := by
  refine ⟨fun g σ hσ ↦ ?_, fun hadm ↦ ?_⟩
  · change (smulFinset g σ).Nonempty
    rw [smulFinset_def, Finset.map_nonempty]; exact hσ
  · let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
    let e : Finset EdgeVertex := {.left, .right}
    have he : e ∈ (⊤ : AbstractSimplicialComplex EdgeVertex) := Finset.insert_nonempty _ _
    have hact : ∀ v : EdgeVertex, g • v = swapEdge v := fun v ↦ by
      change (if Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2)) = 0
        then v else swapEdge v) = swapEdge v
      simp
    have hinv : smulFinset g e = e := by
      rw [smulFinset_eq_image]; ext v
      simp only [Finset.mem_image, hact, e, Finset.mem_insert, Finset.mem_singleton]
      cases v <;> simp [swapEdge]
    have hfix : g • EdgeVertex.left = EdgeVertex.left :=
      (isAdmissibleAction_def (Multiplicative (ZMod 2))
        (⊤ : AbstractSimplicialComplex EdgeVertex) ▸ hadm).2
        g e he hinv .left (Finset.mem_insert_self _ _)
    rw [hact] at hfix; cases hfix

end EquivariantWitness

end PaperLib.AlgebraicTopology.EquivariantMorseBetti
