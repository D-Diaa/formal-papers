module
public import PaperLib.Combinatorics.Graph.Biadjacency
public import PaperLib.Combinatorics.Graph.Tree
public import PaperLib.RepresentationTheory.FDRep.Semisimple
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import TauCeti.Combinatorics.Graph.Connectivity.Component
public import TauCeti.Combinatorics.Graph.Isomorphism
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Character
public import TauCeti.RepresentationTheory.CharacterTable.TensorGeneration
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Quotient
public import TauCeti.RepresentationTheory.Tensor.Power
import PaperLib.RepresentationTheory.FDRep.Closed
import PaperLib.RepresentationTheory.Induction.Duality
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.CategoryTheory.Action.Monoidal
import TauCeti.CategoryTheory.Action.Restriction
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive
import TauCeti.CategoryTheory.Semisimple.Finrank
import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Character
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.Mackey.Dihedral

/-!
# McKay Multiplicity, Adjacency Matrices, and Undirected McKay Graphs
Foundational API for McKay graphs of `V : FDRep k G` on `TauCeti.SimpleClasses (FDRep k G)`.

## Main declarations
- `PaperLib.FDRep.mckayMultiplicity`, `PaperLib.FDRep.mckayAdjMatrix`,
  `PaperLib.FDRep.IsUndirectedMcKayGraph`, `PaperLib.FDRep.IsSimplyLacedMcKayGraph`,
  `PaperLib.FDRep.mckayMultiplicity_rightDual`,
  `PaperLib.FDRep.isUndirectedMcKayGraph_iff_nonempty_iso_rightDual`,
  `PaperLib.FDRep.isUndirectedMcKayGraph_iff_character_inv_eq`,
  `PaperLib.FDRep.isUndirectedMcKayGraph_iff_character_eq_star`, `PaperLib.FDRep.mckayEdgeBound`,
  `PaperLib.FDRep.mckayGraph`, `PaperLib.FDRep.mckayPrincipalVertex`,
  `PaperLib.FDRep.mckayPrincipalComponent`, `PaperLib.FDRep.IsUndirectedMcKayForest`,
  `PaperLib.FDRep.IsUndirectedMcKayTree`, `PaperLib.FDRep.quotientOfKer`,
  `PaperLib.FDRep.finrank_eq_one_iff_forall_sum_mckayMultiplicity`,
  `PaperLib.FDRep.connected_mckayGraph_iff_injective`, `PaperLib.Graph.hedgehog`,
  `PaperLib.FDRep.mckayZModTwoSignRep`, `PaperLib.FDRep.dihedralThreeReflRep`.
-/

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped BigOperators Graph Matrix Sym2 ZeroObject
universe u v w

/-! ### 1. Directed McKay Multiplicity, Adjacency Matrix, and Self-Duality -/
namespace PaperLib.FDRep
section DirectedMcKay
variable {k : Type u} {G : Type v} [Field k] [Group G]
/-- Directed McKay multiplicity `Module.finrank k (μ.repr ⊗ V ⟶ τ.repr)`. -/
noncomputable def mckayMultiplicity (V : FDRep k G) (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    ℕ := Module.finrank k (μ.repr ⊗ V ⟶ τ.repr)
/-- Explicit unfolding equation for `PaperLib.FDRep.mckayMultiplicity`. -/
theorem mckayMultiplicity_def (V : FDRep k G) (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity V μ τ = Module.finrank k (μ.repr ⊗ V ⟶ τ.repr) := (rfl)
/-- Isomorphic representations have identical McKay multiplicities. -/
theorem mckayMultiplicity_eq_of_iso {V W : FDRep k G} (e : V ≅ W)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) : mckayMultiplicity V μ τ = mckayMultiplicity W μ τ :=
  (CategoryTheory.Linear.homCongr k (whiskerLeftIso μ.repr e) (Iso.refl τ.repr)).finrank_eq
/-- The zero representation has zero McKay multiplicities everywhere. -/
@[simp] theorem mckayMultiplicity_zero (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity (0 : FDRep k G) μ τ = 0 := by
  have hz : IsZero (μ.repr ⊗ (0 : FDRep k G)) := (tensorLeft μ.repr).map_isZero (isZero_zero _)
  have : Subsingleton (μ.repr ⊗ (0 : FDRep k G) ⟶ τ.repr) := ⟨fun f g ↦ hz.eq_of_src f g⟩
  exact Module.finrank_zero_of_subsingleton
/-- Directed McKay multiplicity is additive on binary biproducts. -/
@[simp] theorem mckayMultiplicity_biprod (V W : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity (V ⊞ W) μ τ = mckayMultiplicity V μ τ + mckayMultiplicity W μ τ := by
  let e : (μ.repr ⊗ (V ⊞ W) ⟶ τ.repr) ≃ₗ[k] (μ.repr ⊗ V ⟶ τ.repr) × (μ.repr ⊗ W ⟶ τ.repr) :=
    { toFun := fun f ↦ (μ.repr ◁ biprod.inl ≫ f, μ.repr ◁ biprod.inr ≫ f)
      invFun := fun p ↦ μ.repr ◁ biprod.fst ≫ p.1 + μ.repr ◁ biprod.snd ≫ p.2
      left_inv := fun f ↦ by
        simp only [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        rw [← Preadditive.add_comp, ← MonoidalPreadditive.whiskerLeft_add, biprod.total,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
      right_inv := fun p ↦ Prod.ext
        (by simp [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp])
        (by simp [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp])
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [mckayMultiplicity_def, mckayMultiplicity_def, mckayMultiplicity_def, e.finrank_eq,
    Module.finrank_prod]
/-- Directed McKay adjacency matrix of `V : FDRep k G` with integer entries. -/
noncomputable def mckayAdjMatrix (V : FDRep k G) :
    Matrix (TauCeti.SimpleClasses (FDRep k G)) (TauCeti.SimpleClasses (FDRep k G)) ℤ :=
  Matrix.of fun μ τ ↦ (mckayMultiplicity V μ τ : ℤ)
/-- Explicit unfolding equation for `PaperLib.FDRep.mckayAdjMatrix`. -/
theorem mckayAdjMatrix_def (V : FDRep k G) :
    mckayAdjMatrix V = Matrix.of fun μ τ ↦ (mckayMultiplicity V μ τ : ℤ) := (rfl)
/-- Entrywise evaluation of `PaperLib.FDRep.mckayAdjMatrix`. -/
@[simp, grind =] theorem mckayAdjMatrix_apply (V : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayAdjMatrix V μ τ = (mckayMultiplicity V μ τ : ℤ) := (rfl)
/-- Every entry of the McKay adjacency matrix is nonnegative. -/
theorem mckayAdjMatrix_nonneg (V : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) : 0 ≤ (mckayAdjMatrix V) μ τ :=
  Int.natCast_nonneg _
/-- Predicate asserting that the directed McKay multiplicities of `V` are symmetric. -/
def IsUndirectedMcKayGraph (V : FDRep k G) : Prop :=
  ∀ μ τ, mckayMultiplicity V μ τ = mckayMultiplicity V τ μ
/-- Unfolding characterization of `PaperLib.FDRep.IsUndirectedMcKayGraph`. -/
theorem isUndirectedMcKayGraph_def (V : FDRep k G) :
    IsUndirectedMcKayGraph V ↔ ∀ μ τ, mckayMultiplicity V μ τ = mckayMultiplicity V τ μ := Iff.rfl
/-- `PaperLib.FDRep.IsUndirectedMcKayGraph` is invariant under representation isomorphism. -/
theorem isUndirectedMcKayGraph_congr {V W : FDRep k G} (e : V ≅ W) :
    IsUndirectedMcKayGraph V ↔ IsUndirectedMcKayGraph W := by
  simp only [isUndirectedMcKayGraph_def, mckayMultiplicity_eq_of_iso e]
/-- The directed McKay graph of `V` is undirected iff `V.mckayAdjMatrix.IsSymm`. -/
theorem isUndirectedMcKayGraph_iff_isSymm_mckayAdjMatrix (V : FDRep k G) :
    IsUndirectedMcKayGraph V ↔ (mckayAdjMatrix V).IsSymm := by
  rw [isUndirectedMcKayGraph_def, Matrix.IsSymm.ext_iff]
  simp only [mckayAdjMatrix_apply, Int.natCast_inj]; exact ⟨fun h μ τ ↦ h τ μ, fun h μ τ ↦ h τ μ⟩
/-- Predicate asserting that every directed McKay multiplicity of `V` is at most `1`. -/
def IsSimplyLacedMcKayGraph (V : FDRep k G) : Prop := ∀ μ τ, mckayMultiplicity V μ τ ≤ 1
/-- Unfolding characterization of `PaperLib.FDRep.IsSimplyLacedMcKayGraph`. -/
theorem isSimplyLacedMcKayGraph_def (V : FDRep k G) :
    IsSimplyLacedMcKayGraph V ↔ ∀ μ τ, mckayMultiplicity V μ τ ≤ 1 := Iff.rfl
/-- `PaperLib.FDRep.IsSimplyLacedMcKayGraph` is invariant under representation isomorphism. -/
theorem isSimplyLacedMcKayGraph_congr {V W : FDRep k G} (e : V ≅ W) :
    IsSimplyLacedMcKayGraph V ↔ IsSimplyLacedMcKayGraph W := by
  simp only [isSimplyLacedMcKayGraph_def, mckayMultiplicity_eq_of_iso e]
/-- Evaluating the character of `Vᘁ` at `g` gives `V.character g⁻¹`. -/
@[simp, grind =] theorem character_rightDual (V : FDRep k G) (g : G) :
    (Vᘁ : FDRep k G).character g = V.character g⁻¹ := by
  rw [FDRep.char_iso (FDRep.rightDualIsoOfDual V), FDRep.char_dual]
end DirectedMcKay
section DualitySymmetry
variable {k : Type u} {G : Type v} [Field k] [CharZero k] [Group G] [Finite G]
private theorem finrank_hom_comm_univ (X Y : FDRep k G) :
    Module.finrank k (X ⟶ Y) = Module.finrank k (Y ⟶ X) := by
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h_eq (A B : FDRep k G) : Module.finrank k (A ⟶ B) = Module.finrank k
      (Representation.invariants (Representation.tprod (Representation.dual A.ρ) B.ρ)) := by
    rw [(FDRep.homLinearEquivInvariantsIhom A B).finrank_eq]
    have hρ : (Aᘁ ⊗ B : FDRep k G).ρ = Representation.tprod (Representation.dual A.ρ) B.ρ := by
      ext g t; rw [FDRep.tensor_ρ, MonoidHom.ext (FDRep.rightDual_ρ A)]; rfl
    exact hρ ▸ (Representation.Equiv.invariantsLinearEquiv
      (FDRep.isoToEquiv (FDRep.dualTensorIsoIhom A B).symm)).finrank_eq
  rw [h_eq X Y, h_eq Y X, (Representation.Equiv.invariantsLinearEquiv
    (Representation.dualTprodEquivDualDualTprod X.ρ Y.ρ)).finrank_eq]
  exact (TauCeti.Representation.finrank_invariants_dual
    (Representation.tprod (Representation.dual X.ρ) Y.ρ)).symm
/-- Taking the categorical right dual reverses directed McKay multiplicities. -/
@[simp] theorem mckayMultiplicity_rightDual (V : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity (Vᘁ : FDRep k G) μ τ = mckayMultiplicity V τ μ := by
  rw [mckayMultiplicity_def, mckayMultiplicity_def, finrank_hom_comm_univ]
  exact (TauCeti.tensorRightHomLinearEquiv k τ.repr V Vᘁ μ.repr).finrank_eq.symm
/-- Taking the contragredient dual `FDRep.of (Representation.dual V.ρ)` reverses multiplicities. -/
@[simp] theorem mckayMultiplicity_dual (V : FDRep k G) (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity (FDRep.of (Representation.dual V.ρ)) μ τ = mckayMultiplicity V τ μ := by
  rw [← mckayMultiplicity_eq_of_iso (FDRep.rightDualIsoOfDual V), mckayMultiplicity_rightDual]
/-- Over char zero, `V.mckayMultiplicity μ τ = Module.finrank k (τ.repr ⟶ μ.repr ⊗ V)`. -/
theorem mckayMultiplicity_eq_finrank_hom_to (V : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity V μ τ = Module.finrank k (τ.repr ⟶ μ.repr ⊗ V) := finrank_hom_comm_univ _ _
variable [IsAlgClosed k]
/-- Over `[IsAlgClosed k] [CharZero k]`, `V.mckayMultiplicity μ τ` equals
`TauCeti.simpleMultiplicities (μ.repr ⊗ V) τ`. -/
theorem mckayMultiplicity_eq_simpleMultiplicities (V : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity V μ τ = TauCeti.simpleMultiplicities (μ.repr ⊗ V) τ := by
  rw [mckayMultiplicity_def,
    TauCeti.finrank_homTo_simple_eq_simpleMultiplicities k (μ.repr ⊗ V) τ.repr,
    TauCeti.SimpleClasses.classOf_repr]
/-- The directed McKay graph of `V` is undirected iff `Nonempty (V ≅ Vᘁ)`. -/
theorem isUndirectedMcKayGraph_iff_nonempty_iso_rightDual (V : FDRep k G) :
    IsUndirectedMcKayGraph V ↔ Nonempty (V ≅ Vᘁ) := by
  constructor
  · intro h; rw [TauCeti.nonempty_iso_iff_simpleMultiplicities_eq]; ext τ
    have h0 := h (TauCeti.SimpleClasses.classOf (𝟙_ (FDRep k G))) τ
    have he1 : (TauCeti.SimpleClasses.classOf (𝟙_ (FDRep k G))).repr ⊗ V ≅ V :=
      whiskerRightIso (TauCeti.SimpleClasses.classOfReprIso (𝟙_ (FDRep k G))) V ≪≫ λ_ V
    have he2 : (TauCeti.SimpleClasses.classOf (𝟙_ (FDRep k G))).repr ⊗ (Vᘁ : FDRep k G) ≅
        (Vᘁ : FDRep k G) :=
      whiskerRightIso (TauCeti.SimpleClasses.classOfReprIso (𝟙_ (FDRep k G))) _ ≪≫ λ_ _
    rw [mckayMultiplicity_eq_simpleMultiplicities, TauCeti.simpleMultiplicities_eq_of_iso he1,
      ← mckayMultiplicity_rightDual, mckayMultiplicity_eq_simpleMultiplicities,
      TauCeti.simpleMultiplicities_eq_of_iso he2] at h0; exact h0
  · rintro ⟨e⟩ μ τ
    exact (mckayMultiplicity_eq_of_iso e μ τ).trans (mckayMultiplicity_rightDual V μ τ)
/-- The directed McKay graph of `V` is undirected iff `V ≅ FDRep.of (Representation.dual V.ρ)`. -/
theorem isUndirectedMcKayGraph_iff_nonempty_iso_dual (V : FDRep k G) :
    IsUndirectedMcKayGraph V ↔ Nonempty (V ≅ FDRep.of (Representation.dual V.ρ)) := by
  rw [isUndirectedMcKayGraph_iff_nonempty_iso_rightDual]
  exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ FDRep.rightDualIsoOfDual V⟩,
    fun ⟨e⟩ ↦ ⟨e ≪≫ (FDRep.rightDualIsoOfDual V).symm⟩⟩
/-- The directed McKay graph of `V` is undirected iff `∀ g, V.character g⁻¹ = V.character g`. -/
theorem isUndirectedMcKayGraph_iff_character_inv_eq (V : FDRep k G) :
    IsUndirectedMcKayGraph V ↔ ∀ g : G, V.character g⁻¹ = V.character g := by
  rw [isUndirectedMcKayGraph_iff_nonempty_iso_dual]
  refine ⟨fun ⟨e⟩ g ↦ ?_, fun h ↦ FDRep.nonempty_iso_of_character_eq _ _ (funext fun g ↦ ?_)⟩
  · have hc := congrFun (FDRep.char_iso e) g; rw [FDRep.char_dual] at hc; exact hc.symm
  · rw [FDRep.char_dual]; exact (h g).symm
end DualitySymmetry
section ComplexSelfDual
variable {G : Type v} [Group G] [Finite G]
/-- Over `ℂ`, `V.IsUndirectedMcKayGraph` holds iff `V.character = star V.character`. -/
theorem isUndirectedMcKayGraph_iff_character_eq_star (V : FDRep ℂ G) :
    IsUndirectedMcKayGraph V ↔ V.character = star V.character := by
  rw [isUndirectedMcKayGraph_iff_character_inv_eq]
  refine ⟨fun h ↦ funext fun g ↦ ?_, fun h g ↦ ?_⟩
  · rw [Pi.star_apply, RCLike.star_def, FDRep.conj_char, h g]
  · have hg := congrFun h g; rw [Pi.star_apply, RCLike.star_def, FDRep.conj_char] at hg
    exact hg.symm
end ComplexSelfDual
/-! ### 2. Canonical Undirected Multigraph Carrier `PaperLib.FDRep.mckayGraph` -/
section McKayGraphDef
variable {k : Type u} {G : Type v} [Field k] [Group G]
/-- Symmetrized edge multiplicity bound
`min (V.mckayMultiplicity μ τ) (V.mckayMultiplicity τ μ)`. -/
noncomputable def mckayEdgeBound (V : FDRep k G) (μ τ : TauCeti.SimpleClasses (FDRep k G)) : ℕ :=
  min (mckayMultiplicity V μ τ) (mckayMultiplicity V τ μ)
/-- Explicit unfolding equation for `PaperLib.FDRep.mckayEdgeBound`. -/
theorem mckayEdgeBound_def (V : FDRep k G) (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayEdgeBound V μ τ = min (mckayMultiplicity V μ τ) (mckayMultiplicity V τ μ) := (rfl)
/-- `PaperLib.FDRep.mckayEdgeBound` is symmetric in its two simple-class arguments. -/
theorem mckayEdgeBound_symm (V : FDRep k G) (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayEdgeBound V μ τ = mckayEdgeBound V τ μ := min_comm _ _
/-- On the diagonal, `PaperLib.FDRep.mckayEdgeBound` equals `V.mckayMultiplicity μ μ`. -/
@[simp, grind =] theorem mckayEdgeBound_self (V : FDRep k G)
    (μ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayEdgeBound V μ μ = mckayMultiplicity V μ μ := min_self _
/-- Isomorphic representations have identical `PaperLib.FDRep.mckayEdgeBound` values. -/
theorem mckayEdgeBound_eq_of_iso {V W : FDRep k G} (e : V ≅ W)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) : mckayEdgeBound V μ τ = mckayEdgeBound W μ τ := by
  simp only [mckayEdgeBound_def, mckayMultiplicity_eq_of_iso e]
/-- When `IsUndirectedMcKayGraph V`, `mckayEdgeBound` equals `mckayMultiplicity`. -/
theorem IsUndirectedMcKayGraph.mckayEdgeBound_eq {V : FDRep k G} (hV : IsUndirectedMcKayGraph V)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) : mckayEdgeBound V μ τ = mckayMultiplicity V μ τ := by
  rw [mckayEdgeBound_def, hV μ τ, min_self]
/-- Canonical undirected McKay multigraph of `V : FDRep k G`. -/
noncomputable def mckayGraph (V : FDRep k G) :
    Graph (TauCeti.SimpleClasses (FDRep k G)) (Sym2 (TauCeti.SimpleClasses (FDRep k G)) × ℕ) where
  vertexSet := Set.univ
  edgeSet := {e | ∃ μ τ, e.1 = s(μ, τ) ∧ e.2 < mckayEdgeBound V μ τ}
  IsLink e μ τ := e.1 = s(μ, τ) ∧ e.2 < mckayEdgeBound V μ τ
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.trans Sym2.eq_swap,
    by simpa only [mckayEdgeBound_symm] using h.2⟩⟩
  eq_or_eq_of_isLink_of_isLink _ x y _ _ h₁ h₂ :=
    Sym2.mem_iff.mp ((h₁.1.symm.trans h₂.1) ▸ Sym2.mem_mk_left x y)
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _
/-- The vertex set of `V.mckayGraph` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_mckayGraph (V : FDRep k G) : V(mckayGraph V) = Set.univ := (rfl)
/-- Link characterization of `V.mckayGraph`. -/
@[simp, grind =] theorem mckayGraph_isLink (V : FDRep k G)
    (e : Sym2 (TauCeti.SimpleClasses (FDRep k G)) × ℕ) (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    (mckayGraph V).IsLink e μ τ ↔ e.1 = s(μ, τ) ∧ e.2 < mckayEdgeBound V μ τ := Iff.rfl
/-- Edge-set membership characterization of `V.mckayGraph`. -/
@[grind =] theorem mem_edgeSet_mckayGraph_iff (V : FDRep k G)
    (e : Sym2 (TauCeti.SimpleClasses (FDRep k G)) × ℕ) :
    e ∈ E(mckayGraph V) ↔ ∃ μ τ, e.1 = s(μ, τ) ∧ e.2 < mckayEdgeBound V μ τ := Iff.rfl
/-- Edge-set membership characterization of `V.mckayGraph` for `(s(μ, τ), i)`. -/
@[simp, grind =] theorem mk_mem_edgeSet_mckayGraph_iff (V : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) (i : ℕ) :
    (s(μ, τ), i) ∈ E(mckayGraph V) ↔ i < mckayEdgeBound V μ τ := by
  rw [mem_edgeSet_mckayGraph_iff]; refine ⟨fun ⟨μ', τ', hs, hi⟩ ↦ ?_, fun hi ↦ ⟨μ, τ, rfl, hi⟩⟩
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hi; rwa [mckayEdgeBound_symm]]
/-- Explicit description of the link edge set between `μ` and `τ` in `V.mckayGraph`. -/
theorem linkEdgeSet_mckayGraph (V : FDRep k G) (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    (mckayGraph V).linkEdgeSet μ τ =
      (fun i ↦ (s(μ, τ), i)) '' (Finset.range (mckayEdgeBound V μ τ) : Set ℕ) := by
  ext ⟨p, i⟩; simp only [Graph.mem_linkEdgeSet_iff, mckayGraph_isLink, Set.mem_image,
    Finset.mem_coe, Finset.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨hp, hi⟩ ↦ ⟨i, hi, hp.symm, rfl⟩, fun ⟨j, hj, hp, hij⟩ ↦ ⟨hp.symm, hij ▸ hj⟩⟩
/-- The edge multiplicity between `μ` and `τ` in `V.mckayGraph` equals `V.mckayEdgeBound μ τ`. -/
@[simp, grind =] theorem edgeMultiplicity_mckayGraph (V : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    (mckayGraph V).edgeMultiplicity μ τ = mckayEdgeBound V μ τ := by
  rw [Graph.edgeMultiplicity_def, linkEdgeSet_mckayGraph, Set.ncard_image_of_injective _
    (fun _ _ h ↦ (Prod.mk.inj h).2), Set.ncard_coe_finset, Finset.card_range]
/-- The number of loops at `μ` in `V.mckayGraph` equals `V.mckayMultiplicity μ μ`. -/
@[simp, grind =] theorem ncard_loopSet_mckayGraph (V : FDRep k G)
    (μ : TauCeti.SimpleClasses (FDRep k G)) :
    ((mckayGraph V).loopSet μ).ncard = mckayMultiplicity V μ μ := by
  have h : (mckayGraph V).loopSet μ = (mckayGraph V).linkEdgeSet μ μ := by
    ext e; rw [Graph.mem_loopSet, Graph.mem_linkEdgeSet_iff, Graph.isLink_self_iff]
  rw [h, ← Graph.edgeMultiplicity_def, edgeMultiplicity_mckayGraph, mckayEdgeBound_self]
/-- `V.mckayGraph` is loopless if and only if `V.mckayMultiplicity μ μ = 0` for all `μ`. -/
@[grind =] theorem loopless_mckayGraph_iff (V : FDRep k G) :
    (mckayGraph V).Loopless ↔ ∀ μ, mckayMultiplicity V μ μ = 0 := by
  rw [Graph.loopless_iff]
  refine ⟨fun h μ ↦ Nat.eq_zero_of_not_pos fun hpos ↦ h (s(μ, μ), 0) μ ?_, fun h e μ he ↦ ?_⟩
  · simpa [← Graph.isLink_self_iff] using hpos
  · rw [← Graph.isLink_self_iff, mckayGraph_isLink, mckayEdgeBound_self, h μ] at he
    exact Nat.not_lt_zero _ he.2
/-- `V.mckayGraph` is simple iff it is loopless and has edge bound at most `1` everywhere. -/
theorem simple_mckayGraph_iff (V : FDRep k G) :
    (mckayGraph V).Simple ↔
      (∀ μ, mckayMultiplicity V μ μ = 0) ∧ ∀ μ τ, mckayEdgeBound V μ τ ≤ 1 := by
  rw [Graph.simple_iff, loopless_mckayGraph_iff]
  refine ⟨fun ⟨hl, heq⟩ ↦ ⟨hl, fun μ τ ↦ ?_⟩, fun ⟨hl, hle⟩ ↦ ⟨hl, fun e f μ τ he hf ↦ ?_⟩⟩
  · by_contra hgt
    have h01 := @heq (s(μ, τ), 0) (s(μ, τ), 1) μ τ ⟨rfl, by omega⟩ ⟨rfl, by omega⟩; simp at h01
  · rw [mckayGraph_isLink] at he hf; have hlt := hle μ τ
    exact Prod.ext (he.1.trans hf.1.symm) ((by have := he.2; omega : e.2 = 0).trans
      (by have := hf.2; omega : f.2 = 0).symm)
/-- When `V.IsUndirectedMcKayGraph`, `V.mckayGraph.Simple` iff it is loopless and simply laced. -/
theorem IsUndirectedMcKayGraph.simple_mckayGraph_iff {V : FDRep k G}
    (hV : IsUndirectedMcKayGraph V) :
    (mckayGraph V).Simple ↔ (∀ μ, mckayMultiplicity V μ μ = 0) ∧ IsSimplyLacedMcKayGraph V := by
  rw [PaperLib.FDRep.simple_mckayGraph_iff, isSimplyLacedMcKayGraph_def]
  simp_rw [hV.mckayEdgeBound_eq]
/-- When `TauCeti.SimpleClasses (FDRep k G)` is finite, `V(V.mckayGraph)` is finite. -/
theorem finite_vertexSet_mckayGraph [Finite (TauCeti.SimpleClasses (FDRep k G))] (V : FDRep k G) :
    V(mckayGraph V).Finite := Set.finite_univ
/-- When `TauCeti.SimpleClasses (FDRep k G)` is finite, `E(V.mckayGraph)` is finite. -/
theorem finite_edgeSet_mckayGraph [Finite (TauCeti.SimpleClasses (FDRep k G))] (V : FDRep k G) :
    E(mckayGraph V).Finite := by
  have hsub : E(mckayGraph V) ⊆
      ⋃ μ, ⋃ τ, (fun i ↦ (s(μ, τ), i)) '' (Finset.range (mckayEdgeBound V μ τ) : Set ℕ) := by
    intro ⟨p, i⟩ hp; obtain ⟨μ, τ, hp', hi⟩ := (mem_edgeSet_mckayGraph_iff V (p, i)).mp hp
    exact Set.mem_iUnion.mpr ⟨μ, Set.mem_iUnion.mpr ⟨τ, i, Finset.mem_coe.mpr
      (Finset.mem_range.mpr hi), Prod.ext hp'.symm rfl⟩⟩
  exact (Set.finite_iUnion fun _ ↦ Set.finite_iUnion fun _ ↦
    (Finset.finite_toSet _).image _).subset hsub
/-! ### Principal Vertex, Principal Component, Forests, and Trees -/

/-- The principal vertex of a McKay graph: `TauCeti.SimpleClasses.classOf (𝟙_ (FDRep k G))`. -/
noncomputable def mckayPrincipalVertex : TauCeti.SimpleClasses (FDRep k G) :=
  TauCeti.SimpleClasses.classOf (𝟙_ (FDRep k G))
/-- Explicit unfolding equation for `PaperLib.FDRep.mckayPrincipalVertex`. -/
theorem mckayPrincipalVertex_def :
    (mckayPrincipalVertex : TauCeti.SimpleClasses (FDRep k G)) =
      TauCeti.SimpleClasses.classOf (𝟙_ (FDRep k G)) := (rfl)
/-- The principal connected component of `mckayGraph V`, containing `mckayPrincipalVertex`. -/
noncomputable def mckayPrincipalComponent (V : FDRep k G) :
    Graph (TauCeti.SimpleClasses (FDRep k G)) (Sym2 (TauCeti.SimpleClasses (FDRep k G)) × ℕ) :=
  (mckayGraph V).connectedComponentSubgraph ((mckayGraph V).toSimpleGraph.connectedComponentMk
    ⟨mckayPrincipalVertex, Eq.mpr (congrArg (mckayPrincipalVertex ∈ ·) (vertexSet_mckayGraph V))
      (Set.mem_univ _)⟩)
/-- Explicit unfolding equation for `PaperLib.FDRep.mckayPrincipalComponent`. -/
theorem mckayPrincipalComponent_def (V : FDRep k G) :
    mckayPrincipalComponent V = (mckayGraph V).connectedComponentSubgraph
      ((mckayGraph V).toSimpleGraph.connectedComponentMk
        ⟨mckayPrincipalVertex, Eq.mpr (congrArg (mckayPrincipalVertex ∈ ·) (vertexSet_mckayGraph V))
          (Set.mem_univ _)⟩) := (rfl)
/-- `V.mckayPrincipalComponent` is a connected component subgraph of `V.mckayGraph`. -/
theorem isConnectedComponentOf_mckayPrincipalComponent (V : FDRep k G) :
    (mckayPrincipalComponent V).IsConnectedComponentOf (mckayGraph V) :=
  (mckayGraph V).connectedComponentSubgraph_isConnectedComponentOf _
/-- `V.mckayPrincipalComponent` is connected. -/
theorem connected_mckayPrincipalComponent (V : FDRep k G) : (mckayPrincipalComponent V).Connected :=
  (isConnectedComponentOf_mckayPrincipalComponent V).connected
/-- `μ ∈ V(mckayPrincipalComponent V)` iff `μ` is reachable from `mckayPrincipalVertex`. -/
@[simp] theorem mem_vertexSet_mckayPrincipalComponent_iff (V : FDRep k G)
    (μ : TauCeti.SimpleClasses (FDRep k G)) :
    μ ∈ V(mckayPrincipalComponent V) ↔ (mckayGraph V).Reachable mckayPrincipalVertex μ := by
  rw [mckayPrincipalComponent_def, Graph.vertexSet_connectedComponentSubgraph,
    Graph.mem_connectedComponentVertexSet_iff]
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    Graph.toSimpleGraph_reachable_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨by simp, h.symm⟩⟩
/-- Link characterization of `V.mckayPrincipalComponent`. -/
theorem mckayPrincipalComponent_isLink (V : FDRep k G)
    (e : Sym2 (TauCeti.SimpleClasses (FDRep k G)) × ℕ) (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    (mckayPrincipalComponent V).IsLink e μ τ ↔
      (mckayGraph V).IsLink e μ τ ∧ μ ∈ V(mckayPrincipalComponent V) ∧
        τ ∈ V(mckayPrincipalComponent V) := by
  rw [mckayPrincipalComponent_def, Graph.connectedComponentSubgraph_isLink]
  simp only [← Graph.vertexSet_connectedComponentSubgraph, ← mckayPrincipalComponent_def]
/-- `PaperLib.FDRep.mckayPrincipalVertex` belongs to `V(V.mckayPrincipalComponent)`. -/
theorem mckayPrincipalVertex_mem_mckayPrincipalComponent (V : FDRep k G) :
    mckayPrincipalVertex ∈ V(mckayPrincipalComponent V) :=
  (mem_vertexSet_mckayPrincipalComponent_iff V mckayPrincipalVertex).mpr
    (Graph.Reachable.refl (by simp))
/-- When `V.mckayGraph` is connected, its principal component equals `V.mckayGraph`. -/
theorem mckayPrincipalComponent_eq_mckayGraph_of_connected {V : FDRep k G}
    (h : (mckayGraph V).Connected) : mckayPrincipalComponent V = mckayGraph V :=
  h.ext_of_isClosedSubgraph (isConnectedComponentOf_mckayPrincipalComponent V).isClosedSubgraph
    ⟨mckayPrincipalVertex, mckayPrincipalVertex_mem_mckayPrincipalComponent V⟩
/-- Predicate asserting that `V` has an undirected McKay graph that is a multigraph forest. -/
def IsUndirectedMcKayForest (V : FDRep k G) : Prop :=
  IsUndirectedMcKayGraph V ∧ (mckayGraph V).IsForest
/-- Unfolding characterization of `PaperLib.FDRep.IsUndirectedMcKayForest`. -/
theorem isUndirectedMcKayForest_def (V : FDRep k G) :
    IsUndirectedMcKayForest V ↔ IsUndirectedMcKayGraph V ∧ (mckayGraph V).IsForest := Iff.rfl
/-- An `IsUndirectedMcKayForest` representation has an undirected McKay graph. -/
theorem IsUndirectedMcKayForest.isUndirected {V : FDRep k G} (h : IsUndirectedMcKayForest V) :
    IsUndirectedMcKayGraph V := h.1
/-- An `IsUndirectedMcKayForest` representation has a forest McKay multigraph. -/
theorem IsUndirectedMcKayForest.isForest {V : FDRep k G} (h : IsUndirectedMcKayForest V) :
    (mckayGraph V).IsForest := h.2
/-- Predicate asserting that `V` has an undirected McKay graph that is a multigraph tree. -/
def IsUndirectedMcKayTree (V : FDRep k G) : Prop := IsUndirectedMcKayGraph V ∧ (mckayGraph V).IsTree
/-- Unfolding characterization of `PaperLib.FDRep.IsUndirectedMcKayTree`. -/
theorem isUndirectedMcKayTree_def (V : FDRep k G) :
    IsUndirectedMcKayTree V ↔ IsUndirectedMcKayGraph V ∧ (mckayGraph V).IsTree := Iff.rfl
/-- An `IsUndirectedMcKayTree` representation has an undirected McKay graph. -/
theorem IsUndirectedMcKayTree.isUndirected {V : FDRep k G} (h : IsUndirectedMcKayTree V) :
    IsUndirectedMcKayGraph V := h.1
/-- An `IsUndirectedMcKayTree` representation has a tree McKay multigraph. -/
theorem IsUndirectedMcKayTree.isTree {V : FDRep k G} (h : IsUndirectedMcKayTree V) :
    (mckayGraph V).IsTree := h.2
/-- Every undirected McKay tree is an undirected McKay forest. -/
theorem IsUndirectedMcKayTree.isUndirectedMcKayForest {V : FDRep k G}
    (h : IsUndirectedMcKayTree V) : IsUndirectedMcKayForest V := ⟨h.1, h.2.isForest⟩
end McKayGraphDef
/-! ### 3. Isomorphism and Group-Equivalence Invariance -/
section Invariance
variable {k : Type u} {G : Type v} {H : Type w} [Field k] [Group G] [Group H]
private noncomputable def mckayGraphIsoInduceOfEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (V₁ : FDRep k G₁) (S₁ : Set (TauCeti.SimpleClasses (FDRep k G₁))) (V₂ : FDRep k G₂)
    (φ : TauCeti.SimpleClasses (FDRep k G₂) ≃ S₁)
    (hbound : ∀ μ τ, mckayEdgeBound V₁ (φ μ).1 (φ τ).1 = mckayEdgeBound V₂ μ τ) :
    (mckayGraph V₂).Iso ((mckayGraph V₁).induce S₁) := by
  classical
  let toV (μ : TauCeti.SimpleClasses (FDRep k G₂)) := (φ μ).1
  let fromV (μ : TauCeti.SimpleClasses (FDRep k G₁)) :=
    if h : μ ∈ S₁ then φ.symm ⟨μ, h⟩ else mckayPrincipalVertex
  have hft (μ) : fromV (toV μ) = μ := by simp [fromV, toV, (φ μ).2]
  have htf {μ} (hμ : μ ∈ S₁) : toV (fromV μ) = μ := by simp [fromV, toV, hμ]
  let vEquiv : V(mckayGraph V₂) ≃ V((mckayGraph V₁).induce S₁) :=
    { toFun := fun μ ↦ ⟨(φ μ.1).1, (φ μ.1).2⟩, invFun := fun x ↦ ⟨φ.symm ⟨x.1, x.2⟩, by simp⟩
      left_inv := fun μ ↦ Subtype.ext (φ.symm_apply_apply μ.1)
      right_inv := fun x ↦ Subtype.ext (congrArg Subtype.val (φ.apply_symm_apply ⟨x.1, x.2⟩)) }
  exact {
    vertexEquiv := vEquiv
    edgeEquiv :=
      { toFun := fun p ↦ ⟨(Sym2.map toV p.1.1, p.1.2), by
          obtain ⟨μ, τ, hp, hi⟩ := (mem_edgeSet_mckayGraph_iff V₂ p.1).mp p.2
          rw [Graph.edgeSet_induce]; exact ⟨(φ μ).1, (φ τ).1, by
            rw [mckayGraph_isLink, hp, Sym2.map_mk, hbound]; exact ⟨rfl, hi⟩, (φ μ).2, (φ τ).2⟩⟩
        invFun := fun q ↦ ⟨(Sym2.map fromV q.1.1, q.1.2), by
          obtain ⟨x, y, hxy'⟩ := Graph.exists_isLink_of_mem_edgeSet q.2
          rw [Graph.induce_isLink, mckayGraph_isLink] at hxy'
          refine (mem_edgeSet_mckayGraph_iff V₂ _).mpr ⟨fromV x, fromV y,
            by rw [hxy'.1.1, Sym2.map_mk], ?_⟩
          rw [← hbound (fromV x) (fromV y)]; change q.1.2 < mckayEdgeBound V₁ (toV _) (toV _)
          rw [htf hxy'.2.1, htf hxy'.2.2]; exact hxy'.1.2⟩
        left_inv := fun p ↦ Subtype.ext (Prod.ext (by
          obtain ⟨μ, τ, hp, -⟩ := (mem_edgeSet_mckayGraph_iff V₂ p.1).mp p.2; simp [hp, hft]) rfl)
        right_inv := fun q ↦ Subtype.ext (Prod.ext (by
          obtain ⟨x, y, hxy'⟩ := Graph.exists_isLink_of_mem_edgeSet q.2
          rw [Graph.induce_isLink, mckayGraph_isLink] at hxy'
          simp [hxy'.1.1, htf hxy'.2.1, htf hxy'.2.2]) rfl) }
    map_isLink_iff := fun p μ τ ↦ by
      simp only [Equiv.coe_fn_mk, Graph.induce_isLink, mckayGraph_isLink, vEquiv]; constructor
      · rintro ⟨⟨hp, hi⟩, -, -⟩; obtain ⟨a, b, hab, -⟩ := (mem_edgeSet_mckayGraph_iff V₂ p.1).mp p.2
        have h1 : s(toV a, toV b) = s(toV μ.1, toV τ.1) := by rw [← Sym2.map_mk, ← hab]; exact hp
        have h2 := congrArg (Sym2.map fromV) h1; simp only [Sym2.map_mk, hft] at h2
        exact ⟨hab.trans h2, by rwa [← hbound μ.1 τ.1]⟩
      · rintro ⟨hp, hi⟩
        exact ⟨⟨by rw [hp, Sym2.map_mk], by rwa [hbound μ.1 τ.1]⟩, (φ μ.1).2, (φ τ.1).2⟩ }
/-- Isomorphic representations have identical canonical McKay multigraphs. -/
theorem mckayGraph_eq_of_iso {V W : FDRep k G} (e : V ≅ W) : mckayGraph V = mckayGraph W :=
  Graph.ext rfl fun p μ τ ↦ by simp only [mckayGraph_isLink, mckayEdgeBound_eq_of_iso e]
/-- Isomorphic representations admit a multigraph isomorphism fixing
`PaperLib.FDRep.mckayPrincipalVertex`. -/
theorem exists_mckayGraph_iso_of_iso {V W : FDRep k G} (e : V ≅ W) :
    ∃ f : (mckayGraph V).Iso (mckayGraph W),
      (f.vertexEquiv ⟨mckayPrincipalVertex, by simp⟩).1 = mckayPrincipalVertex :=
  ⟨⟨⟨fun μ ↦ ⟨μ.1, by simp⟩, fun μ ↦ ⟨μ.1, by simp⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Equiv.subtypeEquivRight fun _ ↦ by rw [mckayGraph_eq_of_iso e], fun p μ τ ↦ by
      simp only [Equiv.subtypeEquivRight_apply, Equiv.coe_fn_mk, mckayGraph_eq_of_iso e]⟩, rfl⟩
private theorem mckayMultiplicity_actionRes_of_mulEquiv (e : H ≃* G) (V : FDRep k G)
    (μ τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity ((Action.res (FGModuleCat k) e.toMonoidHom).obj V)
        (TauCeti.SimpleClasses.equiv (Action.resEquiv (FGModuleCat k) e) μ)
        (TauCeti.SimpleClasses.equiv (Action.resEquiv (FGModuleCat k) e) τ) =
      mckayMultiplicity V μ τ := by
  let F := Action.res (FGModuleCat k) e.toMonoidHom; let E := Action.resEquiv (FGModuleCat k) e
  have htens : F.obj μ.repr ⊗ F.obj V ≅ F.obj (μ.repr ⊗ V) :=
    (Functor.Monoidal.μIso F μ.repr V).symm
  rw [mckayMultiplicity_def, mckayMultiplicity_def, (CategoryTheory.Linear.homCongr k
    (whiskerRightIso (TauCeti.SimpleClasses.equivApplyReprIso E μ) (F.obj V) ≪≫ htens)
    (TauCeti.SimpleClasses.equivApplyReprIso E τ)).finrank_eq]
  exact MonoidHom.finrank_hom_actionRes_of_surjective e.toMonoidHom e.surjective _ _
/-- Restricting `V` along `e : H ≃* G` induces a multigraph isomorphism fixing
`PaperLib.FDRep.mckayPrincipalVertex`. -/
theorem exists_mckayGraph_iso_of_mulEquiv (e : H ≃* G) (V : FDRep k G) :
    ∃ f : (mckayGraph ((Action.res (FGModuleCat k) e.toMonoidHom).obj V)).Iso (mckayGraph V),
      (f.vertexEquiv ⟨mckayPrincipalVertex, by simp⟩).1 = mckayPrincipalVertex := by
  let F := Action.res (FGModuleCat k) e.toMonoidHom
  let φ := TauCeti.SimpleClasses.equiv (Action.resEquiv (FGModuleCat k) e)
  let V' : FDRep k H := F.obj V
  have hbound (μ τ) : mckayEdgeBound V' (φ μ) (φ τ) = mckayEdgeBound V μ τ := by
    simp only [mckayEdgeBound_def, V']
    rw [mckayMultiplicity_actionRes_of_mulEquiv, mckayMultiplicity_actionRes_of_mulEquiv]
  let f₀ := mckayGraphIsoInduceOfEquiv V' Set.univ V (φ.trans (Equiv.Set.univ _).symm) hbound
  have hind : (mckayGraph V').induce Set.univ = mckayGraph V' := Graph.induce_vertexSet _
  let f₁ : (mckayGraph V').Iso (mckayGraph V) :=
    { vertexEquiv := (Equiv.subtypeEquivRight (fun _ ↦ by rw [hind])).trans f₀.symm.vertexEquiv
      edgeEquiv := (Equiv.subtypeEquivRight (fun _ ↦ by rw [hind])).trans f₀.symm.edgeEquiv
      map_isLink_iff := fun p μ τ ↦ by
        simpa [Equiv.trans_apply, Equiv.subtypeEquivRight_apply] using
          f₀.symm.map_isLink_iff ⟨p.1, by rw [hind]; exact p.2⟩ ⟨μ.1, by rw [hind]; exact μ.2⟩
            ⟨τ.1, by rw [hind]; exact τ.2⟩ }
  refine ⟨f₁, ?_⟩
  have hunit : φ mckayPrincipalVertex = mckayPrincipalVertex := by
    let _ : Simple (F.obj (𝟙_ (FDRep k G))) := Simple.of_iso (Functor.Monoidal.εIso F).symm
    rw [mckayPrincipalVertex_def, TauCeti.SimpleClasses.equiv_apply_classOf,
      mckayPrincipalVertex_def, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨(Functor.Monoidal.εIso F).symm⟩
  simp only [f₁, Equiv.trans_apply, Equiv.subtypeEquivRight_apply, Graph.Iso.symm_vertexEquiv,
    f₀, mckayGraphIsoInduceOfEquiv, Equiv.symm_mk, Equiv.coe_fn_mk, Equiv.symm_trans_apply]
  exact (Equiv.symm_apply_eq φ).mpr hunit.symm
/-- Restricting `V` along a group isomorphism `e : H ≃* G` yields an isomorphic McKay graph. -/
theorem nonempty_mckayGraph_iso_of_mulEquiv (e : H ≃* G) (V : FDRep k G) :
    Nonempty ((mckayGraph ((Action.res (FGModuleCat k) e.toMonoidHom).obj V)).Iso
      (mckayGraph V)) :=
  let ⟨f, _⟩ := exists_mckayGraph_iso_of_mulEquiv e V; ⟨f⟩
end Invariance
/-! ### 4. Structural Lemmas, Connectivity, and Quotient Descent -/
section Structure
variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
omit [CharZero k] [Finite G] in
/-- When `V` is simple, `mckayPrincipalVertex` has multiplicity `1` toward `classOf V`. -/
theorem mckayMultiplicity_mckayPrincipalVertex [DecidableEq (TauCeti.SimpleClasses (FDRep k G))]
    (V : FDRep k G) [Simple V] (τ : TauCeti.SimpleClasses (FDRep k G)) :
    mckayMultiplicity V mckayPrincipalVertex τ =
      if τ = TauCeti.SimpleClasses.classOf V then 1 else 0 := by
  have he : mckayPrincipalVertex.repr ⊗ V ≅ V :=
    whiskerRightIso (TauCeti.SimpleClasses.classOfReprIso (𝟙_ (FDRep k G))) V ≪≫ λ_ V
  rw [mckayMultiplicity_def, (CategoryTheory.Linear.homCongr k he (Iso.refl τ.repr)).finrank_eq,
    FDRep.finrank_hom_simple_simple V τ.repr]
  by_cases h : τ = TauCeti.SimpleClasses.classOf V
  · subst h; rw [ite_eq_left ⟨(TauCeti.SimpleClasses.classOfReprIso V).symm⟩, ite_eq_left rfl]
  · have hno : ¬ Nonempty (V ≅ τ.repr) := fun ⟨i⟩ ↦ h (by
      rw [← TauCeti.SimpleClasses.classOf_repr τ, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
      exact ⟨i.symm⟩)
    rw [ite_eq_right hno, ite_eq_right h]
/-- **Degree-dimension identity**: weighted sum of multiplicities times dimensions. -/
theorem sum_mckayMultiplicity_mul_finrank [Fintype (TauCeti.SimpleClasses (FDRep k G))]
    (V : FDRep k G) (μ : TauCeti.SimpleClasses (FDRep k G)) :
    ∑ τ : TauCeti.SimpleClasses (FDRep k G), mckayMultiplicity V μ τ * Module.finrank k τ.repr =
      Module.finrank k μ.repr * Module.finrank k V := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hfp := TauCeti.frobeniusPerronDim_eq_sum.{max u v} k (μ.repr ⊗ V)
  rw [TauCeti.frobeniusPerronDim_tensorObj] at hfp
  simp_rw [FDRep.frobeniusPerronDim_eq_finrank] at hfp
  exact_mod_cast (by
    push_cast; simp_rw [mckayMultiplicity_eq_simpleMultiplicities]; exact hfp.symm :
    (∑ τ : TauCeti.SimpleClasses (FDRep k G),
      (mckayMultiplicity V μ τ * Module.finrank k τ.repr : ℝ)) =
      ((Module.finrank k μ.repr * Module.finrank k V : ℕ) : ℝ))
omit [IsAlgClosed k] [CharZero k] [Finite G] in
private lemma finrank_simple_pos (X : FDRep k G) [Simple X] : 0 < Module.finrank k X :=
  ((FDRep.simple_iff_isIrreducible X).mp inferInstance).finrank_pos
/-- If `0 < Module.finrank k V`, every vertex `μ` has at least one outgoing McKay edge. -/
theorem exists_pos_mckayMultiplicity_of_finrank_pos {V : FDRep k G}
    (hV : 0 < Module.finrank k V) (μ : TauCeti.SimpleClasses (FDRep k G)) :
    ∃ τ, 0 < mckayMultiplicity V μ τ := by
  let _ : Fintype (TauCeti.SimpleClasses (FDRep k G)) := Fintype.ofFinite _; by_contra! hall
  have hsum : ∑ τ : TauCeti.SimpleClasses (FDRep k G),
      mckayMultiplicity V μ τ * Module.finrank k τ.repr = 0 :=
    Finset.sum_eq_zero fun τ _ ↦ by rw [Nat.eq_zero_of_le_zero (hall τ), zero_mul]
  rw [sum_mckayMultiplicity_mul_finrank] at hsum
  exact (Nat.mul_pos (finrank_simple_pos μ.repr) hV).ne' hsum
/-- If `0 < Module.finrank k V`, every vertex `μ` has at least one incoming McKay edge. -/
theorem exists_pos_mckayMultiplicity_left_of_finrank_pos {V : FDRep k G}
    (hV : 0 < Module.finrank k V) (μ : TauCeti.SimpleClasses (FDRep k G)) :
    ∃ σ, 0 < mckayMultiplicity V σ μ := by
  have hVd : 0 < Module.finrank k (Vᘁ : FDRep k G) := by
    rwa [(FDRep.isoToLinearEquiv (FDRep.rightDualIsoOfDual V)).finrank_eq,
      Subspace.dual_finrank_eq]
  obtain ⟨σ, hσ⟩ := exists_pos_mckayMultiplicity_of_finrank_pos hVd μ
  exact ⟨σ, by rwa [← mckayMultiplicity_rightDual]⟩
private lemma existsUnique_eq_one_of_sum_eq_one {ι : Type*} [Fintype ι] {f : ι → ℕ}
    (hsum : ∑ i : ι, f i = 1) : ∃ i₀ : ι, f i₀ = 1 ∧ ∀ i : ι, i ≠ i₀ → f i = 0 := by
  classical
  have hne : ∃ i : ι, f i ≠ 0 := by by_contra! hall; simp [hall] at hsum
  obtain ⟨i₀, hi₀⟩ := hne
  have hle := Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
  have hi₀_eq : f i₀ = 1 := by omega
  have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  rw [hsum, hi₀_eq] at hsplit
  exact ⟨i₀, hi₀_eq, fun i hi ↦ Finset.sum_eq_zero_iff.mp (by omega :
    ∑ j ∈ Finset.univ.erase i₀, f j = 0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)⟩
/-- A representation `V` is 1-dimensional iff every row sum of its McKay multiplicities is `1`. -/
theorem finrank_eq_one_iff_forall_sum_mckayMultiplicity
    [Fintype (TauCeti.SimpleClasses (FDRep k G))] (V : FDRep k G) :
    Module.finrank k V = 1 ↔ ∀ μ, ∑ τ, mckayMultiplicity V μ τ = 1 := by
  classical
  have hne : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩; let _ := hne
  constructor
  · intro hV μ
    have hη : (η_ V Vᘁ : 𝟙_ (FDRep k G) ⟶ V ⊗ Vᘁ) ≠ 0 := TauCeti.coevaluation_ne_zero fun hz ↦ by
      have : Subsingleton V := ⟨fun a b ↦ by
        have h1 : (𝟙 V : V ⟶ V) = 0 := hz.eq_of_src _ _
        exact (congrArg (fun m : V ⟶ V ↦ m.hom.hom.hom a) h1).trans
          (congrArg (fun m : V ⟶ V ↦ m.hom.hom.hom b) h1).symm⟩
      have : Module.finrank k V = 0 := Module.finrank_zero_of_subsingleton; omega
    have : Mono (η_ V Vᘁ : 𝟙_ (FDRep k G) ⟶ V ⊗ Vᘁ) :=
      CategoryTheory.mono_of_ne_zero_from_simple hη
    have hinj := (Rep.mono_iff_injective ((forget₂ (FDRep k G) (Rep k G)).map (η_ V Vᘁ))).mp
      inferInstance
    let eunit : 𝟙_ (FDRep k G) ≅ V ⊗ Vᘁ := LinearEquiv.toFDRepIso
      ((η_ V Vᘁ : 𝟙_ (FDRep k G) ⟶ V ⊗ Vᘁ).hom.hom.hom.linearEquivOfInjective hinj
        ((Module.finrank_self k).trans (by
          change 1 = Module.finrank k (TensorProduct k V (Vᘁ : FDRep k G))
          rw [Module.finrank_tensorProduct, hV, (FDRep.isoToLinearEquiv
            (FDRep.rightDualIsoOfDual V)).finrank_eq, Subspace.dual_finrank_eq, hV, mul_one])))
      fun g x ↦ LinearMap.congr_fun (FDRep.hom_hom_hom_comm (η_ V Vᘁ) g) x
    have hend : Module.finrank k (μ.repr ⊗ V ⟶ μ.repr ⊗ V) = 1 := by
      rw [((TauCeti.tensorRightHomLinearEquiv k μ.repr V Vᘁ (μ.repr ⊗ V)).trans
        (CategoryTheory.Linear.homCongr k (Iso.refl μ.repr)
          ((α_ μ.repr V Vᘁ) ≪≫ whiskerLeftIso μ.repr eunit.symm ≪≫ ρ_ μ.repr))).finrank_eq,
        FDRep.finrank_hom_simple_simple, ite_eq_left ⟨Iso.refl μ.repr⟩]
    obtain ⟨ι, hι, f, hf, hbf, ⟨ef⟩⟩ := FDRep.exists_biproduct_simples (μ.repr ⊗ V)
    let _ := hι; let _ := hf; let _ := hbf; let g := fun i ↦ TauCeti.SimpleClasses.classOf (f i)
    have hsq : Module.finrank k (μ.repr ⊗ V ⟶ μ.repr ⊗ V) = ∑ τ, mckayMultiplicity V μ τ ^ 2 := by
      rw [(CategoryTheory.Linear.homCongr k ef (Iso.refl (μ.repr ⊗ V))).finrank_eq,
        TauCeti.finrank_hom_biproduct]
      have hcard (τ) : (Finset.univ.filter (fun i ↦ g i = τ)).card = mckayMultiplicity V μ τ := by
        rw [mckayMultiplicity_eq_simpleMultiplicities, TauCeti.simpleMultiplicities_apply_eq_card
          f ef τ, Nat.card_eq_fintype_card, Fintype.card_subtype]
      calc ∑ i, Module.finrank k (f i ⟶ μ.repr ⊗ V) = ∑ i : ι, mckayMultiplicity V μ (g i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mckayMultiplicity_eq_finrank_hom_to,
            (CategoryTheory.Linear.homCongr k (TauCeti.SimpleClasses.classOfReprIso (f i))
              (Iso.refl (μ.repr ⊗ V))).finrank_eq]
        _ = ∑ τ, ∑ _i ∈ Finset.univ.filter (fun i ↦ g i = τ), mckayMultiplicity V μ τ := by
          rw [← Finset.sum_fiberwise Finset.univ g (fun i ↦ mckayMultiplicity V μ (g i))]
          exact Finset.sum_congr rfl fun τ _ ↦ Finset.sum_congr rfl fun i hi ↦
            congrArg (mckayMultiplicity V μ) (Finset.mem_filter.mp hi).2
        _ = ∑ τ, mckayMultiplicity V μ τ ^ 2 := Finset.sum_congr rfl fun τ _ ↦ by
          rw [Finset.sum_const, smul_eq_mul, hcard τ, sq]
    rw [hend] at hsq
    have hsum_eq : ∑ τ, mckayMultiplicity V μ τ ^ 2 = ∑ τ, mckayMultiplicity V μ τ :=
      Finset.sum_congr rfl fun τ _ ↦ by
        have ht := Finset.single_le_sum (f := fun σ ↦ mckayMultiplicity V μ σ ^ 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ τ); rw [← hsq] at ht
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by nlinarith : mckayMultiplicity V μ τ ≤ 1)
          with h' | h' <;> [rw [h', zero_pow (by decide)]; rw [h', one_pow]]
    rw [← hsum_eq, hsq]
  · intro hall; obtain ⟨μ₀, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset _)
      (fun μ : TauCeti.SimpleClasses (FDRep k G) ↦ Module.finrank k μ.repr)
      ⟨mckayPrincipalVertex, Finset.mem_univ _⟩
    obtain ⟨τ₀, hτ₀, hzero⟩ := existsUnique_eq_one_of_sum_eq_one (hall μ₀)
    have hdeg := sum_mckayMultiplicity_mul_finrank V μ₀; rw [Finset.sum_eq_single τ₀] at hdeg
    · rw [hτ₀, one_mul] at hdeg; have := hmax τ₀ (Finset.mem_univ _)
      have := finrank_simple_pos μ₀.repr; have := finrank_simple_pos τ₀.repr; nlinarith
    · intro τ _ hneτ; rw [hzero τ hneτ, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
/-- When `Module.finrank k V = 1` and `V.IsUndirectedMcKayGraph`, every connected component of
`V.mckayGraph` is `Graph.bouquet μ {(s(μ, μ), 0)}` or `Graph.banana μ τ {(s(μ, τ), 0)}`
(`μ ≠ τ`). -/
theorem connectedComponent_mckayGraph_of_finrank_eq_one {V : FDRep k G}
    (hV : Module.finrank k V = 1) (hU : IsUndirectedMcKayGraph V)
    (C : (mckayGraph V).ConnectedComponent) : (∃ μ, C.1 = Graph.bouquet μ {(s(μ, μ), 0)}) ∨
      (∃ μ τ, μ ≠ τ ∧ C.1 = Graph.banana μ τ {(s(μ, τ), 0)}) := by
  let _ : Fintype (TauCeti.SimpleClasses (FDRep k G)) := Fintype.ofFinite _; classical
  have hall := (finrank_eq_one_iff_forall_sum_mckayMultiplicity V).mp hV
  obtain ⟨μ, hμC⟩ := C.property.nonempty
  obtain ⟨τ, hτ, hzeroμ⟩ := existsUnique_eq_one_of_sum_eq_one (hall μ)
  have hμτ : mckayEdgeBound V μ τ = 1 := by rw [hU.mckayEdgeBound_eq, hτ]
  have hτμ : mckayMultiplicity V τ μ = 1 := (hU μ τ).symm.trans hτ
  have hzeroτ : ∀ σ, σ ≠ μ → mckayMultiplicity V τ σ = 0 := fun σ hσ ↦ by
    obtain ⟨μ', -, huniq⟩ := existsUnique_eq_one_of_sum_eq_one (hall τ)
    exact huniq σ ((by by_contra hne; have := huniq μ hne; omega : μ = μ') ▸ hσ)
  let K : Graph (TauCeti.SimpleClasses (FDRep k G))
      (Sym2 (TauCeti.SimpleClasses (FDRep k G)) × ℕ) := Graph.banana μ τ {(s(μ, τ), 0)}
  have hK_le : K ≤ (mckayGraph V) := ⟨fun _ _ ↦ Set.mem_univ _, fun e x y he ↦ by
    simp only [K, Graph.banana_isLink, Set.mem_singleton_iff] at he; rw [mckayGraph_isLink]
    rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨congrArg Prod.fst he.1, by rw [he.1, hμτ]; norm_num⟩
    · exact ⟨(congrArg Prod.fst he.1).trans Sym2.eq_swap,
        by rw [he.1, mckayEdgeBound_symm, hμτ]; norm_num⟩⟩
  have hK_closed : K ≤c (mckayGraph V) := Graph.IsClosedSubgraph.mk' hK_le fun e x ⟨y, hxy⟩ hx ↦ by
    rw [mckayGraph_isLink, hU.mckayEdgeBound_eq] at hxy
    have heq : e = (s(μ, τ), 0) := by
      rcases (by simpa [K] using hx : x = μ ∨ x = τ) with rfl | rfl
      · have hb : y = τ := by by_contra h; have := hxy.2; rw [hzeroμ y h] at this; omega
        subst hb; exact Prod.ext hxy.1 (by have := hxy.2; rw [hτ] at this; omega)
      · have hb : y = μ := by by_contra h; have := hxy.2; rw [hzeroτ y h] at this; omega
        subst hb; exact Prod.ext (hxy.1.trans Sym2.eq_swap)
          (by have := hxy.2; rw [hτμ] at this; omega)
    simp [K, heq]
  have hK_conn : K.Connected := by
    rw [← Graph.componentCount_eq_one_iff]
    exact Graph.componentCount_banana (Set.singleton_nonempty _)
  have hK_comp : K.IsConnectedComponentOf (mckayGraph V) := by
    rw [Graph.isConnectedComponentOf_iff]
    exact ⟨hK_closed, ⟨μ, by simp [K]⟩, fun H hHcl ⟨z, hzH⟩ hHK ↦
      hK_conn.ext_of_isClosedSubgraph (hHcl.anti_right hHK hK_closed.le) ⟨z, hzH⟩⟩
  rw [C.property.eq_of_mem_of_mem hK_comp hμC (by simp [K])]
  by_cases hμτ_eq : μ = τ
  · subst hμτ_eq; exact Or.inl ⟨μ, rfl⟩
  · exact Or.inr ⟨μ, τ, hμτ_eq, rfl⟩

/-! ### Burnside–Brauer Connectivity over `[IsAlgClosed k] [CharZero k]` -/

omit [Finite G] in
private lemma eq_one_of_trace_eq_finrank_of_isAlgClosed {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {f : Module.End k W} {n : ℕ} (hn : n ≠ 0) (hf : f ^ n = 1)
    (htr : LinearMap.trace k W f = (Module.finrank k W : k)) : f = 1 := by
  classical
  have hn_k : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hf_ss : f.IsSemisimple := Module.End.isSemisimple_of_pow_eq_one hn_k hf
  rcases Nat.eq_zero_or_pos (Module.finrank k W) with h0 | _
  · exact LinearMap.ext fun _ ↦ @Subsingleton.elim _ (Module.finrank_zero_iff.mp h0) _ _
  let K₀ : IntermediateField ℚ k := IntermediateField.adjoin ℚ {b : k | b ^ n = 1}
  have halg : Algebra.IsAlgebraic ℚ K₀ := IntermediateField.isAlgebraic_adjoin fun b hb ↦
    IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (by rw [show b ^ n = 1 from hb]; exact isIntegral_one)
  let _ := halg; let ι : K₀ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let E := (Module.End.finite_hasEigenvalue f).toFinset
  have hdim_k : ∑ μ ∈ E, (Module.finrank k (f.eigenspace μ) : k) = (Module.finrank k W : k) := by
    simpa using (Module.End.trace_pow_eq_sum_eigenvalue_pow hn_k hf 0).symm
  have htr_k : ∑ μ ∈ E, (Module.finrank k (f.eigenspace μ) : k) * μ = (Module.finrank k W : k) := by
    rw [← htr]; simpa using (Module.End.trace_pow_eq_sum_eigenvalue_pow hn_k hf 1).symm
  let d (μ : k) : ℕ := Module.finrank k (f.eigenspace μ)
  let eι (μ : E) : K₀ := ⟨μ.1, IntermediateField.subset_adjoin ℚ _
    (Module.End.pow_eq_one_of_hasEigenvalue hf
      ((Module.End.finite_hasEigenvalue f).mem_toFinset.mp μ.2))⟩
  have hsum_K0 : (∑ μ : E, (d μ.1 : K₀) * eι μ) = (∑ μ : E, (d μ.1 : K₀)) := by
    apply Subtype.val_injective; have hnat (m : ℕ) : ((m : K₀) : k) = (m : k) := rfl
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, hnat, eι]
    rw [Finset.sum_coe_sort E (fun μ ↦ (d μ : k) * μ), Finset.sum_coe_sort E (fun μ ↦ (d μ : k)),
      htr_k, hdim_k]
  have hre : ∑ μ : E, (d μ.1 : ℝ) * (1 - (ι (eι μ)).re) = 0 := by
    have h := congrArg Complex.re
      (by simpa only [map_sum, map_mul, map_natCast] using congrArg ι hsum_K0)
    simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      zero_mul, sub_zero] at h; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, h, sub_self]
  have hnorm_one (μ : E) : ‖ι (eι μ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by
    rw [← map_pow, show (eι μ) ^ n = 1 from Subtype.ext (Module.End.pow_eq_one_of_hasEigenvalue hf
      ((Module.End.finite_hasEigenvalue f).mem_toFinset.mp μ.2)), map_one]) hn
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun (μ : E) _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr ((Complex.re_le_norm _).trans (hnorm_one μ).le))).mp hre
  have hall_one : ∀ μ ∈ E, μ = 1 := fun μ hμ ↦ by
    have hμeig := (Module.End.finite_hasEigenvalue f).mem_toFinset.mp hμ
    have hdpos : 0 < d μ := Nat.pos_of_ne_zero (by
      simpa [d, Submodule.finrank_eq_zero] using Module.End.hasEigenvalue_iff.mp hμeig)
    have hre1 : (ι (eι ⟨μ, hμ⟩)).re = 1 := by
      rcases mul_eq_zero.mp (hterm0 ⟨μ, hμ⟩ (Finset.mem_univ _)) with hd0 | hsub0
      · exact absurd (Nat.cast_eq_zero.mp hd0) hdpos.ne'
      · linarith
    have him0 : (ι (eι ⟨μ, hμ⟩)).im = 0 := by
      have hsq : Complex.normSq (ι (eι ⟨μ, hμ⟩)) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm_one ⟨μ, hμ⟩, one_pow]
      rw [Complex.normSq_apply, hre1, one_mul] at hsq; nlinarith
    exact congrArg Subtype.val (ι.injective ((Complex.ext hre1 him0).trans (map_one ι).symm))
  have hss1 : (f - (1 : Module.End k W)).IsSemisimple := by
    rw [show (1 : Module.End k W) = Algebra.algebraMap k (Module.End k W) 1 from (map_one _).symm]
    exact (Module.End.isSemisimple_sub_algebraMap_iff (μ := (1 : k))).mpr hf_ss
  refine sub_eq_zero.mp (hss1.eq_zero_iff_forall_eigenvalue.mpr fun μ hμ ↦ ?_)
  rw [show (f - (1 : Module.End k W)) = f - (1 : k) • LinearMap.id by
    rw [Module.End.one_eq_id, one_smul], Module.End.hasEigenvalue_sub_iff] at hμ
  linear_combination hall_one (μ + 1) ((Module.End.finite_hasEigenvalue f).mem_toFinset.mpr hμ)
/-- Over `[IsAlgClosed k] [CharZero k]`, `g ∈ V.ρ.ker ↔ V.character g = V.character 1`. -/
theorem mem_ker_iff_character_eq (V : FDRep k G) (g : G) :
    g ∈ V.ρ.ker ↔ V.character g = V.character 1 := by
  rw [MonoidHom.mem_ker, FDRep.char_one]
  refine ⟨fun hg ↦ ?_, fun htr ↦ ?_⟩
  · change LinearMap.trace k V (V.ρ g) = Module.finrank k V; rw [hg, LinearMap.trace_one]
  · have hg := isOfFinOrder_of_finite g
    exact eq_one_of_trace_eq_finrank_of_isAlgClosed hg.orderOf_pos.ne'
      (by rw [← map_pow, pow_orderOf_eq_one, map_one]) htr
/-- **Burnside–Brauer faithful tensor generation over `[IsAlgClosed k] [CharZero k]`**. -/
theorem exists_pos_finrank_hom_tensorPower_of_injective (V X : FDRep k G)
    (hV : Function.Injective V.ρ) (hX : 0 < Module.finrank k X) :
    ∃ n < FDRep.characterValueCount V, 0 < Module.finrank k (X ⟶ FDRep.tensorPower V n) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hne : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero hne; by_contra! hall
  have heval (g : G) : (FDRep.characterInterpolator V).eval (V.character g) =
      if g = 1 then 1 else 0 := by
    have hiff : V.character g = V.character 1 ↔ g = 1 := by
      rw [← mem_ker_iff_character_eq V g, MonoidHom.mem_ker]
      exact ⟨fun hg ↦ hV (hg.trans (map_one V.ρ).symm), fun hg ↦ by simp [hg]⟩
    simp only [FDRep.eval_characterInterpolator, hiff]
  have key := FDRep.sum_coeff_mul_finrank_hom_tensorPower_add V X (FDRep.characterInterpolator V) 0
  rw [FDRep.natDegree_characterInterpolator,
    Nat.sub_add_cancel (FDRep.characterValueCount_pos V)] at key
  have hlhs : ∑ j ∈ Finset.range (FDRep.characterValueCount V),
      (FDRep.characterInterpolator V).coeff j *
        (Module.finrank k (X ⟶ FDRep.tensorPower V (0 + j)) : k) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [zero_add, Nat.eq_zero_of_le_zero (hall j (Finset.mem_range.mp hj)),
        Nat.cast_zero, mul_zero]
  rw [hlhs] at key; simp only [pow_zero, one_mul, heval, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, inv_one, FDRep.char_one] at key
  exact (mul_ne_zero (inv_ne_zero hne) (Nat.cast_ne_zero.mpr hX.ne')) key.symm
omit [IsAlgClosed k] in
private lemma ker_le_of_mckayMultiplicity_pos {V : FDRep k G}
    {a b : TauCeti.SimpleClasses (FDRep k G)} (hab : 0 < mckayMultiplicity V a b)
    (ha : V.ρ.ker ≤ a.repr.ρ.ker) : V.ρ.ker ≤ b.repr.ρ.ker := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨ψ, hψ⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hab
  have := TauCeti.isSplitEpi_of_nonzero_to_simple hψ; let s := section_ ψ
  intro g hg; rw [MonoidHom.mem_ker]; ext v
  have hv : ψ.hom.hom.hom (s.hom.hom.hom v) = v :=
    congrArg (fun m : b.repr ⟶ b.repr ↦ m.hom.hom.hom v) (IsSplitEpi.id ψ)
  have hten : (a.repr ⊗ V).ρ g = 1 := by
    rw [FDRep.tensor_ρ, MonoidHom.mem_ker.mp (ha hg), MonoidHom.mem_ker.mp hg,
      TensorProduct.map_one]
  have hcomm := LinearMap.congr_fun (FDRep.hom_hom_hom_comm ψ g) (s.hom.hom.hom v)
  have hcomm' : ψ.hom.hom.hom (s.hom.hom.hom v) =
      b.repr.ρ g (ψ.hom.hom.hom (s.hom.hom.hom v)) := by simpa [hten] using hcomm
  rw [hv] at hcomm'; exact hcomm'.symm
/-- If `V` is faithful and has an undirected McKay graph, then `V.mckayGraph` is connected. -/
theorem connected_mckayGraph_of_injective {V : FDRep k G} (hV : Function.Injective V.ρ)
    (hU : IsUndirectedMcKayGraph V) : (mckayGraph V).Connected := by
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hreach_pow : ∀ (n : ℕ) (σ : TauCeti.SimpleClasses (FDRep k G)),
      0 < Module.finrank k (σ.repr ⟶ FDRep.tensorPower V n) →
        (mckayGraph V).Reachable mckayPrincipalVertex σ := by
    intro n; induction n with
    | zero =>
      intro σ hpos
      have e0 : FDRep.tensorPower V 0 ≅ 𝟙_ (FDRep k G) := (FDRep.nonempty_iso_of_character_eq
        _ _ (funext fun g ↦ by simp [FDRep.char_tensorPower])).some
      rw [(CategoryTheory.Linear.homCongr k (Iso.refl σ.repr) e0).finrank_eq] at hpos
      obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      have heq := TauCeti.SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨f, hf⟩
      rw [TauCeti.SimpleClasses.classOf_repr] at heq; rw [heq]; exact Graph.Reachable.refl (by simp)
    | succ n ih =>
      intro σ hpos
      have e1 : FDRep.tensorPower V (n + 1) ≅ FDRep.tensorPower V n ⊗ V :=
        (FDRep.nonempty_iso_of_character_eq _ _ (funext fun g ↦ by
          simp [FDRep.char_tensorPower, FDRep.char_tensor, pow_succ])).some
      rw [(CategoryTheory.Linear.homCongr k (Iso.refl σ.repr) e1).finrank_eq] at hpos
      obtain ⟨φ, _⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
      obtain ⟨ι, hι, f, hf, hbf, ⟨ef⟩⟩ := FDRep.exists_biproduct_simples (FDRep.tensorPower V n)
      let _ := hι; let _ := hf; let _ := hbf
      have htot : (∑ i : ι, (ef.hom ≫ biproduct.π f i ≫ biproduct.ι f i ≫ ef.inv)) =
          𝟙 (FDRep.tensorPower V n) := by
        have h1 := congrArg (fun m ↦ (ef.hom ≫ m) ≫ ef.inv) (biproduct.total (f := f))
        simpa only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, Iso.hom_inv_id,
          Category.comp_id] using h1
      have hwr : (∑ i : ι, (ef.hom ≫ biproduct.π f i) ▷ V ≫ (biproduct.ι f i ≫ ef.inv) ▷ V) =
          𝟙 (FDRep.tensorPower V n ⊗ V) := by
        simp_rw [← MonoidalCategory.comp_whiskerRight]; change (∑ i : ι, (tensorRight V).map
          (ef.hom ≫ biproduct.π f i ≫ biproduct.ι f i ≫ ef.inv)) = _
        rw [← Functor.map_sum, htot]; exact MonoidalCategory.id_whiskerRight _ V
      have hsum_ne : (∑ i : ι, φ ≫ (ef.hom ≫ biproduct.π f i) ▷ V ≫
          (biproduct.ι f i ≫ ef.inv) ▷ V) ≠ 0 := by
        rwa [← Preadditive.comp_sum, hwr, Category.comp_id]
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hi1 : φ ≫ (ef.hom ≫ biproduct.π f i) ▷ V ≠ 0 := fun h0 ↦
        hi (by rw [← Category.assoc, h0, zero_comp])
      let μ := TauCeti.SimpleClasses.classOf (f i)
      have hreach_μ := ih μ (by
        rw [(CategoryTheory.Linear.homCongr k (TauCeti.SimpleClasses.classOfReprIso (f i))
          (Iso.refl (FDRep.tensorPower V n))).finrank_eq]
        exact Module.finrank_pos_iff_exists_ne_zero.mpr
          ⟨biproduct.ι f i ≫ ef.inv, TauCeti.biproduct_ι_comp_inv_ne_zero ef i⟩)
      have hmult_pos : 0 < mckayMultiplicity V μ σ := by
        rw [mckayMultiplicity_eq_finrank_hom_to, (CategoryTheory.Linear.homCongr k (Iso.refl σ.repr)
          (whiskerRightIso (TauCeti.SimpleClasses.classOfReprIso (f i)) V)).finrank_eq]
        exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨φ ≫ (ef.hom ≫ biproduct.π f i) ▷ V, hi1⟩
      exact hreach_μ.trans (show (mckayGraph V).IsLink (s(μ, σ), 0) μ σ by
        rw [mckayGraph_isLink, hU.mckayEdgeBound_eq]; exact ⟨rfl, hmult_pos⟩).reachable
  rw [Graph.connected_iff_forall_reachable]
  refine ⟨⟨mckayPrincipalVertex, by simp⟩, fun μ σ _ _ ↦ ?_⟩
  have hpos_of : ∀ τ : TauCeti.SimpleClasses (FDRep k G),
      (mckayGraph V).Reachable mckayPrincipalVertex τ := fun τ ↦ by
    obtain ⟨n, -, hn⟩ := exists_pos_finrank_hom_tensorPower_of_injective V τ.repr hV
      (finrank_simple_pos τ.repr); exact hreach_pow n τ hn
  exact (hpos_of μ).symm.trans (hpos_of σ)
/-- **Connectivity criterion**: for undirected McKay graphs,
`V.mckayGraph.Connected ↔ Function.Injective V.ρ`. -/
theorem connected_mckayGraph_iff_injective {V : FDRep k G} (hU : IsUndirectedMcKayGraph V) :
    (mckayGraph V).Connected ↔ Function.Injective V.ρ := by
  refine ⟨fun hconn ↦ ?_, fun hV ↦ connected_mckayGraph_of_injective hV hU⟩
  have : NeZero (Nat.card G : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have hker_walk : ∀ ⦃μ τ : TauCeti.SimpleClasses (FDRep k G)⦄,
      (mckayGraph V).Walk μ τ → V.ρ.ker ≤ μ.repr.ρ.ker → V.ρ.ker ≤ τ.repr.ρ.ker := by
    intro μ τ p hμ; induction p with
    | nil => exact hμ
    | @cons a b c e hab _ ih =>
      apply ih; rw [mckayGraph_isLink, hU.mckayEdgeBound_eq] at hab
      exact ker_le_of_mckayMultiplicity_pos (lt_of_le_of_lt (Nat.zero_le _) hab.2) hμ
  have hall_ker (τ : TauCeti.SimpleClasses (FDRep k G)) : V.ρ.ker ≤ τ.repr.ρ.ker := by
    obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp
      (hconn.reachable (by simp : mckayPrincipalVertex ∈ V(mckayGraph V))
        (by simp : τ ∈ V(mckayGraph V)))
    refine hker_walk p fun g _ ↦ ?_
    have e0 := TauCeti.SimpleClasses.classOfReprIso (𝟙_ (FDRep k G))
    rw [MonoidHom.mem_ker, mckayPrincipalVertex_def, FDRep.Iso.conj_ρ e0.symm g, FDRep.tensorUnit_ρ]
    ext v; simp [LinearEquiv.conj_apply]
  obtain ⟨ι, hι, f, hf, hbf, ⟨ef⟩⟩ :=
    FDRep.exists_biproduct_simples (FDRep.ofShrink (Representation.leftRegular k G))
  let _ := hι; let _ := hf; let _ := hbf
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro g hg
  have hf_triv (i : ι) : (f i).ρ g = 1 := by
    have hfi := hall_ker (TauCeti.SimpleClasses.classOf (f i)) hg; rw [MonoidHom.mem_ker] at hfi
    rw [FDRep.Iso.conj_ρ (TauCeti.SimpleClasses.classOfReprIso (f i)) g, hfi]
    ext v; simp [LinearEquiv.conj_apply]
  have hbip_triv : (⨁ f).ρ g = 1 := by
    let toLin : (⨁ f ⟶ ⨁ f) →+ ((⨁ f : FDRep k G) →ₗ[k] (⨁ f : FDRep k G)) :=
      { toFun := fun m ↦ m.hom.hom.hom, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have htot : ∑ i : ι, (biproduct.ι f i).hom.hom.hom ∘ₗ (biproduct.π f i).hom.hom.hom =
        LinearMap.id := by
      have h1 := congrArg toLin (biproduct.total (f := f)); rw [map_sum] at h1; exact h1
    ext v; have hv1 := LinearMap.congr_fun htot v
    have hv2 := LinearMap.congr_fun htot ((⨁ f).ρ g v)
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply] at hv1 hv2
    conv_lhs => rw [← hv2]
    conv_rhs => rw [← hv1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hp := LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biproduct.π f i) g) v
    simp only [LinearMap.comp_apply] at hp; rw [hp, hf_triv i]; rfl
  have hreg_triv : (FDRep.ofShrink (Representation.leftRegular k G)).ρ g = 1 := by
    rw [FDRep.Iso.conj_ρ ef.symm g, hbip_triv]; ext v; simp [LinearEquiv.conj_apply]
  let eShrink := FDRep.ofShrinkEquiv (Representation.leftRegular k G)
  have hleft : Representation.leftRegular k G g = 1 := LinearMap.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := eShrink.toLinearEquiv.surjective x
    have hc := LinearMap.congr_fun (eShrink.isIntertwining' g) y
    change (eShrink.toLinearEquiv) (((FDRep.ofShrink (Representation.leftRegular k G)).ρ g) y) =
      (Representation.leftRegular k G g) (eShrink.toLinearEquiv y) at hc
    rw [← hc, hreg_triv]; rfl
  have hsingle := LinearMap.congr_fun hleft (MonoidAlgebra.single (1 : G) (1 : k))
  rw [Representation.ofMulAction_single, smul_eq_mul, mul_one] at hsingle
  exact (MonoidAlgebra.single_left_inj (by norm_num : (1 : k) ≠ 0)).mp hsingle

/-! ### Quotient Descent Along `N := V.ρ.ker` -/

/-- Canonical descent of `V : FDRep k G` to a faithful representation of `G ⧸ V.ρ.ker`. -/
@[expose] noncomputable def quotientOfKer (V : FDRep k G) : FDRep k (G ⧸ V.ρ.ker) :=
  FDRep.of (Representation.ofQuotient V.ρ V.ρ.ker)
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- Explicit representation action of `V.quotientOfKer`. -/
theorem quotientOfKer_ρ (V : FDRep k G) :
    (quotientOfKer V).ρ = Representation.ofQuotient V.ρ V.ρ.ker := (rfl)
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- Inflating `V.quotientOfKer` along `QuotientGroup.mk' V.ρ.ker` is isomorphic to `V`. -/
noncomputable def actionResQuotientOfKerIso (V : FDRep k G) :
    ((Action.res (FGModuleCat k) (QuotientGroup.mk' V.ρ.ker)).obj (quotientOfKer V) :
      FDRep k G) ≅ V :=
  LinearEquiv.toFDRepIso (LinearEquiv.refl k (V : Type u)) fun g v ↦ by
    have hρ : FDRep.ρ ((Action.res (FGModuleCat k) (QuotientGroup.mk' V.ρ.ker)).obj
        (quotientOfKer V) : FDRep k G) g = (quotientOfKer V).ρ (QuotientGroup.mk' V.ρ.ker g) :=
      LinearMap.ext fun _ ↦ rfl
    rw [hρ, quotientOfKer_ρ]
    exact LinearMap.congr_fun
      (DFunLike.congr_fun (Representation.ofQuotient_comp_mk' V.ρ V.ρ.ker) g) v
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- `V.quotientOfKer` is faithful: its kernel is `⊥`. -/
@[simp] theorem ker_quotientOfKer_eq_bot (V : FDRep k G) : (quotientOfKer V).ρ.ker = ⊥ :=
  (MonoidHom.ker_eq_bot_iff _).mpr ((Representation.injective_ofQuotient_iff V.ρ V.ρ.ker).mpr rfl)
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- `V.quotientOfKer.ρ` is injective. -/
theorem quotientOfKer_injective (V : FDRep k G) : Function.Injective (quotientOfKer V).ρ :=
  (MonoidHom.ker_eq_bot_iff _).mp (ker_quotientOfKer_eq_bot V)
omit [IsAlgClosed k] [CharZero k] [Finite G] in
private theorem simple_actionRes_of_surjective {H : Type*} [Group H] (π : G →* H)
    (hπ : Function.Surjective π) (W : FDRep k H) [Simple W] :
    Simple ((Action.res (FGModuleCat k) π).obj W) := by
  rw [FDRep.simple_iff_isIrreducible]; have hW := FDRep.isIrreducible_of_simple W
  have : Nontrivial (((Action.res (FGModuleCat k) π).obj W : FDRep k G)) := hW.nontrivial
  refine ⟨fun T ↦ ?_⟩; let T' : Subrepresentation W.ρ := ⟨T.toSubmodule, fun h v hv ↦ by
    obtain ⟨g, rfl⟩ := hπ h; exact T.apply_mem_toSubmodule g hv⟩
  exact (eq_bot_or_eq_top T').imp (fun h ↦ Subrepresentation.toSubmodule_injective
    (SetLike.coe_injective (congrArg (fun S ↦ (S.toSubmodule : Set (W : Type u))) h)))
    (fun h ↦ Subrepresentation.toSubmodule_injective (SetLike.coe_injective
      (congrArg (fun S ↦ (S.toSubmodule : Set (W : Type u))) h)))
omit [IsAlgClosed k] [CharZero k] [Finite G] in
private theorem quotientOfKer_simpleClasses_bridge (V : FDRep k G) :
    ∃ vEquiv : TauCeti.SimpleClasses (FDRep k (G ⧸ V.ρ.ker)) ≃
        {μ : TauCeti.SimpleClasses (FDRep k G) // V.ρ.ker ≤ μ.repr.ρ.ker},
      (vEquiv mckayPrincipalVertex).1 = mckayPrincipalVertex ∧ ∀ μ τ,
        mckayMultiplicity V (vEquiv μ).1 (vEquiv τ).1 =
          mckayMultiplicity (quotientOfKer V) μ τ := by
  classical
  let N := V.ρ.ker; let π : G →* G ⧸ N := QuotientGroup.mk' N
  let F := Action.res (FGModuleCat k) π; have hπ := QuotientGroup.mk'_surjective N
  let toG : TauCeti.SimpleClasses (FDRep k (G ⧸ N)) →
      {μ : TauCeti.SimpleClasses (FDRep k G) // N ≤ μ.repr.ρ.ker} := fun μ ↦
    let M : FDRep k G := F.obj μ.repr
    let _ : Simple M := simple_actionRes_of_surjective π hπ μ.repr
    ⟨TauCeti.SimpleClasses.classOf M, fun g hg ↦ by
      have hpg : π g = 1 := by simpa [π] using (QuotientGroup.eq_one_iff g).mpr hg
      have htriv : M.ρ g = 1 := by
        ext v; change (μ.repr.ρ (π g)) (v : μ.repr) = (v : μ.repr); rw [hpg, map_one]; rfl
      rw [MonoidHom.mem_ker, FDRep.Iso.conj_ρ (TauCeti.SimpleClasses.classOfReprIso M).symm g,
        htriv]; ext v; simp [LinearEquiv.conj_apply]⟩
  have htoG_inj : Function.Injective toG := fun μ₁ μ₂ h ↦ by
    let _ : Simple (F.obj μ₁.repr) := simple_actionRes_of_surjective π hπ μ₁.repr
    let _ : Simple (F.obj μ₂.repr) := simple_actionRes_of_surjective π hπ μ₂.repr
    obtain ⟨i⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp
      (congrArg Subtype.val h)
    have hpos : 0 < Module.finrank k (F.obj μ₁.repr ⟶ F.obj μ₂.repr) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨i.hom, fun h0 ↦ Simple.not_isZero _
        ((IsZero.iff_id_eq_zero _).mpr (by rw [← i.hom_inv_id, h0, zero_comp]))⟩
    rw [MonoidHom.finrank_hom_actionRes_of_surjective π hπ] at hpos
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
    simpa [TauCeti.SimpleClasses.classOf_repr] using
      TauCeti.SimpleClasses.classOf_eq_iff_exists_ne_zero.mpr ⟨f, hf⟩
  have htoG_surj : Function.Surjective toG := fun ⟨μ, hμ⟩ ↦ by
    have : Representation.IsTrivial (μ.repr.ρ.comp N.subtype) :=
      ⟨fun ⟨g, hg⟩ ↦ MonoidHom.mem_ker.mp (hμ hg)⟩
    let W : FDRep k (G ⧸ N) := FDRep.of (Representation.ofQuotient μ.repr.ρ N)
    have hW_iso : (F.obj W : FDRep k G) ≅ μ.repr :=
      LinearEquiv.toFDRepIso (LinearEquiv.refl k (μ.repr : Type u)) fun g v ↦ by
        change W.ρ (π g) v = μ.repr.ρ g v; exact LinearMap.congr_fun
          (DFunLike.congr_fun (Representation.ofQuotient_comp_mk' μ.repr.ρ N) g) v
    have hW_simple : Simple W := by
      have hμ_irr := FDRep.isIrreducible_of_simple μ.repr
      have : Nontrivial (W : Type u) := hμ_irr.nontrivial
      have : IsSimpleOrder (Subrepresentation μ.repr.ρ) := hμ_irr
      rw [FDRep.simple_iff_isIrreducible]; refine ⟨fun T ↦ ?_⟩
      let T' : Subrepresentation μ.repr.ρ := ⟨T.toSubmodule, fun g v hv ↦ by
        simpa [W, π] using T.apply_mem_toSubmodule (π g) hv⟩
      exact (eq_bot_or_eq_top T').imp (fun h ↦ Subrepresentation.toSubmodule_injective
        (SetLike.coe_injective (congrArg (fun S ↦ (S.toSubmodule : Set (μ.repr : Type u))) h)))
        (fun h ↦ Subrepresentation.toSubmodule_injective (SetLike.coe_injective
          (congrArg (fun S ↦ (S.toSubmodule : Set (μ.repr : Type u))) h)))
    let _ := hW_simple; refine ⟨TauCeti.SimpleClasses.classOf W, Subtype.ext ?_⟩
    let _ : Simple (F.obj (TauCeti.SimpleClasses.classOf W).repr) :=
      simple_actionRes_of_surjective π hπ _
    change TauCeti.SimpleClasses.classOf (F.obj (TauCeti.SimpleClasses.classOf W).repr) = μ
    rw [← TauCeti.SimpleClasses.classOf_repr μ, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨F.mapIso (TauCeti.SimpleClasses.classOfReprIso W) ≪≫ hW_iso⟩
  refine ⟨Equiv.ofBijective toG ⟨htoG_inj, htoG_surj⟩, ?_, ?_⟩
  · let _ : Simple (F.obj (mckayPrincipalVertex :
        TauCeti.SimpleClasses (FDRep k (G ⧸ N))).repr) :=
      simple_actionRes_of_surjective π hπ (mckayPrincipalVertex : _).repr
    change TauCeti.SimpleClasses.classOf _ = mckayPrincipalVertex
    conv_rhs => rw [mckayPrincipalVertex_def]
    rw [TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso]
    exact ⟨F.mapIso (TauCeti.SimpleClasses.classOfReprIso _) ≪≫ (Functor.Monoidal.εIso F).symm⟩
  · intro μ τ; let _ : Simple (F.obj μ.repr) := simple_actionRes_of_surjective π hπ μ.repr
    let _ : Simple (F.obj τ.repr) := simple_actionRes_of_surjective π hπ τ.repr
    have htens : F.obj μ.repr ⊗ F.obj (quotientOfKer V) ≅ F.obj (μ.repr ⊗ (quotientOfKer V)) :=
      (Functor.Monoidal.μIso F μ.repr (quotientOfKer V)).symm
    change Module.finrank k ((TauCeti.SimpleClasses.classOf (F.obj μ.repr)).repr ⊗ V ⟶
      (TauCeti.SimpleClasses.classOf (F.obj τ.repr)).repr) = _
    rw [(CategoryTheory.Linear.homCongr k (tensorIso (TauCeti.SimpleClasses.classOfReprIso _)
      (actionResQuotientOfKerIso V).symm ≪≫ htens)
      (TauCeti.SimpleClasses.classOfReprIso _)).finrank_eq, mckayMultiplicity_def]
    exact MonoidHom.finrank_hom_actionRes_of_surjective π hπ _ _
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- Unconditional isomorphism between `V.mckayGraph.induce {μ | V.ρ.ker ≤ μ.repr.ρ.ker}` and
`V.quotientOfKer.mckayGraph`. -/
theorem nonempty_mckayGraph_induce_iso_quotientOfKer (V : FDRep k G) :
    Nonempty (((mckayGraph V).induce {μ | V.ρ.ker ≤ μ.repr.ρ.ker}).Iso
      (mckayGraph (quotientOfKer V))) := by
  obtain ⟨vEquiv, -, hmult⟩ := quotientOfKer_simpleClasses_bridge V
  exact ⟨(mckayGraphIsoInduceOfEquiv V {μ | V.ρ.ker ≤ μ.repr.ρ.ker} (quotientOfKer V) vEquiv
    fun μ τ ↦ by simp only [mckayEdgeBound_def, hmult]).symm⟩
omit [IsAlgClosed k] in
private lemma isClosedSubgraph_induce_ker_le (V : FDRep k G) :
    (mckayGraph V).induce {μ | V.ρ.ker ≤ μ.repr.ρ.ker} ≤c (mckayGraph V) := by
  refine Graph.IsClosedSubgraph.mk'
    (Graph.induce_le fun _ _ ↦ Set.mem_univ _) fun e x ⟨y, hxy⟩ hx ↦ ?_
  rw [mckayGraph_isLink] at hxy; rw [Graph.edgeSet_induce]
  exact ⟨x, y, hxy, hx, ker_le_of_mckayMultiplicity_pos
    (lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le _) hxy.2) (min_le_left _ _)) hx⟩
private noncomputable def graphIsoOfInducedMatch {α₁ β₁ α₂ β₂ : Type*}
    {G₁ H₁ : Graph α₁ β₁} {G₂ H₂ : Graph α₂ β₂} (φ : G₁.Iso G₂) (hH₁ : H₁ ≤ G₁) (hH₂ : H₂ ≤ G₂)
    (hlink₁ : ∀ {e x y}, H₁.IsLink e x y ↔ G₁.IsLink e x y ∧ x ∈ V(H₁) ∧ y ∈ V(H₁))
    (hlink₂ : ∀ {e x y}, H₂.IsLink e x y ↔ G₂.IsLink e x y ∧ x ∈ V(H₂) ∧ y ∈ V(H₂))
    (hmem : ∀ x : V(G₁), x.1 ∈ V(H₁) ↔ (φ.vertexEquiv x).1 ∈ V(H₂)) : H₁.Iso H₂ := by
  classical
  have hedge (e : β₁) : e ∈ E(H₁) ↔ ∃ he : e ∈ E(G₁), (φ.edgeEquiv ⟨e, he⟩).1 ∈ E(H₂) := by
    refine ⟨fun he ↦ ?_, fun ⟨he₁, hmem₂⟩ ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet he
      have he₁ := hH₁.edgeSet_mono he; rw [hlink₁] at hxy
      exact ⟨he₁, (hlink₂.mpr ⟨(φ.map_isLink_iff ⟨e, he₁⟩ ⟨x, hH₁.vertexSet_mono hxy.2.1⟩
        ⟨y, hH₁.vertexSet_mono hxy.2.2⟩).mpr hxy.1, (hmem _).mp hxy.2.1,
        (hmem _).mp hxy.2.2⟩).edge_mem⟩
    · obtain ⟨x', y', hxy'⟩ := Graph.exists_isLink_of_mem_edgeSet hmem₂; rw [hlink₂] at hxy'
      let vx := φ.vertexEquiv.symm ⟨x', hH₂.vertexSet_mono hxy'.2.1⟩
      let vy := φ.vertexEquiv.symm ⟨y', hH₂.vertexSet_mono hxy'.2.2⟩
      have hfx := φ.vertexEquiv.apply_symm_apply ⟨x', hH₂.vertexSet_mono hxy'.2.1⟩
      have hfy := φ.vertexEquiv.apply_symm_apply ⟨y', hH₂.vertexSet_mono hxy'.2.2⟩
      exact (hlink₁.mpr ⟨(φ.map_isLink_iff ⟨e, he₁⟩ vx vy).mp (by rw [hfx, hfy]; exact hxy'.1),
        (hmem vx).mpr (by rw [hfx]; exact hxy'.2.1),
        (hmem vy).mpr (by rw [hfy]; exact hxy'.2.2)⟩).edge_mem
  have hv2 (x : V(G₂)) (hx : x.1 ∈ V(G₂)) : (⟨x.1, hx⟩ : V(G₂)) = x := rfl
  have hv1 (x : V(G₁)) (hx : x.1 ∈ V(G₁)) : (⟨x.1, hx⟩ : V(G₁)) = x := rfl
  have he2 (e : E(G₂)) (he : e.1 ∈ E(G₂)) : (⟨e.1, he⟩ : E(G₂)) = e := rfl
  have he1 (e : E(G₁)) (he : e.1 ∈ E(G₁)) : (⟨e.1, he⟩ : E(G₁)) = e := rfl
  exact
    { vertexEquiv :=
        { toFun := fun x ↦ ⟨(φ.vertexEquiv ⟨x.1, hH₁.vertexSet_mono x.2⟩).1, (hmem _).mp x.2⟩
          invFun := fun y ↦ ⟨(φ.vertexEquiv.symm ⟨y.1, hH₂.vertexSet_mono y.2⟩).1, (hmem _).mpr
            (by rw [φ.vertexEquiv.apply_symm_apply ⟨y.1, hH₂.vertexSet_mono y.2⟩]; exact y.2)⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            change (φ.vertexEquiv.symm _).1 = x; rw [hv2]
            exact congrArg Subtype.val (φ.vertexEquiv.symm_apply_apply _))
          right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by
            change (φ.vertexEquiv _).1 = y; rw [hv1]
            exact congrArg Subtype.val (φ.vertexEquiv.apply_symm_apply _)) }
      edgeEquiv :=
        { toFun := fun e ↦ ⟨(φ.edgeEquiv ⟨e.1, hH₁.edgeSet_mono e.2⟩).1, ((hedge e.1).mp e.2).2⟩
          invFun := fun e' ↦ ⟨(φ.edgeEquiv.symm ⟨e'.1, hH₂.edgeSet_mono e'.2⟩).1, (hedge _).mpr
            ⟨_, by rw [φ.edgeEquiv.apply_symm_apply ⟨e'.1, hH₂.edgeSet_mono e'.2⟩]; exact e'.2⟩⟩
          left_inv := fun ⟨e, he⟩ ↦ Subtype.ext (by
            change (φ.edgeEquiv.symm _).1 = e; rw [he2]
            exact congrArg Subtype.val (φ.edgeEquiv.symm_apply_apply _))
          right_inv := fun ⟨e', he'⟩ ↦ Subtype.ext (by
            change (φ.edgeEquiv _).1 = e'; rw [he1]
            exact congrArg Subtype.val (φ.edgeEquiv.apply_symm_apply _)) }
      map_isLink_iff := fun e x y ↦ by
        simp only [Equiv.coe_fn_mk, hlink₁, hlink₂]
        have hm := φ.map_isLink_iff ⟨e.1, hH₁.edgeSet_mono e.2⟩ ⟨x.1, hH₁.vertexSet_mono x.2⟩
          ⟨y.1, hH₁.vertexSet_mono y.2⟩
        exact ⟨fun ⟨hl, _⟩ ↦ ⟨hm.mp hl, x.2, y.2⟩,
          fun ⟨hl, _⟩ ↦ ⟨hm.mpr hl, (hmem _).mp x.2, (hmem _).mp y.2⟩⟩ }
omit [IsAlgClosed k] in
/-- Unconditional isomorphism between `V.mckayPrincipalComponent` and
`V.quotientOfKer.mckayPrincipalComponent`. -/
theorem nonempty_mckayPrincipalComponent_iso_quotientOfKer_mckayPrincipalComponent (V : FDRep k G) :
    Nonempty ((mckayPrincipalComponent V).Iso (mckayPrincipalComponent (quotientOfKer V))) := by
  classical
  obtain ⟨vEquiv, hv0, hmult⟩ := quotientOfKer_simpleClasses_bridge V
  let S : Set (TauCeti.SimpleClasses (FDRep k G)) := {μ | V.ρ.ker ≤ μ.repr.ρ.ker}
  let φ := mckayGraphIsoInduceOfEquiv V S (quotientOfKer V) vEquiv fun μ τ ↦ by
    simp only [mckayEdgeBound_def, hmult]
  have hcl := isClosedSubgraph_induce_ker_le V
  have h0_mem : mckayPrincipalVertex ∈ V((mckayGraph V).induce S) := by
    rw [← hv0]; exact (vEquiv mckayPrincipalVertex).2
  have hsub_le : mckayPrincipalComponent V ≤ (mckayGraph V).induce S :=
    (mckayGraph V).connectedComponentSubgraph_le_of_isClosedSubgraph hcl
      SimpleGraph.ConnectedComponent.connectedComponentMk_mem h0_mem
  have hreach_ind {y} : ((mckayGraph V).induce S).Reachable mckayPrincipalVertex y ↔
      y ∈ V(mckayPrincipalComponent V) :=
    ⟨fun hr ↦ (mem_vertexSet_mckayPrincipalComponent_iff V y).mpr (hr.mono hcl.le), fun hy ↦
      ((connected_mckayPrincipalComponent V).reachable
        (mckayPrincipalVertex_mem_mckayPrincipalComponent V) hy).mono hsub_le⟩
  have hmem (x : V(mckayGraph (quotientOfKer V))) :
      x.1 ∈ V(mckayPrincipalComponent (quotientOfKer V)) ↔
      (φ.vertexEquiv x).1 ∈ V(mckayPrincipalComponent V) := by
    rw [mem_vertexSet_mckayPrincipalComponent_iff, ← hreach_ind, ← hv0]
    exact (φ.reachable_iff ⟨mckayPrincipalVertex, Set.mem_univ _⟩ ⟨x.1, Set.mem_univ _⟩).symm
  exact ⟨(graphIsoOfInducedMatch φ (isConnectedComponentOf_mckayPrincipalComponent _).le hsub_le
    (fun {e x y} ↦ mckayPrincipalComponent_isLink (quotientOfKer V) e x y) (fun {e x y} ↦ by
      rw [mckayPrincipalComponent_isLink, Graph.induce_isLink]
      exact ⟨fun ⟨hl, hx, hy⟩ ↦
        ⟨⟨hl, hsub_le.vertexSet_mono hx, hsub_le.vertexSet_mono hy⟩, hx, hy⟩,
        fun ⟨⟨hl, _, _⟩, hx, hy⟩ ↦ ⟨hl, hx, hy⟩⟩) hmem).symm⟩
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- When `V.IsUndirectedMcKayGraph`, `V.quotientOfKer` also has an undirected McKay graph. -/
theorem IsUndirectedMcKayGraph.quotientOfKer {V : FDRep k G} (hV : IsUndirectedMcKayGraph V) :
    IsUndirectedMcKayGraph (PaperLib.FDRep.quotientOfKer V) := by
  obtain ⟨vEquiv, -, hmult⟩ := quotientOfKer_simpleClasses_bridge V
  intro μ τ; rw [← hmult μ τ, ← hmult τ μ, hV (vEquiv μ).1 (vEquiv τ).1]
/-- **Quotient descent for the principal component**: if `V.IsUndirectedMcKayGraph`, then
`V.mckayPrincipalComponent` is isomorphic to `V.quotientOfKer.mckayGraph`. -/
theorem IsUndirectedMcKayGraph.nonempty_mckayPrincipalComponent_iso_quotientOfKer
    {V : FDRep k G} (hV : IsUndirectedMcKayGraph V) :
    Nonempty ((mckayPrincipalComponent V).Iso (mckayGraph (PaperLib.FDRep.quotientOfKer V))) := by
  have hconn_q := connected_mckayGraph_of_injective (quotientOfKer_injective V) hV.quotientOfKer
  obtain ⟨φ⟩ := nonempty_mckayGraph_induce_iso_quotientOfKer V
  have hconn_ind := φ.symm.connected hconn_q; have hcl := isClosedSubgraph_induce_ker_le V
  have h0_mem : mckayPrincipalVertex ∈ V((mckayGraph V).induce {μ | V.ρ.ker ≤ μ.repr.ρ.ker}) := by
    obtain ⟨vEquiv, hv0, _⟩ := quotientOfKer_simpleClasses_bridge V
    rw [← hv0]; exact (vEquiv mckayPrincipalVertex).2
  have hcomp_ind : ((mckayGraph V).induce {μ | V.ρ.ker ≤ μ.repr.ρ.ker}).IsConnectedComponentOf
      (mckayGraph V) := by
    rw [Graph.isConnectedComponentOf_iff]
    exact ⟨hcl, ⟨mckayPrincipalVertex, h0_mem⟩, fun H hHcl ⟨z, hz⟩ hle ↦
      hconn_ind.ext_of_isClosedSubgraph (hHcl.anti_right hle hcl.le) ⟨z, hz⟩⟩
  exact ⟨(isConnectedComponentOf_mckayPrincipalComponent V).eq_of_mem_of_mem hcomp_ind
    (mckayPrincipalVertex_mem_mckayPrincipalComponent V) h0_mem ▸ φ⟩
omit [IsAlgClosed k] [CharZero k] [Finite G] in
/-- In an undirected McKay forest, the principal component is a tree. -/
theorem IsUndirectedMcKayForest.isTree_mckayPrincipalComponent {V : FDRep k G}
    (hV : IsUndirectedMcKayForest V) : (mckayPrincipalComponent V).IsTree :=
  (Graph.isTree_def _).mpr ⟨connected_mckayPrincipalComponent V,
    hV.isForest.anti (isConnectedComponentOf_mckayPrincipalComponent V).le⟩
/-- In an undirected McKay forest, `V.quotientOfKer` is an undirected McKay tree. -/
theorem IsUndirectedMcKayForest.isUndirectedMcKayTree_quotientOfKer {V : FDRep k G}
    (hV : IsUndirectedMcKayForest V) : IsUndirectedMcKayTree (quotientOfKer V) := by
  obtain ⟨φ⟩ := IsUndirectedMcKayGraph.nonempty_mckayPrincipalComponent_iso_quotientOfKer
    hV.isUndirected
  exact ⟨hV.isUndirected.quotientOfKer, φ.isTree_iff.mp hV.isTree_mckayPrincipalComponent⟩
end Structure
end PaperLib.FDRep
/-! ### 5. Canonical Hedgehog Multigraph `PaperLib.Graph.hedgehog` -/
namespace PaperLib.Graph
section Hedgehog
/-- A simple graph viewed as a multigraph is a tree iff it is a simple-graph tree. -/
theorem isTree_ofSimpleGraph_iff {α : Type u} (H : SimpleGraph α) :
    (Graph.ofSimpleGraph H).IsTree ↔ H.IsTree := by
  rw [Graph.isTree_def, Graph.connected_iff_toSimpleGraph_connected,
    Graph.isForest_ofSimpleGraph_iff, (Graph.toSimpleGraphOfSimpleGraphIso H).connected_iff,
    SimpleGraph.isTree_iff]
/-- The canonical hedgehog multigraph with `m` spines (`some i` attached to `none`). -/
def hedgehog (m : ℕ) : Graph (Option (Fin m)) (Sym2 (Option (Fin m))) :=
  Graph.ofSimpleGraph (SimpleGraph.starGraph (none : Option (Fin m)))
/-- Explicit unfolding equation for `PaperLib.Graph.hedgehog`. -/
theorem hedgehog_def (m : ℕ) :
    hedgehog m = Graph.ofSimpleGraph (SimpleGraph.starGraph (none : Option (Fin m))) := (rfl)
/-- The vertex set of `PaperLib.Graph.hedgehog m` is `Set.univ`. -/
@[simp, grind =] theorem vertexSet_hedgehog (m : ℕ) : V(hedgehog m) = Set.univ := (rfl)
/-- Adjacency characterization in `PaperLib.Graph.hedgehog m`. -/
@[simp, grind =] theorem adj_hedgehog (m : ℕ) (x y : Option (Fin m)) :
    (hedgehog m).Adj x y ↔ x ≠ y ∧ (x = none ∨ y = none) := by
  rw [hedgehog_def, Graph.ofSimpleGraph_adj_iff, SimpleGraph.starGraph_adj]
/-- Every hedgehog multigraph is connected. -/
theorem connected_hedgehog (m : ℕ) : (hedgehog m).Connected := by
  rw [hedgehog_def, Graph.connected_iff_toSimpleGraph_connected,
    (Graph.toSimpleGraphOfSimpleGraphIso _).connected_iff]
  exact SimpleGraph.connected_starGraph none
/-- Every hedgehog multigraph is a tree. -/
theorem isTree_hedgehog (m : ℕ) : (hedgehog m).IsTree := by
  rw [hedgehog_def, isTree_ofSimpleGraph_iff]; exact SimpleGraph.isTree_starGraph none
/-- `PaperLib.Graph.hedgehog m` has `m + 1` vertices. -/
theorem ncard_vertexSet_hedgehog (m : ℕ) : V(hedgehog m).ncard = m + 1 := by
  rw [vertexSet_hedgehog, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_fin]
/-- `PaperLib.Graph.hedgehog m` has `m` edges. -/
@[simp] theorem ncard_edgeSet_hedgehog (m : ℕ) : E(hedgehog m).ncard = m := by
  have h := (isTree_hedgehog m).ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [ncard_vertexSet_hedgehog] at h; omega
/-- The degree of a spine vertex `some i` in `PaperLib.Graph.hedgehog m` is `1`. -/
@[simp] theorem degree_hedgehog_some (m : ℕ) (i : Fin m) : (hedgehog m).degree (some i) = 1 := by
  classical rw [hedgehog_def, Graph.degree_ofSimpleGraph]
  exact SimpleGraph.degree_starGraph_of_ne_center (Option.some_ne_none i)
/-- The degree of the center `none` in `PaperLib.Graph.hedgehog m` is `m`. -/
@[simp] theorem degree_hedgehog_none (m : ℕ) : (hedgehog m).degree none = m := by
  classical rw [hedgehog_def, Graph.degree_ofSimpleGraph, SimpleGraph.degree_starGraph_center,
    Fintype.card_option, Fintype.card_fin]; omega
/-- Every spine vertex `some i` is a leaf of `PaperLib.Graph.hedgehog m`. -/
theorem isLeaf_hedgehog_some (m : ℕ) (i : Fin m) : (hedgehog m).IsLeaf (some i) := by
  rw [Graph.isLeaf_iff_degree_eq_one (Set.toFinite _)]; exact degree_hedgehog_some m i
/-- The center `none` is a leaf of `PaperLib.Graph.hedgehog m` if and only if `m = 1`. -/
theorem isLeaf_hedgehog_none_iff (m : ℕ) : (hedgehog m).IsLeaf none ↔ m = 1 := by
  rw [Graph.isLeaf_iff_degree_eq_one (Set.toFinite _), degree_hedgehog_none]
/-- For `2 ≤ m`, a vertex of `PaperLib.Graph.hedgehog m` is a leaf iff it is not `none`. -/
theorem isLeaf_hedgehog_iff_of_two_le {m : ℕ} (hm : 2 ≤ m) (x : Option (Fin m)) :
    (hedgehog m).IsLeaf x ↔ x ≠ none := by
  cases x with
  | none => simp only [isLeaf_hedgehog_none_iff, ne_eq, not_true_eq_false, iff_false]; omega
  | some i => exact iff_of_true (isLeaf_hedgehog_some m i) (Option.some_ne_none i)
/-- Every vertex of `PaperLib.Graph.hedgehog 1` is a leaf. -/
theorem isLeaf_hedgehog_one (x : Option (Fin 1)) : (hedgehog 1).IsLeaf x :=
  match x with | none => (isLeaf_hedgehog_none_iff 1).mpr rfl | some i => isLeaf_hedgehog_some 1 i
end Hedgehog
end PaperLib.Graph
/-! ### 6. Concrete Witnesses: `Multiplicative (ZMod 2)` and `DihedralGroup 3` -/
namespace PaperLib.FDRep
section ZModTwoWitness
/-- The nontrivial sign linear character `Multiplicative (ZMod 2) →* kˣ`. -/
def mckayZModTwoSignChar (k : Type u) [CommRing k] : Multiplicative (ZMod 2) →* kˣ :=
  MulEquiv.zmodCoordChar (MulEquiv.refl (Multiplicative (ZMod 2))) (by simp : (-1 : kˣ) ^ 2 = 1)
/-- Evaluating `PaperLib.FDRep.mckayZModTwoSignChar k` at `Multiplicative.ofAdd 1` gives `-1`. -/
@[simp] theorem mckayZModTwoSignChar_ofAdd_one (k : Type u) [CommRing k] :
    mckayZModTwoSignChar k (Multiplicative.ofAdd 1) = -1 := by
  simp [mckayZModTwoSignChar, show (1 : ZMod 2).val = 1 by decide]
/-- The 1-dimensional sign representation of `Multiplicative (ZMod 2)` over `k`. -/
noncomputable def mckayZModTwoSignRep (k : Type u) [CommRing k] :
    FDRep k (Multiplicative (ZMod 2)) :=
  FDRep.ofLinearCharacter (mckayZModTwoSignChar k)
/-- Explicit unfolding equation for `PaperLib.FDRep.mckayZModTwoSignRep`. -/
theorem mckayZModTwoSignRep_def (k : Type u) [CommRing k] :
    mckayZModTwoSignRep k = FDRep.ofLinearCharacter (mckayZModTwoSignChar k) := (rfl)
/-- `PaperLib.FDRep.mckayZModTwoSignRep k` is a simple object over any field `k`. -/
instance instSimpleMcKayZModTwoSignRep (k : Type u) [Field k] :
    Simple (mckayZModTwoSignRep k) := by
  rw [mckayZModTwoSignRep_def]; infer_instance
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
private lemma mckayZModTwoSignRep_data :
    let v₀ : TauCeti.SimpleClasses (FDRep k (Multiplicative (ZMod 2))) := mckayPrincipalVertex
    let v₁ : TauCeti.SimpleClasses (FDRep k (Multiplicative (ZMod 2))) :=
      TauCeti.SimpleClasses.classOf (mckayZModTwoSignRep k)
    v₀ ≠ v₁ ∧ (∀ μ, μ = v₀ ∨ μ = v₁) ∧ IsUndirectedMcKayGraph (mckayZModTwoSignRep k) ∧
      mckayEdgeBound (mckayZModTwoSignRep k) v₀ v₀ = 0 ∧
      mckayEdgeBound (mckayZModTwoSignRep k) v₀ v₁ = 1 ∧
      mckayEdgeBound (mckayZModTwoSignRep k) v₁ v₀ = 1 ∧
      mckayEdgeBound (mckayZModTwoSignRep k) v₁ v₁ = 0 := by
  classical
  let C₂ := Multiplicative (ZMod 2)
  have : NeZero (Nat.card C₂ : k) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Fintype (TauCeti.SimpleClasses (FDRep k C₂)) := Fintype.ofFinite _
  let v₀ : TauCeti.SimpleClasses (FDRep k C₂) := mckayPrincipalVertex
  let v₁ := TauCeti.SimpleClasses.classOf (mckayZModTwoSignRep k)
  have hU : IsUndirectedMcKayGraph (mckayZModTwoSignRep k) := by
    rw [isUndirectedMcKayGraph_iff_character_inv_eq]; intro g; rw [show g⁻¹ = g by revert g; decide]
  have hv_ne : v₀ ≠ v₁ := fun h ↦ by
    have h' : mckayPrincipalVertex = TauCeti.SimpleClasses.classOf (mckayZModTwoSignRep k) := h
    rw [mckayPrincipalVertex_def, TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso] at h'
    obtain ⟨e⟩ := h'; have hc := congrFun (FDRep.char_iso e) (Multiplicative.ofAdd 1)
    have h1 : (𝟙_ (FDRep k C₂)).character (Multiplicative.ofAdd 1) = 1 := by
      change LinearMap.trace k (𝟙_ (FDRep k C₂)) ((𝟙_ (FDRep k C₂)).ρ _) = 1
      rw [FDRep.tensorUnit_ρ, LinearMap.trace_id]
      exact_mod_cast (Module.finrank_self k : Module.finrank k (𝟙_ (FDRep k C₂)) = 1)
    rw [h1, mckayZModTwoSignRep_def, FDRep.char_ofLinearCharacter,
      mckayZModTwoSignChar_ofAdd_one, Units.val_neg, Units.val_one] at hc; norm_num at hc
  have hdim : Module.finrank k (mckayZModTwoSignRep k) = 1 :=
    (mckayZModTwoSignRep_def k ▸ FDRep.finrank_ofLinearCharacter _)
  have hall : ∀ μ, μ = v₀ ∨ μ = v₁ := fun μ ↦ by
    by_contra! hnot; have hsum := FDRep.sum_finrank_sq_simpleClasses (k := k) (G := C₂)
    rw [show Nat.card C₂ = 2 by simp [C₂]] at hsum
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({v₀, v₁, μ} : Finset _))
      (fun _ _ _ ↦ Nat.zero_le _) (f := fun S ↦ Module.finrank k S.repr ^ 2)
    have hdim₀ : Module.finrank k v₀.repr = 1 := (FDRep.isoToLinearEquiv
      (TauCeti.SimpleClasses.classOfReprIso (𝟙_ (FDRep k C₂)))).finrank_eq.trans
      (Module.finrank_self k)
    have hdim₁ : Module.finrank k v₁.repr = 1 := (FDRep.isoToLinearEquiv
      (TauCeti.SimpleClasses.classOfReprIso (mckayZModTwoSignRep k))).finrank_eq.trans hdim
    have hμ_ge : 1 ≤ Module.finrank k μ.repr ^ 2 := Nat.one_le_pow 2 _ (finrank_simple_pos μ.repr)
    rw [Finset.sum_insert (by simp [hv_ne, Ne.symm hnot.1]),
      Finset.sum_insert (by simp [Ne.symm hnot.2]), Finset.sum_singleton, hdim₀, hdim₁] at hle
    omega
  have hm00 : mckayMultiplicity (mckayZModTwoSignRep k) v₀ v₀ = 0 := by
    rw [mckayMultiplicity_mckayPrincipalVertex, ite_eq_right hv_ne]
  have hm01 : mckayMultiplicity (mckayZModTwoSignRep k) v₀ v₁ = 1 := by
    rw [mckayMultiplicity_mckayPrincipalVertex, ite_eq_left rfl]
  have hm11 : mckayMultiplicity (mckayZModTwoSignRep k) v₁ v₁ = 0 := by
    have hrow :=
      (finrank_eq_one_iff_forall_sum_mckayMultiplicity (mckayZModTwoSignRep k)).mp hdim v₁
    have huniv : (Finset.univ : Finset (TauCeti.SimpleClasses (FDRep k C₂))) = {v₀, v₁} :=
      Finset.ext fun μ ↦ ⟨fun _ ↦ by rcases hall μ with rfl | rfl <;> simp,
        fun _ ↦ Finset.mem_univ _⟩
    rw [huniv, Finset.sum_insert (by simp [hv_ne]), Finset.sum_singleton,
      (hU v₁ v₀).trans hm01] at hrow; omega
  exact ⟨hv_ne, hall, hU, by rw [hU.mckayEdgeBound_eq, hm00], by rw [hU.mckayEdgeBound_eq, hm01],
    by rw [hU.mckayEdgeBound_eq, hU v₁ v₀, hm01], by rw [hU.mckayEdgeBound_eq, hm11]⟩
/-- The McKay graph of `mckayZModTwoSignRep k` is isomorphic to `PaperLib.Graph.hedgehog 1`. -/
theorem nonempty_mckayGraph_mckayZModTwoSignRep_iso_hedgehog_one :
    Nonempty ((mckayGraph (mckayZModTwoSignRep k)).Iso (PaperLib.Graph.hedgehog 1)) := by
  classical
  obtain ⟨hv_ne, hall, -, hb00, hb01, hb10, hb11⟩ := mckayZModTwoSignRep_data (k := k)
  let v₀ : TauCeti.SimpleClasses (FDRep k (Multiplicative (ZMod 2))) := mckayPrincipalVertex
  let v₁ := TauCeti.SimpleClasses.classOf (mckayZModTwoSignRep k)
  let toH (μ : TauCeti.SimpleClasses (FDRep k (Multiplicative (ZMod 2)))) : Option (Fin 1) :=
    if μ = v₀ then none else some 0
  let ofH : Option (Fin 1) → TauCeti.SimpleClasses (FDRep k (Multiplicative (ZMod 2)))
    | none => v₀ | some _ => v₁
  have hto0 : toH v₀ = none := ite_eq_left rfl
  have hto1 : toH v₁ = some 0 := ite_eq_right hv_ne.symm
  have hmem_e : ∀ p, p ∈ E(mckayGraph (mckayZModTwoSignRep k)) ↔ p = (s(v₀, v₁), 0) := by
    intro ⟨q, i⟩; rw [mem_edgeSet_mckayGraph_iff]
    refine ⟨?_, fun h ↦ by cases h; exact ⟨v₀, v₁, rfl, by rw [hb01]; exact Nat.zero_lt_one⟩⟩
    rintro ⟨a, b, rfl, hi⟩; rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
    · rw [hb00] at hi; omega
    · rw [hb01] at hi; rw [show i = 0 by omega]
    · rw [hb10] at hi; rw [show i = 0 by omega]; exact Prod.ext Sym2.eq_swap rfl
    · rw [hb11] at hi; omega
  have hmem_h : ∀ q, q ∈ E(PaperLib.Graph.hedgehog 1) ↔ q = s(none, some 0) := fun q ↦ by
    rw [PaperLib.Graph.hedgehog_def, Graph.edgeSet_ofSimpleGraph]
    induction q using Sym2.ind with | _ x y =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj]
    rcases x with _ | ix <;> rcases y with _ | iy <;> simp [Fin.eq_zero, Sym2.eq_swap]
  refine ⟨{
    vertexEquiv :=
      { toFun := fun μ ↦ ⟨toH μ.1, Set.mem_univ _⟩, invFun := fun x ↦ ⟨ofH x.1, Set.mem_univ _⟩
        left_inv := fun ⟨μ, _⟩ ↦ Subtype.ext (by
          rcases hall μ with rfl | rfl <;> [exact congrArg ofH hto0; exact congrArg ofH hto1])
        right_inv := fun ⟨x, _⟩ ↦ Subtype.ext (by
          rcases x with _ | i <;> [exact hto0; (rw [Fin.eq_zero i]; exact hto1)]) }
    edgeEquiv :=
      { toFun := fun _ ↦ ⟨s(none, some 0), (hmem_h _).mpr rfl⟩
        invFun := fun _ ↦ ⟨(s(v₀, v₁), 0), (hmem_e _).mpr rfl⟩
        left_inv := fun p ↦ Subtype.ext ((hmem_e p.1).mp p.2).symm
        right_inv := fun q ↦ Subtype.ext ((hmem_h q.1).mp q.2).symm }
    map_isLink_iff := fun p μ τ ↦ by
      have hlink_h : (PaperLib.Graph.hedgehog 1).IsLink s(none, some 0) (toH μ.1) (toH τ.1) ↔
          s(toH μ.1, toH τ.1) = s(none, some 0) := by
        simp [PaperLib.Graph.hedgehog_def, SimpleGraph.starGraph_adj, eq_comm]
      change (PaperLib.Graph.hedgehog 1).IsLink s(none, some 0) (toH μ.1) (toH τ.1) ↔ _
      rw [hlink_h, mckayGraph_isLink, (hmem_e p.1).mp p.2]
      change s(toH μ.1, toH τ.1) = s(none, some 0) ↔
        s(v₀, v₁) = s(μ.1, τ.1) ∧ 0 < mckayEdgeBound (mckayZModTwoSignRep k) μ.1 τ.1
      rcases hall μ.1 with hμ | hμ <;> rcases hall τ.1 with hτ | hτ <;> rw [hμ, hτ]
      · rw [hto0, hb00]; exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, h⟩ ↦ by omega⟩
      · rw [hto0, hto1, hb01]; exact ⟨fun _ ↦ ⟨rfl, Nat.zero_lt_one⟩, fun _ ↦ rfl⟩
      · rw [hto0, hto1, hb10]; exact ⟨fun _ ↦ ⟨Sym2.eq_swap, Nat.zero_lt_one⟩, fun _ ↦ Sym2.eq_swap⟩
      · rw [hto1, hb11]; exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, h⟩ ↦ by omega⟩ }⟩
/-- `mckayZModTwoSignRep k` has an undirected McKay tree (`IsUndirectedMcKayTree`). -/
theorem isUndirectedMcKayTree_mckayZModTwoSignRep :
    IsUndirectedMcKayTree (mckayZModTwoSignRep k) :=
  ⟨mckayZModTwoSignRep_data.2.2.1,
    (nonempty_mckayGraph_mckayZModTwoSignRep_iso_hedgehog_one (k := k)).some.isTree_iff.mpr
      (PaperLib.Graph.isTree_hedgehog 1)⟩
end ZModTwoWitness
section DihedralThreeWitness
private noncomputable def zetaThree : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
private lemma isPrimitiveRoot_zetaThree : IsPrimitiveRoot zetaThree 3 :=
  Complex.isPrimitiveRoot_exp 3 (by decide)
/-- Faithful linear character of `TauCeti.dihedralRotations 3` sending `r 1` to `exp(2πi/3)`. -/
noncomputable def dihedralThreeRotationChar : TauCeti.dihedralRotations 3 →* ℂˣ :=
  TauCeti.dihedralRotationChar (IsPrimitiveRoot.coe_units_iff.mp (by simpa using
    isPrimitiveRoot_zetaThree) : IsPrimitiveRoot (Units.mk0 zetaThree
      (isPrimitiveRoot_zetaThree.ne_zero (by decide))) 3).pow_eq_one
/-- The canonical `2`-dimensional irreducible reflection representation of `DihedralGroup 3`. -/
noncomputable def dihedralThreeReflRep : FDRep ℂ (DihedralGroup 3) :=
  TauCeti.indFDRep (FDRep.ofLinearCharacter dihedralThreeRotationChar)
/-- Explicit unfolding equation for `PaperLib.FDRep.dihedralThreeReflRep`. -/
theorem dihedralThreeReflRep_def : dihedralThreeReflRep =
    TauCeti.indFDRep (FDRep.ofLinearCharacter dihedralThreeRotationChar) := (rfl)
/-- `PaperLib.FDRep.dihedralThreeReflRep` is a simple object of `FDRep ℂ (DihedralGroup 3)`. -/
instance instSimpleDihedralThreeReflRep : Simple dihedralThreeReflRep := by
  rw [dihedralThreeReflRep_def, TauCeti.simple_indFDRep_ofLinearCharacter_dihedralRotations_iff]
  refine ⟨⟨DihedralGroup.r 1, TauCeti.r_mem_dihedralRotations 1⟩, fun hsq ↦ ?_⟩
  have h1 : (dihedralThreeRotationChar ⟨DihedralGroup.r 1,
      TauCeti.r_mem_dihedralRotations 1⟩ : ℂ) = zetaThree := by
    simp [dihedralThreeRotationChar, show (1 : ZMod 3).val = 1 by decide]
  exact isPrimitiveRoot_zetaThree.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    (by rw [← h1, ← Units.val_pow_eq_pow_val, hsq, Units.val_one] : zetaThree ^ 2 = 1)
/-- `PaperLib.FDRep.dihedralThreeReflRep` has dimension `2`. -/
@[simp] theorem finrank_dihedralThreeReflRep : Module.finrank ℂ dihedralThreeReflRep = 2 :=
  TauCeti.finrank_indFDRep_ofLinearCharacter_dihedralRotations dihedralThreeRotationChar
private lemma sum_dihedralThree {M : Type*} [AddCommMonoid M] (f : DihedralGroup 3 → M) :
    ∑ g : DihedralGroup 3, f g = f (DihedralGroup.r 0) + f (DihedralGroup.r 1) +
      f (DihedralGroup.r 2) + (f (DihedralGroup.sr 0) + f (DihedralGroup.sr 1) +
      f (DihedralGroup.sr 2)) := by
  rw [Fintype.sum_equiv (DihedralGroup.equivSum (n := 3)) f (fun s ↦ match s with
      | .inl i => f (DihedralGroup.r i) | .inr i => f (DihedralGroup.sr i))
    (by rintro (i | i) <;> rfl), Fintype.sum_sum_type]
  change (∑ a₁ : Fin 3, f (DihedralGroup.r a₁)) + (∑ a₂ : Fin 3, f (DihedralGroup.sr a₂)) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three]; rfl
private lemma character_dihedralThreeReflRep (g : DihedralGroup 3) :
    dihedralThreeReflRep.character g = match g with
      | DihedralGroup.r 0 => 2 | DihedralGroup.r 1 => -1 | DihedralGroup.r 2 => -1
      | DihedralGroup.sr _ => 0 := by
  have hz_sum : 1 + zetaThree + zetaThree ^ 2 = 0 := by
    simpa [Finset.sum_range_succ] using isPrimitiveRoot_zetaThree.geom_sum_eq_zero (by decide)
  have hcardN : IsUnit (Nat.card (TauCeti.dihedralRotations 3) : ℂ) := by
    rw [TauCeti.card_dihedralRotations]; norm_num
  have hc_r (i : ZMod 3) : (dihedralThreeRotationChar ⟨DihedralGroup.r i,
      TauCeti.r_mem_dihedralRotations i⟩ : ℂ) = zetaThree ^ i.val := by
    simp [dihedralThreeRotationChar]
  cases g with
  | sr i => simp [dihedralThreeReflRep_def, TauCeti.character_indFDRep_eq_zero_of_notMem,
      TauCeti.sr_notMem_dihedralRotations]
  | r i =>
    rw [dihedralThreeReflRep_def, TauCeti.character_ind hcardN, TauCeti.card_dihedralRotations,
      sum_dihedralThree]
    have hconj_r (j : ZMod 3) : (DihedralGroup.r j)⁻¹ * DihedralGroup.r i * DihedralGroup.r j =
        DihedralGroup.r i := by simp [add_comm, add_left_comm]
    have hconj_sr (j : ZMod 3) : (DihedralGroup.sr j)⁻¹ * DihedralGroup.r i * DihedralGroup.sr j =
        DihedralGroup.r (-i) := by simp [sub_eq_add_neg]
    simp only [hconj_r, hconj_sr, TauCeti.r_mem_dihedralRotations, ↓reduceDIte,
      FDRep.char_ofLinearCharacter, hc_r]
    rcases i with ⟨i, hi⟩; interval_cases i
    · change (3 : ℂ)⁻¹ * (zetaThree ^ (0 : ZMod 3).val + zetaThree ^ (0 : ZMod 3).val +
        zetaThree ^ (0 : ZMod 3).val + (zetaThree ^ (-0 : ZMod 3).val +
        zetaThree ^ (-0 : ZMod 3).val + zetaThree ^ (-0 : ZMod 3).val)) = 2
      rw [show (-0 : ZMod 3).val = 0 by decide, show (0 : ZMod 3).val = 0 by decide]; norm_num
    · change (3 : ℂ)⁻¹ * (zetaThree ^ (1 : ZMod 3).val + zetaThree ^ (1 : ZMod 3).val +
        zetaThree ^ (1 : ZMod 3).val + (zetaThree ^ (-1 : ZMod 3).val +
        zetaThree ^ (-1 : ZMod 3).val + zetaThree ^ (-1 : ZMod 3).val)) = -1
      rw [show (1 : ZMod 3).val = 1 by decide, show (-1 : ZMod 3).val = 2 by decide, pow_one]
      linear_combination hz_sum
    · change (3 : ℂ)⁻¹ * (zetaThree ^ (2 : ZMod 3).val + zetaThree ^ (2 : ZMod 3).val +
        zetaThree ^ (2 : ZMod 3).val + (zetaThree ^ (-2 : ZMod 3).val +
        zetaThree ^ (-2 : ZMod 3).val + zetaThree ^ (-2 : ZMod 3).val)) = -1
      rw [show (-2 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide, pow_one]
      linear_combination hz_sum
/-- `PaperLib.FDRep.dihedralThreeReflRep` has an undirected McKay graph. -/
theorem isUndirectedMcKayGraph_dihedralThreeReflRep :
    IsUndirectedMcKayGraph dihedralThreeReflRep := by
  rw [isUndirectedMcKayGraph_iff_character_inv_eq]; intro g; rcases g with i | i
  · rw [DihedralGroup.inv_r, character_dihedralThreeReflRep, character_dihedralThreeReflRep]
    fin_cases i <;> rfl
  · rw [DihedralGroup.inv_sr]
/-- On `dihedralThreeReflRep`, the self-multiplicity at its own simple class equals `1`. -/
theorem mckayMultiplicity_dihedralThreeReflRep_self : mckayMultiplicity dihedralThreeReflRep
    (TauCeti.SimpleClasses.classOf dihedralThreeReflRep)
    (TauCeti.SimpleClasses.classOf dihedralThreeReflRep) = 1 := by
  let V := dihedralThreeReflRep
  rw [mckayMultiplicity_def, (CategoryTheory.Linear.homCongr ℂ
    (whiskerRightIso (TauCeti.SimpleClasses.classOfReprIso V) V)
    (TauCeti.SimpleClasses.classOfReprIso V)).finrank_eq]
  let _ : Invertible (Nat.card (DihedralGroup 3) : ℂ) :=
    invertibleOfNonzero (by rw [DihedralGroup.nat_card]; norm_num)
  have hs := FDRep.scalar_product_char_eq_finrank_equivariant (V ⊗ V) V
  rw [DihedralGroup.nat_card, sum_dihedralThree] at hs
  simp only [FDRep.char_tensor, Pi.mul_apply, DihedralGroup.inv_r, DihedralGroup.inv_sr, V,
    show (-0 : ZMod 3) = 0 by decide, show (-1 : ZMod 3) = 2 by decide,
    show (-2 : ZMod 3) = 1 by decide, character_dihedralThreeReflRep] at hs
  exact Nat.cast_injective (by push_cast; linear_combination -hs + (by norm_num : (6 : ℂ)⁻¹ *
    (2 * (2 * 2) + -1 * (-1 * -1) + -1 * (-1 * -1) +
      (0 * (0 * 0) + 0 * (0 * 0) + 0 * (0 * 0))) = 1) :
    (Module.finrank ℂ (V ⊗ V ⟶ V) : ℂ) = (1 : ℕ))
/-- The McKay graph of `PaperLib.FDRep.dihedralThreeReflRep` is not loopless. -/
theorem not_loopless_mckayGraph_dihedralThreeReflRep :
    ¬ (mckayGraph dihedralThreeReflRep).Loopless := by
  rw [loopless_mckayGraph_iff]; push Not; exact ⟨TauCeti.SimpleClasses.classOf dihedralThreeReflRep,
    by rw [mckayMultiplicity_dihedralThreeReflRep_self]; exact one_ne_zero⟩
/-- The McKay graph of `PaperLib.FDRep.dihedralThreeReflRep` is not an undirected McKay tree. -/
theorem not_isUndirectedMcKayTree_dihedralThreeReflRep :
    ¬ IsUndirectedMcKayTree dihedralThreeReflRep := fun h ↦
  not_loopless_mckayGraph_dihedralThreeReflRep h.isTree.loopless
end DihedralThreeWitness
end PaperLib.FDRep
