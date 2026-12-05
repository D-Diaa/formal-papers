module

public import PaperLib.Order.Lattice.InvolutiveResiduatedLattice.FLeChain
public import PaperLib.Order.Lattice.InvolutiveResiduatedLattice.Bunch
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Order.Hom.Basic

/-!
# Representation Theorem for Odd and Even Involutive $\mathbf{FL}_e$-Chains via Bunches

This module establishes the representation correspondence between odd and even involutive
commutative residuated chains ($\mathbf{FL}_e$-chains) and bunches of linearly ordered abelian
layer groups under standard Lean axioms:

1. **$\mathbf{FL}_e$-chain structure on $\mathbf{X}_{\mathcal{G}}$**:
   `ReconstructedChain.instFLeAlgebra`, `ReconstructedChain.fleRneg_eq`, and
   `ReconstructedChain.instIsOddOrEvenFLeChain`.
2. **Extracting a bunch from an $\mathbf{FL}_e$-chain**:
   `FLeAlgebra.isDiscretelyOrdered_layerGroup`, `FLeAlgebra.lowerNeighbor_one_layerGroup`, and
   `bunchOfFLeChain`.
3. **Morphisms and isomorphisms**: `FLeHom`, `FLeIso`, and `LayerGroupBunchIso`.
4. **Round-trip representation isomorphisms**: `bunchOfReconstructedIso` and
   `reconstructedOfBunchIso`.
5. **Stored-copy bunch variant**: `StoredLayerGroupBunch`, `StoredLayerGroupBunch.Fiber`, and
   `StoredLayerGroupBunch.equivReconstructed`.

## Main declarations

- `ResiduatedLattice.ReconstructedChain.instFLeAlgebra`,
  `ResiduatedLattice.ReconstructedChain.fleRneg_eq`,
  `ResiduatedLattice.ReconstructedChain.isOddFLe_of_isKappaO`,
  `ResiduatedLattice.ReconstructedChain.isEvenFLe_of_isKappaJ`,
  `ResiduatedLattice.ReconstructedChain.isEvenFLe_of_isKappaI`,
  `ResiduatedLattice.ReconstructedChain.instIsOddOrEvenFLeChain`.
- `ResiduatedLattice.FLeAlgebra.isDiscretelyOrdered_layerGroup`,
  `ResiduatedLattice.FLeAlgebra.lowerNeighbor_one_layerGroup`,
  `ResiduatedLattice.bunchOfFLeChain`.
- `ResiduatedLattice.FLeHom`, `ResiduatedLattice.FLeIso`, `ResiduatedLattice.LayerGroupBunchIso`.
- `ResiduatedLattice.BunchFiber.mul_grp_of_not_isKappaI`,
  `ResiduatedLattice.BunchFiber.mul_eq_grp_of_notMem`,
  `ResiduatedLattice.BunchFiber.mul_eq_grp_of_inH`,
  `ResiduatedLattice.BunchFiber.mul_eq_dot_of_not_inH`.
- `ResiduatedLattice.reconstructedSkeletonIso`, `ResiduatedLattice.reconstructedGroupIso`,
  `ResiduatedLattice.bunchOfReconstructedIso`, `ResiduatedLattice.reconstructedOfBunchIso`.
- `ResiduatedLattice.StoredLayerGroupBunch`, `ResiduatedLattice.StoredLayerGroupBunch.Fiber`,
  `ResiduatedLattice.StoredLayerGroupBunch.equivReconstructed`.
-/

public section

namespace PaperLib

universe u v u₁ v₁ u₂ v₂

namespace ResiduatedLattice

open _root_.PaperLib.Order

/-! ### Section 1: `FLeAlgebra` and `IsOddOrEvenFLeChain` on `ReconstructedChain G` -/

namespace ReconstructedChain

variable {G : LayerGroupBunch.{u, v}}

/-- Canonical `FLeAlgebra` instance on `ReconstructedChain G` extending
`ReconstructedChain.instCommResiduatedLattice` with `falsum := ReconstructedChain.falsum`. -/
noncomputable instance instFLeAlgebra (G : LayerGroupBunch.{u, v}) :
    FLeAlgebra (ReconstructedChain G) where
  __ := instCommResiduatedLattice
  falsum := falsum

/-- Residual negation `FLeAlgebra.rneg` on `ReconstructedChain G` coincides with
`ReconstructedChain.rneg`. -/
@[simp, grind =] lemma fleRneg_eq (x : ReconstructedChain G) :
    FLeAlgebra.rneg x = ReconstructedChain.rneg x := by
  rw [FLeAlgebra.rneg_def]
  change ReconstructedChain.rneg (x * ReconstructedChain.rneg (ReconstructedChain.rneg 1)) =
    ReconstructedChain.rneg x
  rw [ReconstructedChain.rneg_rneg, ReconstructedChain.mul_one]

/-- When `⊥ ∈ κ_o`, `ReconstructedChain G` is an odd involutive $\mathbf{FL}_e$-algebra. -/
theorem isOddFLe_of_isKappaO (ho : G.isKappaO ⊥) : IsOddFLe (ReconstructedChain G) :=
  (isOddFLe_iff _).mpr (falsum_eq_one_of_isKappaO ho)

/-- When `⊥ ∈ κ_J`, `ReconstructedChain G` is an even involutive $\mathbf{FL}_e$-algebra. -/
theorem isEvenFLe_of_isKappaJ (hj : G.isKappaJ ⊥) : IsEvenFLe (ReconstructedChain G) :=
  (isEvenFLe_iff _).mpr (lt_one_iff_le_falsum_of_isKappaJ hj)

/-- When `⊥ ∈ κ_I`, `ReconstructedChain G` is an even involutive $\mathbf{FL}_e$-algebra. -/
theorem isEvenFLe_of_isKappaI (hi : G.isKappaI ⊥) : IsEvenFLe (ReconstructedChain G) :=
  (isEvenFLe_iff _).mpr (lt_one_iff_le_falsum_of_isKappaI hi)

/-- `ReconstructedChain G` is an odd or even involutive $\mathbf{FL}_e$-chain. -/
noncomputable instance instIsOddOrEvenFLeChain (G : LayerGroupBunch.{u, v}) :
    IsOddOrEvenFLeChain (ReconstructedChain G) where
  rneg_rneg x := by rw [fleRneg_eq, fleRneg_eq, ReconstructedChain.rneg_rneg]
  le_total := le_total
  odd_or_even := by
    rcases G.partition_cover ⊥ with ho | hj | hi
    · exact Or.inl (isOddFLe_of_isKappaO ho)
    · exact Or.inr (isEvenFLe_of_isKappaJ hj)
    · exact Or.inr (isEvenFLe_of_isKappaI hi)

end ReconstructedChain

/-! ### Section 2: Extracting a Bunch of Layer Groups from an Odd or Even $\mathbf{FL}_e$-Chain -/

namespace FLeAlgebra

variable {L : Type*} [FLeAlgebra L] [IsOddOrEvenFLeChain L]

/-- For $u \in \kappa_J$, the layer group `FLeAlgebra.LayerGroup L u` is discretely ordered. -/
theorem isDiscretelyOrdered_layerGroup {u : Skeleton L} (hu : isKappaJ u) :
    IsDiscretelyOrdered (LayerGroup L u) where
  discrete x := by
    have hlo : x * rnegLayer u hu ⋖ x := mul_rnegLayer_covBy hu x
    have hhi : x ⋖ x * (rnegLayer u hu)⁻¹ := by
      simpa only [inv_mul_cancel_right] using mul_rnegLayer_covBy hu (x * (rnegLayer u hu)⁻¹)
    rw [lowerNeighbor_eq_of_covBy hlo, upperNeighbor_eq_of_covBy hhi]
    exact ⟨hlo.lt, hhi.lt⟩

/-- For $u \in \kappa_J$, the lower cover neighbor of `1` in `LayerGroup L u` is
`FLeAlgebra.rnegLayer u hu`. -/
theorem lowerNeighbor_one_layerGroup {u : Skeleton L} (hu : isKappaJ u) :
    lowerNeighbor (1 : LayerGroup L u) = rnegLayer u hu :=
  lowerNeighbor_eq_of_covBy (rnegLayer_covBy_one hu)

end FLeAlgebra

/-- The bunch of layer groups `bunchOfFLeChain L` extracted from an odd or even involutive
$\mathbf{FL}_e$-chain `L`. -/
@[expose] noncomputable def bunchOfFLeChain (L : Type u) [FLeAlgebra L]
    [IsOddOrEvenFLeChain L] : LayerGroupBunch.{u, u} where
  Skeleton := FLeAlgebra.Skeleton L
  Group := FLeAlgebra.LayerGroup L
  transition := FLeAlgebra.layerTransition
  transition_self := FLeAlgebra.layerTransition_self
  transition_comp _ _ _ hrs hst := (FLeAlgebra.layerTransition_comp hrs hst).symm
  kappaO := {u | FLeAlgebra.isKappaO u}
  kappaJ := {u | FLeAlgebra.isKappaJ u}
  kappaI := {u | FLeAlgebra.isKappaI u}
  partition_cover := FLeAlgebra.kappaO_or_kappaJ_or_kappaI
  disjoint_OJ _ h := FLeAlgebra.isKappaO_not_isKappaJ h.1 h.2
  disjoint_OI _ h := FLeAlgebra.isKappaO_not_isKappaI h.1 h.2
  disjoint_JI _ h := FLeAlgebra.isKappaJ_not_isKappaI h.1 h.2
  subgroup := FLeAlgebra.layerSubgroup
  kappaO_subset_bot _ hu := FLeAlgebra.Skeleton.ext hu.1
  transition_mem_subgroup _ _ hst ht x := FLeAlgebra.layerTransition_mem_layerSubgroup hst ht x
  kappaJ_discrete _ hu := FLeAlgebra.isDiscretelyOrdered_layerGroup hu
  transition_lowerNeighbor_one _ _ hst hs := by
    rw [FLeAlgebra.lowerNeighbor_one_layerGroup hs, FLeAlgebra.layerTransition_rnegLayer hst hs]

namespace bunchOfFLeChain

variable {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]

lemma skeleton_eq : (bunchOfFLeChain L).Skeleton = FLeAlgebra.Skeleton L := rfl

lemma group_eq (u : FLeAlgebra.Skeleton L) :
    (bunchOfFLeChain L).Group u = FLeAlgebra.LayerGroup L u := rfl

lemma transition_eq (u v : FLeAlgebra.Skeleton L) (huv : u ≤ v) :
    (bunchOfFLeChain L).transition u v huv = FLeAlgebra.layerTransition u v huv := rfl

@[simp] lemma transition_apply (u v : FLeAlgebra.Skeleton L) (huv : u ≤ v)
    (x : FLeAlgebra.LayerGroup L u) :
    (bunchOfFLeChain L).transition u v huv x = FLeAlgebra.layerTransition u v huv x := rfl

@[simp] lemma isKappaO_iff (u : FLeAlgebra.Skeleton L) :
    (bunchOfFLeChain L).isKappaO u ↔ FLeAlgebra.isKappaO u := Iff.rfl

@[simp] lemma isKappaJ_iff (u : FLeAlgebra.Skeleton L) :
    (bunchOfFLeChain L).isKappaJ u ↔ FLeAlgebra.isKappaJ u := Iff.rfl

@[simp] lemma isKappaI_iff (u : FLeAlgebra.Skeleton L) :
    (bunchOfFLeChain L).isKappaI u ↔ FLeAlgebra.isKappaI u := Iff.rfl

lemma subgroup_eq (u : FLeAlgebra.Skeleton L) (hu : FLeAlgebra.isKappaI u) :
    (bunchOfFLeChain L).subgroup u hu = FLeAlgebra.layerSubgroup u hu := rfl

@[simp] lemma mem_subgroup (u : FLeAlgebra.Skeleton L) (hu : FLeAlgebra.isKappaI u)
    (x : FLeAlgebra.LayerGroup L u) :
    x ∈ (bunchOfFLeChain L).subgroup u hu ↔ FLeAlgebra.inLayerH u x.1 := Iff.rfl

end bunchOfFLeChain

/-! ### Section 3: Morphisms and Isomorphisms of $\mathbf{FL}_e$-Algebras and Bunches -/

/-- A homomorphism of $\mathbf{FL}_e$-algebras preserving order, multiplication, residual
implication, monoidal unit `1`, and `falsum`. -/
structure FLeHom (L₁ : Type*) (L₂ : Type*) [FLeAlgebra L₁] [FLeAlgebra L₂] where
  /-- Underlying function of an $\mathbf{FL}_e$-algebra homomorphism. -/
  toFun : L₁ → L₂
  /-- Order preservation. -/
  map_le' : ∀ {a b : L₁}, a ≤ b → toFun a ≤ toFun b
  /-- Multiplication preservation. -/
  map_mul' : ∀ a b : L₁, toFun (a * b) = toFun a * toFun b
  /-- Residual implication preservation. -/
  map_himp' : ∀ a b : L₁, toFun (a ⇨ b) = toFun a ⇨ toFun b
  /-- Unit preservation. -/
  map_one' : toFun 1 = 1
  /-- Falsum preservation. -/
  map_falsum' : toFun FLeAlgebra.falsum = FLeAlgebra.falsum

namespace FLeHom
section
variable {L₁ : Type*} {L₂ : Type*} {L₃ : Type*} [FLeAlgebra L₁] [FLeAlgebra L₂] [FLeAlgebra L₃]

instance instFunLike : FunLike (FLeHom L₁ L₂) L₁ L₂ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for $\mathbf{FL}_e$-algebra homomorphisms. -/
@[ext] lemma ext {f g : FLeHom L₁ L₂} (h : ∀ x : L₁, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp] lemma map_mul (f : FLeHom L₁ L₂) (a b : L₁) : f (a * b) = f a * f b := f.map_mul' a b

@[simp] lemma map_himp (f : FLeHom L₁ L₂) (a b : L₁) : f (a ⇨ b) = f a ⇨ f b := f.map_himp' a b

@[simp] lemma map_one (f : FLeHom L₁ L₂) : f 1 = 1 := f.map_one'

@[simp] lemma map_falsum (f : FLeHom L₁ L₂) :
    f FLeAlgebra.falsum = FLeAlgebra.falsum := f.map_falsum'

/-- Identity homomorphism on an $\mathbf{FL}_e$-algebra. -/
@[expose] def id (L : Type*) [FLeAlgebra L] : FLeHom L L where
  toFun x := x; map_le' h := h
  map_mul' _ _ := rfl; map_himp' _ _ := rfl; map_one' := rfl; map_falsum' := rfl

/-- Composition of $\mathbf{FL}_e$-algebra homomorphisms. -/
@[expose] def comp (g : FLeHom L₂ L₃) (f : FLeHom L₁ L₂) : FLeHom L₁ L₃ where
  toFun x := g (f x); map_le' h := g.map_le' (f.map_le' h)
  map_mul' a b := by rw [f.map_mul, g.map_mul]
  map_himp' a b := by rw [f.map_himp, g.map_himp]
  map_one' := by rw [f.map_one, g.map_one]
  map_falsum' := by rw [f.map_falsum, g.map_falsum]

@[simp] lemma id_apply (L : Type*) [FLeAlgebra L] (x : L) : FLeHom.id L x = x := rfl

@[simp] lemma comp_apply (g : FLeHom L₂ L₃) (f : FLeHom L₁ L₂) (x : L₁) :
    g.comp f x = g (f x) := rfl

/-- Every $\mathbf{FL}_e$-algebra homomorphism is monotone. -/
lemma monotone (f : FLeHom L₁ L₂) : Monotone f := fun _ _ h ↦ f.map_le' h

/-- Underlying order homomorphism of an `FLeHom`. -/
@[expose] def toOrderHom (f : FLeHom L₁ L₂) : L₁ →o L₂ := ⟨f, f.monotone⟩

/-- Underlying monoid homomorphism of an `FLeHom`. -/
@[expose] def toMonoidHom (f : FLeHom L₁ L₂) : L₁ →* L₂ := ⟨⟨f, f.map_one⟩, f.map_mul⟩

/-- Every $\mathbf{FL}_e$-algebra homomorphism preserves residual negation `FLeAlgebra.rneg`. -/
@[simp] lemma map_rneg (f : FLeHom L₁ L₂) (a : L₁) :
    f (FLeAlgebra.rneg a) = FLeAlgebra.rneg (f a) := by
  rw [FLeAlgebra.rneg_def, f.map_himp, f.map_falsum, ← FLeAlgebra.rneg_def]

/-- On a totally ordered $\mathbf{FL}_e$-algebra, an `FLeHom` preserves binary meets. -/
@[simp] lemma map_inf [Std.Total (α := L₁) (· ≤ ·)] (f : FLeHom L₁ L₂) (a b : L₁) :
    f (a ⊓ b) = f a ⊓ f b := by
  rcases total_of (· ≤ ·) a b with hab | hba
  · rw [inf_eq_left.mpr hab, inf_eq_left.mpr (f.monotone hab)]
  · rw [inf_eq_right.mpr hba, inf_eq_right.mpr (f.monotone hba)]

/-- On a totally ordered $\mathbf{FL}_e$-algebra, an `FLeHom` preserves binary joins. -/
@[simp] lemma map_sup [Std.Total (α := L₁) (· ≤ ·)] (f : FLeHom L₁ L₂) (a b : L₁) :
    f (a ⊔ b) = f a ⊔ f b := by
  rcases total_of (· ≤ ·) a b with hab | hba
  · rw [sup_eq_right.mpr hab, sup_eq_right.mpr (f.monotone hab)]
  · rw [sup_eq_left.mpr hba, sup_eq_left.mpr (f.monotone hba)]

end
end FLeHom

/-- An isomorphism of $\mathbf{FL}_e$-algebras: a bijection preserving and reflecting order and
preserving multiplication, residual implication, monoidal unit `1`, and `falsum`. -/
structure FLeIso (L₁ : Type*) (L₂ : Type*) [FLeAlgebra L₁] [FLeAlgebra L₂] where
  /-- Underlying equivalence of an $\mathbf{FL}_e$-algebra isomorphism. -/
  toEquiv : L₁ ≃ L₂
  /-- Order equivalence law. -/
  map_le_map_iff' : ∀ {a b : L₁}, toEquiv a ≤ toEquiv b ↔ a ≤ b
  /-- Multiplication preservation. -/
  map_mul' : ∀ a b : L₁, toEquiv (a * b) = toEquiv a * toEquiv b
  /-- Residual implication preservation. -/
  map_himp' : ∀ a b : L₁, toEquiv (a ⇨ b) = toEquiv a ⇨ toEquiv b
  /-- Unit preservation. -/
  map_one' : toEquiv 1 = 1
  /-- Falsum preservation. -/
  map_falsum' : toEquiv FLeAlgebra.falsum = FLeAlgebra.falsum

namespace FLeIso
section
variable {L₁ : Type*} {L₂ : Type*} {L₃ : Type*} [FLeAlgebra L₁] [FLeAlgebra L₂] [FLeAlgebra L₃]

instance instEquivLike : EquivLike (FLeIso L₁ L₂) L₁ L₂ where
  coe f := f.toEquiv; inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv; right_inv f := f.toEquiv.right_inv
  coe_injective' f g h₁ _ := by cases f; cases g; congr; exact Equiv.ext (congrFun h₁)

/-- Extensionality for $\mathbf{FL}_e$-algebra isomorphisms. -/
@[ext] lemma ext {f g : FLeIso L₁ L₂} (h : ∀ x : L₁, f x = g x) : f = g := DFunLike.ext f g h

/-- Forgetful map from `FLeIso` to `FLeHom`. -/
@[expose] def toFLeHom (f : FLeIso L₁ L₂) : FLeHom L₁ L₂ where
  toFun := f; map_le' h := f.map_le_map_iff'.mpr h
  map_mul' := f.map_mul'; map_himp' := f.map_himp'; map_one' := f.map_one'
  map_falsum' := f.map_falsum'

/-- Identity isomorphism on an $\mathbf{FL}_e$-algebra. -/
@[expose] def refl (L : Type*) [FLeAlgebra L] : FLeIso L L where
  toEquiv := Equiv.refl L; map_le_map_iff' := Iff.rfl
  map_mul' _ _ := rfl; map_himp' _ _ := rfl; map_one' := rfl; map_falsum' := rfl

/-- Inverse isomorphism of an $\mathbf{FL}_e$-algebra isomorphism. -/
@[expose] def symm (f : FLeIso L₁ L₂) : FLeIso L₂ L₁ where
  toEquiv := f.toEquiv.symm
  map_le_map_iff' {a b} := by
    rw [← f.map_le_map_iff', f.toEquiv.apply_symm_apply, f.toEquiv.apply_symm_apply]
  map_mul' a b := f.toEquiv.injective (by
    rw [f.toEquiv.apply_symm_apply, f.map_mul', f.toEquiv.apply_symm_apply,
      f.toEquiv.apply_symm_apply])
  map_himp' a b := f.toEquiv.injective (by
    rw [f.toEquiv.apply_symm_apply, f.map_himp', f.toEquiv.apply_symm_apply,
      f.toEquiv.apply_symm_apply])
  map_one' := f.toEquiv.injective (by rw [f.toEquiv.apply_symm_apply, f.map_one'])
  map_falsum' := f.toEquiv.injective (by rw [f.toEquiv.apply_symm_apply, f.map_falsum'])

/-- Composition of $\mathbf{FL}_e$-algebra isomorphisms. -/
@[expose] def trans (f : FLeIso L₁ L₂) (g : FLeIso L₂ L₃) : FLeIso L₁ L₃ where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_le_map_iff' := (g.map_le_map_iff').trans f.map_le_map_iff'
  map_mul' a b := by simp [f.map_mul', g.map_mul']
  map_himp' a b := by simp [f.map_himp', g.map_himp']
  map_one' := by simp [f.map_one', g.map_one']
  map_falsum' := by simp [f.map_falsum', g.map_falsum']

/-- Any bijective `FLeHom` out of a totally ordered $\mathbf{FL}_e$-algebra is an `FLeIso`. -/
@[expose] noncomputable def ofBijective [Std.Total (α := L₁) (· ≤ ·)]
    (f : FLeHom L₁ L₂) (hf : Function.Bijective f) : FLeIso L₁ L₂ where
  toEquiv := Equiv.ofBijective f hf
  map_le_map_iff' {a b} := by
    let _ := FLeAlgebra.toLinearOrder (L := L₁)
    change f a ≤ f b ↔ a ≤ b
    exact (f.monotone.strictMono_of_injective hf.1).le_iff_le
  map_mul' := f.map_mul; map_himp' := f.map_himp; map_one' := f.map_one; map_falsum' := f.map_falsum

@[simp] lemma refl_apply (L : Type*) [FLeAlgebra L] (x : L) : FLeIso.refl L x = x := rfl

@[simp] lemma toFLeHom_apply (f : FLeIso L₁ L₂) (x : L₁) : f.toFLeHom x = f x := rfl

@[simp] lemma apply_symm_apply (f : FLeIso L₁ L₂) (y : L₂) : f (f.symm y) = y :=
  f.toEquiv.apply_symm_apply y

@[simp] lemma symm_apply_apply (f : FLeIso L₁ L₂) (x : L₁) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

@[simp] lemma trans_apply (f : FLeIso L₁ L₂) (g : FLeIso L₂ L₃) (x : L₁) :
    (f.trans g) x = g (f x) := rfl

@[simp] lemma ofBijective_apply [Std.Total (α := L₁) (· ≤ ·)]
    (f : FLeHom L₁ L₂) (hf : Function.Bijective f) (x : L₁) :
    ofBijective f hf x = f x := rfl

@[simp] lemma map_le_map_iff (f : FLeIso L₁ L₂) {a b : L₁} : f a ≤ f b ↔ a ≤ b := f.map_le_map_iff'

@[simp] lemma map_lt_map_iff (f : FLeIso L₁ L₂) {a b : L₁} : f a < f b ↔ a < b :=
  lt_iff_lt_of_le_iff_le' f.map_le_map_iff f.map_le_map_iff

@[simp] lemma map_mul (f : FLeIso L₁ L₂) (a b : L₁) : f (a * b) = f a * f b := f.map_mul' a b

@[simp] lemma map_himp (f : FLeIso L₁ L₂) (a b : L₁) : f (a ⇨ b) = f a ⇨ f b := f.map_himp' a b

@[simp] lemma map_one (f : FLeIso L₁ L₂) : f 1 = 1 := f.map_one'

@[simp] lemma map_falsum (f : FLeIso L₁ L₂) :
    f FLeAlgebra.falsum = FLeAlgebra.falsum := f.map_falsum'

@[simp] lemma map_rneg (f : FLeIso L₁ L₂) (a : L₁) :
    f (FLeAlgebra.rneg a) = FLeAlgebra.rneg (f a) := f.toFLeHom.map_rneg a

@[simp] lemma map_inf [Std.Total (α := L₁) (· ≤ ·)] (f : FLeIso L₁ L₂) (a b : L₁) :
    f (a ⊓ b) = f a ⊓ f b := f.toFLeHom.map_inf a b

@[simp] lemma map_sup [Std.Total (α := L₁) (· ≤ ·)] (f : FLeIso L₁ L₂) (a b : L₁) :
    f (a ⊔ b) = f a ⊔ f b := f.toFLeHom.map_sup a b
end
end FLeIso

/-- An isomorphism of bunches of layer groups `G₁` and `G₂`, consisting of an order isomorphism
of skeletons, fiberwise ordered group isomorphisms preserving the $(\kappa_o, \kappa_J, \kappa_I)$
partition and distinguished subgroups $H_u$, and naturality with respect to transitions. -/
structure LayerGroupBunchIso
    (G₁ : LayerGroupBunch.{u₁, v₁}) (G₂ : LayerGroupBunch.{u₂, v₂}) where
  /-- Order isomorphism between skeletons. -/
  skeletonIso : G₁.Skeleton ≃o G₂.Skeleton
  /-- Fiberwise ordered group isomorphisms. -/
  groupIso : ∀ u : G₁.Skeleton, G₁.Group u ≃*o G₂.Group (skeletonIso u)
  /-- Preservation of $\kappa_o$. -/
  map_isKappaO : ∀ u, G₁.isKappaO u ↔ G₂.isKappaO (skeletonIso u)
  /-- Preservation of $\kappa_J$. -/
  map_isKappaJ : ∀ u, G₁.isKappaJ u ↔ G₂.isKappaJ (skeletonIso u)
  /-- Preservation of $\kappa_I$. -/
  map_isKappaI : ∀ u, G₁.isKappaI u ↔ G₂.isKappaI (skeletonIso u)
  /-- Preservation of distinguished subgroups $H_u$ for $u \in \kappa_I$. -/
  map_subgroup : ∀ u (hu : G₁.isKappaI u) x,
    x ∈ G₁.subgroup u hu ↔ groupIso u x ∈ G₂.subgroup (skeletonIso u) ((map_isKappaI u).mp hu)
  /-- Compatibility with transition maps. -/
  comm_transition : ∀ u v (huv : u ≤ v) x,
    groupIso v (G₁.transition u v huv x) =
      G₂.transition (skeletonIso u) (skeletonIso v) (skeletonIso.monotone huv) (groupIso u x)

namespace LayerGroupBunchIso
section
variable {G₁ : LayerGroupBunch.{u₁, v₁}} {G₂ : LayerGroupBunch.{u₂, v₂}}
  {G₃ : LayerGroupBunch.{u, v}}

/-- Extensionality for `LayerGroupBunchIso`. -/
@[ext] theorem ext {φ ψ : LayerGroupBunchIso G₁ G₂}
    (hskel : φ.skeletonIso = ψ.skeletonIso)
    (hgrp : ∀ u, φ.groupIso u ≍ ψ.groupIso u) : φ = ψ := by
  rcases φ with ⟨s₁, g₁, ho₁, hj₁, hi₁, hs₁, hc₁⟩
  rcases ψ with ⟨s₂, g₂, ho₂, hj₂, hi₂, hs₂, hc₂⟩
  dsimp only at hskel hgrp; subst hskel
  have hg : g₁ = g₂ := funext fun u ↦ eq_of_heq (hgrp u)
  subst hg; rfl

/-- Forgetful map from `LayerGroupBunchIso` to `DirectedGroupFamilyHom`. -/
@[expose] def toDirectedGroupFamilyHom (φ : LayerGroupBunchIso G₁ G₂) :
    DirectedGroupFamilyHom G₁.toDirectedGroupFamily G₂.toDirectedGroupFamily where
  skeletonEmb := φ.skeletonIso.toOrderEmbedding
  groupHom u := (φ.groupIso u : G₁.Group u →*o G₂.Group (φ.skeletonIso u))
  comm_transition := φ.comm_transition

/-- Identity isomorphism on a `LayerGroupBunch`. -/
@[expose] def refl (G : LayerGroupBunch.{u, v}) : LayerGroupBunchIso G G where
  skeletonIso := OrderIso.refl G.Skeleton; groupIso u := OrderMonoidIso.refl (G.Group u)
  map_isKappaO _ := Iff.rfl; map_isKappaJ _ := Iff.rfl; map_isKappaI _ := Iff.rfl
  map_subgroup _ _ _ := Iff.rfl; comm_transition _ _ _ _ := rfl

/-- Transport `G.Group s` to `G.Group t` along `s = t` as an `OrderMonoidIso`. -/
@[expose] def groupCast (G : LayerGroupBunch.{u, v}) {s t : G.Skeleton} (h : s = t) :
    G.Group s ≃*o G.Group t where
  toEquiv := Equiv.cast (congrArg G.Group h)
  map_mul' := by subst h; intro _ _; rfl
  map_le_map_iff' := by subst h; intro _ _; rfl

lemma groupCast_mem_subgroup (G : LayerGroupBunch.{u, v}) {s t : G.Skeleton} (h : s = t)
    (hs : G.isKappaI s) (ht : G.isKappaI t) (x : G.Group s) :
    groupCast G h x ∈ G.subgroup t ht ↔ x ∈ G.subgroup s hs := by
  subst h; rfl

private lemma groupCast_transition (G : LayerGroupBunch.{u, v}) {s₁ s₂ t₁ t₂ : G.Skeleton}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (h₁ : s₁ ≤ t₁) (h₂ : s₂ ≤ t₂) (x : G.Group s₁) :
    groupCast G ht (G.transition s₁ t₁ h₁ x) = G.transition s₂ t₂ h₂ (groupCast G hs x) := by
  subst hs; subst ht; rfl

lemma comm_transition_symm_aux (φ : LayerGroupBunchIso G₁ G₂)
    {u₂ v₂ : G₂.Skeleton} (huv : u₂ ≤ v₂) (y : G₂.Group u₂) :
    (φ.groupIso (φ.skeletonIso.symm v₂)).symm
        (groupCast G₂ (φ.skeletonIso.apply_symm_apply v₂).symm (G₂.transition u₂ v₂ huv y)) =
      G₁.transition (φ.skeletonIso.symm u₂) (φ.skeletonIso.symm v₂)
        (φ.skeletonIso.symm.monotone huv)
        ((φ.groupIso (φ.skeletonIso.symm u₂)).symm
          (groupCast G₂ (φ.skeletonIso.apply_symm_apply u₂).symm y)) := by
  have hu : u₂ = φ.skeletonIso (φ.skeletonIso.symm u₂) :=
    (φ.skeletonIso.apply_symm_apply u₂).symm
  have hv : v₂ = φ.skeletonIso (φ.skeletonIso.symm v₂) :=
    (φ.skeletonIso.apply_symm_apply v₂).symm
  apply (φ.groupIso (φ.skeletonIso.symm v₂)).injective
  change (φ.groupIso (φ.skeletonIso.symm v₂))
      ((φ.groupIso (φ.skeletonIso.symm v₂)).symm _) =
    (φ.groupIso (φ.skeletonIso.symm v₂)) (G₁.transition _ _ _ _)
  rw [OrderMonoidIso.apply_symm_apply, φ.comm_transition, OrderMonoidIso.apply_symm_apply]
  exact groupCast_transition G₂ hu hv huv _ y

/-- Inverse isomorphism of a `LayerGroupBunchIso`. -/
@[expose] def symm (φ : LayerGroupBunchIso G₁ G₂) : LayerGroupBunchIso G₂ G₁ where
  skeletonIso := φ.skeletonIso.symm
  groupIso u := (groupCast G₂ (φ.skeletonIso.apply_symm_apply u).symm).trans
    (φ.groupIso (φ.skeletonIso.symm u)).symm
  map_isKappaO u := by
    have h := (φ.map_isKappaO (φ.skeletonIso.symm u)).symm
    rwa [φ.skeletonIso.apply_symm_apply] at h
  map_isKappaJ u := by
    have h := (φ.map_isKappaJ (φ.skeletonIso.symm u)).symm
    rwa [φ.skeletonIso.apply_symm_apply] at h
  map_isKappaI u := by
    have h := (φ.map_isKappaI (φ.skeletonIso.symm u)).symm
    rwa [φ.skeletonIso.apply_symm_apply] at h
  map_subgroup u hu x := by
    set u₁ := φ.skeletonIso.symm u
    have hu_eq : u = φ.skeletonIso u₁ := (φ.skeletonIso.apply_symm_apply u).symm
    have hu₁ : G₁.isKappaI u₁ := (φ.map_isKappaI u₁).mpr (hu_eq ▸ hu)
    have hsub := φ.map_subgroup u₁ hu₁
      ((φ.groupIso u₁).symm (groupCast G₂ hu_eq x))
    rw [OrderMonoidIso.apply_symm_apply,
      groupCast_mem_subgroup G₂ hu_eq hu ((φ.map_isKappaI u₁).mp hu₁)] at hsub
    exact hsub.symm
  comm_transition u v huv x := comm_transition_symm_aux φ huv x

/-- Composition of `LayerGroupBunchIso`s. -/
@[expose] def trans (φ : LayerGroupBunchIso G₁ G₂) (ψ : LayerGroupBunchIso G₂ G₃) :
    LayerGroupBunchIso G₁ G₃ where
  skeletonIso := φ.skeletonIso.trans ψ.skeletonIso
  groupIso u := (φ.groupIso u).trans (ψ.groupIso (φ.skeletonIso u))
  map_isKappaO u := (φ.map_isKappaO u).trans (ψ.map_isKappaO (φ.skeletonIso u))
  map_isKappaJ u := (φ.map_isKappaJ u).trans (ψ.map_isKappaJ (φ.skeletonIso u))
  map_isKappaI u := (φ.map_isKappaI u).trans (ψ.map_isKappaI (φ.skeletonIso u))
  map_subgroup u hu x :=
    (φ.map_subgroup u hu x).trans (ψ.map_subgroup (φ.skeletonIso u) _ (φ.groupIso u x))
  comm_transition u v huv x := by
    change ψ.groupIso (φ.skeletonIso v) (φ.groupIso v (G₁.transition u v huv x)) =
      G₃.transition (ψ.skeletonIso (φ.skeletonIso u)) (ψ.skeletonIso (φ.skeletonIso v)) _
        (ψ.groupIso (φ.skeletonIso u) (φ.groupIso u x))
    rw [φ.comm_transition u v huv x, ψ.comm_transition]

@[simp] lemma refl_skeletonIso (G : LayerGroupBunch.{u, v}) :
    (refl G).skeletonIso = OrderIso.refl G.Skeleton := rfl

@[simp] lemma refl_groupIso (G : LayerGroupBunch.{u, v}) (u : G.Skeleton) :
    (refl G).groupIso u = OrderMonoidIso.refl (G.Group u) := rfl

@[simp] lemma trans_skeletonIso (φ : LayerGroupBunchIso G₁ G₂) (ψ : LayerGroupBunchIso G₂ G₃) :
    (φ.trans ψ).skeletonIso = φ.skeletonIso.trans ψ.skeletonIso := rfl

@[simp] lemma trans_groupIso (φ : LayerGroupBunchIso G₁ G₂) (ψ : LayerGroupBunchIso G₂ G₃)
    (u : G₁.Skeleton) :
    (φ.trans ψ).groupIso u = (φ.groupIso u).trans (ψ.groupIso (φ.skeletonIso u)) := rfl
end
end LayerGroupBunchIso

/-! ### Section 4: Round-Trip Correspondences -/

namespace BunchFiber

private lemma ext_gamma_isGrp {G : LayerGroupBunch.{u, v}} {s : G.Skeleton}
    {x y : BunchFiber G s} (hgam : x.gamma = y.gamma) (his : x.isGrp = y.isGrp) : x = y :=
  toLexPair_injective (congrArg toLex (Prod.ext hgam his))

/-- On a non-$\kappa_I$ layer, fiber multiplication of principal elements `.grp g₁` and
`.grp g₂` equals `.grp (g₁ * g₂)`. -/
theorem mul_grp_of_not_isKappaI {G : LayerGroupBunch.{u, v}} {s : G.Skeleton}
    (hns : ¬ G.isKappaI s) (g₁ g₂ : G.Group s) :
    BunchFiber.mul (.grp g₁) (.grp g₂) = .grp (g₁ * g₂) := by
  rw [BunchFiber.mul_of_not_isKappaI hns, BunchFiber.gamma_grp, BunchFiber.gamma_grp]

/-- On a $\kappa_I$ layer, if `x.gamma * y.gamma ∉ G.subgroup s hs`, fiber multiplication yields
the principal element `.grp (x.gamma * y.gamma)`. -/
theorem mul_eq_grp_of_notMem {G : LayerGroupBunch.{u, v}} {s : G.Skeleton}
    (hs : G.isKappaI s) {x y : BunchFiber G s}
    (hmem : x.gamma * y.gamma ∉ G.subgroup s hs) :
    BunchFiber.mul x y = .grp (x.gamma * y.gamma) := by
  apply ext_gamma_isGrp (BunchFiber.gamma_mul x y)
  rw [BunchFiber.isGrp_mul_of_isKappaI hs, (G.memSubgroupDec_eq_false s hs _).mpr hmem,
    Bool.not_false, Bool.true_or, BunchFiber.isGrp_grp]

/-- On a $\kappa_I$ layer, if `x.gamma * y.gamma ∈ G.subgroup s hs` and both factors satisfy
`BunchFiber.inH hs`, fiber multiplication yields `.grp (x.gamma * y.gamma)`. -/
theorem mul_eq_grp_of_inH {G : LayerGroupBunch.{u, v}} {s : G.Skeleton}
    (hs : G.isKappaI s) {x y : BunchFiber G s}
    (hmem : x.gamma * y.gamma ∈ G.subgroup s hs)
    (hin : (BunchFiber.inH hs x && BunchFiber.inH hs y) = true) :
    BunchFiber.mul x y = .grp (x.gamma * y.gamma) := by
  apply ext_gamma_isGrp (BunchFiber.gamma_mul x y)
  rw [BunchFiber.isGrp_mul_of_isKappaI hs, (G.memSubgroupDec_eq_true s hs _).mpr hmem,
    hin, Bool.or_true, BunchFiber.isGrp_grp]

/-- On a $\kappa_I$ layer, if `x.gamma * y.gamma ∈ G.subgroup s hs` and not both factors satisfy
`BunchFiber.inH hs`, fiber multiplication yields `.dot hs ⟨x.gamma * y.gamma, hmem⟩`. -/
theorem mul_eq_dot_of_not_inH {G : LayerGroupBunch.{u, v}} {s : G.Skeleton}
    (hs : G.isKappaI s) {x y : BunchFiber G s}
    (hmem : x.gamma * y.gamma ∈ G.subgroup s hs)
    (hin : (BunchFiber.inH hs x && BunchFiber.inH hs y) = false) :
    BunchFiber.mul x y = .dot hs ⟨x.gamma * y.gamma, hmem⟩ := by
  apply ext_gamma_isGrp (BunchFiber.gamma_mul x y)
  rw [BunchFiber.isGrp_mul_of_isKappaI hs, (G.memSubgroupDec_eq_true s hs _).mpr hmem,
    hin, Bool.not_true, Bool.false_or, BunchFiber.isGrp_dot]

end BunchFiber

namespace ReconstructedChain

private lemma rho_grp_one {G : LayerGroupBunch.{u, v}} {s t : G.Skeleton} (hst : s ≤ t) :
    rho t (⟨s, .grp 1⟩ : ReconstructedChain G) = .grp 1 := by
  rcases hst.lt_or_eq with hlt | heq
  · rw [rho_of_lt hlt, BunchFiber.gamma_grp, map_one]
  · subst heq; exact rho_self (x := ⟨s, .grp 1⟩)

private lemma grp_one_le {G : LayerGroupBunch.{u, v}} {s t : G.Skeleton} (hst : s ≤ t) :
    (⟨s, .grp 1⟩ : ReconstructedChain G) ≤ ⟨t, .grp 1⟩ := by
  rw [le_def]; dsimp only
  rw [max_eq_right hst, rho_grp_one hst, rho_self (x := (⟨t, .grp 1⟩ : ReconstructedChain G))]
  exact Or.inr ⟨rfl, hst⟩

/-- Principal unit `⟨s, .grp 1⟩` on any skeleton layer `s` is a positive idempotent of
`ReconstructedChain G`. -/
theorem isPosIdempotent_grp_one {G : LayerGroupBunch.{u, v}} (s : G.Skeleton) :
    FLeAlgebra.IsPosIdempotent (⟨s, .grp 1⟩ : ReconstructedChain G) :=
  ⟨grp_one_le bot_le, by rw [mul_of_eq, BunchFiber.grp_one_mul]⟩

/-- Every positive idempotent of `ReconstructedChain G` has the form `⟨x.1, .grp 1⟩`. -/
theorem eq_grp_one_of_isPosIdempotent {G : LayerGroupBunch.{u, v}}
    {x : ReconstructedChain G} (hx : FLeAlgebra.IsPosIdempotent x) :
    x = ⟨x.1, .grp 1⟩ := by
  rcases x with ⟨s, z⟩; dsimp only
  have hmul : BunchFiber.mul z z = z := by
    have h := hx.2; rw [mul_of_eq] at h; exact eq_of_heq (Sigma.ext_iff.mp h).2
  have hgam : z.gamma = 1 := by
    have hg := congrArg BunchFiber.gamma hmul; rw [BunchFiber.gamma_mul] at hg
    exact mul_eq_left.mp hg
  have hle : (⟨⊥, .grp 1⟩ : ReconstructedChain G) ≤ ⟨s, z⟩ := hx.1
  rw [le_def] at hle; dsimp only at hle
  rw [max_eq_right bot_le, rho_grp_one bot_le, rho_self (x := (⟨s, z⟩ : ReconstructedChain G))]
    at hle
  have hz_le : (.grp 1 : BunchFiber G s) ≤ z := hle.elim le_of_lt fun ⟨heq, _⟩ ↦ heq.le
  rw [BunchFiber.le_iff_gamma_lt_or_eq, hgam, BunchFiber.gamma_grp] at hz_le
  have his : z.isGrp = true :=
    hz_le.elim (fun hlt ↦ absurd hlt (lt_irrefl _)) fun ⟨_, hdisj⟩ ↦ hdisj.resolve_left (by simp)
  exact congrArg (Sigma.mk s) (BunchFiber.toLexPair_injective (congrArg toLex (Prod.ext hgam his)))

/-- Order comparison of layer units `⟨s, .grp 1⟩ ≤ ⟨t, .grp 1⟩` in `ReconstructedChain G` agrees
with `s ≤ t` in `G.Skeleton`. -/
theorem grp_one_le_grp_one_iff {G : LayerGroupBunch.{u, v}} {s t : G.Skeleton} :
    (⟨s, .grp 1⟩ : ReconstructedChain G) ≤ ⟨t, .grp 1⟩ ↔ s ≤ t := by
  refine ⟨fun h ↦ ?_, grp_one_le⟩
  rw [le_def] at h; dsimp only at h
  rcases le_total s t with hst | hts
  · exact hst
  · rw [max_eq_left hts, rho_self (x := (⟨s, .grp 1⟩ : ReconstructedChain G)), rho_grp_one hts] at h
    exact h.elim (fun hlt ↦ absurd hlt (lt_irrefl _)) And.right

lemma lt_mk_same {G : LayerGroupBunch.{u, v}} {s : G.Skeleton} {a b : BunchFiber G s} :
    (⟨s, a⟩ : ReconstructedChain G) < ⟨s, b⟩ ↔ a < b := by
  rw [lt_def]; dsimp only
  rw [max_self, rho_self (x := (⟨s, a⟩ : ReconstructedChain G)),
    rho_self (x := (⟨s, b⟩ : ReconstructedChain G))]; simp

lemma le_mk_same {G : LayerGroupBunch.{u, v}} {s : G.Skeleton} {a b : BunchFiber G s} :
    (⟨s, a⟩ : ReconstructedChain G) ≤ ⟨s, b⟩ ↔ a ≤ b := by
  rw [le_def]; dsimp only
  rw [max_self, rho_self (x := (⟨s, a⟩ : ReconstructedChain G)),
    rho_self (x := (⟨s, b⟩ : ReconstructedChain G))]; simp [← le_iff_lt_or_eq]

end ReconstructedChain

/-- Coercion-friendly view of `(bunchOfFLeChain L).Skeleton` as `FLeAlgebra.Skeleton L`. -/
abbrev bunchSkeletonOf {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) : FLeAlgebra.Skeleton L := u

/-- Coercion-friendly view of `(bunchOfFLeChain L).Group u` as
`FLeAlgebra.LayerGroup L (bunchSkeletonOf u)`. -/
abbrev bunchLayerGroupOf {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    {u : (bunchOfFLeChain L).Skeleton} (g : (bunchOfFLeChain L).Group u) :
    FLeAlgebra.LayerGroup L (bunchSkeletonOf u) := g

section BunchOfReconstructed

/-- Order isomorphism between the positive idempotent skeleton of `ReconstructedChain G`
and `G.Skeleton`. -/
@[expose] noncomputable def reconstructedSkeletonIso (G : LayerGroupBunch.{u, v}) :
    FLeAlgebra.Skeleton (ReconstructedChain G) ≃o G.Skeleton where
  toFun u := (u : ReconstructedChain G).1
  invFun s := ⟨⟨s, .grp 1⟩, ReconstructedChain.isPosIdempotent_grp_one s⟩
  left_inv u := FLeAlgebra.Skeleton.ext (ReconstructedChain.eq_grp_one_of_isPosIdempotent u.2).symm
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    change (u : ReconstructedChain G).1 ≤ (v : ReconstructedChain G).1 ↔
      (u : ReconstructedChain G) ≤ v
    rw [ReconstructedChain.eq_grp_one_of_isPosIdempotent u.2,
      ReconstructedChain.eq_grp_one_of_isPosIdempotent v.2]
    exact ReconstructedChain.grp_one_le_grp_one_iff.symm

private lemma reconstructed_himp_self_eq {G : LayerGroupBunch.{u, v}}
    (s : G.Skeleton) (z : BunchFiber G s) :
    ((⟨s, z⟩ : ReconstructedChain G) ⇨ ⟨s, z⟩) = ⟨s, .grp 1⟩ := by
  change ReconstructedChain.rneg ((⟨s, z⟩ : ReconstructedChain G) * ⟨s, BunchFiber.rneg z⟩) =
    ⟨s, .grp 1⟩
  rw [ReconstructedChain.mul_of_eq]
  change (⟨s, BunchFiber.rneg (BunchFiber.mul z (BunchFiber.rneg z))⟩ : ReconstructedChain G) =
    ⟨s, .grp 1⟩
  refine congrArg (Sigma.mk s) ?_
  rcases G.partition_cover s with ho | hj | hs
  · rw [BunchFiber.rneg_of_isKappaO ho, BunchFiber.gamma_mul,
      BunchFiber.gamma_rneg_of_not_isKappaJ (fun h ↦ G.disjoint_OJ s ⟨ho, h⟩),
      mul_inv_cancel, inv_one]
  · have := G.kappaJ_discrete s hj
    rw [BunchFiber.rneg_of_isKappaJ hj, BunchFiber.rneg_of_isKappaJ hj, BunchFiber.gamma_mul,
      BunchFiber.gamma_grp, ← mul_lowerNeighbor_one_discrete z.gamma⁻¹, ← mul_assoc,
      mul_inv_cancel, one_mul, inv_lowerNeighbor, inv_one, lowerNeighbor_upperNeighbor]
  · change G.isKappaI s at hs
    have hnj : ¬ G.isKappaJ s := fun h ↦ G.disjoint_JI s ⟨h, hs⟩
    have hmem : z.gamma * (BunchFiber.rneg z).gamma ∈ G.subgroup s hs := by
      rw [BunchFiber.gamma_rneg_of_not_isKappaJ hnj, mul_inv_cancel]
      exact (G.subgroup s hs).one_mem
    have hin : (BunchFiber.inH hs z && BunchFiber.inH hs (BunchFiber.rneg z)) = false := by
      by_cases hz : z.gamma ∈ G.subgroup s hs
      · rw [BunchFiber.inH_rneg hs z hz]; cases BunchFiber.inH hs z <;> rfl
      · have hnot : BunchFiber.inH hs z = false := by
          cases z with
          | grp g =>
            simp only [BunchFiber.gamma_grp] at hz
            rw [BunchFiber.inH_grp, (G.memSubgroupDec_eq_false s hs g).mpr hz]
          | dot hs' a => exact absurd (Subsingleton.elim hs hs' ▸ a.2) hz
        rw [hnot, Bool.false_and]
    rw [BunchFiber.mul_eq_dot_of_not_inH hs hmem hin, BunchFiber.rneg_dot hs]
    exact congrArg BunchFiber.grp (by
      change (z.gamma * (BunchFiber.rneg z).gamma)⁻¹ = 1
      rw [BunchFiber.gamma_rneg_of_not_isKappaJ hnj, mul_inv_cancel, inv_one])

private lemma reconstructed_rneg_skeleton {G : LayerGroupBunch.{u, v}}
    (u : FLeAlgebra.Skeleton (ReconstructedChain G)) :
    FLeAlgebra.rneg (u : ReconstructedChain G) =
      (⟨(u : ReconstructedChain G).1, BunchFiber.rneg (.grp 1)⟩ : ReconstructedChain G) := by
  rw [ReconstructedChain.fleRneg_eq, ReconstructedChain.eq_grp_one_of_isPosIdempotent u.2]; rfl

private lemma reconstructed_grp_mul_rneg_one_of_mem {G : LayerGroupBunch.{u, v}}
    {s : G.Skeleton} (hs : G.isKappaI s) {g : G.Group s} (hg : g ∈ G.subgroup s hs) :
    (⟨s, .grp g⟩ : ReconstructedChain G) * ⟨s, BunchFiber.rneg (.grp 1)⟩ =
      ⟨s, .dot hs ⟨g, hg⟩⟩ := by
  rw [ReconstructedChain.mul_of_eq,
    BunchFiber.rneg_grp_of_isKappaI_mem hs (G.subgroup s hs).one_mem]
  have hmem : (BunchFiber.grp g : BunchFiber G s).gamma *
      (BunchFiber.dot hs ⟨1⁻¹, (G.subgroup s hs).inv_mem (G.subgroup s hs).one_mem⟩).gamma ∈
      G.subgroup s hs := by simpa using hg
  have hin : (BunchFiber.inH hs (.grp g) &&
      BunchFiber.inH hs (BunchFiber.dot hs ⟨1⁻¹,
        (G.subgroup s hs).inv_mem (G.subgroup s hs).one_mem⟩)) = false := by simp
  rw [BunchFiber.mul_eq_dot_of_not_inH hs hmem hin]
  exact congrArg (Sigma.mk s) (congrArg (BunchFiber.dot hs) (Subtype.ext (by simp)))

private lemma reconstructed_grp_mul_rneg_one_of_notMem {G : LayerGroupBunch.{u, v}}
    {s : G.Skeleton} (hs : G.isKappaI s) {g : G.Group s} (hg : g ∉ G.subgroup s hs) :
    (⟨s, .grp g⟩ : ReconstructedChain G) * ⟨s, BunchFiber.rneg (.grp 1)⟩ = ⟨s, .grp g⟩ := by
  rw [ReconstructedChain.mul_of_eq,
    BunchFiber.rneg_grp_of_isKappaI_mem hs (G.subgroup s hs).one_mem]
  have hmem : (BunchFiber.grp g : BunchFiber G s).gamma *
      (BunchFiber.dot hs ⟨1⁻¹, (G.subgroup s hs).inv_mem (G.subgroup s hs).one_mem⟩).gamma ∉
      G.subgroup s hs := by simpa using hg
  rw [BunchFiber.mul_eq_grp_of_notMem hs hmem]
  exact congrArg (Sigma.mk s) (congrArg BunchFiber.grp (by simp))

/-- On `ReconstructedChain G`, a skeleton element `u` lies in `FLeAlgebra.isKappaO` if and only if
`u.1.1` lies in `G.isKappaO`. -/
theorem reconstructed_isKappaO_iff {G : LayerGroupBunch.{u, v}}
    (u : FLeAlgebra.Skeleton (ReconstructedChain G)) :
    FLeAlgebra.isKappaO u ↔ G.isKappaO (u : ReconstructedChain G).1 := by
  rw [FLeAlgebra.isKappaO_def]
  change (u : ReconstructedChain G) = 1 ∧ IsOddFLe (ReconstructedChain G) ↔
    G.isKappaO (u : ReconstructedChain G).1
  rw [ReconstructedChain.eq_grp_one_of_isPosIdempotent u.2]
  refine ⟨fun ⟨hu1, hodd⟩ ↦ ?_, fun ho ↦ ?_⟩
  · rw [congrArg Sigma.fst hu1]
    rcases G.partition_cover ⊥ with ho | hj | hi
    · exact ho
    · exact absurd (ReconstructedChain.isEvenFLe_of_isKappaJ hj) hodd.not_isEvenFLe
    · exact absurd (ReconstructedChain.isEvenFLe_of_isKappaI hi) hodd.not_isEvenFLe
  · have hs : (u : ReconstructedChain G).1 = ⊥ := G.kappaO_subset_bot _ ho
    exact ⟨by rw [hs]; rfl, ReconstructedChain.isOddFLe_of_isKappaO (hs ▸ ho)⟩

/-- On `ReconstructedChain G`, a skeleton element `u` lies in `FLeAlgebra.isKappaJ` if and only if
`u.1.1` lies in `G.isKappaJ`. -/
theorem reconstructed_isKappaJ_iff {G : LayerGroupBunch.{u, v}}
    (u : FLeAlgebra.Skeleton (ReconstructedChain G)) :
    FLeAlgebra.isKappaJ u ↔ G.isKappaJ (u : ReconstructedChain G).1 := by
  set s := (u : ReconstructedChain G).1
  rw [FLeAlgebra.isKappaJ_def]
  change FLeAlgebra.rneg (u : ReconstructedChain G) * FLeAlgebra.rneg (u : ReconstructedChain G) ≠
    FLeAlgebra.rneg (u : ReconstructedChain G) ↔ G.isKappaJ s
  rw [reconstructed_rneg_skeleton u, ReconstructedChain.mul_of_eq]
  rcases G.partition_cover s with ho | hj | hs
  · have hnj : ¬ G.isKappaJ s := fun h ↦ G.disjoint_OJ s ⟨ho, h⟩
    have hni : ¬ G.isKappaI s := fun h ↦ G.disjoint_OI s ⟨ho, h⟩
    rw [BunchFiber.rneg_of_isKappaO ho, BunchFiber.gamma_grp,
      BunchFiber.mul_grp_of_not_isKappaI hni, inv_one, mul_one]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hnj⟩
  · have h_disc := G.kappaJ_discrete s hj
    have hni : ¬ G.isKappaI s := fun h ↦ G.disjoint_JI s ⟨hj, h⟩
    rw [BunchFiber.rneg_of_isKappaJ hj, BunchFiber.gamma_grp,
      BunchFiber.mul_grp_of_not_isKappaI hni, inv_one]
    refine ⟨fun _ ↦ hj, fun _ heq ↦ ?_⟩
    have hgam := congrArg BunchFiber.gamma (eq_of_heq (Sigma.ext_iff.mp heq).2)
    simp only [BunchFiber.gamma_grp] at hgam
    have hmul_lt : lowerNeighbor (1 : G.Group s) * lowerNeighbor 1 <
        lowerNeighbor (1 : G.Group s) * 1 :=
      (mul_lt_mul_iff_left _).mpr (h_disc.discrete 1).1
    rw [mul_one, hgam] at hmul_lt
    exact lt_irrefl _ hmul_lt
  · change G.isKappaI s at hs
    have hnj : ¬ G.isKappaJ s := fun h ↦ G.disjoint_JI s ⟨h, hs⟩
    rw [BunchFiber.rneg_grp_of_isKappaI_mem hs (G.subgroup s hs).one_mem]
    have hmul : BunchFiber.mul (BunchFiber.dot hs ⟨1⁻¹, (G.subgroup s hs).inv_mem
        (G.subgroup s hs).one_mem⟩)
        (BunchFiber.dot hs ⟨1⁻¹, (G.subgroup s hs).inv_mem (G.subgroup s hs).one_mem⟩) =
        BunchFiber.dot hs ⟨1⁻¹, (G.subgroup s hs).inv_mem (G.subgroup s hs).one_mem⟩ := by
      apply BunchFiber.toLexPair_injective
      refine congrArg toLex (Prod.ext (by simp) ?_)
      rw [BunchFiber.isGrp_mul_of_isKappaI hs]; simp
    rw [hmul]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hnj⟩

/-- On `ReconstructedChain G`, a skeleton element `u` lies in `FLeAlgebra.isKappaI` if and only if
`u.1.1` lies in `G.isKappaI`. -/
theorem reconstructed_isKappaI_iff {G : LayerGroupBunch.{u, v}}
    (u : FLeAlgebra.Skeleton (ReconstructedChain G)) :
    FLeAlgebra.isKappaI u ↔ G.isKappaI (u : ReconstructedChain G).1 := by
  set s := (u : ReconstructedChain G).1
  rcases FLeAlgebra.kappaO_or_kappaJ_or_kappaI u with hO | hJ | hI <;>
    rcases G.partition_cover s with ho | hj | hs
  exacts [
    ⟨fun h ↦ absurd h (FLeAlgebra.isKappaO_not_isKappaI hO),
      fun h ↦ False.elim (G.disjoint_OI s ⟨ho, h⟩)⟩,
    False.elim (G.disjoint_OJ s ⟨(reconstructed_isKappaO_iff u).mp hO, hj⟩),
    False.elim (G.disjoint_OI s ⟨(reconstructed_isKappaO_iff u).mp hO, hs⟩),
    False.elim (G.disjoint_OJ s ⟨ho, (reconstructed_isKappaJ_iff u).mp hJ⟩),
    ⟨fun h ↦ absurd h (FLeAlgebra.isKappaJ_not_isKappaI hJ),
      fun h ↦ False.elim (G.disjoint_JI s ⟨hj, h⟩)⟩,
    False.elim (G.disjoint_JI s ⟨(reconstructed_isKappaJ_iff u).mp hJ, hs⟩),
    False.elim (FLeAlgebra.isKappaI_not_isKappaO hI ((reconstructed_isKappaO_iff u).mpr ho)),
    False.elim (FLeAlgebra.isKappaI_not_isKappaJ hI ((reconstructed_isKappaJ_iff u).mpr hj)),
    ⟨fun _ ↦ hs, fun _ ↦ hI⟩]

/-- On a $\kappa_I$-layer of `ReconstructedChain G`, a principal element `⟨s, .grp g⟩` satisfies
`FLeAlgebra.inLayerH u` if and only if `g ∈ G.subgroup s hs`. -/
theorem reconstructed_inLayerH_grp_iff {G : LayerGroupBunch.{u, v}}
    (u : FLeAlgebra.Skeleton (ReconstructedChain G))
    (hs : G.isKappaI (u : ReconstructedChain G).1)
    (g : G.Group (u : ReconstructedChain G).1) :
    FLeAlgebra.inLayerH u (⟨(u : ReconstructedChain G).1, .grp g⟩ : ReconstructedChain G) ↔
      g ∈ G.subgroup (u : ReconstructedChain G).1 hs := by
  let s := (u : ReconstructedChain G).1
  have hu_eq : (⟨s, .grp 1⟩ : ReconstructedChain G) = (u : ReconstructedChain G) :=
    (ReconstructedChain.eq_grp_one_of_isPosIdempotent u.2).symm
  change ((⟨s, .grp g⟩ : ReconstructedChain G) ⇨ ⟨s, .grp g⟩) = (u : ReconstructedChain G) ∧
    (⟨s, .grp g⟩ : ReconstructedChain G) * FLeAlgebra.rneg (u : ReconstructedChain G) <
      ⟨s, .grp g⟩ ↔ g ∈ G.subgroup s hs
  rw [reconstructed_himp_self_eq, reconstructed_rneg_skeleton u, hu_eq]; simp only [true_and]
  by_cases hg : g ∈ G.subgroup s hs
  · rw [reconstructed_grp_mul_rneg_one_of_mem hs hg, ReconstructedChain.lt_mk_same]
    exact ⟨fun _ ↦ hg, fun _ ↦ (BunchFiber.dot_covBy_grp hs ⟨g, hg⟩).lt⟩
  · rw [reconstructed_grp_mul_rneg_one_of_notMem hs hg]
    exact ⟨fun hlt ↦ absurd hlt (lt_irrefl _), fun h ↦ absurd h hg⟩

/-- Every principal fiber element `⟨s, .grp g⟩` belongs to `FLeAlgebra.inLayerGroup u` in
`ReconstructedChain G`. -/
theorem reconstructed_inLayerGroup_grp {G : LayerGroupBunch.{u, v}}
    (u : FLeAlgebra.Skeleton (ReconstructedChain G))
    (g : G.Group (u : ReconstructedChain G).1) :
    FLeAlgebra.inLayerGroup u (⟨(u : ReconstructedChain G).1, .grp g⟩ : ReconstructedChain G) := by
  let s := (u : ReconstructedChain G).1
  rw [FLeAlgebra.inLayerGroup_iff, reconstructed_himp_self_eq]
  refine ⟨(ReconstructedChain.eq_grp_one_of_isPosIdempotent u.2).symm, fun hu hdot ↦ ?_⟩
  obtain ⟨_, _, hlt⟩ := (FLeAlgebra.inDottedH_iff_rneg_fiber_and_lt hu).mp hdot
  have hs : G.isKappaI s := (reconstructed_isKappaI_iff u).mp hu
  have hr : FLeAlgebra.rneg (⟨s, .grp g⟩ : ReconstructedChain G) *
      FLeAlgebra.rneg (u : ReconstructedChain G) <
      FLeAlgebra.rneg (⟨s, .grp g⟩ : ReconstructedChain G) := hlt
  rw [ReconstructedChain.fleRneg_eq, reconstructed_rneg_skeleton u] at hr
  change (⟨s, BunchFiber.rneg (.grp g)⟩ : ReconstructedChain G) *
      ⟨s, BunchFiber.rneg (.grp 1)⟩ < ⟨s, BunchFiber.rneg (.grp g)⟩ at hr
  by_cases hg : g ∈ G.subgroup s hs
  · rw [ReconstructedChain.mul_of_eq,
      BunchFiber.rneg_grp_of_isKappaI_mem hs (G.subgroup s hs).one_mem,
      BunchFiber.rneg_grp_of_isKappaI_mem hs hg, ReconstructedChain.lt_mk_same] at hr
    have hmem : (BunchFiber.dot hs ⟨g⁻¹, (G.subgroup s hs).inv_mem hg⟩).gamma *
        (BunchFiber.dot hs ⟨1⁻¹, (G.subgroup s hs).inv_mem (G.subgroup s hs).one_mem⟩).gamma
        ∈ G.subgroup s hs := by simpa using (G.subgroup s hs).inv_mem hg
    have hin : (BunchFiber.inH hs (.dot hs ⟨g⁻¹, (G.subgroup s hs).inv_mem hg⟩) &&
        BunchFiber.inH hs (.dot hs ⟨1⁻¹,
          (G.subgroup s hs).inv_mem (G.subgroup s hs).one_mem⟩)) = false := by simp
    rw [BunchFiber.mul_eq_dot_of_not_inH hs hmem hin] at hr; simp at hr
  · have hginv : g⁻¹ ∉ G.subgroup s hs := fun h ↦ hg ((G.subgroup s hs).inv_mem_iff.mp h)
    rw [BunchFiber.rneg_grp_of_isKappaI_notMem hs hg,
      reconstructed_grp_mul_rneg_one_of_notMem hs hginv] at hr
    exact lt_irrefl _ hr

/-- Every element of `FLeAlgebra.LayerGroup (ReconstructedChain G) u` is a principal element
`⟨s, .grp g⟩`. -/
theorem reconstructed_exists_grp_of_inLayerGroup {G : LayerGroupBunch.{u, v}}
    (u : FLeAlgebra.Skeleton (ReconstructedChain G))
    (x : FLeAlgebra.LayerGroup (ReconstructedChain G) u) :
    ∃ g : G.Group (u : ReconstructedChain G).1,
      (x : ReconstructedChain G) = ⟨(u : ReconstructedChain G).1, .grp g⟩ := by
  have hfib : (⟨(x : ReconstructedChain G).1, .grp 1⟩ : ReconstructedChain G) =
      ⟨(u : ReconstructedChain G).1, .grp 1⟩ :=
    (reconstructed_himp_self_eq (x : ReconstructedChain G).1
      (x : ReconstructedChain G).2).symm.trans
      (x.2.1.trans (ReconstructedChain.eq_grp_one_of_isPosIdempotent u.2))
  have hs_eq : (x : ReconstructedChain G).1 = (u : ReconstructedChain G).1 :=
    (Sigma.ext_iff.mp hfib).1
  rcases x with ⟨⟨s, z⟩, hx⟩
  change s = (u : ReconstructedChain G).1 at hs_eq; subst hs_eq
  cases z with
  | grp g => exact ⟨g, rfl⟩
  | dot hs a =>
    exfalso
    have hu : FLeAlgebra.isKappaI u := (reconstructed_isKappaI_iff u).mpr hs
    refine hx.2 hu ⟨⟨_, .grp a.1⟩, (reconstructed_inLayerH_grp_iff u hs a.1).mpr a.2, ?_⟩
    change (⟨(u : ReconstructedChain G).1, .dot hs a⟩ : ReconstructedChain G) =
      ⟨(u : ReconstructedChain G).1, .grp a.1⟩ * FLeAlgebra.rneg (u : ReconstructedChain G)
    rw [reconstructed_rneg_skeleton u, reconstructed_grp_mul_rneg_one_of_mem hs a.2]

/-- Order-preserving group homomorphism embedding `G.Group (u : ReconstructedChain G).1` into
`FLeAlgebra.LayerGroup (ReconstructedChain G) u` via `g ↦ ⟨_, .grp g⟩`. -/
@[expose] noncomputable def reconstructedGroupHomInv (G : LayerGroupBunch.{u, v})
    (u : FLeAlgebra.Skeleton (ReconstructedChain G)) :
    G.Group (u : ReconstructedChain G).1 →*o FLeAlgebra.LayerGroup (ReconstructedChain G) u where
  toFun g := ⟨⟨(u : ReconstructedChain G).1, .grp g⟩, reconstructed_inLayerGroup_grp u g⟩
  map_one' := FLeAlgebra.LayerGroup.ext
    (ReconstructedChain.eq_grp_one_of_isPosIdempotent u.2).symm
  map_mul' g₁ g₂ := by
    let s := (u : ReconstructedChain G).1
    apply FLeAlgebra.LayerGroup.ext
    change (⟨s, .grp (g₁ * g₂)⟩ : ReconstructedChain G) =
      FLeAlgebra.layerMul u ⟨s, .grp g₁⟩ ⟨s, .grp g₂⟩
    by_cases hu : FLeAlgebra.isKappaI u
    · have hs : G.isKappaI s := (reconstructed_isKappaI_iff u).mp hu
      rw [FLeAlgebra.layerMul_of_isKappaI hu, ReconstructedChain.mul_of_eq]
      by_cases hdot : g₁ * g₂ ∈ G.subgroup s hs ∧
          (BunchFiber.inH hs (.grp g₁) && BunchFiber.inH hs (.grp g₂)) = false
      · have hmem : (BunchFiber.grp g₁ : BunchFiber G s).gamma *
            (BunchFiber.grp g₂ : BunchFiber G s).gamma ∈ G.subgroup s hs := hdot.1
        rw [BunchFiber.mul_eq_dot_of_not_inH hs hmem hdot.2]
        have hdot_eq : (⟨s, .dot hs ⟨g₁ * g₂, hdot.1⟩⟩ : ReconstructedChain G) =
            ⟨s, .grp (g₁ * g₂)⟩ * FLeAlgebra.rneg (u : ReconstructedChain G) := by
          rw [reconstructed_rneg_skeleton u, reconstructed_grp_mul_rneg_one_of_mem hs hdot.1]
        change (⟨s, .grp (g₁ * g₂)⟩ : ReconstructedChain G) =
          FLeAlgebra.layerCl u ⟨s, .dot hs ⟨g₁ * g₂, hdot.1⟩⟩
        rw [hdot_eq]
        exact (FLeAlgebra.layerCl_mul_rneg_eq_of_inLayerH hu
          ((reconstructed_inLayerH_grp_iff u hs (g₁ * g₂)).mpr hdot.1)).symm
      · have hgrp : BunchFiber.mul (.grp g₁ : BunchFiber G s) (.grp g₂) = .grp (g₁ * g₂) := by
          by_cases hmem : (BunchFiber.grp g₁ : BunchFiber G s).gamma *
              (BunchFiber.grp g₂ : BunchFiber G s).gamma ∈ G.subgroup s hs
          · have hin : (BunchFiber.inH hs (.grp g₁) && BunchFiber.inH hs (.grp g₂)) = true := by
              cases hb : BunchFiber.inH hs (.grp g₁) && BunchFiber.inH hs (.grp g₂)
              · exact absurd ⟨hmem, hb⟩ hdot
              · rfl
            exact BunchFiber.mul_eq_grp_of_inH hs hmem hin
          · exact BunchFiber.mul_eq_grp_of_notMem hs hmem
        rw [hgrp]
        exact ((FLeAlgebra.inLayerGroup_iff_of_isKappaI hu).mp
          (reconstructed_inLayerGroup_grp u (g₁ * g₂))).2.symm
    · have hns : ¬ G.isKappaI s := fun hs ↦ hu ((reconstructed_isKappaI_iff u).mpr hs)
      rw [FLeAlgebra.layerMul_of_not_isKappaI hu, ReconstructedChain.mul_of_eq,
        BunchFiber.mul_grp_of_not_isKappaI hns]
  monotone' _ _ h := ReconstructedChain.le_mk_same.mpr (BunchFiber.grp_le_grp.mpr h)

/-- `reconstructedGroupHomInv G u` is bijective. -/
theorem reconstructedGroupHomInv_bijective (G : LayerGroupBunch.{u, v})
    (u : FLeAlgebra.Skeleton (ReconstructedChain G)) :
    Function.Bijective (reconstructedGroupHomInv G u) := by
  refine ⟨fun g₁ g₂ h ↦ ?_, fun x ↦ ?_⟩
  · have h1 : (⟨(u : ReconstructedChain G).1, .grp g₁⟩ : ReconstructedChain G) =
        ⟨(u : ReconstructedChain G).1, .grp g₂⟩ := congrArg Subtype.val h
    exact congrArg BunchFiber.gamma (eq_of_heq (Sigma.ext_iff.mp h1).2)
  · obtain ⟨g, hg⟩ := reconstructed_exists_grp_of_inLayerGroup u x
    exact ⟨g, FLeAlgebra.LayerGroup.ext hg.symm⟩

/-- Canonical ordered group isomorphism between `FLeAlgebra.LayerGroup (ReconstructedChain G) u`
and `G.Group (u : ReconstructedChain G).1`. -/
@[expose] noncomputable def reconstructedGroupIso (G : LayerGroupBunch.{u, v})
    (u : FLeAlgebra.Skeleton (ReconstructedChain G)) :
    FLeAlgebra.LayerGroup (ReconstructedChain G) u ≃*o G.Group (u : ReconstructedChain G).1 :=
  (OrderMonoidIso.ofBijective (reconstructedGroupHomInv G u)
    (reconstructedGroupHomInv_bijective G u)).symm

/-- `reconstructedGroupIso G u` maps a principal layer-group element to `g`. -/
theorem reconstructedGroupIso_grp (G : LayerGroupBunch.{u, v})
    (u : FLeAlgebra.Skeleton (ReconstructedChain G)) (g : G.Group (u : ReconstructedChain G).1)
    (hg : FLeAlgebra.inLayerGroup u ⟨(u : ReconstructedChain G).1, .grp g⟩ :=
      reconstructed_inLayerGroup_grp u g) :
    reconstructedGroupIso G u ⟨⟨(u : ReconstructedChain G).1, .grp g⟩, hg⟩ = g :=
  (OrderMonoidIso.ofBijective (reconstructedGroupHomInv G u)
    (reconstructedGroupHomInv_bijective G u)).symm_apply_apply g

private lemma mul_grp_one_left {G : LayerGroupBunch.{u, v}} {s t : G.Skeleton}
    (hst : s ≤ t) (g : G.Group s) :
    (⟨t, .grp 1⟩ : ReconstructedChain G) * ⟨s, .grp g⟩ = ⟨t, .grp (G.transition s t hst g)⟩ := by
  rcases hst.lt_or_eq with hlt | rfl
  · rw [ReconstructedChain.mul_of_gt (x := (⟨t, .grp 1⟩ : ReconstructedChain G))
      (y := ⟨s, .grp g⟩) hlt, BunchFiber.gamma_grp, BunchFiber.grp_one_mul]
  · rw [ReconstructedChain.mul_of_eq, BunchFiber.grp_one_mul, G.transition_self_apply]

/-- Canonical isomorphism `bunchOfFLeChain (ReconstructedChain G) ≃ G` of bunches of layer
groups. -/
@[expose] noncomputable def bunchOfReconstructedIso (G : LayerGroupBunch.{u, v}) :
    LayerGroupBunchIso (bunchOfFLeChain (ReconstructedChain G)) G where
  skeletonIso := reconstructedSkeletonIso G
  groupIso := reconstructedGroupIso G
  map_isKappaO := reconstructed_isKappaO_iff
  map_isKappaJ := reconstructed_isKappaJ_iff
  map_isKappaI := reconstructed_isKappaI_iff
  map_subgroup u hu x := by
    let u' : FLeAlgebra.Skeleton (ReconstructedChain G) := u
    have hs : G.isKappaI (u' : ReconstructedChain G).1 := (reconstructed_isKappaI_iff u').mp hu
    obtain ⟨g, hg⟩ := reconstructed_exists_grp_of_inLayerGroup u' x
    have hx_eq : x = ⟨⟨(u' : ReconstructedChain G).1, .grp g⟩,
        reconstructed_inLayerGroup_grp u' g⟩ := FLeAlgebra.LayerGroup.ext hg
    change x ∈ FLeAlgebra.layerSubgroup u' hu ↔ reconstructedGroupIso G u' x ∈ G.subgroup _ hs
    rw [hx_eq, reconstructedGroupIso_grp G u' g]
    exact reconstructed_inLayerH_grp_iff u' hs g
  comm_transition u v huv x := by
    let u' : FLeAlgebra.Skeleton (ReconstructedChain G) := u
    let v' : FLeAlgebra.Skeleton (ReconstructedChain G) := v
    have huv_skel : u' ≤ v' := huv
    have huv' : (u' : ReconstructedChain G).1 ≤ (v' : ReconstructedChain G).1 :=
      (reconstructedSkeletonIso G).monotone huv_skel
    obtain ⟨g, hg⟩ := reconstructed_exists_grp_of_inLayerGroup u' x
    have hx_eq : x = ⟨⟨(u' : ReconstructedChain G).1, .grp g⟩,
        reconstructed_inLayerGroup_grp u' g⟩ := FLeAlgebra.LayerGroup.ext hg
    change reconstructedGroupIso G v' (FLeAlgebra.layerTransition u' v' huv_skel x) =
      G.transition _ _ huv' (reconstructedGroupIso G u' x)
    rw [hx_eq, reconstructedGroupIso_grp G u' g]
    have htrans : FLeAlgebra.layerTransition u' v' huv_skel
        ⟨⟨(u' : ReconstructedChain G).1, .grp g⟩, reconstructed_inLayerGroup_grp u' g⟩ =
        ⟨⟨(v' : ReconstructedChain G).1, .grp (G.transition _ _ huv' g)⟩,
          reconstructed_inLayerGroup_grp v' _⟩ :=
      FLeAlgebra.LayerGroup.ext <|
        (congrArg (· * (⟨(u' : ReconstructedChain G).1, .grp g⟩ : ReconstructedChain G))
          (ReconstructedChain.eq_grp_one_of_isPosIdempotent v'.2)).trans (mul_grp_one_left huv' g)
    rw [htrans, reconstructedGroupIso_grp G v']

@[simp] lemma bunchOfReconstructedIso_skeletonIso_apply (G : LayerGroupBunch.{u, v})
    (u : (bunchOfFLeChain (ReconstructedChain G)).Skeleton) :
    (bunchOfReconstructedIso G).skeletonIso u = (bunchSkeletonOf u : ReconstructedChain G).1 :=
  (Eq.refl _).trans rfl

@[simp] lemma bunchOfReconstructedIso_skeletonIso_symm_val (G : LayerGroupBunch.{u, v})
    (s : G.Skeleton) :
    (bunchSkeletonOf ((bunchOfReconstructedIso G).skeletonIso.symm s) : ReconstructedChain G) =
      ⟨s, .grp 1⟩ := rfl

@[simp] lemma bunchOfReconstructedIso_groupIso_apply (G : LayerGroupBunch.{u, v})
    (u : (bunchOfFLeChain (ReconstructedChain G)).Skeleton)
    (g : G.Group (bunchSkeletonOf u : ReconstructedChain G).1)
    (hg : FLeAlgebra.inLayerGroup (bunchSkeletonOf u)
      ⟨(bunchSkeletonOf u : ReconstructedChain G).1, .grp g⟩) :
    (bunchOfReconstructedIso G).groupIso u
      ⟨⟨(bunchSkeletonOf u : ReconstructedChain G).1, .grp g⟩, hg⟩ = g :=
  reconstructedGroupIso_grp G (bunchSkeletonOf u) g hg

@[simp] lemma bunchOfReconstructedIso_groupIso_symm_apply (G : LayerGroupBunch.{u, v})
    (u : (bunchOfFLeChain (ReconstructedChain G)).Skeleton)
    (g : G.Group (bunchSkeletonOf u : ReconstructedChain G).1) :
    ((bunchOfReconstructedIso G).groupIso u).symm g =
      ⟨⟨(bunchSkeletonOf u : ReconstructedChain G).1, .grp g⟩,
        reconstructed_inLayerGroup_grp (bunchSkeletonOf u) g⟩ := rfl

end BunchOfReconstructed

section ReconstructedOfBunch

/-- Fiberwise map `BunchFiber (bunchOfFLeChain L) u → L` sending `.grp x ↦ x.1` and
`.dot hu a ↦ a.1.1 * FLeAlgebra.rneg u.1`. -/
@[expose] def fiberToFLe {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) : BunchFiber (bunchOfFLeChain L) u → L
  | .grp x => (bunchLayerGroupOf x : L)
  | .dot _ a => (bunchLayerGroupOf a.1 : L) * FLeAlgebra.rneg (bunchSkeletonOf u : L)

@[simp] lemma fiberToFLe_grp {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) (x : (bunchOfFLeChain L).Group u) :
    fiberToFLe u (.grp x) = (bunchLayerGroupOf x : L) := rfl

@[simp] lemma fiberToFLe_dot {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) (hu : (bunchOfFLeChain L).isKappaI u)
    (a : (bunchOfFLeChain L).subgroup u hu) :
    fiberToFLe u (.dot hu a) =
      (bunchLayerGroupOf a.1 : L) * FLeAlgebra.rneg (bunchSkeletonOf u : L) := rfl

/-- Underlying map `ReconstructedChain (bunchOfFLeChain L) → L` sending `⟨u, .grp x⟩ ↦ x.1` and
`⟨u, .dot hu a⟩ ↦ a.1.1 * FLeAlgebra.rneg u.1`. -/
@[expose] def reconstructedToFLe (L : Type u) [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (p : ReconstructedChain (bunchOfFLeChain L)) : L := fiberToFLe p.1 p.2

@[simp] lemma reconstructedToFLe_mk {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) (z : BunchFiber (bunchOfFLeChain L) u) :
    reconstructedToFLe L ⟨u, z⟩ = fiberToFLe u z := rfl

private abbrev skelOf {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L] := @bunchSkeletonOf L _ _

private abbrev grpOf {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L] := @bunchLayerGroupOf L _ _

private lemma fiberToFLe_himp_self {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) (z : BunchFiber (bunchOfFLeChain L) u) :
    fiberToFLe u z ⇨ fiberToFLe u z = (skelOf u : L) := by
  cases z with
  | grp x => exact (grpOf x).2.1
  | dot _ a =>
    exact FLeAlgebra.mul_mem_layerFiber (grpOf a.1).2.1
      (FLeAlgebra.rneg_mem_layerFiber (FLeAlgebra.himp_self_eq_of_isPosIdempotent (skelOf u).2))

/-- `reconstructedToFLe L` is surjective onto `L`. -/
theorem reconstructedToFLe_surjective (L : Type u) [FLeAlgebra L] [IsOddOrEvenFLeChain L] :
    Function.Surjective (reconstructedToFLe L) := by
  intro y
  let u : FLeAlgebra.Skeleton L := FLeAlgebra.localUnit y
  have hyu : y ⇨ y = u.1 := rfl
  by_cases hg : FLeAlgebra.inLayerGroup u y
  · exact ⟨⟨u, .grp ⟨y, hg⟩⟩, rfl⟩
  · have hu : FLeAlgebra.isKappaI u := by
      by_contra hnot; exact hg ((FLeAlgebra.inLayerGroup_iff_of_not_isKappaI hnot).mpr hyu)
    have hdot : FLeAlgebra.inDottedH u y := by
      by_contra hnot; exact hg ((FLeAlgebra.inLayerGroup_iff u y).mpr ⟨hyu, fun _ ↦ hnot⟩)
    obtain ⟨x₀, hx₀, hy_eq⟩ := (FLeAlgebra.inDottedH_iff u y).mp hdot
    exact ⟨⟨u, .dot hu ⟨⟨x₀, hx₀.inLayerGroup⟩, hx₀⟩⟩, hy_eq.symm⟩

private lemma fiberToFLe_le_iff {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) (z₁ z₂ : BunchFiber (bunchOfFLeChain L) u) :
    z₁ ≤ z₂ ↔ fiberToFLe u z₁ ≤ fiberToFLe u z₂ := by
  let _ := FLeAlgebra.toLinearOrder (L := L)
  cases z₁ with
  | grp x₁ =>
    cases z₂ with
    | grp x₂ => exact BunchFiber.grp_le_grp
    | dot hu₂ a₂ =>
      rw [fiberToFLe_grp, fiberToFLe_dot, BunchFiber.le_iff_gamma_lt_or_eq,
        BunchFiber.gamma_grp, BunchFiber.gamma_dot, BunchFiber.isGrp_grp, BunchFiber.isGrp_dot]
      simp only [Bool.true_eq_false, Bool.false_eq_true, and_false, or_false]
      have hcov : (⟨(grpOf a₂.1 : L) * FLeAlgebra.rneg (skelOf u : L), _⟩ :
          FLeAlgebra.LayerFiber L (skelOf u)) ⋖ ⟨(grpOf a₂.1 : L), (grpOf a₂.1).2.1⟩ :=
        FLeAlgebra.mul_rneg_covBy_of_inLayerH (u := skelOf u) hu₂ a₂.2
      exact Iff.rfl.trans <| @CovBy.lt_iff_le_left (FLeAlgebra.LayerFiber L (skelOf u))
        FLeAlgebra.LayerFiber.instLinearOrder _ _ hcov
        (⟨(grpOf x₁ : L), (grpOf x₁).2.1⟩ : FLeAlgebra.LayerFiber L (skelOf u))
  | dot hu₁ a₁ =>
    cases z₂ with
    | grp x₂ =>
      rw [fiberToFLe_dot, fiberToFLe_grp, BunchFiber.le_grp_iff, BunchFiber.gamma_dot]
      have hcoe : a₁.1 ≤ x₂ ↔ (grpOf a₁.1 : L) ≤ (grpOf x₂ : L) := Iff.rfl
      rw [hcoe]
      refine ⟨fun h ↦ ((_root_.ResiduatedLattice.mul_mono le_rfl
          (FLeAlgebra.rneg_le_one_of_one_le (skelOf u : L) (skelOf u).2.1)).trans_eq
          (mul_one _)).trans h, fun h ↦ ?_⟩
      have hcl := FLeAlgebra.layerCl_mono (skelOf u) h
      rwa [FLeAlgebra.layerCl_mul_rneg_eq_of_inLayerH (u := skelOf u) hu₁ a₁.2,
        ((FLeAlgebra.inLayerGroup_iff_of_isKappaI (u := skelOf u) hu₁).mp (grpOf x₂).2).2] at hcl
    | dot hu₂ a₂ =>
      obtain rfl : hu₁ = hu₂ := Subsingleton.elim hu₁ hu₂
      rw [fiberToFLe_dot, fiberToFLe_dot]
      have hle_fib : (BunchFiber.dot hu₁ a₁ : BunchFiber (bunchOfFLeChain L) u) ≤
          BunchFiber.dot hu₁ a₂ ↔ (grpOf a₁.1 : L) ≤ (grpOf a₂.1 : L) := by
        rw [BunchFiber.le_iff_gamma_lt_or_eq]
        simp only [BunchFiber.gamma_dot, BunchFiber.isGrp_dot, Bool.false_eq_true, or_false,
          and_true, ← le_iff_lt_or_eq]
        exact Iff.rfl
      rw [hle_fib]
      refine ⟨fun h ↦ _root_.ResiduatedLattice.mul_mono h le_rfl, fun h ↦ ?_⟩
      have hcl := FLeAlgebra.layerCl_mono (skelOf u) h
      rwa [FLeAlgebra.layerCl_mul_rneg_eq_of_inLayerH (u := skelOf u) hu₁ a₁.2,
        FLeAlgebra.layerCl_mul_rneg_eq_of_inLayerH (u := skelOf u) hu₁ a₂.2] at hcl

private lemma fiberToFLe_lt_iff {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) (z₁ z₂ : BunchFiber (bunchOfFLeChain L) u) :
    z₁ < z₂ ↔ fiberToFLe u z₁ < fiberToFLe u z₂ :=
  lt_iff_lt_of_le_iff_le' (fiberToFLe_le_iff u z₂ z₁) (fiberToFLe_le_iff u z₁ z₂)

private lemma fiberToFLe_rho_of_lt {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    {u v : (bunchOfFLeChain L).Skeleton} (huv : u < v) (z : BunchFiber (bunchOfFLeChain L) u) :
    fiberToFLe v (ReconstructedChain.rho v (⟨u, z⟩ : ReconstructedChain (bunchOfFLeChain L))) =
      (skelOf v : L) * fiberToFLe u z := by
  have huv' : skelOf u < skelOf v := huv
  rw [ReconstructedChain.rho_of_lt (x := (⟨u, z⟩ : ReconstructedChain (bunchOfFLeChain L))) huv,
    fiberToFLe_grp]
  cases z with
  | grp x => rfl
  | dot hu a =>
    rw [fiberToFLe_dot]
    change (skelOf v : L) * (grpOf a.1 : L) =
      (skelOf v : L) * ((grpOf a.1 : L) * FLeAlgebra.rneg (skelOf u : L))
    rw [mul_left_comm (skelOf v : L) (grpOf a.1 : L) (FLeAlgebra.rneg (skelOf u : L)),
      mul_comm (skelOf v : L) (FLeAlgebra.rneg (skelOf u : L)),
      FLeAlgebra.rneg_mul_of_isPosIdempotent_lt (skelOf u).2 (skelOf v).2 huv', mul_comm]

private lemma lt_mul_of_layerFiber_lt {L : Type*} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    {u v : FLeAlgebra.Skeleton L} (huv : u < v) {y : L} (hy : y ⇨ y = (u : L)) :
    y < (v : L) * y := by
  have hle : y ≤ (v : L) * y := by
    simpa only [one_mul] using _root_.ResiduatedLattice.mul_mono v.2.1 le_rfl
  refine lt_of_le_of_ne hle fun heq ↦ huv.not_ge ?_
  have hmul : y * (v : L) ≤ y := by rw [mul_comm]; exact heq.symm.le
  exact (CommResiduatedLattice.mul_le_iff_le_himp.mp hmul).trans_eq hy

private lemma lt_iff_mul_le_of_layerFiber_lt {L : Type*} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    {u v : FLeAlgebra.Skeleton L} (huv : u < v) {y w : L}
    (hy : y ⇨ y = (u : L)) (hw : w ⇨ w = (v : L)) :
    y < w ↔ (v : L) * y ≤ w :=
  ⟨fun hyw ↦ (_root_.ResiduatedLattice.mul_mono le_rfl hyw.le).trans_eq
    (FLeAlgebra.self_mul_of_mem_layerFiber hw),
   fun hvyw ↦ (lt_mul_of_layerFiber_lt huv hy).trans_le hvyw⟩

private lemma reconstructedToFLe_lt_iff {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (p₁ p₂ : ReconstructedChain (bunchOfFLeChain L)) :
    p₁ < p₂ ↔ reconstructedToFLe L p₁ < reconstructedToFLe L p₂ := by
  rcases p₁ with ⟨u, z₁⟩; rcases p₂ with ⟨v, z₂⟩
  rw [reconstructedToFLe_mk, reconstructedToFLe_mk]
  rcases lt_trichotomy u v with huv | huv | hvu
  · rw [ReconstructedChain.lt_def]; dsimp only
    rw [max_eq_right huv.le, ReconstructedChain.rho_self (x := (⟨v, z₂⟩ : ReconstructedChain _))]
    simp only [huv, and_true, ← le_iff_lt_or_eq]
    rw [fiberToFLe_le_iff v, fiberToFLe_rho_of_lt huv]
    exact (lt_iff_mul_le_of_layerFiber_lt (u := skelOf u) (v := skelOf v) huv
      (fiberToFLe_himp_self u z₁) (fiberToFLe_himp_self v z₂)).symm
  · subst huv; exact ReconstructedChain.lt_mk_same.trans (fiberToFLe_lt_iff u z₁ z₂)
  · let _ := FLeAlgebra.toLinearOrder (L := L)
    have hne : fiberToFLe u z₁ ≠ fiberToFLe v z₂ := fun h ↦ (hvu : skelOf v < skelOf u).ne' <|
      FLeAlgebra.Skeleton.ext <|
        (fiberToFLe_himp_self u z₁).symm.trans (by rw [h]; exact fiberToFLe_himp_self v z₂)
    rw [ReconstructedChain.lt_def]; dsimp only
    rw [max_eq_left hvu.le, ReconstructedChain.rho_self (x := (⟨u, z₁⟩ : ReconstructedChain _))]
    simp only [hvu.not_gt, and_false, or_false]
    rw [fiberToFLe_lt_iff u, fiberToFLe_rho_of_lt hvu, ← not_le]
    exact (not_congr (lt_iff_mul_le_of_layerFiber_lt (u := skelOf v) (v := skelOf u) hvu
      (fiberToFLe_himp_self v z₂) (fiberToFLe_himp_self u z₁)).symm).trans
      ⟨fun h ↦ (lt_trichotomy _ _).resolve_right (fun h2 ↦ h2.elim hne h), lt_asymm⟩

/-- `reconstructedToFLe L` preserves and reflects the order `≤`. -/
theorem reconstructedToFLe_le_iff {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (p₁ p₂ : ReconstructedChain (bunchOfFLeChain L)) :
    p₁ ≤ p₂ ↔ reconstructedToFLe L p₁ ≤ reconstructedToFLe L p₂ := by
  let _ := FLeAlgebra.toLinearOrder (L := L)
  rw [← not_lt, ← not_lt, reconstructedToFLe_lt_iff]

private lemma layerCl_fiberToFLe {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    {u : (bunchOfFLeChain L).Skeleton} (hu : (bunchOfFLeChain L).isKappaI u)
    (z : BunchFiber (bunchOfFLeChain L) u) :
    FLeAlgebra.layerCl (skelOf u) (fiberToFLe u z) = (grpOf z.gamma : L) := by
  cases z with
  | grp x =>
    rw [fiberToFLe_grp, BunchFiber.gamma_grp]
    exact ((FLeAlgebra.inLayerGroup_iff_of_isKappaI (u := skelOf u) hu).mp (grpOf x).2).2
  | dot _ a =>
    rw [fiberToFLe_dot, BunchFiber.gamma_dot]
    exact FLeAlgebra.layerCl_mul_rneg_eq_of_inLayerH (u := skelOf u) hu a.2

private lemma fiberToFLe_mul_rneg_eq_of_not_inH {L : Type u} [FLeAlgebra L]
    [IsOddOrEvenFLeChain L] {u : (bunchOfFLeChain L).Skeleton}
    (hu : (bunchOfFLeChain L).isKappaI u)
    (z : BunchFiber (bunchOfFLeChain L) u) (hin : BunchFiber.inH hu z = false) :
    fiberToFLe u z * FLeAlgebra.rneg (skelOf u : L) = fiberToFLe u z := by
  cases z with
  | grp x =>
    rw [BunchFiber.inH_grp, (bunchOfFLeChain L).memSubgroupDec_eq_false u hu x] at hin
    rw [fiberToFLe_grp]; by_contra hne
    have hle : (grpOf x : L) * FLeAlgebra.rneg (skelOf u : L) ≤ (grpOf x : L) :=
      (_root_.ResiduatedLattice.mul_mono le_rfl
        (FLeAlgebra.rneg_le_one_of_one_le (skelOf u : L) (skelOf u).2.1)).trans_eq (mul_one _)
    exact hin ⟨(grpOf x).2.1, lt_of_le_of_ne hle hne⟩
  | dot _ a =>
    have hu1 : FLeAlgebra.rneg (skelOf u : L) * FLeAlgebra.rneg (skelOf u : L) =
        FLeAlgebra.rneg (skelOf u : L) := hu.1
    rw [fiberToFLe_dot, mul_assoc, hu1]

private lemma fiberToFLe_mul {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : (bunchOfFLeChain L).Skeleton) (z₁ z₂ : BunchFiber (bunchOfFLeChain L) u) :
    fiberToFLe u (BunchFiber.mul z₁ z₂) = fiberToFLe u z₁ * fiberToFLe u z₂ := by
  by_cases hu : (bunchOfFLeChain L).isKappaI u
  · have hu' : FLeAlgebra.isKappaI (skelOf u) := hu
    set y₁ := fiberToFLe u z₁; set y₂ := fiberToFLe u z₂
    have hy1_fib : y₁ ⇨ y₁ = (skelOf u).1 := fiberToFLe_himp_self u z₁
    have hy2_fib : y₂ ⇨ y₂ = (skelOf u).1 := fiberToFLe_himp_self u z₂
    have hcl_eq : (grpOf (z₁.gamma * z₂.gamma) : L) = FLeAlgebra.layerCl (skelOf u) (y₁ * y₂) := by
      change ((grpOf z₁.gamma * grpOf z₂.gamma : FLeAlgebra.LayerGroup L (skelOf u)) : L) = _
      rw [FLeAlgebra.LayerGroup.coe_mul_of_isKappaI hu',
        ← layerCl_fiberToFLe hu z₁, ← layerCl_fiberToFLe hu z₂, FLeAlgebra.layerCl_mul_layerCl]
    by_cases hmem : z₁.gamma * z₂.gamma ∈ (bunchOfFLeChain L).subgroup u hu
    · cases hin : BunchFiber.inH hu z₁ && BunchFiber.inH hu z₂
      · rw [BunchFiber.mul_eq_dot_of_not_inH hu hmem hin, fiberToFLe_dot]
        change (grpOf (z₁.gamma * z₂.gamma) : L) * FLeAlgebra.rneg (skelOf u : L) = y₁ * y₂
        rw [hcl_eq, FLeAlgebra.layerCl_mul_rneg_eq (skelOf u) (y₁ * y₂)]
        rcases Bool.and_eq_false_iff.mp hin with h1 | h2
        · rw [mul_right_comm, fiberToFLe_mul_rneg_eq_of_not_inH hu z₁ h1]
        · rw [mul_assoc, fiberToFLe_mul_rneg_eq_of_not_inH hu z₂ h2]
      · rw [BunchFiber.mul_eq_grp_of_inH hu hmem hin, fiberToFLe_grp, hcl_eq]
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hin
        obtain ⟨hgrp1, hm1⟩ := (BunchFiber.inH_eq_true hu z₁).mp h1
        obtain ⟨hgrp2, hm2⟩ := (BunchFiber.inH_eq_true hu z₂).mp h2
        cases z₁ with
        | dot _ _ => simp at hgrp1
        | grp x₁ =>
          cases z₂ with
          | dot _ _ => simp at hgrp2
          | grp x₂ =>
            have hx1 : FLeAlgebra.inLayerH (skelOf u) (grpOf x₁ : L) := hm1
            have hx2 : FLeAlgebra.inLayerH (skelOf u) (grpOf x₂ : L) := hm2
            obtain ⟨_, x₁', hx₁', hxx₁'⟩ :=
              (FLeAlgebra.inLayerH_iff_exists_mul_eq_self_of_isKappaI hu').mp hx1
            obtain ⟨_, x₂', hx₂', hxx₂'⟩ :=
              (FLeAlgebra.inLayerH_iff_exists_mul_eq_self_of_isKappaI hu').mp hx2
            have hxy : FLeAlgebra.inLayerH (skelOf u) ((grpOf x₁ : L) * (grpOf x₂ : L)) :=
              (FLeAlgebra.inLayerH_iff_exists_mul_eq_self_of_isKappaI hu').mpr
                ⟨FLeAlgebra.mul_mem_layerFiber hx1.1 hx2.1, x₂' * x₁',
                  FLeAlgebra.mul_mem_layerFiber hx₂' hx₁', by
                    calc ((grpOf x₁ : L) * (grpOf x₂ : L)) * (x₂' * x₁')
                        = (grpOf x₁ : L) * (((grpOf x₂ : L) * x₂') * x₁') := by
                          rw [mul_assoc, mul_assoc (grpOf x₂ : L) x₂' x₁']
                      _ = ((grpOf x₁ : L) * x₁') * (skelOf u).1 := by
                          rw [hxx₂', mul_comm (skelOf u).1 x₁', ← mul_assoc]
                      _ = (skelOf u).1 := by rw [hxx₁', (skelOf u).2.2]⟩
            exact FLeAlgebra.layerCl_eq_self_of_inLayerH hu'.2 hxy
    · rw [BunchFiber.mul_eq_grp_of_notMem hu hmem, fiberToFLe_grp, hcl_eq]; by_contra hne
      obtain ⟨w, hw, hyw⟩ := (FLeAlgebra.inDottedH_iff_layerCl_ne hu'
        (FLeAlgebra.mul_mem_layerFiber hy1_fib hy2_fib)).mpr hne
      have hweq : w = FLeAlgebra.layerCl (skelOf u) (y₁ * y₂) := by
        rw [hyw, FLeAlgebra.layerCl_mul_rneg_eq_of_inLayerH hu' hw]
      apply hmem
      change FLeAlgebra.inLayerH (skelOf u) (grpOf (z₁.gamma * z₂.gamma) : L)
      rw [hcl_eq, ← hweq]; exact hw
  · cases z₁ with
    | dot hu₁ _ => exact absurd hu₁ hu
    | grp x₁ =>
      cases z₂ with
      | dot hu₂ _ => exact absurd hu₂ hu
      | grp x₂ =>
        rw [BunchFiber.mul_grp_of_not_isKappaI hu, fiberToFLe_grp, fiberToFLe_grp, fiberToFLe_grp]
        exact FLeAlgebra.LayerGroup.coe_mul_of_not_isKappaI (u := skelOf u) hu
          (grpOf x₁) (grpOf x₂)

private lemma reconstructedToFLe_mul_lt {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    {u v : (bunchOfFLeChain L).Skeleton} (huv : u < v)
    (z₁ : BunchFiber (bunchOfFLeChain L) u) (z₂ : BunchFiber (bunchOfFLeChain L) v) :
    reconstructedToFLe L ((⟨u, z₁⟩ : ReconstructedChain (bunchOfFLeChain L)) * ⟨v, z₂⟩) =
      fiberToFLe u z₁ * fiberToFLe v z₂ := by
  rw [ReconstructedChain.mul_def]; dsimp only
  rw [max_eq_right huv.le, ReconstructedChain.rho_self (x := (⟨v, z₂⟩ : ReconstructedChain _)),
    reconstructedToFLe_mk, fiberToFLe_mul, fiberToFLe_rho_of_lt huv,
    mul_comm (skelOf v : L) (fiberToFLe u z₁), mul_assoc,
    FLeAlgebra.self_mul_of_mem_layerFiber (fiberToFLe_himp_self v z₂)]

/-- `reconstructedToFLe L` preserves multiplication. -/
theorem reconstructedToFLe_mul {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (p₁ p₂ : ReconstructedChain (bunchOfFLeChain L)) :
    reconstructedToFLe L (p₁ * p₂) = reconstructedToFLe L p₁ * reconstructedToFLe L p₂ := by
  rcases p₁ with ⟨u, z₁⟩; rcases p₂ with ⟨v, z₂⟩
  rcases lt_trichotomy u v with huv | huv | hvu
  · exact reconstructedToFLe_mul_lt huv z₁ z₂
  · subst huv
    rw [ReconstructedChain.mul_of_eq, reconstructedToFLe_mk, reconstructedToFLe_mk,
      reconstructedToFLe_mk]
    exact fiberToFLe_mul u z₁ z₂
  · rw [ReconstructedChain.mul_comm (⟨u, z₁⟩ : ReconstructedChain (bunchOfFLeChain L)) ⟨v, z₂⟩,
      mul_comm (reconstructedToFLe L ⟨u, z₁⟩) (reconstructedToFLe L ⟨v, z₂⟩)]
    exact reconstructedToFLe_mul_lt hvu z₂ z₁

/-- `reconstructedToFLe L` preserves `falsum`. -/
theorem reconstructedToFLe_falsum {L : Type u} [FLeAlgebra L] [IsOddOrEvenFLeChain L] :
    reconstructedToFLe L (FLeAlgebra.falsum : ReconstructedChain (bunchOfFLeChain L)) =
      FLeAlgebra.falsum := by
  let b : (bunchOfFLeChain L).Skeleton := ⊥
  change fiberToFLe b (BunchFiber.rneg (.grp (1 : (bunchOfFLeChain L).Group b))) = FLeAlgebra.falsum
  rcases (bunchOfFLeChain L).partition_cover b with ho | hj | hi
  · rw [BunchFiber.rneg_of_isKappaO ho, BunchFiber.gamma_grp, inv_one, fiberToFLe_grp]
    exact (ho.2 : (FLeAlgebra.falsum : L) = 1).symm
  · have := (bunchOfFLeChain L).kappaJ_discrete b hj
    let hj' : FLeAlgebra.isKappaJ (⊥ : FLeAlgebra.Skeleton L) := hj
    rw [BunchFiber.rneg_of_isKappaJ hj, BunchFiber.gamma_grp, inv_one, fiberToFLe_grp]
    have hlo : bunchLayerGroupOf (lowerNeighbor (1 : (bunchOfFLeChain L).Group b)) =
        FLeAlgebra.rnegLayer (⊥ : FLeAlgebra.Skeleton L) hj' :=
      FLeAlgebra.lowerNeighbor_one_layerGroup (u := (⊥ : FLeAlgebra.Skeleton L)) hj'
    exact (congrArg (fun z : FLeAlgebra.LayerGroup L ⊥ ↦ (z : L)) hlo).trans
      (by rw [FLeAlgebra.coe_rnegLayer, FLeAlgebra.Skeleton.bot_val, FLeAlgebra.rneg_one])
  · change (bunchOfFLeChain L).isKappaI b at hi
    rw [BunchFiber.rneg_grp_of_isKappaI_mem hi ((bunchOfFLeChain L).subgroup b hi).one_mem,
      fiberToFLe_dot]
    have h1 : (bunchLayerGroupOf (1 : (bunchOfFLeChain L).Group b)⁻¹ : L) = 1 := by
      rw [inv_one]; rfl
    have hb : (bunchSkeletonOf b : L) = 1 := rfl
    rw [h1, hb, one_mul, FLeAlgebra.rneg_one]

/-- Canonical $\mathbf{FL}_e$-algebra isomorphism `ReconstructedChain (bunchOfFLeChain L) ≃ L`
for any odd or even involutive $\mathbf{FL}_e$-chain `L`. -/
@[expose] noncomputable def reconstructedOfBunchIso (L : Type u) [FLeAlgebra L]
    [IsOddOrEvenFLeChain L] :
    FLeIso (ReconstructedChain (bunchOfFLeChain L)) L where
  toEquiv := Equiv.ofBijective (reconstructedToFLe L)
    ⟨fun p₁ p₂ h ↦ le_antisymm ((reconstructedToFLe_le_iff p₁ p₂).mpr h.le)
      ((reconstructedToFLe_le_iff p₂ p₁).mpr h.ge), reconstructedToFLe_surjective L⟩
  map_le_map_iff' {p₁ p₂} := (reconstructedToFLe_le_iff p₁ p₂).symm
  map_mul' := reconstructedToFLe_mul
  map_himp' p₁ p₂ := by
    change reconstructedToFLe L (p₁ ⇨ p₂) = reconstructedToFLe L p₁ ⇨ reconstructedToFLe L p₂
    refine le_antisymm (CommResiduatedLattice.mul_le_iff_le_himp.mp ?_) ?_
    · rw [← reconstructedToFLe_mul, ← reconstructedToFLe_le_iff]
      exact CommResiduatedLattice.mul_himp_le p₁ p₂
    · obtain ⟨q, hq⟩ := reconstructedToFLe_surjective L
        (reconstructedToFLe L p₁ ⇨ reconstructedToFLe L p₂)
      rw [← hq, ← reconstructedToFLe_le_iff]
      apply CommResiduatedLattice.mul_le_iff_le_himp.mp
      rw [reconstructedToFLe_le_iff, reconstructedToFLe_mul, hq]
      exact CommResiduatedLattice.mul_himp_le (reconstructedToFLe L p₁) (reconstructedToFLe L p₂)
  map_one' := rfl
  map_falsum' := reconstructedToFLe_falsum

@[simp] lemma reconstructedOfBunchIso_apply_grp (L : Type u) [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : FLeAlgebra.Skeleton L) (x : FLeAlgebra.LayerGroup L u) :
    reconstructedOfBunchIso L ⟨u, .grp x⟩ = (x : L) := rfl

@[simp] lemma reconstructedOfBunchIso_apply_dot (L : Type u) [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : FLeAlgebra.Skeleton L) (hu : FLeAlgebra.isKappaI u) (a : FLeAlgebra.layerSubgroup u hu) :
    reconstructedOfBunchIso L ⟨u, .dot hu a⟩ = (a.1 : L) * FLeAlgebra.rneg (u : L) := rfl

@[simp] lemma reconstructedOfBunchIso_symm_grp (L : Type u) [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : FLeAlgebra.Skeleton L) (x : FLeAlgebra.LayerGroup L u) :
    (reconstructedOfBunchIso L).symm (x : L) = ⟨u, .grp x⟩ := by
  rw [← reconstructedOfBunchIso_apply_grp L u x, (reconstructedOfBunchIso L).symm_apply_apply]

@[simp] lemma reconstructedOfBunchIso_symm_skeleton (L : Type u) [FLeAlgebra L]
    [IsOddOrEvenFLeChain L] (u : FLeAlgebra.Skeleton L) :
    (reconstructedOfBunchIso L).symm (u : L) = ⟨u, .grp (1 : FLeAlgebra.LayerGroup L u)⟩ :=
  reconstructedOfBunchIso_symm_grp L u 1

@[simp] lemma reconstructed_grp_mul_rneg_one {G : LayerGroupBunch.{u, v}} {s : G.Skeleton}
    (hs : G.isKappaI s) (a : G.subgroup s hs) :
    (⟨s, .grp a.1⟩ : ReconstructedChain G) * ReconstructedChain.rneg ⟨s, .grp 1⟩ =
      ⟨s, .dot hs a⟩ := reconstructed_grp_mul_rneg_one_of_mem hs a.2

lemma reconstructedOfBunchIso_symm_dot (L : Type u) [FLeAlgebra L] [IsOddOrEvenFLeChain L]
    (u : FLeAlgebra.Skeleton L) (hu : FLeAlgebra.isKappaI u) (a : FLeAlgebra.layerSubgroup u hu) :
    (reconstructedOfBunchIso L).symm ((a.1 : L) * FLeAlgebra.rneg (u : L)) = ⟨u, .dot hu a⟩ := by
  rw [← reconstructedOfBunchIso_apply_dot L u hu a, (reconstructedOfBunchIso L).symm_apply_apply]
end ReconstructedOfBunch

/-! ### Section 5: Stored-Copy Bunch Variant -/

/-- Stored-copy variant of `LayerGroupBunch` explicitly storing a type `dottedCopy u hu` for each
`u ∈ κ_I` together with an equivalence `dottedEquiv u hu : subgroup u hu ≃ dottedCopy u hu`. -/
structure StoredLayerGroupBunch extends LayerGroupBunch.{u, v} where
  /-- Explicit stored type for the dotted copy on each $\kappa_I$-layer. -/
  dottedCopy : ∀ u, u ∈ kappaI → Type v
  /-- Canonical equivalence identifying `subgroup u hu` with `dottedCopy u hu`. -/
  dottedEquiv : ∀ u (hu : u ∈ kappaI), subgroup u hu ≃ dottedCopy u hu

namespace StoredLayerGroupBunch
/-- Stored-copy fiber over `u : G.Skeleton`, consisting of principal group elements `.grp x` for
`x : G.Group u` and stored dotted elements `.dot hu d` when `hu : G.isKappaI u` and
`d : G.dottedCopy u hu`. -/
inductive Fiber (G : StoredLayerGroupBunch.{u, v}) (u : G.Skeleton) : Type v
  /-- Principal group copy in the stored fiber over `u`. -/
  | grp (x : G.Group u) : Fiber G u
  /-- Stored lower copy in `G.dottedCopy u hu` when `u ∈ κ_I`. -/
  | dot (hu : G.isKappaI u) (d : G.dottedCopy u hu) : Fiber G u

/-- Fiber equivalence on a $\kappa_I$-layer between `G.Group u ⊕ G.dottedCopy u hu` and
`BunchFiber G.toLayerGroupBunch u`. -/
@[expose] def fiberEquivOfIsKappaI (G : StoredLayerGroupBunch.{u, v}) (u : G.Skeleton)
    (hu : G.isKappaI u) : G.Group u ⊕ G.dottedCopy u hu ≃ BunchFiber G.toLayerGroupBunch u where
  toFun | .inl x => .grp x | .inr d => .dot hu ((G.dottedEquiv u hu).symm d)
  invFun | .grp x => .inl x | .dot hu' a => .inr (G.dottedEquiv u hu (Subsingleton.elim hu hu' ▸ a))
  left_inv | .inl _ => rfl | .inr d => congrArg Sum.inr ((G.dottedEquiv u hu).apply_symm_apply d)
  right_inv
    | .grp _ => rfl
    | .dot hu' _ => Subsingleton.elim hu hu' ▸
        congrArg (BunchFiber.dot hu) ((G.dottedEquiv u hu).symm_apply_apply _)

/-- Fiber equivalence on a non-$\kappa_I$-layer between `G.Group u` and
`BunchFiber G.toLayerGroupBunch u`. -/
@[expose] def fiberEquivOfNotIsKappaI (G : StoredLayerGroupBunch.{u, v}) (u : G.Skeleton)
    (hnu : ¬ G.isKappaI u) : G.Group u ≃ BunchFiber G.toLayerGroupBunch u where
  toFun x := .grp x
  invFun | .grp x => x | .dot hu' _ => False.elim (hnu hu')
  left_inv _ := rfl
  right_inv | .grp _ => rfl | .dot hu' _ => False.elim (hnu hu')

/-- Fiberwise equivalence between `G.Fiber u` and `BunchFiber G.toLayerGroupBunch u`. -/
@[expose] def fiberEquiv (G : StoredLayerGroupBunch.{u, v}) (u : G.Skeleton) :
    G.Fiber u ≃ BunchFiber G.toLayerGroupBunch u where
  toFun | .grp x => .grp x | .dot hu d => .dot hu ((G.dottedEquiv u hu).symm d)
  invFun | .grp x => .grp x | .dot hu a => .dot hu (G.dottedEquiv u hu a)
  left_inv
    | .grp _ => rfl
    | .dot hu d => congrArg (Fiber.dot hu) ((G.dottedEquiv u hu).apply_symm_apply d)
  right_inv
    | .grp _ => rfl
    | .dot hu a => congrArg (BunchFiber.dot hu) ((G.dottedEquiv u hu).symm_apply_apply a)

/-- Canonical equivalence between the stored-copy disjoint union carrier `Σ u, G.Fiber u` and
`ReconstructedChain G.toLayerGroupBunch`. -/
@[expose] def equivReconstructed (G : StoredLayerGroupBunch.{u, v}) :
    (Σ u : G.Skeleton, G.Fiber u) ≃ ReconstructedChain G.toLayerGroupBunch :=
  Equiv.sigmaCongrRight G.fiberEquiv

@[simp] lemma equivReconstructed_grp (G : StoredLayerGroupBunch.{u, v})
    (u : G.Skeleton) (x : G.Group u) : G.equivReconstructed ⟨u, .grp x⟩ = ⟨u, .grp x⟩ := rfl

@[simp] lemma equivReconstructed_dot (G : StoredLayerGroupBunch.{u, v})
    (u : G.Skeleton) (hu : G.isKappaI u) (d : G.dottedCopy u hu) :
    G.equivReconstructed ⟨u, .dot hu d⟩ = ⟨u, .dot hu ((G.dottedEquiv u hu).symm d)⟩ := rfl

@[simp] lemma equivReconstructed_symm_grp (G : StoredLayerGroupBunch.{u, v})
    (u : G.Skeleton) (x : G.Group u) : G.equivReconstructed.symm ⟨u, .grp x⟩ = ⟨u, .grp x⟩ := rfl

@[simp] lemma equivReconstructed_symm_dot (G : StoredLayerGroupBunch.{u, v})
    (u : G.Skeleton) (hu : G.isKappaI u) (a : G.subgroup u hu) :
    G.equivReconstructed.symm ⟨u, .dot hu a⟩ = ⟨u, .dot hu (G.dottedEquiv u hu a)⟩ := rfl
end StoredLayerGroupBunch
end ResiduatedLattice

end PaperLib
