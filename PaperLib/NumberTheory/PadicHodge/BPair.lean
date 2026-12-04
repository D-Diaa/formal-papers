/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.Idempotents

import Mathlib.Algebra.Ring.Action.End

/-!
# Berger's $B$-Pairs, Partial de Rhamness, and Bloch–Kato Subspaces

Under standard Lean axioms, algebraic foundations for Berger's $B$-pairs over arbitrary groups
$G$, commutative
period rings $(B_e, B_{\mathrm{dR}}^+, B_{\mathrm{dR}})$ with semilinear $G$-actions, and
$G$-invariant complete orthogonal idempotent decompositions.

## Main declarations

* **Core $B$-pairs**: `PadicHodge.BPair`, `PadicHodge.BPair.actLattice`,
  `PadicHodge.BPair.toBdRBaseChange`, `PadicHodge.BPair.surjective_toBdRBaseChange`,
  `PadicHodge.BPair.trivial`, `PadicHodge.BPair.Hom`, `PadicHodge.BPair.Hom.IsStrict`,
  `PadicHodge.BPair.Equiv`, `PadicHodge.BPair.IsShortExact`.
* **Idempotent components & lattice twists**: `PadicHodge.BPair.compSubmodule`,
  `PadicHodge.BPair.compLattice`, `PadicHodge.BPair.isInternal_compSubmodule`,
  `PadicHodge.BPair.isInternal_compLattice`, `PadicHodge.BPair.twistedCompLattice`,
  `PadicHodge.BPair.latticeTwist`, `PadicHodge.BPair.latticeTwistHom`,
  `PadicHodge.BPair.latticeTwistCokerEquiv`.
* **Partial de Rhamness**: `PadicHodge.BPair.compInvariants`,
  `PadicHodge.BPair.compInvariantsSubmodule`, `PadicHodge.BPair.compComparisonMap`,
  `PadicHodge.IsDeRhamAt`, `PadicHodge.IsDeRhamOn`,
  `PadicHodge.isDeRhamAt_iff_surjective_compComparisonMap`,
  `PadicHodge.BPair.Equiv.isDeRhamAt_iff`, `PadicHodge.isDeRhamAt_iff_span_subring`,
  `PadicHodge.isDeRhamAt_latticeTwist_iff`.
* **2-term complex & Bloch–Kato subspaces**: `PadicHodge.BPair.diffMap`,
  `PadicHodge.BPair.IsShortExact.exact_ker_diffMap`, `PadicHodge.blochKatoH1e`,
  `PadicHodge.blochKatoH1gOn`, `PadicHodge.blochKatoH1g`.
* **Perfect-pairing orthogonality**: `PadicHodge.pairingOrthRight`, `PadicHodge.pairingOrthLeft`,
  `PadicHodge.finrank_orthogonal_add`, `PadicHodge.pairingOrthLeft_pairingOrthRight`,
  `PadicHodge.pairingQuotOrth`, `PadicHodge.isPerfPair_pairingQuotOrth`,
  `PadicHodge.adjointInducedPairing`, `PadicHodge.isPerfPair_adjointInducedPairing`.
* **Witnesses**: `PadicHodge.exists_isDeRhamAt_rat_witness`,
  `PadicHodge.exists_not_isDeRhamAt_rat_witness`,
  `PadicHodge.exists_partial_isDeRhamOn_rat_witness`.
-/

@[expose] public section

open scoped TensorProduct

namespace PadicHodge

/-! ### 1. Berger's $B$-pairs, morphisms, equivalences, and exact sequences -/

/-- A Berger **$B$-pair** for a group `G` and period rings `(Be, BdRPlus, BdR)` on carriers
`We` (a `Be`-module) and `WdR` (a `BdR`-module), bundling semilinear `G`-actions on `We` and
`WdR`, a `G`-equivariant `Be`-linear comparison map `We → WdR` whose `BdR`-span is `⊤`, and a
`G`-stable `BdRPlus`-submodule lattice `lattice ≤ WdR` whose `BdR`-span is `⊤`. -/
@[ext]
structure BPair (G Be BdRPlus BdR We WdR : Type*) [Group G]
    [CommRing Be] [CommRing BdRPlus] [CommRing BdR]
    [MulSemiringAction G Be] [MulSemiringAction G BdRPlus] [MulSemiringAction G BdR]
    [Algebra Be BdR] [Algebra BdRPlus BdR]
    [AddCommGroup We] [Module Be We]
    [AddCommGroup WdR] [Module Be WdR] [Module BdRPlus WdR] [Module BdR WdR]
    [IsScalarTower Be BdR WdR] [IsScalarTower BdRPlus BdR WdR] where
  /-- The semilinear `G`-action on `We` as a group homomorphism into `AddMonoid.End We`. -/
  actWe : G →* AddMonoid.End We
  /-- Semilinearity of `actWe` over `Be`. -/
  actWe_smul : ∀ (g : G) (b : Be) (x : We), actWe g (b • x) = (g • b) • actWe g x
  /-- The semilinear `G`-action on `WdR` as a group homomorphism into `AddMonoid.End WdR`. -/
  actWdR : G →* AddMonoid.End WdR
  /-- Semilinearity of `actWdR` over `BdR`. -/
  actWdR_smul : ∀ (g : G) (b : BdR) (x : WdR), actWdR g (b • x) = (g • b) • actWdR g x
  /-- The `Be`-linear comparison map `We → WdR`. -/
  toBdR : We →ₗ[Be] WdR
  /-- `G`-equivariance of `toBdR`. -/
  toBdR_act : ∀ (g : G) (x : We), toBdR (actWe g x) = actWdR g (toBdR x)
  /-- The image of `toBdR` generates `WdR` over `BdR`. -/
  span_toBdR : Submodule.span BdR (Set.range toBdR) = ⊤
  /-- The `G`-stable `BdRPlus`-submodule lattice `W_{dR}^+ ≤ W_{dR}`. -/
  lattice : Submodule BdRPlus WdR
  /-- `G`-stability of `lattice`. -/
  actWdR_mem_lattice : ∀ (g : G) {x : WdR}, x ∈ lattice → actWdR g x ∈ lattice
  /-- `lattice` generates `WdR` over `BdR`. -/
  span_lattice : Submodule.span BdR (lattice : Set WdR) = ⊤

section BPairTheory

variable {G Be BdRPlus BdR We WdR : Type*} [Group G]
  [CommRing Be] [CommRing BdRPlus] [CommRing BdR]
  [MulSemiringAction G Be] [MulSemiringAction G BdRPlus] [MulSemiringAction G BdR]
  [Algebra Be BdR] [Algebra BdRPlus BdR]
  [AddCommGroup We] [Module Be We]
  [AddCommGroup WdR] [Module Be WdR] [Module BdRPlus WdR] [Module BdR WdR]
  [IsScalarTower Be BdR WdR] [IsScalarTower BdRPlus BdR WdR]

namespace BPair

/-- The induced `G`-action on `W.lattice` as a homomorphism `G →* AddMonoid.End W.lattice`. -/
def actLattice (W : BPair G Be BdRPlus BdR We WdR) : G →* AddMonoid.End W.lattice where
  toFun g :=
    { toFun := fun x ↦ ⟨W.actWdR g x.1, W.actWdR_mem_lattice g x.2⟩
      map_zero' := Subtype.ext (map_zero (W.actWdR g))
      map_add' := fun x y ↦ Subtype.ext (map_add (W.actWdR g) x.1 y.1) }
  map_one' := by ext x; change W.actWdR 1 x.1 = x.1; rw [map_one]; rfl
  map_mul' g h := by
    ext x; change W.actWdR (g * h) x.1 = W.actWdR g (W.actWdR h x.1); rw [map_mul]; rfl

@[simp, grind =]
theorem actLattice_apply_coe (W : BPair G Be BdRPlus BdR We WdR) (g : G) (x : W.lattice) :
    (W.actLattice g x : WdR) = W.actWdR g x.1 := rfl

/-- Under `SMulDistribClass G BdRPlus BdR`, `actWdR` is semilinear over `BdRPlus`. -/
theorem actWdR_smul_plus [SMulDistribClass G BdRPlus BdR]
    (W : BPair G Be BdRPlus BdR We WdR) (g : G) (r : BdRPlus) (x : WdR) :
    W.actWdR g (r • x) = (g • r) • W.actWdR g x := by
  rw [← algebraMap_smul BdR r x, W.actWdR_smul, ← algebraMap.smul', algebraMap_smul]

/-- The `BdR`-linear base-change comparison map `BdR ⊗[Be] We →ₗ[BdR] WdR`. -/
noncomputable def toBdRBaseChange (W : BPair G Be BdRPlus BdR We WdR) :
    BdR ⊗[Be] We →ₗ[BdR] WdR :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b ↦
        { toFun := fun x ↦ b • W.toBdR x
          map_add' := fun x y ↦ by rw [map_add, smul_add]
          map_smul' := fun r x ↦ by
            simp only [RingHom.id_apply, map_smul, ← algebraMap_smul BdR r, smul_comm b] }
      map_add' := fun b₁ b₂ ↦ by ext x; exact add_smul b₁ b₂ (W.toBdR x)
      map_smul' := fun c b ↦ by ext x; simp [smul_eq_mul, mul_smul] }

@[simp, grind =]
theorem toBdRBaseChange_tmul (W : BPair G Be BdRPlus BdR We WdR) (b : BdR) (x : We) :
    W.toBdRBaseChange (b ⊗ₜ[Be] x) = b • W.toBdR x := rfl

/-- The base-change comparison map `BdR ⊗[Be] We →ₗ[BdR] WdR` is surjective. -/
theorem surjective_toBdRBaseChange (W : BPair G Be BdRPlus BdR We WdR) :
    Function.Surjective W.toBdRBaseChange := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← W.span_toBdR, Submodule.span_le]
  rintro _ ⟨x, rfl⟩; exact ⟨1 ⊗ₜ[Be] x, by simp⟩

/-- The trivial $B$-pair `(Be, BdRPlus)` on `(Be, BdR)`. -/
def trivial [SMulDistribClass G Be BdR] [SMulDistribClass G BdRPlus BdR] :
    BPair G Be BdRPlus BdR Be BdR where
  actWe :=
    { toFun := fun g ↦ (MulSemiringAction.toRingHom G Be g).toAddMonoidHom
      map_one' := by ext x; exact one_smul G x
      map_mul' := fun g h ↦ by ext x; exact mul_smul g h x }
  actWe_smul g b x := smul_mul' g b x
  actWdR :=
    { toFun := fun g ↦ (MulSemiringAction.toRingHom G BdR g).toAddMonoidHom
      map_one' := by ext x; exact one_smul G x
      map_mul' := fun g h ↦ by ext x; exact mul_smul g h x }
  actWdR_smul g b x := smul_mul' g b x
  toBdR := Algebra.linearMap Be BdR
  toBdR_act g x := algebraMap.smul' g x BdR
  span_toBdR := eq_top_iff.mpr fun x _ ↦ by
    have h1 : (1 : BdR) ∈ Set.range (Algebra.linearMap Be BdR) := ⟨1, map_one (algebraMap Be BdR)⟩
    simpa using Submodule.smul_mem _ x (Submodule.subset_span h1)
  lattice := LinearMap.range (Algebra.linearMap BdRPlus BdR)
  actWdR_mem_lattice g := by
    rintro _ ⟨r, rfl⟩; exact ⟨g • r, algebraMap.smul' g r BdR⟩
  span_lattice := eq_top_iff.mpr fun x _ ↦ by
    have h1 : (1 : BdR) ∈ (LinearMap.range (Algebra.linearMap BdRPlus BdR) : Set BdR) :=
      ⟨1, map_one (algebraMap BdRPlus BdR)⟩
    simpa using Submodule.smul_mem _ x (Submodule.subset_span h1)

section Morphisms

variable {We₁ WdR₁ We₂ WdR₂ We₃ WdR₃ : Type*}
  [AddCommGroup We₁] [Module Be We₁]
  [AddCommGroup WdR₁] [Module Be WdR₁] [Module BdRPlus WdR₁] [Module BdR WdR₁]
  [IsScalarTower Be BdR WdR₁] [IsScalarTower BdRPlus BdR WdR₁]
  [AddCommGroup We₂] [Module Be We₂]
  [AddCommGroup WdR₂] [Module Be WdR₂] [Module BdRPlus WdR₂] [Module BdR WdR₂]
  [IsScalarTower Be BdR WdR₂] [IsScalarTower BdRPlus BdR WdR₂]
  [AddCommGroup We₃] [Module Be We₃]
  [AddCommGroup WdR₃] [Module Be WdR₃] [Module BdRPlus WdR₃] [Module BdR WdR₃]
  [IsScalarTower Be BdR WdR₃] [IsScalarTower BdRPlus BdR WdR₃]

/-- A morphism of $B$-pairs `W₁ → W₂`. -/
@[ext]
structure Hom (W₁ : BPair G Be BdRPlus BdR We₁ WdR₁)
    (W₂ : BPair G Be BdRPlus BdR We₂ WdR₂) where
  /-- The underlying `Be`-linear map `We₁ →ₗ[Be] We₂`. -/
  toFunE : We₁ →ₗ[Be] We₂
  /-- The underlying `BdR`-linear map `WdR₁ →ₗ[BdR] WdR₂`. -/
  toFunDR : WdR₁ →ₗ[BdR] WdR₂
  /-- `G`-equivariance of `toFunE`. -/
  map_actWe : ∀ (g : G) (x : We₁), toFunE (W₁.actWe g x) = W₂.actWe g (toFunE x)
  /-- `G`-equivariance of `toFunDR`. -/
  map_actWdR : ∀ (g : G) (x : WdR₁), toFunDR (W₁.actWdR g x) = W₂.actWdR g (toFunDR x)
  /-- Compatibility with `toBdR`. -/
  comm_toBdR : ∀ x : We₁, toFunDR (W₁.toBdR x) = W₂.toBdR (toFunE x)
  /-- Preservation of `BdRPlus`-lattices. -/
  map_mem_lattice : ∀ {x : WdR₁}, x ∈ W₁.lattice → toFunDR x ∈ W₂.lattice

namespace Hom

variable {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁} {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂}
  {W₃ : BPair G Be BdRPlus BdR We₃ WdR₃}

/-- The identity morphism on a $B$-pair. -/
def id (W : BPair G Be BdRPlus BdR We WdR) : Hom W W :=
  ⟨LinearMap.id, LinearMap.id, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun hx ↦ hx⟩

/-- Composition of morphisms of $B$-pairs. -/
def comp (g : Hom W₂ W₃) (f : Hom W₁ W₂) : Hom W₁ W₃ where
  toFunE := g.toFunE.comp f.toFunE
  toFunDR := g.toFunDR.comp f.toFunDR
  map_actWe γ x := by simp only [LinearMap.comp_apply, f.map_actWe, g.map_actWe]
  map_actWdR γ x := by simp only [LinearMap.comp_apply, f.map_actWdR, g.map_actWdR]
  comm_toBdR x := by simp only [LinearMap.comp_apply, f.comm_toBdR, g.comm_toBdR]
  map_mem_lattice hx := g.map_mem_lattice (f.map_mem_lattice hx)

@[simp, grind =] theorem id_toFunE (W : BPair G Be BdRPlus BdR We WdR) :
    (id W).toFunE = LinearMap.id := rfl
@[simp, grind =] theorem id_toFunDR (W : BPair G Be BdRPlus BdR We WdR) :
    (id W).toFunDR = LinearMap.id := rfl
@[simp, grind =] theorem comp_toFunE (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).toFunE = g.toFunE.comp f.toFunE := rfl
@[simp, grind =] theorem comp_toFunDR (g : Hom W₂ W₃) (f : Hom W₁ W₂) :
    (g.comp f).toFunDR = g.toFunDR.comp f.toFunDR := rfl
@[simp] theorem comp_id (f : Hom W₁ W₂) : f.comp (id W₁) = f := by ext <;> rfl
@[simp] theorem id_comp (f : Hom W₁ W₂) : (id W₂).comp f = f := by ext <;> rfl

/-- The restricted `BdRPlus`-linear map `W₁.lattice →ₗ[BdRPlus] W₂.lattice`. -/
def toFunLattice (f : Hom W₁ W₂) : W₁.lattice →ₗ[BdRPlus] W₂.lattice where
  toFun x := ⟨f.toFunDR x.1, f.map_mem_lattice x.2⟩
  map_add' x y := Subtype.ext (map_add f.toFunDR x.1 y.1)
  map_smul' r x := Subtype.ext <| by
    change f.toFunDR (r • x.1) = r • f.toFunDR x.1
    rw [← algebraMap_smul BdR r x.1, map_smul, algebraMap_smul]

@[simp, grind =] theorem toFunLattice_apply_coe (f : Hom W₁ W₂) (x : W₁.lattice) :
    (f.toFunLattice x : WdR₂) = f.toFunDR x.1 := rfl

theorem map_actLattice (f : Hom W₁ W₂) (g : G) (x : W₁.lattice) :
    f.toFunLattice (W₁.actLattice g x) = W₂.actLattice g (f.toFunLattice x) :=
  Subtype.ext (f.map_actWdR g x.1)

/-- A morphism of $B$-pairs is **strict** if its lattice cokernel is `BdRPlus`-torsion-free. -/
def IsStrict (f : Hom W₁ W₂) : Prop :=
  Module.IsTorsionFree BdRPlus (W₂.lattice ⧸ LinearMap.range f.toFunLattice)

theorem isStrict_def (f : Hom W₁ W₂) :
    f.IsStrict = Module.IsTorsionFree BdRPlus (W₂.lattice ⧸ LinearMap.range f.toFunLattice) := rfl
@[simp, grind =] theorem isStrict_iff (f : Hom W₁ W₂) :
    f.IsStrict ↔ Module.IsTorsionFree BdRPlus (W₂.lattice ⧸ LinearMap.range f.toFunLattice) :=
  Iff.rfl

/-- Every morphism surjective on lattices is strict. -/
theorem isStrict_of_surjective_toFunLattice {f : Hom W₁ W₂}
    (hf : Function.Surjective f.toFunLattice) : f.IsStrict := by
  have hsub : Subsingleton (W₂.lattice ⧸ LinearMap.range f.toFunLattice) := by
    rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]; exact hf
  exact Subsingleton.to_moduleIsTorsionFree

end Hom

/-- An equivalence (isomorphism) of $B$-pairs `W₁ ≃ W₂`. -/
@[ext]
structure Equiv (W₁ : BPair G Be BdRPlus BdR We₁ WdR₁)
    (W₂ : BPair G Be BdRPlus BdR We₂ WdR₂) where
  /-- Forward morphism. -/
  toHom : Hom W₁ W₂
  /-- Inverse morphism. -/
  invHom : Hom W₂ W₁
  /-- Left inverse law. -/
  left_inv : invHom.comp toHom = Hom.id W₁
  /-- Right inverse law. -/
  right_inv : toHom.comp invHom = Hom.id W₂

namespace Equiv

variable {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁} {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂}
  {W₃ : BPair G Be BdRPlus BdR We₃ WdR₃}

/-- Reflexive equivalence of a $B$-pair. -/
def refl (W : BPair G Be BdRPlus BdR We WdR) : Equiv W W :=
  ⟨Hom.id W, Hom.id W, Hom.comp_id _, Hom.comp_id _⟩

/-- Symmetric equivalence of $B$-pairs. -/
def symm (e : Equiv W₁ W₂) : Equiv W₂ W₁ := ⟨e.invHom, e.toHom, e.right_inv, e.left_inv⟩

@[simp, grind =] theorem inv_toFunE_apply (e : Equiv W₁ W₂) (x : We₁) :
    e.invHom.toFunE (e.toHom.toFunE x) = x := DFunLike.congr_fun (congrArg Hom.toFunE e.left_inv) x
@[simp, grind =] theorem toFunE_inv_apply (e : Equiv W₁ W₂) (x : We₂) :
    e.toHom.toFunE (e.invHom.toFunE x) = x := DFunLike.congr_fun (congrArg Hom.toFunE e.right_inv) x
@[simp, grind =] theorem inv_toFunDR_apply (e : Equiv W₁ W₂) (x : WdR₁) :
    e.invHom.toFunDR (e.toHom.toFunDR x) = x :=
  DFunLike.congr_fun (congrArg Hom.toFunDR e.left_inv) x
@[simp, grind =] theorem toFunDR_inv_apply (e : Equiv W₁ W₂) (x : WdR₂) :
    e.toHom.toFunDR (e.invHom.toFunDR x) = x :=
  DFunLike.congr_fun (congrArg Hom.toFunDR e.right_inv) x

/-- Transitive composition of equivalences of $B$-pairs. -/
def trans (e₁ : Equiv W₁ W₂) (e₂ : Equiv W₂ W₃) : Equiv W₁ W₃ :=
  ⟨e₂.toHom.comp e₁.toHom, e₁.invHom.comp e₂.invHom, by ext x <;> simp, by ext x <;> simp⟩

/-- Underlying `Be`-linear equivalence on `We`. -/
def toLinearEquivE (e : Equiv W₁ W₂) : We₁ ≃ₗ[Be] We₂ :=
  LinearEquiv.ofLinearMap e.toHom.toFunE e.invHom.toFunE
    (by ext x; exact e.toFunE_inv_apply x) (by ext x; exact e.inv_toFunE_apply x)

/-- Underlying `BdR`-linear equivalence on `WdR`. -/
def toLinearEquivDR (e : Equiv W₁ W₂) : WdR₁ ≃ₗ[BdR] WdR₂ :=
  LinearEquiv.ofLinearMap e.toHom.toFunDR e.invHom.toFunDR
    (by ext x; exact e.toFunDR_inv_apply x) (by ext x; exact e.inv_toFunDR_apply x)

/-- Underlying `BdRPlus`-linear equivalence on lattices. -/
def toLinearEquivLattice (e : Equiv W₁ W₂) : W₁.lattice ≃ₗ[BdRPlus] W₂.lattice :=
  LinearEquiv.ofLinearMap e.toHom.toFunLattice e.invHom.toFunLattice
    (by ext x; exact e.toFunDR_inv_apply x.1) (by ext x; exact e.inv_toFunDR_apply x.1)

/-- The forward morphism of an equivalence of $B$-pairs is strict. -/
theorem isStrict (e : Equiv W₁ W₂) : e.toHom.IsStrict :=
  Hom.isStrict_of_surjective_toFunLattice e.toLinearEquivLattice.surjective

end Equiv

/-- A pair of $B$-pair morphisms `W₁ → W₂ → W₃` is **short exact** if it induces short exact
sequences on `We`, `lattice`, and `WdR`. -/
structure IsShortExact {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁}
    {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂} {W₃ : BPair G Be BdRPlus BdR We₃ WdR₃}
    (f : Hom W₁ W₂) (g : Hom W₂ W₃) : Prop where
  /-- Injectivity on `We`. -/
  injective_e : Function.Injective f.toFunE
  /-- Exactness on `We`. -/
  exact_e : Function.Exact f.toFunE g.toFunE
  /-- Surjectivity on `We`. -/
  surjective_e : Function.Surjective g.toFunE
  /-- Injectivity on `lattice`. -/
  injective_lattice : Function.Injective f.toFunLattice
  /-- Exactness on `lattice`. -/
  exact_lattice : Function.Exact f.toFunLattice g.toFunLattice
  /-- Surjectivity on `lattice`. -/
  surjective_lattice : Function.Surjective g.toFunLattice
  /-- Injectivity on `WdR`. -/
  injective_dR : Function.Injective f.toFunDR
  /-- Exactness on `WdR`. -/
  exact_dR : Function.Exact f.toFunDR g.toFunDR
  /-- Surjectivity on `WdR`. -/
  surjective_dR : Function.Surjective g.toFunDR

/-- In a short exact sequence `0 → W₁ → W₂ → W₃ → 0` with `W₃.lattice` torsion-free over
`BdRPlus`, the left morphism `f` is strict. -/
theorem IsShortExact.isStrict_left {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁}
    {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂} {W₃ : BPair G Be BdRPlus BdR We₃ WdR₃}
    {f : Hom W₁ W₂} {g : Hom W₂ W₃} (h : IsShortExact f g)
    [Module.IsTorsionFree BdRPlus W₃.lattice] : f.IsStrict := by
  have hker : LinearMap.ker g.toFunLattice = LinearMap.range f.toFunLattice := by
    ext x; simp [LinearMap.mem_ker, LinearMap.mem_range, h.exact_lattice x]
  let e : (W₂.lattice ⧸ LinearMap.range f.toFunLattice) ≃ₗ[BdRPlus] W₃.lattice :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans
      (g.toFunLattice.quotKerEquivOfSurjective h.surjective_lattice)
  exact e.injective.moduleIsTorsionFree e (fun r m ↦ map_smul e r m)

end Morphisms

/-! ### 2. Idempotent component decomposition and lattice twists -/

section IdempotentComponents

variable {ι : Type*}

/-- The `σ`-component `W_{dR,σ} = e_σ · W_{dR}` as a `BdR`-submodule of `WdR`. -/
def compSubmodule (_W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    Submodule BdR WdR :=
  LinearMap.range ((algebraMap BdRPlus BdR (e σ)) • (LinearMap.id : WdR →ₗ[BdR] WdR))

theorem compSubmodule_def (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    W.compSubmodule e σ =
      LinearMap.range ((algebraMap BdRPlus BdR (e σ)) • (LinearMap.id : WdR →ₗ[BdR] WdR)) := rfl

@[simp, grind =] theorem mem_compSubmodule_iff {W : BPair G Be BdRPlus BdR We WdR}
    {e : ι → BdRPlus} {σ : ι} {x : WdR} :
    x ∈ W.compSubmodule e σ ↔ ∃ y : WdR, e σ • y = x := by
  simp [compSubmodule_def, algebraMap_smul]

/-- For an idempotent `e σ`, `x ∈ W.compSubmodule e σ ↔ e σ • x = x`. -/
theorem mem_compSubmodule_iff_smul_eq {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus}
    {σ : ι} (hσ : IsIdempotentElem (e σ)) {x : WdR} :
    x ∈ W.compSubmodule e σ ↔ e σ • x = x := by
  rw [mem_compSubmodule_iff]
  exact ⟨fun ⟨y, hy⟩ ↦ by rw [← hy, ← mul_smul, hσ.eq], fun hx ↦ ⟨x, hx⟩⟩

/-- If `e σ` is `G`-invariant, then `W.compSubmodule e σ` is `G`-stable. -/
theorem actWdR_mem_compSubmodule [SMulDistribClass G BdRPlus BdR]
    {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus} {σ : ι}
    (he_inv : ∀ g : G, g • e σ = e σ) (g : G) {x : WdR} (hx : x ∈ W.compSubmodule e σ) :
    W.actWdR g x ∈ W.compSubmodule e σ := by
  rcases (mem_compSubmodule_iff).mp hx with ⟨y, rfl⟩
  exact (mem_compSubmodule_iff).mpr ⟨W.actWdR g y, by rw [W.actWdR_smul_plus, he_inv g]⟩

/-- The `σ`-component lattice `W_{dR,σ}^+ = e_σ · W_{dR}^+` as a `BdRPlus`-submodule of `WdR`. -/
def compLattice (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    Submodule BdRPlus WdR :=
  W.lattice.map (e σ • (LinearMap.id : WdR →ₗ[BdRPlus] WdR))

theorem compLattice_def (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    W.compLattice e σ = W.lattice.map (e σ • (LinearMap.id : WdR →ₗ[BdRPlus] WdR)) := rfl

@[simp, grind =] theorem mem_compLattice_iff {W : BPair G Be BdRPlus BdR We WdR}
    {e : ι → BdRPlus} {σ : ι} {x : WdR} :
    x ∈ W.compLattice e σ ↔ ∃ y ∈ W.lattice, e σ • y = x := by simp [compLattice_def]

/-- For an idempotent `e σ`, `x ∈ W.compLattice e σ ↔ x ∈ W.lattice ∧ e σ • x = x`. -/
theorem mem_compLattice_iff_smul_eq {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus}
    {σ : ι} (hσ : IsIdempotentElem (e σ)) {x : WdR} :
    x ∈ W.compLattice e σ ↔ x ∈ W.lattice ∧ e σ • x = x := by
  rw [mem_compLattice_iff]
  exact ⟨fun ⟨y, hy, h⟩ ↦ ⟨h ▸ W.lattice.smul_mem (e σ) hy, by rw [← h, ← mul_smul, hσ.eq]⟩,
    fun ⟨hx, hsm⟩ ↦ ⟨x, hx, hsm⟩⟩

theorem compLattice_le_lattice (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    W.compLattice e σ ≤ W.lattice := fun _ hx ↦ by
  rcases (mem_compLattice_iff).mp hx with ⟨y, hy, rfl⟩; exact W.lattice.smul_mem _ hy

theorem compLattice_subset_compSubmodule (W : BPair G Be BdRPlus BdR We WdR)
    (e : ι → BdRPlus) (σ : ι) : (W.compLattice e σ : Set WdR) ⊆ (W.compSubmodule e σ : Set WdR) :=
  fun _ hx ↦ by
    rcases (mem_compLattice_iff).mp hx with ⟨y, _, rfl⟩
    exact (mem_compSubmodule_iff).mpr ⟨y, rfl⟩

/-- If `e σ` is `G`-invariant, then `W.compLattice e σ` is `G`-stable. -/
theorem actWdR_mem_compLattice [SMulDistribClass G BdRPlus BdR]
    {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus} {σ : ι}
    (he_inv : ∀ g : G, g • e σ = e σ) (g : G) {x : WdR} (hx : x ∈ W.compLattice e σ) :
    W.actWdR g x ∈ W.compLattice e σ := by
  rcases (mem_compLattice_iff).mp hx with ⟨y, hy, rfl⟩
  exact (mem_compLattice_iff).mpr
    ⟨W.actWdR g y, W.actWdR_mem_lattice g hy, by rw [W.actWdR_smul_plus, he_inv g]⟩

/-- Completeness of orthogonal idempotents implies `⨆ σ, W.compSubmodule e σ = ⊤`. -/
theorem iSup_compSubmodule_eq_top [Fintype ι] (W : BPair G Be BdRPlus BdR We WdR)
    {e : ι → BdRPlus} (he : CompleteOrthogonalIdempotents e) : ⨆ σ, W.compSubmodule e σ = ⊤ :=
  eq_top_iff.mpr fun x _ ↦ by
    rw [show x = ∑ σ : ι, e σ • x by rw [← Finset.sum_smul, he.complete, one_smul]]
    exact Submodule.sum_mem _ fun σ _ ↦
      Submodule.mem_iSup_of_mem σ ((mem_compSubmodule_iff).mpr ⟨x, rfl⟩)

/-- Orthogonality of idempotents implies `iSupIndep (W.compSubmodule e)`. -/
theorem iSupIndep_compSubmodule (W : BPair G Be BdRPlus BdR We WdR) {e : ι → BdRPlus}
    (he : OrthogonalIdempotents e) : iSupIndep (W.compSubmodule e) := by
  rw [iSupIndep_def]; intro σ; rw [Submodule.disjoint_def]; intro x hxσ hxrest
  have h1 : e σ • x = x := (mem_compSubmodule_iff_smul_eq (he.idem σ)).mp hxσ
  have hle : (⨆ (τ : ι) (_ : τ ≠ σ), W.compSubmodule e τ) ≤
      LinearMap.ker ((algebraMap BdRPlus BdR (e σ)) • (LinearMap.id : WdR →ₗ[BdR] WdR)) :=
    iSup₂_le fun τ hτσ y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, algebraMap_smul]
      rcases (mem_compSubmodule_iff).mp hy with ⟨z, rfl⟩
      rw [← mul_smul, he.ortho hτσ.symm, zero_smul]
  exact h1.symm.trans (by simpa [LinearMap.mem_ker, algebraMap_smul] using hle hxrest)

/-- Complete orthogonal idempotents yield `WdR = ⨁ σ, W.compSubmodule e σ`. -/
theorem isInternal_compSubmodule [Fintype ι] [DecidableEq ι] (W : BPair G Be BdRPlus BdR We WdR)
    {e : ι → BdRPlus} (he : CompleteOrthogonalIdempotents e) :
    DirectSum.IsInternal (W.compSubmodule e) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (W.iSupIndep_compSubmodule he.toOrthogonalIdempotents) (W.iSup_compSubmodule_eq_top he)

/-- Completeness of orthogonal idempotents implies `⨆ σ, W.compLattice e σ = W.lattice`. -/
theorem iSup_compLattice_eq_lattice [Fintype ι] (W : BPair G Be BdRPlus BdR We WdR)
    {e : ι → BdRPlus} (he : CompleteOrthogonalIdempotents e) :
    ⨆ σ, W.compLattice e σ = W.lattice :=
  le_antisymm (iSup_le fun σ ↦ W.compLattice_le_lattice e σ) fun x hx ↦ by
    rw [show x = ∑ σ : ι, e σ • x by rw [← Finset.sum_smul, he.complete, one_smul]]
    exact Submodule.sum_mem _ fun σ _ ↦
      Submodule.mem_iSup_of_mem σ ((mem_compLattice_iff).mpr ⟨x, hx, rfl⟩)

/-- Complete orthogonal idempotents decompose `W.lattice` internally into its `σ`-components. -/
theorem isInternal_compLattice [Fintype ι] [DecidableEq ι] (W : BPair G Be BdRPlus BdR We WdR)
    {e : ι → BdRPlus} (he : CompleteOrthogonalIdempotents e) :
    DirectSum.IsInternal (fun σ : ι ↦ (W.compLattice e σ).comap W.lattice.subtype) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]; intro σ; rw [Submodule.disjoint_def]; intro x hxσ hxrest
    apply Subtype.ext
    have h1 : e σ • x.1 = x.1 := ((mem_compLattice_iff_smul_eq (he.idem σ)).mp hxσ).2
    have hle : (⨆ (τ : ι) (_ : τ ≠ σ), (W.compLattice e τ).comap W.lattice.subtype) ≤
        LinearMap.ker (e σ • (LinearMap.id : W.lattice →ₗ[BdRPlus] W.lattice)) :=
      iSup₂_le fun τ hτσ y hy ↦ by
        rw [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply]; apply Subtype.ext
        rcases (mem_compLattice_iff).mp hy with ⟨z, _, hz⟩
        change e σ • (y : WdR) = 0
        rw [show (y : WdR) = e τ • z from hz.symm, ← mul_smul, he.ortho hτσ.symm, zero_smul]
    exact h1.symm.trans (congrArg Subtype.val (hle hxrest))
  · exact eq_top_iff.mpr fun x _ ↦ by
      rw [show x = ∑ σ : ι, e σ • x by rw [← Finset.sum_smul, he.complete, one_smul]]
      exact Submodule.sum_mem _ fun σ _ ↦
        Submodule.mem_iSup_of_mem σ ((mem_compLattice_iff).mpr ⟨x.1, x.2, rfl⟩)

/-- The `σ`-component of the twisted lattice `t^{n σ} · W_{dR,σ}^+`. -/
noncomputable def twistedCompLattice (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus)
    (t : BdRPlus) (ht : IsUnit (algebraMap BdRPlus BdR t)) (n : ι → ℤ) (σ : ι) :
    Submodule BdRPlus WdR :=
  (W.compLattice e σ).map
    ((((ht.unit ^ (n σ) : BdRˣ) : BdR) • (LinearMap.id : WdR →ₗ[BdR] WdR)).restrictScalars BdRPlus)

theorem twistedCompLattice_def (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus)
    (t : BdRPlus) (ht : IsUnit (algebraMap BdRPlus BdR t)) (n : ι → ℤ) (σ : ι) :
    W.twistedCompLattice e t ht n σ =
      (W.compLattice e σ).map
        ((((ht.unit ^ (n σ) : BdRˣ) : BdR) • (LinearMap.id : WdR →ₗ[BdR] WdR)).restrictScalars
          BdRPlus) := rfl

@[simp, grind =] theorem mem_twistedCompLattice_iff {W : BPair G Be BdRPlus BdR We WdR}
    {e : ι → BdRPlus} {t : BdRPlus} {ht : IsUnit (algebraMap BdRPlus BdR t)}
    {n : ι → ℤ} {σ : ι} {x : WdR} :
    x ∈ W.twistedCompLattice e t ht n σ ↔
      ∃ y ∈ W.compLattice e σ, ((ht.unit ^ (n σ) : BdRˣ) : BdR) • y = x := by
  simp [twistedCompLattice_def]

private theorem smul_unit_zpow_scale [SMulDistribClass G BdRPlus BdR]
    {t : BdRPlus} (ht : IsUnit (algebraMap BdRPlus BdR t))
    (ht_scale : ∀ g : G, ∃ c : BdRPlusˣ, g • t = (c : BdRPlus) * t) (g : G) (k : ℤ) :
    ∃ c : BdRPlusˣ,
      g • ((ht.unit ^ k : BdRˣ) : BdR) =
        algebraMap BdRPlus BdR (c : BdRPlus) * ((ht.unit ^ k : BdRˣ) : BdR) := by
  rcases ht_scale g with ⟨c, hc⟩
  refine ⟨c ^ k, ?_⟩
  let φ : BdR ≃+* BdR := MulSemiringAction.toRingAut G BdR g
  have h1 : φ (ht.unit : BdR) = algebraMap BdRPlus BdR (c : BdRPlus) * (ht.unit : BdR) := by
    change g • (ht.unit : BdR) = _; rw [ht.unit_spec, ← algebraMap.smul', hc, map_mul]
  let cU : BdRˣ := Units.map (algebraMap BdRPlus BdR : BdRPlus →* BdR) c
  have hU : Units.map φ.toMonoidHom ht.unit = cU * ht.unit := Units.ext (by simpa [cU] using h1)
  have hUk : Units.map φ.toMonoidHom (ht.unit ^ k) =
      Units.map (algebraMap BdRPlus BdR : BdRPlus →* BdR) (c ^ k) * (ht.unit ^ k) := by
    rw [map_zpow, map_zpow, hU, mul_zpow]
  have hval : φ.toMonoidHom ((ht.unit ^ k : BdRˣ) : BdR) =
      (algebraMap BdRPlus BdR : BdRPlus →* BdR) ((c ^ k : BdRPlusˣ) : BdRPlus) *
        ((ht.unit ^ k : BdRˣ) : BdR) := by
    simpa only [Units.val_mul, Units.coe_map] using congrArg Units.val hUk
  exact hval

/-- When `∀ σ, 0 ≤ n σ`, each twisted component lattice lies inside `W.compLattice e σ`. -/
theorem twistedCompLattice_le_compLattice (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus)
    (t : BdRPlus) (ht : IsUnit (algebraMap BdRPlus BdR t)) {n : ι → ℤ} (hn : ∀ σ, 0 ≤ n σ)
    (σ : ι) : W.twistedCompLattice e t ht n σ ≤ W.compLattice e σ := by
  intro x hx
  rcases (mem_twistedCompLattice_iff).mp hx with ⟨y, hy, rfl⟩
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (hn σ)
  rw [hm]
  have hval : ((ht.unit ^ (m : ℤ) : BdRˣ) : BdR) = algebraMap BdRPlus BdR (t ^ m) := by simp
  rw [hval, algebraMap_smul]
  exact (W.compLattice e σ).smul_mem _ hy

/-- The lattice-twisted $B$-pair `W(n)` replacing `W.lattice` by `⨆ σ, t^{n σ} · W_{dR,σ}^+`. -/
noncomputable def latticeTwist [Fintype ι] [SMulDistribClass G BdRPlus BdR]
    (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus)
    (he : CompleteOrthogonalIdempotents e) (he_inv : ∀ (g : G) (σ : ι), g • e σ = e σ)
    (t : BdRPlus) (ht : IsUnit (algebraMap BdRPlus BdR t))
    (ht_scale : ∀ g : G, ∃ c : BdRPlusˣ, g • t = (c : BdRPlus) * t)
    (n : ι → ℤ) : BPair G Be BdRPlus BdR We WdR where
  actWe := W.actWe
  actWe_smul := W.actWe_smul
  actWdR := W.actWdR
  actWdR_smul := W.actWdR_smul
  toBdR := W.toBdR
  toBdR_act := W.toBdR_act
  span_toBdR := W.span_toBdR
  lattice := ⨆ σ : ι, W.twistedCompLattice e t ht n σ
  actWdR_mem_lattice g {x} hx := by
    let fg : WdR →ₛₗ[MulSemiringAction.toRingHom G BdRPlus g] WdR :=
      { toFun := W.actWdR g, map_add' := map_add (W.actWdR g)
        map_smul' := fun r y ↦ W.actWdR_smul_plus g r y }
    have hle : (⨆ σ : ι, W.twistedCompLattice e t ht n σ) ≤
        (⨆ σ : ι, W.twistedCompLattice e t ht n σ).comap fg := by
      refine iSup_le fun σ y hy ↦ ?_
      rcases (mem_twistedCompLattice_iff).mp hy with ⟨z, hz, rfl⟩
      rcases smul_unit_zpow_scale ht ht_scale g (n σ) with ⟨c, hc⟩
      refine Submodule.mem_iSup_of_mem σ ((mem_twistedCompLattice_iff).mpr ?_)
      refine ⟨(c : BdRPlus) • W.actWdR g z,
        (W.compLattice e σ).smul_mem _ (W.actWdR_mem_compLattice (fun g' ↦ he_inv g' σ) g hz), ?_⟩
      change ((ht.unit ^ (n σ) : BdRˣ) : BdR) • ((c : BdRPlus) • W.actWdR g z) =
        W.actWdR g (((ht.unit ^ (n σ) : BdRˣ) : BdR) • z)
      rw [W.actWdR_smul, hc, mul_smul, algebraMap_smul, smul_comm]
    exact hle hx
  span_lattice := by
    rw [eq_top_iff, ← W.span_lattice, Submodule.span_le]
    intro x hx
    rw [show x = ∑ σ : ι, e σ • x by rw [← Finset.sum_smul, he.complete, one_smul]]
    refine Submodule.sum_mem _ fun σ _ ↦ ?_
    have htw : ((ht.unit ^ (n σ) : BdRˣ) : BdR) • (e σ • x) ∈
        (⨆ τ : ι, W.twistedCompLattice e t ht n τ : Submodule BdRPlus WdR) :=
      Submodule.mem_iSup_of_mem σ
        ((mem_twistedCompLattice_iff).mpr ⟨e σ • x, (mem_compLattice_iff).mpr ⟨x, hx, rfl⟩, rfl⟩)
    have hback : ((ht.unit ^ (-n σ) : BdRˣ) : BdR) •
        (((ht.unit ^ (n σ) : BdRˣ) : BdR) • (e σ • x)) = e σ • x := by
      rw [← mul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]
    rw [← hback]
    exact Submodule.smul_mem _ _ (Submodule.subset_span htw)

section LatticeTwistAPI

variable [Fintype ι] [SMulDistribClass G BdRPlus BdR]
  (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus)
  (he : CompleteOrthogonalIdempotents e) (he_inv : ∀ (g : G) (σ : ι), g • e σ = e σ)
  (t : BdRPlus) (ht : IsUnit (algebraMap BdRPlus BdR t))
  (ht_scale : ∀ g : G, ∃ c : BdRPlusˣ, g • t = (c : BdRPlus) * t) (n : ι → ℤ)

@[simp, grind =] theorem latticeTwist_actWe :
    (W.latticeTwist e he he_inv t ht ht_scale n).actWe = W.actWe := rfl
@[simp, grind =] theorem latticeTwist_actWdR :
    (W.latticeTwist e he he_inv t ht ht_scale n).actWdR = W.actWdR := rfl
@[simp, grind =] theorem latticeTwist_lattice :
    (W.latticeTwist e he he_inv t ht ht_scale n).lattice =
      ⨆ σ : ι, W.twistedCompLattice e t ht n σ := rfl

/-- When `∀ σ, 0 ≤ n σ`, the identity maps `(id, id)` induce a canonical morphism `W(n) → W`. -/
noncomputable def latticeTwistHom (hn : ∀ σ, 0 ≤ n σ) :
    Hom (W.latticeTwist e he he_inv t ht ht_scale n) W where
  toFunE := LinearMap.id
  toFunDR := LinearMap.id
  map_actWe _ _ := rfl
  map_actWdR _ _ := rfl
  comm_toBdR _ := rfl
  map_mem_lattice hx :=
    (iSup_le fun σ ↦ (W.twistedCompLattice_le_compLattice e t ht hn σ).trans
      (W.compLattice_le_lattice e σ)) hx

@[simp, grind =] theorem latticeTwistHom_toFunE (hn : ∀ σ, 0 ≤ n σ) :
    (W.latticeTwistHom e he he_inv t ht ht_scale n hn).toFunE = LinearMap.id := rfl
@[simp, grind =] theorem latticeTwistHom_toFunDR (hn : ∀ σ, 0 ≤ n σ) :
    (W.latticeTwistHom e he he_inv t ht ht_scale n hn).toFunDR = LinearMap.id := rfl

/-- When `∀ σ, 0 ≤ n σ`, the lattice cokernel of `latticeTwistHom` decomposes componentwise along
`σ ∈ ι`. -/
noncomputable def latticeTwistCokerEquiv (hn : ∀ σ, 0 ≤ n σ) :
    (W.lattice ⧸ LinearMap.range (W.latticeTwistHom e he he_inv t ht ht_scale n hn).toFunLattice)
      ≃ₗ[BdRPlus]
        ∀ σ : ι, W.compLattice e σ ⧸
          (W.twistedCompLattice e t ht n σ).comap (W.compLattice e σ).subtype := by
  let projComp (σ : ι) : W.lattice →ₗ[BdRPlus] W.compLattice e σ :=
    { toFun := fun x ↦ ⟨e σ • x.1, (mem_compLattice_iff).mpr ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add (e σ) x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (smul_comm (e σ) r x.1) }
  let proj : W.lattice →ₗ[BdRPlus]
      ∀ σ : ι, W.compLattice e σ ⧸
        (W.twistedCompLattice e t ht n σ).comap (W.compLattice e σ).subtype :=
    LinearMap.pi fun σ ↦ (Submodule.mkQ _).comp (projComp σ)
  have hsurj : Function.Surjective proj := by
    intro q
    choose y hy using fun σ ↦ Submodule.Quotient.mk_surjective _ (q σ)
    refine ⟨⟨∑ τ : ι, (y τ).1, Submodule.sum_mem _ fun τ _ ↦
      W.compLattice_le_lattice e τ (y τ).2⟩, funext fun σ ↦ ?_⟩
    rw [← hy σ]
    change Submodule.Quotient.mk ⟨e σ • ∑ τ : ι, (y τ).1, _⟩ = Submodule.Quotient.mk (y σ)
    congr 1; apply Subtype.ext
    change e σ • ∑ τ : ι, (y τ).1 = (y σ).1
    rw [Finset.smul_sum, Finset.sum_eq_single σ]
    · exact ((mem_compLattice_iff_smul_eq (he.idem σ)).mp (y σ).2).2
    · intro τ _ hτσ
      rcases (mem_compLattice_iff).mp (y τ).2 with ⟨z, _, hz⟩
      rw [← hz, ← mul_smul, he.ortho hτσ.symm, zero_smul]
    · intro h; exact absurd (Finset.mem_univ σ) h
  have hker : LinearMap.ker proj =
      LinearMap.range (W.latticeTwistHom e he he_inv t ht ht_scale n hn).toFunLattice := by
    ext x
    constructor
    · intro hx
      have hxσ : ∀ σ : ι, e σ • x.1 ∈ W.twistedCompLattice e t ht n σ := fun σ ↦ by
        have hq : Submodule.Quotient.mk (p := (W.twistedCompLattice e t ht n σ).comap
            (W.compLattice e σ).subtype) (projComp σ x) = 0 := congrFun (LinearMap.mem_ker.mp hx) σ
        rw [Submodule.Quotient.mk_eq_zero] at hq
        exact hq
      have hmem : x.1 ∈ (W.latticeTwist e he he_inv t ht ht_scale n).lattice := by
        rw [latticeTwist_lattice,
          show x.1 = ∑ σ : ι, e σ • x.1 by rw [← Finset.sum_smul, he.complete, one_smul]]
        exact Submodule.sum_mem _ fun σ _ ↦ Submodule.mem_iSup_of_mem σ (hxσ σ)
      exact ⟨⟨x.1, hmem⟩, Subtype.ext rfl⟩
    · rintro ⟨y, hy⟩
      rw [LinearMap.mem_ker]; funext σ
      change Submodule.Quotient.mk (p := (W.twistedCompLattice e t ht n σ).comap
          (W.compLattice e σ).subtype) (projComp σ x) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      change e σ • x.1 ∈ W.twistedCompLattice e t ht n σ
      rw [(congrArg Subtype.val hy).symm]
      have hle : (⨆ τ : ι, W.twistedCompLattice e t ht n τ) ≤
          (W.twistedCompLattice e t ht n σ).comap
            (e σ • (LinearMap.id : WdR →ₗ[BdRPlus] WdR)) := by
        refine iSup_le fun τ z hz ↦ ?_
        rcases (mem_twistedCompLattice_iff).mp hz with ⟨w, hw, rfl⟩
        change e σ • (((ht.unit ^ (n τ) : BdRˣ) : BdR) • w) ∈ W.twistedCompLattice e t ht n σ
        rw [← algebraMap_smul BdR (e σ), smul_comm, algebraMap_smul]
        by_cases hστ : σ = τ
        · subst hστ
          rw [((mem_compLattice_iff_smul_eq (he.idem σ)).mp hw).2]
          exact (mem_twistedCompLattice_iff).mpr ⟨w, hw, rfl⟩
        · rcases (mem_compLattice_iff).mp hw with ⟨u, _, rfl⟩
          rw [← mul_smul, he.ortho hστ, zero_smul, smul_zero]; exact Submodule.zero_mem _
      exact hle y.2
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (proj.quotKerEquivOfSurjective hsurj)

end LatticeTwistAPI

end IdempotentComponents

end BPair

/-! ### 3. Partial de Rhamness (`IsDeRhamAt`, `IsDeRhamOn`) -/

section PartialDeRham

variable {ι : Type*}

/-- The additive subgroup `D_{dR}(W)_σ = W_{dR,σ}^G` of `G`-invariants in `W.compSubmodule e σ`. -/
def BPair.compInvariants (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    AddSubgroup WdR where
  carrier := {x : WdR | x ∈ W.compSubmodule e σ ∧ ∀ g : G, W.actWdR g x = x}
  zero_mem' := ⟨Submodule.zero_mem _, fun g ↦ map_zero (W.actWdR g)⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, fun g ↦ by rw [map_add, hx.2 g, hy.2 g]⟩
  neg_mem' hx := ⟨Submodule.neg_mem _ hx.1, fun g ↦ by rw [map_neg, hx.2 g]⟩

theorem BPair.compInvariants_def (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    (W.compInvariants e σ : Set WdR) =
      {x : WdR | x ∈ W.compSubmodule e σ ∧ ∀ g : G, W.actWdR g x = x} := rfl

@[simp, grind =] theorem BPair.mem_compInvariants_iff {W : BPair G Be BdRPlus BdR We WdR}
    {e : ι → BdRPlus} {σ : ι} {x : WdR} :
    x ∈ W.compInvariants e σ ↔ x ∈ W.compSubmodule e σ ∧ ∀ g : G, W.actWdR g x = x := Iff.rfl

/-- Given a `G`-invariant coefficient ring `A`, `W.compInvariants` is an `A`-submodule of `WdR`. -/
def BPair.compInvariantsSubmodule (A : Type*) [CommRing A] [Algebra A BdR]
    [Module A WdR] [IsScalarTower A BdR WdR]
    (hA_inv : ∀ (g : G) (a : A), g • algebraMap A BdR a = algebraMap A BdR a)
    (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) : Submodule A WdR where
  carrier := (W.compInvariants e σ : Set WdR)
  zero_mem' := (W.compInvariants e σ).zero_mem
  add_mem' hx hy := (W.compInvariants e σ).add_mem hx hy
  smul_mem' a x hx := (BPair.mem_compInvariants_iff).mpr
    ⟨by rw [← algebraMap_smul BdR a x]; exact (W.compSubmodule e σ).smul_mem _ hx.1,
     fun g ↦ by rw [← algebraMap_smul BdR a x, W.actWdR_smul, hA_inv g a, hx.2 g]⟩

@[simp, grind =] theorem BPair.mem_compInvariantsSubmodule_iff {A : Type*} [CommRing A]
    [Algebra A BdR] [Module A WdR] [IsScalarTower A BdR WdR]
    {hA_inv : ∀ (g : G) (a : A), g • algebraMap A BdR a = algebraMap A BdR a}
    {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus} {σ : ι} {x : WdR} :
    x ∈ W.compInvariantsSubmodule A hA_inv e σ ↔
      x ∈ W.compSubmodule e σ ∧ ∀ g : G, W.actWdR g x = x := Iff.rfl

/-- The canonical comparison map `BdR ⊗[A] D_{dR}(W)_σ →ₗ[BdR] W_{dR,σ}`. -/
noncomputable def BPair.compComparisonMap (A : Type*) [CommRing A] [Algebra A BdR]
    [Module A WdR] [IsScalarTower A BdR WdR]
    (hA_inv : ∀ (g : G) (a : A), g • algebraMap A BdR a = algebraMap A BdR a)
    (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    BdR ⊗[A] (W.compInvariantsSubmodule A hA_inv e σ) →ₗ[BdR] W.compSubmodule e σ :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun b ↦
        { toFun := fun x ↦ ⟨b • x.1, (W.compSubmodule e σ).smul_mem b x.2.1⟩
          map_add' := fun x y ↦ Subtype.ext (smul_add b x.1 y.1)
          map_smul' := fun a x ↦ Subtype.ext <| by
            change b • (a • x.1) = a • (b • x.1)
            rw [← algebraMap_smul BdR a, smul_comm b, algebraMap_smul] }
      map_add' := fun b₁ b₂ ↦ by ext x; exact add_smul b₁ b₂ x.1
      map_smul' := fun c b ↦ by ext x; simp [smul_eq_mul, mul_smul] }

@[simp, grind =] theorem BPair.compComparisonMap_tmul {A : Type*} [CommRing A] [Algebra A BdR]
    [Module A WdR] [IsScalarTower A BdR WdR]
    (hA_inv : ∀ (g : G) (a : A), g • algebraMap A BdR a = algebraMap A BdR a)
    (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι)
    (b : BdR) (x : W.compInvariantsSubmodule A hA_inv e σ) :
    (W.compComparisonMap A hA_inv e σ (b ⊗ₜ[A] x) : WdR) = b • x.1 := rfl

/-- `W` is **`σ`-de Rham** if the `G`-invariants in `W_{dR,σ}` generate `W_{dR,σ}` over `BdR`. -/
def IsDeRhamAt (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) : Prop :=
  W.compSubmodule e σ ≤ Submodule.span BdR (W.compInvariants e σ : Set WdR)

theorem isDeRhamAt_def (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    IsDeRhamAt W e σ =
      (W.compSubmodule e σ ≤ Submodule.span BdR (W.compInvariants e σ : Set WdR)) := rfl

@[simp, grind =] theorem isDeRhamAt_iff {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus}
    {σ : ι} : IsDeRhamAt W e σ ↔
      W.compSubmodule e σ ≤ Submodule.span BdR (W.compInvariants e σ : Set WdR) := Iff.rfl

/-- `IsDeRhamAt W e σ` iff `Submodule.span BdR (W.compInvariants e σ) = W.compSubmodule e σ`. -/
theorem isDeRhamAt_iff_span_eq {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus} {σ : ι} :
    IsDeRhamAt W e σ ↔
      Submodule.span BdR (W.compInvariants e σ : Set WdR) = W.compSubmodule e σ :=
  ⟨fun h ↦ le_antisymm (Submodule.span_le.mpr fun _ hx ↦ hx.1) h, fun h ↦ h.ge⟩

/-- `IsDeRhamAt W e σ` iff `compComparisonMap A` is surjective. -/
theorem isDeRhamAt_iff_surjective_compComparisonMap {A : Type*} [CommRing A] [Algebra A BdR]
    [Module A WdR] [IsScalarTower A BdR WdR]
    (hA_inv : ∀ (g : G) (a : A), g • algebraMap A BdR a = algebraMap A BdR a)
    {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus} {σ : ι} :
    IsDeRhamAt W e σ ↔ Function.Surjective (W.compComparisonMap A hA_inv e σ) := by
  constructor
  · intro h ⟨x, hx⟩
    refine (Submodule.span_induction (p := fun y _ ↦
        ∃ z : BdR ⊗[A] (W.compInvariantsSubmodule A hA_inv e σ),
          (W.compComparisonMap A hA_inv e σ z : WdR) = y)
      (fun y hy ↦ ⟨1 ⊗ₜ[A] ⟨y, hy⟩, by simp⟩) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, by simp [hz₁, hz₂]⟩)
      (fun b _ _ ⟨z, hz⟩ ↦ ⟨b • z, by simp [hz]⟩) (h hx)).elim
      fun z hz ↦ ⟨z, Subtype.ext hz⟩
  · intro hsurj x hx
    rcases hsurj ⟨x, hx⟩ with ⟨z, hz⟩
    have hmem : (W.compComparisonMap A hA_inv e σ z : WdR) ∈
        Submodule.span BdR (W.compInvariants e σ : Set WdR) :=
      TensorProduct.inductionOn (motive := fun z ↦
          (W.compComparisonMap A hA_inv e σ z : WdR) ∈
            Submodule.span BdR (W.compInvariants e σ : Set WdR)) z
        (fun b y ↦ Submodule.smul_mem _ b (Submodule.subset_span y.2))
        (fun _ _ hz₁ hz₂ ↦ by rw [map_add, Submodule.coe_add]; exact Submodule.add_mem _ hz₁ hz₂)
    rwa [congrArg Subtype.val hz] at hmem

/-- `W` is **`J`-de Rham** if it is `σ`-de Rham for every `σ ∈ J`. -/
def IsDeRhamOn (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (J : Set ι) : Prop :=
  ∀ σ ∈ J, IsDeRhamAt W e σ

theorem isDeRhamOn_def (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (J : Set ι) :
    IsDeRhamOn W e J = ∀ σ ∈ J, IsDeRhamAt W e σ := rfl
@[simp, grind =] theorem isDeRhamOn_iff {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus}
    {J : Set ι} : IsDeRhamOn W e J ↔ ∀ σ ∈ J, IsDeRhamAt W e σ := Iff.rfl
theorem isDeRhamOn_empty (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) :
    IsDeRhamOn W e ∅ := fun _ h ↦ False.elim h
theorem isDeRhamOn_singleton (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus)
    (σ : ι) : IsDeRhamOn W e {σ} ↔ IsDeRhamAt W e σ := by simp

theorem isDeRhamOn_union (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (J₁ J₂ : Set ι) :
    IsDeRhamOn W e (J₁ ∪ J₂) ↔ IsDeRhamOn W e J₁ ∧ IsDeRhamOn W e J₂ := by
  simp only [isDeRhamOn_iff, Set.mem_union]
  exact ⟨fun h ↦ ⟨fun σ hσ ↦ h σ (Or.inl hσ), fun σ hσ ↦ h σ (Or.inr hσ)⟩,
    fun ⟨h₁, h₂⟩ σ hσ ↦ hσ.elim (h₁ σ) (h₂ σ)⟩

/-- Partial de Rhamness is antitone in the subset `J ⊆ ι`. -/
theorem IsDeRhamOn.mono {W : BPair G Be BdRPlus BdR We WdR} {e : ι → BdRPlus}
    {J₁ J₂ : Set ι} (h : IsDeRhamOn W e J₂) (hJ : J₁ ⊆ J₂) : IsDeRhamOn W e J₁ :=
  fun σ hσ ↦ h σ (hJ hσ)

theorem isDeRhamOn_anti (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) :
    Antitone (IsDeRhamOn W e) := fun _ _ hJ h ↦ h.mono hJ

section EquivInvariance

variable {We₁ WdR₁ We₂ WdR₂ : Type*}
  [AddCommGroup We₁] [Module Be We₁]
  [AddCommGroup WdR₁] [Module Be WdR₁] [Module BdRPlus WdR₁] [Module BdR WdR₁]
  [IsScalarTower Be BdR WdR₁] [IsScalarTower BdRPlus BdR WdR₁]
  [AddCommGroup We₂] [Module Be We₂]
  [AddCommGroup WdR₂] [Module Be WdR₂] [Module BdRPlus WdR₂] [Module BdR WdR₂]
  [IsScalarTower Be BdR WdR₂] [IsScalarTower BdRPlus BdR WdR₂]

private theorem isDeRhamAt_of_equiv {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁}
    {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂} (φ : BPair.Equiv W₁ W₂)
    (e : ι → BdRPlus) (σ : ι) (h₁ : IsDeRhamAt W₁ e σ) : IsDeRhamAt W₂ e σ := by
  intro x hx
  have hpre : φ.invHom.toFunDR x ∈ W₁.compSubmodule e σ := by
    rcases (BPair.mem_compSubmodule_iff).mp hx with ⟨y, rfl⟩
    exact (BPair.mem_compSubmodule_iff).mpr ⟨φ.invHom.toFunDR y, by
      rw [← algebraMap_smul BdR (e σ), ← algebraMap_smul BdR (e σ), map_smul]⟩
  have hmapped : φ.toHom.toFunDR (φ.invHom.toFunDR x) ∈
      (Submodule.span BdR (W₁.compInvariants e σ : Set WdR₁)).map φ.toHom.toFunDR :=
    Submodule.mem_map_of_mem (h₁ hpre)
  rw [φ.toFunDR_inv_apply, Submodule.map_span] at hmapped
  refine Submodule.span_mono ?_ hmapped
  rintro _ ⟨y, hy, rfl⟩
  refine (BPair.mem_compInvariants_iff).mpr ⟨?_, fun g ↦ by rw [← φ.toHom.map_actWdR, hy.2 g]⟩
  rcases (BPair.mem_compSubmodule_iff).mp hy.1 with ⟨z, rfl⟩
  exact (BPair.mem_compSubmodule_iff).mpr ⟨φ.toHom.toFunDR z, by
    rw [← algebraMap_smul BdR (e σ), ← algebraMap_smul BdR (e σ), map_smul]⟩

/-- `IsDeRhamAt` is invariant under equivalences of $B$-pairs. -/
theorem BPair.Equiv.isDeRhamAt_iff {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁}
    {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂} (φ : BPair.Equiv W₁ W₂)
    (e : ι → BdRPlus) (σ : ι) : IsDeRhamAt W₁ e σ ↔ IsDeRhamAt W₂ e σ :=
  ⟨isDeRhamAt_of_equiv φ e σ, isDeRhamAt_of_equiv φ.symm e σ⟩

/-- `IsDeRhamOn` is invariant under equivalences of $B$-pairs. -/
theorem BPair.Equiv.isDeRhamOn_iff {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁}
    {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂} (φ : BPair.Equiv W₁ W₂)
    (e : ι → BdRPlus) (J : Set ι) : IsDeRhamOn W₁ e J ↔ IsDeRhamOn W₂ e J :=
  ⟨fun h σ hσ ↦ (φ.isDeRhamAt_iff e σ).mp (h σ hσ),
   fun h σ hσ ↦ (φ.isDeRhamAt_iff e σ).mpr (h σ hσ)⟩

end EquivInvariance

/-- **Scalar-change invariance** of `IsDeRhamAt`: if `BdR` is generated over `BdR'` by
`G`-invariant elements, then the `BdR'`-span and `BdR`-span of `W.compInvariants e σ` coincide. -/
theorem isDeRhamAt_iff_span_subring {BdR' : Type*} [CommRing BdR'] [Algebra BdR' BdR]
    [Module BdR' WdR] [IsScalarTower BdR' BdR WdR]
    (hgen : Submodule.span BdR' {b : BdR | ∀ g : G, g • b = b} = ⊤)
    (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus) (σ : ι) :
    IsDeRhamAt W e σ ↔
      (W.compSubmodule e σ : Set WdR) ⊆
        (Submodule.span BdR' (W.compInvariants e σ : Set WdR) : Set WdR) := by
  have heq : (Submodule.span BdR (W.compInvariants e σ : Set WdR) : Set WdR) =
      (Submodule.span BdR' (W.compInvariants e σ : Set WdR) : Set WdR) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine Submodule.span_induction
        (p := fun y _ ↦ y ∈ Submodule.span BdR' (W.compInvariants e σ : Set WdR))
        (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ hy₁ hy₂ ↦ Submodule.add_mem _ hy₁ hy₂) (fun b y _ hy ↦ ?_) hx
      have hb : b ∈ Submodule.span BdR' {c : BdR | ∀ g : G, g • c = c} := by rw [hgen]; trivial
      refine Submodule.span_induction
        (p := fun c _ ↦ c • y ∈ Submodule.span BdR' (W.compInvariants e σ : Set WdR))
        (fun c hc ↦ ?_) (by rw [zero_smul]; exact Submodule.zero_mem _)
        (fun _ _ _ _ hc₁ hc₂ ↦ by rw [add_smul]; exact Submodule.add_mem _ hc₁ hc₂)
        (fun r _ _ hc ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ r hc) hb
      refine Submodule.span_induction
        (p := fun z _ ↦ c • z ∈ Submodule.span BdR' (W.compInvariants e σ : Set WdR))
        (fun z hz ↦ Submodule.subset_span <| (BPair.mem_compInvariants_iff).mpr
          ⟨(W.compSubmodule e σ).smul_mem c (BPair.mem_compInvariants_iff.mp hz).1,
            fun g ↦ by rw [W.actWdR_smul, hc g, (BPair.mem_compInvariants_iff.mp hz).2 g]⟩)
        (by rw [smul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ hz₁ hz₂ ↦ by rw [smul_add]; exact Submodule.add_mem _ hz₁ hz₂)
        (fun r z _ hz ↦ by
          rw [← algebraMap_smul BdR r z, smul_comm c, algebraMap_smul]
          exact Submodule.smul_mem _ r hz) hy
    · exact Submodule.span_induction
        (p := fun y _ ↦ y ∈ Submodule.span BdR (W.compInvariants e σ : Set WdR))
        (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
        (fun _ _ _ _ hy₁ hy₂ ↦ Submodule.add_mem _ hy₁ hy₂)
        (fun r y _ hy ↦ by rw [← algebraMap_smul BdR r y]; exact Submodule.smul_mem _ _ hy) hx
  change (W.compSubmodule e σ : Set WdR) ⊆
    (Submodule.span BdR (W.compInvariants e σ : Set WdR) : Set WdR) ↔ _
  rw [heq]

/-- Twisting the lattice of a $B$-pair preserves `IsDeRhamAt`. -/
theorem isDeRhamAt_latticeTwist_iff [Fintype ι] [SMulDistribClass G BdRPlus BdR]
    (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus)
    (he : CompleteOrthogonalIdempotents e) (he_inv : ∀ (g : G) (σ : ι), g • e σ = e σ)
    (t : BdRPlus) (ht : IsUnit (algebraMap BdRPlus BdR t))
    (ht_scale : ∀ g : G, ∃ c : BdRPlusˣ, g • t = (c : BdRPlus) * t)
    (n : ι → ℤ) (σ : ι) :
    IsDeRhamAt (W.latticeTwist e he he_inv t ht ht_scale n) e σ ↔ IsDeRhamAt W e σ := Iff.rfl

/-- Twisting the lattice of a $B$-pair preserves `IsDeRhamOn`. -/
theorem isDeRhamOn_latticeTwist_iff [Fintype ι] [SMulDistribClass G BdRPlus BdR]
    (W : BPair G Be BdRPlus BdR We WdR) (e : ι → BdRPlus)
    (he : CompleteOrthogonalIdempotents e) (he_inv : ∀ (g : G) (σ : ι), g • e σ = e σ)
    (t : BdRPlus) (ht : IsUnit (algebraMap BdRPlus BdR t))
    (ht_scale : ∀ g : G, ∃ c : BdRPlusˣ, g • t = (c : BdRPlus) * t)
    (n : ι → ℤ) (J : Set ι) :
    IsDeRhamOn (W.latticeTwist e he he_inv t ht ht_scale n) e J ↔ IsDeRhamOn W e J := Iff.rfl

end PartialDeRham

/-! ### 4. 2-term cohomology complex `C•(W)` -/

section DiffComplex

variable (A : Type*) [CommRing A] [Algebra A Be] [Algebra A BdRPlus]
  [Module A We] [IsScalarTower A Be We]
  [Module A WdR] [IsScalarTower A Be WdR] [IsScalarTower A BdRPlus WdR]

/-- The differential of the 2-term complex `C•(W) : We × W.lattice →ₗ[A] WdR`,
sending `(x, y) ↦ W.toBdR x - y.1`. -/
def BPair.diffMap (W : BPair G Be BdRPlus BdR We WdR) : We × W.lattice →ₗ[A] WdR where
  toFun p := W.toBdR p.1 - p.2.1
  map_add' p q := by simp [map_add]; abel
  map_smul' a p := by
    change W.toBdR (a • p.1) - (a • p.2.1) = a • (W.toBdR p.1 - p.2.1)
    rw [← algebraMap_smul Be a p.1, map_smul, algebraMap_smul, smul_sub]

theorem BPair.diffMap_def (W : BPair G Be BdRPlus BdR We WdR) (p : We × W.lattice) :
    W.diffMap A p = W.toBdR p.1 - p.2.1 := rfl
@[simp, grind =] theorem BPair.diffMap_apply (W : BPair G Be BdRPlus BdR We WdR)
    (x : We) (y : W.lattice) : W.diffMap A (x, y) = W.toBdR x - y.1 := rfl
@[grind =] theorem BPair.mem_ker_diffMap_iff (W : BPair G Be BdRPlus BdR We WdR)
    (p : We × W.lattice) : p ∈ LinearMap.ker (W.diffMap A) ↔ W.toBdR p.1 = p.2.1 := by
  rw [LinearMap.mem_ker, BPair.diffMap_def, sub_eq_zero]

/-- `BPair.diffMap` is `G`-equivariant. -/
theorem BPair.diffMap_act (W : BPair G Be BdRPlus BdR We WdR) (g : G) (x : We) (y : W.lattice) :
    W.diffMap A (W.actWe g x, W.actLattice g y) = W.actWdR g (W.diffMap A (x, y)) := by
  simp [W.toBdR_act]

section DiffComplexMaps

variable {We₁ WdR₁ We₂ WdR₂ We₃ WdR₃ : Type*}
  [AddCommGroup We₁] [Module Be We₁] [Module A We₁] [IsScalarTower A Be We₁]
  [AddCommGroup WdR₁] [Module Be WdR₁] [Module BdRPlus WdR₁] [Module BdR WdR₁] [Module A WdR₁]
  [IsScalarTower Be BdR WdR₁] [IsScalarTower BdRPlus BdR WdR₁] [IsScalarTower A BdRPlus WdR₁]
  [AddCommGroup We₂] [Module Be We₂] [Module A We₂] [IsScalarTower A Be We₂]
  [AddCommGroup WdR₂] [Module Be WdR₂] [Module BdRPlus WdR₂] [Module BdR WdR₂] [Module A WdR₂]
  [IsScalarTower Be BdR WdR₂] [IsScalarTower BdRPlus BdR WdR₂] [IsScalarTower A BdRPlus WdR₂]
  [AddCommGroup We₃] [Module Be We₃] [Module A We₃] [IsScalarTower A Be We₃]
  [AddCommGroup WdR₃] [Module Be WdR₃] [Module BdRPlus WdR₃] [Module BdR WdR₃] [Module A WdR₃]
  [IsScalarTower Be BdR WdR₃] [IsScalarTower BdRPlus BdR WdR₃] [IsScalarTower A BdRPlus WdR₃]

/-- The degree-0 `A`-linear map `We₁ × W₁.lattice →ₗ[A] We₂ × W₂.lattice`. -/
def BPair.Hom.prodMap {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁}
    {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂} (f : BPair.Hom W₁ W₂) :
    We₁ × W₁.lattice →ₗ[A] We₂ × W₂.lattice :=
  LinearMap.prodMap (f.toFunE.restrictScalars A) (f.toFunLattice.restrictScalars A)

@[simp, grind =] theorem BPair.Hom.prodMap_apply {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁}
    {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂} (f : BPair.Hom W₁ W₂) (x : We₁) (y : W₁.lattice) :
    f.prodMap A (x, y) = (f.toFunE x, f.toFunLattice y) := rfl

/-- Naturality of the 2-term cohomology complex: `diffMap ∘ prodMap = toFunDR ∘ diffMap`. -/
theorem BPair.Hom.diffMap_prodMap [IsScalarTower A Be WdR₁] [IsScalarTower A Be WdR₂]
    {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁} {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂}
    (f : BPair.Hom W₁ W₂) (p : We₁ × W₁.lattice) :
    W₂.diffMap A (f.prodMap A p) = f.toFunDR (W₁.diffMap A p) := by
  rcases p with ⟨x, y⟩; simp [f.comm_toBdR]

/-- Exactness of the degree-0 sequence on a short exact sequence of $B$-pairs. -/
theorem BPair.IsShortExact.exact_prodMap {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁}
    {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂} {W₃ : BPair G Be BdRPlus BdR We₃ WdR₃}
    {f : BPair.Hom W₁ W₂} {g : BPair.Hom W₂ W₃} (h : BPair.IsShortExact f g) :
    Function.Injective (f.prodMap A) ∧
      Function.Exact (f.prodMap A) (g.prodMap A) ∧
      Function.Surjective (g.prodMap A) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hp
    exact Prod.ext (h.injective_e (congrArg Prod.fst hp))
      (h.injective_lattice (congrArg Prod.snd hp))
  · intro ⟨x, y⟩
    refine ⟨fun h0 ↦ ?_, fun ⟨⟨x₁, y₁⟩, hxy⟩ ↦ ?_⟩
    · rcases (h.exact_e x).mp (congrArg Prod.fst h0) with ⟨x₁, rfl⟩
      rcases (h.exact_lattice y).mp (congrArg Prod.snd h0) with ⟨y₁, rfl⟩
      exact ⟨(x₁, y₁), rfl⟩
    · have hx : f.toFunE x₁ = x := congrArg Prod.fst hxy
      have hy : f.toFunLattice y₁ = y := congrArg Prod.snd hxy
      exact Prod.ext (by change g.toFunE x = 0; rw [← hx]; exact h.exact_e.apply_apply_eq_zero x₁)
        (by change g.toFunLattice y = 0; rw [← hy]; exact h.exact_lattice.apply_apply_eq_zero y₁)
  · intro ⟨x₃, y₃⟩
    rcases h.surjective_e x₃ with ⟨x₂, rfl⟩
    rcases h.surjective_lattice y₃ with ⟨y₂, rfl⟩
    exact ⟨(x₂, y₂), rfl⟩

/-- Left exactness on kernels of `diffMap` for a short exact sequence of $B$-pairs. -/
theorem BPair.IsShortExact.exact_ker_diffMap [IsScalarTower A Be WdR₁] [IsScalarTower A Be WdR₂]
    {W₁ : BPair G Be BdRPlus BdR We₁ WdR₁} {W₂ : BPair G Be BdRPlus BdR We₂ WdR₂}
    {W₃ : BPair G Be BdRPlus BdR We₃ WdR₃}
    {f : BPair.Hom W₁ W₂} {g : BPair.Hom W₂ W₃} (h : BPair.IsShortExact f g) :
    ∀ p ∈ LinearMap.ker (W₂.diffMap A),
      g.prodMap A p = 0 ↔ ∃ q ∈ LinearMap.ker (W₁.diffMap A), f.prodMap A q = p := by
  intro p hp
  have hex := (h.exact_prodMap A).2.1 p
  refine ⟨fun hgp ↦ ?_, fun ⟨q, _, hq⟩ ↦ hex.mpr ⟨q, hq⟩⟩
  rcases hex.mp hgp with ⟨q, rfl⟩
  refine ⟨q, ?_, rfl⟩
  rw [LinearMap.mem_ker] at hp ⊢
  exact h.injective_dR (by rw [← f.diffMap_prodMap A, hp, map_zero])

end DiffComplexMaps

end DiffComplex

end BPairTheory

/-! ### 5. Canonical Bloch–Kato subspaces `H^1_e`, `H^1_{g,J}`, `H^1_g` -/

section BlochKato

variable {A H1 H1e H1' H1e' ι : Type*} [CommSemiring A]
  [AddCommMonoid H1] [Module A H1] [AddCommMonoid H1e] [Module A H1e]
  [AddCommMonoid H1'] [Module A H1'] [AddCommMonoid H1e'] [Module A H1e']
  {H1dR H1dR' : ι → Type*}
  [∀ σ, AddCommMonoid (H1dR σ)] [∀ σ, Module A (H1dR σ)]
  [∀ σ, AddCommMonoid (H1dR' σ)] [∀ σ, Module A (H1dR' σ)]

/-- The exponential Bloch–Kato subspace `H^1_e = ker(toHe : H1 → H1e)`. -/
def blochKatoH1e (toHe : H1 →ₗ[A] H1e) : Submodule A H1 := LinearMap.ker toHe
theorem blochKatoH1e_def (toHe : H1 →ₗ[A] H1e) : blochKatoH1e toHe = LinearMap.ker toHe := rfl
@[simp, grind =] theorem mem_blochKatoH1e_iff {toHe : H1 →ₗ[A] H1e} {x : H1} :
    x ∈ blochKatoH1e toHe ↔ toHe x = 0 := Iff.rfl

/-- The partial geometric Bloch–Kato subspace `H^1_{g,J} = ⋂_{σ ∈ J} ker(toHdR σ)`. -/
def blochKatoH1gOn (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) (J : Set ι) : Submodule A H1 :=
  ⨅ σ ∈ J, LinearMap.ker (toHdR σ)
theorem blochKatoH1gOn_def (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) (J : Set ι) :
    blochKatoH1gOn toHdR J = ⨅ σ ∈ J, LinearMap.ker (toHdR σ) := rfl
@[simp, grind =] theorem mem_blochKatoH1gOn_iff {toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ}
    {J : Set ι} {x : H1} : x ∈ blochKatoH1gOn toHdR J ↔ ∀ σ ∈ J, toHdR σ x = 0 := by
  simp [blochKatoH1gOn_def]

/-- The full geometric Bloch–Kato subspace `H^1_g = H^1_{g, univ}`. -/
def blochKatoH1g (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) : Submodule A H1 :=
  blochKatoH1gOn toHdR Set.univ
theorem blochKatoH1g_def (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) :
    blochKatoH1g toHdR = blochKatoH1gOn toHdR Set.univ := rfl
@[simp, grind =] theorem mem_blochKatoH1g_iff {toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ} {x : H1} :
    x ∈ blochKatoH1g toHdR ↔ ∀ σ : ι, toHdR σ x = 0 := by simp [blochKatoH1g_def]

@[simp] theorem blochKatoH1gOn_empty (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) :
    blochKatoH1gOn toHdR ∅ = ⊤ := by ext x; simp
@[simp] theorem blochKatoH1gOn_singleton (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) (σ : ι) :
    blochKatoH1gOn toHdR {σ} = LinearMap.ker (toHdR σ) := by ext x; simp

/-- `blochKatoH1gOn` is antitone in the subset `J ⊆ ι`. -/
theorem blochKatoH1gOn_anti (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) :
    Antitone (blochKatoH1gOn toHdR) := by
  intro J₁ J₂ hJ x hx; rw [mem_blochKatoH1gOn_iff] at hx ⊢; exact fun σ hσ ↦ hx σ (hJ hσ)

theorem blochKatoH1gOn_union (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) (J₁ J₂ : Set ι) :
    blochKatoH1gOn toHdR (J₁ ∪ J₂) = blochKatoH1gOn toHdR J₁ ⊓ blochKatoH1gOn toHdR J₂ := by
  ext x; simp only [mem_blochKatoH1gOn_iff, Set.mem_union, Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨fun σ hσ ↦ h σ (Or.inl hσ), fun σ hσ ↦ h σ (Or.inr hσ)⟩,
    fun ⟨h₁, h₂⟩ σ hσ ↦ hσ.elim (h₁ σ) (h₂ σ)⟩

theorem blochKatoH1g_le_blochKatoH1gOn (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) (J : Set ι) :
    blochKatoH1g toHdR ≤ blochKatoH1gOn toHdR J :=
  blochKatoH1gOn_anti toHdR (Set.subset_univ J)

/-- Vanishing of the comparison maps on `J` implies `H^1_{g,J} = ⊤`. -/
theorem blochKatoH1gOn_eq_top_of_eq_zero {toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ} {J : Set ι}
    (h : ∀ σ ∈ J, toHdR σ = 0) : blochKatoH1gOn toHdR J = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_blochKatoH1gOn_iff.mpr fun σ hσ ↦ by
    rw [h σ hσ, LinearMap.zero_apply]

/-- `blochKatoH1gOn` equals the kernel of the product comparison map `H1 → ∏ σ : J, H1dR σ`. -/
theorem blochKatoH1gOn_eq_ker_pi (toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ) (J : Set ι) :
    blochKatoH1gOn toHdR J = LinearMap.ker (LinearMap.pi fun σ : J ↦ toHdR σ.1) := by
  ext x; simp [funext_iff]

/-- If every `toHdR σ` (`σ ∈ J`) factors through `toHe`, then `H^1_e ≤ H^1_{g,J}`. -/
theorem blochKatoH1e_le_blochKatoH1gOn {toHe : H1 →ₗ[A] H1e}
    {toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ} {J : Set ι}
    (hfac : ∀ σ ∈ J, ∃ ψ : H1e →ₗ[A] H1dR σ, ψ.comp toHe = toHdR σ) :
    blochKatoH1e toHe ≤ blochKatoH1gOn toHdR J := fun x hx ↦
  mem_blochKatoH1gOn_iff.mpr fun σ hσ ↦ by
    rcases hfac σ hσ with ⟨ψ, hψ⟩
    rw [← hψ, LinearMap.comp_apply, mem_blochKatoH1e_iff.mp hx, map_zero]

/-- If every `toHdR σ` factors through `toHe`, then `H^1_e ≤ H^1_g`. -/
theorem blochKatoH1e_le_blochKatoH1g {toHe : H1 →ₗ[A] H1e}
    {toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ}
    (hfac : ∀ σ : ι, ∃ ψ : H1e →ₗ[A] H1dR σ, ψ.comp toHe = toHdR σ) :
    blochKatoH1e toHe ≤ blochKatoH1g toHdR :=
  blochKatoH1e_le_blochKatoH1gOn fun σ _ ↦ hfac σ

/-- Functoriality of `blochKatoH1e` along commuting linear maps. -/
theorem map_blochKatoH1e_le {toHe : H1 →ₗ[A] H1e} {toHe' : H1' →ₗ[A] H1e'}
    {f : H1 →ₗ[A] H1'} {fe : H1e →ₗ[A] H1e'} (hcomm : fe.comp toHe = toHe'.comp f) :
    (blochKatoH1e toHe).map f ≤ blochKatoH1e toHe' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_blochKatoH1e_iff, ← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply,
    mem_blochKatoH1e_iff.mp hx, map_zero]

/-- Functoriality of `blochKatoH1gOn` along commuting linear maps. -/
theorem map_blochKatoH1gOn_le {toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ}
    {toHdR' : ∀ σ : ι, H1' →ₗ[A] H1dR' σ} {J : Set ι}
    {f : H1 →ₗ[A] H1'} {fdR : ∀ σ : ι, H1dR σ →ₗ[A] H1dR' σ}
    (hcomm : ∀ σ ∈ J, (fdR σ).comp (toHdR σ) = (toHdR' σ).comp f) :
    (blochKatoH1gOn toHdR J).map f ≤ blochKatoH1gOn toHdR' J := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_blochKatoH1gOn_iff.mpr fun σ hσ ↦ ?_
  rw [← LinearMap.comp_apply, ← hcomm σ hσ, LinearMap.comp_apply,
    mem_blochKatoH1gOn_iff.mp hx σ hσ, map_zero]

/-- Functoriality of `blochKatoH1g` along commuting linear maps. -/
theorem map_blochKatoH1g_le {toHdR : ∀ σ : ι, H1 →ₗ[A] H1dR σ}
    {toHdR' : ∀ σ : ι, H1' →ₗ[A] H1dR' σ}
    {f : H1 →ₗ[A] H1'} {fdR : ∀ σ : ι, H1dR σ →ₗ[A] H1dR' σ}
    (hcomm : ∀ σ : ι, (fdR σ).comp (toHdR σ) = (toHdR' σ).comp f) :
    (blochKatoH1g toHdR).map f ≤ blochKatoH1g toHdR' :=
  map_blochKatoH1gOn_le fun σ _ ↦ hcomm σ

end BlochKato

/-! ### 6. Perfect-pairing orthogonality and quotient pairings -/

section PerfectPairingOrthogonality

variable {E V W V₁ W₁ V₂ W₂ : Type*} [Field E]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
  [AddCommGroup V₁] [Module E V₁] [AddCommGroup W₁] [Module E W₁]
  [AddCommGroup V₂] [Module E V₂] [AddCommGroup W₂] [Module E W₂]

/-- The right orthogonal complement `U^⊥ = {w ∈ W | ∀ u ∈ U, B u w = 0}`. -/
def pairingOrthRight (B : V →ₗ[E] W →ₗ[E] E) (U : Submodule E V) : Submodule E W where
  carrier := {w : W | ∀ u ∈ U, B u w = 0}
  zero_mem' u _ := map_zero (B u)
  add_mem' hw₁ hw₂ u hu := by rw [map_add, hw₁ u hu, hw₂ u hu, add_zero]
  smul_mem' _ _ hw u hu := by rw [map_smul, hw u hu, smul_zero]

theorem pairingOrthRight_def (B : V →ₗ[E] W →ₗ[E] E) (U : Submodule E V) :
    (pairingOrthRight B U : Set W) = {w : W | ∀ u ∈ U, B u w = 0} := rfl
@[simp, grind =] theorem mem_pairingOrthRight_iff {B : V →ₗ[E] W →ₗ[E] E} {U : Submodule E V}
    {w : W} : w ∈ pairingOrthRight B U ↔ ∀ u ∈ U, B u w = 0 := Iff.rfl

/-- The left orthogonal complement `T^⊥ = {v ∈ V | ∀ w ∈ T, B v w = 0}`. -/
def pairingOrthLeft (B : V →ₗ[E] W →ₗ[E] E) (T : Submodule E W) : Submodule E V :=
  pairingOrthRight B.flip T
theorem pairingOrthLeft_def (B : V →ₗ[E] W →ₗ[E] E) (T : Submodule E W) :
    pairingOrthLeft B T = pairingOrthRight B.flip T := rfl
@[simp, grind =] theorem mem_pairingOrthLeft_iff {B : V →ₗ[E] W →ₗ[E] E} {T : Submodule E W}
    {v : V} : v ∈ pairingOrthLeft B T ↔ ∀ w ∈ T, B v w = 0 := Iff.rfl

theorem pairingOrthRight_anti (B : V →ₗ[E] W →ₗ[E] E) : Antitone (pairingOrthRight B) :=
  fun _ _ h _ hw u hu ↦ hw u (h hu)
theorem pairingOrthLeft_anti (B : V →ₗ[E] W →ₗ[E] E) : Antitone (pairingOrthLeft B) :=
  pairingOrthRight_anti B.flip
@[simp] theorem pairingOrthRight_bot (B : V →ₗ[E] W →ₗ[E] E) : pairingOrthRight B ⊥ = ⊤ := by
  ext w; simp
@[simp] theorem pairingOrthLeft_bot (B : V →ₗ[E] W →ₗ[E] E) : pairingOrthLeft B ⊥ = ⊤ := by
  ext v; simp
theorem le_pairingOrthLeft_pairingOrthRight (B : V →ₗ[E] W →ₗ[E] E) (U : Submodule E V) :
    U ≤ pairingOrthLeft B (pairingOrthRight B U) := fun _ hu _ hw ↦ hw _ hu
theorem le_pairingOrthRight_pairingOrthLeft (B : V →ₗ[E] W →ₗ[E] E) (T : Submodule E W) :
    T ≤ pairingOrthRight B (pairingOrthLeft B T) := fun _ ht _ hv ↦ hv _ ht

theorem pairingOrthRight_eq_comap_dualAnnihilator (B : V →ₗ[E] W →ₗ[E] E) (U : Submodule E V) :
    pairingOrthRight B U = U.dualAnnihilator.comap B.flip := by
  ext w; simp [Submodule.mem_dualAnnihilator]

theorem pairingOrthLeft_eq_comap_dualAnnihilator (B : V →ₗ[E] W →ₗ[E] E) (T : Submodule E W) :
    pairingOrthLeft B T = T.dualAnnihilator.comap B := by
  ext v; simp [Submodule.mem_dualAnnihilator]

/-- Over a field, a nondegenerate bilinear pairing with finite-dimensional left space is perfect. -/
theorem isPerfPair_of_nondegenerate [FiniteDimensional E V] {B : V →ₗ[E] W →ₗ[E] E}
    (hB : B.Nondegenerate) : B.IsPerfPair :=
  LinearMap.IsPerfPair.of_injective
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hB.1))
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hB.2))

/-- Dimension identity `finrank E U + finrank E (pairingOrthRight B U) = finrank E V`. -/
theorem finrank_orthogonal_add [FiniteDimensional E V] {B : V →ₗ[E] W →ₗ[E] E} [B.IsPerfPair]
    (U : Submodule E V) :
    Module.finrank E U + Module.finrank E (pairingOrthRight B U) = Module.finrank E V := by
  have heq : pairingOrthRight B U = U.dualAnnihilator.map B.flip.toPerfPair.symm.toLinearMap := by
    ext w
    rw [pairingOrthRight_eq_comap_dualAnnihilator, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨fun hw ↦ ⟨B.flip w, hw, B.flip.toPerfPair.symm_apply_apply w⟩, ?_⟩
    rintro ⟨φ, hφ, rfl⟩
    change B.flip (B.flip.toPerfPair.symm φ) ∈ U.dualAnnihilator
    rwa [B.flip.apply_symm_toPerfPair_self]
  rw [heq, (B.flip.toPerfPair.symm.submoduleMap U.dualAnnihilator).symm.finrank_eq]
  exact Subspace.finrank_add_finrank_dualAnnihilator_eq U

/-- Symmetric dimension identity `finrank E T + finrank E (pairingOrthLeft B T) = finrank E W`. -/
theorem finrank_orthogonal_add_right [FiniteDimensional E W] {B : V →ₗ[E] W →ₗ[E] E}
    [B.IsPerfPair] (T : Submodule E W) :
    Module.finrank E T + Module.finrank E (pairingOrthLeft B T) = Module.finrank E W :=
  finrank_orthogonal_add (B := B.flip) T

/-- Double-orthogonal theorem `(U^⊥)^⊥ = U` for any perfect pairing over a field. -/
theorem pairingOrthLeft_pairingOrthRight {B : V →ₗ[E] W →ₗ[E] E} [B.IsPerfPair]
    (U : Submodule E V) : pairingOrthLeft B (pairingOrthRight B U) = U := by
  refine le_antisymm (fun v hv ↦ ?_) (le_pairingOrthLeft_pairingOrthRight B U)
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  have hw : B.flip.toPerfPair.symm φ ∈ pairingOrthRight B U := fun u hu ↦ by
    rw [B.apply_toPerfPair_flip φ u]; exact (Submodule.mem_dualAnnihilator φ).mp hφ u hu
  have h0 : B v (B.flip.toPerfPair.symm φ) = 0 := hv _ hw
  rwa [B.apply_toPerfPair_flip φ v] at h0

/-- Symmetric double-orthogonal theorem `(T^⊥)^⊥ = T`. -/
theorem pairingOrthRight_pairingOrthLeft {B : V →ₗ[E] W →ₗ[E] E} [B.IsPerfPair]
    (T : Submodule E W) : pairingOrthRight B (pairingOrthLeft B T) = T :=
  pairingOrthLeft_pairingOrthRight (B := B.flip) T

/-- The induced bilinear pairing `(V ⧸ U) →ₗ[E] pairingOrthRight B U →ₗ[E] E`. -/
def pairingQuotOrth (B : V →ₗ[E] W →ₗ[E] E) (U : Submodule E V) :
    (V ⧸ U) →ₗ[E] (pairingOrthRight B U) →ₗ[E] E :=
  U.liftQ
    { toFun := fun v ↦ (B v).comp (pairingOrthRight B U).subtype
      map_add' := fun _ _ ↦ by ext w; simp
      map_smul' := fun _ _ ↦ by ext w; simp }
    (fun _ hu ↦ by ext w; exact w.2 _ hu)

@[simp, grind =] theorem pairingQuotOrth_apply (B : V →ₗ[E] W →ₗ[E] E) (U : Submodule E V)
    (v : V) (w : pairingOrthRight B U) :
    pairingQuotOrth B U (Submodule.Quotient.mk v) w = B v w.1 := rfl

/-- The induced quotient pairing `(V ⧸ U) × U^⊥ → E` is a perfect pairing. -/
theorem isPerfPair_pairingQuotOrth [FiniteDimensional E V] {B : V →ₗ[E] W →ₗ[E] E}
    [B.IsPerfPair] (U : Submodule E V) : (pairingQuotOrth B U).IsPerfPair := by
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · rw [injective_iff_map_eq_zero]
    intro q hq
    rcases Submodule.Quotient.mk_surjective U q with ⟨v, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    have hv : v ∈ pairingOrthLeft B (pairingOrthRight B U) := fun w hw ↦
      DFunLike.congr_fun hq ⟨w, hw⟩
    rwa [pairingOrthLeft_pairingOrthRight] at hv
  · rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext
    have h0 : B.flip w.1 = 0 := by ext v; exact DFunLike.congr_fun hw (Submodule.Quotient.mk v)
    exact (LinearMap.IsPerfPair.bijective_right B).injective (by simpa using h0)

/-- The induced quotient pairing `(V ⧸ U) × U^⊥ → E` is nondegenerate. -/
theorem nondegenerate_pairingQuotOrth [FiniteDimensional E V] {B : V →ₗ[E] W →ₗ[E] E}
    [B.IsPerfPair] (U : Submodule E V) : (pairingQuotOrth B U).Nondegenerate :=
  (isPerfPair_pairingQuotOrth U).nondegenerate

/-- Given pairings `B₁ : V₁ × W₁ → E`, `B₂ : V₂ × W₂ → E` and adjoint maps `f : V₁ → V₂`,
`g : W₂ → W₁` satisfying `B₁ x (g y) = B₂ (f x) y`, the induced bilinear pairing on
`LinearMap.range f × LinearMap.range g → E` sends `(f x, g y) ↦ B₁ x (g y) = B₂ (f x) y`. -/
noncomputable def adjointInducedPairing {B₁ : V₁ →ₗ[E] W₁ →ₗ[E] E} {B₂ : V₂ →ₗ[E] W₂ →ₗ[E] E}
    (f : V₁ →ₗ[E] V₂) (g : W₂ →ₗ[E] W₁) (hadj : ∀ x y, B₁ x (g y) = B₂ (f x) y) :
    LinearMap.range f →ₗ[E] LinearMap.range g →ₗ[E] E :=
  (Submodule.liftQ (LinearMap.ker f)
    { toFun := fun x ↦ (B₁ x).comp (LinearMap.range g).subtype
      map_add' := fun _ _ ↦ by ext w; simp
      map_smul' := fun _ _ ↦ by ext w; simp }
    (fun x hx ↦ by
      ext ⟨_, ⟨y, rfl⟩⟩
      change B₁ x (g y) = 0
      rw [hadj, LinearMap.mem_ker.mp hx, map_zero, LinearMap.zero_apply])).comp
    f.quotKerEquivRange.symm.toLinearMap

/-- Evaluation of `adjointInducedPairing` in terms of `B₁` and a preimage `x` for `f x`. -/
theorem adjointInducedPairing_apply_left {B₁ : V₁ →ₗ[E] W₁ →ₗ[E] E} {B₂ : V₂ →ₗ[E] W₂ →ₗ[E] E}
    (f : V₁ →ₗ[E] V₂) (g : W₂ →ₗ[E] W₁) (hadj : ∀ x y, B₁ x (g y) = B₂ (f x) y)
    (x : V₁) (w : LinearMap.range g) :
    adjointInducedPairing f g hadj ⟨f x, ⟨x, rfl⟩⟩ w = B₁ x w.1 := by
  have hq : f.quotKerEquivRange.symm ⟨f x, ⟨x, rfl⟩⟩ = Submodule.Quotient.mk x :=
    f.quotKerEquivRange.symm_apply_eq.mpr rfl
  rw [adjointInducedPairing, LinearMap.comp_apply, LinearEquiv.coe_coe, hq]
  rfl

/-- Evaluation of `adjointInducedPairing` is independent of the choice of preimage `y` for `g y`. -/
theorem adjointInducedPairing_apply {B₁ : V₁ →ₗ[E] W₁ →ₗ[E] E} {B₂ : V₂ →ₗ[E] W₂ →ₗ[E] E}
    (f : V₁ →ₗ[E] V₂) (g : W₂ →ₗ[E] W₁) (hadj : ∀ x y, B₁ x (g y) = B₂ (f x) y)
    (v : LinearMap.range f) (y : W₂) :
    adjointInducedPairing f g hadj v ⟨g y, ⟨y, rfl⟩⟩ = B₂ v.1 y := by
  rcases v with ⟨_, ⟨x, rfl⟩⟩; rw [adjointInducedPairing_apply_left, hadj]

/-- When `B₁` is a finite-dimensional perfect pairing and
`LinearMap.range g = pairingOrthRight B₁ (LinearMap.ker f)`, `adjointInducedPairing` is perfect. -/
theorem isPerfPair_adjointInducedPairing [FiniteDimensional E V₁]
    {B₁ : V₁ →ₗ[E] W₁ →ₗ[E] E} [B₁.IsPerfPair] {B₂ : V₂ →ₗ[E] W₂ →ₗ[E] E}
    (f : V₁ →ₗ[E] V₂) (g : W₂ →ₗ[E] W₁) (hadj : ∀ x y, B₁ x (g y) = B₂ (f x) y)
    (hgr : LinearMap.range g = pairingOrthRight B₁ (LinearMap.ker f)) :
    (adjointInducedPairing f g hadj).IsPerfPair := by
  have hfin : FiniteDimensional E (LinearMap.range f) := f.quotKerEquivRange.finiteDimensional
  refine LinearMap.IsPerfPair.of_injective ?_ ?_
  · rw [injective_iff_map_eq_zero]
    rintro ⟨_, ⟨x, rfl⟩⟩ hx
    apply Subtype.ext; change f x = 0
    rw [← LinearMap.mem_ker, ← pairingOrthLeft_pairingOrthRight (B := B₁) (LinearMap.ker f),
      ← hgr]
    intro w hw
    have h0 := DFunLike.congr_fun hx ⟨w, hw⟩
    rwa [adjointInducedPairing_apply_left] at h0
  · rw [injective_iff_map_eq_zero]
    rintro ⟨w, hw⟩ h0
    apply Subtype.ext; change w = 0
    have hB : B₁.flip w = 0 := by
      ext x
      have hx := DFunLike.congr_fun h0 ⟨f x, ⟨x, rfl⟩⟩
      simpa [adjointInducedPairing_apply_left] using hx
    exact (LinearMap.IsPerfPair.bijective_right B₁).injective (by simpa using hB)

end PerfectPairingOrthogonality

/-! ### 7. Non-vacuity and sharpness witnesses over `Fin 2 → ℚ` -/

section Witnesses

private abbrev WitnessRing : Type := Fin 2 → ℚ
private abbrev WitnessGroup : Type := ConjAct WitnessRingˣ
private def witnessScalar (g : WitnessGroup) : ℚ :=
  ((ConjAct.ofConjAct g : WitnessRingˣ) : WitnessRing) 1

private def witnessAct : WitnessGroup →* AddMonoid.End WitnessRing where
  toFun g :=
    { toFun := fun v i ↦ if i = 0 then v 0 else witnessScalar g * v 1
      map_zero' := funext fun i ↦ by fin_cases i <;> simp
      map_add' := fun u v ↦ funext fun i ↦ by fin_cases i <;> simp [mul_add] }
  map_one' := by
    ext v i; fin_cases i
    · rfl
    · change witnessScalar 1 * v 1 = v 1; simp [witnessScalar]
  map_mul' g h := by
    ext v i; fin_cases i
    · rfl
    · change witnessScalar (g * h) * v 1 = witnessScalar g * (witnessScalar h * v 1)
      have hmul : witnessScalar (g * h) = witnessScalar g * witnessScalar h := rfl
      rw [hmul, mul_assoc]

private theorem witnessAct_smul (g : WitnessGroup) (b x : WitnessRing) :
    witnessAct g (b • x) = (g • b) • witnessAct g x := by
  have hcomm : g • b = b := by
    change ((ConjAct.ofConjAct g : WitnessRingˣ) : WitnessRing) * b *
      ((ConjAct.ofConjAct g⁻¹ : WitnessRingˣ) : WitnessRing) = b
    rw [mul_right_comm, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      one_mul]
  rw [hcomm]; funext i; fin_cases i
  · rfl
  · change witnessScalar g * (b 1 * x 1) = b 1 * (witnessScalar g * x 1); ring

private def witnessBPair :
    BPair WitnessGroup WitnessRing WitnessRing WitnessRing WitnessRing WitnessRing where
  actWe := witnessAct
  actWe_smul := witnessAct_smul
  actWdR := witnessAct
  actWdR_smul := witnessAct_smul
  toBdR := LinearMap.id
  toBdR_act _ _ := rfl
  span_toBdR := by simp
  lattice := ⊤
  actWdR_mem_lattice _ {_} _ := trivial
  span_lattice := by simp

private def witnessIdemp : Fin 2 → WitnessRing :=
  fun i ↦ Pi.single (M := fun _ : Fin 2 ↦ ℚ) i 1

private theorem witness_isDeRhamAt_zero : IsDeRhamAt witnessBPair witnessIdemp 0 := by
  intro x hx
  refine Submodule.subset_span ((BPair.mem_compInvariants_iff).mpr ⟨hx, fun g ↦ ?_⟩)
  rcases (BPair.mem_compSubmodule_iff).mp hx with ⟨y, rfl⟩
  funext i; fin_cases i
  · rfl
  · change witnessScalar g * ((witnessIdemp 0 • y) 1) = (witnessIdemp 0 • y) 1
    simp [witnessIdemp]

private theorem witness_not_isDeRhamAt_one : ¬ IsDeRhamAt witnessBPair witnessIdemp 1 := by
  intro h
  have hinv_zero : ∀ y ∈ witnessBPair.compInvariants witnessIdemp 1, y = 0 := by
    intro y hy
    rcases (BPair.mem_compSubmodule_iff).mp hy.1 with ⟨z, rfl⟩
    have h1 : (witnessBPair.actWdR (ConjAct.toConjAct (-1 : WitnessRingˣ))
        (witnessIdemp 1 • z)) 1 = (witnessIdemp 1 • z) 1 :=
      congrFun (hy.2 (ConjAct.toConjAct (-1 : WitnessRingˣ))) 1
    change witnessScalar (ConjAct.toConjAct (-1 : WitnessRingˣ)) * ((witnessIdemp 1 • z) 1) =
      (witnessIdemp 1 • z) 1 at h1
    have hneg : witnessScalar (ConjAct.toConjAct (-1 : WitnessRingˣ)) = -1 := by
      simp [witnessScalar]
    have heq1 : -z 1 = z 1 := by simpa [witnessIdemp, hneg] using h1
    have hz1 : z 1 = 0 := by linarith
    funext i; fin_cases i <;> simp [witnessIdemp, hz1]
  have hspan : witnessIdemp 1 ∈
      Submodule.span WitnessRing (witnessBPair.compInvariants witnessIdemp 1 : Set WitnessRing) :=
    h ((BPair.mem_compSubmodule_iff).mpr ⟨1, by simp⟩)
  rw [Submodule.span_eq_bot.mpr hinv_zero, Submodule.mem_bot] at hspan
  have hne : (witnessIdemp 1) 1 = 1 := by simp [witnessIdemp]
  rw [hspan] at hne; norm_num at hne

/-- Positive non-vacuity witness: there exists a `BPair` over the nontrivial ring `Fin 2 → ℚ`
with complete orthogonal idempotents `e i = Pi.single i 1` that is `0`-de Rham. -/
theorem exists_isDeRhamAt_rat_witness :
    ∃ (W : BPair (ConjAct (Fin 2 → ℚ)ˣ) (Fin 2 → ℚ) (Fin 2 → ℚ) (Fin 2 → ℚ)
        (Fin 2 → ℚ) (Fin 2 → ℚ)),
      IsDeRhamAt W (fun i ↦ Pi.single (M := fun _ : Fin 2 ↦ ℚ) i 1) 0 :=
  ⟨witnessBPair, witness_isDeRhamAt_zero⟩

/-- Negative sharpness witness: there exists a `BPair` over `Fin 2 → ℚ` with nontrivial
`G`-action that is not `1`-de Rham. -/
theorem exists_not_isDeRhamAt_rat_witness :
    ∃ (W : BPair (ConjAct (Fin 2 → ℚ)ˣ) (Fin 2 → ℚ) (Fin 2 → ℚ) (Fin 2 → ℚ)
        (Fin 2 → ℚ) (Fin 2 → ℚ)),
      ¬ IsDeRhamAt W (fun i ↦ Pi.single (M := fun _ : Fin 2 ↦ ℚ) i 1) 1 :=
  ⟨witnessBPair, witness_not_isDeRhamAt_one⟩

/-- Partial de Rhamness witness: there exists a `BPair` over `Fin 2 → ℚ` that is `{0}`-de Rham
but not `univ`-de Rham. -/
theorem exists_partial_isDeRhamOn_rat_witness :
    ∃ (W : BPair (ConjAct (Fin 2 → ℚ)ˣ) (Fin 2 → ℚ) (Fin 2 → ℚ) (Fin 2 → ℚ)
        (Fin 2 → ℚ) (Fin 2 → ℚ)),
      IsDeRhamOn W (fun i ↦ Pi.single (M := fun _ : Fin 2 ↦ ℚ) i 1) {0} ∧
      ¬ IsDeRhamOn W (fun i ↦ Pi.single (M := fun _ : Fin 2 ↦ ℚ) i 1) Set.univ :=
  ⟨witnessBPair, (isDeRhamOn_singleton _ _ _).mpr witness_isDeRhamAt_zero,
    fun h ↦ witness_not_isDeRhamAt_one (h 1 trivial)⟩

end Witnesses

end PadicHodge
