/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import TauCeti.Algebra.Homology.DG.Module.Right.QuasiIso
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne
public import TauCeti.AlgebraicTopology.LocalCoefficient.Representation

/-!
# The Abelian Group and Monoidal Action of Rank-One Local Systems

For a pointed space $(B, b)$ and commutative ring $R$, `TauCeti.RankOneLocalSystem B b R`
(`TauCeti.AlgebraicTopology.DGLocalSystem.RankOne`) twists $C_*(\Omega_b B; R)$ by $\Phi^L$
(`twist`) and DG local systems by $\mathcal{F} \otimes L = (\Phi^L)^* \mathcal{F}$ (`tensor`).
This module constructs the abelian group structure on `RankOneLocalSystem B b R`, group
classifications via $\pi_1(B, b)$ and $\pi_1(B, b)^{\mathrm{ab}}$, contravariant based pullback
and its loop-chain/DG intertwining, algebra automorphisms and categorical autoequivalences
$(-) \otimes L$ preserving and reflecting quasi-isomorphisms and degree-zero concentration, the
classical tensor bridge on path-connected spaces, and the nontrivial $2$-torsion circle sign
witness.

## Main declarations

* `PaperLib.RankOneLocalSystem.instCommGroup`, `PaperLib.RankOneLocalSystem.ofMonodromy`,
  `PaperLib.RankOneLocalSystem.monodromyMulEquiv`,
  `PaperLib.RankOneLocalSystem.abelianizationMulEquiv`,
  `PaperLib.RankOneLocalSystem.instUniqueOfSubsingletonFundamentalGroup`: group structure and
  monodromy classifications.
* `PaperLib.RankOneLocalSystem.pullback`, `PaperLib.RankOneLocalSystem.pullbackTensorIso`:
  contravariant based pullback and $f^*(\mathcal{F} \otimes L') \cong f^*\mathcal{F} \otimes f^*L'$.
* `PaperLib.RankOneLocalSystem.twistAlgEquiv`,
  `PaperLib.RankOneLocalSystem.twistCohomologyAlgEquiv`,
  `PaperLib.RankOneLocalSystem.tensorOneIso`, `PaperLib.RankOneLocalSystem.tensorMulIso`,
  `PaperLib.RankOneLocalSystem.tensorEquivalence`,
  `PaperLib.RankOneLocalSystem.isQuasiIso_tensor_map_iff`,
  `PaperLib.RankOneLocalSystem.isConcentratedInDegreeZero_tensor_obj_iff`: monoidal action.
* `PaperLib.RankOneLocalSystem.tensorClassicalIso`,
  `PaperLib.RankOneLocalSystem.tensorClassicalNatIso`,
  `PaperLib.RankOneLocalSystem.circleSignRankOne`: classical tensor comparison and $2$-torsion
  circle sign witness.

## References

* N. E. Steenrod, *Homology with local coefficients*, Ann. of Math. (1943),
  doi:10.2307/1969099.
* G. W. Whitehead, *Elements of Homotopy Theory*, Springer (1978),
  doi:10.1007/978-1-4612-6318-0.
* Y. Félix, S. Halperin, and J.-C. Thomas, *Rational Homotopy Theory*, Springer (2001),
  doi:10.1007/978-1-4613-0105-9.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press (2002), ISBN 0-521-79540-0.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MulOpposite
open scoped TensorProduct

namespace PaperLib.RankOneLocalSystem

open TauCeti TauCeti.RankOneLocalSystem

universe uM

/-! ### Extensionality and abelian group structure -/

section GroupStructure

variable {B : Type*} [TopologicalSpace B] {b : B} {R : Type*} [CommRing R]

/-- A rank-one local system is determined by its underlying Moore-loop character `ρ`. -/
theorem ρ_injective : Function.Injective (ρ (B := B) (b := b) (R := R)) := by
  rintro ⟨ρ₁, _⟩ ⟨ρ₂, _⟩ rfl; rfl

/-- Two rank-one local systems are equal if they act by the same unit on every Moore loop. -/
@[scoped ext (iff := false)]
theorem ext {L₁ L₂ : RankOneLocalSystem B b R} (h : ∀ γ, L₁.ρ γ = L₂.ρ γ) : L₁ = L₂ :=
  ρ_injective (MonoidHom.ext h)

/-- Two rank-one local systems are equal iff they act by the same unit on every Moore loop. -/
theorem ext_iff {L₁ L₂ : RankOneLocalSystem B b R} : L₁ = L₂ ↔ ∀ γ, L₁.ρ γ = L₂.ρ γ :=
  ⟨fun h _ ↦ h ▸ rfl, ext⟩

/-- Pointwise product of rank-one local systems. -/
scoped instance instMul : Mul (RankOneLocalSystem B b R) where
  mul L₁ L₂ := ⟨L₁.ρ * L₂.ρ, fun _ _ h ↦ by
    rw [MonoidHom.mul_apply, MonoidHom.mul_apply, L₁.eq_of_joined h, L₂.eq_of_joined h]⟩

/-- The Moore-loop character of a product `L₁ * L₂` is the pointwise product `L₁.ρ * L₂.ρ`. -/
@[scoped simp, scoped grind =] theorem mul_ρ (L₁ L₂ : RankOneLocalSystem B b R) :
    (L₁ * L₂).ρ = L₁.ρ * L₂.ρ := by
  rfl

/-- Pointwise quotient of rank-one local systems. -/
scoped instance instDiv : Div (RankOneLocalSystem B b R) where
  div L₁ L₂ := ⟨L₁.ρ / L₂.ρ, fun _ _ h ↦ by
    rw [MonoidHom.div_apply, MonoidHom.div_apply, L₁.eq_of_joined h, L₂.eq_of_joined h]⟩

/-- The Moore-loop character of a quotient `L₁ / L₂` is the pointwise quotient `L₁.ρ / L₂.ρ`. -/
@[scoped simp, scoped grind =] theorem div_ρ (L₁ L₂ : RankOneLocalSystem B b R) :
    (L₁ / L₂).ρ = L₁.ρ / L₂.ρ := by
  rfl

/-- Natural-number tensor powers of a rank-one local system. -/
scoped instance instNatPow : Pow (RankOneLocalSystem B b R) ℕ where
  pow L n := ⟨L.ρ ^ n, fun _ _ h ↦ by
    rw [MonoidHom.pow_apply, MonoidHom.pow_apply, L.eq_of_joined h]⟩

/-- The Moore-loop character of `L ^ n` (`n : ℕ`) is `L.ρ ^ n`. -/
@[scoped simp, scoped grind =] theorem npow_ρ (L : RankOneLocalSystem B b R) (n : ℕ) :
    (L ^ n).ρ = L.ρ ^ n := by
  rfl

/-- Integer tensor powers of a rank-one local system. -/
scoped instance instIntPow : Pow (RankOneLocalSystem B b R) ℤ where
  pow L n := ⟨L.ρ ^ n, fun _ _ h ↦ by
    rw [MonoidHom.zpow_apply, MonoidHom.zpow_apply, L.eq_of_joined h]⟩

/-- The Moore-loop character of `L ^ n` (`n : ℤ`) is `L.ρ ^ n`. -/
@[scoped simp, scoped grind =] theorem zpow_ρ (L : RankOneLocalSystem B b R) (n : ℤ) :
    (L ^ n).ρ = L.ρ ^ n := by
  rfl

/-- Rank-one local systems on `(B, b)` over `R` form an abelian group under pointwise product. -/
scoped instance instCommGroup : CommGroup (RankOneLocalSystem B b R) :=
  ρ_injective.commGroup ρ one_ρ mul_ρ inv_ρ div_ρ (fun L n ↦ npow_ρ L n) (fun L n ↦ zpow_ρ L n)

/-- The `R`-valued character of the trivial rank-one local system `1` is `1`. -/
@[scoped simp, scoped grind =] theorem character_one :
    (1 : RankOneLocalSystem B b R).character = 1 := by
  ext γ; simp

/-- The `R`-valued character of `L₁ * L₂` is the product `L₁.character * L₂.character`. -/
@[scoped simp, scoped grind =] theorem character_mul (L₁ L₂ : RankOneLocalSystem B b R) :
    (L₁ * L₂).character = L₁.character * L₂.character := by ext γ; simp

/-- Evaluating `L⁻¹.character` on a Moore loop `γ` yields the coercion of `(L.ρ γ)⁻¹` to `R`. -/
@[scoped grind =] theorem character_inv (L : RankOneLocalSystem B b R) (γ : MooreLoopSpace B b) :
    L⁻¹.character γ = ↑(L.ρ γ)⁻¹ := by rw [character_apply, inv_ρ, MonoidHom.inv_apply]

/-- The `R`-valued character of `L ^ n` is `L.character ^ n`. -/
@[scoped simp, scoped grind =] theorem character_npow (L : RankOneLocalSystem B b R) (n : ℕ) :
    (L ^ n).character = L.character ^ n := by ext γ; simp

end GroupStructure

/-! ### Monodromy reconstruction and group classification -/

section Classification

variable {B : Type*} [TopologicalSpace B] {b : B} {R : Type*} [CommRing R]

/-- Reconstruct a rank-one local system on `(B, b)` from `χ : FundamentalGroup B b →* Rˣ`, sending
`γ` to `χ (fundamentalGroupHom b γ)⁻¹` (multiplicative by commutativity of `Rˣ`). -/
def ofMonodromy (χ : FundamentalGroup B b →* Rˣ) : RankOneLocalSystem B b R where
  ρ := (MulEquiv.inv Rˣ).toMonoidHom.comp (χ.comp (MooreLoopSpace.fundamentalGroupHom b))
  eq_of_joined γ δ h := by
    have hmk : ZerothHomotopy.mk γ = ZerothHomotopy.mk δ := Quotient.sound h
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.inv_apply, ← map_inv,
      ← MooreLoopSpace.zerothHomotopyEquivFundamentalGroup_mk, hmk]

/-- Defining equation for the Moore-loop character of `ofMonodromy χ`. -/
theorem ofMonodromy_ρ_def (χ : FundamentalGroup B b →* Rˣ) :
    (ofMonodromy χ).ρ =
      (MulEquiv.inv Rˣ).toMonoidHom.comp (χ.comp (MooreLoopSpace.fundamentalGroupHom b)) := by rfl

/-- Evaluating `(ofMonodromy χ).ρ` on a Moore loop `γ` gives
`χ (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹`. -/
@[simp, grind =] theorem ofMonodromy_ρ_apply (χ : FundamentalGroup B b →* Rˣ)
    (γ : MooreLoopSpace B b) :
    (ofMonodromy χ).ρ γ = χ (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ := by
  rw [ofMonodromy_ρ_def, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.inv_apply, map_inv]

/-- The monodromy of `ofMonodromy χ` is `χ`. -/
@[simp, grind =] theorem monodromy_ofMonodromy (χ : FundamentalGroup B b →* Rˣ) :
    (ofMonodromy χ).monodromy = χ := by
  ext g; obtain ⟨γ, hγ⟩ := MooreLoopSpace.fundamentalGroupHom_surjective b g⁻¹
  rw [show g = (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ by rw [hγ, inv_inv],
    monodromy_fundamentalGroupHom_inv, ofMonodromy_ρ_apply]

/-- Every rank-one local system is reconstructed from its monodromy character. -/
@[simp, grind =] theorem ofMonodromy_monodromy (L : RankOneLocalSystem B b R) :
    ofMonodromy L.monodromy = L := by
  ext γ; rw [ofMonodromy_ρ_apply, monodromy_fundamentalGroupHom_inv]

/-- The monodromy map `RankOneLocalSystem B b R → (FundamentalGroup B b →* Rˣ)` is injective. -/
theorem monodromy_injective : Function.Injective (monodromy (B := B) (b := b) (R := R)) :=
  Function.LeftInverse.injective ofMonodromy_monodromy

/-- The monodromy character of the trivial rank-one local system `1` is `1`. -/
@[scoped simp, scoped grind =] theorem monodromy_one :
    (1 : RankOneLocalSystem B b R).monodromy = 1 := by
  ext g; obtain ⟨γ, hγ⟩ := MooreLoopSpace.fundamentalGroupHom_surjective b g⁻¹
  rw [show g = (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ by rw [hγ, inv_inv],
    monodromy_fundamentalGroupHom_inv]; simp

/-- The monodromy character of `L₁ * L₂` is `L₁.monodromy * L₂.monodromy`. -/
@[scoped simp, scoped grind =] theorem monodromy_mul (L₁ L₂ : RankOneLocalSystem B b R) :
    (L₁ * L₂).monodromy = L₁.monodromy * L₂.monodromy := by
  ext g; obtain ⟨γ, hγ⟩ := MooreLoopSpace.fundamentalGroupHom_surjective b g⁻¹
  rw [show g = (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ by rw [hγ, inv_inv], MonoidHom.mul_apply,
    monodromy_fundamentalGroupHom_inv, monodromy_fundamentalGroupHom_inv,
    monodromy_fundamentalGroupHom_inv, mul_ρ, MonoidHom.mul_apply]

/-- The monodromy character of `L⁻¹` is `L.monodromy⁻¹`. -/
@[scoped simp, scoped grind =] theorem monodromy_inv (L : RankOneLocalSystem B b R) :
    L⁻¹.monodromy = L.monodromy⁻¹ := by
  apply mul_left_cancel (a := L.monodromy)
  rw [← monodromy_mul, mul_inv_cancel L, monodromy_one, mul_inv_cancel L.monodromy]

/-- `ofMonodromy χ` is trivial if and only if `χ = 1`. -/
@[simp, grind =] theorem ofMonodromy_eq_one_iff (χ : FundamentalGroup B b →* Rˣ) :
    ofMonodromy χ = 1 ↔ χ = 1 :=
  ⟨fun h ↦ by simpa using congrArg monodromy h, fun h ↦ by subst h; ext γ; simp⟩

/-- **Classification by monodromy**: taking monodromy is a multiplicative group isomorphism
`RankOneLocalSystem B b R ≃* (FundamentalGroup B b →* Rˣ)`. -/
def monodromyMulEquiv : RankOneLocalSystem B b R ≃* (FundamentalGroup B b →* Rˣ) :=
  { toFun := monodromy, invFun := ofMonodromy, left_inv := ofMonodromy_monodromy,
    right_inv := monodromy_ofMonodromy, map_mul' := monodromy_mul }

/-- Evaluating `monodromyMulEquiv` on `L` returns `L.monodromy`. -/
@[simp, grind =] theorem monodromyMulEquiv_apply (L : RankOneLocalSystem B b R) :
    monodromyMulEquiv L = L.monodromy := by rfl

/-- Evaluating `monodromyMulEquiv.symm` on `χ` returns `ofMonodromy χ`. -/
@[simp, grind =] theorem monodromyMulEquiv_symm_apply (χ : FundamentalGroup B b →* Rˣ) :
    monodromyMulEquiv.symm χ = ofMonodromy χ := by rfl

/-- **Abelianization classification**: factoring monodromy characters through
`Group.Abelianization (FundamentalGroup B b)` yields a multiplicative group isomorphism. -/
def abelianizationMulEquiv :
    RankOneLocalSystem B b R ≃* (Group.Abelianization (FundamentalGroup B b) →* Rˣ) :=
  monodromyMulEquiv.trans
    ⟨Group.Abelianization.lift, fun _ _ ↦ by apply Group.Abelianization.hom_ext; ext g; simp⟩

/-- Evaluating `abelianizationMulEquiv` on `L` yields `Group.Abelianization.lift L.monodromy`. -/
@[simp, grind =] theorem abelianizationMulEquiv_apply (L : RankOneLocalSystem B b R) :
    abelianizationMulEquiv L = Group.Abelianization.lift L.monodromy := by rfl

/-- On an element `Group.Abelianization.of g`, `abelianizationMulEquiv L` evaluates to
`L.monodromy g`. -/
@[grind =] theorem abelianizationMulEquiv_apply_of (L : RankOneLocalSystem B b R)
    (g : FundamentalGroup B b) :
    abelianizationMulEquiv L (Group.Abelianization.of g) = L.monodromy g := by
  rw [abelianizationMulEquiv_apply, Group.Abelianization.lift_apply_of]

/-- Evaluating `abelianizationMulEquiv.symm` on `ψ` yields
`ofMonodromy (ψ.comp Group.Abelianization.of)`. -/
@[simp, grind =] theorem abelianizationMulEquiv_symm_apply
    (ψ : Group.Abelianization (FundamentalGroup B b) →* Rˣ) :
    abelianizationMulEquiv.symm ψ = ofMonodromy (ψ.comp Group.Abelianization.of) := by rfl

/-- When `π₁(B, b)` is trivial, `1` is the unique rank-one local system on `(B, b)`. -/
scoped instance instUniqueOfSubsingletonFundamentalGroup [Subsingleton (FundamentalGroup B b)] :
    Unique (RankOneLocalSystem B b R) where
  default := 1
  uniq L := monodromy_injective (MonoidHom.ext fun g ↦ by
    rw [Subsingleton.elim g 1, map_one, map_one])

end Classification

/-! ### Contravariant based pullback and loop-chain intertwining -/

section Pullback

variable {B B' B'' : Type*} [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  {b : B} {b' : B'} {b'' : B''} {R : Type*} [CommRing R]

private lemma loopChain_dgAlgHom_ext {A : Type*} [Ring A] [Algebra R A] {𝒜 : ℤ → Submodule R A}
    [GradedAlgebra 𝒜] {dA : A →ₗ[R] A} {hA : IsDGAlgebra 𝒜 dA}
    {φ ψ : DGAlgHom (loopChain_isDGAlgebra B b R) hA}
    (h : ∀ (n : ℕ) (σ : SingularCube (MooreLoopSpace B b) n),
      φ (cubicalChainLof (MooreLoopSpace B b) R n
        (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ)) =
      ψ (cubicalChainLof (MooreLoopSpace B b) R n
        (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R σ))) : φ = ψ :=
  cubicalChain_dgAlgHom_ext fun n y ↦ by
    induction y using NormalizedCubicalChain.induction_on with
    | zero => simp
    | add x z hx hz => rw [map_add, map_add, map_add, hx, hz]
    | smul r x hx => rw [map_smul, map_smul, map_smul, hx]
    | ofCube σ => exact h n σ

/-- Contravariant **pullback** of rank-one local systems along a based continuous map
`f : (B, b) → (B', b')` as a group homomorphism. -/
def pullback (f : C(B, B')) (hf : f b = b') :
    RankOneLocalSystem B' b' R →* RankOneLocalSystem B b R where
  toFun L' := ⟨L'.ρ.comp (MooreLoopSpace.map f hf),
    fun _ _ h ↦ L'.eq_of_joined (h.map (MooreLoopSpace.map f hf).continuous)⟩
  map_one' := by ext γ; simp
  map_mul' _ _ := by ext γ; simp

/-- The Moore-loop character of `pullback f hf L'` is `L'.ρ.comp (MooreLoopSpace.map f hf)`. -/
@[simp, grind =] theorem pullback_ρ (f : C(B, B')) (hf : f b = b')
    (L' : RankOneLocalSystem B' b' R) :
    (pullback f hf L').ρ = L'.ρ.comp (MooreLoopSpace.map f hf) := by rfl

/-- Evaluating `(pullback f hf L').ρ` on a Moore loop `γ` applies `L'.ρ` to `map f hf γ`. -/
@[grind =] theorem pullback_ρ_apply (f : C(B, B')) (hf : f b = b')
    (L' : RankOneLocalSystem B' b' R) (γ : MooreLoopSpace B b) :
    (pullback f hf L').ρ γ = L'.ρ (MooreLoopSpace.map f hf γ) := by
  rw [pullback_ρ, MonoidHom.comp_apply]; rfl

/-- The `R`-valued character of `pullback f hf L'` is
`L'.character.comp (MooreLoopSpace.map f hf)`. -/
@[simp, grind =] theorem pullback_character (f : C(B, B')) (hf : f b = b')
    (L' : RankOneLocalSystem B' b' R) :
    (pullback f hf L').character = L'.character.comp (MooreLoopSpace.map f hf) := by ext γ; simp

/-- Pulling back along the identity map is the identity homomorphism on `RankOneLocalSystem`. -/
@[simp, grind =] theorem pullback_id :
    pullback (R := R) (.id B) (ContinuousMap.id_apply b) =
      MonoidHom.id (RankOneLocalSystem B b R) := by ext L γ; simp

/-- Contravariant functoriality of `pullback` under composition of based continuous maps. -/
theorem pullback_comp (g : C(B', B'')) (f : C(B, B')) (hg : g b' = b'') (hf : f b = b') :
    pullback (R := R) (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) =
      (pullback f hf).comp (pullback g hg) := by ext L'' γ; simp [MooreLoopSpace.map_comp g f hg hf]

/-- Pullback precomposes monodromy with `FundamentalGroup.mapOfEq f hf`. -/
@[simp, grind =] theorem monodromy_pullback (f : C(B, B')) (hf : f b = b')
    (L' : RankOneLocalSystem B' b' R) :
    (pullback f hf L').monodromy = L'.monodromy.comp (FundamentalGroup.mapOfEq f hf) := by
  ext g; obtain ⟨γ, hγ⟩ := MooreLoopSpace.fundamentalGroupHom_surjective b g⁻¹
  rw [show g = (MooreLoopSpace.fundamentalGroupHom b γ)⁻¹ by rw [hγ, inv_inv], MonoidHom.comp_apply,
    monodromy_fundamentalGroupHom_inv, pullback_ρ_apply, map_inv,
    ← MooreLoopSpace.fundamentalGroupHom_map f hf γ, monodromy_fundamentalGroupHom_inv]

/-- **Intertwining of loop-chain pushforward and rank-one twist** along a based continuous map. -/
theorem loopChainMap_comp_pullback_twist (f : C(B, B')) (hf : f b = b')
    (L' : RankOneLocalSystem B' b' R) :
    (loopChainMap R f hf).comp (pullback f hf L').twist = L'.twist.comp (loopChainMap R f hf) :=
  loopChain_dgAlgHom_ext fun n σ ↦ by
    simp only [DGAlgHom.comp_apply, twist_lof_ofCube, map_smul, loopChainMap_lof,
      NormalizedCubicalChain.map_ofCube, pullback_ρ_apply]; rfl

variable (R) in
/-- **Pullback commutes with rank-one twisting of DG local systems**: natural isomorphism
`f^*(𝓕 ⊗ L') ≅ f^*𝓕 ⊗ f^*L'`. -/
def pullbackTensorIso (f : C(B, B')) (hf : f b = b') (L' : RankOneLocalSystem B' b' R) :
    L'.tensor ⋙ DGLocalSystem.pullback.{uM} R f hf ≅
      DGLocalSystem.pullback.{uM} R f hf ⋙ (pullback f hf L').tensor :=
  (DGRightModuleCat.restrictScalarsComp (loopChainMap R f hf) L'.twist).symm ≪≫
    eqToIso (congrArg DGRightModuleCat.restrictScalars
      (loopChainMap_comp_pullback_twist f hf L').symm) ≪≫
    DGRightModuleCat.restrictScalarsComp (pullback f hf L').twist (loopChainMap R f hf)

private lemma restrictScalarsEquiv_eqToHom_app {C : Type*} [TopologicalSpace C] {c : C}
    {φ ψ : DGAlgHom (loopChain_isDGAlgebra B b R) (loopChain_isDGAlgebra C c R)}
    (hφψ : φ = ψ) (M : DGLocalSystem.{uM} C c R)
    (y : (DGRightModuleCat.restrictScalars φ).obj M) :
    DGRightModuleCat.restrictScalarsEquiv ψ M
      ((eqToHom (congrArg DGRightModuleCat.restrictScalars hφψ)).app M y) =
    DGRightModuleCat.restrictScalarsEquiv φ M y := by subst hφψ; simp

private lemma restrictScalarsEquiv_comp_hom_app {C D : Type*} [TopologicalSpace C]
    [TopologicalSpace D] {c : C} {d : D}
    {f : DGAlgHom (loopChain_isDGAlgebra B b R) (loopChain_isDGAlgebra C c R)}
    {g : DGAlgHom (loopChain_isDGAlgebra C c R) (loopChain_isDGAlgebra D d R)}
    (M : DGLocalSystem.{uM} D d R) (x : (DGRightModuleCat.restrictScalars (g.comp f)).obj M) :
    DGRightModuleCat.restrictScalarsEquiv g M
      (DGRightModuleCat.restrictScalarsEquiv f ((DGRightModuleCat.restrictScalars g).obj M)
        (((DGRightModuleCat.restrictScalarsComp f g).hom.app M) x)) =
      DGRightModuleCat.restrictScalarsEquiv (g.comp f) M x := by
  rw [← Iso.app_hom, DGRightModuleCat.restrictScalarsComp_app,
    DGRightModuleCat.restrictScalarsCompApp_hom_apply]

private lemma restrictScalarsEquiv_comp_inv_app {C D : Type*} [TopologicalSpace C]
    [TopologicalSpace D] {c : C} {d : D}
    {f : DGAlgHom (loopChain_isDGAlgebra B b R) (loopChain_isDGAlgebra C c R)}
    {g : DGAlgHom (loopChain_isDGAlgebra C c R) (loopChain_isDGAlgebra D d R)}
    (M : DGLocalSystem.{uM} D d R)
    (x : (DGRightModuleCat.restrictScalars f).obj ((DGRightModuleCat.restrictScalars g).obj M)) :
    DGRightModuleCat.restrictScalarsEquiv (g.comp f) M
      (((DGRightModuleCat.restrictScalarsComp f g).inv.app M) x) =
      DGRightModuleCat.restrictScalarsEquiv g M
        (DGRightModuleCat.restrictScalarsEquiv f ((DGRightModuleCat.restrictScalars g).obj M) x) :=
  by rw [← Iso.app_inv, DGRightModuleCat.restrictScalarsComp_app,
       DGRightModuleCat.restrictScalarsCompApp_inv_apply]

/-- Carrier action of `(pullbackTensorIso R f hf L').hom.app M` on underlying module elements. -/
theorem restrictScalarsEquiv_pullbackTensorIso_hom_app (f : C(B, B')) (hf : f b = b')
    (L' : RankOneLocalSystem B' b' R) (M : DGLocalSystem.{uM} B' b' R)
    (x : (DGLocalSystem.pullback.{uM} R f hf).obj (L'.tensor.obj M)) :
    DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) M
      (DGRightModuleCat.restrictScalarsEquiv (pullback f hf L').twist
        ((DGLocalSystem.pullback R f hf).obj M) (((pullbackTensorIso R f hf L').hom.app M) x)) =
      DGRightModuleCat.restrictScalarsEquiv L'.twist M
        (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) (L'.tensor.obj M) x) := by
  rw [pullbackTensorIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    NatTrans.comp_app, NatTrans.comp_app, DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
    restrictScalarsEquiv_comp_hom_app,
    restrictScalarsEquiv_eqToHom_app (loopChainMap_comp_pullback_twist f hf L').symm,
    restrictScalarsEquiv_comp_inv_app]

/-- Carrier action of `(pullbackTensorIso R f hf L').inv.app M` on underlying module elements. -/
theorem restrictScalarsEquiv_pullbackTensorIso_inv_app (f : C(B, B')) (hf : f b = b')
    (L' : RankOneLocalSystem B' b' R) (M : DGLocalSystem.{uM} B' b' R)
    (x : (pullback f hf L').tensor.obj ((DGLocalSystem.pullback.{uM} R f hf).obj M)) :
    DGRightModuleCat.restrictScalarsEquiv L'.twist M
      (DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) (L'.tensor.obj M)
        (((pullbackTensorIso R f hf L').inv.app M) x)) =
      DGRightModuleCat.restrictScalarsEquiv (loopChainMap R f hf) M
        (DGRightModuleCat.restrictScalarsEquiv (pullback f hf L').twist
          ((DGLocalSystem.pullback R f hf).obj M) x) := by
  rw [pullbackTensorIso, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, eqToIso.inv,
    NatTrans.comp_app, NatTrans.comp_app, DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
    restrictScalarsEquiv_comp_hom_app,
    restrictScalarsEquiv_eqToHom_app (loopChainMap_comp_pullback_twist f hf L'),
    restrictScalarsEquiv_comp_inv_app]

end Pullback

/-! ### Monoidal twisting autoequivalence and twisting cocycle action -/

section Monoidal

variable {B : Type*} [TopologicalSpace B] {b : B} {R : Type*} [CommRing R]

/-- **Multiplicativity of the loop-chain twist**: $\Phi^{L_1 L_2} = \Phi^{L_1} \circ \Phi^{L_2}$. -/
theorem twist_mul (L₁ L₂ : RankOneLocalSystem B b R) : (L₁ * L₂).twist = L₁.twist.comp L₂.twist :=
  loopChain_dgAlgHom_ext fun n σ ↦ by
    rw [DGAlgHom.comp_apply, twist_lof_ofCube, twist_lof_ofCube, map_smul, twist_lof_ofCube,
      mul_ρ, MonoidHom.mul_apply, Units.val_mul, mul_comm]
    exact @mul_smul R (loopChainAlgebra B b R) _ _ (L₂.ρ (σ 0) : R) (L₁.ρ (σ 0) : R) _

/-- Loop-chain twists by rank-one local systems commute pairwise. -/
theorem twist_comm (L₁ L₂ : RankOneLocalSystem B b R) :
    L₁.twist.comp L₂.twist = L₂.twist.comp L₁.twist := by rw [← twist_mul, mul_comm, twist_mul]

/-- The loop-chain twist $\Phi^L$ determines $L$ faithfully via augmentation on $0$-cubes. -/
theorem twist_injective : Function.Injective (twist (B := B) (b := b) (R := R)) := by
  intro L₁ L₂ h; ext γ : 1; apply Units.ext
  let c := cubicalChainLof (MooreLoopSpace B b) R 0
    (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R (SingularCube.point γ))
  simpa [c, SingularCube.point_apply] using
    congrArg (fun φ : DGAlgHom _ _ ↦ loopChainAugmentation B b R (φ c)) h

/-- The loop-chain twist `L.twist` equals the identity DG algebra morphism iff `L = 1`. -/
@[scoped simp, scoped grind =] theorem twist_eq_id_iff (L : RankOneLocalSystem B b R) :
    L.twist = DGAlgHom.id (loopChain_isDGAlgebra B b R) ↔ L = 1 :=
  ⟨fun h ↦ twist_injective (h.trans twist_one.symm), fun h ↦ h ▸ twist_one⟩

private lemma dgAlgHom_toAlgHom_comp_eq_id
    {φ ψ : DGAlgHom (loopChain_isDGAlgebra B b R) (loopChain_isDGAlgebra B b R)}
    (h : φ.comp ψ = DGAlgHom.id (loopChain_isDGAlgebra B b R)) :
    φ.toGradedAlgHom.toAlgHom.comp ψ.toGradedAlgHom.toAlgHom = AlgHom.id R _ :=
  AlgHom.ext fun a ↦ by
    rw [AlgHom.comp_apply, AlgHom.id_apply, GradedAlgHom.coe_toAlgHom, GradedAlgHom.coe_toAlgHom,
      DGAlgHom.coe_toGradedAlgHom, DGAlgHom.coe_toGradedAlgHom, ← DGAlgHom.comp_apply, h,
      DGAlgHom.id_apply]

/-- The loop-chain twist $\Phi^L$ packaged as an $R$-algebra automorphism of
`loopChainAlgebra B b R`, with inverse $\Phi^{L^{-1}}$. -/
def twistAlgEquiv (L : RankOneLocalSystem B b R) :
    loopChainAlgebra B b R ≃ₐ[R] loopChainAlgebra B b R :=
  AlgEquiv.ofAlgHom L.twist.toGradedAlgHom.toAlgHom L⁻¹.twist.toGradedAlgHom.toAlgHom
    (dgAlgHom_toAlgHom_comp_eq_id L.twist_comp_twist_inv)
    (dgAlgHom_toAlgHom_comp_eq_id L.twist_inv_comp_twist)

/-- Evaluating `twistAlgEquiv L` on a loop chain `a` yields `L.twist a`. -/
@[simp, grind =] theorem twistAlgEquiv_apply (L : RankOneLocalSystem B b R)
    (a : loopChainAlgebra B b R) : twistAlgEquiv L a = L.twist a := by rfl

/-- The inverse of `twistAlgEquiv L` is `twistAlgEquiv L⁻¹`. -/
@[simp, grind =] theorem twistAlgEquiv_symm (L : RankOneLocalSystem B b R) :
    (twistAlgEquiv L).symm = twistAlgEquiv L⁻¹ := by ext a; rfl

private lemma cohomologyMap_toAlgHom_comp_eq_id
    {φ ψ : DGAlgHom (loopChain_isDGAlgebra B b R) (loopChain_isDGAlgebra B b R)}
    (h : φ.comp ψ = DGAlgHom.id (loopChain_isDGAlgebra B b R)) :
    φ.cohomologyMap.toAlgHom.comp ψ.cohomologyMap.toAlgHom = AlgHom.id R _ :=
  AlgHom.ext fun c ↦ by
    rw [AlgHom.comp_apply, AlgHom.id_apply, GradedAlgHom.coe_toAlgHom, GradedAlgHom.coe_toAlgHom,
      ← GradedAlgHom.comp_apply, ← DGAlgHom.cohomologyMap_comp, h, DGAlgHom.cohomologyMap_id,
      GradedAlgHom.id_apply]

/-- The $R$-algebra automorphism of $H(C_*(\Omega_b B; R))$ induced by $\Phi^L$. -/
def twistCohomologyAlgEquiv (L : RankOneLocalSystem B b R) :
    (loopChain_isDGAlgebra B b R).Cohomology ≃ₐ[R] (loopChain_isDGAlgebra B b R).Cohomology :=
  AlgEquiv.ofAlgHom L.twist.cohomologyMap.toAlgHom L⁻¹.twist.cohomologyMap.toAlgHom
    (cohomologyMap_toAlgHom_comp_eq_id L.twist_comp_twist_inv)
    (cohomologyMap_toAlgHom_comp_eq_id L.twist_inv_comp_twist)

/-- Evaluating `twistCohomologyAlgEquiv L` on a cohomology class `c` yields
`L.twist.cohomologyMap c`. -/
@[simp, grind =] theorem twistCohomologyAlgEquiv_apply (L : RankOneLocalSystem B b R)
    (c : (loopChain_isDGAlgebra B b R).Cohomology) :
    twistCohomologyAlgEquiv L c = L.twist.cohomologyMap c := by rfl

/-- The inverse of `twistCohomologyAlgEquiv L` is `twistCohomologyAlgEquiv L⁻¹`. -/
@[simp, grind =] theorem twistCohomologyAlgEquiv_symm (L : RankOneLocalSystem B b R) :
    (twistCohomologyAlgEquiv L).symm = twistCohomologyAlgEquiv L⁻¹ := by ext c; rfl

/-- Twisting DG local systems by `1` is naturally isomorphic to the identity endofunctor. -/
def tensorOneIso : (1 : RankOneLocalSystem B b R).tensor ≅ 𝟭 (DGLocalSystem.{uM} B b R) :=
  eqToIso (congrArg DGRightModuleCat.restrictScalars twist_one) ≪≫
    DGRightModuleCat.restrictScalarsId

/-- Carrier action of `tensorOneIso.hom.app M` on underlying module elements. -/
theorem tensorOneIso_hom_app_apply (M : DGLocalSystem.{uM} B b R)
    (x : (1 : RankOneLocalSystem B b R).tensor.obj M) :
    (tensorOneIso.hom.app M) x =
      DGRightModuleCat.restrictScalarsEquiv (1 : RankOneLocalSystem B b R).twist M x := by
  rw [tensorOneIso, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, DGRightModuleCat.comp_apply,
    ← Iso.app_hom, DGRightModuleCat.restrictScalarsId_app,
    DGRightModuleCat.restrictScalarsIdApp_hom_apply, restrictScalarsEquiv_eqToHom_app twist_one]

/-- Carrier action of `tensorOneIso.inv.app M` on underlying module elements. -/
theorem restrictScalarsEquiv_tensorOneIso_inv_app (M : DGLocalSystem.{uM} B b R) (m : M) :
    DGRightModuleCat.restrictScalarsEquiv (1 : RankOneLocalSystem B b R).twist M
      ((tensorOneIso.inv.app M) m) = m := by
  rw [tensorOneIso, Iso.trans_inv, eqToIso.inv, NatTrans.comp_app, DGRightModuleCat.comp_apply,
    restrictScalarsEquiv_eqToHom_app twist_one.symm, ← Iso.app_inv,
    DGRightModuleCat.restrictScalarsId_app, DGRightModuleCat.restrictScalarsIdApp_inv_apply]

/-- **Monoidal associativity of rank-one twisting**: `𝓕 ⊗ (L₁ * L₂) ≅ (𝓕 ⊗ L₁) ⊗ L₂`. -/
def tensorMulIso (L₁ L₂ : RankOneLocalSystem B b R) :
    (L₁ * L₂).tensor ≅ L₁.tensor ⋙ (L₂.tensor : _ ⥤ DGLocalSystem.{uM} B b R) :=
  eqToIso (congrArg DGRightModuleCat.restrictScalars (twist_mul L₁ L₂)) ≪≫
    DGRightModuleCat.restrictScalarsComp L₂.twist L₁.twist

/-- Carrier action of `(tensorMulIso L₁ L₂).hom.app M` on underlying module elements. -/
theorem restrictScalarsEquiv_tensorMulIso_hom_app (L₁ L₂ : RankOneLocalSystem B b R)
    (M : DGLocalSystem.{uM} B b R) (x : (L₁ * L₂).tensor.obj M) :
    DGRightModuleCat.restrictScalarsEquiv L₁.twist M
      (DGRightModuleCat.restrictScalarsEquiv L₂.twist (L₁.tensor.obj M)
        (((tensorMulIso L₁ L₂).hom.app M) x)) =
      DGRightModuleCat.restrictScalarsEquiv (L₁ * L₂).twist M x := by
  rw [tensorMulIso, Iso.trans_hom, eqToIso.hom, NatTrans.comp_app, DGRightModuleCat.comp_apply,
    restrictScalarsEquiv_comp_hom_app, restrictScalarsEquiv_eqToHom_app (twist_mul L₁ L₂)]

/-- Carrier action of `(tensorMulIso L₁ L₂).inv.app M` on underlying module elements. -/
theorem restrictScalarsEquiv_tensorMulIso_inv_app (L₁ L₂ : RankOneLocalSystem B b R)
    (M : DGLocalSystem.{uM} B b R) (x : L₂.tensor.obj (L₁.tensor.obj M)) :
    DGRightModuleCat.restrictScalarsEquiv (L₁ * L₂).twist M
      (((tensorMulIso L₁ L₂).inv.app M) x) =
      DGRightModuleCat.restrictScalarsEquiv L₁.twist M
        (DGRightModuleCat.restrictScalarsEquiv L₂.twist (L₁.tensor.obj M) x) := by
  rw [tensorMulIso, Iso.trans_inv, eqToIso.inv, NatTrans.comp_app, DGRightModuleCat.comp_apply,
    restrictScalarsEquiv_eqToHom_app (twist_mul L₁ L₂).symm, restrictScalarsEquiv_comp_inv_app]

/-- The unit natural isomorphism `𝟭 _ ≅ L.tensor ⋙ L⁻¹.tensor` of `tensorEquivalence`. -/
def tensorUnitIso (L : RankOneLocalSystem B b R) :
    𝟭 (DGLocalSystem.{uM} B b R) ≅ L.tensor ⋙ L⁻¹.tensor :=
  tensorOneIso.symm ≪≫ eqToIso (congrArg tensor (mul_inv_cancel L).symm) ≪≫ tensorMulIso L L⁻¹

/-- The counit natural isomorphism `L⁻¹.tensor ⋙ L.tensor ≅ 𝟭 _` of `tensorEquivalence`. -/
def tensorCounitIso (L : RankOneLocalSystem B b R) :
    L⁻¹.tensor ⋙ L.tensor ≅ 𝟭 (DGLocalSystem.{uM} B b R) :=
  (tensorMulIso L⁻¹ L).symm ≪≫ eqToIso (congrArg tensor (inv_mul_cancel L)) ≪≫ tensorOneIso

/-- Carrier action of `(tensorUnitIso L).hom.app M` on underlying module elements. -/
theorem restrictScalarsEquiv_tensorUnitIso_hom_app (L : RankOneLocalSystem B b R)
    (M : DGLocalSystem.{uM} B b R) (m : M) :
    DGRightModuleCat.restrictScalarsEquiv L.twist M
      (DGRightModuleCat.restrictScalarsEquiv L⁻¹.twist (L.tensor.obj M)
        (((tensorUnitIso L).hom.app M) m)) = m := by
  rw [tensorUnitIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    NatTrans.comp_app, NatTrans.comp_app, DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
    restrictScalarsEquiv_tensorMulIso_hom_app,
    restrictScalarsEquiv_eqToHom_app (congrArg twist (mul_inv_cancel L).symm),
    restrictScalarsEquiv_tensorOneIso_inv_app]

/-- Carrier action of `(tensorCounitIso L).hom.app M` on underlying module elements. -/
theorem tensorCounitIso_hom_app_apply (L : RankOneLocalSystem B b R)
    (M : DGLocalSystem.{uM} B b R) (x : L.tensor.obj (L⁻¹.tensor.obj M)) :
    ((tensorCounitIso L).hom.app M) x =
      DGRightModuleCat.restrictScalarsEquiv L⁻¹.twist M
        (DGRightModuleCat.restrictScalarsEquiv L.twist (L⁻¹.tensor.obj M) x) := by
  rw [tensorCounitIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    NatTrans.comp_app, NatTrans.comp_app, DGRightModuleCat.comp_apply, DGRightModuleCat.comp_apply,
    tensorOneIso_hom_app_apply,
    restrictScalarsEquiv_eqToHom_app (congrArg twist (inv_mul_cancel L)),
    restrictScalarsEquiv_tensorMulIso_inv_app]

/-- **Categorical autoequivalence of DG local systems by rank-one twisting**: tensoring with `L`
is an equivalence `DGLocalSystem B b R ≌ DGLocalSystem B b R` with quasi-inverse `L⁻¹.tensor`. -/
def tensorEquivalence (L : RankOneLocalSystem B b R) :
    DGLocalSystem.{uM} B b R ≌ DGLocalSystem.{uM} B b R where
  functor := L.tensor
  inverse := L⁻¹.tensor
  unitIso := tensorUnitIso L
  counitIso := tensorCounitIso L
  functor_unitIso_comp M := DGRightModuleCat.hom_ext (M := L.tensor.obj M) (N := L.tensor.obj M)
    fun x ↦ (DGRightModuleCat.restrictScalarsEquiv L.twist M).injective <| by
      rw [DGRightModuleCat.comp_apply (M := L.tensor.obj M)
          (N := L.tensor.obj (L⁻¹.tensor.obj (L.tensor.obj M))) (P := L.tensor.obj M),
        DGRightModuleCat.id_apply]
      change DGRightModuleCat.restrictScalarsEquiv L.twist M
        (((tensorCounitIso L).hom.app (L.tensor.obj M))
          (L.tensor.map ((tensorUnitIso L).hom.app M) x)) =
        DGRightModuleCat.restrictScalarsEquiv L.twist M x
      rw [tensorCounitIso_hom_app_apply, DGRightModuleCat.restrictScalars_map_apply]
      exact restrictScalarsEquiv_tensorUnitIso_hom_app L M _

/-- The forward functor of `tensorEquivalence L` is `L.tensor`. -/
@[simp] theorem tensorEquivalence_functor (L : RankOneLocalSystem B b R) :
    (tensorEquivalence L : DGLocalSystem.{uM} B b R ≌ _).functor = L.tensor := by rfl

/-- The inverse functor of `tensorEquivalence L` is `L⁻¹.tensor`. -/
@[simp] theorem tensorEquivalence_inverse (L : RankOneLocalSystem B b R) :
    (tensorEquivalence L : DGLocalSystem.{uM} B b R ≌ _).inverse = L⁻¹.tensor := by rfl

/-- The unit isomorphism of `tensorEquivalence L` agrees with `tensorUnitIso L`. -/
@[simp] theorem tensorEquivalence_unitIso (L : RankOneLocalSystem B b R) :
    (tensorEquivalence L : DGLocalSystem.{uM} B b R ≌ _).unitIso =
      tensorUnitIso L ≪≫ eqToIso (by rw [tensorEquivalence_functor, tensorEquivalence_inverse]) :=
  Iso.ext (NatTrans.ext (funext fun M ↦ (Category.comp_id ((tensorUnitIso L).hom.app M)).symm))

/-- The counit isomorphism of `tensorEquivalence L` agrees with `tensorCounitIso L`. -/
@[simp] theorem tensorEquivalence_counitIso (L : RankOneLocalSystem B b R) :
    (tensorEquivalence L : DGLocalSystem.{uM} B b R ≌ _).counitIso =
      eqToIso (by rw [tensorEquivalence_inverse, tensorEquivalence_functor]) ≪≫
        tensorCounitIso L :=
  Iso.ext (NatTrans.ext (funext fun M ↦ (Category.id_comp ((tensorCounitIso L).hom.app M)).symm))

/-- Twisting by `L` preserves and reflects quasi-isomorphisms of DG local systems. -/
@[scoped simp, scoped grind =] theorem isQuasiIso_tensor_map_iff (L : RankOneLocalSystem B b R)
    {M N : DGLocalSystem.{uM} B b R} (φ : M ⟶ N) :
    DGRightModuleCat.IsQuasiIso (L.tensor.map φ) ↔ DGRightModuleCat.IsQuasiIso φ := by
  change DGRightModuleHom.IsQuasiIso (L.tensor.map φ) ↔ DGRightModuleHom.IsQuasiIso φ
  rw [DGRightModuleHom.isQuasiIso_iff_forall_exists, DGRightModuleHom.isQuasiIso_iff_forall_exists]
  let eM := DGRightModuleCat.restrictScalarsEquiv L.twist M
  let eN := DGRightModuleCat.restrictScalarsEquiv L.twist N
  refine ⟨fun H x y hx hxy ↦ ?_, fun H x y hx hxy ↦ ?_⟩
  · obtain ⟨u, v, hu, huv⟩ := H (eM.symm x) (eN.symm y) (eM.injective (by simp [eM, hx]))
      (eN.injective (by
        rw [DGRightModuleCat.restrictScalars_map_apply,
          DGRightModuleCat.restrictScalarsEquiv_differential]
        simpa [eM, eN] using hxy))
    refine ⟨eM u, eN v, by simpa [eM] using congrArg eM hu, ?_⟩
    have huv' := congrArg eN huv
    rwa [map_add, DGRightModuleCat.restrictScalars_map_apply,
      DGRightModuleCat.restrictScalarsEquiv_differential, eN.apply_symm_apply] at huv'
  · have hxy' : φ (eM x) = N.differential (eN y) := by
      have h := congrArg eN hxy
      rwa [DGRightModuleCat.restrictScalars_map_apply,
        DGRightModuleCat.restrictScalarsEquiv_differential] at h
    obtain ⟨u, v, hu, huv⟩ := H (eM x) (eN y) (by simpa [eM] using congrArg eM hx) hxy'
    refine ⟨eM.symm u, eN.symm v, eM.injective (by simp [eM, hu]), eN.injective ?_⟩
    rw [map_add, DGRightModuleCat.restrictScalars_map_apply,
      DGRightModuleCat.restrictScalarsEquiv_differential, eM.apply_symm_apply, eN.apply_symm_apply]
    exact huv

/-- Twisting by `L` preserves and reflects concentration in degree zero. -/
@[scoped simp, scoped grind =] theorem isConcentratedInDegreeZero_tensor_obj_iff
    (L : RankOneLocalSystem B b R) (M : DGLocalSystem.{uM} B b R) :
    (L.tensor.obj M).IsConcentratedInDegreeZero ↔ M.IsConcentratedInDegreeZero := by
  rw [DGRightModuleCat.isConcentratedInDegreeZero_iff,
    DGRightModuleCat.isConcentratedInDegreeZero_iff]
  refine forall_congr' fun q ↦ imp_congr_right fun _ ↦ ?_
  rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  let eM := DGRightModuleCat.restrictScalarsEquiv L.twist M
  exact ⟨fun H x hx ↦ by
      simpa [eM] using congrArg eM (H (eM.symm x) (by simpa [eM] using hx)),
    fun H x hx ↦ eM.injective (by
      simpa using
        H (eM x) ((DGRightModuleCat.mem_restrictScalars_obj_grading L.twist M q x).mp hx))⟩

section Cocycle

variable {P : Type*} [Fintype P] {ind : P → ℤ}

/-- Twisting a loop-valued twisting cocycle by `1` leaves it unchanged. -/
@[scoped grind =] theorem twistCocycle_one (m : LoopTwistingCocycle B b R P ind) :
    (1 : RankOneLocalSystem B b R).twistCocycle m = m := by
  change m.map (1 : RankOneLocalSystem B b R).twist = m; rw [twist_one, TwistingCocycle.map_id]

/-- Twisting a loop-valued twisting cocycle by `L₁ * L₂` twists first by `L₂` and then by `L₁`. -/
theorem twistCocycle_mul (L₁ L₂ : RankOneLocalSystem B b R)
    (m : LoopTwistingCocycle B b R P ind) :
    (L₁ * L₂).twistCocycle m = L₁.twistCocycle (L₂.twistCocycle m) := by
  change m.map (L₁ * L₂).twist = (m.map L₂.twist).map L₁.twist
  rw [TwistingCocycle.map_map, twist_mul]

/-- Twisting a cocycle by `L` and then by `L⁻¹` recovers the original cocycle. -/
@[scoped grind =] theorem twistCocycle_inv_twistCocycle (L : RankOneLocalSystem B b R)
    (m : LoopTwistingCocycle B b R P ind) : L⁻¹.twistCocycle (L.twistCocycle m) = m := by
  rw [← twistCocycle_mul, inv_mul_cancel, twistCocycle_one]

/-- Twisting a cocycle by `L⁻¹` and then by `L` recovers the original cocycle. -/
@[scoped grind =] theorem twistCocycle_twistCocycle_inv (L : RankOneLocalSystem B b R)
    (m : LoopTwistingCocycle B b R P ind) : L.twistCocycle (L⁻¹.twistCocycle m) = m := by
  rw [← twistCocycle_mul, mul_inv_cancel, twistCocycle_one]

end Cocycle

end Monoidal

/-! ### Classical local coefficient system bridge -/

section ClassicalBridge

universe u

variable {X : TopCat.{u}} [PathConnectedSpace X] {x : X} {R : Type u} [CommRing R]

private abbrev charLoc (L : RankOneLocalSystem X x R) : LocalCoefficientSystem.{u, u, u} R X :=
  LocalCoefficientSystem.ofRepresentation x (Representation.ofLinearCharacter L.monodromy)

private def fiberToTensorEquiv (L : RankOneLocalSystem X x R)
    (ℰ : LocalCoefficientSystem.{u, u, u} R X) :
    ℰ.obj (FundamentalGroupoid.mk x) ≃ₗ[R] (ℰ ⊗ charLoc L).obj (FundamentalGroupoid.mk x) :=
  (_root_.TensorProduct.rid R (ℰ.obj (FundamentalGroupoid.mk x))).symm

private lemma classicalAction_tensor_lof_ofCube (L : RankOneLocalSystem X x R)
    (ℰ : LocalCoefficientSystem.{u, u, u} R X) (c : SingularCube (MooreLoopSpace X x) 0)
    (v : ℰ.obj (FundamentalGroupoid.mk x)) :
    classicalAction (ℰ ⊗ charLoc L)
        (op (cubicalChainLof (MooreLoopSpace X x) R 0
          (NormalizedCubicalChain.ofCube (MooreLoopSpace X x) R c))) (fiberToTensorEquiv L ℰ v) =
      fiberToTensorEquiv L ℰ ((L.ρ (c 0) : R) • classicalAction ℰ
        (op (cubicalChainLof (MooreLoopSpace X x) R 0
          (NormalizedCubicalChain.ofCube (MooreLoopSpace X x) R c))) v) := by
  let g := (MooreLoopSpace.fundamentalGroupHom x (c 0))⁻¹
  let eOut : (ℰ ⊗ charLoc L).obj (FundamentalGroupoid.mk x) ≃ₗ[R]
      ℰ.obj (FundamentalGroupoid.mk x) :=
    _root_.TensorProduct.rid R (ℰ.obj (FundamentalGroupoid.mk x))
  apply eOut.injective
  have h1 := DFunLike.congr_fun (classicalAction_lof_ofCube (ℰ ⊗ charLoc L) c)
    (fiberToTensorEquiv L ℰ v)
  have h2 := DFunLike.congr_fun (classicalAction_lof_ofCube ℰ c) v
  have hL : ((charLoc L).map g.asHom).hom (1 : R) = (L.ρ (c 0) : R) :=
    (LocalCoefficientSystem.ofRepresentation_map_apply x
      (Representation.ofLinearCharacter L.monodromy) g.asHom (1 : R)).trans <| by
      rw [LocalCoefficientSystem.pathFromBase_mk, IsIso.inv_id, Category.id_comp, Category.comp_id,
        Representation.ofLinearCharacter_apply, mul_one]
      exact congrArg (fun u : Rˣ ↦ (u : R)) (L.monodromy_fundamentalGroupHom_inv (c 0))
  let fL : R →ₗ[R] R := ((charLoc L).map g.asHom).hom
  have htensor : eOut (LocalCoefficientSystem.monodromyRepresentation (ℰ ⊗ charLoc L) x g
      (fiberToTensorEquiv L ℰ v)) = (L.ρ (c 0) : R) • (ℰ.map g.asHom).hom v := by
    refine Eq.trans (b := _root_.TensorProduct.rid R (ℰ.obj (FundamentalGroupoid.mk x))
        (_root_.TensorProduct.map (ℰ.map g.asHom).hom fL (v ⊗ₜ[R] (1 : R)))) rfl ?_
    rw [_root_.TensorProduct.map_tmul, _root_.TensorProduct.rid_tmul]
    exact congrArg (· • (ℰ.map g.asHom).hom v) hL
  exact (congrArg eOut h1).trans (htensor.trans ((congrArg ((L.ρ (c 0) : R) • ·) h2.symm).trans
    (eOut.apply_symm_apply _).symm))

private lemma classicalAction_tensor_op (L : RankOneLocalSystem X x R)
    (ℰ : LocalCoefficientSystem.{u, u, u} R X) (a : loopChainAlgebra X x R)
    (v : ℰ.obj (FundamentalGroupoid.mk x)) :
    classicalAction (ℰ ⊗ charLoc L) (op a) (fiberToTensorEquiv L ℰ v) =
      fiberToTensorEquiv L ℰ (classicalAction ℰ (op (L.twist a)) v) := by
  let lhs : loopChainAlgebra X x R →ₗ[R] (ℰ ⊗ charLoc L).obj (FundamentalGroupoid.mk x) :=
    { toFun := fun b ↦ classicalAction _ (op b) (fiberToTensorEquiv L ℰ v)
      map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, map_add, LinearMap.add_apply]
      map_smul' := fun _ _ ↦ by
        rw [MulOpposite.op_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let rhs : loopChainAlgebra X x R →ₗ[R] (ℰ ⊗ charLoc L).obj (FundamentalGroupoid.mk x) :=
    (fiberToTensorEquiv L ℰ).toLinearMap.comp
      { toFun := fun b ↦ classicalAction ℰ (op (L.twist b)) v
        map_add' := fun _ _ ↦ by rw [map_add, MulOpposite.op_add, map_add, LinearMap.add_apply]
        map_smul' := fun _ _ ↦ by
          rw [map_smul, MulOpposite.op_smul, map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hEq : lhs = rhs := DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun y ↦ by
    cases n with
    | zero =>
      induction y using NormalizedCubicalChain.induction_on with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add _ _ hy₁ hy₂ => rw [map_add, map_add, hy₁, hy₂]
      | smul _ _ hy => rw [map_smul, map_smul, hy]
      | ofCube c =>
        change lhs (cubicalChainLof _ R 0 _) = rhs (cubicalChainLof _ R 0 _)
        simp only [lhs, rhs, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
          LinearMap.coe_mk, AddHom.coe_mk, twist_lof_ofCube, MulOpposite.op_smul, map_smul,
          LinearMap.smul_apply]
        exact classicalAction_tensor_lof_ofCube L ℰ c v
    | succ k =>
      have hmem := cubicalChainLof_mem (MooreLoopSpace X x) R y (n := k + 1)
      have hne : (-((k + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      change classicalAction _ (op (cubicalChainLof _ R (k + 1) y)) _ =
        fiberToTensorEquiv L ℰ (classicalAction ℰ (op (L.twist (cubicalChainLof _ R (k + 1) y))) v)
      rw [classicalAction_eq_zero _ (loopChainToGroupAlgebra_eq_zero_of_mem hne hmem),
        classicalAction_eq_zero _
          (loopChainToGroupAlgebra_eq_zero_of_mem hne (Graded.map_mem L.twist hmem)),
        LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  exact DFunLike.congr_fun hEq a

private def tensorClassicalLinearEquiv (L : RankOneLocalSystem X x R)
    (ℰ : LocalCoefficientSystem.{u, u, u} R X) :
    L.tensor.obj (classicalDGLocalSystem x ℰ) ≃ₗ[(loopChainAlgebra X x R)ᵐᵒᵖ]
      classicalDGLocalSystem x (ℰ ⊗ charLoc L) :=
  let eR : L.tensor.obj (classicalDGLocalSystem x ℰ) ≃ₗ[R]
      classicalDGLocalSystem x (ℰ ⊗ charLoc L) :=
    (DGRightModuleCat.restrictScalarsEquiv L.twist (classicalDGLocalSystem x ℰ)).trans
      (fiberToTensorEquiv L ℰ)
  { toFun := eR, invFun := eR.symm, map_add' := map_add eR
    map_smul' := fun a m ↦
      (congrArg (fiberToTensorEquiv L ℰ)
        (DGRightModuleCat.restrictScalarsEquiv_smul L.twist (classicalDGLocalSystem x ℰ) a m)).trans
        ((classicalAction_tensor_op L ℰ a.unop _).symm.trans
          (congrArg (fun b ↦ classicalAction _ b (eR m)) (op_unop a)))
    left_inv := eR.left_inv, right_inv := eR.right_inv }

/-- **Classical local system bridge for rank-one DG twisting**: on a path-connected space `X`,
twisting `classicalDGLocalSystem x ℰ` by `L` is isomorphic in `DGLocalSystem X x R` to
`classicalDGLocalSystem x (ℰ ⊗ ofRepresentation x (ofLinearCharacter L.monodromy))`. -/
def tensorClassicalIso (L : RankOneLocalSystem X x R)
    (ℰ : LocalCoefficientSystem.{u, u, u} R X) :
    L.tensor.obj (classicalDGLocalSystem x ℰ) ≅
      classicalDGLocalSystem x
        (ℰ ⊗ LocalCoefficientSystem.ofRepresentation x
          (Representation.ofLinearCharacter L.monodromy)) :=
  DGRightModuleCat.isoMk
    (M := L.tensor.obj (classicalDGLocalSystem x ℰ)) (N := classicalDGLocalSystem x (ℰ ⊗ charLoc L))
    (tensorClassicalLinearEquiv L ℰ)
    (fun q m ↦ by
      rw [DGRightModuleCat.mem_restrictScalars_obj_grading,
        (isConcentratedInDegreeZero_classicalDGLocalSystem ℰ).mem_grading_iff,
        (isConcentratedInDegreeZero_classicalDGLocalSystem (ℰ ⊗ charLoc L)).mem_grading_iff]
      exact or_congr_right ⟨fun h ↦ by
          rw [(DGRightModuleCat.restrictScalarsEquiv L.twist _).injective
            (h.trans (map_zero _).symm), map_zero],
        fun h ↦ by
          rw [(tensorClassicalLinearEquiv L ℰ).injective (h.trans (map_zero _).symm), map_zero]⟩)
    (fun m ↦ by
      have hm : (L.tensor.obj (classicalDGLocalSystem x ℰ)).differential m = 0 :=
        (DGRightModuleCat.restrictScalarsEquiv L.twist (classicalDGLocalSystem x ℰ)).injective
          (by simp)
      rw [hm, (isConcentratedInDegreeZero_classicalDGLocalSystem
        (ℰ ⊗ charLoc L)).differential_eq_zero, LinearMap.zero_apply, map_zero])

/-- Under `TensorProduct.rid`, `(tensorClassicalIso L ℰ).hom` recovers
`DGRightModuleCat.restrictScalarsEquiv L.twist`. -/
@[simp] theorem rid_tensorClassicalIso_hom_apply (L : RankOneLocalSystem X x R)
    (ℰ : LocalCoefficientSystem.{u, u, u} R X) (m : L.tensor.obj (classicalDGLocalSystem x ℰ)) :
    _root_.TensorProduct.rid R (ℰ.obj (FundamentalGroupoid.mk x)) ((tensorClassicalIso L ℰ).hom m) =
      DGRightModuleCat.restrictScalarsEquiv L.twist (classicalDGLocalSystem x ℰ) m := by
  rw [tensorClassicalIso, DGRightModuleCat.isoMk_hom_apply
    (M := L.tensor.obj (classicalDGLocalSystem x ℰ))
    (N := classicalDGLocalSystem x (ℰ ⊗ charLoc L))]
  exact (_root_.TensorProduct.rid R (ℰ.obj (FundamentalGroupoid.mk x))).apply_symm_apply _

/-- Under `DGRightModuleCat.restrictScalarsEquiv`, `(tensorClassicalIso L ℰ).inv` agrees with
`TensorProduct.rid`. -/
@[simp] theorem restrictScalarsEquiv_tensorClassicalIso_inv_apply (L : RankOneLocalSystem X x R)
    (ℰ : LocalCoefficientSystem.{u, u, u} R X)
    (w : classicalDGLocalSystem x
      (ℰ ⊗ LocalCoefficientSystem.ofRepresentation x
        (Representation.ofLinearCharacter L.monodromy))) :
    DGRightModuleCat.restrictScalarsEquiv L.twist (classicalDGLocalSystem x ℰ)
      ((tensorClassicalIso L ℰ).inv w) =
      _root_.TensorProduct.rid R (ℰ.obj (FundamentalGroupoid.mk x)) w := by
  rw [tensorClassicalIso, DGRightModuleCat.isoMk_inv_apply
    (M := L.tensor.obj (classicalDGLocalSystem x ℰ))
    (N := classicalDGLocalSystem x (ℰ ⊗ charLoc L))]
  exact
    (DGRightModuleCat.restrictScalarsEquiv L.twist (classicalDGLocalSystem x ℰ)).apply_symm_apply _

/-- Naturality of `tensorClassicalIso` in the classical local coefficient system `ℰ`. -/
theorem tensorClassicalIso_hom_naturality (L : RankOneLocalSystem X x R)
    {ℰ ℰ' : LocalCoefficientSystem.{u, u, u} R X} (φ : ℰ ⟶ ℰ') :
    L.tensor.map (classicalDGLocalSystemMap (x := x) φ :
        classicalDGLocalSystem x ℰ ⟶ classicalDGLocalSystem x ℰ') ≫
      (tensorClassicalIso L ℰ').hom =
      (tensorClassicalIso L ℰ).hom ≫
        (classicalDGLocalSystemMap (x := x)
          (φ ▷ LocalCoefficientSystem.ofRepresentation x
            (Representation.ofLinearCharacter L.monodromy)) :
          classicalDGLocalSystem x _ ⟶ classicalDGLocalSystem x _) := by
  let φdg : classicalDGLocalSystem x ℰ ⟶ classicalDGLocalSystem x ℰ' := classicalDGLocalSystemMap φ
  let φwh : classicalDGLocalSystem x (ℰ ⊗ charLoc L) ⟶ classicalDGLocalSystem x (ℰ' ⊗ charLoc L) :=
    classicalDGLocalSystemMap (φ ▷ charLoc L)
  refine DGRightModuleCat.hom_ext (M := L.tensor.obj (classicalDGLocalSystem x ℰ))
    (N := classicalDGLocalSystem x (ℰ' ⊗ charLoc L)) fun m ↦
      (_root_.TensorProduct.rid R (ℰ'.obj (FundamentalGroupoid.mk x))).injective ?_
  rw [DGRightModuleCat.comp_apply (M := L.tensor.obj (classicalDGLocalSystem x ℰ))
      (N := L.tensor.obj (classicalDGLocalSystem x ℰ'))
      (P := classicalDGLocalSystem x (ℰ' ⊗ charLoc L))
      (L.tensor.map φdg) (tensorClassicalIso L ℰ').hom m,
    DGRightModuleCat.comp_apply (M := L.tensor.obj (classicalDGLocalSystem x ℰ))
      (N := classicalDGLocalSystem x (ℰ ⊗ charLoc L))
      (P := classicalDGLocalSystem x (ℰ' ⊗ charLoc L)) (tensorClassicalIso L ℰ).hom φwh m,
    rid_tensorClassicalIso_hom_apply,
    DGRightModuleCat.restrictScalars_map_apply L.twist
      (M := classicalDGLocalSystem x ℰ) (N := classicalDGLocalSystem x ℰ') φdg m]
  let v : ℰ.obj (FundamentalGroupoid.mk x) :=
    DGRightModuleCat.restrictScalarsEquiv L.twist (classicalDGLocalSystem x ℰ) m
  have hφdg : φdg v = (φ.app (FundamentalGroupoid.mk x)).hom v :=
    classicalDGLocalSystemMap_apply φ v
  have hm : (tensorClassicalIso L ℰ).hom m = fiberToTensorEquiv L ℰ v :=
    (_root_.TensorProduct.rid R (ℰ.obj (FundamentalGroupoid.mk x))).injective
      ((rid_tensorClassicalIso_hom_apply L ℰ m).trans
        ((_root_.TensorProduct.rid R (ℰ.obj (FundamentalGroupoid.mk x))).apply_symm_apply v).symm)
  rw [hφdg, hm]
  let idL : R →ₗ[R] R := LinearMap.id
  refine ((congrArg (_root_.TensorProduct.rid R (ℰ'.obj (FundamentalGroupoid.mk x)))
    (classicalDGLocalSystemMap_apply (x := x) (φ ▷ charLoc L) (fiberToTensorEquiv L ℰ v))).trans
      ?_).symm
  change _root_.TensorProduct.rid R (ℰ'.obj (FundamentalGroupoid.mk x))
    (_root_.TensorProduct.map (φ.app (FundamentalGroupoid.mk x)).hom idL (v ⊗ₜ[R] (1 : R))) = _
  rw [_root_.TensorProduct.map_tmul, _root_.TensorProduct.rid_tmul]; exact one_smul R _

/-- Natural isomorphism of functors `classicalDGLocalSystemFunctor R x ⋙ L.tensor ≅
(- ⊗ ℒ_L) ⋙ classicalDGLocalSystemFunctor R x` on a path-connected space `X`. -/
def tensorClassicalNatIso (L : RankOneLocalSystem X x R) :
    classicalDGLocalSystemFunctor.{u, u} R x ⋙ L.tensor ≅
      tensorRight (LocalCoefficientSystem.ofRepresentation x
        (Representation.ofLinearCharacter L.monodromy)) ⋙
        classicalDGLocalSystemFunctor.{u, u} R x :=
  NatIso.ofComponents (tensorClassicalIso L) fun φ ↦ tensorClassicalIso_hom_naturality L φ

/-- The component of `tensorClassicalNatIso L` at `ℰ` is `tensorClassicalIso L ℰ`. -/
@[simp] theorem tensorClassicalNatIso_app (L : RankOneLocalSystem X x R)
    (ℰ : LocalCoefficientSystem.{u, u, u} R X) :
    (tensorClassicalNatIso L).app ℰ = tensorClassicalIso L ℰ := by rfl

end ClassicalBridge

/-! ### Nontrivial 2-torsion circle witness -/

section CircleWitness

/-- The sign monodromy character on `π₁(AddCircle (1 : ℝ), 0)`, sending `g` to
`(-1) ^ windingNumber g`. -/
def circleSignMonodromy (R : Type*) [CommRing R] :
    FundamentalGroup (AddCircle (1 : ℝ)) 0 →* Rˣ :=
  ({ toFun := fun m : Multiplicative ℤ ↦ (-1 : Rˣ) ^ Multiplicative.toAdd m
     map_one' := by rw [toAdd_one, zpow_zero]
     map_mul' := fun x y ↦ by rw [toAdd_mul, zpow_add] } : Multiplicative ℤ →* Rˣ).comp
    (AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))).toMonoidHom

/-- Evaluating `circleSignMonodromy R` on `g` gives `(-1 : Rˣ) ^ AddCircle.windingNumber g`. -/
@[simp, grind =] theorem circleSignMonodromy_apply (R : Type*) [CommRing R]
    (g : FundamentalGroup (AddCircle (1 : ℝ)) 0) :
    circleSignMonodromy R g = (-1 : Rˣ) ^ AddCircle.windingNumber g := by rfl

/-- The **sign rank-one local system** on `AddCircle (1 : ℝ)` at basepoint `0`, reconstructed from
`circleSignMonodromy R`. -/
def circleSignRankOne (R : Type*) [CommRing R] :
    RankOneLocalSystem (AddCircle (1 : ℝ)) 0 R :=
  ofMonodromy (circleSignMonodromy R)

/-- Defining equation for `circleSignRankOne`. -/
theorem circleSignRankOne_def (R : Type*) [CommRing R] :
    circleSignRankOne R = ofMonodromy (circleSignMonodromy R) := by rfl

/-- The monodromy character of `circleSignRankOne R` is `circleSignMonodromy R`. -/
@[simp, grind =] theorem monodromy_circleSignRankOne (R : Type*) [CommRing R] :
    (circleSignRankOne R).monodromy = circleSignMonodromy R := by
  rw [circleSignRankOne_def, monodromy_ofMonodromy]

/-- Evaluating `(circleSignRankOne R).ρ` on a Moore loop `γ` gives `(-1)` raised to minus its
winding number. -/
@[simp, grind =] theorem circleSignRankOne_ρ_apply (R : Type*) [CommRing R]
    (γ : MooreLoopSpace (AddCircle (1 : ℝ)) 0) :
    (circleSignRankOne R).ρ γ =
      (-1 : Rˣ) ^ (-AddCircle.windingNumber (MooreLoopSpace.fundamentalGroupHom 0 γ)) := by
  rw [circleSignRankOne_def, ofMonodromy_ρ_apply, circleSignMonodromy_apply]
  change ((-1 : Rˣ) ^ Multiplicative.toAdd ((AddCircle.windingNumberIso 0)
    (MooreLoopSpace.fundamentalGroupHom 0 γ)⁻¹)) = _
  rw [map_inv, toAdd_inv]; rfl

/-- The circle sign rank-one local system is $2$-torsion: its square is trivial. -/
@[simp, grind =] theorem circleSignRankOne_mul_self (R : Type*) [CommRing R] :
    circleSignRankOne R * circleSignRankOne R = 1 := by
  apply monodromy_injective; ext g
  rw [monodromy_mul, monodromy_circleSignRankOne, monodromy_one, MonoidHom.mul_apply,
    MonoidHom.one_apply, circleSignMonodromy_apply, ← mul_zpow, neg_one_mul, neg_neg, one_zpow]

/-- The circle sign rank-one local system is self-inverse. -/
@[simp, grind =] theorem circleSignRankOne_inv (R : Type*) [CommRing R] :
    (circleSignRankOne R)⁻¹ = circleSignRankOne R :=
  inv_eq_of_mul_eq_one_right (circleSignRankOne_mul_self R)

/-- `circleSignRankOne R` is trivial if and only if `-1 = 1` in `R`. -/
@[simp, grind =] theorem circleSignRankOne_eq_one_iff (R : Type*) [CommRing R] :
    circleSignRankOne R = 1 ↔ (-1 : R) = 1 := by
  rw [circleSignRankOne_def, ofMonodromy_eq_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by have hu : (-1 : Rˣ) = 1 := Units.ext h; ext g; simp [hu]⟩
  let g := (AddCircle.windingNumberIso (0 : AddCircle (1 : ℝ))).symm (Multiplicative.ofAdd 1)
  simpa [circleSignMonodromy, AddCircle.windingNumber, g] using
    congrArg (fun φ : FundamentalGroup (AddCircle (1 : ℝ)) 0 →* Rˣ ↦ (φ g : R)) h

/-- Over any commutative ring `R` with `(-1 : R) ≠ 1`, `circleSignRankOne R` is nontrivial. -/
theorem circleSignRankOne_ne_one {R : Type*} [CommRing R] (hR : (-1 : R) ≠ 1) :
    circleSignRankOne R ≠ 1 :=
  mt (circleSignRankOne_eq_one_iff R).mp hR

/-- Over `ℤ`, the circle sign rank-one local system is unconditionally nontrivial. -/
theorem circleSignRankOne_int_ne_one : circleSignRankOne ℤ ≠ 1 :=
  circleSignRankOne_ne_one (by decide)

/-- The abelian group `RankOneLocalSystem (AddCircle (1 : ℝ)) 0 ℤ` is nontrivial. -/
scoped instance instNontrivialCircleRankOneInt :
    Nontrivial (RankOneLocalSystem (AddCircle (1 : ℝ)) 0 ℤ) :=
  ⟨⟨circleSignRankOne ℤ, 1, circleSignRankOne_int_ne_one⟩⟩

/-- Over any commutative ring `R` with `(-1 : R) ≠ 1`, the loop-chain DG algebra twist $\Phi^L$ of
`circleSignRankOne R` is non-identity. -/
theorem circleSignRankOne_twist_ne_id {R : Type*} [CommRing R] (hR : (-1 : R) ≠ 1) :
    (circleSignRankOne R).twist ≠ DGAlgHom.id (loopChain_isDGAlgebra (AddCircle (1 : ℝ)) 0 R) :=
  mt (twist_eq_id_iff (circleSignRankOne R)).mp (circleSignRankOne_ne_one hR)

/-- Over `ℤ`, the loop-chain DG algebra twist $\Phi^L$ of `circleSignRankOne ℤ` is non-identity. -/
theorem circleSignRankOne_int_twist_ne_id :
    (circleSignRankOne ℤ).twist ≠ DGAlgHom.id (loopChain_isDGAlgebra (AddCircle (1 : ℝ)) 0 ℤ) :=
  circleSignRankOne_twist_ne_id (by decide)

end CircleWitness

end PaperLib.RankOneLocalSystem

end
