module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.HopfGaloisTorsor.GaloisDescent
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.RingTheory.Bialgebra.Equiv

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Pi
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Points
import TauCeti.Algebra.TensorProduct.BaseChange
import TauCeti.Algebra.TensorProduct.Galois
import TauCeti.FieldTheory.Galois.Complex
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RepresentationTheory.GaloisDescent.Injective
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Cocycle-Twisted Smooth Finite Hopf Algebras, Classification, and Galois Twisting

1. Discrete type tags `HopfAlgebra.AutGroup Γ`, `HopfAlgebra.AutSemidirect Γ`, and
   `HopfAlgebra.TwistedGroup Γ τ` avoiding orphan instances on `MulAut Γ` and `SemidirectProduct`.
2. Affine Galois twists `HopfAlgebra.twistedAlgebra` with base-change descent and functoriality,
   and cocycle-twisted smooth finite commutative Hopf algebras `HopfAlgebra.twistedCoordinateRing`,
   their base-change equivalence, dimension `Nat.card Γ`, geometric points, and constant case.
3. Classification `HopfAlgebra.equivTwistedCoordinateRing` of all smooth finite commutative Hopf
   algebras over `F`, and `AlgebraicGeometry.HopfTorsorClass.congrBialgEquiv`.
4. Non-vacuity witness `HopfAlgebra.realInvTwist` on `Multiplicative (ZMod 3)` over `ℝ`.

## Main declarations

- `HopfAlgebra.AutGroup`, `HopfAlgebra.AutSemidirect`, `HopfAlgebra.TwistedGroup`: discrete
  topological group tags for automorphism groups, holomorphs, and Galois-twisted finite groups.
- `HopfAlgebra.twistedAlgebra`, `HopfAlgebra.twistedAlgebraBaseChangeEquiv`,
  `HopfAlgebra.twistedAlgebraMap`: Galois-twisted commutative algebras, base-change descent, and
  functoriality.
- `HopfAlgebra.twistedCoordinateRing`, `HopfAlgebra.twistedCoordinateBaseChangeEquiv`,
  `HopfAlgebra.finrank_twistedCoordinateRing`, `HopfAlgebra.sepClosedPointsTwistedEquiv`,
  `HopfAlgebra.sepClosedPointsTwistedEquivSelf`, `HopfAlgebra.twistedCoordinateRingOneEquiv`:
  cocycle-twisted smooth finite commutative Hopf algebras and their geometric points.
- `HopfAlgebra.galoisActionHom`, `HopfAlgebra.equivTwistedCoordinateRing`,
  `AlgebraicGeometry.HopfTorsorClass.congrBialgEquiv`: classification of smooth finite commutative
  Hopf algebras and induced bijection on torsor classes.
- `HopfAlgebra.realInvTwist`, `HopfAlgebra.realInvTwist_ne_one`,
  `HopfAlgebra.isEmpty_bialgEquiv_realInvTwist_constant`: non-constant smooth finite twist witness
  over `ℝ`.
-/

public section

open scoped TensorProduct PaperLib.HopfAlgebra
open TauCeti
open PaperLib.HopfAlgebra (IsSmoothFinite)

/-! ### 1. Discrete automorphism groups, holomorph semidirect product, and twisted groups -/

namespace HopfAlgebra

section AutGroupSection

variable (Γ : Type*) [Group Γ]

/-- Discrete topological group tag for `MulAut Γ`, avoiding orphan instances on `MulAut Γ`. -/
@[expose] def AutGroup : Type _ := MulAut Γ

namespace AutGroup
/-- Group structure on `AutGroup Γ`. -/
instance instGroup : Group (AutGroup Γ) := inferInstanceAs (Group (MulAut Γ))
/-- Default identity automorphism in `AutGroup Γ`. -/
instance instInhabited : Inhabited (AutGroup Γ) := ⟨1⟩
/-- Discrete topology on `AutGroup Γ`. -/
instance instTopologicalSpace : TopologicalSpace (AutGroup Γ) := ⊥
/-- `AutGroup Γ` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (AutGroup Γ) := ⟨rfl⟩
/-- `AutGroup Γ` is a discrete topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (AutGroup Γ) where
  continuous_mul := continuous_of_discreteTopology; continuous_inv := continuous_of_discreteTopology
/-- Canonical multiplicative equivalence `AutGroup Γ ≃* MulAut Γ`. -/
def mulEquiv : AutGroup Γ ≃* MulAut Γ := MulEquiv.refl _
/-- Canonical homomorphism `AutGroup Γ →* MulAut Γ` defining the semidirect product action. -/
def toMulAut : AutGroup Γ →* MulAut Γ := (mulEquiv Γ).toMonoidHom
/-- Finiteness of `AutGroup Γ` when `Γ` is finite. -/
instance instFinite [Finite Γ] : Finite (AutGroup Γ) :=
  Finite.of_injective (fun a : AutGroup Γ ↦ (mulEquiv Γ a : Γ → Γ))
    fun _ _ h ↦ (mulEquiv Γ).injective (DFunLike.coe_injective h)
variable {Γ}
/-- Constructor for `AutGroup Γ` from a multiplicative automorphism `MulAut Γ`. -/
def ofMulAut (e : MulAut Γ) : AutGroup Γ := (mulEquiv Γ).symm e
@[simp, grind =] theorem mulEquiv_ofMulAut (e : MulAut Γ) : mulEquiv Γ (ofMulAut e) = e := by rfl
@[simp, grind =] theorem ofMulAut_mulEquiv (a : AutGroup Γ) : ofMulAut (mulEquiv Γ a) = a := by rfl
@[simp, grind =] theorem toMulAut_apply (a : AutGroup Γ) : toMulAut Γ a = mulEquiv Γ a := by rfl
@[ext] theorem ext {a b : AutGroup Γ} (h : ∀ g : Γ, mulEquiv Γ a g = mulEquiv Γ b g) : a = b :=
  (mulEquiv Γ).injective (MulEquiv.ext h)
end AutGroup

/-- Discrete topological group tag for the holomorph `Γ ⋊[AutGroup.toMulAut Γ] AutGroup Γ`. -/
@[expose] def AutSemidirect : Type _ := Γ ⋊[AutGroup.toMulAut Γ] AutGroup Γ

namespace AutSemidirect
/-- Group structure on `AutSemidirect Γ`. -/
instance instGroup : Group (AutSemidirect Γ) :=
  inferInstanceAs (Group (Γ ⋊[AutGroup.toMulAut Γ] AutGroup Γ))
/-- Default identity element in `AutSemidirect Γ`. -/
instance instInhabited : Inhabited (AutSemidirect Γ) := ⟨1⟩
/-- Discrete topology on `AutSemidirect Γ`. -/
instance instTopologicalSpace : TopologicalSpace (AutSemidirect Γ) := ⊥
/-- `AutSemidirect Γ` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (AutSemidirect Γ) := ⟨rfl⟩
/-- `AutSemidirect Γ` is a discrete topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (AutSemidirect Γ) where
  continuous_mul := continuous_of_discreteTopology; continuous_inv := continuous_of_discreteTopology
/-- Canonical multiplicative equivalence `AutSemidirect Γ ≃* Γ ⋊ AutGroup Γ`. -/
def mulEquiv : AutSemidirect Γ ≃* (Γ ⋊[AutGroup.toMulAut Γ] AutGroup Γ) := MulEquiv.refl _
/-- Canonical continuous projection `AutSemidirect Γ →ₜ* AutGroup Γ`. -/
def rightHom : AutSemidirect Γ →ₜ* AutGroup Γ :=
  ⟨SemidirectProduct.rightHom.comp (mulEquiv Γ).toMonoidHom, continuous_of_discreteTopology⟩
/-- Canonical left inclusion `Γ →* AutSemidirect Γ`. -/
def inl : Γ →* AutSemidirect Γ := (mulEquiv Γ).symm.toMonoidHom.comp SemidirectProduct.inl
/-- Canonical continuous right inclusion `AutGroup Γ →ₜ* AutSemidirect Γ`. -/
def inr : AutGroup Γ →ₜ* AutSemidirect Γ :=
  ⟨(mulEquiv Γ).symm.toMonoidHom.comp SemidirectProduct.inr, continuous_of_discreteTopology⟩
variable {Γ}
/-- Constructor for `AutSemidirect Γ` from `(g : Γ)` and `(a : AutGroup Γ)`. -/
def mk (g : Γ) (a : AutGroup Γ) : AutSemidirect Γ := (mulEquiv Γ).symm ⟨g, a⟩
/-- Left (`Γ`) coordinate of an element of `AutSemidirect Γ`. -/
def left (x : AutSemidirect Γ) : Γ := (mulEquiv Γ x).left
/-- Right (`AutGroup Γ`) coordinate of an element of `AutSemidirect Γ`. -/
def right (x : AutSemidirect Γ) : AutGroup Γ := (mulEquiv Γ x).right
/-- Finiteness of `AutSemidirect Γ` when `Γ` is finite. -/
instance instFinite [Finite Γ] : Finite (AutSemidirect Γ) :=
  Finite.of_injective (fun x : AutSemidirect Γ ↦ (x.left, x.right)) fun _ _ h ↦
    (mulEquiv Γ).injective (SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
@[ext] theorem ext {x y : AutSemidirect Γ} (hl : x.left = y.left) (hr : x.right = y.right) :
    x = y := (mulEquiv Γ).injective (SemidirectProduct.ext hl hr)
@[simp, grind =] theorem left_mk (g : Γ) (a : AutGroup Γ) : (mk g a).left = g := by rfl
@[simp, grind =] theorem right_mk (g : Γ) (a : AutGroup Γ) : (mk g a).right = a := by rfl
@[simp, grind =] theorem mk_left_right (x : AutSemidirect Γ) : mk x.left x.right = x := by rfl
@[simp, grind =] theorem left_one : (1 : AutSemidirect Γ).left = 1 := by rfl
@[simp, grind =] theorem right_one : (1 : AutSemidirect Γ).right = 1 := by rfl
@[simp, grind =] theorem left_mul (x y : AutSemidirect Γ) :
    (x * y).left = x.left * AutGroup.mulEquiv Γ x.right y.left := by rfl
@[simp, grind =] theorem right_mul (x y : AutSemidirect Γ) :
    (x * y).right = x.right * y.right := by rfl
@[simp, grind =] theorem left_inv (x : AutSemidirect Γ) :
    x⁻¹.left = AutGroup.mulEquiv Γ x.right⁻¹ x.left⁻¹ := by rfl
@[simp, grind =] theorem right_inv (x : AutSemidirect Γ) : x⁻¹.right = x.right⁻¹ := by rfl
@[simp, grind =] theorem rightHom_apply (x : AutSemidirect Γ) : rightHom Γ x = x.right := by rfl
@[simp, grind =] theorem left_inl (g : Γ) : (inl Γ g).left = g := by rfl
@[simp, grind =] theorem right_inl (g : Γ) : (inl Γ g).right = 1 := by rfl
@[simp, grind =] theorem left_inr (a : AutGroup Γ) : (inr Γ a).left = 1 := by rfl
@[simp, grind =] theorem right_inr (a : AutGroup Γ) : (inr Γ a).right = a := by rfl
theorem inl_aut (a : AutGroup Γ) (g : Γ) :
    inl Γ (AutGroup.mulEquiv Γ a g) = inr Γ a * inl Γ g * (inr Γ a)⁻¹ := by ext <;> simp
end AutSemidirect

end AutGroupSection

section TwistedGroupSection

variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Type*) [Group Γ]

/-- Discrete topological group `Γ` with the continuous `G`-action via `τ : G →ₜ* AutGroup Γ`. -/
@[expose] def TwistedGroup (_τ : G →ₜ* AutGroup Γ) : Type _ := Γ

namespace TwistedGroup
variable (τ : G →ₜ* AutGroup Γ)
/-- Group structure on `TwistedGroup Γ τ`. -/
instance instGroup : Group (TwistedGroup Γ τ) := inferInstanceAs (Group Γ)
/-- Default identity element in `TwistedGroup Γ τ`. -/
instance instInhabited : Inhabited (TwistedGroup Γ τ) := ⟨1⟩
/-- Discrete topology on `TwistedGroup Γ τ`. -/
instance instTopologicalSpace : TopologicalSpace (TwistedGroup Γ τ) := ⊥
/-- `TwistedGroup Γ τ` carries the discrete topology. -/
instance instDiscreteTopology : DiscreteTopology (TwistedGroup Γ τ) := ⟨rfl⟩
/-- `TwistedGroup Γ τ` is a discrete topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup (TwistedGroup Γ τ) where
  continuous_mul := continuous_of_discreteTopology; continuous_inv := continuous_of_discreteTopology
/-- Finiteness of `TwistedGroup Γ τ` when `Γ` is finite. -/
instance instFinite [Finite Γ] : Finite (TwistedGroup Γ τ) := inferInstanceAs (Finite Γ)
/-- Canonical multiplicative equivalence `TwistedGroup Γ τ ≃* Γ`. -/
def mulEquiv : TwistedGroup Γ τ ≃* Γ := MulEquiv.refl _
/-- Action of `G` on `TwistedGroup Γ τ` by group automorphisms via `τ`. -/
instance instSMul : SMul G (TwistedGroup Γ τ) where
  smul σ g := (mulEquiv Γ τ).symm (AutGroup.mulEquiv Γ (τ σ) (mulEquiv Γ τ g))
variable {Γ τ} in
@[simp, grind =] theorem mulEquiv_smul (σ : G) (g : TwistedGroup Γ τ) :
    mulEquiv Γ τ (σ • g) = AutGroup.mulEquiv Γ (τ σ) (mulEquiv Γ τ g) := by rfl
/-- `G` acts by group automorphisms on `TwistedGroup Γ τ`. -/
instance instMulDistribMulAction : MulDistribMulAction G (TwistedGroup Γ τ) where
  one_smul _ := (mulEquiv Γ τ).injective (by simp)
  mul_smul _ _ _ := (mulEquiv Γ τ).injective (by simp)
  smul_one _ := (mulEquiv Γ τ).injective (by simp)
  smul_mul _ _ _ := (mulEquiv Γ τ).injective (by simp)
/-- Point stabilizers in `G` for `TwistedGroup Γ τ` are open. -/
theorem isOpen_stabilizer [IsTopologicalGroup G] (g : TwistedGroup Γ τ) :
    IsOpen (MulAction.stabilizer G g : Set G) := by
  have hker_open : IsOpen (τ.toMonoidHom.ker : Set G) :=
    (isOpen_discrete ({1} : Set (AutGroup Γ))).preimage τ.continuous
  exact Subgroup.isOpen_mono (fun σ hσ ↦ by
    rw [MulAction.mem_stabilizer_iff]
    exact (mulEquiv Γ τ).injective (by
      rw [mulEquiv_smul, show τ σ = 1 from hσ, map_one, MulAut.one_apply])) hker_open
/-- Continuity of the `G`-action on discrete `TwistedGroup Γ τ`. -/
instance instContinuousSMul [IsTopologicalGroup G] : ContinuousSMul G (TwistedGroup Γ τ) :=
  continuousSMul_iff_stabilizer_isOpen.mpr (isOpen_stabilizer Γ τ)
end TwistedGroup

end TwistedGroupSection

/-! ### 2. Affine Galois twists and cocycle-twisted smooth finite commutative Hopf algebras -/

section AffineAlgebraTwist

universe u

variable (F : Type u) [Field F] {Γ : Type*} [Group Γ]

private noncomputable abbrev kerClosedSubgroup (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ) :
    ClosedSubgroup (AbsoluteGaloisGroup F) :=
  ⟨τ.toMonoidHom.ker, τ.toMonoidHom.ker.isClosed_of_isOpen <|
    (isOpen_discrete ({1} : Set (AutGroup Γ))).preimage τ.continuous⟩

private lemma finiteDimensional_fixedField_ker (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ) :
    FiniteDimensional F (IntermediateField.fixedField (kerClosedSubgroup F τ).1) :=
  (InfiniteGalois.isOpen_iff_finite _).mp <| by
    rw [InfiniteGalois.fixingSubgroup_fixedField (kerClosedSubgroup F τ)]
    exact (isOpen_discrete ({1} : Set (AutGroup Γ))).preimage τ.continuous

private theorem galoisDescent_baseChange_bijective {L : Type u} [Field L] [Algebra F L]
    [IsGalois F L] [FiniteDimensional F L] [Algebra L (SeparableClosure F)]
    [IsScalarTower F L (SeparableClosure F)]
    {A E_L E_Ω : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup E_L] [Module F E_L] [Module L E_L] [IsScalarTower F L E_L]
    [AddCommGroup E_Ω] [Module (SeparableClosure F) E_Ω]
    (ρ : Representation F Gal(L/F) E_L)
    (hsemi : ∀ (γ : Gal(L/F)) (a : L) (v : E_L), ρ γ (a • v) = (γ • a) • ρ γ v)
    (embL : A →ₗ[F] E_L) (hinj : Function.Injective embL)
    (hinv : ∀ (a : A) (γ : Gal(L/F)), ρ γ (embL a) = embL a)
    (hsurj_inv : ∀ v : E_L, (∀ γ : Gal(L/F), ρ γ v = v) → ∃ a : A, embL a = v)
    (eR : SeparableClosure F ⊗[L] E_L ≃ₗ[SeparableClosure F] E_Ω)
    (f : SeparableClosure F ⊗[F] A → E_Ω)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf : ∀ (a : SeparableClosure F) (x : A), f (a ⊗ₜ[F] x) = eR (a ⊗ₜ[L] embL x)) :
    Function.Bijective f := by
  let Ω := SeparableClosure F
  have hL_bij : Function.Bijective (embL.liftBaseChange L) := by
    refine ⟨GaloisDescent.liftBaseChange_injective_of_invariant hinj
      fun γ a x ↦ by rw [hsemi, hinv], ?_⟩
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← GaloisDescent.span_invariants_eq_top hsemi,
      Submodule.span_le]
    intro v hv
    obtain ⟨a, ha⟩ := hsurj_inv v ((Representation.mem_invariants _ _).mp hv)
    exact ⟨1 ⊗ₜ[F] a, by rw [LinearMap.liftBaseChange_tmul, one_smul, ha]⟩
  let eL := LinearEquiv.ofBijective (embL.liftBaseChange L) hL_bij
  let eΩ : Ω ⊗[F] A ≃ₗ[Ω] E_Ω :=
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange F L Ω Ω A).symm.trans
      (eL.baseChange L Ω (L ⊗[F] A) E_L)).trans eR
  have heq : ∀ z, f z = eΩ z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      refine (hf a x).trans ?_
      change eR (a ⊗ₜ[L] embL x) = eR (a ⊗ₜ[L] (embL.liftBaseChange L (1 ⊗ₜ[F] x)))
      rw [LinearMap.liftBaseChange_tmul, one_smul]
    | add _ _ hx hy => rw [hf_add, map_add, hx, hy]
  rw [show f = ⇑eΩ from funext heq]; exact eΩ.bijective

/-- Galois-twisted `F`-algebra `^τ R` attached to a commutative `F`-algebra `R` with an
`F`-linear action of `AutSemidirect Γ` and `τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ`. -/
noncomputable def twistedAlgebra (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    (R : Type*) [CommRing R] [Algebra F R] [MulSemiringAction (AutSemidirect Γ) R]
    [SMulCommClass (AutSemidirect Γ) F R] :
    Subalgebra F (SeparableClosure F ⊗[F] R) where
  carrier := {z | ∀ σ : AbsoluteGaloisGroup F,
    Algebra.TensorProduct.map σ.toAlgHom
      (MulSemiringAction.toAlgHom F R (AutSemidirect.inr Γ (τ σ))) z = z}
  mul_mem' {z₁ z₂} h₁ h₂ σ := by rw [map_mul, h₁ σ, h₂ σ]
  one_mem' _ := map_one _
  add_mem' {z₁ z₂} h₁ h₂ σ := by rw [map_add, h₁ σ, h₂ σ]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgHom.commutes _ r

@[simp, grind =] theorem mem_twistedAlgebra_iff (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    {R : Type*} [CommRing R] [Algebra F R] [MulSemiringAction (AutSemidirect Γ) R]
    [SMulCommClass (AutSemidirect Γ) F R] (z : SeparableClosure F ⊗[F] R) :
    z ∈ twistedAlgebra F τ R ↔ ∀ σ : AbsoluteGaloisGroup F,
      Algebra.TensorProduct.map σ.toAlgHom
        (MulSemiringAction.toAlgHom F R (AutSemidirect.inr Γ (τ σ))) z = z := Iff.rfl

private lemma mem_range_incl_of_galois_fixed {L : Type u} [Field L] [Algebra F L]
    [Algebra L (SeparableClosure F)] [IsScalarTower F L (SeparableClosure F)]
    [IsGalois L (SeparableClosure F)] {R : Type*} [AddCommGroup R] [Module F R]
    (z : SeparableClosure F ⊗[F] R)
    (hfix : ∀ σ : Gal(SeparableClosure F/L),
      TensorProduct.map (σ.toLinearMap.restrictScalars F) LinearMap.id z = z) :
    ∃ w : L ⊗[F] R,
      TensorProduct.map (IsScalarTower.toAlgHom F L (SeparableClosure F)).toLinearMap
        LinearMap.id w = z := by
  let Ω := SeparableClosure F
  let eCancel := TensorProduct.AlgebraTensorModule.cancelBaseChange F L Ω Ω R
  have hfix' (σ : Gal(Ω/L)) :
      TensorProduct.map σ.toLinearMap LinearMap.id (eCancel.symm z) = eCancel.symm z := by
    apply eCancel.injective
    have hact (u : Ω ⊗[F] R) :
        eCancel (TensorProduct.map σ.toLinearMap LinearMap.id (eCancel.symm u)) =
        TensorProduct.map (σ.toLinearMap.restrictScalars F) LinearMap.id u := by
      induction u using TensorProduct.inductionOn with
      | tmul a r =>
        change eCancel (TensorProduct.map σ.toLinearMap LinearMap.id (a ⊗ₜ[L] (1 ⊗ₜ[F] r))) = _
        rw [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, LinearMap.id_apply]
        change (1 : L) • (σ a) ⊗ₜ[F] r = σ a ⊗ₜ[F] r; rw [one_smul]
      | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    rw [hact z, hfix σ, eCancel.apply_symm_apply]
  obtain ⟨w, hw⟩ :=
    (GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq
      (eCancel.symm z)).mp hfix'
  refine ⟨w, ?_⟩
  have hwalk (t : L ⊗[F] R) :
      TensorProduct.map (IsScalarTower.toAlgHom F L Ω).toLinearMap LinearMap.id t =
        eCancel (1 ⊗ₜ[L] t) := by
    induction t using TensorProduct.inductionOn with
    | tmul l r =>
      change algebraMap L Ω l ⊗ₜ[F] r = (l • (1 : Ω)) ⊗ₜ[F] r; rw [Algebra.smul_def, mul_one]
    | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, hx, hy]
  rw [hwalk w, hw, eCancel.apply_symm_apply]

private lemma tensorProduct_map_smul_left {L R : Type*} [Field L] [Algebra F L]
    [AddCommGroup R] [Module F R] (σ : Gal(L/F)) (g : R →ₗ[F] R) (a : L) (w : L ⊗[F] R) :
    TensorProduct.map σ.toLinearMap g (a • w) =
      (σ • a) • TensorProduct.map σ.toLinearMap g w := by
  induction w using TensorProduct.inductionOn with
  | tmul l r =>
    change σ (a * l) ⊗ₜ[F] g r = (σ a * σ l) ⊗ₜ[F] g r
    rw [map_mul]
  | add _ _ hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

private lemma cancelBaseChange_tmul_eq {L Ω M : Type*} [Field L] [Field Ω]
    [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [AddCommGroup M] [Module F M]
    (a : Ω) (w : L ⊗[F] M) :
    TensorProduct.map (LinearMap.mulLeft F a) LinearMap.id
        (TensorProduct.map (IsScalarTower.toAlgHom F L Ω).toLinearMap LinearMap.id w) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange F L Ω Ω M (a ⊗ₜ[L] w) := by
  induction w using TensorProduct.inductionOn with
  | tmul l m =>
    change (a * algebraMap L Ω l) ⊗ₜ[F] m = (l • a) ⊗ₜ[F] m
    rw [Algebra.smul_def, mul_comm]
  | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy]

private theorem twistedModule_baseChange_bijective_of_galois
    (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    {L : Type u} [Field L] [Algebra F L] [IsGalois F L] [FiniteDimensional F L]
    [Algebra L (SeparableClosure F)] [IsScalarTower F L (SeparableClosure F)]
    {M A : Type*} [AddCommGroup M] [Module F M] [AddCommGroup A] [Module F A]
    (act : AutGroup Γ →* Module.End F M)
    (U : Subgroup (AbsoluteGaloisGroup F)) [U.Normal]
    (qEquiv : AbsoluteGaloisGroup F ⧸ U ≃* Gal(L/F))
    (hU_le : ∀ u ∈ U, τ u = 1)
    (hcomm : ∀ (σ : AbsoluteGaloisGroup F) (l : L),
      algebraMap L (SeparableClosure F) (qEquiv σ l) = σ (algebraMap L (SeparableClosure F) l))
    (val : A →ₗ[F] SeparableClosure F ⊗[F] M) (hval_inj : Function.Injective val)
    (hval_mem : ∀ (z : A) (σ : AbsoluteGaloisGroup F),
      TensorProduct.map σ.toLinearMap (act (τ σ)) (val z) = val z)
    (hval_surj : ∀ w : SeparableClosure F ⊗[F] M,
      (∀ σ : AbsoluteGaloisGroup F, TensorProduct.map σ.toLinearMap (act (τ σ)) w = w) →
      ∃ z : A, val z = w)
    (hmemL : ∀ z : A, ∃ w : L ⊗[F] M,
      TensorProduct.map (IsScalarTower.toAlgHom F L (SeparableClosure F)).toLinearMap
        LinearMap.id w = val z)
    (f : SeparableClosure F ⊗[F] A → SeparableClosure F ⊗[F] M)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf : ∀ (a : SeparableClosure F) (z : A),
      f (a ⊗ₜ[F] z) = TensorProduct.map (LinearMap.mulLeft F a) LinearMap.id (val z)) :
    Function.Bijective f := by
  let G := AbsoluteGaloisGroup F; let Ω := SeparableClosure F
  let incl : L ⊗[F] M →ₗ[F] Ω ⊗[F] M :=
    TensorProduct.map (IsScalarTower.toAlgHom F L Ω).toLinearMap LinearMap.id
  have hincl_inj : Function.Injective incl :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (algebraMap L Ω).injective
  choose embL_fun hembL_fun using hmemL
  let embL : A →ₗ[F] (L ⊗[F] M) :=
    { toFun := embL_fun
      map_add' _ _ := hincl_inj (by rw [map_add, hembL_fun, hembL_fun, hembL_fun, map_add])
      map_smul' _ _ := hincl_inj (by rw [map_smul, hembL_fun, hembL_fun, map_smul]; rfl) }
  have hembL (z : A) : incl (embL z) = val z := hembL_fun z
  let ρG : G →* Module.End F (L ⊗[F] M) :=
    { toFun σ := TensorProduct.map (qEquiv σ).toLinearMap (act (τ σ))
      map_one' := TensorProduct.ext' fun _ _ ↦ by simp
      map_mul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [map_mul] }
  have hU_ker (u : G) (hu : u ∈ U) : ρG u = 1 := TensorProduct.ext' fun _ _ ↦ by
    have hq : qEquiv u = 1 := by
      rw [← map_one qEquiv]; congr 1; exact (QuotientGroup.eq_one_iff u).mpr hu
    simp [ρG, hq, hU_le u hu]
  let ρ : Representation F Gal(L/F) (L ⊗[F] M) :=
    (QuotientGroup.lift U ρG hU_ker).comp qEquiv.symm.toMonoidHom
  have hρ_coe (σ : G) (w : L ⊗[F] M) : ρ (qEquiv σ) w = ρG σ w := by
    change (QuotientGroup.lift U ρG hU_ker (qEquiv.symm (qEquiv σ))) w = _
    rw [MulEquiv.symm_apply_apply]; rfl
  have hρ_comm (σ : G) (w : L ⊗[F] M) : incl (ρ (qEquiv σ) w) =
      TensorProduct.map σ.toLinearMap (act (τ σ)) (incl w) := by
    rw [hρ_coe]
    induction w using TensorProduct.inductionOn with
    | tmul l _ =>
      change algebraMap L Ω (qEquiv σ l) ⊗ₜ[F] _ = σ (algebraMap L Ω l) ⊗ₜ[F] _
      congr 1; exact hcomm σ l
    | add _ _ hx hy => simp only [map_add, hx, hy]
  exact galoisDescent_baseChange_bijective F (L := L) ρ
    (fun γ a w ↦ by
      obtain ⟨q, rfl⟩ := qEquiv.surjective γ
      refine QuotientGroup.induction_on q fun σ ↦ ?_
      rw [hρ_coe, hρ_coe]
      exact tensorProduct_map_smul_left F (qEquiv σ) (act (τ σ)) a w)
    embL (fun _ _ h ↦ hval_inj (by rw [← hembL, ← hembL]; exact congrArg incl h))
    (fun z γ ↦ by
      obtain ⟨q, rfl⟩ := qEquiv.surjective γ
      refine QuotientGroup.induction_on q fun σ ↦
        hincl_inj (by rw [hρ_comm, hembL, hval_mem z σ]))
    (fun w hw ↦ by
      obtain ⟨z, hz⟩ := hval_surj (incl w) fun σ ↦ by rw [← hρ_comm σ w, hw (qEquiv σ)]
      exact ⟨z, hincl_inj (by rw [hembL, hz])⟩)
    (TensorProduct.AlgebraTensorModule.cancelBaseChange F L Ω Ω M)
    f hf_add fun a z ↦ (hf a z).trans <|
      (congrArg (TensorProduct.map (LinearMap.mulLeft F a) LinearMap.id) (hembL z).symm).trans
        (cancelBaseChange_tmul_eq F a (embL z))

private theorem twistedModule_baseChange_bijective (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    {M A : Type*} [AddCommGroup M] [Module F M] [AddCommGroup A] [Module F A]
    (act : AutGroup Γ →* Module.End F M)
    (val : A →ₗ[F] SeparableClosure F ⊗[F] M) (hval_inj : Function.Injective val)
    (hval_mem : ∀ (z : A) (σ : AbsoluteGaloisGroup F),
      TensorProduct.map σ.toLinearMap (act (τ σ)) (val z) = val z)
    (hval_surj : ∀ w : SeparableClosure F ⊗[F] M,
      (∀ σ : AbsoluteGaloisGroup F, TensorProduct.map σ.toLinearMap (act (τ σ)) w = w) →
      ∃ z : A, val z = w)
    (f : SeparableClosure F ⊗[F] A → SeparableClosure F ⊗[F] M)
    (hf_add : ∀ x y, f (x + y) = f x + f y)
    (hf : ∀ (a : SeparableClosure F) (z : A),
      f (a ⊗ₜ[F] z) = TensorProduct.map (LinearMap.mulLeft F a) LinearMap.id (val z)) :
    Function.Bijective f := by
  let Hcl := kerClosedSubgroup F τ; let U := Hcl.1
  let L : IntermediateField F (SeparableClosure F) := IntermediateField.fixedField U
  have _ : FiniteDimensional F L := finiteDimensional_fixedField_ker F τ
  refine twistedModule_baseChange_bijective_of_galois F τ (L := L) act U
    (InfiniteGalois.normalAutEquivQuotient Hcl) (fun _ hu ↦ hu)
    (fun σ l ↦ AlgEquiv.restrictNormal_commutes σ L l)
    val hval_inj hval_mem hval_surj (fun z ↦ mem_range_incl_of_galois_fixed F (val z) fun σ ↦ by
      have hσU : σ.restrictScalars F ∈ U := by
        have hmem : σ.restrictScalars F ∈ L.fixingSubgroup :=
          (IntermediateField.mem_fixingSubgroup_iff L _).mpr fun x hx ↦ σ.commutes ⟨x, hx⟩
        rwa [InfiniteGalois.fixingSubgroup_fixedField Hcl] at hmem
      have hz := hval_mem z (σ.restrictScalars F)
      rwa [show τ (σ.restrictScalars F) = 1 from hσU, map_one] at hz)
    f hf_add hf

private noncomputable def twistedAlgebraBaseChangeHom (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    (R : Type*) [CommRing R] [Algebra F R] [MulSemiringAction (AutSemidirect Γ) R]
    [SMulCommClass (AutSemidirect Γ) F R] :
    SeparableClosure F ⊗[F] twistedAlgebra F τ R →ₐ[SeparableClosure F]
      SeparableClosure F ⊗[F] R :=
  Algebra.TensorProduct.lift (Algebra.ofId (SeparableClosure F) (SeparableClosure F ⊗[F] R))
    (twistedAlgebra F τ R).val fun _ _ ↦ Commute.all _ _

private theorem twistedAlgebraBaseChangeHom_bijective (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    (R : Type*) [CommRing R] [Algebra F R] [MulSemiringAction (AutSemidirect Γ) R]
    [SMulCommClass (AutSemidirect Γ) F R] :
    Function.Bijective (twistedAlgebraBaseChangeHom F τ R) := by
  let Ω := SeparableClosure F
  let act : AutGroup Γ →* Module.End F R :=
    { toFun a := (MulSemiringAction.toAlgHom F R (AutSemidirect.inr Γ a)).toLinearMap
      map_one' := LinearMap.ext fun _ ↦ by simp
      map_mul' _ _ := LinearMap.ext fun _ ↦ by simp [map_mul, mul_smul] }
  have hact_eq (σ : AbsoluteGaloisGroup F) (w : Ω ⊗[F] R) :
      TensorProduct.map σ.toLinearMap (act (τ σ)) w =
        Algebra.TensorProduct.map σ.toAlgHom
          (MulSemiringAction.toAlgHom F R (AutSemidirect.inr Γ (τ σ))) w := by
    induction w using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  exact twistedModule_baseChange_bijective F τ act (twistedAlgebra F τ R).val.toLinearMap
    Subtype.val_injective
    (fun z σ ↦ by rw [AlgHom.toLinearMap_apply, Subalgebra.val_apply, hact_eq]; exact z.2 σ)
    (fun w hw ↦ ⟨⟨w, fun σ ↦ by rw [← hact_eq]; exact hw σ⟩, rfl⟩)
    (twistedAlgebraBaseChangeHom F τ R) (map_add _) fun a z ↦ by
      rw [twistedAlgebraBaseChangeHom, Algebra.TensorProduct.lift_tmul, AlgHom.toLinearMap_apply,
        Subalgebra.val_apply]
      induction z.1 using TensorProduct.inductionOn with
      | tmul b r =>
        change (a ⊗ₜ[F] (1 : R)) * (b ⊗ₜ[F] r) = (a * b) ⊗ₜ[F] r
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      | add _ _ hx hy => rw [mul_add, map_add, hx, hy]

/-- **Galois descent base-change isomorphism for affine twists**:
`SeparableClosure F ⊗[F] twistedAlgebra F τ R ≃ₐ[SeparableClosure F] SeparableClosure F ⊗[F] R`. -/
noncomputable def twistedAlgebraBaseChangeEquiv (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    (R : Type*) [CommRing R] [Algebra F R] [MulSemiringAction (AutSemidirect Γ) R]
    [SMulCommClass (AutSemidirect Γ) F R] :
    SeparableClosure F ⊗[F] twistedAlgebra F τ R ≃ₐ[SeparableClosure F]
      SeparableClosure F ⊗[F] R :=
  AlgEquiv.ofBijective (twistedAlgebraBaseChangeHom F τ R)
    (twistedAlgebraBaseChangeHom_bijective F τ R)

@[simp, grind =] theorem twistedAlgebraBaseChangeEquiv_tmul
    (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    {R : Type*} [CommRing R] [Algebra F R] [MulSemiringAction (AutSemidirect Γ) R]
    [SMulCommClass (AutSemidirect Γ) F R] (a : SeparableClosure F) (z : twistedAlgebra F τ R) :
    twistedAlgebraBaseChangeEquiv F τ R (a ⊗ₜ[F] z) =
      Algebra.ofId (SeparableClosure F) (SeparableClosure F ⊗[F] R) a * z.1 := by
  simp only [twistedAlgebraBaseChangeEquiv, AlgEquiv.coe_ofBijective,
    twistedAlgebraBaseChangeHom, Algebra.TensorProduct.lift_tmul, Subalgebra.val_apply]

/-- Functorial `F`-algebra homomorphism `twistedAlgebra F τ R₁ →ₐ[F] twistedAlgebra F τ R₂`
induced by an `AutSemidirect Γ`-equivariant `F`-algebra homomorphism `f : R₁ →ₐ[F] R₂`. -/
noncomputable def twistedAlgebraMap (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    {R₁ R₂ : Type*} [CommRing R₁] [Algebra F R₁] [MulSemiringAction (AutSemidirect Γ) R₁]
    [SMulCommClass (AutSemidirect Γ) F R₁]
    [CommRing R₂] [Algebra F R₂] [MulSemiringAction (AutSemidirect Γ) R₂]
    [SMulCommClass (AutSemidirect Γ) F R₂]
    (f : R₁ →ₐ[F] R₂) (hf : ∀ (s : AutSemidirect Γ) (r : R₁), f (s • r) = s • f r) :
    twistedAlgebra F τ R₁ →ₐ[F] twistedAlgebra F τ R₂ :=
  let base : SeparableClosure F ⊗[F] R₁ →ₐ[F] SeparableClosure F ⊗[F] R₂ :=
    (Algebra.TensorProduct.map (AlgHom.id (SeparableClosure F) (SeparableClosure F))
      f).restrictScalars F
  (base.comp (twistedAlgebra F τ R₁).val).codRestrict (twistedAlgebra F τ R₂) fun z σ ↦ by
    have hcomm : (Algebra.TensorProduct.map σ.toAlgHom
        (MulSemiringAction.toAlgHom F R₂ (AutSemidirect.inr Γ (τ σ)))).comp base =
        base.comp (Algebra.TensorProduct.map σ.toAlgHom
          (MulSemiringAction.toAlgHom F R₁ (AutSemidirect.inr Γ (τ σ)))) := by
      apply Algebra.TensorProduct.ext'; intro _ _; simp [base, hf]
    simpa only [AlgHom.comp_apply, Subalgebra.val_apply, z.2 σ] using AlgHom.congr_fun hcomm z.1

/-- Underlying tensor-product formula for `twistedAlgebraMap`. -/
@[simp, grind =] theorem val_twistedAlgebraMap (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    {R₁ R₂ : Type*} [CommRing R₁] [Algebra F R₁] [MulSemiringAction (AutSemidirect Γ) R₁]
    [SMulCommClass (AutSemidirect Γ) F R₁]
    [CommRing R₂] [Algebra F R₂] [MulSemiringAction (AutSemidirect Γ) R₂]
    [SMulCommClass (AutSemidirect Γ) F R₂]
    (f : R₁ →ₐ[F] R₂) (hf : ∀ (s : AutSemidirect Γ) (r : R₁), f (s • r) = s • f r)
    (z : twistedAlgebra F τ R₁) :
    (twistedAlgebraMap F τ f hf z).1 =
      Algebra.TensorProduct.map (AlgHom.id (SeparableClosure F) (SeparableClosure F)) f z.1 := by
  exact AlgHom.coe_codRestrict _ _ _ z

/-- `twistedAlgebraMap` preserves injectivity of `AutSemidirect Γ`-equivariant algebra homs. -/
theorem twistedAlgebraMap_injective (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)
    {R₁ R₂ : Type*} [CommRing R₁] [Algebra F R₁] [MulSemiringAction (AutSemidirect Γ) R₁]
    [SMulCommClass (AutSemidirect Γ) F R₁]
    [CommRing R₂] [Algebra F R₂] [MulSemiringAction (AutSemidirect Γ) R₂]
    [SMulCommClass (AutSemidirect Γ) F R₂]
    (f : R₁ →ₐ[F] R₂) (hf : ∀ (s : AutSemidirect Γ) (r : R₁), f (s • r) = s • f r)
    (hinj : Function.Injective f) :
    Function.Injective (twistedAlgebraMap F τ f hf) := fun _ _ h ↦ by
  let Ω := SeparableClosure F
  have hbase_inj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id Ω Ω) f) := by
    have hlin : (Algebra.TensorProduct.map (AlgHom.id Ω Ω) f).toLinearMap.restrictScalars F =
        LinearMap.lTensor Ω f.toLinearMap := by apply TensorProduct.ext'; intro _ _; rfl
    change Function.Injective
      ((Algebra.TensorProduct.map (AlgHom.id Ω Ω) f).toLinearMap.restrictScalars F)
    rw [hlin]; exact Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hinj
  exact Subtype.ext (hbase_inj (congrArg Subtype.val h))

end AffineAlgebraTwist

section TwistedCoordinateRing

universe u v

private noncomputable def piTensorPiEquiv (Ω : Type u) (α : Type*) (β : Type*)
    [CommRing Ω] [Fintype α] [DecidableEq α] : (α → Ω) ⊗[Ω] (β → Ω) ≃ₐ[Ω] (α × β → Ω) :=
  let fwd : (α → Ω) ⊗[Ω] (β → Ω) →ₐ[Ω] (α × β → Ω) :=
    Algebra.TensorProduct.lift
      { toFun f p := f p.1, map_one' := rfl, map_mul' _ _ := rfl,
        map_zero' := rfl, map_add' _ _ := rfl, commutes' _ := rfl }
      { toFun g p := g p.2, map_one' := rfl, map_mul' _ _ := rfl,
        map_zero' := rfl, map_add' _ _ := rfl, commutes' _ := rfl }
      fun _ _ ↦ Commute.all _ _
  let inv : (α × β → Ω) → (α → Ω) ⊗[Ω] (β → Ω) :=
    fun h ↦ ∑ a : α, Pi.single (M := fun _ : α ↦ Ω) a (1 : Ω) ⊗ₜ[Ω] (fun b ↦ h (a, b))
  AlgEquiv.ofBijective fwd ⟨Function.LeftInverse.injective (g := inv) fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | tmul f g =>
        have hstep (a : α) : Pi.single (M := fun _ : α ↦ Ω) a (1 : Ω) ⊗ₜ[Ω] (fun b ↦ f a * g b) =
            Pi.single (M := fun _ : α ↦ Ω) a (f a) ⊗ₜ[Ω] g := by
          change Pi.single (M := fun _ : α ↦ Ω) a (1 : Ω) ⊗ₜ[Ω] (f a • g) = _
          rw [← TensorProduct.smul_tmul]; congr 1; ext x; simp [Pi.single_apply]
        change ∑ a : α, Pi.single (M := fun _ : α ↦ Ω) a (1 : Ω) ⊗ₜ[Ω] (fun b ↦ f a * g b) = _
        simp_rw [hstep, ← TensorProduct.sum_tmul]; congr 1; ext a; simp
      | add x y hx hy =>
        rw [map_add]
        have hadd : inv (fwd x + fwd y) = inv (fwd x) + inv (fwd y) := by
          simp only [inv, Pi.add_apply, ← Finset.sum_add_distrib, ← TensorProduct.tmul_add]; rfl
        rw [hadd, hx, hy],
    Function.RightInverse.surjective (g := inv) fun h ↦ funext fun p ↦ by
      have hterm (a : α) :
          fwd (Pi.single (M := fun _ : α ↦ Ω) a (1 : Ω) ⊗ₜ[Ω] (fun b ↦ h (a, b))) p =
            Pi.single (M := fun _ : α ↦ Ω) a (1 : Ω) p.1 * h (a, p.2) := rfl
      rw [show fwd (inv h) p = ∑ a : α,
        fwd (Pi.single (M := fun _ : α ↦ Ω) a (1 : Ω) ⊗ₜ[Ω] (fun b ↦ h (a, b))) p from by
          simp [inv, map_sum]]
      simp_rw [hterm, Pi.single_apply]; simp⟩

private theorem piTensorPiEquiv_tmul {Ω : Type u} {α β : Type*} [CommRing Ω] [Fintype α]
    [DecidableEq α] (f : α → Ω) (g : β → Ω) (p : α × β) :
    piTensorPiEquiv Ω α β (f ⊗ₜ[Ω] g) p = f p.1 * g p.2 := rfl

section Core

variable (F : Type u) (Γ : Type v) [Field F] [Group Γ] (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)

/-- Galois-invariant `F`-subalgebra of `Γ → SeparableClosure F` for
`(σ • f) g = σ (f ((τ σ)⁻¹ g))`. -/
noncomputable def twistedCoordinateSubalgebra : Subalgebra F (Γ → SeparableClosure F) where
  carrier := {f : Γ → SeparableClosure F |
    ∀ (σ : AbsoluteGaloisGroup F) (g : Γ), σ (f (AutGroup.mulEquiv Γ (τ σ)⁻¹ g)) = f g}
  mul_mem' {f₁ f₂} h₁ h₂ σ g := by simp only [Pi.mul_apply, map_mul, h₁ σ g, h₂ σ g]
  one_mem' _ _ := by simp
  add_mem' {f₁ f₂} h₁ h₂ σ g := by simp only [Pi.add_apply, map_add, h₁ σ g, h₂ σ g]
  zero_mem' _ _ := by simp
  algebraMap_mem' r _ _ := by simp [AlgEquiv.commutes]

/-- Cocycle-twisted coordinate Hopf algebra `^τ (F^Γ)` associated to `Γ` and
`τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ`. -/
@[expose] def twistedCoordinateRing : Type (max u v) := twistedCoordinateSubalgebra F Γ τ

namespace twistedCoordinateRing
/-- Commutative ring structure on `twistedCoordinateRing F Γ τ`. -/
noncomputable instance instCommRing : CommRing (twistedCoordinateRing F Γ τ) :=
  inferInstanceAs (CommRing (twistedCoordinateSubalgebra F Γ τ))
/-- `F`-algebra structure on `twistedCoordinateRing F Γ τ`. -/
noncomputable instance instAlgebra : Algebra F (twistedCoordinateRing F Γ τ) :=
  inferInstanceAs (Algebra F (twistedCoordinateSubalgebra F Γ τ))
/-- Canonical inclusion `twistedCoordinateRing F Γ τ →ₐ[F] (Γ → SeparableClosure F)`. -/
noncomputable def val : twistedCoordinateRing F Γ τ →ₐ[F] (Γ → SeparableClosure F) :=
  (twistedCoordinateSubalgebra F Γ τ).val
/-- Evaluation of an element of `twistedCoordinateRing F Γ τ` at `g : Γ`. -/
noncomputable def eval (g : Γ) : twistedCoordinateRing F Γ τ →ₐ[F] SeparableClosure F :=
  (Pi.evalAlgHom F (fun _ : Γ ↦ SeparableClosure F) g).comp (val F Γ τ)
/-- Constructor for `twistedCoordinateRing F Γ τ` from an invariant function. -/
noncomputable def mk (f : Γ → SeparableClosure F)
    (hf : ∀ (σ : AbsoluteGaloisGroup F) (g : Γ), σ (f (AutGroup.mulEquiv Γ (τ σ)⁻¹ g)) = f g) :
    twistedCoordinateRing F Γ τ := ⟨f, hf⟩
/-- `twistedCoordinateRing F Γ τ` is nontrivial since `1 : Γ` gives a homomorphism to a field. -/
instance instNontrivial : Nontrivial (twistedCoordinateRing F Γ τ) :=
  (eval F Γ τ 1).domain_nontrivial

section EvalAPI
variable {F Γ τ}
@[simp, grind =] theorem val_apply (f : twistedCoordinateRing F Γ τ) (g : Γ) :
    val F Γ τ f g = eval F Γ τ g f := by rfl
@[simp, grind =] theorem eval_mk (f : Γ → SeparableClosure F) (hf) (g : Γ) :
    eval F Γ τ g (mk F Γ τ f hf) = f g := by rfl
@[ext] theorem ext {f₁ f₂ : twistedCoordinateRing F Γ τ}
    (h : ∀ g : Γ, eval F Γ τ g f₁ = eval F Γ τ g f₂) : f₁ = f₂ := Subtype.ext (funext h)
theorem eval_galois_inv (f : twistedCoordinateRing F Γ τ) (σ : AbsoluteGaloisGroup F) (g : Γ) :
    σ (eval F Γ τ (AutGroup.mulEquiv Γ (τ σ)⁻¹ g) f) = eval F Γ τ g f := f.2 σ g
theorem eval_galois (f : twistedCoordinateRing F Γ τ) (σ : AbsoluteGaloisGroup F) (g : Γ) :
    σ (eval F Γ τ g f) = eval F Γ τ (AutGroup.mulEquiv Γ (τ σ) g) f := by
  simpa only [map_inv, MulAut.inv_def, MulEquiv.symm_apply_apply] using
    eval_galois_inv f σ (AutGroup.mulEquiv Γ (τ σ) g)
end EvalAPI

/-- Descended counit `twistedCoordinateRing F Γ τ →ₐ[F] F`, characterized by evaluation at `1`. -/
noncomputable def counitAlgHom : twistedCoordinateRing F Γ τ →ₐ[F] F :=
  have hmem (f : twistedCoordinateRing F Γ τ) :
      eval F Γ τ 1 f ∈ (⊥ : IntermediateField F (SeparableClosure F)) := by
    rw [InfiniteGalois.mem_bot_iff_fixed]; intro σ; simpa only [map_one] using eval_galois f σ 1
  (IntermediateField.botEquiv F (SeparableClosure F)).toAlgHom.comp
    { toFun f := ⟨eval F Γ τ 1 f, hmem f⟩
      map_one' := Subtype.ext (map_one _), map_mul' _ _ := Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' _ _ := Subtype.ext (map_add _ _ _),
      commutes' r := Subtype.ext ((eval F Γ τ 1).commutes r) }

@[simp, grind =] theorem algebraMap_counitAlgHom (f : twistedCoordinateRing F Γ τ) :
    algebraMap F (SeparableClosure F) (counitAlgHom F Γ τ f) = eval F Γ τ 1 f :=
  congrArg Subtype.val <| (IntermediateField.botEquiv F (SeparableClosure F)).symm_apply_apply
    ⟨eval F Γ τ 1 f, (InfiniteGalois.mem_bot_iff_fixed _).mpr fun σ ↦ by
      simpa only [map_one] using eval_galois f σ 1⟩

/-- Explicit antipode `twistedCoordinateRing F Γ τ →ₐ[F] twistedCoordinateRing F Γ τ`. -/
noncomputable def antipodeAlgHom :
    twistedCoordinateRing F Γ τ →ₐ[F] twistedCoordinateRing F Γ τ where
  toFun f := mk F Γ τ (fun g ↦ eval F Γ τ g⁻¹ f) fun σ g ↦ by
    simpa only [map_inv] using eval_galois_inv f σ g⁻¹
  map_one' := ext fun _ ↦ by simp
  map_mul' _ _ := ext fun _ ↦ by simp
  map_zero' := ext fun _ ↦ by simp
  map_add' _ _ := ext fun _ ↦ by simp
  commutes' _ := ext fun _ ↦ by simp

@[simp, grind =] theorem eval_antipodeAlgHom (f : twistedCoordinateRing F Γ τ) (g : Γ) :
    eval F Γ τ g (antipodeAlgHom F Γ τ f) = eval F Γ τ g⁻¹ f := by rfl
end twistedCoordinateRing

end Core

section FiniteHopf

variable (F : Type u) (Γ : Type v) [Field F] [Group Γ] [Finite Γ]
  (τ : AbsoluteGaloisGroup F →ₜ* AutGroup Γ)

omit [Finite Γ] in
private lemma eval_mem_fixedField_ker (f : twistedCoordinateRing F Γ τ) (g : Γ) :
    twistedCoordinateRing.eval F Γ τ g f ∈
      IntermediateField.fixedField (kerClosedSubgroup F τ).1 := by
  rw [IntermediateField.mem_fixedField_iff]; intro u hu
  have h := twistedCoordinateRing.eval_galois f u g
  rwa [show τ u = 1 from hu, map_one, MulAut.one_apply] at h

private noncomputable def twistedCoordinateBaseChangeHom :
    SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ →ₐ[SeparableClosure F]
      (Γ → SeparableClosure F) :=
  Algebra.TensorProduct.lift (Algebra.ofId (SeparableClosure F) (Γ → SeparableClosure F))
    (twistedCoordinateRing.val F Γ τ) fun _ _ ↦ Commute.all _ _

private theorem twistedCoordinateBaseChangeHom_bijective :
    Function.Bijective (twistedCoordinateBaseChangeHom F Γ τ) := by
  classical
  let G := AbsoluteGaloisGroup F; let Ω := SeparableClosure F; let A := twistedCoordinateRing F Γ τ
  let Hcl := kerClosedSubgroup F τ; let U := Hcl.1
  let L : IntermediateField F Ω := IntermediateField.fixedField U
  have _ : FiniteDimensional F L := finiteDimensional_fixedField_ker F τ
  let qEquiv : G ⧸ U ≃* Gal(L/F) := InfiniteGalois.normalAutEquivQuotient Hcl
  have hact_memL (σ : G) (f : Γ → L) (g : Γ) : σ (f (AutGroup.mulEquiv Γ (τ σ)⁻¹ g) : Ω) ∈ L := by
    rw [IntermediateField.mem_fixedField_iff]; intro u hu
    let v := σ⁻¹ * u * σ
    have hv : v ∈ U := (MonoidHom.normal_ker τ.toMonoidHom).conj_mem' u hu σ
    have h1 : σ (f (AutGroup.mulEquiv Γ (τ σ)⁻¹ g) : Ω) =
        (σ * v) (f (AutGroup.mulEquiv Γ (τ (σ * v))⁻¹ g) : Ω) := by
      rw [map_mul, show τ v = 1 from hv, mul_one, AlgEquiv.mul_apply]
      congr 1; exact ((IntermediateField.mem_fixedField_iff U _).mp (f _).2 v hv).symm
    symm; refine h1.trans ?_
    rw [show σ * v = u * σ by dsimp only [v]; group, map_mul, show τ u = 1 from hu, one_mul,
      AlgEquiv.mul_apply]
  let ρG : G →* Module.End F (Γ → L) :=
    { toFun σ :=
        { toFun f g := ⟨σ (f (AutGroup.mulEquiv Γ (τ σ)⁻¹ g) : Ω), hact_memL σ f g⟩
          map_add' _ _ := funext fun _ ↦ Subtype.ext (map_add σ _ _)
          map_smul' r _ := funext fun _ ↦ Subtype.ext <| by
            simpa only [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul] using map_smul σ r _ }
      map_one' := LinearMap.ext fun _ ↦ funext fun _ ↦ Subtype.ext <| by
        change (1 : G) (_ : Ω) = _; rw [map_one, inv_one, map_one, MulAut.one_apply]; rfl
      map_mul' σ₁ σ₂ := LinearMap.ext fun _ ↦ funext fun _ ↦ Subtype.ext <| by
        change (σ₁ * σ₂) (_ : Ω) = σ₁ (σ₂ (_ : Ω)); simp [mul_inv_rev]; rfl }
  have hU_ker (u : G) (hu : u ∈ U) : ρG u = 1 :=
    LinearMap.ext fun f ↦ funext fun g ↦ Subtype.ext <| by
      change u (f (AutGroup.mulEquiv Γ (τ u)⁻¹ g) : Ω) = f g
      rw [show τ u = 1 from hu, inv_one, map_one, MulAut.one_apply]
      exact (IntermediateField.mem_fixedField_iff U _).mp (f g).2 u hu
  let ρ : Representation F Gal(L/F) (Γ → L) :=
    (QuotientGroup.lift U ρG hU_ker).comp qEquiv.symm.toMonoidHom
  have hρ_coe (σ : G) (f : Γ → L) (g : Γ) :
      (ρ (qEquiv σ) f g : Ω) = σ (f (AutGroup.mulEquiv Γ (τ σ)⁻¹ g) : Ω) := by simp [ρ, ρG]
  let embL : A →ₗ[F] (Γ → L) :=
    { toFun f g := ⟨twistedCoordinateRing.eval F Γ τ g f, eval_mem_fixedField_ker F Γ τ f g⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let _ := Fintype.ofFinite Γ
  exact galoisDescent_baseChange_bijective F (L := L) ρ
    (fun γ a f ↦ by
      obtain ⟨q, rfl⟩ := qEquiv.surjective γ
      refine QuotientGroup.induction_on q fun σ ↦ funext fun g ↦ Subtype.ext <| by
        change (ρ (qEquiv σ) (fun p ↦ a * f p) g : Ω) =
          ((qEquiv σ a : L) : Ω) * (ρ (qEquiv σ) f g : Ω)
        rw [hρ_coe, hρ_coe, InfiniteGalois.normalAutEquivQuotient_apply,
          AlgEquiv.restrictNormalHom_apply]
        exact map_mul σ (a : Ω) _)
    embL (fun _ _ h ↦ twistedCoordinateRing.ext fun g ↦ congrArg Subtype.val (congrFun h g))
    (fun f γ ↦ by
      obtain ⟨q, rfl⟩ := qEquiv.surjective γ
      refine QuotientGroup.induction_on q fun σ ↦ funext fun g ↦ Subtype.ext <|
        (hρ_coe σ (embL f) g).trans (f.2 σ g))
    (fun f hf ↦ ⟨twistedCoordinateRing.mk F Γ τ (fun g ↦ (f g : Ω)) fun σ g ↦
      (hρ_coe σ f g).symm.trans (congrArg Subtype.val (congrFun (hf (qEquiv σ)) g)),
      funext fun _ ↦ Subtype.ext rfl⟩)
    ((TensorProduct.piRight L Ω Ω (fun _ : Γ ↦ L)).trans
      (LinearEquiv.piCongrRight fun _ ↦ TensorProduct.AlgebraTensorModule.rid L Ω Ω))
    (twistedCoordinateBaseChangeHom F Γ τ) (map_add _) fun a f ↦ funext fun g ↦ by
      rw [twistedCoordinateBaseChangeHom, Algebra.TensorProduct.lift_tmul]
      change a * twistedCoordinateRing.eval F Γ τ g f = (embL f g) • a
      rw [Algebra.smul_def, mul_comm]; rfl

/-- Canonical `SeparableClosure F`-algebra isomorphism identifying
`SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ` with `Γ → SeparableClosure F`. -/
noncomputable def twistedCoordinateBaseChangeEquiv :
    SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ ≃ₐ[SeparableClosure F]
      (Γ → SeparableClosure F) :=
  AlgEquiv.ofBijective (twistedCoordinateBaseChangeHom F Γ τ)
    (twistedCoordinateBaseChangeHom_bijective F Γ τ)

@[simp, grind =] theorem twistedCoordinateBaseChangeEquiv_tmul
    (a : SeparableClosure F) (f : twistedCoordinateRing F Γ τ) (g : Γ) :
    twistedCoordinateBaseChangeEquiv F Γ τ (a ⊗ₜ[F] f) g =
      a * twistedCoordinateRing.eval F Γ τ g f := by
  simp only [twistedCoordinateBaseChangeEquiv, AlgEquiv.coe_ofBijective,
    twistedCoordinateBaseChangeHom, Algebra.TensorProduct.lift_tmul, Pi.mul_apply,
    Algebra.ofId_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    twistedCoordinateRing.val_apply]

theorem twistedCoordinateBaseChangeEquiv_galois (σ : AbsoluteGaloisGroup F)
    (u : SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ) (g : Γ) :
    twistedCoordinateBaseChangeEquiv F Γ τ (TensorProduct.map σ.toLinearMap LinearMap.id u) g =
      σ (twistedCoordinateBaseChangeEquiv F Γ τ u (AutGroup.mulEquiv Γ (τ σ)⁻¹ g)) := by
  induction u using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, LinearMap.id_apply,
      twistedCoordinateBaseChangeEquiv_tmul, map_mul, twistedCoordinateRing.eval_galois_inv]
  | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]

/-- `twistedCoordinateRing F Γ τ` is module-finite over `F`. -/
instance instModuleFiniteTwistedCoordinateRing :
    Module.Finite F (twistedCoordinateRing F Γ τ) := by
  have _ := finiteDimensional_fixedField_ker F τ; let _ := Fintype.ofFinite Γ
  exact Module.Finite.of_injective
    ({ toFun := fun f g ↦ ⟨twistedCoordinateRing.eval F Γ τ g f,
          eval_mem_fixedField_ker F Γ τ f g⟩
       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      twistedCoordinateRing F Γ τ →ₗ[F]
        (Γ → IntermediateField.fixedField (kerClosedSubgroup F τ).1))
    fun _ _ h ↦ twistedCoordinateRing.ext fun g ↦ congrArg Subtype.val (congrFun h g)

/-- The `F`-dimension of `twistedCoordinateRing F Γ τ` equals `Nat.card Γ`. -/
theorem finrank_twistedCoordinateRing :
    Module.finrank F (twistedCoordinateRing F Γ τ) = Nat.card Γ := by
  let _ := Fintype.ofFinite Γ
  rw [← Module.finrank_baseChange (R := SeparableClosure F),
    (twistedCoordinateBaseChangeEquiv F Γ τ).toLinearEquiv.finrank_eq,
    Module.finrank_pi, Nat.card_eq_fintype_card]

/-- `twistedCoordinateRing F Γ τ` is étale over `F`. -/
instance instEtaleTwistedCoordinateRing : Algebra.Etale F (twistedCoordinateRing F Γ τ) := by
  have : Algebra.Etale (SeparableClosure F)
      (SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ) :=
    Algebra.Etale.of_equiv (twistedCoordinateBaseChangeEquiv F Γ τ).symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat (SeparableClosure F)

namespace twistedCoordinateRing

/-- Base-changed tensor-square identification
`SeparableClosure F ⊗[F] (A ⊗[F] A) ≃ₐ[SeparableClosure F] (Γ × Γ → SeparableClosure F)`. -/
noncomputable def tensorSquareBaseChangeEquiv :
    SeparableClosure F ⊗[F] (twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ) ≃ₐ[
      SeparableClosure F] (Γ × Γ → SeparableClosure F) := by
  classical
  let _ := Fintype.ofFinite Γ
  exact ((Algebra.TensorProduct.baseChangeTensorAlgEquiv F (SeparableClosure F)
    (twistedCoordinateRing F Γ τ) (twistedCoordinateRing F Γ τ)).trans
    (Algebra.TensorProduct.congr (twistedCoordinateBaseChangeEquiv F Γ τ)
      (twistedCoordinateBaseChangeEquiv F Γ τ))).trans
    (piTensorPiEquiv (SeparableClosure F) Γ Γ)

@[simp, grind =] theorem tensorSquareBaseChangeEquiv_tmul
    (a : SeparableClosure F) (f₁ f₂ : twistedCoordinateRing F Γ τ) (p : Γ × Γ) :
    tensorSquareBaseChangeEquiv F Γ τ (a ⊗ₜ[F] (f₁ ⊗ₜ[F] f₂)) p =
      a * eval F Γ τ p.1 f₁ * eval F Γ τ p.2 f₂ := by
  classical
  let _ := Fintype.ofFinite Γ
  simp only [tensorSquareBaseChangeEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, piTensorPiEquiv_tmul,
    twistedCoordinateBaseChangeEquiv_tmul, one_mul]

private theorem tensorSquareBaseChangeEquiv_one_tmul (p : Γ × Γ)
    (t : twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ) :
    tensorSquareBaseChangeEquiv F Γ τ (1 ⊗ₜ[F] t) p =
      Algebra.TensorProduct.lift (eval F Γ τ p.1) (eval F Γ τ p.2)
        (fun _ _ ↦ Commute.all _ _) t := by
  induction t using TensorProduct.inductionOn with
  | tmul _ _ => simp
  | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add, Pi.add_apply, map_add, hx, hy]

/-- Base-changed comultiplication on `SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ`. -/
noncomputable def comulBase :
    SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ →ₐ[SeparableClosure F]
      SeparableClosure F ⊗[F] (twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ) :=
  (tensorSquareBaseChangeEquiv F Γ τ).symm.toAlgHom.comp
    (({ toFun := fun (f : Γ → SeparableClosure F) (p : Γ × Γ) ↦ f (p.1 * p.2),
        map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
        map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl } :
        (Γ → SeparableClosure F) →ₐ[SeparableClosure F] (Γ × Γ → SeparableClosure F)).comp
      (twistedCoordinateBaseChangeEquiv F Γ τ).toAlgHom)

private theorem tensorSquareBaseChangeEquiv_comulBase
    (u : SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ) (p : Γ × Γ) :
    tensorSquareBaseChangeEquiv F Γ τ (comulBase F Γ τ u) p =
      twistedCoordinateBaseChangeEquiv F Γ τ u (p.1 * p.2) :=
  congrFun ((tensorSquareBaseChangeEquiv F Γ τ).apply_symm_apply
    (fun q : Γ × Γ ↦ twistedCoordinateBaseChangeEquiv F Γ τ u (q.1 * q.2))) p

private theorem comulBase_galois (σ : AbsoluteGaloisGroup F)
    (u : SeparableClosure F ⊗[F] twistedCoordinateRing F Γ τ) :
    comulBase F Γ τ (TensorProduct.map σ.toLinearMap LinearMap.id u) =
      TensorProduct.map σ.toLinearMap LinearMap.id (comulBase F Γ τ u) := by
  apply (tensorSquareBaseChangeEquiv F Γ τ).injective; ext p
  have hev_gal (w : SeparableClosure F ⊗[F]
      (twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ)) :
      tensorSquareBaseChangeEquiv F Γ τ (TensorProduct.map σ.toLinearMap LinearMap.id w) p =
      σ (tensorSquareBaseChangeEquiv F Γ τ w
        (AutGroup.mulEquiv Γ (τ σ)⁻¹ p.1, AutGroup.mulEquiv Γ (τ σ)⁻¹ p.2)) := by
    induction w using TensorProduct.inductionOn with
    | tmul _ t =>
      induction t using TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [TensorProduct.map_tmul, AlgEquiv.toLinearMap_apply, LinearMap.id_apply,
          tensorSquareBaseChangeEquiv_tmul, map_mul, eval_galois_inv]
      | add _ _ ht₁ ht₂ => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, ht₁, ht₂]
    | add _ _ hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  rw [tensorSquareBaseChangeEquiv_comulBase, twistedCoordinateBaseChangeEquiv_galois, hev_gal,
    tensorSquareBaseChangeEquiv_comulBase, map_mul]

/-- Descended comultiplication on `twistedCoordinateRing F Γ τ`. -/
noncomputable def comulAlgHom :
    twistedCoordinateRing F Γ τ →ₐ[F]
      twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ :=
  (comulBase F Γ τ).galoisDescend (comulBase_galois F Γ τ)

@[simp, grind =] theorem lift_eval_comulAlgHom (g₁ g₂ : Γ) (f : twistedCoordinateRing F Γ τ) :
    Algebra.TensorProduct.lift (eval F Γ τ g₁) (eval F Γ τ g₂) (fun _ _ ↦ Commute.all _ _)
      (comulAlgHom F Γ τ f) = eval F Γ τ (g₁ * g₂) f := by
  rw [← tensorSquareBaseChangeEquiv_one_tmul F Γ τ (g₁, g₂), comulAlgHom,
    (comulBase F Γ τ).one_tmul_galoisDescend (comulBase_galois F Γ τ) f,
    tensorSquareBaseChangeEquiv_comulBase, twistedCoordinateBaseChangeEquiv_tmul, one_mul]

/-- Two elements of the tensor square of `twistedCoordinateRing F Γ τ` are equal iff they agree
under all pairwise evaluations `(eval g₁) ⊗ (eval g₂)`. -/
theorem tensor_eq_of_lift_eval_eq
    {t₁ t₂ : twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ}
    (h : ∀ g₁ g₂ : Γ,
      Algebra.TensorProduct.lift (eval F Γ τ g₁) (eval F Γ τ g₂) (fun _ _ ↦ Commute.all _ _) t₁ =
      Algebra.TensorProduct.lift (eval F Γ τ g₁) (eval F Γ τ g₂) (fun _ _ ↦ Commute.all _ _) t₂) :
    t₁ = t₂ := by
  apply Algebra.TensorProduct.includeRight_injective (R := F) (A := SeparableClosure F)
    (algebraMap F (SeparableClosure F)).injective
  apply (tensorSquareBaseChangeEquiv F Γ τ).injective; ext p
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
    tensorSquareBaseChangeEquiv_one_tmul, tensorSquareBaseChangeEquiv_one_tmul, h p.1 p.2]

private theorem triple_eq_of_lift_eval_eq
    {w₁ w₂ : twistedCoordinateRing F Γ τ ⊗[F]
      (twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ)}
    (h : ∀ g₁ g₂ g₃ : Γ,
      Algebra.TensorProduct.lift (eval F Γ τ g₁)
        (Algebra.TensorProduct.lift (eval F Γ τ g₂) (eval F Γ τ g₃) (fun _ _ ↦ Commute.all _ _))
        (fun _ _ ↦ Commute.all _ _) w₁ =
      Algebra.TensorProduct.lift (eval F Γ τ g₁)
        (Algebra.TensorProduct.lift (eval F Γ τ g₂) (eval F Γ τ g₃) (fun _ _ ↦ Commute.all _ _))
        (fun _ _ ↦ Commute.all _ _) w₂) :
    w₁ = w₂ := by
  classical
  let Ω := SeparableClosure F; let A := twistedCoordinateRing F Γ τ; let _ := Fintype.ofFinite Γ
  let e3 : Ω ⊗[F] (A ⊗[F] (A ⊗[F] A)) ≃ₐ[Ω] (Γ × (Γ × Γ) → Ω) :=
    ((Algebra.TensorProduct.baseChangeTensorAlgEquiv F Ω A (A ⊗[F] A)).trans
      (Algebra.TensorProduct.congr (twistedCoordinateBaseChangeEquiv F Γ τ)
        (tensorSquareBaseChangeEquiv F Γ τ))).trans (piTensorPiEquiv Ω Γ (Γ × Γ))
  apply Algebra.TensorProduct.includeRight_injective (R := F) (A := Ω) (algebraMap F Ω).injective
  apply e3.injective; ext p
  have hev (w : A ⊗[F] (A ⊗[F] A)) : e3 (1 ⊗ₜ[F] w) p =
      Algebra.TensorProduct.lift (eval F Γ τ p.1)
        (Algebra.TensorProduct.lift (eval F Γ τ p.2.1) (eval F Γ τ p.2.2)
          (fun _ _ ↦ Commute.all _ _)) (fun _ _ ↦ Commute.all _ _) w := by
    induction w using TensorProduct.inductionOn with
    | tmul _ t =>
      induction t using TensorProduct.inductionOn with
      | tmul _ _ =>
        simp only [e3, AlgEquiv.trans_apply, Algebra.TensorProduct.baseChangeTensorAlgEquiv_tmul,
          Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
          piTensorPiEquiv_tmul, Algebra.TensorProduct.lift_tmul]
        dsimp only [Ω]
        rw [twistedCoordinateBaseChangeEquiv_tmul, tensorSquareBaseChangeEquiv_tmul, one_mul,
          one_mul]
      | add _ _ ht₁ ht₂ => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, ht₁, ht₂]
    | add _ _ hu hv => simp only [TensorProduct.tmul_add, map_add, Pi.add_apply, hu, hv]
  rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
    hev, hev, h p.1 p.2.1 p.2.2]

/-- Descended bialgebra structure on `twistedCoordinateRing F Γ τ`. -/
noncomputable instance instBialgebra : Bialgebra F (twistedCoordinateRing F Γ τ) where
  comul := (comulAlgHom F Γ τ).toLinearMap
  counit := (counitAlgHom F Γ τ).toLinearMap
  coassoc := by
    refine LinearMap.ext fun f ↦ triple_eq_of_lift_eval_eq F Γ τ fun g₁ g₂ g₃ ↦ ?_
    let A := twistedCoordinateRing F Γ τ; let ev := eval F Γ τ
    let μ := Algebra.TensorProduct.lift (ev g₁)
      (Algebra.TensorProduct.lift (ev g₂) (ev g₃) fun _ _ ↦ Commute.all _ _)
      fun _ _ ↦ Commute.all _ _
    have hassoc (s : A ⊗[F] A) (y : A) : μ (TensorProduct.assoc F A A A (s ⊗ₜ[F] y)) =
        Algebra.TensorProduct.lift (ev g₁) (ev g₂) (fun _ _ ↦ Commute.all _ _) s * ev g₃ y := by
      induction s using TensorProduct.inductionOn with
      | tmul _ _ => simp [μ, mul_assoc]
      | add _ _ ha hb => simp [TensorProduct.add_tmul, add_mul, ha, hb]
    have hL (t : A ⊗[F] A) : μ (TensorProduct.assoc F A A A
        ((comulAlgHom F Γ τ).toLinearMap.rTensor A t)) =
        Algebra.TensorProduct.lift (ev (g₁ * g₂)) (ev g₃) (fun _ _ ↦ Commute.all _ _) t := by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp [hassoc, ev]
      | add _ _ hu hv => simp [hu, hv]
    have hR (t : A ⊗[F] A) : μ ((comulAlgHom F Γ τ).toLinearMap.lTensor A t) =
        Algebra.TensorProduct.lift (ev g₁) (ev (g₂ * g₃)) (fun _ _ ↦ Commute.all _ _) t := by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp [μ, ev]
      | add _ _ hu hv => simp [hu, hv]
    change μ (TensorProduct.assoc F A A A ((comulAlgHom F Γ τ).toLinearMap.rTensor A
      (comulAlgHom F Γ τ f))) = μ ((comulAlgHom F Γ τ).toLinearMap.lTensor A (comulAlgHom F Γ τ f))
    rw [hL, hR, lift_eval_comulAlgHom, lift_eval_comulAlgHom, mul_assoc]
  rTensor_counit_comp_comul := LinearMap.ext fun f ↦
    (TensorProduct.lid F (twistedCoordinateRing F Γ τ)).injective <| ext fun g ↦ by
      have h (t : twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ) :
          eval F Γ τ g (TensorProduct.lid F _ ((counitAlgHom F Γ τ).toLinearMap.rTensor _ t)) =
          Algebra.TensorProduct.lift (eval F Γ τ 1) (eval F Γ τ g)
            (fun _ _ ↦ Commute.all _ _) t := by
        induction t using TensorProduct.inductionOn with
        | tmul _ _ => simp [Algebra.smul_def]
        | add _ _ hu hv => simp [hu, hv]
      simp [h]
  lTensor_counit_comp_comul := LinearMap.ext fun f ↦
    (TensorProduct.rid F (twistedCoordinateRing F Γ τ)).injective <| ext fun g ↦ by
      have h (t : twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ) :
          eval F Γ τ g (TensorProduct.rid F _ ((counitAlgHom F Γ τ).toLinearMap.lTensor _ t)) =
          Algebra.TensorProduct.lift (eval F Γ τ g) (eval F Γ τ 1)
            (fun _ _ ↦ Commute.all _ _) t := by
        induction t using TensorProduct.inductionOn with
        | tmul _ _ => simp [Algebra.smul_def, mul_comm]
        | add _ _ hu hv => simp [hu, hv]
      simp [h]
  counit_one := map_one (counitAlgHom F Γ τ)
  mul_compr₂_counit := by ext x y; exact map_mul (counitAlgHom F Γ τ) x y
  comul_one := map_one (comulAlgHom F Γ τ)
  mul_compr₂_comul := by ext x y; exact map_mul (comulAlgHom F Γ τ) x y

/-- Descended commutative Hopf algebra structure on `twistedCoordinateRing F Γ τ`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra F (twistedCoordinateRing F Γ τ) where
  antipode := (antipodeAlgHom F Γ τ).toLinearMap
  mul_antipode_rTensor_comul := LinearMap.ext fun f ↦ ext fun g ↦ by
    have h (t : twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ) :
        eval F Γ τ g (LinearMap.mul' F _ ((antipodeAlgHom F Γ τ).toLinearMap.rTensor _ t)) =
        Algebra.TensorProduct.lift (eval F Γ τ g⁻¹) (eval F Γ τ g)
          (fun _ _ ↦ Commute.all _ _) t := by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ hu hv => simp [hu, hv]
    change eval F Γ τ g (LinearMap.mul' F _ ((antipodeAlgHom F Γ τ).toLinearMap.rTensor _
      (comulAlgHom F Γ τ f))) = eval F Γ τ g (algebraMap F _ (counitAlgHom F Γ τ f))
    rw [h, lift_eval_comulAlgHom, inv_mul_cancel, AlgHom.commutes, algebraMap_counitAlgHom]
  mul_antipode_lTensor_comul := LinearMap.ext fun f ↦ ext fun g ↦ by
    have h (t : twistedCoordinateRing F Γ τ ⊗[F] twistedCoordinateRing F Γ τ) :
        eval F Γ τ g (LinearMap.mul' F _ ((antipodeAlgHom F Γ τ).toLinearMap.lTensor _ t)) =
        Algebra.TensorProduct.lift (eval F Γ τ g) (eval F Γ τ g⁻¹)
          (fun _ _ ↦ Commute.all _ _) t := by
      induction t using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ hu hv => simp [hu, hv]
    change eval F Γ τ g (LinearMap.mul' F _ ((antipodeAlgHom F Γ τ).toLinearMap.lTensor _
      (comulAlgHom F Γ τ f))) = eval F Γ τ g (algebraMap F _ (counitAlgHom F Γ τ f))
    rw [h, lift_eval_comulAlgHom, mul_inv_cancel, AlgHom.commutes, algebraMap_counitAlgHom]

/-- `twistedCoordinateRing F Γ τ` is a smooth finite commutative Hopf algebra over `F`. -/
instance instIsSmoothFinite : IsSmoothFinite F (twistedCoordinateRing F Γ τ) where
  finite := inferInstance; smooth := inferInstance

@[simp, grind =] theorem algebraMap_counit (f : twistedCoordinateRing F Γ τ) :
    algebraMap F (SeparableClosure F) (Coalgebra.counit (R := F) f) = eval F Γ τ 1 f :=
  algebraMap_counitAlgHom F Γ τ f
@[simp, grind =] theorem eval_antipode (f : twistedCoordinateRing F Γ τ) (g : Γ) :
    eval F Γ τ g (HopfAlgebra.antipode F f) = eval F Γ τ g⁻¹ f := by rfl
@[simp, grind =] theorem lift_eval_comul (g₁ g₂ : Γ) (f : twistedCoordinateRing F Γ τ) :
    Algebra.TensorProduct.lift (eval F Γ τ g₁) (eval F Γ τ g₂) (fun _ _ ↦ Commute.all _ _)
      (Coalgebra.comul (R := F) f) = eval F Γ τ (g₁ * g₂) f :=
  lift_eval_comulAlgHom F Γ τ g₁ g₂ f

end twistedCoordinateRing

private noncomputable def twistedToSepClosedPoints {K : Type*} [Field K] [Algebra F K]
    (ιs : SeparableClosure F →ₐ[F] SeparableClosure K) :
    Γ →* SepClosedPoints F (twistedCoordinateRing F Γ τ) K where
  toFun g := SepClosedPoints.ofAlgHom (ιs.comp (twistedCoordinateRing.eval F Γ τ g))
  map_one' := SepClosedPoints.ext fun f ↦ by
    simp only [SepClosedPoints.toAlgHom_ofAlgHom, SepClosedPoints.toAlgHom_one, AlgHom.comp_apply,
      Algebra.ofId_apply, Bialgebra.counitAlgHom_apply]
    rw [← twistedCoordinateRing.algebraMap_counit, ιs.commutes]
  map_mul' g₁ g₂ := SepClosedPoints.ext fun f ↦ by
    simp only [SepClosedPoints.toAlgHom_ofAlgHom, SepClosedPoints.toAlgHom_mul, AlgHom.comp_apply]
    have hcomp : Algebra.TensorProduct.lift (ιs.comp (twistedCoordinateRing.eval F Γ τ g₁))
        (ιs.comp (twistedCoordinateRing.eval F Γ τ g₂)) (fun _ _ ↦ Commute.all _ _) =
        ιs.comp (Algebra.TensorProduct.lift (twistedCoordinateRing.eval F Γ τ g₁)
          (twistedCoordinateRing.eval F Γ τ g₂) (fun _ _ ↦ Commute.all _ _)) := by
      apply Algebra.TensorProduct.ext'; intro _ _; simp
    rw [hcomp, AlgHom.comp_apply, twistedCoordinateRing.lift_eval_comul]

/-- Canonical group isomorphism `SepClosedPoints F (twistedCoordinateRing F Γ τ) K ≃* Γ`
associated to an `F`-embedding `ιs : SeparableClosure F →ₐ[F] SeparableClosure K`. -/
noncomputable def sepClosedPointsTwistedEquiv {K : Type*} [Field K] [Algebra F K]
    (ιs : SeparableClosure F →ₐ[F] SeparableClosure K) :
    SepClosedPoints F (twistedCoordinateRing F Γ τ) K ≃* Γ :=
  have hinj : Function.Injective (twistedToSepClosedPoints F Γ τ ιs) := fun g₁ g₂ h ↦ by
    classical
    let Ω := SeparableClosure F; let eFun := twistedCoordinateBaseChangeEquiv F Γ τ
    have hev (f : twistedCoordinateRing F Γ τ) :
        twistedCoordinateRing.eval F Γ τ g₁ f = twistedCoordinateRing.eval F Γ τ g₂ f :=
      ιs.toRingHom.injective <| by
        simpa [twistedToSepClosedPoints] using
          congrArg (fun p : SepClosedPoints F _ K ↦ p.toAlgHom f) h
    have heq : (Pi.evalAlgHom Ω (fun _ : Γ ↦ Ω) g₁).comp eFun.toAlgHom =
        (Pi.evalAlgHom Ω (fun _ : Γ ↦ Ω) g₂).comp eFun.toAlgHom := by
      apply Algebra.TensorProduct.ext'; intro a f
      change a * twistedCoordinateRing.eval F Γ τ g₁ f =
        a * twistedCoordinateRing.eval F Γ τ g₂ f
      rw [hev f]
    have h1 := AlgHom.congr_fun heq (eFun.symm (Pi.single g₁ 1))
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Pi.evalAlgHom_apply,
      AlgEquiv.apply_symm_apply, Pi.single_apply, ite_true] at h1
    by_contra hne; simp [Ne.symm hne] at h1
  let _ := Fintype.ofFinite Γ
  let _ := Fintype.ofFinite (SepClosedPoints F (twistedCoordinateRing F Γ τ) K)
  have hcard : Fintype.card Γ =
      Fintype.card (SepClosedPoints F (twistedCoordinateRing F Γ τ) K) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      natCard_sepClosedPoints_eq_finrank, finrank_twistedCoordinateRing]
  (MulEquiv.ofBijective (twistedToSepClosedPoints F Γ τ ιs)
    ⟨hinj, (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcard)).mp hinj⟩).symm

@[simp, grind =] theorem toAlgHom_sepClosedPointsTwistedEquiv_symm {K : Type*} [Field K]
    [Algebra F K] (ιs : SeparableClosure F →ₐ[F] SeparableClosure K) (g : Γ) :
    ((sepClosedPointsTwistedEquiv F Γ τ ιs).symm g).toAlgHom =
      ιs.comp (twistedCoordinateRing.eval F Γ τ g) := by
  change (twistedToSepClosedPoints F Γ τ ιs g).toAlgHom = _; simp [twistedToSepClosedPoints]

/-- `sepClosedPointsTwistedEquiv` intertwines the `AbsoluteGaloisGroup K`-action on geometric points
with the twisted action via `τ ∘ absoluteGaloisGroupMap ιs`. -/
theorem sepClosedPointsTwistedEquiv_smul {K : Type*} [Field K] [Algebra F K]
    (ιs : SeparableClosure F →ₐ[F] SeparableClosure K) (σ : AbsoluteGaloisGroup K)
    (p : SepClosedPoints F (twistedCoordinateRing F Γ τ) K) :
    sepClosedPointsTwistedEquiv F Γ τ ιs (σ • p) =
      AutGroup.mulEquiv Γ (τ (absoluteGaloisGroupMap ιs σ))
        (sepClosedPointsTwistedEquiv F Γ τ ιs p) := by
  obtain ⟨g, rfl⟩ := (sepClosedPointsTwistedEquiv F Γ τ ιs).symm.surjective p
  rw [MulEquiv.apply_symm_apply]; apply (sepClosedPointsTwistedEquiv F Γ τ ιs).symm.injective
  rw [MulEquiv.symm_apply_apply]; refine SepClosedPoints.ext fun f ↦ ?_
  rw [SepClosedPoints.toAlgHom_smul_apply, toAlgHom_sepClosedPointsTwistedEquiv_symm,
    toAlgHom_sepClosedPointsTwistedEquiv_symm, AlgHom.comp_apply, AlgHom.comp_apply,
    ← absoluteGaloisGroupMap_commutes, twistedCoordinateRing.eval_galois]

/-- Canonical `AbsoluteGaloisGroup F`-equivariant group isomorphism
`SepClosedPoints F (twistedCoordinateRing F Γ τ) F ≃* TwistedGroup Γ τ`. -/
noncomputable def sepClosedPointsTwistedEquivSelf :
    SepClosedPoints F (twistedCoordinateRing F Γ τ) F ≃* TwistedGroup Γ τ :=
  (sepClosedPointsTwistedEquiv F Γ τ (AlgHom.id F (SeparableClosure F))).trans
    (TwistedGroup.mulEquiv Γ τ).symm

theorem sepClosedPointsTwistedEquivSelf_smul (σ : AbsoluteGaloisGroup F)
    (p : SepClosedPoints F (twistedCoordinateRing F Γ τ) F) :
    sepClosedPointsTwistedEquivSelf F Γ τ (σ • p) =
      σ • sepClosedPointsTwistedEquivSelf F Γ τ p := by
  apply (TwistedGroup.mulEquiv Γ τ).injective; simp only [sepClosedPointsTwistedEquivSelf,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply, TwistedGroup.mulEquiv_smul]
  have hid : absoluteGaloisGroupMap (AlgHom.id F (SeparableClosure F)) σ = σ :=
    AlgEquiv.ext fun x ↦ by
      simpa only [AlgHom.id_apply] using
        absoluteGaloisGroupMap_commutes (AlgHom.id F (SeparableClosure F)) σ x
  simpa only [hid] using
    sepClosedPointsTwistedEquiv_smul F Γ τ (AlgHom.id F (SeparableClosure F)) σ p

private noncomputable def constantToTwistedOneAlgHom :
    ConstantGroup.coordinateRing F Γ →ₐ[F] twistedCoordinateRing F Γ 1 where
  toFun x := twistedCoordinateRing.mk F Γ 1
    (fun g ↦ algebraMap F (SeparableClosure F) (ConstantGroup.eval F Γ g x))
    fun _ _ ↦ by simp [AlgEquiv.commutes]
  map_one' := twistedCoordinateRing.ext fun g ↦ by
    rw [twistedCoordinateRing.eval_mk, map_one, map_one, map_one]
  map_mul' x y := twistedCoordinateRing.ext fun g ↦ by
    rw [twistedCoordinateRing.eval_mk, map_mul, map_mul, map_mul]; rfl
  map_zero' := twistedCoordinateRing.ext fun g ↦ by
    rw [twistedCoordinateRing.eval_mk, map_zero, map_zero, map_zero]
  map_add' x y := twistedCoordinateRing.ext fun g ↦ by
    rw [twistedCoordinateRing.eval_mk, map_add, map_add, map_add]; rfl
  commutes' r := twistedCoordinateRing.ext fun g ↦ by
    rw [twistedCoordinateRing.eval_mk, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply]

private theorem constantToTwistedOne_counit :
    (Bialgebra.counitAlgHom F (twistedCoordinateRing F Γ 1)).comp
      (constantToTwistedOneAlgHom F Γ) =
      Bialgebra.counitAlgHom F (ConstantGroup.coordinateRing F Γ) := by
  ext x; apply (algebraMap F (SeparableClosure F)).injective
  simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
    twistedCoordinateRing.algebraMap_counit]
  change algebraMap F (SeparableClosure F) (ConstantGroup.eval F Γ 1 x) = _
  rw [ConstantGroup.eval_one_eq_counitAlgHom, Bialgebra.counitAlgHom_apply]

private theorem constantToTwistedOne_comul :
    (Algebra.TensorProduct.map (constantToTwistedOneAlgHom F Γ)
      (constantToTwistedOneAlgHom F Γ)).comp
        (Bialgebra.comulAlgHom F (ConstantGroup.coordinateRing F Γ)) =
      (Bialgebra.comulAlgHom F (twistedCoordinateRing F Γ 1)).comp
        (constantToTwistedOneAlgHom F Γ) := by
  let C := ConstantGroup.coordinateRing F Γ; let φ := constantToTwistedOneAlgHom F Γ
  ext x; refine twistedCoordinateRing.tensor_eq_of_lift_eval_eq F Γ 1 fun g₁ g₂ ↦ ?_
  simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, twistedCoordinateRing.lift_eval_comul]
  have hcomp (t : C ⊗[F] C) :
      Algebra.TensorProduct.lift (twistedCoordinateRing.eval F Γ 1 g₁)
        (twistedCoordinateRing.eval F Γ 1 g₂) (fun _ _ ↦ Commute.all _ _)
        (Algebra.TensorProduct.map φ φ t) =
      algebraMap F (SeparableClosure F) (Algebra.TensorProduct.lift
        (ConstantGroup.eval F Γ g₁) (ConstantGroup.eval F Γ g₂) (fun _ _ ↦ Commute.all _ _) t) := by
    induction t using TensorProduct.inductionOn with
    | tmul _ _ =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
        Algebra.TensorProduct.lift_tmul, map_mul]; rfl
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  rw [hcomp]
  have hmul := congrArg (fun p : WithConv (C →ₐ[F] F) ↦ p.ofConv x)
    (ConstantGroup.eval_mul F Γ g₁ g₂)
  rw [WithConv.ofConv_toConv, AlgHom.convMul_apply, WithConv.ofConv_toConv,
    WithConv.ofConv_toConv] at hmul
  exact congrArg (algebraMap F (SeparableClosure F)) hmul.symm

private theorem constantToTwistedOne_bijective :
    Function.Bijective (constantToTwistedOneAlgHom F Γ) := by
  let C := ConstantGroup.coordinateRing F Γ; let φ := constantToTwistedOneAlgHom F Γ
  have hinj : Function.Injective φ := fun x y h ↦
    (ConstantGroup.functionAlgEquiv F Γ).injective <| funext fun g ↦
      (algebraMap F (SeparableClosure F)).injective <| by
        rw [← ConstantGroup.eval_apply, ← ConstantGroup.eval_apply]
        exact congrArg (twistedCoordinateRing.eval F Γ 1 g) h
  have hfin : Module.finrank F C = Module.finrank F (twistedCoordinateRing F Γ 1) := by
    let _ := Fintype.ofFinite Γ
    rw [(ConstantGroup.functionAlgEquiv F Γ).toLinearEquiv.finrank_eq, Module.finrank_pi,
      finrank_twistedCoordinateRing, Nat.card_eq_fintype_card]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := φ.toLinearMap)).mp hinj⟩

/-- Constant specialization: when `τ = 1`, `twistedCoordinateRing F Γ 1` is canonically
bialgebra-isomorphic to `ConstantGroup.coordinateRing F Γ`. -/
noncomputable def twistedCoordinateRingOneEquiv :
    twistedCoordinateRing F Γ 1 ≃ₐc[F] ConstantGroup.coordinateRing F Γ :=
  (BialgEquiv.ofBijective
    (BialgHom.ofAlgHom (constantToTwistedOneAlgHom F Γ)
      (constantToTwistedOne_counit F Γ) (constantToTwistedOne_comul F Γ))
    (constantToTwistedOne_bijective F Γ)).symm

end FiniteHopf

end TwistedCoordinateRing

/-! ### 3. Classification of smooth finite commutative Hopf algebras -/

section Classification

universe u

variable (F H : Type u) [Field F] [CommRing H] [HopfAlgebra F H] [IsSmoothFinite F H]

/-- Continuous Galois action homomorphism
`AbsoluteGaloisGroup F →ₜ* AutGroup (SepClosedPoints F H F)` attached to a smooth finite
commutative Hopf algebra `H/F`. -/
noncomputable def galoisActionHom :
    AbsoluteGaloisGroup F →ₜ* AutGroup (SepClosedPoints F H F) :=
  let f : AbsoluteGaloisGroup F →* AutGroup (SepClosedPoints F H F) :=
    (AutGroup.mulEquiv (SepClosedPoints F H F)).symm.toMonoidHom.comp
      (MulDistribMulAction.toMulAut (AbsoluteGaloisGroup F) (SepClosedPoints F H F))
  have hker_open : IsOpen (f.ker : Set (AbsoluteGaloisGroup F)) := by
    have hker : (f.ker : Set (AbsoluteGaloisGroup F)) =
        ⋂ g : SepClosedPoints F H F,
          (MulAction.stabilizer (AbsoluteGaloisGroup F) g : Set (AbsoluteGaloisGroup F)) := by
      ext σ
      simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, MulAction.mem_stabilizer_iff]
      refine ⟨fun h g ↦ ?_, fun h ↦ AutGroup.ext fun g ↦ by simpa [f] using h g⟩
      simpa [f] using congrArg (fun a ↦ AutGroup.mulEquiv (SepClosedPoints F H F) a g) h
    rw [hker]; exact isOpen_iInter_of_finite fun g ↦ SepClosedPoints.isOpen_stabilizer g
  ⟨f, f.continuous_of_isOpen_ker hker_open⟩

@[simp, grind =] theorem mulEquiv_galoisActionHom_apply
    (σ : AbsoluteGaloisGroup F) (g : SepClosedPoints F H F) :
    AutGroup.mulEquiv (SepClosedPoints F H F) (galoisActionHom F H σ) g = σ • g := by
  change AutGroup.mulEquiv _ ((AutGroup.mulEquiv _).symm
    (MulDistribMulAction.toMulAut (AbsoluteGaloisGroup F) (SepClosedPoints F H F) σ)) g = _; simp

/-- Canonical evaluation `F`-algebra homomorphism from `H` to
`twistedCoordinateRing F (SepClosedPoints F H F) (galoisActionHom F H)`. -/
noncomputable def toTwistedCoordinateRingAlgHom :
    H →ₐ[F] twistedCoordinateRing F (SepClosedPoints F H F) (galoisActionHom F H) where
  toFun x := twistedCoordinateRing.mk F (SepClosedPoints F H F) (galoisActionHom F H)
    (fun g ↦ g.toAlgHom x) fun σ g ↦ by
      rw [map_inv, MulAut.inv_def, show (AutGroup.mulEquiv _ (galoisActionHom F H σ)).symm g =
        σ⁻¹ • g from (AutGroup.mulEquiv _ (galoisActionHom F H σ)).injective (by simp)]
      rw [SepClosedPoints.toAlgHom_smul_apply]; exact σ.apply_symm_apply _
  map_one' := twistedCoordinateRing.ext fun _ ↦ by simp
  map_mul' _ _ := twistedCoordinateRing.ext fun _ ↦ by simp
  map_zero' := twistedCoordinateRing.ext fun _ ↦ by simp
  map_add' _ _ := twistedCoordinateRing.ext fun _ ↦ by simp
  commutes' _ := twistedCoordinateRing.ext fun _ ↦ by simp

/-- **Classification of smooth finite commutative Hopf algebras**: every smooth finite commutative
Hopf algebra `H/F` is canonically bialgebra-isomorphic to
`twistedCoordinateRing F (SepClosedPoints F H F) (galoisActionHom F H)`. -/
noncomputable def equivTwistedCoordinateRing :
    H ≃ₐc[F] twistedCoordinateRing F (SepClosedPoints F H F) (galoisActionHom F H) :=
  let Γ := SepClosedPoints F H F; let τ := galoisActionHom F H
  let φ := toTwistedCoordinateRingAlgHom F H
  have hinj : Function.Injective φ := fun x y h ↦
    Algebra.TensorProduct.includeRight_injective (R := F) (A := SeparableClosure F)
      (algebraMap F (SeparableClosure F)).injective <|
      (sepClosedBaseChangeEquiv F H F).injective <| funext fun g ↦ by
        rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeRight_apply,
          sepClosedBaseChangeEquiv_tmul, sepClosedBaseChangeEquiv_tmul, one_mul, one_mul]
        exact congrArg (twistedCoordinateRing.eval F Γ τ g) h
  have hfin : Module.finrank F H = Module.finrank F (twistedCoordinateRing F Γ τ) := by
    rw [finrank_twistedCoordinateRing, natCard_sepClosedPoints_eq_finrank]
  have hcounit : (Bialgebra.counitAlgHom F (twistedCoordinateRing F Γ τ)).comp φ =
      Bialgebra.counitAlgHom F H := by
    ext x; apply (algebraMap F (SeparableClosure F)).injective
    simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
      twistedCoordinateRing.algebraMap_counit]
    change (1 : Γ).toAlgHom x = _; simp
  have hcomul : (Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom F H) =
      (Bialgebra.comulAlgHom F (twistedCoordinateRing F Γ τ)).comp φ := by
    ext x; refine twistedCoordinateRing.tensor_eq_of_lift_eval_eq F Γ τ fun g₁ g₂ ↦ ?_
    simp only [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
      twistedCoordinateRing.lift_eval_comul]
    have hcomp : (Algebra.TensorProduct.lift (twistedCoordinateRing.eval F Γ τ g₁)
        (twistedCoordinateRing.eval F Γ τ g₂) (fun _ _ ↦ Commute.all _ _)).comp
        (Algebra.TensorProduct.map φ φ) =
        Algebra.TensorProduct.lift g₁.toAlgHom g₂.toAlgHom (fun _ _ ↦ Commute.all _ _) := by
      apply Algebra.TensorProduct.ext'; intro _ _; rfl
    rw [← AlgHom.comp_apply, hcomp, ← SepClosedPoints.toAlgHom_mul]; rfl
  BialgEquiv.ofBijective (BialgHom.ofAlgHom φ hcounit hcomul)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
      (f := φ.toLinearMap)).mp hinj⟩

@[simp, grind =] theorem eval_equivTwistedCoordinateRing (x : H) (g : SepClosedPoints F H F) :
    twistedCoordinateRing.eval F (SepClosedPoints F H F) (galoisActionHom F H) g
      (equivTwistedCoordinateRing F H x) = g.toAlgHom x := by
  change twistedCoordinateRing.eval F (SepClosedPoints F H F) (galoisActionHom F H) g
    (toTwistedCoordinateRingAlgHom F H x) = _; rfl

end Classification

end HopfAlgebra

namespace AlgebraicGeometry.HopfTorsorClass

section CongrBialgEquiv

universe u

variable {F H₁ H₂ K L : Type u} [Field F]
  [CommRing H₁] [HopfAlgebra F H₁] [IsSmoothFinite F H₁]
  [CommRing H₂] [HopfAlgebra F H₂] [IsSmoothFinite F H₂]
  [Field K] [Algebra F K] [Field L] [Algebra F L]

/-- A bialgebra isomorphism `e : H₁ ≃ₐc[F] H₂` induces a pointed bijection
`HopfTorsorClass F H₁ K ≃ HopfTorsorClass F H₂ K`. -/
noncomputable def congrBialgEquiv (e : H₁ ≃ₐc[F] H₂) :
    PaperLib.AlgebraicGeometry.HopfTorsorClass F H₁ K ≃
      PaperLib.AlgebraicGeometry.HopfTorsorClass F H₂ K where
  toFun := pushforward (e.symm : H₂ →ₐc[F] H₁)
  invFun := pushforward (e : H₁ →ₐc[F] H₂)
  left_inv α := by rw [← pushforward_comp, e.symm_comp, pushforward_id]
  right_inv α := by rw [← pushforward_comp, e.comp_symm, pushforward_id]

@[simp, grind =] theorem congrBialgEquiv_apply (e : H₁ ≃ₐc[F] H₂)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₁ K) :
    congrBialgEquiv e α = pushforward (e.symm : H₂ →ₐc[F] H₁) α := by rfl
@[simp, grind =] theorem congrBialgEquiv_symm_apply (e : H₁ ≃ₐc[F] H₂)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₂ K) :
    (congrBialgEquiv e).symm α = pushforward (e : H₁ →ₐc[F] H₂) α := by rfl
theorem congrBialgEquiv_one (e : H₁ ≃ₐc[F] H₂) :
    congrBialgEquiv e (1 : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₁ K) = 1 :=
  pushforward_one _
theorem congrBialgEquiv_symm_one (e : H₁ ≃ₐc[F] H₂) :
    (congrBialgEquiv e).symm (1 : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₂ K) = 1 :=
  pushforward_one _
theorem congrBialgEquiv_baseChange (e : H₁ ≃ₐc[F] H₂) (σ : K →ₐ[F] L)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₁ K) :
    (congrBialgEquiv e α).baseChange σ = congrBialgEquiv e (α.baseChange σ) :=
  pushforward_baseChange _ σ α

/-- Pointed bijection `congrBialgEquiv` preserves `DescendsTo` for every intermediate field `K₀`. -/
theorem descendsTo_congrBialgEquiv_iff (e : H₁ ≃ₐc[F] H₂)
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F H₁ K) (K₀ : IntermediateField F K) :
    (congrBialgEquiv e α).DescendsTo K₀ ↔ α.DescendsTo K₀ := by
  rw [PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff,
    PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff]
  refine ⟨fun ⟨β₀, hβ₀⟩ ↦ ⟨(congrBialgEquiv e).symm β₀, ?_⟩,
    fun ⟨α₀, hα₀⟩ ↦ ⟨congrBialgEquiv e α₀, by rw [congrBialgEquiv_baseChange, hα₀]⟩⟩
  rw [congrBialgEquiv_symm_apply, pushforward_baseChange, hβ₀]
  exact (congrBialgEquiv e).symm_apply_apply α

end CongrBialgEquiv

end AlgebraicGeometry.HopfTorsorClass

/-! ### 4. Non-vacuity witnesses -/

namespace HopfAlgebra

section Witnesses

/-- Inversion automorphism `g ↦ g⁻¹` of the abelian group `Multiplicative (ZMod 3)`. -/
def invAutZModThree : AutGroup (Multiplicative (ZMod 3)) :=
  AutGroup.ofMulAut
    { toFun := Inv.inv, invFun := Inv.inv, left_inv := inv_inv, right_inv := inv_inv
      map_mul' := fun _ _ ↦ by rw [mul_inv_rev, mul_comm] }

private noncomputable def realComplexGalEquiv : Gal(ℂ/ℝ) ≃* Multiplicative (ZMod 2) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (mulEquivOfPrimeCardEq (p := 2) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    ((IsGalois.card_aut_eq_finrank ℝ ℂ).trans Complex.finrank_real_complex)).symm

/-- Nontrivial quadratic twist cocycle
`AbsoluteGaloisGroup ℝ →ₜ* AutGroup (Multiplicative (ZMod 3))` sending complex conjugation to
inversion `g ↦ g⁻¹`. -/
noncomputable def realInvTwist :
    AbsoluteGaloisGroup ℝ →ₜ* AutGroup (Multiplicative (ZMod 3)) :=
  let signToAut : Multiplicative (ZMod 2) →* AutGroup (Multiplicative (ZMod 3)) :=
    { toFun x := if x = 1 then 1 else invAutZModThree
      map_one' := by simp
      map_mul' x y := by
        have hsq : invAutZModThree * invAutZModThree = 1 := AutGroup.ext fun g ↦ inv_inv g
        have hcases (z : Multiplicative (ZMod 2)) :
            z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
          obtain ⟨a, rfl⟩ : ∃ a : ZMod 2, Multiplicative.ofAdd a = z := ⟨z.toAdd, rfl⟩
          fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
        · simp
        · simp
        · simp
        · have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
          have hmul :
              Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
            decide
          simp [hne, hmul, hsq] }
  let j : ℂ →ₐ[ℝ] SeparableClosure ℝ := IsSepClosed.lift
  let f : AbsoluteGaloisGroup ℝ →* AutGroup (Multiplicative (ZMod 3)) :=
    (signToAut.comp realComplexGalEquiv.toMonoidHom).comp j.restrictNormalHom
  have hker_open : IsOpen (f.ker : Set (AbsoluteGaloisGroup ℝ)) :=
    Subgroup.isOpen_mono (fun σ hσ ↦ by
      rw [← j.ker_restrictNormalHom] at hσ
      simp only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, show j.restrictNormalHom σ = 1 from hσ,
        map_one]) <|
      (InfiniteGalois.isOpen_iff_finite j.fieldRange).mpr
        (LinearEquiv.finiteDimensional j.equivFieldRange.toLinearEquiv)
  ⟨f, f.continuous_of_isOpen_ker hker_open⟩

/-- `realInvTwist` is a nontrivial continuous $1$-cocycle. -/
theorem realInvTwist_ne_one : realInvTwist ≠ 1 := by
  let j : ℂ →ₐ[ℝ] SeparableClosure ℝ := IsSepClosed.lift
  obtain ⟨σ, hσ⟩ := j.restrictNormalHom_surjective Complex.conjAe
  intro h1
  have hconj_ne : Complex.conjAe ≠ 1 := fun hc ↦ by
    have hI := congrArg Complex.im (AlgEquiv.congr_fun hc Complex.I); norm_num at hI
  have he_ne : realComplexGalEquiv Complex.conjAe ≠ 1 := fun hc ↦
    hconj_ne (realComplexGalEquiv.injective (hc.trans (map_one realComplexGalEquiv).symm))
  have hval := congrArg (fun ψ : AbsoluteGaloisGroup ℝ →ₜ* _ ↦
    AutGroup.mulEquiv _ (ψ σ) (Multiplicative.ofAdd (1 : ZMod 3))) h1
  change AutGroup.mulEquiv _
      (if realComplexGalEquiv (j.restrictNormalHom σ) = 1 then 1 else invAutZModThree)
      (Multiplicative.ofAdd (1 : ZMod 3)) = Multiplicative.ofAdd (1 : ZMod 3) at hval
  simp only [hσ, he_ne, ite_false] at hval
  exact (by decide : (Multiplicative.ofAdd (1 : ZMod 3))⁻¹ ≠ Multiplicative.ofAdd (1 : ZMod 3)) hval

/-- The quadratic twist `twistedCoordinateRing ℝ (Multiplicative (ZMod 3)) realInvTwist` has
dimension $3$ over `ℝ`. -/
theorem finrank_twistedCoordinateRing_realInvTwist :
    Module.finrank ℝ (twistedCoordinateRing ℝ (Multiplicative (ZMod 3)) realInvTwist) = 3 := by
  rw [finrank_twistedCoordinateRing, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Positive non-constant witness: `twistedCoordinateRing ℝ (Multiplicative (ZMod 3)) realInvTwist`
is smooth finite over `ℝ` and is not bialgebra-isomorphic to the constant group
`ConstantGroup.coordinateRing ℝ (Multiplicative (ZMod 3))`. -/
theorem isEmpty_bialgEquiv_realInvTwist_constant :
    IsEmpty (twistedCoordinateRing ℝ (Multiplicative (ZMod 3)) realInvTwist ≃ₐc[ℝ]
      ConstantGroup.coordinateRing ℝ (Multiplicative (ZMod 3))) := by
  refine ⟨fun e ↦ realInvTwist_ne_one ?_⟩
  ext σ g
  let p := (sepClosedPointsTwistedEquivSelf ℝ (Multiplicative (ZMod 3)) realInvTwist).symm
    ((TwistedGroup.mulEquiv _ _).symm g)
  have hfix : σ • p = p := by
    have hq : sepClosedPointsMapDomain (K := ℝ) e.toBialgHom
        (sepClosedPointsMapDomain (K := ℝ) e.symm.toBialgHom p) = p :=
      SepClosedPoints.ext fun x ↦ by simp [BialgEquiv.toBialgHom_eq_coe]
    rw [← hq, ← sepClosedPointsMapDomain_smul, smul_sepClosedPoints_coordinateRing]
  have hact := congrArg (fun r ↦ TwistedGroup.mulEquiv _ _
    (sepClosedPointsTwistedEquivSelf ℝ (Multiplicative (ZMod 3)) realInvTwist r)) hfix
  rw [sepClosedPointsTwistedEquivSelf_smul, TwistedGroup.mulEquiv_smul] at hact
  simpa [p] using hact

end Witnesses

end HopfAlgebra
