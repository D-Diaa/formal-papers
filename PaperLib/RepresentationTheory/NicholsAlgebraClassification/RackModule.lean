module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.YetterDrinfeld
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Rack 2-Cocycles, Rack Braided Vector Spaces, Collapse, and Induced Yetter–Drinfeld Modules

Under standard Lean axioms, infrastructure for operator-valued and scalar rack 2-cocycles,
rack-module braided vector
spaces `RackModuleBraidedSpace` / `RackBraidedSpace`, rack collapse `CollapsesRack`, induced group
Yetter–Drinfeld modules `InducedYDModule` $M_G(g, \rho)$, canonical embeddings `inducedEmbed`,
centralizer cocycle cohomology, and odd-order real conjugacy-class obstructions.

## Main declarations

- `IsOpRackCocycle`, `IsScalarRackCocycle`, `IsCohomologousOpRackCocycle`,
  `RackModuleBraidedSpace`, `RackBraidedSpace`, `CollapsesRack`, `collapsesRack_of_infinite`,
  `not_collapsesRack_conjClass_one`, `InducedYDModule`, `inducedEmbed`,
  `inducedEmbed_bijective_of_isSimpleYDModule`, `IsCohomologousToCentralizerCocycle`,
  `not_finite_inducedYDModule_of_subgroup`, `finite_inducedYDModule_of_mulEquiv_iff`,
  `not_finite_inducedYDModule_of_odd_orderOf_real`,
  `not_isCohomologousToCentralizerCocycle_neg_of_odd_orderOf`.
-/

@[expose] public section

open scoped Quandles TensorProduct

namespace NicholsAlgebra

/-! ### 1. Operator-Valued Rack 2-Cocycles, Rack Braided Spaces, and Rack Collapse -/

section RackCocycles
variable (K : Type*) {X W : Type*} [CommSemiring K] [AddCommMonoid W] [Module K W]

/-- Multiplication by a unit `u : Kˣ` as a `K`-linear automorphism of `K`. -/
def unitToLinearEquiv (u : Kˣ) : K ≃ₗ[K] K where
  toFun r := (u : K) * r; invFun r := ((u⁻¹ : Kˣ) : K) * r
  left_inv r := by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv r := by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' _ _ := mul_add _ _ _; map_smul' _ _ := by simp [mul_left_comm]

@[simp, grind =] lemma unitToLinearEquiv_apply (u : Kˣ) (r : K) :
    unitToLinearEquiv K u r = (u : K) * r := rfl

@[simp, grind =] lemma unitToLinearEquiv_symm_apply (u : Kˣ) (r : K) :
    (unitToLinearEquiv K u).symm r = ((u⁻¹ : Kˣ) : K) * r := rfl

/-- An operator-valued rack 2-cocycle `q : X → X → (W ≃ₗ[K] W)` on a shelf `X`. -/
def IsOpRackCocycle [Shelf X] (q : X → X → (W ≃ₗ[K] W)) : Prop :=
  ∀ x y z : X, (q x (y ◃ z)).toLinearMap ∘ₗ (q y z).toLinearMap =
    (q (x ◃ y) (x ◃ z)).toLinearMap ∘ₗ (q x z).toLinearMap

lemma isOpRackCocycle_def [Shelf X] (q : X → X → (W ≃ₗ[K] W)) : IsOpRackCocycle K q =
    (∀ x y z : X, (q x (y ◃ z)).toLinearMap ∘ₗ (q y z).toLinearMap =
      (q (x ◃ y) (x ◃ z)).toLinearMap ∘ₗ (q x z).toLinearMap) := rfl

@[simp, grind =] lemma isOpRackCocycle_iff [Shelf X] (q : X → X → (W ≃ₗ[K] W)) :
    IsOpRackCocycle K q ↔ ∀ x y z : X, (q x (y ◃ z)).toLinearMap ∘ₗ (q y z).toLinearMap =
      (q (x ◃ y) (x ◃ z)).toLinearMap ∘ₗ (q x z).toLinearMap := Iff.rfl

lemma isOpRackCocycle_iff_apply [Shelf X] (q : X → X → (W ≃ₗ[K] W)) : IsOpRackCocycle K q ↔
    ∀ (x y z : X) (w : W), q x (y ◃ z) (q y z w) = q (x ◃ y) (x ◃ z) (q x z w) :=
  ⟨fun h x y z w ↦ LinearMap.congr_fun (h x y z) w, fun h x y z ↦ LinearMap.ext fun w ↦ h x y z w⟩

/-- A scalar-valued rack 2-cocycle `q : X → X → Kˣ` on a shelf `X`. -/
def IsScalarRackCocycle [Shelf X] (q : X → X → Kˣ) : Prop :=
  ∀ x y z : X, q x (y ◃ z) * q y z = q (x ◃ y) (x ◃ z) * q x z

lemma isScalarRackCocycle_def [Shelf X] (q : X → X → Kˣ) : IsScalarRackCocycle K q =
    (∀ x y z : X, q x (y ◃ z) * q y z = q (x ◃ y) (x ◃ z) * q x z) := rfl

@[simp, grind =] lemma isScalarRackCocycle_iff [Shelf X] (q : X → X → Kˣ) :
    IsScalarRackCocycle K q ↔ ∀ x y z : X, q x (y ◃ z) * q y z = q (x ◃ y) (x ◃ z) * q x z :=
  Iff.rfl

/-- Convert a scalar rack 2-cocycle `X → X → Kˣ` to an operator-valued one on `K`. -/
def scalarToOpCocycle (q : X → X → Kˣ) : X → X → (K ≃ₗ[K] K) :=
  fun x y ↦ unitToLinearEquiv K (q x y)

@[simp, grind =] lemma scalarToOpCocycle_apply (q : X → X → Kˣ) (x y : X) (r : K) :
    scalarToOpCocycle K q x y r = (q x y : K) * r := rfl

/-- Every scalar rack 2-cocycle defines an operator-valued rack 2-cocycle on `K`. -/
theorem isOpRackCocycle_scalarToOpCocycle [Shelf X] {q : X → X → Kˣ}
    (hq : IsScalarRackCocycle K q) : IsOpRackCocycle K (scalarToOpCocycle K q) :=
  (isOpRackCocycle_iff_apply K _).mpr fun x y z r ↦ by
    simp only [scalarToOpCocycle_apply, ← mul_assoc, ← Units.val_mul, hq x y z]

/-- Any constant unit defines a scalar rack 2-cocycle. -/
theorem isScalarRackCocycle_const [Shelf X] (c : Kˣ) :
    IsScalarRackCocycle K (fun _ _ : X ↦ c) := fun _ _ _ ↦ rfl

/-- Any constant linear automorphism defines an operator-valued rack 2-cocycle. -/
theorem isOpRackCocycle_const [Shelf X] (e : W ≃ₗ[K] W) :
    IsOpRackCocycle K (fun _ _ : X ↦ e) := fun _ _ _ ↦ rfl

/-- `Fact` instance recording that every constant automorphism defines an operator-valued rack
2-cocycle. -/
instance instFactIsOpRackCocycleConst [Shelf X] (e : W ≃ₗ[K] W) :
    Fact (IsOpRackCocycle K (fun _ _ : X ↦ e)) := ⟨isOpRackCocycle_const K e⟩

/-- `Fact` instance recording that every constant unit defines a scalar rack 2-cocycle. -/
instance instFactIsScalarRackCocycleConst [Shelf X] (c : Kˣ) :
    Fact (IsScalarRackCocycle K (fun _ _ : X ↦ c)) := ⟨isScalarRackCocycle_const K c⟩

/-- `Fact` instance lifting a scalar rack 2-cocycle `q` to an operator-valued rack 2-cocycle on
`K`. -/
instance instFactIsOpRackCocycleScalar [Shelf X] (q : X → X → Kˣ)
    [Fact (IsScalarRackCocycle K q)] : Fact (IsOpRackCocycle K (scalarToOpCocycle K q)) :=
  ⟨isOpRackCocycle_scalarToOpCocycle K Fact.out⟩

/-- Gauge (cohomological) equivalence between operator-valued rack 2-cocycles `q` and `q'`. -/
def IsCohomologousOpRackCocycle [Shelf X] (q q' : X → X → (W ≃ₗ[K] W)) : Prop :=
  ∃ φ : X → (W ≃ₗ[K] W), ∀ x y : X, q' x y = (φ y).symm.trans ((q x y).trans (φ (x ◃ y)))

lemma isCohomologousOpRackCocycle_def [Shelf X] (q q' : X → X → (W ≃ₗ[K] W)) :
    IsCohomologousOpRackCocycle K q q' = (∃ φ : X → (W ≃ₗ[K] W), ∀ x y : X,
      q' x y = (φ y).symm.trans ((q x y).trans (φ (x ◃ y)))) := rfl

@[simp, grind =] lemma isCohomologousOpRackCocycle_iff [Shelf X] (q q' : X → X → (W ≃ₗ[K] W)) :
    IsCohomologousOpRackCocycle K q q' ↔ ∃ φ : X → (W ≃ₗ[K] W), ∀ x y : X,
      q' x y = (φ y).symm.trans ((q x y).trans (φ (x ◃ y))) := Iff.rfl
end RackCocycles

/-- The rack-module braided vector space $KX \otimes_K W$ determined by a rack 2-cocycle `q`. -/
@[ext] structure RackModuleBraidedSpace (K X W : Type*) [CommSemiring K] [Rack X]
    [AddCommMonoid W] [Module K W] (q : X → X → (W ≃ₗ[K] W)) where
  /-- Underlying finitely supported `W`-valued function on `X`. -/
  toFinsupp : X →₀ W

/-- Specialization of `RackModuleBraidedSpace` to scalar rack 2-cocycles `q : X → X → Kˣ`. -/
abbrev RackBraidedSpace (K X : Type*) [CommSemiring K] [Rack X] (q : X → X → Kˣ) : Type _ :=
  RackModuleBraidedSpace K X K (scalarToOpCocycle K q)

namespace RackModuleBraidedSpace
section BasicAPI
variable {K X W : Type*} [CommSemiring K] [Rack X] [AddCommMonoid W] [Module K W]
variable {q : X → X → (W ≃ₗ[K] W)}

/-- `AddCommMonoid` instance on `RackModuleBraidedSpace K X W q`. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (RackModuleBraidedSpace K X W q) where
  add a b := ⟨a.toFinsupp + b.toFinsupp⟩; zero := ⟨0⟩
  add_assoc _ _ _ := RackModuleBraidedSpace.ext (add_assoc _ _ _)
  zero_add _ := RackModuleBraidedSpace.ext (zero_add _)
  add_zero _ := RackModuleBraidedSpace.ext (add_zero _)
  add_comm _ _ := RackModuleBraidedSpace.ext (add_comm _ _)
  nsmul n a := ⟨n • a.toFinsupp⟩; nsmul_zero _ := RackModuleBraidedSpace.ext (zero_nsmul _)
  nsmul_succ _ _ := RackModuleBraidedSpace.ext (succ_nsmul _ _)

/-- `Module K` instance on `RackModuleBraidedSpace K X W q`. -/
noncomputable instance instModule : Module K (RackModuleBraidedSpace K X W q) where
  smul r a := ⟨r • a.toFinsupp⟩; one_smul _ := RackModuleBraidedSpace.ext (one_smul _ _)
  mul_smul _ _ _ := RackModuleBraidedSpace.ext (mul_smul _ _ _)
  smul_zero _ := RackModuleBraidedSpace.ext (smul_zero _)
  smul_add _ _ _ := RackModuleBraidedSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := RackModuleBraidedSpace.ext (add_smul _ _ _)
  zero_smul _ := RackModuleBraidedSpace.ext (zero_smul _ _)

@[simp, grind =] lemma toFinsupp_zero : (0 : RackModuleBraidedSpace K X W q).toFinsupp = 0 := rfl

@[simp, grind =] lemma toFinsupp_add (a b : RackModuleBraidedSpace K X W q) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl

@[simp, grind =] lemma toFinsupp_smul (r : K) (a : RackModuleBraidedSpace K X W q) :
    (r • a).toFinsupp = r • a.toFinsupp := rfl

variable (q) in
/-- Canonical `K`-linear equivalence `RackModuleBraidedSpace K X W q ≃ₗ[K] (X →₀ W)`. -/
def equivFinsupp : RackModuleBraidedSpace K X W q ≃ₗ[K] (X →₀ W) where
  toFun := toFinsupp; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] lemma equivFinsupp_apply (a : RackModuleBraidedSpace K X W q) :
    equivFinsupp q a = a.toFinsupp := rfl

@[simp, grind =] lemma equivFinsupp_symm_apply (f : X →₀ W) : (equivFinsupp q).symm f = ⟨f⟩ := rfl

variable (q) in
/-- Generator `single q x w` corresponding to `x ⊗ w` in `RackModuleBraidedSpace K X W q`. -/
noncomputable def single (x : X) (w : W) : RackModuleBraidedSpace K X W q := ⟨Finsupp.single x w⟩

@[simp, grind =] lemma toFinsupp_single (x : X) (w : W) :
    (single q x w).toFinsupp = Finsupp.single x w := rfl

variable (q) in
/-- Linear embedding `w ↦ single q x w` at a rack element `x : X`. -/
noncomputable def lsingle (x : X) : W →ₗ[K] RackModuleBraidedSpace K X W q :=
  (equivFinsupp q).symm.toLinearMap ∘ₗ Finsupp.lsingle x

@[simp, grind =] lemma lsingle_apply (x : X) (w : W) : lsingle q x w = single q x w := rfl

lemma lsingle_injective (x : X) : Function.Injective (lsingle q x) := fun _ _ h ↦
  Finsupp.single_injective x (congrArg toFinsupp h)

/-- Extensionality for linear maps out of `RackModuleBraidedSpace K X W q`. -/
lemma linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M]
    {f₁ f₂ : RackModuleBraidedSpace K X W q →ₗ[K] M}
    (h : ∀ (x : X) (w : W), f₁ (single q x w) = f₂ (single q x w)) : f₁ = f₂ :=
  LinearMap.ext fun a ↦ by
    simpa using LinearMap.congr_fun
      (Finsupp.lhom_ext' fun x ↦ LinearMap.ext fun w ↦ h x w :
        f₁.comp (equivFinsupp q).symm.toLinearMap = f₂.comp (equivFinsupp q).symm.toLinearMap)
      a.toFinsupp

/-- Extensionality for linear maps out of `V ⊗ V` for `V = RackModuleBraidedSpace K X W q`. -/
lemma tensor2_ext {M : Type*} [AddCommMonoid M] [Module K M]
    {f₁ f₂ : (RackModuleBraidedSpace K X W q ⊗[K] RackModuleBraidedSpace K X W q) →ₗ[K] M}
    (h : ∀ (x y : X) (u v : W), f₁ (single q x u ⊗ₜ[K] single q y v) =
      f₂ (single q x u ⊗ₜ[K] single q y v)) : f₁ = f₂ :=
  TensorProduct.ext (linearMap_ext fun x u ↦ linearMap_ext fun y v ↦ h x y u v)

/-- `RackModuleBraidedSpace K X W q` is nontrivial whenever `X` is nonempty and `W` is
nontrivial. -/
instance instNontrivial [Nonempty X] [Nontrivial W] :
    Nontrivial (RackModuleBraidedSpace K X W q) := by
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨u, v, huv⟩ := exists_pair_ne W
  exact ⟨⟨single q x u, single q x v, fun h ↦ huv (lsingle_injective x h)⟩⟩

/-- `RackModuleBraidedSpace K X W q` is a finite `K`-module whenever `X` is finite and `W` is
`Module.Finite K W`. -/
instance instModuleFinite [Finite X] [Module.Finite K W] :
    Module.Finite K (RackModuleBraidedSpace K X W q) := Module.Finite.equiv (equivFinsupp q).symm

/-- `RackModuleBraidedSpace K X W q` is a subsingleton whenever `X` is empty. -/
instance instSubsingletonOfIsEmpty [IsEmpty X] : Subsingleton (RackModuleBraidedSpace K X W q) :=
  (equivFinsupp q).toEquiv.subsingleton

/-- Bilinear lift on `V ⊗ V` for `V = RackModuleBraidedSpace K X W q` from generators. -/
noncomputable def liftTensor2
    (F : X → X → W →ₗ[K] (W →ₗ[K] RackModuleBraidedSpace K X W q ⊗[K]
      RackModuleBraidedSpace K X W q)) :
    (RackModuleBraidedSpace K X W q ⊗[K] RackModuleBraidedSpace K X W q) →ₗ[K]
      (RackModuleBraidedSpace K X W q ⊗[K] RackModuleBraidedSpace K X W q) :=
  TensorProduct.lift ((Finsupp.lsum K fun x : X ↦
    LinearMap.mk₂ K (fun u b ↦ ((Finsupp.lsum K fun y : X ↦ F x y u).comp
        (equivFinsupp q).toLinearMap) b)
      (fun _ _ _ ↦ by simp only [LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum, map_add,
        LinearMap.add_apply, Finset.sum_add_distrib])
      (fun _ _ _ ↦ by simp only [LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum, map_smul,
        LinearMap.smul_apply, Finset.smul_sum])
      (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)).comp (equivFinsupp q).toLinearMap)

@[simp] lemma liftTensor2_single_tmul
    (F : X → X → W →ₗ[K] (W →ₗ[K] RackModuleBraidedSpace K X W q ⊗[K]
      RackModuleBraidedSpace K X W q)) (x y : X) (u v : W) :
    liftTensor2 (q := q) F (single q x u ⊗ₜ[K] single q y v) = F x y u v := by
  simp [-Finsupp.coe_lsum, liftTensor2, Finsupp.lsum_single]

variable (q) in
/-- Underlying braiding linear automorphism on `V ⊗ V` for `V = RackModuleBraidedSpace K X W q`. -/
noncomputable def braidEquiv :
    (RackModuleBraidedSpace K X W q ⊗[K] RackModuleBraidedSpace K X W q) ≃ₗ[K]
      (RackModuleBraidedSpace K X W q ⊗[K] RackModuleBraidedSpace K X W q) :=
  LinearEquiv.ofLinearMap
    (liftTensor2 fun x y ↦
      LinearMap.mk₂ K (fun u v ↦ lsingle q (x ◃ y) (q x y v) ⊗ₜ[K] lsingle q x u)
        (fun _ _ _ ↦ by rw [map_add, TensorProduct.tmul_add])
        (fun _ _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul])
        (fun _ _ _ ↦ by rw [map_add, map_add, TensorProduct.add_tmul])
        (fun _ _ _ ↦ by rw [map_smul, map_smul, TensorProduct.smul_tmul']))
    (liftTensor2 fun z x ↦
      LinearMap.mk₂ K (fun v u ↦ lsingle q x u ⊗ₜ[K] lsingle q (x ◃⁻¹ z) ((q x (x ◃⁻¹ z)).symm v))
        (fun _ _ _ ↦ by rw [map_add, map_add, TensorProduct.tmul_add])
        (fun _ _ _ ↦ by rw [map_smul, map_smul, TensorProduct.tmul_smul])
        (fun _ _ _ ↦ by rw [map_add, TensorProduct.add_tmul])
        (fun _ _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul']))
    (tensor2_ext fun _ _ _ _ ↦ by simp [Rack.act_invAct_eq])
    (tensor2_ext fun _ _ _ _ ↦ by simp [Rack.invAct_act_eq])

@[simp] lemma braidEquiv_single_tmul (x y : X) (u v : W) :
    braidEquiv q (single q x u ⊗ₜ[K] single q y v) =
      single q (x ◃ y) (q x y v) ⊗ₜ[K] single q x u := liftTensor2_single_tmul _ x y u v

/-- Canonical `BraidedVectorSpace` instance on `RackModuleBraidedSpace K X W q`. -/
noncomputable instance instBraidedVectorSpace [Fact (IsOpRackCocycle K q)] :
    BraidedVectorSpace K (RackModuleBraidedSpace K X W q) where
  braid := braidEquiv q
  braid_eq := by
    have hq : IsOpRackCocycle K q := Fact.out
    refine TensorProduct.ext (linearMap_ext fun x u ↦ tensor2_ext fun y z v w ↦ ?_)
    change ybLeft (braidEquiv q) (ybRight (braidEquiv q) (ybLeft (braidEquiv q)
        (single q x u ⊗ₜ[K] (single q y v ⊗ₜ[K] single q z w)))) =
      ybRight (braidEquiv q) (ybLeft (braidEquiv q) (ybRight (braidEquiv q)
        (single q x u ⊗ₜ[K] (single q y v ⊗ₜ[K] single q z w))))
    simp only [ybLeft_tmul, ybRight_tmul, LinearEquiv.coe_coe, braidEquiv_single_tmul,
      TensorProduct.assoc_tmul]
    rw [← Shelf.self_distrib, (isOpRackCocycle_iff_apply K q).mp hq x y z w]

@[simp, grind =] lemma braid_single_tmul [Fact (IsOpRackCocycle K q)] (x y : X) (u v : W) :
    BraidedVectorSpace.braid (single q x u ⊗ₜ[K] single q y v) =
      single q (x ◃ y) (q x y v) ⊗ₜ[K] single q x u := braidEquiv_single_tmul x y u v
end BasicAPI

/-- `AddCommGroup` instance on `RackModuleBraidedSpace K X W q`, extending `instAddCommMonoid`
definitionally to prevent typeclass diamonds. -/
noncomputable instance instAddCommGroup {K X W : Type*} [CommSemiring K] [Rack X]
    [AddCommGroup W] [Module K W] {q : X → X → (W ≃ₗ[K] W)} :
    AddCommGroup (RackModuleBraidedSpace K X W q) where
  toAddCommMonoid := instAddCommMonoid
  neg a := ⟨-a.toFinsupp⟩; sub a b := ⟨a.toFinsupp - b.toFinsupp⟩
  sub_eq_add_neg _ _ := RackModuleBraidedSpace.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := RackModuleBraidedSpace.ext (neg_add_cancel _)
  zsmul n a := ⟨n • a.toFinsupp⟩; zsmul_zero' _ := RackModuleBraidedSpace.ext (zero_zsmul _)
  zsmul_succ' n a := RackModuleBraidedSpace.ext (by
    change (n.succ : ℤ) • a.toFinsupp = (n : ℤ) • a.toFinsupp + a.toFinsupp
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := RackModuleBraidedSpace.ext (by
    change (Int.negSucc n) • a.toFinsupp = -(((n : ℤ) + 1) • a.toFinsupp)
    rw [negSucc_zsmul]; norm_cast)

section Functoriality
variable {K X Y W W' : Type*} [CommSemiring K] [Rack X] [Rack Y]
variable [AddCommMonoid W] [Module K W] [AddCommMonoid W'] [Module K W']

/-- General gauge-twisted shelf morphism `single q x w ↦ single q' (f x) (φ x w)`. -/
noncomputable def mapShelfGauge (f : X →◃ Y) (φ : X → (W →ₗ[K] W'))
    (q : X → X → (W ≃ₗ[K] W)) (q' : Y → Y → (W' ≃ₗ[K] W')) :
    RackModuleBraidedSpace K X W q →ₗ[K] RackModuleBraidedSpace K Y W' q' :=
  (Finsupp.lsum K fun x : X ↦ lsingle q' (f x) ∘ₗ φ x).comp (equivFinsupp q).toLinearMap

@[simp, grind =] lemma mapShelfGauge_single (f : X →◃ Y) (φ : X → (W →ₗ[K] W'))
    (q : X → X → (W ≃ₗ[K] W)) (q' : Y → Y → (W' ≃ₗ[K] W')) (x : X) (w : W) :
    mapShelfGauge f φ q q' (single q x w) = single q' (f x) (φ x w) := by
  simp [-Finsupp.coe_lsum, mapShelfGauge, Finsupp.lsum_single]

/-- `mapShelfGauge f φ q q'` is braided under the cocycle intertwining identity. -/
theorem isBraidedLinearMap_mapShelfGauge (f : X →◃ Y) (φ : X → (W →ₗ[K] W'))
    {q : X → X → (W ≃ₗ[K] W)} {q' : Y → Y → (W' ≃ₗ[K] W')}
    [Fact (IsOpRackCocycle K q)] [Fact (IsOpRackCocycle K q')]
    (hinter : ∀ (x y : X) (w : W), q' (f x) (f y) (φ y w) = φ (x ◃ y) (q x y w)) :
    IsBraidedLinearMap K (mapShelfGauge f φ q q') := by
  rw [isBraidedLinearMap_iff]; exact tensor2_ext fun x y _ v ↦ by simp [f.map_act, hinter x y v]

/-- `mapShelfGauge f φ q q'` is injective whenever `f` and every `φ x` are injective. -/
theorem mapShelfGauge_injective {f : X →◃ Y} (hf : Function.Injective f)
    {φ : X → (W →ₗ[K] W')} (hφ : ∀ x, Function.Injective (φ x))
    (q : X → X → (W ≃ₗ[K] W)) (q' : Y → Y → (W' ≃ₗ[K] W')) :
    Function.Injective (mapShelfGauge f φ q q') := fun a b hab ↦ by
  have hcoeff : ∀ (m : RackModuleBraidedSpace K X W q) (x : X),
      (mapShelfGauge f φ q q' m).toFinsupp (f x) = φ x (m.toFinsupp x) := fun m x ↦
    LinearMap.congr_fun (linearMap_ext fun y w ↦ by
      classical
      simp only [LinearMap.comp_apply, mapShelfGauge_single, LinearEquiv.coe_coe,
        equivFinsupp_apply, toFinsupp_single, Finsupp.lapply_apply, Finsupp.single_apply]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hfy : f y ≠ f x := fun h ↦ hyx (hf h); simp [hyx, hfy] :
      (Finsupp.lapply (f x) ∘ₗ (equivFinsupp q').toLinearMap) ∘ₗ mapShelfGauge f φ q q' =
        φ x ∘ₗ (Finsupp.lapply x ∘ₗ (equivFinsupp q).toLinearMap)) m
  exact RackModuleBraidedSpace.ext <| Finsupp.ext fun x ↦
    hφ x (by rw [← hcoeff a x, ← hcoeff b x, hab])

/-- Gauge-twisted rack isomorphism from a bijective shelf map `f` and fiber equivalences `φ`. -/
noncomputable def mapShelfGaugeEquiv (f : X →◃ Y) (finv : Y → X)
    (hfinv : ∀ x, finv (f x) = x) (hffinv : ∀ y, f (finv y) = y) (φ : X → (W ≃ₗ[K] W'))
    (q : X → X → (W ≃ₗ[K] W)) (q' : Y → Y → (W' ≃ₗ[K] W')) :
    RackModuleBraidedSpace K X W q ≃ₗ[K] RackModuleBraidedSpace K Y W' q' :=
  LinearEquiv.ofLinearMap (mapShelfGauge f (fun x ↦ (φ x).toLinearMap) q q')
    ((Finsupp.lsum K fun y : Y ↦ lsingle q (finv y) ∘ₗ (φ (finv y)).symm.toLinearMap).comp
      (equivFinsupp q').toLinearMap)
    (linearMap_ext fun y _ ↦ by simp [-Finsupp.coe_lsum, Finsupp.lsum_single, hffinv y])
    (linearMap_ext fun x _ ↦ by simp [-Finsupp.coe_lsum, Finsupp.lsum_single, hfinv x])

@[simp, grind =] lemma mapShelfGaugeEquiv_single (f : X →◃ Y) (finv : Y → X)
    (hfinv : ∀ x, finv (f x) = x) (hffinv : ∀ y, f (finv y) = y) (φ : X → (W ≃ₗ[K] W'))
    (q : X → X → (W ≃ₗ[K] W)) (q' : Y → Y → (W' ≃ₗ[K] W')) (x : X) (w : W) :
    mapShelfGaugeEquiv f finv hfinv hffinv φ q q' (single q x w) = single q' (f x) (φ x w) := by
  simp [mapShelfGaugeEquiv]

/-- Gauge equivalence induces a linear equivalence between `RackModuleBraidedSpace`s. -/
noncomputable def gaugeEquiv {q q' : X → X → (W ≃ₗ[K] W)} (φ : X → (W ≃ₗ[K] W)) :
    RackModuleBraidedSpace K X W q ≃ₗ[K] RackModuleBraidedSpace K X W q' :=
  mapShelfGaugeEquiv (ShelfHom.id X) id (fun _ ↦ rfl) (fun _ ↦ rfl) φ q q'

@[simp, grind =] lemma gaugeEquiv_single {q q' : X → X → (W ≃ₗ[K] W)} (φ : X → (W ≃ₗ[K] W))
    (x : X) (w : W) : gaugeEquiv φ (single q x w) = single q' x (φ x w) :=
  mapShelfGaugeEquiv_single _ _ _ _ _ _ _ _ _

/-- `gaugeEquiv φ` is braided whenever `q' x y = (φ y).symm.trans ((q x y).trans (φ (x ◃ y)))`. -/
theorem isBraidedLinearMap_gaugeEquiv {q q' : X → X → (W ≃ₗ[K] W)}
    [Fact (IsOpRackCocycle K q)] [Fact (IsOpRackCocycle K q')] (φ : X → (W ≃ₗ[K] W))
    (hφ : ∀ x y : X, q' x y = (φ y).symm.trans ((q x y).trans (φ (x ◃ y)))) :
    IsBraidedLinearMap K (gaugeEquiv (q := q) (q' := q') φ).toLinearMap :=
  isBraidedLinearMap_mapShelfGauge (ShelfHom.id X) (fun x ↦ (φ x).toLinearMap) fun x y w ↦ by
    simp [hφ x y]

/-- Transporting a cocycle along a fiber equivalence preserves `IsOpRackCocycle`. -/
lemma isOpRackCocycle_conjFiber {q : X → X → (W ≃ₗ[K] W)} (hq : IsOpRackCocycle K q)
    (e : W ≃ₗ[K] W') : IsOpRackCocycle K (fun x y ↦ e.symm.trans ((q x y).trans e)) :=
  (isOpRackCocycle_iff_apply K _).mpr fun x y z w ↦ by
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact congrArg e ((isOpRackCocycle_iff_apply K q).mp hq x y z (e.symm w))

/-- Pullback of an operator-valued rack 2-cocycle along a shelf homomorphism `f : X →◃ Y`. -/
lemma isOpRackCocycle_comap {q : Y → Y → (W ≃ₗ[K] W)} (hq : IsOpRackCocycle K q) (f : X →◃ Y) :
    IsOpRackCocycle K (fun x y ↦ q (f x) (f y)) :=
  (isOpRackCocycle_iff_apply K _).mpr fun x y z w ↦ by
    simpa only [f.map_act] using (isOpRackCocycle_iff_apply K q).mp hq (f x) (f y) (f z) w
end Functoriality
end RackModuleBraidedSpace

section RackCollapse

private lemma finite_of_injective_alg {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Ring N] [Algebra K N] [Module.Finite K N] (f : M →ₗ[K] N) (hf : Function.Injective f) :
    Module.Finite K M := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact Module.Finite.of_surjective r (Function.LeftInverse.surjective (LinearMap.congr_fun hr))

universe u v w

/-- A rack `X` collapses over a field `K` if every finite-dimensional nontrivial fiber `W : Type u`
and operator-valued rack 2-cocycle `q` produces an infinite-dimensional Nichols algebra. -/
def CollapsesRack (K : Type u) (X : Type v) [Field K] [Rack X] : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W] [Nontrivial W]
    (q : X → X → (W ≃ₗ[K] W)) [Fact (IsOpRackCocycle K q)],
    ¬ Module.Finite K (BraidedNicholsAlgebra K (RackModuleBraidedSpace K X W q))

lemma collapsesRack_def (K : Type u) (X : Type v) [Field K] [Rack X] : CollapsesRack K X =
    (∀ (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W] [Nontrivial W]
      (q : X → X → (W ≃ₗ[K] W)) [Fact (IsOpRackCocycle K q)],
      ¬ Module.Finite K (BraidedNicholsAlgebra K (RackModuleBraidedSpace K X W q))) := rfl

@[simp, grind =] lemma collapsesRack_iff (K : Type u) (X : Type v) [Field K] [Rack X] :
    CollapsesRack K X ↔ ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
      [Nontrivial W] (q : X → X → (W ≃ₗ[K] W)) [Fact (IsOpRackCocycle K q)],
      ¬ Module.Finite K (BraidedNicholsAlgebra K (RackModuleBraidedSpace K X W q)) := Iff.rfl

/-- Any collapsing rack is nonempty. -/
theorem CollapsesRack.nonempty {K : Type u} {X : Type v} [Field K] [Rack X]
    (hcol : CollapsesRack K X) : Nonempty X := by
  by_contra hempty; have : IsEmpty X := not_nonempty_iff.mp hempty
  exact hcol K (fun _ _ ↦ LinearEquiv.refl K K) finite_braidedNicholsAlgebra_of_subsingleton

/-- Universe-polymorphic and dimension-free rack collapse elimination. -/
theorem CollapsesRack.not_finite_rackModule {K : Type u} {X : Type v} {W : Type w} [Field K]
    [Rack X] [AddCommGroup W] [Module K W] [Nontrivial W] (hcol : CollapsesRack K X)
    (q : X → X → (W ≃ₗ[K] W)) [Fact (IsOpRackCocycle K q)] :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (RackModuleBraidedSpace K X W q)) := by
  by_cases hfinW : Module.Finite K W
  · let W₀ : Type u := Fin (Module.finrank K W) → K
    let e : W ≃ₗ[K] W₀ := (Module.finBasis K W).equivFun
    have : Nontrivial W₀ := e.symm.toEquiv.nontrivial
    let q₀ : X → X → (W₀ ≃ₗ[K] W₀) := fun x y ↦ e.symm.trans ((q x y).trans e)
    have : Fact (IsOpRackCocycle K q₀) :=
      ⟨RackModuleBraidedSpace.isOpRackCocycle_conjFiber Fact.out e⟩
    let eqV := RackModuleBraidedSpace.mapShelfGaugeEquiv (ShelfHom.id X) id (fun _ ↦ rfl)
      (fun _ ↦ rfl) (fun _ ↦ e) q q₀
    have hbr : IsBraidedLinearMap K eqV.toLinearMap :=
      RackModuleBraidedSpace.isBraidedLinearMap_mapShelfGauge (ShelfHom.id X)
        (fun _ ↦ e.toLinearMap) fun _ _ _ ↦ by simp [q₀]
    exact fun _ ↦ hcol W₀ q₀
      (Module.Finite.equiv (BraidedNicholsAlgebra.mapEquiv eqV hbr).toLinearEquiv)
  · intro hfin; have := hfin; obtain ⟨x₀⟩ := hcol.nonempty
    exact hfinW (finite_of_injective_alg
      ((BraidedNicholsAlgebra.ι K _).comp (RackModuleBraidedSpace.lsingle q x₀))
      (BraidedNicholsAlgebra.ι_injective.comp (RackModuleBraidedSpace.lsingle_injective x₀)))

/-- Every infinite rack collapses over every field `K`. -/
theorem collapsesRack_of_infinite (K : Type u) (X : Type v) [Field K] [Rack X] [Infinite X] :
    CollapsesRack K X := by
  intro W _ _ _ _ q _ hfin; have := hfin; obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have : Module.Finite K (RackModuleBraidedSpace K X W q) :=
    finite_of_injective_alg (BraidedNicholsAlgebra.ι K (RackModuleBraidedSpace K X W q))
      BraidedNicholsAlgebra.ι_injective
  refine Module.Finite.not_linearIndependent_of_infinite _
    (linearIndependent_iff'.mpr fun s c h0 x hx ↦ ?_ :
      LinearIndependent K (fun x : X ↦ RackModuleBraidedSpace.single q x w₀))
  have h1 := congrArg (Finsupp.lapply x ∘ₗ (RackModuleBraidedSpace.equivFinsupp q).toLinearMap) h0
  simp only [map_sum, map_smul, map_zero, LinearMap.comp_apply, LinearEquiv.coe_coe,
    RackModuleBraidedSpace.equivFinsupp_apply, RackModuleBraidedSpace.toFinsupp_single,
    Finsupp.lapply_apply] at h1
  rw [Finset.sum_eq_single x (fun y _ hyx ↦ by rw [Finsupp.single_eq_of_ne hyx.symm, smul_zero])
    (fun habs ↦ absurd hx habs), Finsupp.single_eq_same] at h1
  exact (smul_eq_zero.mp h1).resolve_right hw₀

/-- Rack collapse transfers forward along any injective shelf homomorphism. -/
theorem CollapsesRack.of_injective_shelfHom {K : Type u} {X : Type v} {Y : Type w} [Field K]
    [Rack X] [Rack Y] {f : X →◃ Y} (hf : Function.Injective f) (hcol : CollapsesRack K X) :
    CollapsesRack K Y := by
  intro W _ _ _ _ q _
  have : Fact (IsOpRackCocycle K (fun x y ↦ q (f x) (f y))) :=
    ⟨RackModuleBraidedSpace.isOpRackCocycle_comap Fact.out f⟩
  exact not_finite_of_injective_braided
    (RackModuleBraidedSpace.isBraidedLinearMap_mapShelfGauge f (fun _ ↦ LinearMap.id)
      (q := fun x y ↦ q (f x) (f y)) (q' := q) fun _ _ _ ↦ rfl)
    (RackModuleBraidedSpace.mapShelfGauge_injective hf (fun _ ↦ Function.injective_id) _ _)
    (hcol W (fun x y ↦ q (f x) (f y)))

/-- The singleton conjugation quandle `Quandle.Conj PUnit` does not collapse over any field `K`. -/
theorem not_collapsesRack_conj_pUnit (K : Type u) [Field K] :
    ¬ CollapsesRack K (Quandle.Conj PUnit.{v + 1}) := fun hcol ↦ by
  let q : Quandle.Conj PUnit.{v + 1} → Quandle.Conj PUnit.{v + 1} → (K ≃ₗ[K] K) :=
    fun _ _ ↦ LinearEquiv.neg K
  let e : K ≃ₗ[K] RackModuleBraidedSpace K (Quandle.Conj PUnit.{v + 1}) K q :=
    LinearEquiv.ofLinearMap (RackModuleBraidedSpace.lsingle q (1 : PUnit.{v + 1}))
      ((Finsupp.lapply (1 : PUnit.{v + 1})).comp
        (RackModuleBraidedSpace.equivFinsupp q).toLinearMap)
      (RackModuleBraidedSpace.linearMap_ext fun x _ ↦ by
        obtain rfl : x = (1 : PUnit.{v + 1}) := Subsingleton.elim _ _
        simp [RackModuleBraidedSpace.single])
      (LinearMap.ext fun _ ↦ by simp [RackModuleBraidedSpace.single])
  refine hcol K q (finite_braidedNicholsAlgebra_of_rankOne_neg_one e fun a b ↦ ?_)
  obtain ⟨r, rfl⟩ := e.surjective a; obtain ⟨s, rfl⟩ := e.surjective b
  change BraidedVectorSpace.braid (RackModuleBraidedSpace.single q (1 : PUnit.{v + 1}) r ⊗ₜ[K]
    RackModuleBraidedSpace.single q (1 : PUnit.{v + 1}) s) = _
  rw [RackModuleBraidedSpace.braid_single_tmul, Subsingleton.elim
    (((1 : PUnit.{v + 1}) : Quandle.Conj PUnit.{v + 1}) ◃ (1 : PUnit.{v + 1})) (1 : PUnit.{v + 1})]
  change RackModuleBraidedSpace.lsingle q (1 : PUnit.{v + 1}) (-s) ⊗ₜ[K] e r = -(e s ⊗ₜ[K] e r)
  rw [map_neg, TensorProduct.neg_tmul]; rfl

/-- The trivial conjugacy class `conjClass G 1` does not collapse over any field `K`. -/
theorem not_collapsesRack_conjClass_one (K : Type u) (G : Type v) [Field K] [Group G] :
    ¬ CollapsesRack K (conjClass G (1 : G)) := fun hcol ↦
  not_collapsesRack_conj_pUnit K (hcol.of_injective_shelfHom
    (f := (⟨fun _ ↦ (1 : PUnit.{1}), rfl⟩ : conjClass G (1 : G) →◃ Quandle.Conj PUnit.{1}))
    fun ⟨_, _, h1⟩ ⟨_, _, h2⟩ _ ↦ Subtype.ext (by simp [← h1, ← h2, conjAct_apply]))
end RackCollapse

/-! ### 2. Induced Yetter–Drinfeld Modules $M_G(g, \rho)$ and Centralizer Cocycles -/

section ConjSectionAndCocycle
variable {G : Type*} [Group G]

variable (G) in
/-- Canonical coset section `s : conjClass G g → G` with `conjAct (s x) g = x.1`, `s ⟨g, _⟩ = 1`. -/
noncomputable def conjSection (g : G) (x : conjClass G g) : G :=
  let _ := Classical.decEq G; if x.1 = g then 1 else x.2.choose

@[simp, grind =] lemma conjSection_spec (g : G) (x : conjClass G g) :
    conjAct (conjSection G g x) g = x.1 := by
  classical simp only [conjSection]; split_ifs with h
  · rw [conjAct_one_left, h]
  · exact x.2.choose_spec

@[simp, grind =] lemma conjSection_self (g : G) :
    conjSection G g ⟨g, self_mem_conjClass g⟩ = 1 := by classical simp [conjSection]

/-- Centralizer 1-cocycle `c(a, y) = s(a ◃ y)⁻¹ * a * s(y) ∈ C_G(g)` attached to `conjSection`. -/
noncomputable def conjActionCocycle (g a : G) (y : conjClass G g) :
    Subgroup.centralizer ({g} : Set G) :=
  ⟨(conjSection G g ⟨conjAct a y.1, conjAct_mem_conjClass a y.2⟩)⁻¹ * a * conjSection G g y,
    Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]
      have h2 := congrArg
        (conjAct (conjSection G g ⟨conjAct a y.1, conjAct_mem_conjClass a y.2⟩)⁻¹)
        (conjSection_spec g ⟨conjAct a y.1, conjAct_mem_conjClass a y.2⟩)
      rw [conjAct_inv_cancel] at h2
      exact ((conjAct_eq_self_iff_commute _ g).mp (by
        rw [conjAct_mul_left, conjAct_mul_left, conjSection_spec]; exact h2.symm)).symm⟩

@[simp, grind =] lemma conjActionCocycle_coe (g a : G) (y : conjClass G g) :
    (conjActionCocycle g a y : G) =
      (conjSection G g ⟨conjAct a y.1, conjAct_mem_conjClass a y.2⟩)⁻¹ * a * conjSection G g y :=
  rfl

lemma conjActionCocycle_one (g : G) (y : conjClass G g) : conjActionCocycle g 1 y = 1 :=
  Subtype.ext (by simp)

lemma conjActionCocycle_mul (g a b : G) (y : conjClass G g) :
    conjActionCocycle g (a * b) y =
      conjActionCocycle g a ⟨conjAct b y.1, conjAct_mem_conjClass b y.2⟩ *
        conjActionCocycle g b y := Subtype.ext (by
  have hab : (⟨conjAct (a * b) y.1, conjAct_mem_conjClass (a * b) y.2⟩ : conjClass G g) =
      ⟨conjAct a (conjAct b y.1), conjAct_mem_conjClass a (conjAct_mem_conjClass b y.2)⟩ :=
    Subtype.ext (conjAct_mul_left a b y.1)
  simp only [conjActionCocycle_coe, Subgroup.coe_mul, hab]; group)

/-- Centralizer-valued rack 2-cocycle `conjCocycleAux g x y = s(x ◃ y)⁻¹ * x.1 * s(y) ∈ C_G(g)`. -/
noncomputable def conjCocycleAux (g : G) (x y : conjClass G g) :
    Subgroup.centralizer ({g} : Set G) := conjActionCocycle g x.1 y

@[simp, grind =] lemma conjCocycleAux_coe (g : G) (x y : conjClass G g) :
    (conjCocycleAux g x y : G) = (conjSection G g (x ◃ y))⁻¹ * x.1 * conjSection G g y := rfl

lemma conjCocycleAux_self (g : G) :
    (conjCocycleAux g ⟨g, self_mem_conjClass g⟩ ⟨g, self_mem_conjClass g⟩ : G) = g := by
  simp [conjCocycleAux_coe]

/-- Operator-valued rack 2-cocycle on `conjClass G g` associated to `ρ : C_G(g) →* (W ≃ₗ[K] W)`. -/
noncomputable def conjCocycle {K W : Type*} [CommSemiring K] [AddCommMonoid W] [Module K W]
    {g : G} (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W))
    (x y : conjClass G g) : W ≃ₗ[K] W := ρ (conjCocycleAux g x y)

lemma conjCocycle_def {K W : Type*} [CommSemiring K] [AddCommMonoid W] [Module K W] {g : G}
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) (x y : conjClass G g) :
    conjCocycle ρ x y = ρ (conjCocycleAux g x y) := rfl

/-- `conjCocycle ρ` is an operator-valued rack 2-cocycle on `conjClass G g`. -/
theorem isOpRackCocycle_conjCocycle {K W : Type*} [CommSemiring K] [AddCommMonoid W] [Module K W]
    {g : G} (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    IsOpRackCocycle K (conjCocycle ρ) :=
  (isOpRackCocycle_iff_apply K _).mpr fun x y z w ↦ by
    have heq : conjCocycleAux g x (y ◃ z) * conjCocycleAux g y z =
        conjCocycleAux g (x ◃ y) (x ◃ z) * conjCocycleAux g x z := by
      change conjActionCocycle g x.1 ⟨conjAct y.1 z.1, _⟩ * conjActionCocycle g y.1 z =
        conjActionCocycle g (conjAct x.1 y.1) ⟨conjAct x.1 z.1, _⟩ * conjActionCocycle g x.1 z
      rw [← conjActionCocycle_mul, ← conjActionCocycle_mul,
        show conjAct x.1 y.1 * x.1 = x.1 * y.1 by simp only [conjAct_apply]; group]
    simpa only [conjCocycle_def, map_mul, mul_apply_eq_comp] using congrArg (fun c ↦ ρ c w) heq

/-- `Fact` instance recording that `conjCocycle ρ` is an operator-valued rack 2-cocycle. -/
instance instFactIsOpRackCocycleConjCocycle {K W : Type*} [CommSemiring K] [AddCommMonoid W]
    [Module K W] {g : G} (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    Fact (IsOpRackCocycle K (conjCocycle ρ)) := ⟨isOpRackCocycle_conjCocycle ρ⟩
end ConjSectionAndCocycle

/-- The induced group Yetter–Drinfeld module $M_G(g, \rho) = K[G] \otimes_{K[C_G(g)]} W$,
realized directly as the rack-module braided space over `conjClass G g` with `conjCocycle ρ`. -/
abbrev InducedYDModule (K G : Type*) {W : Type*} [CommSemiring K] [Group G]
    [AddCommMonoid W] [Module K W] (g : G)
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) : Type _ :=
  RackModuleBraidedSpace K (conjClass G g) W (conjCocycle ρ)

namespace InducedYDModule
section CoreInstances
variable {K G W : Type*} [CommSemiring K] [Group G] [AddCommMonoid W] [Module K W]
variable {g : G} {ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)}

variable (ρ) in
/-- Generator `single ρ x w` supported at `x : conjClass G g` with fiber vector `w : W`. -/
noncomputable abbrev single (x : conjClass G g) (w : W) : InducedYDModule K G g ρ :=
  RackModuleBraidedSpace.single (conjCocycle ρ) x w

variable (ρ) in
/-- Linear embedding `w ↦ single ρ x w` at `x : conjClass G g`. -/
noncomputable abbrev lsingle (x : conjClass G g) : W →ₗ[K] InducedYDModule K G g ρ :=
  RackModuleBraidedSpace.lsingle (conjCocycle ρ) x

variable (ρ) in
/-- The `G`-action representation `G →* End_K(InducedYDModule K G g ρ)`. -/
noncomputable def actHom : G →* Module.End K (InducedYDModule K G g ρ) where
  toFun a := (Finsupp.lsum K fun x : conjClass G g ↦
    lsingle ρ ⟨conjAct a x.1, conjAct_mem_conjClass a x.2⟩ ∘ₗ
      (ρ (conjActionCocycle g a x)).toLinearMap).comp
    (RackModuleBraidedSpace.equivFinsupp (conjCocycle ρ)).toLinearMap
  map_one' := RackModuleBraidedSpace.linearMap_ext fun _ _ ↦ by
    simp [-Finsupp.coe_lsum, Finsupp.lsum_single, conjActionCocycle_one]
  map_mul' a b := RackModuleBraidedSpace.linearMap_ext fun x _ ↦ by
    have hab : (⟨conjAct (a * b) x.1, conjAct_mem_conjClass (a * b) x.2⟩ : conjClass G g) =
        ⟨conjAct a (conjAct b x.1), conjAct_mem_conjClass a (conjAct_mem_conjClass b x.2)⟩ :=
      Subtype.ext (conjAct_mul_left a b x.1)
    simp [-Finsupp.coe_lsum, Finsupp.lsum_single, conjActionCocycle_mul, hab, mul_apply_eq_comp]

/-- `MonoidAlgebra K G`-module instance on `InducedYDModule K G g ρ`. -/
noncomputable instance instModuleMonoidAlgebra :
    Module (MonoidAlgebra K G) (InducedYDModule K G g ρ) :=
  Module.compHom (InducedYDModule K G g ρ) (MonoidAlgebra.lift K _ G (actHom ρ)).toRingHom

/-- `IsScalarTower K (MonoidAlgebra K G)` instance on `InducedYDModule K G g ρ`. -/
instance instIsScalarTower : IsScalarTower K (MonoidAlgebra K G) (InducedYDModule K G g ρ) :=
  ⟨fun r a m ↦ by
    change MonoidAlgebra.lift K (Module.End K _) G (actHom ρ) (r • a) m =
      r • (MonoidAlgebra.lift K (Module.End K _) G (actHom ρ) a m)
    rw [map_smul]; rfl⟩

@[simp, grind =] lemma single_one_smul_single (a : G) (x : conjClass G g) (w : W) :
    MonoidAlgebra.single a (1 : K) • single ρ x w =
      single ρ ⟨conjAct a x.1, conjAct_mem_conjClass a x.2⟩ (ρ (conjActionCocycle g a x) w) := by
  change (MonoidAlgebra.lift K (Module.End K _) G (actHom ρ)
    (MonoidAlgebra.single a (1 : K))) (single ρ x w) = _
  rw [MonoidAlgebra.lift_single, one_smul]; simp [-Finsupp.coe_lsum, actHom, Finsupp.lsum_single]

/-- Right `MonoidAlgebra K G`-comodule instance on `InducedYDModule K G g ρ`. -/
noncomputable instance instComodule :
    TauCeti.Comodule K (MonoidAlgebra K G) (InducedYDModule K G g ρ) where
  coact := (Finsupp.lsum K fun x : conjClass G g ↦
    (TensorProduct.mk K _ (MonoidAlgebra K G)).flip (MonoidAlgebra.single x.1 (1 : K)) ∘ₗ
      lsingle ρ x).comp (RackModuleBraidedSpace.equivFinsupp (conjCocycle ρ)).toLinearMap
  coassoc := RackModuleBraidedSpace.linearMap_ext fun _ _ ↦ by
    simp [-Finsupp.coe_lsum, Finsupp.lsum_single]
  lTensor_counit_comp_coact := RackModuleBraidedSpace.linearMap_ext fun _ _ ↦ by
    simp [-Finsupp.coe_lsum, Finsupp.lsum_single]

/-- Every generator `single ρ x w` lies in the `x.1`-weight space. -/
lemma single_mem_weightSpace (x : conjClass G g) (w : W) :
    single ρ x w ∈ TauCeti.Comodule.weightSpace K G (InducedYDModule K G g ρ) x.1 := by
  rw [TauCeti.Comodule.mem_weightSpace]
  change ((Finsupp.lsum K fun y : conjClass G g ↦
    (TensorProduct.mk K _ (MonoidAlgebra K G)).flip (MonoidAlgebra.single y.1 (1 : K)) ∘ₗ
      lsingle ρ y).comp (RackModuleBraidedSpace.equivFinsupp (conjCocycle ρ)).toLinearMap)
    (single ρ x w) = _
  simp [-Finsupp.coe_lsum, Finsupp.lsum_single]

private lemma eq_sum_single (m : InducedYDModule K G g ρ) :
    m = ∑ x ∈ m.toFinsupp.support, single ρ x (m.toFinsupp x) :=
  RackModuleBraidedSpace.ext <| by
    change m.toFinsupp = (RackModuleBraidedSpace.equivFinsupp (conjCocycle ρ))
      (∑ x ∈ m.toFinsupp.support, single ρ x (m.toFinsupp x))
    rw [map_sum]; exact (Finsupp.sum_single m.toFinsupp).symm

/-- Evaluation of `weightProj` on `InducedYDModule K G g ρ`. -/
lemma weightProj_apply_of_mem {h : G} (hh : h ∈ conjClass G g) (m : InducedYDModule K G g ρ) :
    TauCeti.Comodule.weightProj K G (InducedYDModule K G g ρ) h m =
      single ρ ⟨h, hh⟩ (m.toFinsupp ⟨h, hh⟩) := by
  classical
  conv_lhs => rw [eq_sum_single m, map_sum]
  by_cases hmem : (⟨h, hh⟩ : conjClass G g) ∈ m.toFinsupp.support
  · rw [Finset.sum_eq_single ⟨h, hh⟩ (fun x _ hne ↦ TauCeti.Comodule.weightProj_of_mem_of_ne
        (fun heq ↦ hne (Subtype.ext heq.symm)) (single_mem_weightSpace x _))
      (fun habs ↦ absurd hmem habs),
      TauCeti.Comodule.weightProj_of_mem (single_mem_weightSpace ⟨h, hh⟩ _)]
  · rw [Finsupp.notMem_support_iff.mp hmem, Finset.sum_eq_zero]
    · exact RackModuleBraidedSpace.ext (by simp)
    · exact fun x hx ↦ TauCeti.Comodule.weightProj_of_mem_of_ne (fun heq ↦ hmem (by
        have hxeq : x = ⟨h, hh⟩ := Subtype.ext heq.symm; rwa [← hxeq]))
        (single_mem_weightSpace x _)

/-- `weightProj` vanishes outside `conjClass G g`. -/
lemma weightProj_apply_of_notMem {h : G} (hh : h ∉ conjClass G g) (m : InducedYDModule K G g ρ) :
    TauCeti.Comodule.weightProj K G (InducedYDModule K G g ρ) h m = 0 := by
  rw [eq_sum_single m, map_sum]
  exact Finset.sum_eq_zero fun x _ ↦ TauCeti.Comodule.weightProj_of_mem_of_ne
    (fun heq ↦ hh (by rw [heq]; exact x.2)) (single_mem_weightSpace x _)

/-- `YetterDrinfeldModule` instance on `InducedYDModule K G g ρ`. -/
instance instYetterDrinfeldModule : YetterDrinfeldModule K G (InducedYDModule K G g ρ) where
  smul_mem_weightSpace a h m hm := by
    by_cases hh : h ∈ conjClass G g
    · rw [show m = single ρ ⟨h, hh⟩ (m.toFinsupp ⟨h, hh⟩) by
        simpa [weightProj_apply_of_mem hh m] using (TauCeti.Comodule.weightProj_of_mem hm).symm,
        single_one_smul_single]
      exact single_mem_weightSpace ⟨conjAct a h, conjAct_mem_conjClass a hh⟩ _
    · rw [show m = 0 by simpa [weightProj_apply_of_notMem hh m] using
        (TauCeti.Comodule.weightProj_of_mem hm).symm, smul_zero]; exact Submodule.zero_mem _

/-- The rack braiding on `InducedYDModule K G g ρ` coincides with `ydBraid`. -/
lemma braid_eq_ydBraid :
    BraidedVectorSpace.braid (K := K) (V := InducedYDModule K G g ρ) =
      ydBraid K G (InducedYDModule K G g ρ) :=
  LinearEquiv.toLinearMap_injective <| RackModuleBraidedSpace.tensor2_ext fun x y u v ↦ by
    simp only [LinearEquiv.coe_coe, RackModuleBraidedSpace.braid_single_tmul]
    rw [ydBraid_tmul_of_mem_weightSpace (single_mem_weightSpace x u), single_one_smul_single]; rfl

variable (ρ) in
/-- Canonical `K`-linear equivalence `InducedYDModule K G g ρ ≃ₗ[K] RackModuleBraidedSpace ...`. -/
noncomputable def equivRackModule :
    InducedYDModule K G g ρ ≃ₗ[K]
      RackModuleBraidedSpace K (conjClass G g) W (conjCocycle ρ) := LinearEquiv.refl K _

/-- `InducedYDModule.equivRackModule ρ` is a braided linear equivalence. -/
theorem isBraidedLinearMap_equivRackModule :
    IsBraidedLinearMap K (equivRackModule ρ).toLinearMap := by
  rw [isBraidedLinearMap_iff]; ext; simp [equivRackModule]
end CoreInstances
end InducedYDModule

/-! ### 3. Embedding, Simple Realization, Transfers, and Obstructions -/

section InducedEmbeddingAndRealization
variable {K G V : Type*} [CommSemiring K] [Group G] [AddCommMonoid V] [Module K V]
variable [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
variable [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]

variable (K G V) in
/-- Canonical embedding `M_G(g, centralizerRep K G V g) →ₗ[K] V` sending `single x w ↦ s(x) • w`. -/
noncomputable def inducedEmbed (g : G) :
    InducedYDModule K G g (centralizerRep K G V g) →ₗ[K] V :=
  (Finsupp.lsum K fun x : conjClass G g ↦ (ydActEquiv K G V (conjSection G g x)).toLinearMap ∘ₗ
    (TauCeti.Comodule.weightSpace K G V g).subtype).comp
    (RackModuleBraidedSpace.equivFinsupp _).toLinearMap

@[simp, grind =] lemma inducedEmbed_single (g : G) (x : conjClass G g)
    (w : TauCeti.Comodule.weightSpace K G V g) :
    inducedEmbed K G V g (InducedYDModule.single _ x w) =
      MonoidAlgebra.single (conjSection G g x) (1 : K) • (w : V) := by
  simp [-Finsupp.coe_lsum, inducedEmbed, Finsupp.lsum_single]

/-- `inducedEmbed K G V g` maps each weight space into the corresponding weight space of `V`. -/
lemma inducedEmbed_mem_weightSpace (g h : G) {m : InducedYDModule K G g (centralizerRep K G V g)}
    (hm : m ∈ TauCeti.Comodule.weightSpace K G _ h) :
    inducedEmbed K G V g m ∈ TauCeti.Comodule.weightSpace K G V h := by
  by_cases hh : h ∈ conjClass G g
  · rw [show m = InducedYDModule.single _ ⟨h, hh⟩ (m.toFinsupp ⟨h, hh⟩) by
      simpa [InducedYDModule.weightProj_apply_of_mem hh m] using
        (TauCeti.Comodule.weightProj_of_mem hm).symm, inducedEmbed_single]
    simpa [conjSection_spec] using
      ydAct_mem_weightSpace (conjSection G g ⟨h, hh⟩) g (m.toFinsupp ⟨h, hh⟩).2
  · rw [show m = 0 by simpa [InducedYDModule.weightProj_apply_of_notMem hh m] using
      (TauCeti.Comodule.weightProj_of_mem hm).symm, map_zero]; exact Submodule.zero_mem _

/-- `inducedEmbed K G V g` commutes with the `G`-action. -/
lemma inducedEmbed_single_one_smul (g a : G) (m : InducedYDModule K G g (centralizerRep K G V g)) :
    inducedEmbed K G V g (MonoidAlgebra.single a (1 : K) • m) =
      MonoidAlgebra.single a (1 : K) • inducedEmbed K G V g m :=
  LinearMap.congr_fun (RackModuleBraidedSpace.linearMap_ext fun x w ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, ydActEquiv_apply]
    rw [InducedYDModule.single_one_smul_single, inducedEmbed_single, inducedEmbed_single,
      centralizerRep_apply_coe, ← mul_smul, MonoidAlgebra.single_mul_single, one_mul,
      ← mul_smul, MonoidAlgebra.single_mul_single, one_mul, conjActionCocycle_coe]
    congr 1; congr 1; group :
    inducedEmbed K G V g ∘ₗ (ydActEquiv K G _ a).toLinearMap =
      (ydActEquiv K G V a).toLinearMap ∘ₗ inducedEmbed K G V g) m

/-- `inducedEmbed K G V g` is a braided linear map. -/
theorem isBraidedLinearMap_inducedEmbed (g : G) :
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    IsBraidedLinearMap K (inducedEmbed K G V g) := by
  let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
  rw [isBraidedLinearMap_iff]
  refine RackModuleBraidedSpace.tensor2_ext fun x y u v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    RackModuleBraidedSpace.braid_single_tmul]
  change ydBraid K G V (inducedEmbed K G V g _ ⊗ₜ[K] inducedEmbed K G V g _) = _
  rw [ydBraid_tmul_of_mem_weightSpace
      (inducedEmbed_mem_weightSpace g x.1 (InducedYDModule.single_mem_weightSpace x u)),
    ← inducedEmbed_single_one_smul, InducedYDModule.single_one_smul_single]; rfl

/-- `inducedEmbed K G V g` commutes with `weightProj`. -/
lemma inducedEmbed_weightProj (g h : G) (m : InducedYDModule K G g (centralizerRep K G V g)) :
    inducedEmbed K G V g (TauCeti.Comodule.weightProj K G _ h m) =
      TauCeti.Comodule.weightProj K G V h (inducedEmbed K G V g m) := by
  have h' := (TauCeti.Comodule.Hom.ofMapWeightSpace (inducedEmbed K G V g)
    (fun k _ hm ↦ inducedEmbed_mem_weightSpace g k hm)).map_weightProj h m
  rwa [← TauCeti.Comodule.Hom.coe_toLinearMap,
    TauCeti.Comodule.Hom.ofMapWeightSpace_toLinearMap] at h'

/-- `inducedEmbed K G V g` is injective. -/
theorem inducedEmbed_injective (g : G) : Function.Injective (inducedEmbed K G V g) := by
  intro m₁ m₂ h; apply RackModuleBraidedSpace.ext; ext x
  have hproj := congrArg (TauCeti.Comodule.weightProj K G V x.1) h
  rw [← inducedEmbed_weightProj g x.1 m₁, ← inducedEmbed_weightProj g x.1 m₂,
    InducedYDModule.weightProj_apply_of_mem x.2, InducedYDModule.weightProj_apply_of_mem x.2,
    inducedEmbed_single, inducedEmbed_single] at hproj
  exact (ydActEquiv K G V (conjSection G g x)).injective hproj

/-- If `V` is simple and `weightSpace K G V g ≠ ⊥`, then `inducedEmbed K G V g` is bijective. -/
theorem inducedEmbed_bijective_of_isSimpleYDModule (hsimp : IsSimpleYDModule K G V) {g : G}
    (hg : TauCeti.Comodule.weightSpace K G V g ≠ ⊥) :
    Function.Bijective (inducedEmbed K G V g) := by
  refine ⟨inducedEmbed_injective g, fun v ↦ ?_⟩
  let R : Submodule K V := LinearMap.range (inducedEmbed K G V g)
  have hRyd : IsYDSubmodule K G R :=
    ⟨fun a _ ⟨m, hm⟩ ↦ ⟨MonoidAlgebra.single a (1 : K) • m,
        hm ▸ inducedEmbed_single_one_smul g a m⟩,
      fun h _ ⟨m, hm⟩ ↦ ⟨TauCeti.Comodule.weightProj K G _ h m,
        hm ▸ inducedEmbed_weightProj g h m⟩⟩
  have hRne : R ≠ ⊥ := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hg
    intro hbot; apply hw0; rw [← Submodule.mem_bot (R := K), ← hbot]
    exact ⟨InducedYDModule.single _ ⟨g, self_mem_conjClass g⟩ ⟨w, hw⟩,
      by simp [single_one_one_smul]⟩
  exact ((hsimp.2 R hRyd).resolve_left hRne ▸ Submodule.mem_top : v ∈ R)

/-- If `V` is simple and `weightSpace K G V g ≠ ⊥`, then `centralizerRep K G V g` is irreducible. -/
theorem isIrreducibleCentralizerRep_centralizerRep_of_isSimpleYDModule
    (hsimp : IsSimpleYDModule K G V) {g : G} (hg : TauCeti.Comodule.weightSpace K G V g ≠ ⊥) :
    IsIrreducibleCentralizerRep (centralizerRep K G V g) := by
  classical
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hg, fun S hS ↦ ?_⟩
  let Ssub : Submodule K (InducedYDModule K G g (centralizerRep K G V g)) :=
    { carrier := {m | ∀ x : conjClass G g, m.toFinsupp x ∈ S}, zero_mem' := fun _ ↦ S.zero_mem
      add_mem' := fun ha hb x ↦ S.add_mem (ha x) (hb x)
      smul_mem' := fun r _ ha x ↦ S.smul_mem r (ha x) }
  let T : Submodule K V := Ssub.map (inducedEmbed K G V g)
  have hTyd : IsYDSubmodule K G T :=
    ⟨fun a _ ⟨m, hm, hmv⟩ ↦ hmv ▸ ⟨MonoidAlgebra.single a (1 : K) • m, fun x ↦ by
        have hproj := ydAct_weightProj (K := K) a (conjAct a⁻¹ x.1) m
        rw [conjAct_cancel_inv, InducedYDModule.weightProj_apply_of_mem x.2,
          InducedYDModule.weightProj_apply_of_mem (conjAct_mem_conjClass a⁻¹ x.2),
          InducedYDModule.single_one_smul_single,
          show (⟨conjAct a (conjAct a⁻¹ x.1), _⟩ : conjClass G g) = x from
            Subtype.ext (conjAct_cancel_inv a x.1)] at hproj
        rw [← RackModuleBraidedSpace.lsingle_injective x hproj]; exact hS _ (hm _),
        inducedEmbed_single_one_smul g a m⟩,
      fun h _ ⟨m, hm, hmv⟩ ↦ hmv ▸ ⟨TauCeti.Comodule.weightProj K G _ h m, fun x ↦ by
        by_cases hh : h ∈ conjClass G g
        · rw [InducedYDModule.weightProj_apply_of_mem hh, RackModuleBraidedSpace.toFinsupp_single,
            Finsupp.single_apply]; split_ifs; exacts [hm _, S.zero_mem]
        · rw [InducedYDModule.weightProj_apply_of_notMem hh]; exact S.zero_mem,
        inducedEmbed_weightProj g h m⟩⟩
  rcases hsimp.2 T hTyd with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun w hw ↦ Subtype.ext ?_)
    have hm : (w : V) ∈ T := ⟨InducedYDModule.single _ ⟨g, self_mem_conjClass g⟩ w, fun x ↦ by
      rw [RackModuleBraidedSpace.toFinsupp_single, Finsupp.single_apply]
      split_ifs; exacts [hw, S.zero_mem], by simp [single_one_one_smul]⟩
    rwa [hbot, Submodule.mem_bot] at hm
  · refine Or.inr (eq_top_iff.mpr fun w _ ↦ ?_)
    rcases (htop ▸ Submodule.mem_top : (w : V) ∈ T) with ⟨m, hmS, hmw⟩
    have hwp := congrArg (TauCeti.Comodule.weightProj K G V g) hmw
    rw [← inducedEmbed_weightProj g g m,
      InducedYDModule.weightProj_apply_of_mem (self_mem_conjClass g), inducedEmbed_single,
      conjSection_self, single_one_one_smul, TauCeti.Comodule.weightProj_of_mem w.2] at hwp
    exact (Subtype.ext hwp : m.toFinsupp ⟨g, self_mem_conjClass g⟩ = w) ▸ hmS _

/-- Every simple group Yetter–Drinfeld module is realized via `inducedEmbed` from some `g` in its
support with irreducible `centralizerRep K G V g`. -/
theorem exists_inducedYDModule_equiv_of_isSimpleYDModule (hsimp : IsSimpleYDModule K G V) :
    ∃ g : G, TauCeti.Comodule.weightSpace K G V g ≠ ⊥ ∧
      IsIrreducibleCentralizerRep (centralizerRep K G V g) ∧
      Function.Bijective (inducedEmbed K G V g) := by
  have _ : Nontrivial V := hsimp.1
  obtain ⟨g, hg⟩ := exists_mem_ydSupport_of_nontrivial (K := K) (G := G) (V := V)
  exact ⟨g, hg, isIrreducibleCentralizerRep_centralizerRep_of_isSimpleYDModule hsimp hg,
    inducedEmbed_bijective_of_isSimpleYDModule hsimp hg⟩
end InducedEmbeddingAndRealization

section CentralizerCocycleCohomology
variable {K G W : Type*} [CommRing K] [Group G] [AddCommGroup W] [Module K W]

/-- `q` is cohomologous to a centralizer cocycle if `IsCohomologousOpRackCocycle` holds with
`conjCocycle ρ` for some `ρ : C_G(g) →* (W ≃ₗ[K] W)`. -/
def IsCohomologousToCentralizerCocycle (g : G)
    (q : conjClass G g → conjClass G g → (W ≃ₗ[K] W)) : Prop :=
  ∃ (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)),
    IsCohomologousOpRackCocycle K (conjCocycle ρ) q

lemma isCohomologousToCentralizerCocycle_def (g : G)
    (q : conjClass G g → conjClass G g → (W ≃ₗ[K] W)) : IsCohomologousToCentralizerCocycle g q =
    (∃ (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)),
      IsCohomologousOpRackCocycle K (conjCocycle ρ) q) := rfl

@[simp, grind =] lemma isCohomologousToCentralizerCocycle_iff (g : G)
    (q : conjClass G g → conjClass G g → (W ≃ₗ[K] W)) : IsCohomologousToCentralizerCocycle g q ↔
    ∃ (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)),
      IsCohomologousOpRackCocycle K (conjCocycle ρ) q := Iff.rfl

/-- Positive witness: every `conjCocycle ρ` is cohomologous to a centralizer cocycle. -/
theorem isCohomologousToCentralizerCocycle_conjCocycle (g : G)
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    IsCohomologousToCentralizerCocycle g (conjCocycle ρ) :=
  ⟨ρ, fun _ ↦ LinearEquiv.refl K W, fun _ _ ↦ by ext _; simp⟩
end CentralizerCocycleCohomology

section InducedTransfersAndObstructions
universe u v w
variable {K : Type u} {G : Type v} [Field K] [Group G]

/-- If `conjClass G g` collapses over `K`, every induced YD module `M_G(g, ρ)` with nontrivial
fiber `W` has infinite-dimensional Nichols algebra. -/
theorem not_finite_inducedYDModule_of_collapsesRack {W : Type w} [AddCommGroup W] [Module K W]
    [Nontrivial W] {g : G} (hcol : CollapsesRack K (conjClass G g))
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ)) :=
  hcol.not_finite_rackModule (conjCocycle ρ)

/-- Infinite-dimensionality of induced Nichols algebras transfers along injective `C_G(g)`-maps. -/
theorem not_finite_inducedYDModule_of_subrep {W₁ W₂ : Type*} [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₂] [Module K W₂] {g : G}
    (ρ₁ : Subgroup.centralizer ({g} : Set G) →* (W₁ ≃ₗ[K] W₁))
    (ρ₂ : Subgroup.centralizer ({g} : Set G) →* (W₂ ≃ₗ[K] W₂))
    (f : W₁ →ₗ[K] W₂) (hf_inj : Function.Injective f)
    (hf_eq : ∀ (c : Subgroup.centralizer ({g} : Set G)) (w : W₁), f (ρ₁ c w) = ρ₂ c (f w))
    (hinf : ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ₁))) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ₂)) :=
  not_finite_of_injective_braided
    (RackModuleBraidedSpace.isBraidedLinearMap_mapShelfGauge (q := conjCocycle ρ₁)
      (q' := conjCocycle ρ₂) (ShelfHom.id _) (fun _ ↦ f)
      fun x y w ↦ (hf_eq (conjCocycleAux g x y) w).symm)
    (RackModuleBraidedSpace.mapShelfGauge_injective Function.injective_id (fun _ ↦ hf_inj) _ _) hinf

/-- Centralizer inclusion `C_L(u) →* C_G(u)` for a subgroup `L ≤ G` and `u : L`. -/
def centralizerSubgroupHom (L : Subgroup G) (u : L) :
    Subgroup.centralizer ({u} : Set L) →* Subgroup.centralizer ({(u : G)} : Set G) where
  toFun c := ⟨c.1.1, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
    rw [Set.mem_singleton_iff.mp hm]
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp c.2 u rfl)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Subgroup restriction transfer for induced Yetter–Drinfeld Nichols algebras. -/
theorem not_finite_inducedYDModule_of_subgroup {W : Type w} [AddCommGroup W] [Module K W]
    (L : Subgroup G) (u : L) (ρ : Subgroup.centralizer ({(u : G)} : Set G) →* (W ≃ₗ[K] W))
    (hinf : ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K L u (ρ.comp (centralizerSubgroupHom L u))))) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G (u : G) ρ)) := by
  let f : conjClass L u →◃ conjClass G (u : G) := conjClassSubgroupHom L u
  let gaugeC : conjClass L u → Subgroup.centralizer ({(u : G)} : Set G) := fun x ↦
    ⟨(conjSection G (u : G) (f x))⁻¹ * (conjSection L u x : G),
      Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]
        exact ((conjAct_eq_self_iff_commute _ _).mp (by
          rw [conjAct_mul_left, show conjAct (conjSection L u x : G) (u : G) = (f x).1 by
            simpa [f, conjAct_apply] using congrArg Subtype.val (conjSection_spec u x),
            ← conjSection_spec (u : G) (f x), conjAct_inv_cancel])).symm⟩
  refine not_finite_of_injective_braided
    (RackModuleBraidedSpace.isBraidedLinearMap_mapShelfGauge
      (q := conjCocycle (ρ.comp (centralizerSubgroupHom L u))) (q' := conjCocycle ρ) f
      (fun x ↦ (ρ (gaugeC x)).toLinearMap) fun x y w ↦ ?_)
    (RackModuleBraidedSpace.mapShelfGauge_injective (conjClassSubgroupHom_injective L u)
      (fun x ↦ (ρ (gaugeC x)).injective) _ _) hinf
  have hc : conjCocycleAux (u : G) (f x) (f y) * gaugeC y =
      gaugeC (x ◃ y) * centralizerSubgroupHom L u (conjCocycleAux u x y) := Subtype.ext (by
    simp only [Subgroup.coe_mul, conjCocycleAux_coe, gaugeC, centralizerSubgroupHom,
      MonoidHom.coe_mk, OneHom.coe_mk, f, ← (conjClassSubgroupHom L u).map_act,
      conjClassSubgroupHom_apply]
    change _ = _ * ((conjSection L u (x ◃ y))⁻¹ * x.1 * conjSection L u y : L).1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group)
  simpa only [conjCocycle_def, MonoidHom.comp_apply, LinearEquiv.coe_coe, map_mul,
    mul_apply_eq_comp] using congrArg (fun c ↦ ρ c w) hc

/-- Centralizer isomorphism `C_H(e g) →* C_G(g)` induced by a group isomorphism `e : G ≃* H`. -/
def centralizerSymmMulEquiv {H : Type*} [Group H] (e : G ≃* H) (g : G) :
    Subgroup.centralizer ({e g} : Set H) →* Subgroup.centralizer ({g} : Set G) where
  toFun c := ⟨e.symm c.1, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
    rw [Set.mem_singleton_iff.mp hm]
    exact e.injective (by simpa [map_mul] using Subgroup.mem_centralizer_iff.mp c.2 (e g) rfl)⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Centralizer gauge comparing coset sections across a group isomorphism `e : G ≃* H`. -/
noncomputable def mulEquivGauge {H : Type*} [Group H] (e : G ≃* H) (g : G) (x : conjClass G g) :
    Subgroup.centralizer ({g} : Set G) :=
  ⟨e.symm (conjSection H (e g) (conjClassMapHom e.toMonoidHom g x))⁻¹ * conjSection G g x,
    Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
      rw [Set.mem_singleton_iff.mp hm]
      have h2 := congrArg (conjAct (conjSection H (e g) (conjClassMapHom e.toMonoidHom g x))⁻¹)
        (conjSection_spec (e g) (conjClassMapHom e.toMonoidHom g x))
      rw [conjAct_inv_cancel] at h2
      have hval : ((conjClassMapHom e.toMonoidHom g x) : H) = e x.1 := rfl
      rw [hval] at h2
      exact ((conjAct_eq_self_iff_commute _ _).mp (by
        rw [conjAct_mul_left, conjSection_spec]; apply e.injective
        simpa [conjAct_apply, map_mul] using h2.symm)).symm⟩

/-- Braided linear equivalence `M_G(g, ρ) ≃ₗ[K] M_H(e g, ρ ∘ e⁻¹)` induced by `e : G ≃* H`. -/
noncomputable def InducedYDModule.mapMulEquiv {H : Type*} [Group H] {W : Type w} [AddCommGroup W]
    [Module K W] (e : G ≃* H) (g : G) (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    InducedYDModule K G g ρ ≃ₗ[K]
      InducedYDModule K H (e g) (ρ.comp (centralizerSymmMulEquiv e g)) :=
  RackModuleBraidedSpace.mapShelfGaugeEquiv (conjClassMapHom e.toMonoidHom g)
    (fun y ↦ ⟨e.symm y.1, let ⟨h, hh⟩ := y.2
      ⟨e.symm h, e.injective (by simpa [conjAct_apply, map_mul] using hh)⟩⟩)
    (fun x ↦ Subtype.ext (e.symm_apply_apply x.1)) (fun y ↦ Subtype.ext (e.apply_symm_apply y.1))
    (fun x ↦ ρ (mulEquivGauge e g x)) _ _

/-- `InducedYDModule.mapMulEquiv e g ρ` is a braided linear equivalence. -/
theorem isBraidedLinearMap_mapMulEquiv {H : Type*} [Group H] {W : Type w} [AddCommGroup W]
    [Module K W] (e : G ≃* H) (g : G) (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    IsBraidedLinearMap K (InducedYDModule.mapMulEquiv e g ρ).toLinearMap := by
  let f : conjClass G g →◃ conjClass H (e g) := conjClassMapHom e.toMonoidHom g
  refine RackModuleBraidedSpace.isBraidedLinearMap_mapShelfGauge (q := conjCocycle ρ)
    (q' := conjCocycle (ρ.comp (centralizerSymmMulEquiv e g))) f
    (fun x ↦ (ρ (mulEquivGauge e g x)).toLinearMap) fun x y v ↦ ?_
  have hc : centralizerSymmMulEquiv e g (conjCocycleAux (e g) (f x) (f y)) * mulEquivGauge e g y =
      mulEquivGauge e g (x ◃ y) * conjCocycleAux g x y := Subtype.ext (by
    have hfx : (f x : H) = e x.1 := rfl; have hact : f x ◃ f y = f (x ◃ y) := f.map_act.symm
    simp only [Subgroup.coe_mul, centralizerSymmMulEquiv, MonoidHom.coe_mk, OneHom.coe_mk,
      conjCocycleAux_coe, mulEquivGauge, map_mul, map_inv, hfx, hact, MulEquiv.symm_apply_apply]
    change (e.symm (conjSection H (e g) (f (x ◃ y))))⁻¹ * x.1 *
      e.symm (conjSection H (e g) (f y)) *
      ((e.symm (conjSection H (e g) (f y)))⁻¹ * conjSection G g y) = _
    dsimp only [f]; group; rfl)
  simpa only [conjCocycle_def, MonoidHom.comp_apply, LinearEquiv.coe_coe, map_mul,
    mul_apply_eq_comp] using congrArg (fun c ↦ ρ c v) hc

/-- Finite-dimensionality of induced Nichols algebras is invariant under `e : G ≃* H`. -/
theorem finite_inducedYDModule_of_mulEquiv_iff {H : Type*} [Group H] {W : Type w}
    [AddCommGroup W] [Module K W] (e : G ≃* H) (g : G)
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ)) ↔
      Module.Finite K (BraidedNicholsAlgebra K
        (InducedYDModule K H (e g) (ρ.comp (centralizerSymmMulEquiv e g)))) :=
  let eqA := BraidedNicholsAlgebra.mapEquiv _ (isBraidedLinearMap_mapMulEquiv e g ρ)
  ⟨fun _ ↦ Module.Finite.equiv eqA.toLinearEquiv,
    fun _ ↦ Module.Finite.equiv eqA.symm.toLinearEquiv⟩

/-- Under standard Lean axioms, odd-order real conjugacy-class obstruction: over an algebraically
closed char-`0`
field, if `g ≠ 1` has odd finite order and is conjugate to `g⁻¹`, then every nontrivial `M_G(g, ρ)`
has infinite-dimensional Nichols algebra. -/
theorem not_finite_inducedYDModule_of_odd_orderOf_real [CharZero K] [IsAlgClosed K]
    {W : Type w} [AddCommGroup W] [Module K W] [Nontrivial W] {g : G} (hg1 : g ≠ 1)
    (hodd : Odd (orderOf g)) (hreal : ∃ t : G, conjAct t g = g⁻¹)
    (ρ : Subgroup.centralizer ({g} : Set G) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G g ρ)) := by
  let x₀ : conjClass G g := ⟨g, self_mem_conjClass g⟩
  by_cases hfinW : Module.Finite K W
  · let gC : Subgroup.centralizer ({g} : Set G) :=
      ⟨g, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]⟩
    obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (ρ gC).toLinearMap
    obtain ⟨w, hw_eig, hw0⟩ := hlam.exists_hasEigenvector
    have hw : ρ gC w = lam • w := by simpa [Module.End.mem_eigenspace_iff] using hw_eig
    have hpow : ∀ n : ℕ, ρ (gC ^ n) w = lam ^ n • w := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, map_smul, hw, smul_smul,
          ← pow_succ]
    have hlam_ord : lam ^ orderOf g = 1 := sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, ← hpow, show gC ^ orderOf g = 1 from Subtype.ext (by simp [gC,
        pow_orderOf_eq_one]), map_one, one_smul]; exact sub_self w)).resolve_right hw0)
    have hlam0 : lam ≠ 0 := fun h0 ↦ zero_ne_one (by
      rwa [h0, zero_pow (fun hord ↦ absurd (hord ▸ hodd) (by decide))] at hlam_ord)
    let v₀ : InducedYDModule K G g ρ := InducedYDModule.single ρ x₀ w
    have hv₀_wt : v₀ ∈ TauCeti.Comodule.weightSpace K G _ g :=
      InducedYDModule.single_mem_weightSpace x₀ w
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
      hw0 (RackModuleBraidedSpace.lsingle_injective x₀ (h0.trans (map_zero _).symm))
    have hgv₀ : MonoidAlgebra.single g (1 : K) • v₀ = lam • v₀ := by
      rw [InducedYDModule.single_one_smul_single,
        show (⟨conjAct g x₀.1, _⟩ : conjClass G g) = x₀ from Subtype.ext (conjAct_self g),
        show conjActionCocycle g g x₀ = gC from Subtype.ext (by simp [x₀, gC]), hw]
      exact (InducedYDModule.lsingle ρ x₀).map_smul lam w
    by_cases hlam1 : lam = 1
    · exact not_finite_braidedNicholsAlgebra_of_braid_self_eq_self hv₀_ne (by
        rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hv₀_wt, hgv₀,
          hlam1, one_smul])
    · have hsq_ne : lam ^ 2 ≠ 1 := fun hsq ↦ by
        rcases hodd with ⟨k, hk⟩; rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul] at hlam_ord
        exact hlam1 hlam_ord
      have hginv_ne : g ≠ g⁻¹ := fun heq ↦ by
        have hg2 : g ^ 2 = 1 := by rw [sq]; exact mul_eq_one_iff_eq_inv.mpr heq
        rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hg2) with h1 | h2
        · exact hg1 (orderOf_eq_one_iff.mp h1)
        · exact absurd (h2 ▸ hodd) (by decide)
      obtain ⟨t, ht⟩ := hreal
      let v₁ : InducedYDModule K G g ρ := MonoidAlgebra.single t (1 : K) • v₀
      have hv₁_wt : v₁ ∈ TauCeti.Comodule.weightSpace K G _ g⁻¹ := by
        have h := ydAct_mem_weightSpace t g hv₀_wt; rwa [ht] at h
      have hv₁_ne : v₁ ≠ 0 := fun h0 ↦ hv₀_ne ((ydActEquiv K G _ t).injective (by simpa using h0))
      have hproj0 : ∀ {a b : G} {u v : InducedYDModule K G g ρ} {r s : K}, a ≠ b →
          u ∈ TauCeti.Comodule.weightSpace K G _ a → v ∈ TauCeti.Comodule.weightSpace K G _ b →
          u ≠ 0 → r • u + s • v = 0 → r = 0 := fun {a _ _ _ _ _} hab hu hv hu0 hsum ↦ by
        have hp := congrArg (TauCeti.Comodule.weightProj K G _ a) hsum
        rw [map_add, map_smul, map_smul, map_zero, TauCeti.Comodule.weightProj_of_mem hu,
          TauCeti.Comodule.weightProj_of_mem_of_ne hab hv, smul_zero, add_zero] at hp
        exact (smul_eq_zero.mp hp).resolve_right hu0
      have hli : LinearIndependent K ![v₀, v₁] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        rw [Fin.sum_univ_two] at hc; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        fin_cases i
        · exact hproj0 hginv_ne hv₀_wt hv₁_wt hv₀_ne hc
        · exact hproj0 hginv_ne.symm hv₁_wt hv₀_wt hv₁_ne (by rwa [add_comm])
      have hmul_smul : ∀ (a b : G) (v : InducedYDModule K G g ρ),
          MonoidAlgebra.single a (1 : K) • (MonoidAlgebra.single b (1 : K) • v) =
            MonoidAlgebra.single (a * b) (1 : K) • v := fun a b v ↦ by
        rw [← mul_smul, MonoidAlgebra.single_mul_single, one_mul]
      have hginv_v₀ : MonoidAlgebra.single g⁻¹ (1 : K) • v₀ = lam⁻¹ • v₀ :=
        (ydActEquiv K G _ g).injective (by
          rw [ydActEquiv_apply, ydActEquiv_apply, hmul_smul, mul_inv_cancel,
            single_one_one_smul, single_one_smul_smul, hgv₀, smul_smul, inv_mul_cancel₀ hlam0,
            one_smul])
      have hginv_t : g⁻¹ * t = t * g := by rw [← ht, conjAct_apply, inv_mul_cancel_right]
      have hg_t : g * t = t * g⁻¹ := by
        have h1 : t * (g⁻¹ * t⁻¹) = g := by
          simpa [conjAct_apply, mul_assoc] using congrArg Inv.inv ht
        calc g * t = (t * (g⁻¹ * t⁻¹)) * t := by rw [h1]
          _ = t * g⁻¹ := by group
      have hbr : ∀ {a : G} {u w' : InducedYDModule K G g ρ} {r : K},
          u ∈ TauCeti.Comodule.weightSpace K G _ a → MonoidAlgebra.single a (1 : K) • w' = r • w' →
          BraidedVectorSpace.braid (u ⊗ₜ[K] w') = r • (w' ⊗ₜ[K] u) := fun hu hw' ↦ by
        rw [InducedYDModule.braid_eq_ydBraid, ydBraid_tmul_of_mem_weightSpace hu, hw',
          TensorProduct.smul_tmul']
      exact not_finite_braidedNicholsAlgebra_of_cartanA11_ne_sq_one
        (q₀₀ := lam) (q₀₁ := lam⁻¹) (q₁₀ := lam⁻¹) hli hsq_ne (by field_simp [hlam0])
        (hbr hv₀_wt hgv₀)
        (hbr hv₁_wt (by
          rw [hmul_smul, hginv_t, ← hmul_smul, hgv₀, single_one_smul_smul]))
        (hbr hv₀_wt (by
          rw [hmul_smul, hg_t, ← hmul_smul, hginv_v₀, single_one_smul_smul]))
        (hbr hv₁_wt hginv_v₀)
  · intro hfin; have := hfin
    exact hfinW (finite_of_injective_alg
      ((BraidedNicholsAlgebra.ι K _).comp (InducedYDModule.lsingle ρ x₀))
      (BraidedNicholsAlgebra.ι_injective.comp (RackModuleBraidedSpace.lsingle_injective x₀)))

/-- Over a char-`0` field, for any `g` of odd finite order and any nontrivial `W`, the constant
`-id_W` cocycle on `conjClass G g` is not cohomologous to any centralizer cocycle. -/
theorem not_isCohomologousToCentralizerCocycle_neg_of_odd_orderOf [CharZero K] {W : Type w}
    [AddCommGroup W] [Module K W] [Nontrivial W] {g : G} (hodd : Odd (orderOf g)) :
    ¬ IsCohomologousToCentralizerCocycle g
        (fun (_ _ : conjClass G g) ↦ LinearEquiv.neg K (M := W)) := by
  rintro ⟨ρ, φ, hq⟩
  let x₀ : conjClass G g := ⟨g, self_mem_conjClass g⟩
  let gC : Subgroup.centralizer ({g} : Set G) :=
    ⟨g, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by rw [Set.mem_singleton_iff.mp hm]⟩
  have hdiag : LinearEquiv.neg K (M := W) = (φ x₀).symm.trans ((ρ gC).trans (φ x₀)) := by
    simpa [Quandle.fix, show conjCocycle ρ x₀ x₀ = ρ gC from
      congrArg ρ (Subtype.ext (conjCocycleAux_self g))] using hq x₀ x₀
  have hpow : ∀ n : ℕ, (LinearEquiv.neg K (M := W)) ^ n =
      (φ x₀).symm.trans ((ρ (gC ^ n)).trans (φ x₀)) := fun n ↦ by
    induction n with
    | zero => ext _; simp
    | succ k ih => rw [pow_succ', ih, hdiag, pow_succ', map_mul]; ext _; simp
  rcases hodd with ⟨k, hk⟩
  have heq : LinearEquiv.neg K (M := W) = LinearEquiv.refl K W := by
    have hp := hpow (orderOf g)
    have hsq : (LinearEquiv.neg K (M := W)) ^ 2 = 1 := by ext _; simp [sq]
    rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul, ← hk, show gC ^ orderOf g = 1 from
      Subtype.ext (by simp [gC, pow_orderOf_eq_one]), map_one] at hp
    exact hp.trans (by ext _; simp)
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  have hw : -w₀ = w₀ := by simpa using LinearEquiv.congr_fun heq w₀
  exact hw₀ ((smul_eq_zero.mp (by rw [two_smul]; nth_rw 1 [← hw]; exact neg_add_cancel w₀ :
    (2 : K) • w₀ = 0)).resolve_left two_ne_zero)
end InducedTransfersAndObstructions

end NicholsAlgebra
