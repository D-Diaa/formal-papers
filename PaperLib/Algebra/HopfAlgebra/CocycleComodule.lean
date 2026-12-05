module

public import PaperLib.Algebra.Bialgebra.ComoduleAlgebra
public import PaperLib.Algebra.HopfAlgebra.TwoCocycle

import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Right Comodule-Algebra Deformations by Hopf $2$-Cocycles

Over a commutative semiring $R$, an $R$-bialgebra $K$, a normalized Hopf $2$-cocycle
$\sigma \in Z^2(K, R)$ (`HopfAlgebra.TwoCocycle R K`), and a right $K$-comodule algebra $A$
(`TauCeti.ComoduleAlgebra R K A`), this module develops the Doi–Takeuchi one-sided right
comodule-algebra deformation $A_\sigma$:

- `TauCeti.ComoduleAlgebra.CocycleDeform σ A`: carrier keeping the underlying $R$-module and
  right coaction of $A$ (viewed as a right $K^\sigma$-coaction via
  `HopfAlgebra.CocycleDeform.coalgEquiv σ`) and deforming the product via
  $a \cdot_\sigma b = \sum a_0 b_0\, \sigma^{-1}(a_1, b_1)$.
- `Semiring`, `Ring` (when `Ring A`), `Algebra R`, `TauCeti.Comodule`, and
  `TauCeti.ComoduleAlgebra R (HopfAlgebra.CocycleDeform σ) (CocycleDeform σ A)` instances on
  `CocycleDeform σ A`.
- Regular right comodule-algebra deformation $F_\sigma(K) = K_\sigma$
  (`TauCeti.ComoduleAlgebra.CocycleDeform σ K`) with explicit Sweedler product formula
  $x \cdot_\sigma y = \sum x_1 y_1\, \sigma^{-1}(x_2, y_2)$.
- Functoriality on equivariant comodule-algebra homomorphisms and equivalences:
  `TauCeti.ComoduleAlgebra.Hom.cocycleDeform`, the canonical bijection
  `TauCeti.ComoduleAlgebra.Hom.cocycleDeformEquiv`, and
  `TauCeti.ComoduleAlgebra.Equiv.cocycleDeform`, together with `[Nontrivial]` witnesses.

## Main declarations

- `TauCeti.ComoduleAlgebra.CocycleDeform`, `TauCeti.ComoduleAlgebra.CocycleDeform.equiv`,
  `TauCeti.ComoduleAlgebra.CocycleDeform.linearEquiv`,
  `TauCeti.ComoduleAlgebra.CocycleDeform.deformedMulMap`,
  `TauCeti.ComoduleAlgebra.CocycleDeform.instSemiring`,
  `TauCeti.ComoduleAlgebra.CocycleDeform.instRing`,
  `TauCeti.ComoduleAlgebra.CocycleDeform.instAlgebra`,
  `TauCeti.ComoduleAlgebra.CocycleDeform.instComodule`,
  `TauCeti.ComoduleAlgebra.CocycleDeform.instComoduleAlgebra`,
  `TauCeti.ComoduleAlgebra.CocycleDeform.ofDeform_mul_self_repr`.
- `TauCeti.ComoduleAlgebra.Hom.cocycleDeform`,
  `TauCeti.ComoduleAlgebra.Hom.cocycleDeformEquiv`,
  `TauCeti.ComoduleAlgebra.Equiv.cocycleDeform`.
-/

@[expose] public section

open scoped Coalgebra TensorProduct
open Coalgebra HopfAlgebra

namespace TauCeti.ComoduleAlgebra

/-- Carrier wrapper for the right comodule-algebra deformation $A_\sigma$ of a right $K$-comodule
algebra $A$ by a normalized Hopf $2$-cocycle `σ : HopfAlgebra.TwoCocycle R K`. It keeps the
underlying $R$-module and right coaction of $A$ and deforms multiplication via
$a \cdot_\sigma b = \sum a_0 b_0\, \sigma^{-1}(a_1, b_1)$. -/
structure CocycleDeform {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]
    (σ : HopfAlgebra.TwoCocycle R K) (A : Type*) where
  /-- Wrap an element of `A` into `CocycleDeform σ A`. -/
  toDeform ::
  /-- Unwrap an element of `CocycleDeform σ A` back into `A`. -/
  ofDeform : A

namespace CocycleDeform

section Basic

variable {R K A : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]
variable {σ : HopfAlgebra.TwoCocycle R K}

/-- Two elements of `CocycleDeform σ A` are equal iff their unwrapped values in `A` agree. -/
@[ext]
theorem ext {x y : CocycleDeform σ A} (h : x.ofDeform = y.ofDeform) : x = y := by
  cases x; cases y; congr

/-- Canonical bijection `CocycleDeform σ A ≃ A`. -/
def equiv (σ : HopfAlgebra.TwoCocycle R K) (A : Type*) : CocycleDeform σ A ≃ A :=
  ⟨ofDeform, toDeform, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : CocycleDeform σ A) : equiv σ A x = x.ofDeform := rfl

@[simp, grind =] theorem equiv_symm_apply (x : A) : (equiv σ A).symm x = toDeform x := rfl

@[simp] theorem ofDeform_toDeform (x : A) : (toDeform (σ := σ) x).ofDeform = x := rfl

@[simp] theorem toDeform_ofDeform (x : CocycleDeform σ A) : toDeform x.ofDeform = x := rfl

@[simp, grind =] theorem ofDeform_inj {x y : CocycleDeform σ A} :
    x.ofDeform = y.ofDeform ↔ x = y :=
  (equiv σ A).injective.eq_iff

instance instNontrivial [Nontrivial A] : Nontrivial (CocycleDeform σ A) := (equiv σ A).nontrivial

instance instSubsingleton [Subsingleton A] : Subsingleton (CocycleDeform σ A) :=
  (equiv σ A).subsingleton

instance instUnique [Unique A] : Unique (CocycleDeform σ A) := (equiv σ A).unique

instance instDecidableEq [DecidableEq A] : DecidableEq (CocycleDeform σ A) :=
  (equiv σ A).decidableEq

/-- Unchanged `AddCommMonoid` structure on `CocycleDeform σ A`. -/
instance instAddCommMonoid [AddCommMonoid A] : AddCommMonoid (CocycleDeform σ A) where
  zero := toDeform 0; add a b := toDeform (a.ofDeform + b.ofDeform)
  nsmul n a := toDeform (n • a.ofDeform)
  add_assoc a b c := ext (add_assoc a.ofDeform b.ofDeform c.ofDeform)
  zero_add a := ext (zero_add a.ofDeform); add_zero a := ext (add_zero a.ofDeform)
  nsmul_zero a := ext (zero_nsmul a.ofDeform); nsmul_succ n a := ext (succ_nsmul a.ofDeform n)
  add_comm a b := ext (add_comm a.ofDeform b.ofDeform)

/-- Unchanged `Module R` structure on `CocycleDeform σ A`. -/
instance instModule [AddCommMonoid A] [Module R A] : Module R (CocycleDeform σ A) where
  smul r a := toDeform (r • a.ofDeform)
  one_smul x := ext (one_smul R x.ofDeform); mul_smul r s x := ext (mul_smul r s x.ofDeform)
  smul_zero r := ext (smul_zero r); smul_add r x y := ext (smul_add r x.ofDeform y.ofDeform)
  add_smul r s x := ext (add_smul r s x.ofDeform); zero_smul x := ext (zero_smul R x.ofDeform)

/-- Canonical `R`-linear equivalence `CocycleDeform σ A ≃ₗ[R] A`. -/
def linearEquiv (σ : HopfAlgebra.TwoCocycle R K) (A : Type*) [AddCommMonoid A] [Module R A] :
    CocycleDeform σ A ≃ₗ[R] A :=
  { equiv σ A with map_add' _ _ := rfl, map_smul' _ _ := rfl }

section AddCommMonoid

variable [AddCommMonoid A]

@[simp, grind =] theorem toDeform_zero : toDeform (σ := σ) (0 : A) = 0 := rfl

@[simp, grind =] theorem ofDeform_zero : (0 : CocycleDeform σ A).ofDeform = 0 := rfl

@[simp, grind =] theorem toDeform_add (a b : A) :
    toDeform (σ := σ) (a + b) = toDeform a + toDeform b := rfl

@[simp, grind =] theorem ofDeform_add (a b : CocycleDeform σ A) :
    (a + b).ofDeform = a.ofDeform + b.ofDeform := rfl

/-- Unwrapping commutes with finite sums in `CocycleDeform σ A`. -/
@[simp, grind =]
theorem ofDeform_sum {ι : Type*} (s : Finset ι) (f : ι → CocycleDeform σ A) :
    (∑ i ∈ s, f i).ofDeform = ∑ i ∈ s, (f i).ofDeform :=
  map_sum ({ toFun := ofDeform, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    CocycleDeform σ A →+ A) f s

/-- Wrapping commutes with finite sums into `CocycleDeform σ A`. -/
@[simp, grind =]
theorem toDeform_sum {ι : Type*} (s : Finset ι) (f : ι → A) :
    toDeform (σ := σ) (∑ i ∈ s, f i) = ∑ i ∈ s, toDeform (f i) :=
  ext (by simp)

variable [Module R A]

@[simp, grind =] theorem toDeform_smul (r : R) (a : A) :
    toDeform (σ := σ) (r • a) = r • toDeform a := rfl

@[simp, grind =] theorem ofDeform_smul (r : R) (a : CocycleDeform σ A) :
    (r • a).ofDeform = r • a.ofDeform := rfl

@[simp, grind =] theorem linearEquiv_apply (x : CocycleDeform σ A) :
    linearEquiv σ A x = x.ofDeform := rfl

@[simp, grind =] theorem linearEquiv_symm_apply (x : A) :
    (linearEquiv σ A).symm x = toDeform x := rfl

end AddCommMonoid

end Basic

/-! ### Right `K^σ`-comodule structure on `CocycleDeform σ A` -/

section Comodule

variable {R K A : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]
variable [AddCommMonoid A] [Module R A] [Comodule R K A] {σ : HopfAlgebra.TwoCocycle R K}

/-- Transported right `HopfAlgebra.CocycleDeform σ`-comodule structure on `CocycleDeform σ A`,
having the same underlying coaction as `A` modulo `linearEquiv`. -/
noncomputable instance instComodule :
    Comodule R (HopfAlgebra.CocycleDeform σ) (CocycleDeform σ A) where
  coact :=
    TensorProduct.map (linearEquiv σ A).symm.toLinearMap
      (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap ∘ₗ
    Comodule.coact (R := R) (C := K) (M := A) ∘ₗ
    (linearEquiv σ A).toLinearMap
  coassoc := by
    have hcompA : (linearEquiv σ A).toLinearMap ∘ₗ (linearEquiv σ A).symm.toLinearMap =
        LinearMap.id := LinearMap.ext fun _ ↦ rfl
    have hcompK : (HopfAlgebra.CocycleDeform.linearEquiv σ).toLinearMap ∘ₗ
        (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun _ ↦ rfl
    let eA : A →ₗ[R] CocycleDeform σ A := (linearEquiv σ A).symm.toLinearMap
    let eK : K →ₗ[R] HopfAlgebra.CocycleDeform σ :=
      (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap
    refine LinearMap.ext fun x ↦ ?_
    have hco := Comodule.coassoc_apply (R := R) (C := K) (M := A) x.ofDeform
    have hmap := congrArg (TensorProduct.map eA (TensorProduct.map eK eK)) hco
    refine Eq.trans ?_ (hmap.trans ?_)
    · change (TensorProduct.assoc R (CocycleDeform σ A) (HopfAlgebra.CocycleDeform σ)
          (HopfAlgebra.CocycleDeform σ))
        ((TensorProduct.map eA eK ∘ₗ Comodule.coact ∘ₗ (linearEquiv σ A).toLinearMap).rTensor _
          (TensorProduct.map eA eK (Comodule.coact x.ofDeform))) = _
      have hnat : ∀ t : A ⊗[R] K,
          (TensorProduct.assoc R (CocycleDeform σ A) (HopfAlgebra.CocycleDeform σ)
              (HopfAlgebra.CocycleDeform σ))
            ((TensorProduct.map eA eK ∘ₗ Comodule.coact ∘ₗ (linearEquiv σ A).toLinearMap).rTensor _
              (TensorProduct.map eA eK t)) =
            TensorProduct.map eA (TensorProduct.map eK eK)
              (TensorProduct.assoc R A K K (Comodule.coact.rTensor K t)) := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul a k =>
          simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.comp_apply,
            LinearEquiv.coe_coe, linearEquiv_apply]
          change (TensorProduct.assoc R (CocycleDeform σ A) (HopfAlgebra.CocycleDeform σ)
              (HopfAlgebra.CocycleDeform σ))
            (TensorProduct.map eA eK (Comodule.coact (R := R) (C := K) a) ⊗ₜ[R] eK k) =
            TensorProduct.map eA (TensorProduct.map eK eK)
              (TensorProduct.assoc R A K K (Comodule.coact (R := R) (C := K) a ⊗ₜ[R] k))
          induction Comodule.coact (R := R) (C := K) a using TensorProduct.inductionOn with
          | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
          | tmul a' k' => simp [eA, eK]
      exact hnat (Comodule.coact x.ofDeform)
    · change TensorProduct.map eA (TensorProduct.map eK eK)
          (Coalgebra.comul.lTensor A (Comodule.coact x.ofDeform)) =
        (Coalgebra.comul (R := R) (A := HopfAlgebra.CocycleDeform σ)).lTensor (CocycleDeform σ A)
          (TensorProduct.map eA eK (Comodule.coact x.ofDeform))
      have hnat : ∀ t : A ⊗[R] K,
          TensorProduct.map eA (TensorProduct.map eK eK) (Coalgebra.comul.lTensor A t) =
            (Coalgebra.comul (R := R) (A := HopfAlgebra.CocycleDeform σ)).lTensor
              (CocycleDeform σ A) (TensorProduct.map eA eK t) := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul a k =>
          simp only [LinearMap.lTensor_tmul, TensorProduct.map_tmul]
          rfl
      exact hnat (Comodule.coact x.ofDeform)
  lTensor_counit_comp_coact := by
    refine LinearMap.ext fun x ↦ ?_
    change (Coalgebra.counit (R := R) (A := HopfAlgebra.CocycleDeform σ)).lTensor
        (CocycleDeform σ A)
      (TensorProduct.map (linearEquiv σ A).symm.toLinearMap
        (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap
        (Comodule.coact x.ofDeform)) = x ⊗ₜ[R] 1
    have hnat : ∀ t : A ⊗[R] K,
        (Coalgebra.counit (R := R) (A := HopfAlgebra.CocycleDeform σ)).lTensor (CocycleDeform σ A)
          (TensorProduct.map (linearEquiv σ A).symm.toLinearMap
            (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap t) =
        TensorProduct.map (linearEquiv σ A).symm.toLinearMap LinearMap.id
          ((Coalgebra.counit (R := R) (A := K)).lTensor A t) := fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul a k => simp [TensorProduct.map_tmul, LinearMap.lTensor_tmul]
    rw [hnat, Comodule.lTensor_counit_coact, TensorProduct.map_tmul]
    rfl

/-- Unfolding of the right coaction on `CocycleDeform σ A`. -/
theorem coact_apply (x : CocycleDeform σ A) :
    Comodule.coact (R := R) (C := HopfAlgebra.CocycleDeform σ) x =
      TensorProduct.map (linearEquiv σ A).symm.toLinearMap
        (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap
        (Comodule.coact (R := R) (C := K) x.ofDeform) := rfl

end Comodule

/-! ### Deformed product and right comodule-algebra structure on `CocycleDeform σ A` -/

section DeformedAlgebra

variable {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]

/-- Basis-free deformed multiplication bilinear map on `A ⊗[R] A →ₗ[R] A`:
$a \otimes b \mapsto \sum \sigma^{-1}(a_1, b_1) \cdot (a_0 b_0)$. -/
noncomputable def deformedMulMap (σ : HopfAlgebra.TwoCocycle R K) (A : Type*)
    [Semiring A] [Algebra R A] [ComoduleAlgebra R K A] : A ⊗[R] A →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mul' R A) σ.inv ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A K A K).toLinearMap ∘ₗ
    TensorProduct.map (Comodule.coact (R := R) (C := K) (M := A))
      (Comodule.coact (R := R) (C := K) (M := A))

variable {A : Type*} [Semiring A] [Algebra R A] [ComoduleAlgebra R K A]

/-- Definitional unfolding of `TauCeti.ComoduleAlgebra.CocycleDeform.deformedMulMap`. -/
theorem deformedMulMap_def (σ : HopfAlgebra.TwoCocycle R K) :
    deformedMulMap σ A =
      (TensorProduct.rid R A).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.mul' R A) σ.inv ∘ₗ
        (TensorProduct.tensorTensorTensorComm R A K A K).toLinearMap ∘ₗ
        TensorProduct.map (Comodule.coact (R := R) (C := K) (M := A))
          (Comodule.coact (R := R) (C := K) (M := A)) := rfl

/-- Evaluation helper for contracting `(A ⊗ K) ⊗ (A ⊗ K)` via `mul' ⊗ f`. -/
private noncomputable def contractPair (f : K ⊗[R] K →ₗ[R] R) :
    (A ⊗[R] K) ⊗[R] (A ⊗[R] K) →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mul' R A) f ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A K A K).toLinearMap

omit [ComoduleAlgebra R K A] in
private lemma contractPair_tmul (f : K ⊗[R] K →ₗ[R] R) (a b : A) (k l : K) :
    contractPair (R := R) f ((a ⊗ₜ[R] k) ⊗ₜ[R] (b ⊗ₜ[R] l)) = f (k ⊗ₜ[R] l) • (a * b) := by
  simp [contractPair]

private lemma deformedMulMap_eq_contractPair (σ : HopfAlgebra.TwoCocycle R K) (a b : A) :
    deformedMulMap σ A (a ⊗ₜ[R] b) =
      contractPair (R := R) σ.inv
        (Comodule.coact (R := R) (C := K) a ⊗ₜ[R] Comodule.coact (R := R) (C := K) b) := rfl

/-- Left unit law `deformedMulMap σ A (1 ⊗ₜ a) = a`. -/
@[simp, grind =]
theorem deformedMulMap_one_tmul (σ : HopfAlgebra.TwoCocycle R K) (a : A) :
    deformedMulMap σ A (1 ⊗ₜ[R] a) = a := by
  rw [deformedMulMap_eq_contractPair, ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def]
  have h : ∀ t : A ⊗[R] K,
      contractPair (R := R) σ.inv ((1 ⊗ₜ[R] (1 : K)) ⊗ₜ[R] t) =
        (TensorProduct.rid R A) ((Coalgebra.counit (R := R) (A := K)).lTensor A t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
    | tmul b k =>
      rw [contractPair_tmul, one_mul, σ.inv_one_left, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul]
  rw [h, Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]

/-- Right unit law `deformedMulMap σ A (a ⊗ₜ 1) = a`. -/
@[simp, grind =]
theorem deformedMulMap_tmul_one (σ : HopfAlgebra.TwoCocycle R K) (a : A) :
    deformedMulMap σ A (a ⊗ₜ[R] 1) = a := by
  rw [deformedMulMap_eq_contractPair, ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def]
  have h : ∀ t : A ⊗[R] K,
      contractPair (R := R) σ.inv (t ⊗ₜ[R] (1 ⊗ₜ[R] (1 : K))) =
        (TensorProduct.rid R A) ((Coalgebra.counit (R := R) (A := K)).lTensor A t) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
    | tmul b k =>
      rw [contractPair_tmul, mul_one, σ.inv_one_right, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul]
  rw [h, Comodule.lTensor_counit_coact, TensorProduct.rid_tmul, one_smul]

/-- Helper expressing `coact (contractPair f (u ⊗ₜ v))` in terms of `comul` and `coact`. -/
private lemma coact_contractPair (f : K ⊗[R] K →ₗ[R] R) (u v : A ⊗[R] K) :
    Comodule.coact (R := R) (C := K) (contractPair (R := R) f (u ⊗ₜ[R] v)) =
      (TensorProduct.rid R (A ⊗[R] K)).toLinearMap
        (TensorProduct.map (LinearMap.mul' R (A ⊗[R] K)) f
          ((TensorProduct.tensorTensorTensorComm R (A ⊗[R] K) K (A ⊗[R] K) K)
            ((Comodule.coact (R := R) (C := K) (M := A)).rTensor K u ⊗ₜ[R]
              (Comodule.coact (R := R) (C := K) (M := A)).rTensor K v))) := by
  induction u using TensorProduct.inductionOn with
  | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
  | tmul a k =>
    induction v using TensorProduct.inductionOn with
    | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul b l =>
      rw [contractPair_tmul, map_smul, ComoduleAlgebra.coact_mul]
      simp only [LinearMap.rTensor_tmul, TensorProduct.tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul]

/-- Basis-free LHS of the inverse $2$-cocycle identity on `(K ⊗[R] K) ⊗[R] K`. -/
private noncomputable def invCocycleLHS (σ : HopfAlgebra.TwoCocycle R K) :
    (K ⊗[R] K) ⊗[R] K →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ
    TensorProduct.map (σ.inv ∘ₗ (LinearMap.mul' R K).rTensor K) σ.inv ∘ₗ
    (TensorProduct.assoc R (K ⊗[R] K) K (K ⊗[R] K)).symm.toLinearMap ∘ₗ
    (TensorProduct.comm R (K ⊗[R] K) K).toLinearMap.lTensor (K ⊗[R] K) ∘ₗ
    (TensorProduct.assoc R (K ⊗[R] K) (K ⊗[R] K) K).toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := K ⊗[R] K)).rTensor K

/-- Basis-free RHS of the inverse $2$-cocycle identity on `(K ⊗[R] K) ⊗[R] K`. -/
private noncomputable def invCocycleRHS (σ : HopfAlgebra.TwoCocycle R K) :
    (K ⊗[R] K) ⊗[R] K →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ
    TensorProduct.map (σ.inv ∘ₗ (LinearMap.mul' R K).lTensor K) σ.inv ∘ₗ
    (TensorProduct.assoc R K (K ⊗[R] K) (K ⊗[R] K)).symm.toLinearMap ∘ₗ
    (Coalgebra.comul (R := R) (A := K ⊗[R] K)).lTensor K ∘ₗ
    (TensorProduct.assoc R K K K).toLinearMap

private lemma invCocycleLHS_eq_RHS (σ : HopfAlgebra.TwoCocycle R K) :
    invCocycleLHS (R := R) σ = invCocycleRHS (R := R) σ := by
  refine TensorProduct.ext_threefold fun x y z ↦ ?_
  have hL : invCocycleLHS (R := R) σ ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R y).index,
        σ.inv (((ℛ R x).left i * (ℛ R y).left j) ⊗ₜ[R] z) *
          σ.inv ((ℛ R x).right i ⊗ₜ[R] (ℛ R y).right j) := by
    rw [invCocycleLHS, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      ← ((ℛ R x).tmul (ℛ R y)).eq]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
      TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      Finset.sum_product]
  have hR : invCocycleRHS (R := R) σ ((x ⊗ₜ[R] y) ⊗ₜ[R] z) =
      ∑ i ∈ (ℛ R y).index, ∑ j ∈ (ℛ R z).index,
        σ.inv (x ⊗ₜ[R] ((ℛ R y).left i * (ℛ R z).left j)) *
          σ.inv ((ℛ R y).right i ⊗ₜ[R] (ℛ R z).right j) := by
    rw [invCocycleRHS, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    change LinearMap.mul' R R
        (TensorProduct.map (σ.inv ∘ₗ (LinearMap.mul' R K).lTensor K) σ.inv
          ((TensorProduct.assoc R K (K ⊗[R] K) (K ⊗[R] K)).symm
            ((Coalgebra.comul (R := R) (A := K ⊗[R] K)).lTensor K (x ⊗ₜ[R] (y ⊗ₜ[R] z))))) = _
    rw [LinearMap.lTensor_tmul, ← ((ℛ R y).tmul (ℛ R z)).eq]
    simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left, Coalgebra.Repr.tmul_right,
      TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul,
      LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.mul'_apply, Finset.sum_product]
  rw [hL, hR]
  exact σ.inv_cocycle_apply (ℛ R x) (ℛ R y) (ℛ R z)

/-- Trilinear contraction
`((a₀ ⊗ k) ⊗ (b₀ ⊗ l)) ⊗ (c₀ ⊗ m) ↦ f ((k ⊗ l) ⊗ m) • ((a₀ * b₀) * c₀)`. -/
private noncomputable def contractTriple (f : (K ⊗[R] K) ⊗[R] K →ₗ[R] R) :
    ((A ⊗[R] K) ⊗[R] (A ⊗[R] K)) ⊗[R] (A ⊗[R] K) →ₗ[R] A :=
  (TensorProduct.rid R A).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.mul' R A ∘ₗ (LinearMap.mul' R A).rTensor A) f ∘ₗ
    (TensorProduct.tensorTensorTensorComm R (A ⊗[R] A) (K ⊗[R] K) A K).toLinearMap ∘ₗ
    (TensorProduct.tensorTensorTensorComm R A K A K).toLinearMap.rTensor (A ⊗[R] K)

omit [ComoduleAlgebra R K A] in
private lemma contractTriple_tmul (f : (K ⊗[R] K) ⊗[R] K →ₗ[R] R)
    (a b c : A) (k l m : K) :
    contractTriple (R := R) f (((a ⊗ₜ[R] k) ⊗ₜ[R] (b ⊗ₜ[R] l)) ⊗ₜ[R] (c ⊗ₜ[R] m)) =
      f ((k ⊗ₜ[R] l) ⊗ₜ[R] m) • ((a * b) * c) := by
  simp [contractTriple]

/-- Associativity of the one-sided deformed product `deformedMulMap σ A`. -/
theorem deformedMulMap_assoc (σ : HopfAlgebra.TwoCocycle R K) (a b c : A) :
    deformedMulMap σ A (deformedMulMap σ A (a ⊗ₜ[R] b) ⊗ₜ[R] c) =
      deformedMulMap σ A (a ⊗ₜ[R] deformedMulMap σ A (b ⊗ₜ[R] c)) := by
  have hLHS : deformedMulMap σ A (deformedMulMap σ A (a ⊗ₜ[R] b) ⊗ₜ[R] c) =
      contractTriple (R := R) (invCocycleLHS (R := R) σ)
        (((Comodule.coact (R := R) (C := K) a) ⊗ₜ[R] (Comodule.coact (R := R) (C := K) b)) ⊗ₜ[R]
          (Comodule.coact (R := R) (C := K) c)) := by
    rw [deformedMulMap_eq_contractPair, deformedMulMap_eq_contractPair, coact_contractPair]
    have hco : ∀ x : A, (Comodule.coact (R := R) (C := K) (M := A)).rTensor K
          (Comodule.coact (R := R) (C := K) x) =
        (TensorProduct.assoc R A K K).symm
          (Coalgebra.comul.lTensor A (Comodule.coact (R := R) (C := K) x)) := fun x ↦ by
      rw [← Comodule.coassoc_apply, LinearEquiv.symm_apply_apply]
    rw [hco a, hco b]
    have hgen : ∀ u v w : A ⊗[R] K,
        contractPair (R := R) σ.inv
          (((TensorProduct.rid R (A ⊗[R] K)).toLinearMap
            (TensorProduct.map (LinearMap.mul' R (A ⊗[R] K)) σ.inv
              ((TensorProduct.tensorTensorTensorComm R (A ⊗[R] K) K (A ⊗[R] K) K)
                ((TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A u) ⊗ₜ[R]
                  (TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A v))))) ⊗ₜ[R] w) =
        contractTriple (R := R) (invCocycleLHS (R := R) σ) ((u ⊗ₜ[R] v) ⊗ₜ[R] w) := fun u v w ↦ by
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
      | tmul a₀ k =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, TensorProduct.add_tmul,
            h₁, h₂]
        | tmul b₀ l =>
          induction w using TensorProduct.inductionOn with
          | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
          | tmul c₀ m =>
            rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← (ℛ R k).eq, ← (ℛ R l).eq,
              TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum, map_sum,
              TensorProduct.sum_tmul, map_sum, map_sum, map_sum, TensorProduct.sum_tmul, map_sum,
              contractTriple_tmul]
            have hL : invCocycleLHS (R := R) σ ((k ⊗ₜ[R] l) ⊗ₜ[R] m) =
                ∑ i ∈ (ℛ R k).index, ∑ j ∈ (ℛ R l).index,
                  σ.inv (((ℛ R k).left i * (ℛ R l).left j) ⊗ₜ[R] m) *
                    σ.inv ((ℛ R k).right i ⊗ₜ[R] (ℛ R l).right j) := by
              rw [invCocycleLHS, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
                ← ((ℛ R k).tmul (ℛ R l)).eq]
              simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
                Coalgebra.Repr.tmul_right, TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe,
                TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.comm_tmul,
                TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
                LinearMap.rTensor_tmul, LinearMap.mul'_apply, Finset.sum_product]
            rw [hL, Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.tmul_sum, map_sum, map_sum, map_sum, TensorProduct.sum_tmul, map_sum,
              Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [TensorProduct.assoc_symm_tmul, TensorProduct.tensorTensorTensorComm_tmul,
              TensorProduct.map_tmul, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul,
              LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.smul_tmul',
              contractPair_tmul, smul_mul_assoc, smul_smul]
    exact hgen ..
  have hRHS : deformedMulMap σ A (a ⊗ₜ[R] deformedMulMap σ A (b ⊗ₜ[R] c)) =
      contractTriple (R := R) (invCocycleRHS (R := R) σ)
        (((Comodule.coact (R := R) (C := K) a) ⊗ₜ[R] (Comodule.coact (R := R) (C := K) b)) ⊗ₜ[R]
          (Comodule.coact (R := R) (C := K) c)) := by
    rw [deformedMulMap_eq_contractPair, deformedMulMap_eq_contractPair, coact_contractPair]
    have hco : ∀ x : A, (Comodule.coact (R := R) (C := K) (M := A)).rTensor K
          (Comodule.coact (R := R) (C := K) x) =
        (TensorProduct.assoc R A K K).symm
          (Coalgebra.comul.lTensor A (Comodule.coact (R := R) (C := K) x)) := fun x ↦ by
      rw [← Comodule.coassoc_apply, LinearEquiv.symm_apply_apply]
    rw [hco b, hco c]
    have hgen : ∀ u v w : A ⊗[R] K,
        contractPair (R := R) σ.inv
          (u ⊗ₜ[R] ((TensorProduct.rid R (A ⊗[R] K)).toLinearMap
            (TensorProduct.map (LinearMap.mul' R (A ⊗[R] K)) σ.inv
              ((TensorProduct.tensorTensorTensorComm R (A ⊗[R] K) K (A ⊗[R] K) K)
                ((TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A v) ⊗ₜ[R]
                  (TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A w)))))) =
        contractTriple (R := R) (invCocycleRHS (R := R) σ) ((u ⊗ₜ[R] v) ⊗ₜ[R] w) := fun u v w ↦ by
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul a₀ k =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
            h₁, h₂]
        | tmul b₀ l =>
          induction w using TensorProduct.inductionOn with
          | add w₁ w₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
          | tmul c₀ m =>
            rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← (ℛ R l).eq, ← (ℛ R m).eq,
              TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum, map_sum,
              TensorProduct.sum_tmul, map_sum, map_sum, map_sum, TensorProduct.tmul_sum, map_sum,
              contractTriple_tmul]
            have hR : invCocycleRHS (R := R) σ ((k ⊗ₜ[R] l) ⊗ₜ[R] m) =
                ∑ i ∈ (ℛ R l).index, ∑ j ∈ (ℛ R m).index,
                  σ.inv (k ⊗ₜ[R] ((ℛ R l).left i * (ℛ R m).left j)) *
                    σ.inv ((ℛ R l).right i ⊗ₜ[R] (ℛ R m).right j) := by
              rw [invCocycleRHS, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
                LinearMap.comp_apply, LinearEquiv.coe_coe]
              change LinearMap.mul' R R
                  (TensorProduct.map (σ.inv ∘ₗ (LinearMap.mul' R K).lTensor K) σ.inv
                    ((TensorProduct.assoc R K (K ⊗[R] K) (K ⊗[R] K)).symm
                      ((Coalgebra.comul (R := R) (A := K ⊗[R] K)).lTensor K
                        (k ⊗ₜ[R] (l ⊗ₜ[R] m))))) = _
              rw [LinearMap.lTensor_tmul, ← ((ℛ R l).tmul (ℛ R m)).eq]
              simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
                Coalgebra.Repr.tmul_right, TensorProduct.tmul_sum, map_sum,
                TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.comp_apply,
                LinearMap.lTensor_tmul, LinearMap.mul'_apply, Finset.sum_product]
            rw [hR, Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [TensorProduct.tmul_sum, map_sum, map_sum, map_sum, TensorProduct.tmul_sum, map_sum,
              Finset.sum_smul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [TensorProduct.assoc_symm_tmul, TensorProduct.tensorTensorTensorComm_tmul,
              TensorProduct.map_tmul, LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul,
              LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.tmul_smul, map_smul,
              contractPair_tmul, smul_smul, mul_comm, mul_assoc]
    exact hgen ..
  rw [hLHS, hRHS, invCocycleLHS_eq_RHS]

/-- `Semiring` structure on `CocycleDeform σ A` with deformed product
$a \cdot_\sigma b = \sum a_0 b_0\, \sigma^{-1}(a_1, b_1)$. -/
noncomputable instance instSemiring {σ : HopfAlgebra.TwoCocycle R K} :
    Semiring (CocycleDeform σ A) where
  __ := instAddCommMonoid
  one := toDeform 1
  mul a b := toDeform (deformedMulMap σ A (a.ofDeform ⊗ₜ[R] b.ofDeform))
  mul_assoc a b c := ext (deformedMulMap_assoc σ a.ofDeform b.ofDeform c.ofDeform)
  one_mul a := ext (deformedMulMap_one_tmul σ a.ofDeform)
  mul_one a := ext (deformedMulMap_tmul_one σ a.ofDeform)
  zero_mul a := ext (by change deformedMulMap σ A (0 ⊗ₜ[R] a.ofDeform) = 0; simp)
  mul_zero a := ext (by change deformedMulMap σ A (a.ofDeform ⊗ₜ[R] 0) = 0; simp)
  left_distrib a b c := ext (by
    change deformedMulMap σ A (a.ofDeform ⊗ₜ[R] (b.ofDeform + c.ofDeform)) =
      deformedMulMap σ A (a.ofDeform ⊗ₜ[R] b.ofDeform) +
        deformedMulMap σ A (a.ofDeform ⊗ₜ[R] c.ofDeform)
    rw [TensorProduct.tmul_add, map_add])
  right_distrib a b c := ext (by
    change deformedMulMap σ A ((a.ofDeform + b.ofDeform) ⊗ₜ[R] c.ofDeform) =
      deformedMulMap σ A (a.ofDeform ⊗ₜ[R] c.ofDeform) +
        deformedMulMap σ A (b.ofDeform ⊗ₜ[R] c.ofDeform)
    rw [TensorProduct.add_tmul, map_add])

variable {σ : HopfAlgebra.TwoCocycle R K}

@[simp, grind =] theorem toDeform_one : toDeform (σ := σ) (1 : A) = 1 := rfl

@[simp, grind =] theorem ofDeform_one : (1 : CocycleDeform σ A).ofDeform = 1 := rfl

@[simp, grind =] theorem ofDeform_mul (a b : CocycleDeform σ A) :
    (a * b).ofDeform = deformedMulMap σ A (a.ofDeform ⊗ₜ[R] b.ofDeform) := rfl

/-- `Algebra R` structure on `CocycleDeform σ A` compatible definitionally with `instModule`. -/
noncomputable instance instAlgebra : Algebra R (CocycleDeform σ A) where
  smul r x := r • x
  algebraMap :=
    { toFun := fun r ↦ toDeform (algebraMap R A r)
      map_one' := ext (map_one (algebraMap R A))
      map_mul' := fun r s ↦ ext (by
        rw [ofDeform_toDeform, ofDeform_mul, ofDeform_toDeform, ofDeform_toDeform,
          Algebra.algebraMap_eq_smul_one r, ← TensorProduct.smul_tmul', map_smul,
          deformedMulMap_one_tmul, Algebra.smul_def, map_mul])
      map_zero' := ext (map_zero (algebraMap R A))
      map_add' := fun r s ↦ ext (map_add (algebraMap R A) r s) }
  commutes' r x := ext (by
    change deformedMulMap σ A (algebraMap R A r ⊗ₜ[R] x.ofDeform) =
      deformedMulMap σ A (x.ofDeform ⊗ₜ[R] algebraMap R A r)
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      map_smul, map_smul, deformedMulMap_one_tmul, deformedMulMap_tmul_one])
  smul_def' r x := ext (by
    rw [ofDeform_smul, ofDeform_mul]
    change r • x.ofDeform = deformedMulMap σ A (algebraMap R A r ⊗ₜ[R] x.ofDeform)
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul', map_smul,
      deformedMulMap_one_tmul])

@[simp, grind =] theorem ofDeform_algebraMap (r : R) :
    (algebraMap R (CocycleDeform σ A) r).ofDeform = algebraMap R A r := rfl

/-- Right `HopfAlgebra.CocycleDeform σ`-comodule-algebra structure on `CocycleDeform σ A`. -/
noncomputable instance instComoduleAlgebra :
    ComoduleAlgebra R (HopfAlgebra.CocycleDeform σ) (CocycleDeform σ A) where
  coact_one := by
    rw [coact_apply, ofDeform_one, ComoduleAlgebra.coact_one, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul]
    rfl
  coact_mul a b := by
    let eA : A →ₗ[R] CocycleDeform σ A := (linearEquiv σ A).symm.toLinearMap
    let eK : K →ₗ[R] HopfAlgebra.CocycleDeform σ :=
      (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap
    have hco : ∀ x : A, (Comodule.coact (R := R) (C := K) (M := A)).rTensor K
          (Comodule.coact (R := R) (C := K) x) =
        (TensorProduct.assoc R A K K).symm
          (Coalgebra.comul.lTensor A (Comodule.coact (R := R) (C := K) x)) := fun x ↦ by
      rw [← Comodule.coassoc_apply, LinearEquiv.symm_apply_apply]
    have hL : Comodule.coact (R := R) (C := HopfAlgebra.CocycleDeform σ) (a * b) =
        TensorProduct.map eA eK
          ((TensorProduct.rid R (A ⊗[R] K)).toLinearMap
            (TensorProduct.map (LinearMap.mul' R (A ⊗[R] K)) σ.inv
              ((TensorProduct.tensorTensorTensorComm R (A ⊗[R] K) K (A ⊗[R] K) K)
                ((TensorProduct.assoc R A K K).symm
                    (Coalgebra.comul.lTensor A (Comodule.coact (R := R) (C := K) a.ofDeform)) ⊗ₜ[R]
                  (TensorProduct.assoc R A K K).symm
                    (Coalgebra.comul.lTensor A
                      (Comodule.coact (R := R) (C := K) b.ofDeform)))))) := by
      rw [coact_apply, ofDeform_mul, deformedMulMap_eq_contractPair, coact_contractPair,
        hco a.ofDeform, hco b.ofDeform]
    have hR : Comodule.coact (R := R) (C := HopfAlgebra.CocycleDeform σ) a *
          Comodule.coact (R := R) (C := HopfAlgebra.CocycleDeform σ) b =
        (TensorProduct.map eA eK)
          ((TensorProduct.map (deformedMulMap σ A) (HopfAlgebra.CocycleDeform.deformedMulMap σ))
            ((TensorProduct.tensorTensorTensorComm R A K A K)
              (Comodule.coact (R := R) (C := K) a.ofDeform ⊗ₜ[R]
                Comodule.coact (R := R) (C := K) b.ofDeform))) := by
      rw [coact_apply, coact_apply]
      have hgen : ∀ u v : A ⊗[R] K,
          TensorProduct.map eA eK u * TensorProduct.map eA eK v =
            TensorProduct.map eA eK
              (TensorProduct.map (deformedMulMap σ A) (HopfAlgebra.CocycleDeform.deformedMulMap σ)
                (TensorProduct.tensorTensorTensorComm R A K A K (u ⊗ₜ[R] v))) := fun u v ↦ by
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => simp only [map_add, add_mul, TensorProduct.add_tmul, h₁, h₂]
        | tmul a₀ k =>
          induction v using TensorProduct.inductionOn with
          | add v₁ v₂ h₁ h₂ => simp only [map_add, mul_add, TensorProduct.tmul_add, h₁, h₂]
          | tmul b₀ l =>
            simp only [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              TensorProduct.tensorTensorTensorComm_tmul]; rfl
      exact hgen ..
    rw [hL, hR]
    congr 1
    -- Both sides act on `Comodule.coact a.ofDeform ⊗ₜ Comodule.coact b.ofDeform`; compare via
    -- `Comodule.coassoc` + `σ.sum_inv_mul`!
    have hpair : ∀ x y : A,
        (TensorProduct.map (deformedMulMap σ A) (HopfAlgebra.CocycleDeform.deformedMulMap σ))
          ((TensorProduct.tensorTensorTensorComm R A K A K)
            (Comodule.coact (R := R) (C := K) x ⊗ₜ[R] Comodule.coact (R := R) (C := K) y)) =
        (TensorProduct.rid R (A ⊗[R] K)).toLinearMap
          (TensorProduct.map (LinearMap.mul' R (A ⊗[R] K)) σ.inv
            ((TensorProduct.tensorTensorTensorComm R (A ⊗[R] K) K (A ⊗[R] K) K)
              ((TensorProduct.assoc R A K K).symm
                  (Coalgebra.comul.lTensor A (Comodule.coact (R := R) (C := K) x)) ⊗ₜ[R]
                (TensorProduct.assoc R A K K).symm
                  (Coalgebra.comul.lTensor A (Comodule.coact (R := R) (C := K) y))))) := by
      intro x y
      -- Define the linear map `Ψ : ((A ⊗ K) ⊗ K) ⊗ ((A ⊗ K) ⊗ K) → A ⊗ K` contracting the middle
      -- `(K, K)` via `σ.inv` and multiplying `(A ⊗ K, A ⊗ K)` via `mul' ⊗ deformedMulMap`:
      let Ψ : ((A ⊗[R] K) ⊗[R] K) ⊗[R] ((A ⊗[R] K) ⊗[R] K) →ₗ[R] A ⊗[R] K :=
        (TensorProduct.rid R (A ⊗[R] K)).toLinearMap ∘ₗ
          TensorProduct.map
            (TensorProduct.map (LinearMap.mul' R A) (HopfAlgebra.CocycleDeform.deformedMulMap σ) ∘ₗ
              (TensorProduct.tensorTensorTensorComm R A K A K).toLinearMap)
            σ.inv ∘ₗ
          (TensorProduct.tensorTensorTensorComm R (A ⊗[R] K) K (A ⊗[R] K) K).toLinearMap ∘ₗ
          TensorProduct.map
            ((TensorProduct.assoc R A K K).symm.toLinearMap ∘ₗ
              (TensorProduct.comm R K K).toLinearMap.lTensor A ∘ₗ
              (TensorProduct.assoc R A K K).toLinearMap)
            ((TensorProduct.assoc R A K K).symm.toLinearMap ∘ₗ
              (TensorProduct.comm R K K).toLinearMap.lTensor A ∘ₗ
              (TensorProduct.assoc R A K K).toLinearMap)
      have hΨ_tmul : ∀ (a₀ b₀ : A) (k₁ k₂ l₁ l₂ : K),
          Ψ (((a₀ ⊗ₜ[R] k₁) ⊗ₜ[R] k₂) ⊗ₜ[R] ((b₀ ⊗ₜ[R] l₁) ⊗ₜ[R] l₂)) =
            σ.inv (k₁ ⊗ₜ[R] l₁) • ((a₀ * b₀) ⊗ₜ[R]
              HopfAlgebra.CocycleDeform.deformedMulMap σ (k₂ ⊗ₜ[R] l₂)) :=
        fun a₀ b₀ k₁ k₂ l₁ l₂ ↦ by simp [Ψ]
      have hLHS_Ψ : (TensorProduct.map (deformedMulMap σ A)
            (HopfAlgebra.CocycleDeform.deformedMulMap σ))
          ((TensorProduct.tensorTensorTensorComm R A K A K)
            (Comodule.coact (R := R) (C := K) x ⊗ₜ[R] Comodule.coact (R := R) (C := K) y)) =
          Ψ ((Comodule.coact (R := R) (C := K) (M := A)).rTensor K
                (Comodule.coact (R := R) (C := K) x) ⊗ₜ[R]
              (Comodule.coact (R := R) (C := K) (M := A)).rTensor K
                (Comodule.coact (R := R) (C := K) y)) := by
        have hgen : ∀ u v : A ⊗[R] K,
            (TensorProduct.map (deformedMulMap σ A) (HopfAlgebra.CocycleDeform.deformedMulMap σ))
              ((TensorProduct.tensorTensorTensorComm R A K A K) (u ⊗ₜ[R] v)) =
            Ψ ((Comodule.coact (R := R) (C := K) (M := A)).rTensor K u ⊗ₜ[R]
                (Comodule.coact (R := R) (C := K) (M := A)).rTensor K v) := fun u v ↦ by
          induction u using TensorProduct.inductionOn with
          | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
          | tmul a₀ k =>
            induction v using TensorProduct.inductionOn with
            | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
            | tmul b₀ l =>
              simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
                LinearMap.rTensor_tmul, deformedMulMap_eq_contractPair]
              induction Comodule.coact (R := R) (C := K) a₀ using TensorProduct.inductionOn with
              | add p₁ p₂ h₁ h₂ =>
                simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
              | tmul a' k' =>
                induction Comodule.coact (R := R) (C := K) b₀ using TensorProduct.inductionOn with
                | add q₁ q₂ h₁ h₂ =>
                  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, h₁, h₂]
                | tmul b' l' =>
                  rw [contractPair_tmul, hΨ_tmul, TensorProduct.smul_tmul']
        exact hgen ..
      rw [hLHS_Ψ, hco x, hco y]
      have hcancel : ∀ u v : A ⊗[R] K,
          Ψ ((TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A u) ⊗ₜ[R]
              (TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A v)) =
          (TensorProduct.rid R (A ⊗[R] K)).toLinearMap
            (TensorProduct.map (LinearMap.mul' R (A ⊗[R] K)) σ.inv
              ((TensorProduct.tensorTensorTensorComm R (A ⊗[R] K) K (A ⊗[R] K) K)
                ((TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A u) ⊗ₜ[R]
                  (TensorProduct.assoc R A K K).symm
                    (Coalgebra.comul.lTensor A v)))) := fun u v ↦ by
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, h₁, h₂]
        | tmul a₀ k =>
          induction v using TensorProduct.inductionOn with
          | add v₁ v₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
          | tmul b₀ l =>
            rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
            have hK :
                (∑ i ∈ (ℛ R k).index, ∑ j ∈ (ℛ R l).index,
                  σ.inv ((ℛ R k).left i ⊗ₜ[R] (ℛ R l).left j) •
                    HopfAlgebra.CocycleDeform.deformedMulMap σ
                      ((ℛ R k).right i ⊗ₜ[R] (ℛ R l).right j)) =
                ∑ i ∈ (ℛ R k).index, ∑ j ∈ (ℛ R l).index,
                  σ.inv ((ℛ R k).right i ⊗ₜ[R] (ℛ R l).right j) •
                    ((ℛ R k).left i * (ℛ R l).left j) := by
              have hconv :
                  (WithConv.toConv (Algebra.linearMap R K ∘ₗ σ.inv) *
                    WithConv.toConv (HopfAlgebra.CocycleDeform.deformedMulMap σ) :
                      WithConv (K ⊗[R] K →ₗ[R] K)) =
                  WithConv.toConv (LinearMap.mul' R K) *
                    WithConv.toConv (Algebra.linearMap R K ∘ₗ σ.inv) := by
                have hdef : WithConv.toConv (HopfAlgebra.CocycleDeform.deformedMulMap σ) =
                    WithConv.toConv (Algebra.linearMap R K ∘ₗ σ.toLinearMap) *
                      WithConv.toConv (LinearMap.mul' R K) *
                      WithConv.toConv (Algebra.linearMap R K ∘ₗ σ.inv) := rfl
                have hinv : (WithConv.toConv (Algebra.linearMap R K ∘ₗ σ.inv) :
                      WithConv (K ⊗[R] K →ₗ[R] K)) *
                    WithConv.toConv (Algebra.linearMap R K ∘ₗ σ.toLinearMap) = 1 := by
                  change (Algebra.ofId R K).convPostcomp (WithConv.toConv σ.inv) *
                    (Algebra.ofId R K).convPostcomp (WithConv.toConv σ.toLinearMap) = 1
                  rw [← map_mul, σ.inv_convMul, map_one]
                rw [hdef, ← mul_assoc, ← mul_assoc, hinv, one_mul]
              have hev := congrArg (fun f : WithConv (K ⊗[R] K →ₗ[R] K) ↦ f (k ⊗ₜ[R] l)) hconv
              rw [((ℛ R k).tmul (ℛ R l)).convMul_apply, ((ℛ R k).tmul (ℛ R l)).convMul_apply] at hev
              simp only [Coalgebra.Repr.tmul_index, Coalgebra.Repr.tmul_left,
                Coalgebra.Repr.tmul_right, Finset.sum_product, LinearMap.comp_apply,
                Algebra.linearMap_apply, LinearMap.mul'_apply] at hev
              refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
                Algebra.smul_def _ _).trans (hev.trans (Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [← Algebra.commutes (σ.inv _), ← Algebra.smul_def]))
            rw [← (ℛ R k).eq, ← (ℛ R l).eq, TensorProduct.tmul_sum, TensorProduct.tmul_sum,
              map_sum, map_sum, TensorProduct.sum_tmul, map_sum, map_sum, map_sum, map_sum]
            have hLsum :
                (∑ i ∈ (ℛ R k).index,
                  Ψ (((TensorProduct.assoc R A K K).symm
                        (a₀ ⊗ₜ[R] ((ℛ R k).left i ⊗ₜ[R] (ℛ R k).right i))) ⊗ₜ[R]
                      ∑ j ∈ (ℛ R l).index, (TensorProduct.assoc R A K K).symm
                        (b₀ ⊗ₜ[R] ((ℛ R l).left j ⊗ₜ[R] (ℛ R l).right j)))) =
                (a₀ * b₀) ⊗ₜ[R] ∑ i ∈ (ℛ R k).index, ∑ j ∈ (ℛ R l).index,
                  σ.inv ((ℛ R k).left i ⊗ₜ[R] (ℛ R l).left j) •
                    HopfAlgebra.CocycleDeform.deformedMulMap σ
                      ((ℛ R k).right i ⊗ₜ[R] (ℛ R l).right j) := by
              rw [TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [TensorProduct.tmul_sum, map_sum, TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by
                rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, hΨ_tmul,
                  TensorProduct.tmul_smul]
            have hRsum :
                (∑ i ∈ (ℛ R k).index,
                  (TensorProduct.rid R (A ⊗[R] K)).toLinearMap
                    (TensorProduct.map (LinearMap.mul' R (A ⊗[R] K)) σ.inv
                      ((TensorProduct.tensorTensorTensorComm R (A ⊗[R] K) K (A ⊗[R] K) K)
                        ((TensorProduct.assoc R A K K).symm
                            (a₀ ⊗ₜ[R] ((ℛ R k).left i ⊗ₜ[R] (ℛ R k).right i)) ⊗ₜ[R]
                          ∑ j ∈ (ℛ R l).index, (TensorProduct.assoc R A K K).symm
                            (b₀ ⊗ₜ[R] ((ℛ R l).left j ⊗ₜ[R] (ℛ R l).right j)))))) =
                (a₀ * b₀) ⊗ₜ[R] ∑ i ∈ (ℛ R k).index, ∑ j ∈ (ℛ R l).index,
                  σ.inv ((ℛ R k).right i ⊗ₜ[R] (ℛ R l).right j) •
                    ((ℛ R k).left i * (ℛ R l).left j) := by
              rw [TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [TensorProduct.tmul_sum, map_sum, map_sum, map_sum, TensorProduct.tmul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by
                simp only [TensorProduct.assoc_symm_tmul,
                  TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
                  LinearMap.mul'_apply, Algebra.TensorProduct.tmul_mul_tmul,
                  LinearEquiv.coe_coe, TensorProduct.rid_tmul, TensorProduct.tmul_smul]
            rw [hLsum, hRsum, hK]
      exact hcancel ..
    exact (hpair a.ofDeform b.ofDeform).symm

end DeformedAlgebra

section Ring

variable {R K A : Type*} [CommRing R] [Semiring K] [Bialgebra R K]
variable [Ring A] {σ : HopfAlgebra.TwoCocycle R K}

/-- `AddCommGroup` structure on `CocycleDeform σ A` when `A` is a ring. -/
instance instAddCommGroup : AddCommGroup (CocycleDeform σ A) where
  __ := instAddCommMonoid
  neg a := toDeform (-a.ofDeform); sub a b := toDeform (a.ofDeform - b.ofDeform)
  zsmul z a := toDeform (z • a.ofDeform)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.ofDeform b.ofDeform)
  zsmul_zero' a := ext (zero_zsmul a.ofDeform)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.ofDeform)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.ofDeform)
  neg_add_cancel a := ext (neg_add_cancel a.ofDeform)

@[simp, grind =] theorem ofDeform_neg (a : CocycleDeform σ A) : (-a).ofDeform = -a.ofDeform := rfl

@[simp, grind =] theorem ofDeform_sub (a b : CocycleDeform σ A) :
    (a - b).ofDeform = a.ofDeform - b.ofDeform := rfl

variable [Algebra R A] [ComoduleAlgebra R K A]

/-- `Ring` structure on `CocycleDeform σ A` when `A` is a ring. -/
noncomputable instance instRing : Ring (CocycleDeform σ A) where
  __ := instSemiring
  __ := instAddCommGroup

end Ring

/-! ### Regular deformation $F_\sigma(K) = K_\sigma$ -/

section Regular

variable {R K : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]

/-- Explicit Sweedler formula for multiplication in the regular deformation `CocycleDeform σ K`:
$x \cdot_\sigma y = \sum \sigma^{-1}(x_2, y_2) \cdot (x_1 y_1)$. -/
theorem ofDeform_mul_self_repr {ι κ : Type*} {σ : HopfAlgebra.TwoCocycle R K}
    (x y : CocycleDeform σ K)
    (rx : Coalgebra.Repr R x.ofDeform ι) (ry : Coalgebra.Repr R y.ofDeform κ) :
    (x * y).ofDeform =
      ∑ i ∈ rx.index, ∑ j ∈ ry.index,
        σ.inv (rx.right i ⊗ₜ[R] ry.right j) • (rx.left i * ry.left j) := by
  rw [ofDeform_mul, deformedMulMap_eq_contractPair]
  change contractPair (R := R) σ.inv (Coalgebra.comul x.ofDeform ⊗ₜ[R] Coalgebra.comul y.ofDeform) =
    _
  rw [← rx.eq, ← ry.eq, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ contractPair_tmul ..

end Regular

end CocycleDeform

/-! ### Functoriality on equivariant comodule-algebra morphisms and equivalences -/

section Functoriality

variable {R K A B : Type*} [CommSemiring R] [Semiring K] [Bialgebra R K]
variable [Semiring A] [Algebra R A] [ComoduleAlgebra R K A]
variable [Semiring B] [Algebra R B] [ComoduleAlgebra R K B]

/-- Recovery identity `∑ σ(a₁, b₁) • (a₀ ·_σ b₀) = a * b` showing that undeforming recovers the
original multiplication of `A`. -/
private theorem undeformMul_eq_mul (σ : HopfAlgebra.TwoCocycle R K) (a b : A) :
    (TensorProduct.rid R A).toLinearMap
      (TensorProduct.map (CocycleDeform.deformedMulMap σ A) σ.toLinearMap
        ((TensorProduct.tensorTensorTensorComm R A K A K)
          (Comodule.coact (R := R) (C := K) a ⊗ₜ[R] Comodule.coact (R := R) (C := K) b))) =
      a * b := by
  let Φ : ((A ⊗[R] K) ⊗[R] K) ⊗[R] ((A ⊗[R] K) ⊗[R] K) →ₗ[R] A :=
    (TensorProduct.rid R A).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.mul' R A)
        (LinearMap.mul' R R ∘ₗ TensorProduct.map σ.inv σ.toLinearMap ∘ₗ
          (TensorProduct.tensorTensorTensorComm R K K K K).toLinearMap) ∘ₗ
      (TensorProduct.tensorTensorTensorComm R A (K ⊗[R] K) A (K ⊗[R] K)).toLinearMap ∘ₗ
      TensorProduct.map (TensorProduct.assoc R A K K).toLinearMap
        (TensorProduct.assoc R A K K).toLinearMap
  have hΦ : ∀ (a₀ b₀ : A) (k₁ k₂ l₁ l₂ : K),
      Φ (((a₀ ⊗ₜ[R] k₁) ⊗ₜ[R] k₂) ⊗ₜ[R] ((b₀ ⊗ₜ[R] l₁) ⊗ₜ[R] l₂)) =
        (σ.inv (k₁ ⊗ₜ[R] l₁) * σ (k₂ ⊗ₜ[R] l₂)) • (a₀ * b₀) := fun a₀ b₀ k₁ k₂ l₁ l₂ ↦ by
    simp [Φ]
  have hstep1 :
      (TensorProduct.rid R A).toLinearMap
        (TensorProduct.map (CocycleDeform.deformedMulMap σ A) σ.toLinearMap
          ((TensorProduct.tensorTensorTensorComm R A K A K)
            (Comodule.coact (R := R) (C := K) a ⊗ₜ[R] Comodule.coact (R := R) (C := K) b))) =
      Φ ((Comodule.coact (R := R) (C := K) (M := A)).rTensor K
            (Comodule.coact (R := R) (C := K) a) ⊗ₜ[R]
          (Comodule.coact (R := R) (C := K) (M := A)).rTensor K
            (Comodule.coact (R := R) (C := K) b)) := by
    have hgen : ∀ u v : A ⊗[R] K,
        (TensorProduct.rid R A).toLinearMap
          (TensorProduct.map (CocycleDeform.deformedMulMap σ A) σ.toLinearMap
            ((TensorProduct.tensorTensorTensorComm R A K A K) (u ⊗ₜ[R] v))) =
        Φ ((Comodule.coact (R := R) (C := K) (M := A)).rTensor K u ⊗ₜ[R]
            (Comodule.coact (R := R) (C := K) (M := A)).rTensor K v) := fun u v ↦ by
      induction u using TensorProduct.inductionOn with
      | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
      | tmul a₀ k =>
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | tmul b₀ l =>
          simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
            LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.rTensor_tmul,
            CocycleDeform.deformedMulMap_eq_contractPair]
          induction Comodule.coact (R := R) (C := K) a₀ using TensorProduct.inductionOn with
          | add p₁ p₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, smul_add, h₁, h₂]
          | tmul a' k' =>
            induction Comodule.coact (R := R) (C := K) b₀ using TensorProduct.inductionOn with
            | add q₁ q₂ h₁ h₂ =>
              simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, smul_add, h₁, h₂]
            | tmul b' l' =>
              rw [CocycleDeform.contractPair_tmul, hΦ, smul_smul, mul_comm,
                TwoCocycle.toLinearMap_apply]
    exact hgen ..
  have hco : ∀ x : A, (Comodule.coact (R := R) (C := K) (M := A)).rTensor K
        (Comodule.coact (R := R) (C := K) x) =
      (TensorProduct.assoc R A K K).symm
        (Coalgebra.comul.lTensor A (Comodule.coact (R := R) (C := K) x)) := fun x ↦ by
    rw [← Comodule.coassoc_apply, LinearEquiv.symm_apply_apply]
  rw [hstep1, hco a, hco b]
  have hstep2 : ∀ u v : A ⊗[R] K,
      Φ ((TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A u) ⊗ₜ[R]
          (TensorProduct.assoc R A K K).symm (Coalgebra.comul.lTensor A v)) =
      (TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := K)).lTensor A u)) *
        (TensorProduct.rid R A ((Coalgebra.counit (R := R) (A := K)).lTensor A v)) := fun u v ↦ by
    induction u using TensorProduct.inductionOn with
    | add u₁ u₂ h₁ h₂ => simp only [map_add, TensorProduct.add_tmul, add_mul, h₁, h₂]
    | tmul a₀ k =>
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, mul_add, h₁, h₂]
      | tmul b₀ l =>
        rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, ← (ℛ R k).eq, ← (ℛ R l).eq,
          TensorProduct.tmul_sum, TensorProduct.tmul_sum, map_sum, map_sum,
          TensorProduct.sum_tmul, map_sum]
        have hsum :
            (∑ i ∈ (ℛ R k).index,
              Φ ((TensorProduct.assoc R A K K).symm
                    (a₀ ⊗ₜ[R] ((ℛ R k).left i ⊗ₜ[R] (ℛ R k).right i)) ⊗ₜ[R]
                  ∑ j ∈ (ℛ R l).index, (TensorProduct.assoc R A K K).symm
                    (b₀ ⊗ₜ[R] ((ℛ R l).left j ⊗ₜ[R] (ℛ R l).right j)))) =
            (∑ i ∈ (ℛ R k).index, ∑ j ∈ (ℛ R l).index,
              σ.inv ((ℛ R k).left i ⊗ₜ[R] (ℛ R l).left j) *
                σ ((ℛ R k).right i ⊗ₜ[R] (ℛ R l).right j)) • (a₀ * b₀) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [TensorProduct.tmul_sum, map_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul, hΦ]
        rw [hsum, σ.sum_inv_mul (ℛ R k) (ℛ R l)]
        simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, smul_mul_assoc, mul_smul_comm,
          smul_smul, mul_comm]
  rw [hstep2, Comodule.lTensor_counit_coact, Comodule.lTensor_counit_coact]
  simp

/-- Functorial action of Hopf $2$-cocycle deformation on equivariant comodule-algebra homomorphisms:
every `f : Hom R K A B` induces `f.cocycleDeform σ : Hom R K^σ A_σ B_σ` with the same underlying
linear map. -/
noncomputable def Hom.cocycleDeform (σ : HopfAlgebra.TwoCocycle R K) (f : Hom R K A B) :
    Hom R (HopfAlgebra.CocycleDeform σ)
      (CocycleDeform σ A) (CocycleDeform σ B) :=
  let fDeform : CocycleDeform σ A →ₐ[R] CocycleDeform σ B :=
    { toFun := fun a ↦ CocycleDeform.toDeform (f a.ofDeform)
      map_one' := CocycleDeform.ext (map_one f)
      map_mul' := fun a b ↦ CocycleDeform.ext <| by
        change f (CocycleDeform.deformedMulMap σ A (a.ofDeform ⊗ₜ[R] b.ofDeform)) =
          CocycleDeform.deformedMulMap σ B (f a.ofDeform ⊗ₜ[R] f b.ofDeform)
        rw [CocycleDeform.deformedMulMap_eq_contractPair,
          CocycleDeform.deformedMulMap_eq_contractPair, ← f.map_coact_apply, ← f.map_coact_apply]
        have hgen : ∀ u v : A ⊗[R] K,
            f (CocycleDeform.contractPair (R := R) σ.inv (u ⊗ₜ[R] v)) =
              CocycleDeform.contractPair (R := R) σ.inv
                (TensorProduct.map f.toAlgHom.toLinearMap LinearMap.id u ⊗ₜ[R]
                  TensorProduct.map f.toAlgHom.toLinearMap LinearMap.id v) := fun u v ↦ by
          induction u using TensorProduct.inductionOn with
          | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
          | tmul a₀ k =>
            induction v using TensorProduct.inductionOn with
            | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
            | tmul b₀ l =>
              simp only [CocycleDeform.contractPair_tmul, map_smul, map_mul,
                TensorProduct.map_tmul, AlgHom.toLinearMap_apply, Hom.toAlgHom_apply,
                LinearMap.id_apply]
        exact hgen ..
      map_zero' := CocycleDeform.ext (map_zero f)
      map_add' := fun a b ↦ CocycleDeform.ext (map_add f a.ofDeform b.ofDeform)
      commutes' := fun r ↦ CocycleDeform.ext (f.commutes r) }
  { toAlgHom := fDeform
    map_coact' := AlgHom.ext fun a ↦ by
      simp only [AlgHom.comp_apply, coactAlgHom_apply]
      change Comodule.coact (R := R) (C := HopfAlgebra.CocycleDeform σ)
          (CocycleDeform.toDeform (σ := σ) (f a.ofDeform)) =
        Algebra.TensorProduct.map fDeform (AlgHom.id R (HopfAlgebra.CocycleDeform σ))
          (Comodule.coact (R := R) (C := HopfAlgebra.CocycleDeform σ) a)
      rw [CocycleDeform.coact_apply, CocycleDeform.coact_apply, CocycleDeform.ofDeform_toDeform,
        ← f.map_coact_apply]
      have hgen : ∀ t : A ⊗[R] K,
          TensorProduct.map (CocycleDeform.linearEquiv σ B).symm.toLinearMap
              (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap
              (TensorProduct.map f.toAlgHom.toLinearMap LinearMap.id t) =
            Algebra.TensorProduct.map fDeform (AlgHom.id R (HopfAlgebra.CocycleDeform σ))
              (TensorProduct.map (CocycleDeform.linearEquiv σ A).symm.toLinearMap
                (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap t) := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul a₀ k =>
          simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe,
            CocycleDeform.linearEquiv_symm_apply, HopfAlgebra.CocycleDeform.linearEquiv_symm_apply,
            AlgHom.toLinearMap_apply, Hom.toAlgHom_apply, LinearMap.id_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
          rfl
      exact hgen (Comodule.coact (R := R) (C := K) a.ofDeform) }

@[simp, grind =]
theorem Hom.cocycleDeform_apply (σ : HopfAlgebra.TwoCocycle R K) (f : Hom R K A B)
    (a : CocycleDeform σ A) :
    f.cocycleDeform σ a = CocycleDeform.toDeform (f a.ofDeform) := rfl

/-- Canonical bijection between equivariant comodule-algebra homomorphisms before and after
Hopf $2$-cocycle deformation: `Hom R K A B ≃ Hom R K^σ A_σ B_σ`. -/
noncomputable def Hom.cocycleDeformEquiv (σ : HopfAlgebra.TwoCocycle R K) :
    Hom R K A B ≃
      Hom R (HopfAlgebra.CocycleDeform σ) (CocycleDeform σ A) (CocycleDeform σ B) where
  toFun := Hom.cocycleDeform σ
  invFun g :=
    { toAlgHom :=
        { toFun := fun a ↦ (g (CocycleDeform.toDeform a)).ofDeform
          map_one' := by rw [CocycleDeform.toDeform_one, map_one, CocycleDeform.ofDeform_one]
          map_mul' := fun a b ↦ by
            have hco : ∀ x : A,
                Comodule.coact (R := R) (C := K) (g (CocycleDeform.toDeform x)).ofDeform =
                  TensorProduct.map
                    ((CocycleDeform.linearEquiv σ B).toLinearMap ∘ₗ g.toAlgHom.toLinearMap ∘ₗ
                      (CocycleDeform.linearEquiv σ A).symm.toLinearMap)
                    LinearMap.id (Comodule.coact (R := R) (C := K) x) := fun x ↦ by
              have hg := g.map_coact_apply (CocycleDeform.toDeform x)
              have hinv := congrArg
                (TensorProduct.map (CocycleDeform.linearEquiv σ B).toLinearMap
                  (HopfAlgebra.CocycleDeform.linearEquiv σ).toLinearMap) hg
              have hL : TensorProduct.map (CocycleDeform.linearEquiv σ B).toLinearMap
                    (HopfAlgebra.CocycleDeform.linearEquiv σ).toLinearMap
                    (Comodule.coact (R := R) (C := HopfAlgebra.CocycleDeform σ)
                      (g (CocycleDeform.toDeform x))) =
                  Comodule.coact (R := R) (C := K) (g (CocycleDeform.toDeform x)).ofDeform := by
                rw [CocycleDeform.coact_apply]
                induction Comodule.coact (R := R) (C := K)
                    (g (CocycleDeform.toDeform x)).ofDeform using TensorProduct.inductionOn with
                | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
                | tmul b₀ k => simp
              have hR : ∀ t : A ⊗[R] K,
                  TensorProduct.map (CocycleDeform.linearEquiv σ B).toLinearMap
                    (HopfAlgebra.CocycleDeform.linearEquiv σ).toLinearMap
                    (TensorProduct.map g.toAlgHom.toLinearMap LinearMap.id
                      (TensorProduct.map (CocycleDeform.linearEquiv σ A).symm.toLinearMap
                        (HopfAlgebra.CocycleDeform.linearEquiv σ).symm.toLinearMap t)) =
                  TensorProduct.map
                    ((CocycleDeform.linearEquiv σ B).toLinearMap ∘ₗ g.toAlgHom.toLinearMap ∘ₗ
                      (CocycleDeform.linearEquiv σ A).symm.toLinearMap)
                    LinearMap.id t := fun t ↦ by
                induction t using TensorProduct.inductionOn with
                | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
                | tmul a₀ k => simp
              rw [hL, CocycleDeform.coact_apply, CocycleDeform.ofDeform_toDeform, hR] at hinv
              exact hinv.symm
            let gL : A →ₗ[R] B :=
              (CocycleDeform.linearEquiv σ B).toLinearMap ∘ₗ g.toAlgHom.toLinearMap ∘ₗ
                (CocycleDeform.linearEquiv σ A).symm.toLinearMap
            have hco' : ∀ x : A, Comodule.coact (R := R) (C := K) (gL x) =
                TensorProduct.map gL LinearMap.id (Comodule.coact (R := R) (C := K) x) := hco
            have hgmul : ∀ x y : A, gL (CocycleDeform.deformedMulMap σ A (x ⊗ₜ[R] y)) =
                CocycleDeform.deformedMulMap σ B (gL x ⊗ₜ[R] gL y) := fun x y ↦ by
              have hm := congrArg CocycleDeform.ofDeform
                (map_mul g (CocycleDeform.toDeform (σ := σ) x) (CocycleDeform.toDeform (σ := σ) y))
              exact hm
            change gL (a * b) = gL a * gL b
            rw [← undeformMul_eq_mul σ a b, ← undeformMul_eq_mul σ (gL a) (gL b), hco' a, hco' b]
            have hgen : ∀ u v : A ⊗[R] K,
                gL ((TensorProduct.rid R A).toLinearMap
                  (TensorProduct.map (CocycleDeform.deformedMulMap σ A) σ.toLinearMap
                    ((TensorProduct.tensorTensorTensorComm R A K A K) (u ⊗ₜ[R] v)))) =
                (TensorProduct.rid R B).toLinearMap
                  (TensorProduct.map (CocycleDeform.deformedMulMap σ B) σ.toLinearMap
                    ((TensorProduct.tensorTensorTensorComm R B K B K)
                      (TensorProduct.map gL LinearMap.id u ⊗ₜ[R]
                        TensorProduct.map gL LinearMap.id v))) := fun u v ↦ by
              induction u using TensorProduct.inductionOn with
              | add u₁ u₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]
              | tmul a₀ k =>
                induction v using TensorProduct.inductionOn with
                | add v₁ v₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
                | tmul b₀ l =>
                  simp only [TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.map_tmul,
                    LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.id_apply, map_smul,
                    hgmul]
            exact hgen ..
          map_zero' := by rw [CocycleDeform.toDeform_zero, map_zero, CocycleDeform.ofDeform_zero]
          map_add' := fun a b ↦ by
            rw [CocycleDeform.toDeform_add, map_add, CocycleDeform.ofDeform_add]
          commutes' := fun r ↦ by
            have h := congrArg CocycleDeform.ofDeform (g.commutes r)
            exact h }
      map_coact' := AlgHom.ext fun a ↦ by
        have hg := g.map_coact_apply (CocycleDeform.toDeform a)
        have hinv := congrArg
          (TensorProduct.map (CocycleDeform.linearEquiv σ B).toLinearMap
            (HopfAlgebra.CocycleDeform.linearEquiv σ).toLinearMap) hg
        have hL : TensorProduct.map (CocycleDeform.linearEquiv σ B).toLinearMap
              (HopfAlgebra.CocycleDeform.linearEquiv σ).toLinearMap
              (Comodule.coact (R := R) (C := HopfAlgebra.CocycleDeform σ)
                (g (CocycleDeform.toDeform a))) =
            Comodule.coact (R := R) (C := K) (g (CocycleDeform.toDeform a)).ofDeform := by
          rw [CocycleDeform.coact_apply]
          induction Comodule.coact (R := R) (C := K)
              (g (CocycleDeform.toDeform a)).ofDeform using TensorProduct.inductionOn with
          | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
          | tmul b₀ k => simp
        rw [hL, CocycleDeform.coact_apply, CocycleDeform.ofDeform_toDeform] at hinv
        simp only [AlgHom.comp_apply, coactAlgHom_apply]
        change Comodule.coact (R := R) (C := K) (g (CocycleDeform.toDeform a)).ofDeform = _
        rw [← hinv]
        induction Comodule.coact (R := R) (C := K) a using TensorProduct.inductionOn with
        | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | tmul a₀ k =>
          simp only [TensorProduct.map_tmul, LinearEquiv.coe_coe,
            CocycleDeform.linearEquiv_symm_apply, HopfAlgebra.CocycleDeform.linearEquiv_symm_apply,
            AlgHom.toLinearMap_apply, Hom.toAlgHom_apply, LinearMap.id_apply,
            CocycleDeform.linearEquiv_apply, HopfAlgebra.CocycleDeform.linearEquiv_apply,
            Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.coe_mk, RingHom.coe_mk,
            MonoidHom.coe_mk, OneHom.coe_mk] }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem Hom.cocycleDeformEquiv_apply (σ : HopfAlgebra.TwoCocycle R K) (f : Hom R K A B) :
    Hom.cocycleDeformEquiv σ f = f.cocycleDeform σ := rfl

@[simp, grind =]
theorem Hom.cocycleDeformEquiv_symm_apply (σ : HopfAlgebra.TwoCocycle R K)
    (g : Hom R (HopfAlgebra.CocycleDeform σ) (CocycleDeform σ A) (CocycleDeform σ B)) (a : A) :
    (Hom.cocycleDeformEquiv σ).symm g a = (g (CocycleDeform.toDeform a)).ofDeform := rfl

/-- Functorial action of Hopf $2$-cocycle deformation on equivariant comodule-algebra
equivalences `Equiv R K A B → Equiv R K^σ A_σ B_σ`. -/
noncomputable def Equiv.cocycleDeform (σ : HopfAlgebra.TwoCocycle R K) (e : Equiv R K A B) :
    Equiv R (HopfAlgebra.CocycleDeform σ) (CocycleDeform σ A) (CocycleDeform σ B) where
  toAlgEquiv :=
    { (e.toHom.cocycleDeform σ).toAlgHom with
      invFun := (e.symm.toHom.cocycleDeform σ)
      left_inv := fun a ↦ CocycleDeform.ext (by
        change (e.symm.toHom.cocycleDeform σ (e.toHom.cocycleDeform σ a)).ofDeform = a.ofDeform
        simp)
      right_inv := fun b ↦ CocycleDeform.ext (by
        change (e.toHom.cocycleDeform σ (e.symm.toHom.cocycleDeform σ b)).ofDeform = b.ofDeform
        simp) }
  map_coact' := (e.toHom.cocycleDeform σ).map_coact'

@[simp, grind =]
theorem Equiv.cocycleDeform_apply (σ : HopfAlgebra.TwoCocycle R K) (e : Equiv R K A B)
    (a : CocycleDeform σ A) :
    e.cocycleDeform σ a = CocycleDeform.toDeform (e a.ofDeform) := by
  change e.toHom.cocycleDeform σ a = _
  simp

@[simp, grind =]
theorem Equiv.cocycleDeform_symm_apply (σ : HopfAlgebra.TwoCocycle R K) (e : Equiv R K A B)
    (b : CocycleDeform σ B) :
    (e.cocycleDeform σ).symm b = CocycleDeform.toDeform (e.symm b.ofDeform) := by
  apply (e.cocycleDeform σ).toAlgEquiv.injective
  change e.cocycleDeform σ ((e.cocycleDeform σ).symm b) =
    e.cocycleDeform σ (CocycleDeform.toDeform (e.symm b.ofDeform))
  rw [Equiv.apply_symm_apply, Equiv.cocycleDeform_apply, CocycleDeform.ofDeform_toDeform,
    Equiv.apply_symm_apply, CocycleDeform.toDeform_ofDeform]

end Functoriality

/-! ### Non-vacuity witness: sign-deformed $\mathbb{Q}[\mathbb{Z}/2\mathbb{Z}]$ -/

section Witnesses

/-- `[Nontrivial]` witness on the regular deformation of `MonoidAlgebra ℚ (Multiplicative (ZMod 2))`
by `zmod2SignTwoCocycle`: the generator $g$ squares to $-1$ in the deformed algebra
(whereas $g^2 = 1$ undeformed). -/
theorem zmod2Sign_deformed_generator_sq :
    let g : MonoidAlgebra ℚ (Multiplicative (ZMod 2)) :=
      MonoidAlgebra.single (Multiplicative.ofAdd 1) (1 : ℚ)
    CocycleDeform.toDeform (σ := HopfAlgebra.zmod2SignTwoCocycle) g *
      CocycleDeform.toDeform (σ := HopfAlgebra.zmod2SignTwoCocycle) g = -1 := by
  intro g
  apply CocycleDeform.ext
  let rg : Coalgebra.Repr ℚ g Unit :=
    ⟨{()}, fun _ ↦ g, fun _ ↦ g, by simp [g]⟩
  have hmul := CocycleDeform.ofDeform_mul_self_repr
    (CocycleDeform.toDeform (σ := HopfAlgebra.zmod2SignTwoCocycle) g)
    (CocycleDeform.toDeform (σ := HopfAlgebra.zmod2SignTwoCocycle) g) rg rg
  rw [hmul]
  simp only [rg, Finset.sum_singleton, g, HopfAlgebra.zmod2SignTwoCocycle_inv_single_tmul,
    toAdd_ofAdd, and_self, ↓reduceIte, mul_neg, mul_one,
    MonoidAlgebra.single_mul_single, ← ofAdd_add, CocycleDeform.ofDeform_neg,
    CocycleDeform.ofDeform_one]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h11, ofAdd_zero, ← MonoidAlgebra.one_def, neg_one_smul]

end Witnesses

end TauCeti.ComoduleAlgebra
