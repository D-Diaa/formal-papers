module

public import PaperLib.Algebra.HopfAlgebra.MatchedPair
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.TensorProduct

import Mathlib.RingTheory.Coalgebra.CoassocSimps

/-!
# Takeuchi–Majid Bicrossed Products of Bialgebras and Hopf Algebras

Given a matched pair of $R$-bialgebras `mp : Bialgebra.MatchedPair R A H`, this module constructs
the Takeuchi–Majid **bicrossed product** `Bialgebra.BicrossedProduct mp` ($A \bowtie H$) with
tensor-product coalgebra structure, twisted multiplication
$(a \bowtie u)(b \bowtie v) = \sum a(u_{(1)} \triangleright b_{(1)}) \bowtie (u_{(2)}
\triangleleft b_{(2)})v$, canonical bialgebra inclusions/retractions, and Hopf algebra antipode
$S(a \bowtie u) = (1 \bowtie S_H(u))(S_A(a) \bowtie 1)$.

## Main declarations

- `Bialgebra.BicrossedProduct`, `Bialgebra.BicrossedProduct.bowtie`,
  `Bialgebra.BicrossedProduct.toTensorLinearEquiv`, `Bialgebra.BicrossedProduct.toTensorCoalgEquiv`,
  `Bialgebra.BicrossedProduct.instCoalgebra`.
- `Bialgebra.BicrossedProduct.mulLinearMap`, `Bialgebra.BicrossedProduct.bowtie_mul_bowtie`,
  `Bialgebra.BicrossedProduct.instSemiring`, `Bialgebra.BicrossedProduct.instRing`,
  `Bialgebra.BicrossedProduct.instAlgebra`, `Bialgebra.BicrossedProduct.instBialgebra`.
- `Bialgebra.BicrossedProduct.includeLeft`, `Bialgebra.BicrossedProduct.includeRight`,
  `Bialgebra.BicrossedProduct.counitRetractLeft`, `Bialgebra.BicrossedProduct.counitRetractRight`,
  `Bialgebra.BicrossedProduct.includeLeft_injective`,
  `Bialgebra.BicrossedProduct.includeRight_injective`,
  `Bialgebra.BicrossedProduct.instHopfAlgebra`, `Bialgebra.BicrossedProduct.antipode_bowtie`.
-/

@[expose] public section

open scoped Coalgebra TensorProduct

namespace Bialgebra
universe u v w
private lemma sum_right_counit_smul {R C ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] {x : C} (r : Coalgebra.Repr R x ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.right i) • r.left i = x := by
  simpa only [map_sum, _root_.TensorProduct.rid_tmul, one_smul] using
    congrArg (_root_.TensorProduct.rid R C) (Coalgebra.sum_tmul_counit_eq (R := R) r)

private lemma sum_counit_mul_counit {R C ι : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] {x : C} (r : Coalgebra.Repr R x ι) :
    ∑ i ∈ r.index, Coalgebra.counit (R := R) (r.left i) *
      Coalgebra.counit (R := R) (r.right i) = Coalgebra.counit (R := R) x := by
  have h := congrArg (Coalgebra.counit (R := R) (A := C)) (Coalgebra.sum_counit_smul (R := R) r)
  simpa only [map_sum, map_smul, smul_eq_mul] using h

private lemma comul_tmul_repr_eq_sum {R H A ι κ : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [Semiring A] [Bialgebra R A]
    {u : H} {a : A} (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) :
    Coalgebra.comul (R := R) (u ⊗ₜ[R] a) =
      ∑ i ∈ ru.index, ∑ j ∈ ra.index,
        (ru.left i ⊗ₜ[R] ra.left j) ⊗ₜ[R] (ru.right i ⊗ₜ[R] ra.right j) := by
  rw [← (ru.tmul ra).eq]
  simp [Finset.sum_product]

private noncomputable def reprOne {R B : Type*} [CommSemiring R] [Semiring B] [Bialgebra R B] :
    Coalgebra.Repr R (1 : B) Unit :=
  ⟨{()}, fun _ ↦ 1, fun _ ↦ 1, by simp [Bialgebra.comul_one, Algebra.TensorProduct.one_def]⟩

private noncomputable def mkLin3 {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [AddCommMonoid M] [Module R M] (f : C → C → C → M)
    (h1a : ∀ x y z w, f (x + y) z w = f x z w + f y z w)
    (h1s : ∀ (r : R) x z w, f (r • x) z w = r • f x z w)
    (h2a : ∀ x y z w, f x (y + z) w = f x y w + f x z w)
    (h2s : ∀ (r : R) x y w, f x (r • y) w = r • f x y w)
    (h3a : ∀ x y z w, f x y (z + w) = f x y z + f x y w)
    (h3s : ∀ (r : R) x y w, f x y (r • w) = r • f x y w) : C →ₗ[R] C →ₗ[R] C →ₗ[R] M :=
  LinearMap.mk₂ R (fun x y ↦
    { toFun := f x y, map_add' := h3a x y, map_smul' := fun r w ↦ h3s r x y w })
    (fun x y z ↦ LinearMap.ext fun w ↦ h1a x y z w)
    (fun r x z ↦ LinearMap.ext fun w ↦ h1s r x z w)
    (fun x y z ↦ LinearMap.ext fun w ↦ h2a x y z w)
    (fun r x y ↦ LinearMap.ext fun w ↦ h2s r x y w)

private noncomputable def mkLin4 {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [AddCommMonoid M] [Module R M] (f : C → C → C → C → M)
    (h1a : ∀ x y a b c, f (x + y) a b c = f x a b c + f y a b c)
    (h1s : ∀ (r : R) x a b c, f (r • x) a b c = r • f x a b c)
    (h2a : ∀ x y z b c, f x (y + z) b c = f x y b c + f x z b c)
    (h2s : ∀ (r : R) x y b c, f x (r • y) b c = r • f x y b c)
    (h3a : ∀ x y z w c, f x y (z + w) c = f x y z c + f x y w c)
    (h3s : ∀ (r : R) x y z c, f x y (r • z) c = r • f x y z c)
    (h4a : ∀ x y z u v, f x y z (u + v) = f x y z u + f x y z v)
    (h4s : ∀ (r : R) x y z u, f x y z (r • u) = r • f x y z u) :
    C →ₗ[R] C →ₗ[R] C →ₗ[R] C →ₗ[R] M :=
  { toFun := fun x ↦ mkLin3 (f x) (h2a x) (fun r ↦ h2s r x) (h3a x) (fun r ↦ h3s r x)
      (h4a x) (fun r ↦ h4s r x)
    map_add' := fun x y ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ LinearMap.ext fun c ↦
      h1a x y a b c
    map_smul' := fun r x ↦ LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ LinearMap.ext fun c ↦
      h1s r x a b c }

private lemma sum_coassoc_repr {R C M ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid M] [Module R M]
    (F : C →ₗ[R] C →ₗ[R] C →ₗ[R] M) {x : C} (r : Coalgebra.Repr R x ι)
    {κ : ι → Type*} (rL : ∀ i, Coalgebra.Repr R (r.left i) (κ i))
    {Λ : ι → Type*} (rR : ∀ i, Coalgebra.Repr R (r.right i) (Λ i)) :
    ∑ i ∈ r.index, ∑ j ∈ (rL i).index,
      F ((rL i).left j) ((rL i).right j) (r.right i) =
    ∑ i ∈ r.index, ∑ j ∈ (rR i).index,
      F (r.left i) ((rR i).left j) ((rR i).right j) := by
  let liftF (a : C) : C ⊗[R] C →ₗ[R] M := _root_.TensorProduct.lift (F a)
  let T : C ⊗[R] (C ⊗[R] C) →ₗ[R] M :=
    _root_.TensorProduct.lift
      { toFun := liftF
        map_add' := fun _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp [liftF]
        map_smul' := fun _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp [liftF] }
  have h := congrArg T (Coalgebra.sum_tmul_tmul_eq r rL rR)
  simpa only [T, liftF, map_sum, _root_.TensorProduct.lift.tmul, LinearMap.coe_mk,
    AddHom.coe_mk] using h

private lemma sum_coassoc_apply {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid M] [Module R M]
    (F : C →ₗ[R] C →ₗ[R] C →ₗ[R] M) (x : C) :
    ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R ((ℛ R x).left i)).index,
      F ((ℛ R ((ℛ R x).left i)).left j) ((ℛ R ((ℛ R x).left i)).right j)
        ((ℛ R x).right i) =
    ∑ i ∈ (ℛ R x).index, ∑ j ∈ (ℛ R ((ℛ R x).right i)).index,
      F ((ℛ R x).left i) ((ℛ R ((ℛ R x).right i)).left j)
        ((ℛ R ((ℛ R x).right i)).right j) :=
  sum_coassoc_repr F (ℛ R x) (fun i ↦ ℛ R ((ℛ R x).left i)) (fun i ↦ ℛ R ((ℛ R x).right i))

private lemma reassoc_four {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
    [Coalgebra R C] [AddCommMonoid M] [Module R M]
    (F : C →ₗ[R] C →ₗ[R] C →ₗ[R] C →ₗ[R] M) (x : C) :
    ∑ i ∈ (ℛ R x).index,
    ∑ iL ∈ (ℛ R ((ℛ R x).left i)).index, ∑ iR ∈ (ℛ R ((ℛ R x).right i)).index,
      F ((ℛ R ((ℛ R x).left i)).left iL) ((ℛ R ((ℛ R x).left i)).right iL)
        ((ℛ R ((ℛ R x).right i)).left iR) ((ℛ R ((ℛ R x).right i)).right iR) =
    ∑ i ∈ (ℛ R x).index, ∑ iR ∈ (ℛ R ((ℛ R x).right i)).index,
    ∑ iRL ∈ (ℛ R ((ℛ R ((ℛ R x).right i)).left iR)).index,
      F ((ℛ R x).left i)
        ((ℛ R ((ℛ R ((ℛ R x).right i)).left iR)).left iRL)
        ((ℛ R ((ℛ R ((ℛ R x).right i)).left iR)).right iRL)
        ((ℛ R ((ℛ R x).right i)).right iR) := by
  let liftF (c₁ c₂ : C) : C ⊗[R] C →ₗ[R] M := _root_.TensorProduct.lift (F c₁ c₂)
  let haddF (c₁ d₁ d₂ : C) : liftF c₁ (d₁ + d₂) = liftF c₁ d₁ + liftF c₁ d₂ :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp [liftF, map_add, LinearMap.add_apply]
  let hsmulF (c₁ : C) (r : R) (c₂ : C) : liftF c₁ (r • c₂) = r • liftF c₁ c₂ :=
    _root_.TensorProduct.ext' fun _ _ ↦ by simp [liftF, map_smul, LinearMap.smul_apply]
  let T : C →ₗ[R] C →ₗ[R] C →ₗ[R] M :=
    { toFun := fun c₁ ↦
        { toFun := fun c₂ ↦ liftF c₁ c₂ ∘ₗ Coalgebra.comul (R := R) (A := C)
          map_add' := fun d₁ d₂ ↦ LinearMap.ext fun (z : C) ↦ by
            dsimp only [LinearMap.comp_apply, LinearMap.add_apply]
            rw [haddF]; rfl
          map_smul' := fun r d ↦ LinearMap.ext fun (z : C) ↦ by
            dsimp only [LinearMap.comp_apply, RingHom.id_apply, LinearMap.smul_apply]
            rw [hsmulF]; rfl }
      map_add' := fun a b ↦ LinearMap.ext fun (c : C) ↦ LinearMap.ext fun (z : C) ↦ by
        have h : liftF (a + b) c = liftF a c + liftF b c :=
          _root_.TensorProduct.ext' fun _ _ ↦ by simp [liftF, map_add, LinearMap.add_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.add_apply]
        rw [h]; rfl
      map_smul' := fun r a ↦ LinearMap.ext fun (c : C) ↦ LinearMap.ext fun (z : C) ↦ by
        have h : liftF (r • a) c = r • liftF a c :=
          _root_.TensorProduct.ext' fun _ _ ↦ by simp [liftF, map_smul, LinearMap.smul_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, RingHom.id_apply,
          LinearMap.smul_apply]
        rw [h]; rfl }
  have hT : ∀ c₁ c₂ c' : C, T c₁ c₂ c' =
      ∑ j ∈ (ℛ R c').index, F c₁ c₂ ((ℛ R c').left j) ((ℛ R c').right j) := fun c₁ c₂ c' ↦ by
    change liftF c₁ c₂ (Coalgebra.comul (R := R) c') = _
    rw [← (ℛ R c').eq, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [liftF]
  have h1 := sum_coassoc_apply T x
  simp_rw [hT] at h1
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  exact (sum_coassoc_apply (F ((ℛ R x).left i)) ((ℛ R x).right i)).symm

/-! ### 1. Bicrossed product carrier and coalgebra structure -/

/-- Carrier wrapper for the **bicrossed product** $A \bowtie H$ associated to a matched pair
`mp : MatchedPair R A H`, realized on the tensor product $A \otimes_R H$. -/
structure BicrossedProduct {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A]
    [Bialgebra R A] [Semiring H] [Bialgebra R H] (mp : MatchedPair R A H) where
  /-- Construct a bicrossed product element from an element of `A ⊗[R] H`. -/
  mk ::
  /-- Underlying tensor in `A ⊗[R] H`. -/
  toTensor : A ⊗[R] H

namespace BicrossedProduct
section Carrier
variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [Semiring H] [Bialgebra R H] {mp : MatchedPair R A H}

/-- Two elements of `BicrossedProduct mp` are equal iff their underlying tensors agree. -/
@[ext]
theorem ext {x y : BicrossedProduct mp} (h : x.toTensor = y.toTensor) : x = y := by
  cases x; cases y; congr

/-- Pure bicrossed product element `a ⋈ u` corresponding to `a ⊗ₜ[R] u`. -/
def bowtie (a : A) (u : H) : BicrossedProduct mp := ⟨a ⊗ₜ[R] u⟩

/-- Unfolding equation for `Bialgebra.BicrossedProduct.bowtie`. -/
theorem bowtie_def (a : A) (u : H) : bowtie (mp := mp) a u = ⟨a ⊗ₜ[R] u⟩ := rfl

@[simp, grind =]
theorem toTensor_bowtie (a : A) (u : H) : (bowtie (mp := mp) a u).toTensor = a ⊗ₜ[R] u := rfl

@[simp]
theorem mk_toTensor (x : BicrossedProduct mp) : mk x.toTensor = x := rfl

@[simp]
theorem toTensor_mk (t : A ⊗[R] H) : (mk (mp := mp) t).toTensor = t := rfl

/-- Additive commutative monoid structure on `BicrossedProduct mp`. -/
instance instAddCommMonoid : AddCommMonoid (BicrossedProduct mp) where
  zero := ⟨0⟩
  add x y := ⟨x.toTensor + y.toTensor⟩
  nsmul n x := ⟨n • x.toTensor⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  add_comm _ _ := ext (add_comm _ _)

/-- Left `R`-module structure on `BicrossedProduct mp`. -/
instance instModule : Module R (BicrossedProduct mp) where
  smul r x := ⟨r • x.toTensor⟩
  one_smul _ := ext (one_smul R _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul R _)

@[simp, grind =] theorem toTensor_zero : (0 : BicrossedProduct mp).toTensor = 0 := rfl

@[simp, grind =] theorem toTensor_add (x y : BicrossedProduct mp) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp, grind =] theorem toTensor_smul (r : R) (x : BicrossedProduct mp) :
    (r • x).toTensor = r • x.toTensor := rfl

@[simp, grind =] theorem mk_zero : mk (mp := mp) 0 = 0 := rfl

@[simp, grind =] theorem mk_add (t₁ t₂ : A ⊗[R] H) : mk (mp := mp) (t₁ + t₂) = mk t₁ + mk t₂ := rfl

@[simp, grind =] theorem mk_smul (r : R) (t : A ⊗[R] H) : mk (mp := mp) (r • t) = r • mk t := rfl

@[simp, grind =]
theorem toTensor_sum {ι : Type*} (s : Finset ι) (f : ι → BicrossedProduct mp) :
    (∑ i ∈ s, f i).toTensor = ∑ i ∈ s, (f i).toTensor :=
  map_sum ({ toFun := toTensor, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    BicrossedProduct mp →+ A ⊗[R] H) f s

@[simp, grind =]
theorem mk_sum {ι : Type*} (s : Finset ι) (f : ι → A ⊗[R] H) :
    mk (mp := mp) (∑ i ∈ s, f i) = ∑ i ∈ s, mk (f i) := ext (by simp)

variable (mp) in
/-- Canonical $R$-linear equivalence `BicrossedProduct mp ≃ₗ[R] A ⊗[R] H`. -/
def toTensorLinearEquiv : BicrossedProduct mp ≃ₗ[R] A ⊗[R] H where
  toFun := toTensor
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unfolding equation for `Bialgebra.BicrossedProduct.toTensorLinearEquiv`. -/
theorem toTensorLinearEquiv_def :
    (toTensorLinearEquiv mp : BicrossedProduct mp →ₗ[R] A ⊗[R] H) =
      ⟨⟨toTensor, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem toTensorLinearEquiv_apply (x : BicrossedProduct mp) :
    toTensorLinearEquiv mp x = x.toTensor := rfl

@[simp, grind =]
theorem toTensorLinearEquiv_symm_apply (t : A ⊗[R] H) :
    (toTensorLinearEquiv mp).symm t = mk t := rfl

@[simp, grind =]
theorem toTensorLinearEquiv_bowtie (a : A) (u : H) :
    toTensorLinearEquiv mp (bowtie a u) = a ⊗ₜ[R] u := rfl

@[grind =]
theorem toTensorLinearEquiv_symm_tmul (a : A) (u : H) :
    (toTensorLinearEquiv mp).symm (a ⊗ₜ[R] u) = bowtie a u := rfl

instance instNontrivial [Nontrivial (A ⊗[R] H)] : Nontrivial (BicrossedProduct mp) :=
  (toTensorLinearEquiv mp).toEquiv.nontrivial

instance instSubsingleton [Subsingleton (A ⊗[R] H)] : Subsingleton (BicrossedProduct mp) :=
  (toTensorLinearEquiv mp).toEquiv.subsingleton

/-- Pure-tensor and additive induction principle on `BicrossedProduct mp`. -/
theorem inductionOn {motive : BicrossedProduct mp → Prop} (z : BicrossedProduct mp)
    (hbowtie : ∀ (a : A) (u : H), motive (bowtie a u))
    (hadd : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  (toTensorLinearEquiv mp).symm_apply_apply z ▸
    _root_.TensorProduct.inductionOn (toTensorLinearEquiv mp z) hbowtie fun _ _ hx hy ↦
      (map_add (toTensorLinearEquiv mp).symm _ _).symm ▸ hadd _ _ hx hy

/-- Two $R$-linear maps out of `BicrossedProduct mp` coincide iff they agree on `bowtie a u`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module R M]
    {f g : BicrossedProduct mp →ₗ[R] M}
    (h : ∀ (a : A) (u : H), f (bowtie a u) = g (bowtie a u)) : f = g :=
  LinearMap.ext fun z ↦
    inductionOn (motive := fun z ↦ f z = g z) z h fun _ _ hx hy ↦ by
      rw [map_add, map_add, hx, hy]

@[simp, grind =] theorem bowtie_add (a : A) (u v : H) :
    bowtie (mp := mp) a (u + v) = bowtie a u + bowtie a v :=
  ext (_root_.TensorProduct.tmul_add a u v)

@[simp, grind =] theorem add_bowtie (a b : A) (u : H) :
    bowtie (mp := mp) (a + b) u = bowtie a u + bowtie b u :=
  ext (_root_.TensorProduct.add_tmul a b u)

@[simp, grind =] theorem zero_bowtie (u : H) : bowtie (mp := mp) (0 : A) u = 0 := by
  simp [bowtie_def]

@[simp, grind =] theorem bowtie_zero (a : A) : bowtie (mp := mp) a (0 : H) = 0 := by
  simp [bowtie_def]

@[simp, grind =] theorem smul_bowtie (r : R) (a : A) (u : H) :
    r • bowtie (mp := mp) a u = bowtie (r • a) u :=
  ext (_root_.TensorProduct.smul_tmul' r a u).symm

@[simp, grind =] theorem bowtie_smul (a : A) (r : R) (u : H) :
    bowtie (mp := mp) a (r • u) = bowtie (r • a) u :=
  ext (_root_.TensorProduct.tmul_smul r a u)

theorem sum_bowtie {ι : Type*} (s : Finset ι) (f : ι → A) (u : H) :
    bowtie (mp := mp) (∑ i ∈ s, f i) u = ∑ i ∈ s, bowtie (f i) u :=
  ext (by rw [toTensor_bowtie, _root_.TensorProduct.sum_tmul, toTensor_sum]; rfl)

theorem bowtie_sum {ι : Type*} (a : A) (s : Finset ι) (f : ι → H) :
    bowtie (mp := mp) a (∑ i ∈ s, f i) = ∑ i ∈ s, bowtie a (f i) :=
  ext (by rw [toTensor_bowtie, _root_.TensorProduct.tmul_sum, toTensor_sum]; rfl)

/-- Tensor-product $R$-coalgebra structure instance on `BicrossedProduct mp`. -/
noncomputable instance instCoalgebraStruct : CoalgebraStruct R (BicrossedProduct mp) where
  comul :=
    _root_.TensorProduct.map (toTensorLinearEquiv mp).symm.toLinearMap
        (toTensorLinearEquiv mp).symm.toLinearMap ∘ₗ
      Coalgebra.comul (R := R) ∘ₗ (toTensorLinearEquiv mp).toLinearMap
  counit := Coalgebra.counit (R := R) ∘ₗ (toTensorLinearEquiv mp).toLinearMap

variable (mp) in
/-- Canonical $R$-coalgebra equivalence `BicrossedProduct mp ≃ₗc[R] A ⊗[R] H`. -/
noncomputable def toTensorCoalgEquiv : BicrossedProduct mp ≃ₗc[R] A ⊗[R] H where
  __ := toTensorLinearEquiv mp
  counit_comp := rfl
  map_comp_comul := by
    have hcomp : (toTensorLinearEquiv mp).toLinearMap ∘ₗ
        (toTensorLinearEquiv mp).symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun _ ↦ rfl
    change _root_.TensorProduct.map (toTensorLinearEquiv mp).toLinearMap
        (toTensorLinearEquiv mp).toLinearMap ∘ₗ
      (_root_.TensorProduct.map (toTensorLinearEquiv mp).symm.toLinearMap
          (toTensorLinearEquiv mp).symm.toLinearMap ∘ₗ
        (Coalgebra.comul (R := R) ∘ₗ (toTensorLinearEquiv mp).toLinearMap)) =
      Coalgebra.comul (R := R) ∘ₗ (toTensorLinearEquiv mp).toLinearMap
    rw [← LinearMap.comp_assoc, ← _root_.TensorProduct.map_comp, hcomp,
      _root_.TensorProduct.map_id, LinearMap.id_comp]

/-- Unfolding equation for `Bialgebra.BicrossedProduct.toTensorCoalgEquiv`. -/
theorem toTensorCoalgEquiv_def :
    (toTensorCoalgEquiv mp : BicrossedProduct mp ≃ₗ[R] A ⊗[R] H) = toTensorLinearEquiv mp := rfl

@[simp, grind =]
theorem toTensorCoalgEquiv_apply (x : BicrossedProduct mp) :
    toTensorCoalgEquiv mp x = x.toTensor := rfl

@[simp, grind =]
theorem toTensorCoalgEquiv_symm_apply (t : A ⊗[R] H) :
    (toTensorCoalgEquiv mp).symm t = mk t := rfl

/-- Coassociative $R$-coalgebra structure on `BicrossedProduct mp`. -/
noncomputable instance instCoalgebra : Coalgebra R (BicrossedProduct mp) :=
  (toTensorCoalgEquiv mp).symm.toCoalgebra

/-- Evaluation of `Coalgebra.counit` on `bowtie a u`. -/
@[simp, grind =]
theorem counit_bowtie (a : A) (u : H) :
    Coalgebra.counit (R := R) (bowtie (mp := mp) a u) =
      Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) u := by
  change Coalgebra.counit (R := R) (a ⊗ₜ[R] u) = _
  rw [_root_.TensorProduct.counit_tmul, smul_eq_mul, mul_comm]

/-- Sweedler sum formula for `Coalgebra.comul (bowtie a u)` along arbitrary coproduct
representations `ra` and `ru`. -/
theorem comul_bowtie_eq_sum {ι κ : Type*} {a : A} {u : H}
    (ra : Coalgebra.Repr R a ι) (ru : Coalgebra.Repr R u κ) :
    Coalgebra.comul (R := R) (bowtie (mp := mp) a u) =
      ∑ i ∈ ra.index, ∑ j ∈ ru.index,
        bowtie (ra.left i) (ru.left j) ⊗ₜ[R] bowtie (ra.right i) (ru.right j) := by
  change _root_.TensorProduct.map (toTensorLinearEquiv mp).symm.toLinearMap
      (toTensorLinearEquiv mp).symm.toLinearMap (Coalgebra.comul (R := R) (a ⊗ₜ[R] u)) = _
  rw [comul_tmul_repr_eq_sum ra ru, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl

end Carrier
section RingCarrier
variable {R : Type u} {A : Type v} {H : Type w} [CommRing R] [Ring A] [Bialgebra R A]
  [Ring H] [Bialgebra R H] {mp : MatchedPair R A H}

/-- Additive commutative group structure on `BicrossedProduct mp`. -/
instance instAddCommGroup : AddCommGroup (BicrossedProduct mp) where
  __ := instAddCommMonoid
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  zsmul z x := ⟨z • x.toTensor⟩
  neg_add_cancel _ := ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := ext (zero_smul ℤ _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toTensor)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toTensor)

@[simp, grind =] theorem toTensor_neg (x : BicrossedProduct mp) :
    (-x).toTensor = -x.toTensor := rfl

@[simp, grind =] theorem neg_bowtie (a : A) (u : H) :
    -bowtie (mp := mp) a u = bowtie (-a) u := ext (_root_.TensorProduct.neg_tmul a u).symm

@[simp, grind =] theorem bowtie_neg (a : A) (u : H) :
    bowtie (mp := mp) a (-u) = bowtie (-a) u :=
  ext ((_root_.TensorProduct.tmul_neg a u).trans (_root_.TensorProduct.neg_tmul a u).symm)

end RingCarrier
/-! ### 2. Multiplication, algebra, bialgebra, and Hopf algebra structure -/

section BialgebraInst
variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [Semiring H] [Bialgebra R H] {mp : MatchedPair R A H}

/-- Multiplicative identity `1 ⋈ 1` on `BicrossedProduct mp`. -/
instance instOne : One (BicrossedProduct mp) := ⟨bowtie 1 1⟩

/-- Unfolding equation for `1 : BicrossedProduct mp`. -/
theorem one_def : (1 : BicrossedProduct mp) = bowtie 1 1 := rfl

private noncomputable def mulAux (mp : MatchedPair R A H) :
    A →ₗ[R] H →ₗ[R] (H ⊗[R] A) ⊗[R] (H ⊗[R] A) →ₗ[R] BicrossedProduct mp :=
  LinearMap.mk₂ R
    (fun a v ↦ _root_.TensorProduct.lift <| LinearMap.mk₂ R
      (fun x y ↦ bowtie (mp := mp) (a * _root_.TensorProduct.lift mp.leftAct x)
        (_root_.TensorProduct.lift mp.rightAct y * v))
      (fun _ _ _ ↦ by rw [map_add, mul_add, add_bowtie])
      (fun _ _ _ ↦ by rw [map_smul, Algebra.mul_smul_comm, smul_bowtie])
      (fun _ _ _ ↦ by rw [map_add, add_mul, bowtie_add])
      (fun _ _ _ ↦ by rw [map_smul, Algebra.smul_mul_assoc, bowtie_smul, smul_bowtie]))
    (fun _ _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp [Algebra.smul_mul_assoc])
    (fun _ _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by
      simp [Algebra.mul_smul_comm, bowtie_smul, smul_bowtie])

private noncomputable def mulPre (mp : MatchedPair R A H) :
    (A ⊗[R] H) →ₗ[R] (A ⊗[R] H) →ₗ[R] BicrossedProduct mp :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R
    (fun a u ↦ _root_.TensorProduct.lift <| LinearMap.mk₂ R
      (fun b v ↦ mulAux mp a v (Coalgebra.comul (R := R) (u ⊗ₜ[R] b)))
      (fun _ _ _ ↦ by rw [_root_.TensorProduct.tmul_add, map_add, map_add])
      (fun _ _ _ ↦ by rw [_root_.TensorProduct.tmul_smul, map_smul, map_smul])
      (fun _ _ _ ↦ by rw [map_add, LinearMap.add_apply])
      (fun _ _ _ ↦ by rw [map_smul, LinearMap.smul_apply]))
    (fun _ _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp)
    (fun _ _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by simp)
    (fun _ _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by
      simp [_root_.TensorProduct.add_tmul, map_add])
    (fun _ _ _ ↦ _root_.TensorProduct.ext' fun _ _ ↦ by
      simp [← _root_.TensorProduct.smul_tmul', map_smul])

/-- Basis-free $R$-bilinear multiplication map on `BicrossedProduct mp`. -/
@[no_expose] noncomputable def mulLinearMap (mp : MatchedPair R A H) :
    BicrossedProduct mp →ₗ[R] BicrossedProduct mp →ₗ[R] BicrossedProduct mp where
  toFun x :=
    { toFun := fun y ↦ mulPre mp x.toTensor y.toTensor
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [map_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [map_smul]

/-- Bicrossed product multiplication on `BicrossedProduct mp`. -/
noncomputable instance instMul : Mul (BicrossedProduct mp) := ⟨fun x y ↦ mulLinearMap mp x y⟩

/-- Non-unital non-associative semiring structure on `BicrossedProduct mp`. -/
noncomputable instance instNonUnitalNonAssocSemiring :
    NonUnitalNonAssocSemiring (BicrossedProduct mp) where
  left_distrib x _ _ := map_add (mulLinearMap mp x) _ _
  right_distrib _ _ z := by
    change mulLinearMap mp (_ + _) z = _; rw [map_add, LinearMap.add_apply]; rfl
  zero_mul z := by change mulLinearMap mp 0 z = 0; rw [map_zero, LinearMap.zero_apply]
  mul_zero x := map_zero (mulLinearMap mp x)

/-- Sweedler sum multiplication formula on pure tensors `bowtie a u * bowtie b v`. -/
theorem bowtie_mul_bowtie {ι κ : Type*} (a b : A) {u : H} (ru : Coalgebra.Repr R u ι)
    (rb : Coalgebra.Repr R b κ) (v : H) :
    bowtie (mp := mp) a u * bowtie b v =
      ∑ i ∈ ru.index, ∑ j ∈ rb.index,
        bowtie (a * mp.leftAct (ru.left i) (rb.left j))
          (mp.rightAct (ru.right i) (rb.right j) * v) := by
  change mulAux mp a v (Coalgebra.comul (R := R) (u ⊗ₜ[R] b)) = _
  rw [comul_tmul_repr_eq_sum ru rb, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum]; rfl

/-- Left unit law `(a ⋈ 1) * (b ⋈ v) = (a * b) ⋈ v`. -/
@[simp, grind =]
theorem bowtie_one_mul_bowtie (a b : A) (v : H) :
    bowtie (mp := mp) a (1 : H) * bowtie b v = bowtie (a * b) v := by
  rw [bowtie_mul_bowtie a b (reprOne (R := R) (B := H)) (ℛ R b) v]
  simp only [reprOne, Finset.sum_singleton, mp.one_leftAct, mp.one_rightAct,
    Algebra.smul_mul_assoc, one_mul, bowtie_smul, ← Algebra.mul_smul_comm, ← sum_bowtie,
    ← Finset.mul_sum, sum_right_counit_smul (ℛ R b)]

/-- Right unit law `(a ⋈ u) * (1 ⋈ v) = a ⋈ (u * v)`. -/
@[simp, grind =]
theorem bowtie_mul_one_bowtie (a : A) (u v : H) :
    bowtie (mp := mp) a u * bowtie (1 : A) v = bowtie a (u * v) := by
  rw [bowtie_mul_bowtie a 1 (ℛ R u) (reprOne (R := R) (B := A)) v]
  simp only [reprOne, Finset.sum_singleton, mp.leftAct_one, mp.rightAct_one,
    Algebra.mul_smul_comm, mul_one, ← bowtie_smul, ← bowtie_sum, ← Algebra.smul_mul_assoc]
  rw [← Finset.sum_mul, Coalgebra.sum_counit_smul (ℛ R u)]

private noncomputable def leftActRepr (mp : MatchedPair R A H) {u : H} {a : A}
    {ι κ : Type*} (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) :
    Coalgebra.Repr R (mp.leftAct u a) (ι × κ) where
  index := ru.index ×ˢ ra.index
  left p := mp.leftAct (ru.left p.1) (ra.left p.2)
  right p := mp.leftAct (ru.right p.1) (ra.right p.2)
  eq := by rw [mp.comul_leftAct_eq_sum ru ra, Finset.sum_product]

private noncomputable def rightActRepr (mp : MatchedPair R A H) {u : H} {a : A}
    {ι κ : Type*} (ru : Coalgebra.Repr R u ι) (ra : Coalgebra.Repr R a κ) :
    Coalgebra.Repr R (mp.rightAct u a) (ι × κ) where
  index := ru.index ×ˢ ra.index
  left p := mp.rightAct (ru.left p.1) (ra.left p.2)
  right p := mp.rightAct (ru.right p.1) (ra.right p.2)
  eq := by rw [mp.comul_rightAct_eq_sum ru ra, Finset.sum_product]

private noncomputable abbrev assocTerm (mp : MatchedPair R A H) (a : A) (w : H)
    (u₁ u₂ u₃ : H) (b₁ b₂ b₃ : A) (v₁ v₂ v₃ : H) (c₁ c₂ c₃ : A) : BicrossedProduct mp :=
  bowtie (mp := mp) (a * mp.leftAct u₁ b₁ * mp.leftAct (mp.rightAct u₂ b₂) (mp.leftAct v₁ c₁))
    (mp.rightAct u₃ (b₃ * mp.leftAct v₂ c₂) * mp.rightAct v₃ c₃ * w)

private lemma sum_coassoc_c (mp : MatchedPair R A H) (a : A) (w : H)
    (u₁ u₂ u₃ : H) (b₁ b₂ b₃ : A) (v₁ v₂ v₃ : H) (c : A) :
    ∑ l ∈ (ℛ R c).index, ∑ l' ∈ (ℛ R ((ℛ R c).right l)).index,
      assocTerm mp a w u₁ u₂ u₃ b₁ b₂ b₃ v₁ v₂ v₃
        ((ℛ R c).left l) ((ℛ R ((ℛ R c).right l)).left l') ((ℛ R ((ℛ R c).right l)).right l') =
    ∑ l ∈ (ℛ R c).index, ∑ l' ∈ (ℛ R ((ℛ R c).left l)).index,
      assocTerm mp a w u₁ u₂ u₃ b₁ b₂ b₃ v₁ v₂ v₃
        ((ℛ R ((ℛ R c).left l)).left l') ((ℛ R ((ℛ R c).left l)).right l') ((ℛ R c).right l) := by
  refine (sum_coassoc_apply (mkLin3 (assocTerm mp a w u₁ u₂ u₃ b₁ b₂ b₃ v₁ v₂ v₃)
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, map_add, mul_add, add_bowtie])
    (fun _ _ _ _ ↦ by rw [assocTerm, map_smul, map_smul, Algebra.mul_smul_comm, smul_bowtie])
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, mul_add, map_add, add_mul, add_mul, bowtie_add])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, Algebra.mul_smul_comm, map_smul, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, bowtie_smul, smul_bowtie])
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, mul_add, add_mul, bowtie_add])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, bowtie_smul,
        smul_bowtie])) c).symm

private lemma sum_coassoc_v (mp : MatchedPair R A H) (a : A) (w : H)
    (u₁ u₂ u₃ : H) (b₁ b₂ b₃ : A) (v : H) (c₁ c₂ c₃ : A) :
    ∑ k ∈ (ℛ R v).index, ∑ k' ∈ (ℛ R ((ℛ R v).right k)).index,
      assocTerm mp a w u₁ u₂ u₃ b₁ b₂ b₃
        ((ℛ R v).left k) ((ℛ R ((ℛ R v).right k)).left k') ((ℛ R ((ℛ R v).right k)).right k')
        c₁ c₂ c₃ =
    ∑ k ∈ (ℛ R v).index, ∑ k' ∈ (ℛ R ((ℛ R v).left k)).index,
      assocTerm mp a w u₁ u₂ u₃ b₁ b₂ b₃
        ((ℛ R ((ℛ R v).left k)).left k') ((ℛ R ((ℛ R v).left k)).right k') ((ℛ R v).right k)
        c₁ c₂ c₃ := by
  refine (sum_coassoc_apply (mkLin3
    (fun v₁ v₂ v₃ ↦ assocTerm mp a w u₁ u₂ u₃ b₁ b₂ b₃ v₁ v₂ v₃ c₁ c₂ c₃)
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, LinearMap.add_apply, map_add, mul_add, add_bowtie])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, LinearMap.smul_apply, map_smul, Algebra.mul_smul_comm, smul_bowtie])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_add, LinearMap.add_apply, mul_add, map_add, add_mul, add_mul, bowtie_add])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, LinearMap.smul_apply, Algebra.mul_smul_comm, map_smul,
        Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, bowtie_smul, smul_bowtie])
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, LinearMap.add_apply, mul_add, add_mul, bowtie_add])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, LinearMap.smul_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        bowtie_smul, smul_bowtie])) v).symm

private lemma sum_coassoc_b (mp : MatchedPair R A H) (a : A) (w : H)
    (u₁ u₂ u₃ : H) (b : A) (v₁ v₂ v₃ : H) (c₁ c₂ c₃ : A) :
    ∑ j ∈ (ℛ R b).index, ∑ j' ∈ (ℛ R ((ℛ R b).right j)).index,
      assocTerm mp a w u₁ u₂ u₃
        ((ℛ R b).left j) ((ℛ R ((ℛ R b).right j)).left j') ((ℛ R ((ℛ R b).right j)).right j')
        v₁ v₂ v₃ c₁ c₂ c₃ =
    ∑ j ∈ (ℛ R b).index, ∑ j' ∈ (ℛ R ((ℛ R b).left j)).index,
      assocTerm mp a w u₁ u₂ u₃
        ((ℛ R ((ℛ R b).left j)).left j') ((ℛ R ((ℛ R b).left j)).right j') ((ℛ R b).right j)
        v₁ v₂ v₃ c₁ c₂ c₃ := by
  refine (sum_coassoc_apply (mkLin3
    (fun b₁ b₂ b₃ ↦ assocTerm mp a w u₁ u₂ u₃ b₁ b₂ b₃ v₁ v₂ v₃ c₁ c₂ c₃)
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, mul_add, add_mul, add_bowtie])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_bowtie])
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, map_add, LinearMap.add_apply, mul_add, add_bowtie])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, map_smul, LinearMap.smul_apply, Algebra.mul_smul_comm, smul_bowtie])
    (fun _ _ _ _ ↦ by rw [assocTerm, add_mul, map_add, add_mul, add_mul, bowtie_add])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, Algebra.smul_mul_assoc, map_smul, Algebra.smul_mul_assoc,
        Algebra.smul_mul_assoc, bowtie_smul, smul_bowtie])) b).symm

private lemma sum_coassoc_u (mp : MatchedPair R A H) (a : A) (w : H)
    (u : H) (b₁ b₂ b₃ : A) (v₁ v₂ v₃ : H) (c₁ c₂ c₃ : A) :
    ∑ i ∈ (ℛ R u).index, ∑ i' ∈ (ℛ R ((ℛ R u).right i)).index,
      assocTerm mp a w
        ((ℛ R u).left i) ((ℛ R ((ℛ R u).right i)).left i') ((ℛ R ((ℛ R u).right i)).right i')
        b₁ b₂ b₃ v₁ v₂ v₃ c₁ c₂ c₃ =
    ∑ i ∈ (ℛ R u).index, ∑ i' ∈ (ℛ R ((ℛ R u).left i)).index,
      assocTerm mp a w
        ((ℛ R ((ℛ R u).left i)).left i') ((ℛ R ((ℛ R u).left i)).right i') ((ℛ R u).right i)
        b₁ b₂ b₃ v₁ v₂ v₃ c₁ c₂ c₃ := by
  refine (sum_coassoc_apply (mkLin3
    (fun u₁ u₂ u₃ ↦ assocTerm mp a w u₁ u₂ u₃ b₁ b₂ b₃ v₁ v₂ v₃ c₁ c₂ c₃)
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, LinearMap.add_apply, mul_add, add_mul, add_bowtie])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, LinearMap.smul_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        smul_bowtie])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply,
        mul_add, add_bowtie])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        Algebra.mul_smul_comm, smul_bowtie])
    (fun _ _ _ _ ↦ by rw [assocTerm, map_add, LinearMap.add_apply, add_mul, add_mul, bowtie_add])
    (fun _ _ _ _ ↦ by
      rw [assocTerm, map_smul, LinearMap.smul_apply, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
        bowtie_smul, smul_bowtie])) u).symm

private lemma bowtie_mul_assoc (mp : MatchedPair R A H) (a b c : A) (u v w : H) :
    (bowtie (mp := mp) a u * bowtie b v) * bowtie c w =
      bowtie a u * (bowtie b v * bowtie c w) := by
  let ru := ℛ R u; let rb := ℛ R b; let rv := ℛ R v; let rc := ℛ R c
  let ruL := fun i ↦ ℛ R (ru.left i); let ruR := fun i ↦ ℛ R (ru.right i)
  let rbL := fun j ↦ ℛ R (rb.left j); let rbR := fun j ↦ ℛ R (rb.right j)
  let rvL := fun k ↦ ℛ R (rv.left k); let rvR := fun k ↦ ℛ R (rv.right k)
  let rcL := fun l ↦ ℛ R (rc.left l); let rcR := fun l ↦ ℛ R (rc.right l)
  let term (u₁ u₂ u₃ : H) (b₁ b₂ b₃ : A) (v₁ v₂ v₃ : H) (c₁ c₂ c₃ : A) :=
    bowtie (mp := mp) (a * mp.leftAct u₁ b₁ * mp.leftAct (mp.rightAct u₂ b₂) (mp.leftAct v₁ c₁))
      (mp.rightAct u₃ (b₃ * mp.leftAct v₂ c₂) * mp.rightAct v₃ c₃ * w)
  have hLHS : (bowtie (mp := mp) a u * bowtie b v) * bowtie c w =
      ∑ i ∈ ru.index, ∑ i' ∈ (ruR i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbR j).index,
      ∑ k ∈ rv.index, ∑ k' ∈ (rvR k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcR l).index,
        term (ru.left i) ((ruR i).left i') ((ruR i).right i')
          (rb.left j) ((rbR j).left j') ((rbR j).right j')
          (rv.left k) ((rvR k).left k') ((rvR k).right k')
          (rc.left l) ((rcR l).left l') ((rcR l).right l') := by
    rw [bowtie_mul_bowtie a b ru rb v, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep : ∀ j ∈ rb.index,
        bowtie (mp := mp) (a * mp.leftAct (ru.left i) (rb.left j))
          (mp.rightAct (ru.right i) (rb.right j) * v) * bowtie c w =
        ∑ i' ∈ (ruR i).index, ∑ j' ∈ (rbR j).index,
          ∑ k ∈ rv.index, ∑ k' ∈ (rvR k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcR l).index,
            term (ru.left i) ((ruR i).left i') ((ruR i).right i')
              (rb.left j) ((rbR j).left j') ((rbR j).right j')
              (rv.left k) ((rvR k).left k') ((rvR k).right k')
              (rc.left l) ((rcR l).left l') ((rcR l).right l') := fun j _ ↦ by
      rw [bowtie_mul_bowtie _ c ((rightActRepr mp (ruR i) (rbR j)).mul rv) rc w]
      simp only [Coalgebra.Repr.mul_index, Coalgebra.Repr.mul_left, Coalgebra.Repr.mul_right,
        rightActRepr]
      simp_rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h4 : ∀ l ∈ rc.index, bowtie (mp := mp)
          (a * mp.leftAct (ru.left i) (rb.left j) *
            mp.leftAct (mp.rightAct ((ruR i).left i') ((rbR j).left j') * rv.left k) (rc.left l))
          (mp.rightAct (mp.rightAct ((ruR i).right i') ((rbR j).right j') * rv.right k)
            (rc.right l) * w) =
          ∑ k' ∈ (rvR k).index, ∑ l' ∈ (rcR l).index,
            term (ru.left i) ((ruR i).left i') ((ruR i).right i')
              (rb.left j) ((rbR j).left j') ((rbR j).right j')
              (rv.left k) ((rvR k).left k') ((rvR k).right k')
              (rc.left l) ((rcR l).left l') ((rcR l).right l') := fun l _ ↦ by
        rw [mp.mul_leftAct, mp.mp2_eq_sum _ (rvR k) (rcR l)]
        simp only [Finset.sum_mul]
        rw [bowtie_sum]
        simp_rw [bowtie_sum]
        simp only [term]
        refine Finset.sum_congr rfl fun k' _ ↦ Finset.sum_congr rfl fun l' _ ↦ ?_
        rw [mp.rightAct_mul]
      rw [Finset.sum_congr rfl h4]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl hstep]
    exact Finset.sum_comm
  have hRHS : bowtie (mp := mp) a u * (bowtie b v * bowtie c w) =
      ∑ i ∈ ru.index, ∑ i' ∈ (ruL i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbL j).index,
      ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
        term ((ruL i).left i') ((ruL i).right i') (ru.right i)
          ((rbL j).left j') ((rbL j).right j') (rb.right j)
          ((rvL k).left k') ((rvL k).right k') (rv.right k)
          ((rcL l).left l') ((rcL l).right l') (rc.right l) := by
    rw [bowtie_mul_bowtie b c rv rc w, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hstep : ∀ k ∈ rv.index, ∀ l ∈ rc.index,
        bowtie (mp := mp) a u * bowtie (b * mp.leftAct (rv.left k) (rc.left l))
          (mp.rightAct (rv.right k) (rc.right l) * w) =
        ∑ i ∈ ru.index, ∑ i' ∈ (ruL i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbL j).index,
          ∑ k' ∈ (rvL k).index, ∑ l' ∈ (rcL l).index,
            term ((ruL i).left i') ((ruL i).right i') (ru.right i)
              ((rbL j).left j') ((rbL j).right j') (rb.right j)
              ((rvL k).left k') ((rvL k).right k') (rv.right k)
              ((rcL l).left l') ((rcL l).right l') (rc.right l) := fun k _ l _ ↦ by
      rw [bowtie_mul_bowtie a _ ru (rb.mul (leftActRepr mp (rvL k) (rcL l))) _]
      simp only [Coalgebra.Repr.mul_index, Finset.sum_product, Coalgebra.Repr.mul_left,
        Coalgebra.Repr.mul_right, leftActRepr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hstep2 : ∀ j ∈ rb.index,
          ∑ k' ∈ (rvL k).index, ∑ l' ∈ (rcL l).index,
            bowtie (mp := mp) (a * mp.leftAct (ru.left i)
                (rb.left j * mp.leftAct ((rvL k).left k') ((rcL l).left l')))
              (mp.rightAct (ru.right i)
                  (rb.right j * mp.leftAct ((rvL k).right k') ((rcL l).right l')) *
                (mp.rightAct (rv.right k) (rc.right l) * w)) =
          ∑ i' ∈ (ruL i).index, ∑ j' ∈ (rbL j).index,
            ∑ k' ∈ (rvL k).index, ∑ l' ∈ (rcL l).index,
              term ((ruL i).left i') ((ruL i).right i') (ru.right i)
                ((rbL j).left j') ((rbL j).right j') (rb.right j)
                ((rvL k).left k') ((rvL k).right k') (rv.right k)
                ((rcL l).left l') ((rcL l).right l') (rc.right l) := fun j _ ↦ by
        have hsub : ∀ k' ∈ (rvL k).index, ∀ l' ∈ (rcL l).index,
            bowtie (mp := mp) (a * mp.leftAct (ru.left i)
                (rb.left j * mp.leftAct ((rvL k).left k') ((rcL l).left l')))
              (mp.rightAct (ru.right i)
                  (rb.right j * mp.leftAct ((rvL k).right k') ((rcL l).right l')) *
                (mp.rightAct (rv.right k) (rc.right l) * w)) =
            ∑ i' ∈ (ruL i).index, ∑ j' ∈ (rbL j).index,
              term ((ruL i).left i') ((ruL i).right i') (ru.right i)
                ((rbL j).left j') ((rbL j).right j') (rb.right j)
                ((rvL k).left k') ((rvL k).right k') (rv.right k)
                ((rcL l).left l') ((rcL l).right l') (rc.right l) := fun k' _ l' _ ↦ by
          rw [mp.mp1_eq_sum (ruL i) (rbL j)]
          simp only [Finset.mul_sum, sum_bowtie, term, mul_assoc]
        rw [Finset.sum_congr rfl fun k' hk' ↦ Finset.sum_congr rfl fun l' hl' ↦ hsub k' hk' l' hl']
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        exact Finset.sum_comm
      rw [Finset.sum_congr rfl hstep2]
      exact Finset.sum_comm
    have h4 : ∀ k ∈ rv.index, ∑ l ∈ rc.index,
        bowtie (mp := mp) a u * bowtie (b * mp.leftAct (rv.left k) (rc.left l))
          (mp.rightAct (rv.right k) (rc.right l) * w) =
        ∑ i ∈ ru.index, ∑ i' ∈ (ruL i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbL j).index,
          ∑ k' ∈ (rvL k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
            term ((ruL i).left i') ((ruL i).right i') (ru.right i)
              ((rbL j).left j') ((rbL j).right j') (rb.right j)
              ((rvL k).left k') ((rvL k).right k') (rv.right k)
              ((rcL l).left l') ((rcL l).right l') (rc.right l) := fun k hk ↦ by
      rw [Finset.sum_congr rfl (hstep k hk)]
      open Finset in
      simp_rw [sum_comm (s := rc.index) (t := ru.index),
        sum_comm (s := rc.index) (t := (ruL _).index),
        sum_comm (s := rc.index) (t := rb.index),
        sum_comm (s := rc.index) (t := (rbL _).index),
        sum_comm (s := rc.index) (t := (rvL k).index)]
    rw [Finset.sum_congr rfl h4]
    open Finset in
    simp_rw [sum_comm (s := rv.index) (t := ru.index),
      sum_comm (s := rv.index) (t := (ruL _).index),
      sum_comm (s := rv.index) (t := rb.index),
      sum_comm (s := rv.index) (t := (rbL _).index)]
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  calc
    ∑ i ∈ ru.index, ∑ i' ∈ (ruR i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbR j).index,
    ∑ k ∈ rv.index, ∑ k' ∈ (rvR k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcR l).index,
      term (ru.left i) ((ruR i).left i') ((ruR i).right i')
        (rb.left j) ((rbR j).left j') ((rbR j).right j')
        (rv.left k) ((rvR k).left k') ((rvR k).right k')
        (rc.left l) ((rcR l).left l') ((rcR l).right l')
      = ∑ i ∈ ru.index, ∑ i' ∈ (ruR i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbR j).index,
        ∑ k ∈ rv.index, ∑ k' ∈ (rvR k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
          term (ru.left i) ((ruR i).left i') ((ruR i).right i')
            (rb.left j) ((rbR j).left j') ((rbR j).right j')
            (rv.left k) ((rvR k).left k') ((rvR k).right k')
            ((rcL l).left l') ((rcL l).right l') (rc.right l) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦
            sum_coassoc_c mp a w (ru.left i) ((ruR i).left i') ((ruR i).right i')
              (rb.left j) ((rbR j).left j') ((rbR j).right j')
              (rv.left k) ((rvR k).left k') ((rvR k).right k') c
    _ = ∑ i ∈ ru.index, ∑ i' ∈ (ruR i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbR j).index,
        ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
          term (ru.left i) ((ruR i).left i') ((ruR i).right i')
            (rb.left j) ((rbR j).left j') ((rbR j).right j')
            ((rvL k).left k') ((rvL k).right k') (rv.right k)
            ((rcL l).left l') ((rcL l).right l') (rc.right l) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        have hswap : ∀ (f : (H × H) → (H × H) → (A × A) → (A × A) → BicrossedProduct mp),
            ∑ k ∈ rv.index, ∑ k' ∈ (rvR k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
              f k k' l l' =
            ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index, ∑ k ∈ rv.index, ∑ k' ∈ (rvR k).index,
              f k k' l l' := fun f ↦ by
          simp_rw [Finset.sum_comm (s := (rvR _).index) (t := rc.index),
            Finset.sum_comm (s := (rvR _).index) (t := (rcL _).index),
            Finset.sum_comm (s := rv.index) (t := rc.index),
            Finset.sum_comm (s := rv.index) (t := (rcL _).index)]
        have hswapR : ∀ (f : (H × H) → (H × H) → (A × A) → (A × A) → BicrossedProduct mp),
            ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
              f k k' l l' =
            ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index, ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index,
              f k k' l l' := fun f ↦ by
          simp_rw [Finset.sum_comm (s := (rvL _).index) (t := rc.index),
            Finset.sum_comm (s := (rvL _).index) (t := (rcL _).index),
            Finset.sum_comm (s := rv.index) (t := rc.index),
            Finset.sum_comm (s := rv.index) (t := (rcL _).index)]
        rw [hswap, hswapR]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦
          sum_coassoc_v mp a w (ru.left i) ((ruR i).left i') ((ruR i).right i')
            (rb.left j) ((rbR j).left j') ((rbR j).right j')
            v ((rcL l).left l') ((rcL l).right l') (rc.right l)
    _ = ∑ i ∈ ru.index, ∑ i' ∈ (ruR i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbL j).index,
        ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
          term (ru.left i) ((ruR i).left i') ((ruR i).right i')
            ((rbL j).left j') ((rbL j).right j') (rb.right j)
            ((rvL k).left k') ((rvL k).right k') (rv.right k)
            ((rcL l).left l') ((rcL l).right l') (rc.right l) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
        have hswap24 : ∀ (s₂ : (A × A) → Finset (A × A))
            (f : (A × A) → (A × A) → (H × H) → (H × H) → (A × A) → (A × A) →
              BicrossedProduct mp),
            ∑ j ∈ rb.index, ∑ j' ∈ s₂ j, ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index,
            ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index, f j j' k k' l l' =
            ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
            ∑ j ∈ rb.index, ∑ j' ∈ s₂ j, f j j' k k' l l' := fun s₂ f ↦ by
          open Finset in
          simp_rw [sum_comm (s := s₂ _) (t := rv.index), sum_comm (s := s₂ _) (t := (rvL _).index),
            sum_comm (s := s₂ _) (t := rc.index), sum_comm (s := s₂ _) (t := (rcL _).index),
            sum_comm (s := rb.index) (t := rv.index), sum_comm (s := rb.index) (t := (rvL _).index),
            sum_comm (s := rb.index) (t := rc.index), sum_comm (s := rb.index) (t := (rcL _).index)]
        rw [hswap24 (fun j ↦ (rbR j).index), hswap24 (fun j ↦ (rbL j).index)]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦
          sum_coassoc_b mp a w (ru.left i) ((ruR i).left i') ((ruR i).right i')
            b ((rvL k).left k') ((rvL k).right k') (rv.right k)
            ((rcL l).left l') ((rcL l).right l') (rc.right l)
    _ = ∑ i ∈ ru.index, ∑ i' ∈ (ruL i).index, ∑ j ∈ rb.index, ∑ j' ∈ (rbL j).index,
        ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
          term ((ruL i).left i') ((ruL i).right i') (ru.right i)
            ((rbL j).left j') ((rbL j).right j') (rb.right j)
            ((rvL k).left k') ((rvL k).right k') (rv.right k)
            ((rcL l).left l') ((rcL l).right l') (rc.right l) := by
        have hswap26 : ∀ (s₂ : (H × H) → Finset (H × H))
            (f : (H × H) → (H × H) → (A × A) → (A × A) → (H × H) → (H × H) →
              (A × A) → (A × A) → BicrossedProduct mp),
            ∑ i ∈ ru.index, ∑ i' ∈ s₂ i, ∑ j ∈ rb.index, ∑ j' ∈ (rbL j).index,
            ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index, ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index,
              f i i' j j' k k' l l' =
            ∑ j ∈ rb.index, ∑ j' ∈ (rbL j).index, ∑ k ∈ rv.index, ∑ k' ∈ (rvL k).index,
            ∑ l ∈ rc.index, ∑ l' ∈ (rcL l).index, ∑ i ∈ ru.index, ∑ i' ∈ s₂ i,
              f i i' j j' k k' l l' := fun s₂ f ↦ by
          open Finset in
          simp_rw [sum_comm (s := s₂ _) (t := rb.index), sum_comm (s := s₂ _) (t := (rbL _).index),
            sum_comm (s := s₂ _) (t := rv.index), sum_comm (s := s₂ _) (t := (rvL _).index),
            sum_comm (s := s₂ _) (t := rc.index), sum_comm (s := s₂ _) (t := (rcL _).index),
            sum_comm (s := ru.index) (t := rb.index), sum_comm (s := ru.index) (t := (rbL _).index),
            sum_comm (s := ru.index) (t := rv.index), sum_comm (s := ru.index) (t := (rvL _).index),
            sum_comm (s := ru.index) (t := rc.index), sum_comm (s := ru.index) (t := (rcL _).index)]
        rw [hswap26 (fun i ↦ (ruR i).index), hswap26 (fun i ↦ (ruL i).index)]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦
          sum_coassoc_u mp a w u ((rbL j).left j') ((rbL j).right j') (rb.right j)
            ((rvL k).left k') ((rvL k).right k') (rv.right k)
            ((rcL l).left l') ((rcL l).right l') (rc.right l)

/-- Associative semiring instance on `BicrossedProduct mp`. -/
noncomputable instance instSemiring : Semiring (BicrossedProduct mp) where
  __ := instNonUnitalNonAssocSemiring
  __ := instOne
  one_mul x := by
    induction x using inductionOn with
    | hbowtie a u => change bowtie (mp := mp) 1 1 * bowtie a u = _; simp
    | hadd y z hy hz => rw [mul_add, hy, hz]
  mul_one x := by
    induction x using inductionOn with
    | hbowtie a u => change bowtie (mp := mp) a u * bowtie 1 1 = _; simp
    | hadd y z hy hz => rw [add_mul, hy, hz]
  mul_assoc x y z := by
    induction x using inductionOn with
    | hbowtie a u =>
      induction y using inductionOn with
      | hbowtie b v =>
        induction z using inductionOn with
        | hbowtie c w => exact bowtie_mul_assoc mp a b c u v w
        | hadd _ _ hz₁ hz₂ => simp only [mul_add, hz₁, hz₂]
      | hadd _ _ hy₁ hy₂ => simp only [mul_add, add_mul, hy₁, hy₂]
    | hadd _ _ hx₁ hx₂ => simp only [add_mul, hx₁, hx₂]

/-- Associative ring instance on `BicrossedProduct mp` when `R`, `A`, and `H` are rings. -/
noncomputable instance instRing {R' : Type u} {A' : Type v} {H' : Type w} [CommRing R']
    [Ring A'] [Bialgebra R' A'] [Ring H'] [Bialgebra R' H'] {mp' : MatchedPair R' A' H'} :
    Ring (BicrossedProduct mp') where
  __ := instSemiring
  __ := instAddCommGroup

/-- $R$-algebra structure on `BicrossedProduct mp`, with `algebraMap R (BicrossedProduct mp) r =
r • 1`. -/
noncomputable instance instAlgebra : Algebra R (BicrossedProduct mp) :=
  Algebra.ofModule
    (fun r x y ↦ by
      change mulLinearMap mp (r • x) y = r • mulLinearMap mp x y
      rw [map_smul, LinearMap.smul_apply])
    (fun r x y ↦ by
      change mulLinearMap mp x (r • y) = r • mulLinearMap mp x y
      rw [map_smul])

/-- Evaluation of `algebraMap R (BicrossedProduct mp) r` as `bowtie (algebraMap R A r) 1`. -/
@[simp, grind =]
theorem algebraMap_apply (r : R) :
    algebraMap R (BicrossedProduct mp) r = bowtie (algebraMap R A r) (1 : H) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_bowtie, Algebra.smul_def, mul_one]

/-- Evaluation of `algebraMap R (BicrossedProduct mp) r` as `bowtie 1 (algebraMap R H r)`. -/
theorem algebraMap_apply_right (r : R) :
    algebraMap R (BicrossedProduct mp) r = bowtie (1 : A) (algebraMap R H r) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_bowtie, ← bowtie_smul, Algebra.smul_def,
    mul_one]

private lemma counit_bowtie_mul_bowtie (mp : MatchedPair R A H) (a b : A) (u v : H) :
    Coalgebra.counit (R := R) (bowtie (mp := mp) a u * bowtie b v) =
      Coalgebra.counit (R := R) (bowtie (mp := mp) a u) *
        Coalgebra.counit (R := R) (bowtie (mp := mp) b v) := by
  rw [bowtie_mul_bowtie a b (ℛ R u) (ℛ R b) v, map_sum]
  have h1 : ∀ i ∈ (ℛ R u).index, ∑ j ∈ (ℛ R b).index,
      Coalgebra.counit (R := R)
        (bowtie (mp := mp) (a * mp.leftAct ((ℛ R u).left i) ((ℛ R b).left j))
          (mp.rightAct ((ℛ R u).right i) ((ℛ R b).right j) * v)) =
      (Coalgebra.counit (R := R) ((ℛ R u).left i) *
          Coalgebra.counit (R := R) ((ℛ R u).right i)) *
        (Coalgebra.counit (R := R) a * Coalgebra.counit (R := R) b *
          Coalgebra.counit (R := R) v) := fun i _ ↦ by
    simp only [counit_bowtie, Bialgebra.counit_mul, mp.counit_leftAct, mp.counit_rightAct]
    have hsum : ∑ j ∈ (ℛ R b).index,
        (Coalgebra.counit (R := R) a *
          (Coalgebra.counit (R := R) ((ℛ R u).left i) *
            Coalgebra.counit (R := R) ((ℛ R b).left j))) *
        (Coalgebra.counit (R := R) ((ℛ R u).right i) *
          Coalgebra.counit (R := R) ((ℛ R b).right j) * Coalgebra.counit (R := R) v) =
        (Coalgebra.counit (R := R) ((ℛ R u).left i) *
          Coalgebra.counit (R := R) ((ℛ R u).right i)) *
          (Coalgebra.counit (R := R) a *
            (∑ j ∈ (ℛ R b).index, Coalgebra.counit (R := R) ((ℛ R b).left j) *
              Coalgebra.counit (R := R) ((ℛ R b).right j)) *
            Coalgebra.counit (R := R) v) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum, sum_counit_mul_counit (ℛ R b)]
  simp_rw [map_sum]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, sum_counit_mul_counit (ℛ R u)]
  simp only [counit_bowtie]
  ring

private noncomputable def comulMidCell (mp : MatchedPair R A H) (swap : Bool)
    (a₁ a₂ : A) (v₁ v₂ : H) (u₁ u₂ u₃ u₄ : H) (b₁ b₂ b₃ b₄ : A) :
    BicrossedProduct mp ⊗[R] BicrossedProduct mp :=
  if swap then
    bowtie (mp := mp) (a₁ * mp.leftAct u₁ b₁) (mp.rightAct u₂ b₂ * v₁) ⊗ₜ[R]
      bowtie (mp := mp) (a₂ * mp.leftAct u₃ b₃) (mp.rightAct u₄ b₄ * v₂)
  else
    bowtie (mp := mp) (a₁ * mp.leftAct u₁ b₁) (mp.rightAct u₃ b₃ * v₁) ⊗ₜ[R]
      bowtie (mp := mp) (a₂ * mp.leftAct u₂ b₂) (mp.rightAct u₄ b₄ * v₂)

private noncomputable def comulMidQuadU (mp : MatchedPair R A H) (swap : Bool)
    (a₁ a₂ : A) (v₁ v₂ : H) (b₁ b₂ b₃ b₄ : A) :
    H →ₗ[R] H →ₗ[R] H →ₗ[R] H →ₗ[R] BicrossedProduct mp ⊗[R] BicrossedProduct mp :=
  mkLin4 (fun u₁ u₂ u₃ u₄ ↦ comulMidCell mp swap a₁ a₂ v₁ v₂ u₁ u₂ u₃ u₄ b₁ b₂ b₃ b₄)
    (fun _ _ _ _ _ ↦ by
      cases swap <;> simp [comulMidCell, map_add, mul_add, _root_.TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by
      cases swap <;>
        simp [comulMidCell, map_smul, Algebra.mul_smul_comm, _root_.TensorProduct.smul_tmul'])
    (fun _ _ _ _ _ ↦ by
      cases swap <;> simp [comulMidCell, map_add, add_mul, mul_add, bowtie_add, add_bowtie,
        _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by
      cases swap <;>
        simp [-smul_bowtie, ← smul_bowtie, comulMidCell, map_smul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by
      cases swap <;> simp [comulMidCell, map_add, add_mul, mul_add, bowtie_add, add_bowtie,
        _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by
      cases swap <;>
        simp [-smul_bowtie, ← smul_bowtie, comulMidCell, map_smul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by
      cases swap <;> simp [comulMidCell, map_add, add_mul, _root_.TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by
      cases swap <;>
        simp [-smul_bowtie, ← smul_bowtie, comulMidCell, map_smul, Algebra.smul_mul_assoc,
          _root_.TensorProduct.tmul_smul])

private noncomputable def comulMidQuadB (mp : MatchedPair R A H) (swap : Bool)
    (a₁ a₂ : A) (v₁ v₂ : H) (u₁ u₂ u₃ u₄ : H) :
    A →ₗ[R] A →ₗ[R] A →ₗ[R] A →ₗ[R] BicrossedProduct mp ⊗[R] BicrossedProduct mp :=
  mkLin4 (fun b₁ b₂ b₃ b₄ ↦ comulMidCell mp swap a₁ a₂ v₁ v₂ u₁ u₂ u₃ u₄ b₁ b₂ b₃ b₄)
    (fun _ _ _ _ _ ↦ by
      cases swap <;> simp [comulMidCell, map_add, mul_add, _root_.TensorProduct.add_tmul])
    (fun _ _ _ _ _ ↦ by
      cases swap <;>
        simp [comulMidCell, map_smul, Algebra.mul_smul_comm, _root_.TensorProduct.smul_tmul'])
    (fun _ _ _ _ _ ↦ by
      cases swap <;> simp [comulMidCell, map_add, add_mul, mul_add, bowtie_add, add_bowtie,
        _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by
      cases swap <;>
        simp [-smul_bowtie, ← smul_bowtie, comulMidCell, map_smul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by
      cases swap <;> simp [comulMidCell, map_add, add_mul, mul_add, bowtie_add, add_bowtie,
        _root_.TensorProduct.add_tmul, _root_.TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by
      cases swap <;>
        simp [-smul_bowtie, ← smul_bowtie, comulMidCell, map_smul, Algebra.mul_smul_comm,
          Algebra.smul_mul_assoc, _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul])
    (fun _ _ _ _ _ ↦ by
      cases swap <;> simp [comulMidCell, map_add, add_mul, _root_.TensorProduct.tmul_add])
    (fun _ _ _ _ _ ↦ by
      cases swap <;>
        simp [-smul_bowtie, ← smul_bowtie, comulMidCell, map_smul, Algebra.smul_mul_assoc,
          _root_.TensorProduct.tmul_smul])

private lemma comul_bowtie_mul_bowtie_mid (mp : MatchedPair R A H) (u : H) (b : A)
    (a₁ a₂ : A) (v₁ v₂ : H) :
    let ru := ℛ R u; let rb := ℛ R b
    let ruL := fun i ↦ ℛ R (ru.left i); let ruR := fun i ↦ ℛ R (ru.right i)
    let rbL := fun j ↦ ℛ R (rb.left j); let rbR := fun j ↦ ℛ R (rb.right j)
    ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
    ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
      comulMidCell mp false a₁ a₂ v₁ v₂
        ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR)
        ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) =
    ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
    ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
      comulMidCell mp true a₁ a₂ v₁ v₂
        ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR)
        ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) := by
  let ru := ℛ R u; let rb := ℛ R b
  let ruL := fun i ↦ ℛ R (ru.left i); let ruR := fun i ↦ ℛ R (ru.right i)
  let rbL := fun j ↦ ℛ R (rb.left j); let rbR := fun j ↦ ℛ R (rb.right j)
  let ruRL := fun i iR ↦ ℛ R ((ruR i).left iR)
  let rbRL := fun j jR ↦ ℛ R ((rbR j).left jR)
  have hReassoc : ∀ swap : Bool,
      ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
      ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
        comulMidQuadU mp swap a₁ a₂ v₁ v₂
          ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR)
          ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR) =
      ∑ i ∈ ru.index, ∑ iR ∈ (ruR i).index, ∑ j ∈ rb.index, ∑ jR ∈ (rbR j).index,
      ∑ iRL ∈ (ruRL i iR).index, ∑ jRL ∈ (rbRL j jR).index,
        comulMidQuadB mp swap a₁ a₂ v₁ v₂
          (ru.left i) ((ruRL i iR).left iRL) ((ruRL i iR).right iRL) ((ruR i).right iR)
          (rb.left j) ((rbRL j jR).left jRL) ((rbRL j jR).right jRL) ((rbR j).right jR) := by
    intro swap
    have hU : ∀ j ∈ rb.index, ∀ jL ∈ (rbL j).index, ∀ jR ∈ (rbR j).index,
        ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
          comulMidQuadU mp swap a₁ a₂ v₁ v₂
            ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR)
            ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR) =
        ∑ i ∈ ru.index, ∑ iR ∈ (ruR i).index, ∑ iRL ∈ (ruRL i iR).index,
          comulMidQuadB mp swap a₁ a₂ v₁ v₂
            (ru.left i) ((ruRL i iR).left iRL) ((ruRL i iR).right iRL) ((ruR i).right iR)
            ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) :=
      fun j _ jL _ jR _ ↦ reassoc_four (comulMidQuadU mp swap a₁ a₂ v₁ v₂
        ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR)) u
    have hLcomm :
        ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
        ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
          comulMidQuadU mp swap a₁ a₂ v₁ v₂
            ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR)
            ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR) =
        ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
        ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
          comulMidQuadU mp swap a₁ a₂ v₁ v₂
            ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR)
            ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR) := by
      open Finset in
      simp_rw [sum_comm (s := (ruR _).index) (t := rb.index),
        sum_comm (s := (ruR _).index) (t := (rbL _).index),
        sum_comm (s := (ruR _).index) (t := (rbR _).index),
        sum_comm (s := (ruL _).index) (t := rb.index),
        sum_comm (s := (ruL _).index) (t := (rbL _).index),
        sum_comm (s := (ruL _).index) (t := (rbR _).index),
        sum_comm (s := ru.index) (t := rb.index), sum_comm (s := ru.index) (t := (rbL _).index),
        sum_comm (s := ru.index) (t := (rbR _).index)]
    have hU' :
        ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
        ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
          comulMidQuadU mp swap a₁ a₂ v₁ v₂
            ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR)
            ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR) =
        ∑ i ∈ ru.index, ∑ iR ∈ (ruR i).index, ∑ iRL ∈ (ruRL i iR).index,
        ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
          comulMidQuadB mp swap a₁ a₂ v₁ v₂
            (ru.left i) ((ruRL i iR).left iRL) ((ruRL i iR).right iRL) ((ruR i).right iR)
            ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) := by
      simp_rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun jL hjL ↦
        Finset.sum_congr rfl fun jR hjR ↦ hU j hj jL hjL jR hjR]
      have stepA : ∀ (s : Finset (A × A))
          (g : A × A → H × H → H × H → H × H → BicrossedProduct mp ⊗[R] BicrossedProduct mp),
          ∑ x ∈ s, ∑ i ∈ ru.index, ∑ iR ∈ (ruR i).index, ∑ iRL ∈ (ruRL i iR).index, g x i iR iRL =
            ∑ i ∈ ru.index, ∑ iR ∈ (ruR i).index, ∑ iRL ∈ (ruRL i iR).index,
              ∑ x ∈ s, g x i iR iRL := by
        intro s g; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun iR _ ↦ Finset.sum_comm
      rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun jL _ ↦ stepA _ _,
        Finset.sum_congr rfl fun j _ ↦ stepA _ _, stepA _ _]
    have hTail :
        ∑ i ∈ ru.index, ∑ iR ∈ (ruR i).index, ∑ iRL ∈ (ruRL i iR).index,
          ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
            comulMidQuadB mp swap a₁ a₂ v₁ v₂
              (ru.left i) ((ruRL i iR).left iRL) ((ruRL i iR).right iRL) ((ruR i).right iR)
              ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) =
        ∑ i ∈ ru.index, ∑ iR ∈ (ruR i).index, ∑ j ∈ rb.index, ∑ jR ∈ (rbR j).index,
          ∑ iRL ∈ (ruRL i iR).index, ∑ jRL ∈ (rbRL j jR).index,
            comulMidQuadB mp swap a₁ a₂ v₁ v₂
              (ru.left i) ((ruRL i iR).left iRL) ((ruRL i iR).right iRL) ((ruR i).right iR)
              (rb.left j) ((rbRL j jR).left jRL) ((rbRL j jR).right jRL) ((rbR j).right jR) := by
      refine Finset.sum_congr rfl fun i (_ : i ∈ ru.index) ↦
        Finset.sum_congr rfl fun iR (_ : iR ∈ (ruR i).index) ↦ ?_
      have hB : ∀ iRL ∈ (ruRL i iR).index,
          ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
            comulMidQuadB mp swap a₁ a₂ v₁ v₂
              (ru.left i) ((ruRL i iR).left iRL) ((ruRL i iR).right iRL) ((ruR i).right iR)
              ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) =
          ∑ j ∈ rb.index, ∑ jR ∈ (rbR j).index, ∑ jRL ∈ (rbRL j jR).index,
            comulMidQuadB mp swap a₁ a₂ v₁ v₂
              (ru.left i) ((ruRL i iR).left iRL) ((ruRL i iR).right iRL) ((ruR i).right iR)
              (rb.left j) ((rbRL j jR).left jRL) ((rbRL j jR).right jRL) ((rbR j).right jR) :=
        fun iRL _ ↦ reassoc_four (comulMidQuadB mp swap a₁ a₂ v₁ v₂
          (ru.left i) ((ruRL i iR).left iRL) ((ruRL i iR).right iRL) ((ruR i).right iR)) b
      rw [Finset.sum_congr rfl hB, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    exact hLcomm.trans (hU'.trans hTail)
  have hL := hReassoc false
  have hR := hReassoc true
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine Finset.sum_congr rfl fun i (_ : i ∈ ru.index) ↦
      Finset.sum_congr rfl fun iR (_ : iR ∈ (ruR i).index) ↦
      Finset.sum_congr rfl fun j (_ : j ∈ rb.index) ↦
      Finset.sum_congr rfl fun jR (_ : jR ∈ (rbR j).index) ↦ ?_
  let f₁ : H →ₗ[R] BicrossedProduct mp :=
    { toFun := fun w ↦ bowtie (mp := mp) (a₁ * mp.leftAct (ru.left i) (rb.left j)) (w * v₁)
      map_add' := fun _ _ ↦ by rw [add_mul, bowtie_add]
      map_smul' := fun _ _ ↦ by simp [-smul_bowtie, ← smul_bowtie, Algebra.smul_mul_assoc] }
  let f₂ : A →ₗ[R] BicrossedProduct mp :=
    { toFun := fun c ↦
        bowtie (mp := mp) (a₂ * c) (mp.rightAct ((ruR i).right iR) ((rbR j).right jR) * v₂)
      map_add' := fun _ _ ↦ by rw [mul_add, add_bowtie]
      map_smul' := fun _ _ ↦ by simp [-smul_bowtie, ← smul_bowtie, Algebra.mul_smul_comm] }
  have hK := congrArg (_root_.TensorProduct.map f₁ f₂) (mp.mp3_eq_sum (ruRL i iR) (rbRL j jR))
  simp only [map_sum, _root_.TensorProduct.map_tmul, f₁, f₂, LinearMap.coe_mk, AddHom.coe_mk] at hK
  simpa only [comulMidQuadB, mkLin4, mkLin3, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
    comulMidCell, Bool.false_eq_true, ↓reduceIte] using hK.symm

private lemma comul_bowtie_mul_bowtie (mp : MatchedPair R A H) (a b : A) (u v : H) :
    Coalgebra.comul (R := R) (bowtie (mp := mp) a u * bowtie b v) =
      Coalgebra.comul (R := R) (bowtie (mp := mp) a u) *
        Coalgebra.comul (R := R) (bowtie (mp := mp) b v) := by
  let ra := ℛ R a; let ru := ℛ R u; let rb := ℛ R b; let rv := ℛ R v
  let ruL := fun i ↦ ℛ R (ru.left i); let ruR := fun i ↦ ℛ R (ru.right i)
  let rbL := fun j ↦ ℛ R (rb.left j); let rbR := fun j ↦ ℛ R (rb.right j)
  have hLHS : Coalgebra.comul (R := R) (bowtie (mp := mp) a u * bowtie b v) =
      ∑ p ∈ ra.index, ∑ q ∈ rv.index,
      ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
      ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
        comulMidCell mp false (ra.left p) (ra.right p) (rv.left q) (rv.right q)
          ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR)
          ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) := by
    rw [bowtie_mul_bowtie a b ru rb v, map_sum]
    have h1 : ∀ i ∈ ru.index, ∑ j ∈ rb.index,
        Coalgebra.comul (R := R) (bowtie (mp := mp) (a * mp.leftAct (ru.left i) (rb.left j))
          (mp.rightAct (ru.right i) (rb.right j) * v)) =
        ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index, ∑ j ∈ rb.index,
        ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index, ∑ p ∈ ra.index, ∑ q ∈ rv.index,
          comulMidCell mp false (ra.left p) (ra.right p) (rv.left q) (rv.right q)
            ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR)
            ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) :=
      fun i _ ↦ by
        have hstep : ∀ j ∈ rb.index,
            Coalgebra.comul (R := R) (bowtie (mp := mp) (a * mp.leftAct (ru.left i) (rb.left j))
              (mp.rightAct (ru.right i) (rb.right j) * v)) =
            ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
            ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index, ∑ p ∈ ra.index, ∑ q ∈ rv.index,
              comulMidCell mp false (ra.left p) (ra.right p) (rv.left q) (rv.right q)
                ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR)
                ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) :=
          fun j _ ↦ by
            let rL := leftActRepr mp (ruL i) (rbL j)
            let rR := rightActRepr mp (ruR i) (rbR j)
            rw [comul_bowtie_eq_sum (ra.mul rL) (rR.mul rv)]
            simp only [Coalgebra.Repr.mul_index, Finset.sum_product, Coalgebra.Repr.mul_left,
              Coalgebra.Repr.mul_right, rL, rR, leftActRepr, rightActRepr]
            simp_rw [Finset.sum_comm (s := ra.index) (t := (ruL i).index),
              Finset.sum_comm (s := ra.index) (t := (rbL j).index),
              Finset.sum_comm (s := ra.index) (t := (ruR i).index),
              Finset.sum_comm (s := ra.index) (t := (rbR j).index),
              Finset.sum_comm (s := (rbL j).index) (t := (ruR i).index)]
            unfold comulMidCell
            simp only [Bool.false_eq_true, ↓reduceIte]
        rw [Finset.sum_congr rfl hstep]
        simp_rw [Finset.sum_comm (s := rb.index) (t := (ruL i).index),
          Finset.sum_comm (s := rb.index) (t := (ruR i).index)]
    simp_rw [map_sum]
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.sum_comm (s := (rbR _).index) (t := ra.index),
      Finset.sum_comm (s := (rbL _).index) (t := ra.index),
      Finset.sum_comm (s := rb.index) (t := ra.index),
      Finset.sum_comm (s := (ruR _).index) (t := ra.index),
      Finset.sum_comm (s := (ruL _).index) (t := ra.index),
      Finset.sum_comm (s := ru.index) (t := ra.index),
      Finset.sum_comm (s := (rbR _).index) (t := rv.index),
      Finset.sum_comm (s := (rbL _).index) (t := rv.index),
      Finset.sum_comm (s := rb.index) (t := rv.index),
      Finset.sum_comm (s := (ruR _).index) (t := rv.index),
      Finset.sum_comm (s := (ruL _).index) (t := rv.index),
      Finset.sum_comm (s := ru.index) (t := rv.index)]
  have hRHS : Coalgebra.comul (R := R) (bowtie (mp := mp) a u) *
        Coalgebra.comul (R := R) (bowtie (mp := mp) b v) =
      ∑ p ∈ ra.index, ∑ q ∈ rv.index,
      ∑ i ∈ ru.index, ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
      ∑ j ∈ rb.index, ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
        comulMidCell mp true (ra.left p) (ra.right p) (rv.left q) (rv.right q)
          ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR)
          ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) := by
    rw [comul_bowtie_eq_sum ra ru, comul_bowtie_eq_sum rb rv, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    have hstep : ∀ (p : _) (i : _) (j : _) (q : _),
        (bowtie (mp := mp) (ra.left p) (ru.left i) ⊗ₜ[R] bowtie (ra.right p) (ru.right i)) *
          (bowtie (rb.left j) (rv.left q) ⊗ₜ[R] bowtie (rb.right j) (rv.right q)) =
        ∑ iL ∈ (ruL i).index, ∑ iR ∈ (ruR i).index,
        ∑ jL ∈ (rbL j).index, ∑ jR ∈ (rbR j).index,
          comulMidCell mp true (ra.left p) (ra.right p) (rv.left q) (rv.right q)
            ((ruL i).left iL) ((ruL i).right iL) ((ruR i).left iR) ((ruR i).right iR)
            ((rbL j).left jL) ((rbL j).right jL) ((rbR j).left jR) ((rbR j).right jR) :=
      fun p i j q ↦ by
        rw [Algebra.TensorProduct.tmul_mul_tmul,
          bowtie_mul_bowtie _ _ (ruL i) (rbL j) (rv.left q),
          bowtie_mul_bowtie _ _ (ruR i) (rbR j) (rv.right q),
          _root_.TensorProduct.sum_tmul]
        simp_rw [_root_.TensorProduct.sum_tmul, _root_.TensorProduct.tmul_sum, comulMidCell,
          ite_true, Finset.sum_comm (s := (rbL j).index) (t := (ruR i).index)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun q _ ↦ hstep p i j q]
    simp_rw [Finset.sum_comm (s := rb.index) (t := rv.index)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.sum_comm (s := rb.index) (t := (ruL i).index),
      Finset.sum_comm (s := rb.index) (t := (ruR i).index)]
  rw [hLHS, hRHS]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
    comul_bowtie_mul_bowtie_mid mp u b (ra.left p) (ra.right p) (rv.left q) (rv.right q)

/-- $R$-bialgebra instance on `BicrossedProduct mp`. -/
noncomputable instance instBialgebra : Bialgebra R (BicrossedProduct mp) :=
  Bialgebra.mk' R (BicrossedProduct mp)
    (by simp [one_def, Bialgebra.counit_one])
    (fun {x y} ↦ by
      induction x using inductionOn with
      | hbowtie a u =>
        induction y using inductionOn with
        | hbowtie b v => exact counit_bowtie_mul_bowtie mp a b u v
        | hadd y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | hadd x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂])
    (by
      rw [one_def, comul_bowtie_eq_sum (reprOne (R := R) (B := A)) (reprOne (R := R) (B := H))]
      simp [reprOne, one_def, Algebra.TensorProduct.one_def])
    (fun {x y} ↦ by
      induction x using inductionOn with
      | hbowtie a u =>
        induction y using inductionOn with
        | hbowtie b v => exact comul_bowtie_mul_bowtie mp a b u v
        | hadd y₁ y₂ hy₁ hy₂ => simp only [mul_add, map_add, hy₁, hy₂]
      | hadd x₁ x₂ hx₁ hx₂ => simp only [add_mul, map_add, hx₁, hx₂])

end BialgebraInst
/-! ### 3. Canonical inclusions, retractions, Hopf algebra, and universal property -/

section Morphisms
variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [Bialgebra R A]
  [Semiring H] [Bialgebra R H] (mp : MatchedPair R A H)

/-- Canonical $R$-bialgebra embedding $A \to A \bowtie H$ sending $a \mapsto a \bowtie 1$. -/
noncomputable def includeLeft : A →ₐc[R] BicrossedProduct mp where
  toFun a := bowtie a 1
  map_one' := rfl
  map_mul' a b := (bowtie_one_mul_bowtie a b 1).symm
  map_add' _ _ := add_bowtie _ _ 1
  map_smul' r a := (smul_bowtie r a 1).symm
  counit_comp := LinearMap.ext fun a ↦ by simp
  map_comp_comul := LinearMap.ext fun a ↦ by
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [comul_bowtie_eq_sum (ℛ R a) (reprOne (R := R) (B := H)), ← (ℛ R a).eq, map_sum]
    simp [reprOne]

/-- Canonical $R$-bialgebra embedding $H \to A \bowtie H$ sending $u \mapsto 1 \bowtie u$. -/
noncomputable def includeRight : H →ₐc[R] BicrossedProduct mp where
  toFun u := bowtie 1 u
  map_one' := rfl
  map_mul' u v := (bowtie_mul_one_bowtie 1 u v).symm
  map_add' _ _ := bowtie_add 1 _ _
  map_smul' r u := by
    simp only [RingHom.id_apply, bowtie_smul, smul_bowtie]
  counit_comp := LinearMap.ext fun u ↦ by simp
  map_comp_comul := LinearMap.ext fun u ↦ by
    dsimp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [comul_bowtie_eq_sum (reprOne (R := R) (B := A)) (ℛ R u), ← (ℛ R u).eq, map_sum]
    simp [reprOne]

@[simp, grind =] theorem includeLeft_apply (a : A) : includeLeft mp a = bowtie a 1 := rfl

@[simp, grind =] theorem includeRight_apply (u : H) : includeRight mp u = bowtie 1 u := rfl

@[grind =]
theorem includeLeft_mul_includeRight (a : A) (u : H) :
    includeLeft mp a * includeRight mp u = bowtie a u := by
  simp only [includeLeft_apply, includeRight_apply, bowtie_mul_one_bowtie, one_mul]

/-- Canonical $R$-coalgebra retraction `BicrossedProduct mp →ₗc[R] A`,
sending `a ⋈ u ↦ ε(u) • a`. -/
noncomputable def counitRetractLeft : BicrossedProduct mp →ₗc[R] A :=
  TauCeti.Bialgebra.TensorProduct.projectLeft.toCoalgHom.comp (toTensorCoalgEquiv mp).toCoalgHom

/-- Canonical $R$-coalgebra retraction `BicrossedProduct mp →ₗc[R] H`,
sending `a ⋈ u ↦ ε(a) • u`. -/
noncomputable def counitRetractRight : BicrossedProduct mp →ₗc[R] H :=
  TauCeti.Bialgebra.TensorProduct.projectRight.toCoalgHom.comp (toTensorCoalgEquiv mp).toCoalgHom

@[simp, grind =]
theorem counitRetractLeft_bowtie (a : A) (u : H) :
    counitRetractLeft mp (bowtie a u) = Coalgebra.counit (R := R) u • a := by
  change TauCeti.Bialgebra.TensorProduct.projectLeft (R := R) (a ⊗ₜ[R] u) = _; simp

@[simp, grind =]
theorem counitRetractRight_bowtie (a : A) (u : H) :
    counitRetractRight mp (bowtie a u) = Coalgebra.counit (R := R) a • u := by
  change TauCeti.Bialgebra.TensorProduct.projectRight (R := R) (a ⊗ₜ[R] u) = _; simp

@[simp]
theorem counitRetractLeft_comp_includeLeft :
    (counitRetractLeft mp).comp (includeLeft mp).toCoalgHom = CoalgHom.id R A :=
  CoalgHom.ext fun a ↦ by simp [BialgHom.toCoalgHom_apply]

@[simp]
theorem counitRetractRight_comp_includeRight :
    (counitRetractRight mp).comp (includeRight mp).toCoalgHom = CoalgHom.id R H :=
  CoalgHom.ext fun u ↦ by simp [BialgHom.toCoalgHom_apply]

/-- The canonical left inclusion `includeLeft mp : A →ₐc[R] BicrossedProduct mp` is injective. -/
theorem includeLeft_injective : Function.Injective (includeLeft mp) :=
  fun _ _ h ↦ by simpa using congrArg (counitRetractLeft mp) h

/-- The canonical right inclusion `includeRight mp : H →ₐc[R] BicrossedProduct mp` is injective. -/
theorem includeRight_injective : Function.Injective (includeRight mp) :=
  fun _ _ h ↦ by simpa using congrArg (counitRetractRight mp) h

end Morphisms
section HopfInst
variable {R : Type u} {A : Type v} {H : Type w} [CommSemiring R] [Semiring A] [HopfAlgebra R A]
  [Semiring H] [HopfAlgebra R H] {mp : MatchedPair R A H}

/-- Underlying $R$-linear antipode map on `BicrossedProduct mp`, sending
`a ⋈ u ↦ (1 ⋈ S_H(u)) * (S_A(a) ⋈ 1)`. -/
noncomputable def antipodeLinearMap (mp : MatchedPair R A H) :
    BicrossedProduct mp →ₗ[R] BicrossedProduct mp :=
  (_root_.TensorProduct.lift <| LinearMap.mk₂ R
    (fun a u ↦ includeRight mp (HopfAlgebra.antipode R u) *
      includeLeft mp (HopfAlgebra.antipode R a))
    (fun _ _ _ ↦ by rw [map_add, map_add, mul_add])
    (fun _ _ _ ↦ by rw [map_smul, map_smul, Algebra.mul_smul_comm])
    (fun _ _ _ ↦ by rw [map_add, map_add, add_mul])
    (fun _ _ _ ↦ by rw [map_smul, map_smul, Algebra.smul_mul_assoc])) ∘ₗ
    (toTensorLinearEquiv mp).toLinearMap

private lemma antipodeLinearMap_bowtie (a : A) (u : H) :
    antipodeLinearMap mp (bowtie a u) =
      includeRight mp (HopfAlgebra.antipode R u) * includeLeft mp (HopfAlgebra.antipode R a) :=
  rfl

/-- $R$-Hopf algebra instance on `BicrossedProduct mp` when `A` and `H` are $R$-Hopf algebras,
with antipode `S(a ⋈ u) = (1 ⋈ S_H(u))(S_A(a) ⋈ 1)`. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (BicrossedProduct mp) where
  antipode := antipodeLinearMap mp
  mul_antipode_rTensor_comul := linearMap_ext fun a u ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_bowtie_eq_sum (ℛ R a) (ℛ R u),
      map_sum, map_sum, Finset.sum_congr rfl (fun _ _ ↦ by rw [map_sum, map_sum]), Finset.sum_comm]
    have h1 : ∀ j ∈ (ℛ R u).index, ∑ i ∈ (ℛ R a).index,
        LinearMap.mul' R (BicrossedProduct mp) ((antipodeLinearMap mp).rTensor _
          (bowtie ((ℛ R a).left i) ((ℛ R u).left j) ⊗ₜ[R]
            bowtie ((ℛ R a).right i) ((ℛ R u).right j))) =
        Coalgebra.counit (R := R) a •
          (includeRight mp (HopfAlgebra.antipode R ((ℛ R u).left j)) *
            includeRight mp ((ℛ R u).right j)) := fun j _ ↦ by
      simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, antipodeLinearMap_bowtie]
      simp only [← includeLeft_mul_includeRight, mul_assoc]
      have hmid : ∑ i ∈ (ℛ R a).index,
          includeRight mp (HopfAlgebra.antipode R ((ℛ R u).left j)) *
            (includeLeft mp (HopfAlgebra.antipode R ((ℛ R a).left i)) *
              (includeLeft mp ((ℛ R a).right i) * includeRight mp ((ℛ R u).right j))) =
          includeRight mp (HopfAlgebra.antipode R ((ℛ R u).left j)) *
            (includeLeft mp (∑ i ∈ (ℛ R a).index,
              HopfAlgebra.antipode R ((ℛ R a).left i) * (ℛ R a).right i) *
              includeRight mp ((ℛ R u).right j)) := by
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, mul_assoc]
      rw [hmid, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ R a),
        AlgHomClass.commutes (includeLeft mp), Algebra.algebraMap_eq_smul_one,
        Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm]
    have hu : ∑ j ∈ (ℛ R u).index,
        includeRight mp (HopfAlgebra.antipode R ((ℛ R u).left j)) *
          includeRight mp ((ℛ R u).right j) =
        algebraMap R (BicrossedProduct mp) (Coalgebra.counit (R := R) u) := by
      simp_rw [← map_mul, ← map_sum]
      rw [HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit (ℛ R u),
        AlgHomClass.commutes (includeRight mp)]
    rw [Finset.sum_congr rfl h1, ← Finset.smul_sum, hu, Algebra.algebraMap_eq_smul_one,
      smul_smul, Algebra.smul_def, mul_one, LinearMap.comp_apply, counit_bowtie,
      Algebra.linearMap_apply, map_mul]
  mul_antipode_lTensor_comul := linearMap_ext fun a u ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, comul_bowtie_eq_sum (ℛ R a) (ℛ R u),
      map_sum, map_sum]
    have h1 : ∀ i ∈ (ℛ R a).index, ∑ j ∈ (ℛ R u).index,
        LinearMap.mul' R (BicrossedProduct mp) ((antipodeLinearMap mp).lTensor _
          (bowtie ((ℛ R a).left i) ((ℛ R u).left j) ⊗ₜ[R]
            bowtie ((ℛ R a).right i) ((ℛ R u).right j))) =
        Coalgebra.counit (R := R) u •
          (includeLeft mp ((ℛ R a).left i) *
            includeLeft mp (HopfAlgebra.antipode R ((ℛ R a).right i))) := fun i _ ↦ by
      simp only [LinearMap.lTensor_tmul, LinearMap.mul'_apply, antipodeLinearMap_bowtie]
      simp only [← includeLeft_mul_includeRight, mul_assoc]
      have hmid : ∑ j ∈ (ℛ R u).index,
          includeLeft mp ((ℛ R a).left i) *
            (includeRight mp ((ℛ R u).left j) *
              (includeRight mp (HopfAlgebra.antipode R ((ℛ R u).right j)) *
                includeLeft mp (HopfAlgebra.antipode R ((ℛ R a).right i)))) =
          includeLeft mp ((ℛ R a).left i) *
            (includeRight mp (∑ j ∈ (ℛ R u).index,
              (ℛ R u).left j * HopfAlgebra.antipode R ((ℛ R u).right j)) *
              includeLeft mp (HopfAlgebra.antipode R ((ℛ R a).right i))) := by
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, mul_assoc]
      rw [hmid, HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ R u),
        AlgHomClass.commutes (includeRight mp), Algebra.algebraMap_eq_smul_one,
        Algebra.smul_mul_assoc, one_mul, Algebra.mul_smul_comm]
    have ha : ∑ i ∈ (ℛ R a).index,
        includeLeft mp ((ℛ R a).left i) *
          includeLeft mp (HopfAlgebra.antipode R ((ℛ R a).right i)) =
        algebraMap R (BicrossedProduct mp) (Coalgebra.counit (R := R) a) := by
      simp_rw [← map_mul, ← map_sum]
      rw [HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit (ℛ R a),
        AlgHomClass.commutes (includeLeft mp)]
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [map_sum, map_sum, h1 i hi]), ← Finset.smul_sum, ha,
      Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm, Algebra.smul_def, mul_one,
      LinearMap.comp_apply, counit_bowtie, Algebra.linearMap_apply, map_mul]

/-- Explicit formula for the antipode on pure tensors `a ⋈ u`:
`S(a ⋈ u) = (1 ⋈ S_H(u)) * (S_A(a) ⋈ 1)`. -/
@[simp, grind =]
theorem antipode_bowtie (a : A) (u : H) :
    HopfAlgebra.antipode R (bowtie (mp := mp) a u) =
      includeRight mp (HopfAlgebra.antipode R u) * includeLeft mp (HopfAlgebra.antipode R a) :=
  rfl

end HopfInst
end BicrossedProduct
end Bialgebra
