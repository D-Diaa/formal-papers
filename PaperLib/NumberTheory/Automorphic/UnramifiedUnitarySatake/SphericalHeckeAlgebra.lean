module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Commensurable Spherical Hecke Algebras and Gelfand's Commutativity Criterion

This module develops the algebraic foundations of commensurable spherical Hecke convolution
algebras `ℋ_R(G, K)` (Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos.
Pure Math. 33.1, 1979, §§1.2–1.5) directly on Mathlib `Group`, `Subgroup`, `QuotientGroup`,
`Finsupp`, and `MonoidAlgebra` structures without external commensurability axioms.

Given a group `G`, a subgroup `K : Subgroup G`, and a commutative ring `R`, a finitely supported
function on left cosets `f : (G ⧸ K) →₀ R` that is invariant under left translation by `K`
satisfies full `K`-bi-invariance `f ⟦k₁ * g * k₂⟧ = f ⟦g⟧`, and every left coset in its support
automatically has a finite `K`-orbit (`finite_orbit_of_apply_ne_zero`). Left-`K`-invariance makes
coset translation `yK ↦ leftTranslate y f` representative-independent, endowing
`SphericalHecke G K R` with an associative unital `Ring` and `Algebra R` convolution structure.
We establish Gelfand's anti-involution commutativity criterion, the canonical isomorphism
`SphericalHecke G K R ≃ₐ[R] MonoidAlgebra R (G ⧸ K)` for normal subgroups `K`, unramified
character-twist automorphisms, the unramified `GL₁` Laurent polynomial witness, and the `S₃`
non-commutativity sharpness counterexample when Gelfand's double-coset condition fails.

## Main declarations

- `UnramifiedUnitarySatake.SphericalHeckeAlgebra.leftTranslate`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.sphericalSubmodule`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.SphericalHecke`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.SphericalHecke.apply_mk_biInvariant`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.SphericalHecke.finite_orbit_of_apply_ne_zero`
- `UnramifiedUnitarySatake.SphericalHeckeAlgebra.SphericalHecke.cosetTranslate`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.SphericalHecke.instRingSphericalHecke`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.SphericalHecke.instAlgebraSphericalHecke`
- `UnramifiedUnitarySatake.SphericalHeckeAlgebra.AntiInvolution`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.gelfandCosetEquiv`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.mul_comm_of_antiInvolution`
- `UnramifiedUnitarySatake.SphericalHeckeAlgebra.normalAlgEquiv`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.botAlgEquiv`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.charTwistAlgEquiv`
- `UnramifiedUnitarySatake.SphericalHeckeAlgebra.laurentIntAlgEquiv`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.not_exists_antiInvolution_doubleCoset_perm_fin3`,
  `UnramifiedUnitarySatake.SphericalHeckeAlgebra.exists_mul_ne_mul_comm_perm_fin3`
-/

@[expose] public section

namespace UnramifiedUnitarySatake.SphericalHeckeAlgebra

noncomputable section

open QuotientGroup

/-! ### 1. Left Coset Translation and the `K`-Bi-Invariant Spherical Hecke Carrier -/

section Carrier

variable {G : Type*} [Group G] {K : Subgroup G} {R : Type*} [CommRing R]

/-- Left `G`-translation on finitely supported functions `(G ⧸ K) →₀ R`, defined by
`(leftTranslate g f) x = f (g⁻¹ • x)` via `Finsupp.equivMapDomain (MulAction.toPerm g)`. -/
def leftTranslate (g : G) : ((G ⧸ K) →₀ R) →ₗ[R] ((G ⧸ K) →₀ R) where
  toFun := Finsupp.equivMapDomain (MulAction.toPerm g)
  map_add' f₁ f₂ := by
    ext x
    simp [Finsupp.equivMapDomain_apply]
  map_smul' r f := by
    ext x
    simp [Finsupp.equivMapDomain_apply]

/-- Pointwise evaluation of `leftTranslate g f` on a left coset `x : G ⧸ K`. -/
@[simp]
theorem leftTranslate_apply (g : G) (f : (G ⧸ K) →₀ R) (x : G ⧸ K) :
    leftTranslate g f x = f (g⁻¹ • x) := rfl

/-- `leftTranslate 1` acts as the identity on `(G ⧸ K) →₀ R`. -/
@[simp]
theorem leftTranslate_one (f : (G ⧸ K) →₀ R) : leftTranslate (1 : G) f = f := by
  ext x
  simp

/-- `leftTranslate` is a left action homomorphism on `(G ⧸ K) →₀ R`. -/
@[simp]
theorem leftTranslate_mul (g₁ g₂ : G) (f : (G ⧸ K) →₀ R) :
    leftTranslate (g₁ * g₂) f = leftTranslate g₁ (leftTranslate g₂ f) := by
  ext x
  simp [mul_inv_rev, mul_smul]

/-- `leftTranslate g` sends a point-mass `Finsupp.single x r` to `Finsupp.single (g • x) r`. -/
@[simp]
theorem leftTranslate_single (g : G) (x : G ⧸ K) (r : R) :
    leftTranslate g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.equivMapDomain_single (MulAction.toPerm g) x r

/-- Summing over `leftTranslate g f` reindexes along `x ↦ g • x`. -/
theorem sum_leftTranslate {M : Type*} [AddCommMonoid M] (g : G) (f : (G ⧸ K) →₀ R)
    (h : G ⧸ K → R → M) :
    (leftTranslate g f).sum h = f.sum (fun x r => h (g • x) r) :=
  Finsupp.sum_equivMapDomain (MulAction.toPerm g) f h

end Carrier

/-- The `R`-submodule of left-`K`-invariant finitely supported functions on `G ⧸ K`. -/
def sphericalSubmodule (G : Type*) [Group G] (K : Subgroup G)
    (R : Type*) [CommRing R] : Submodule R ((G ⧸ K) →₀ R) where
  carrier := {f | ∀ ⦃k : G⦄, k ∈ K → ∀ x : G ⧸ K, f (k • x) = f x}
  zero_mem' _ _ _ := rfl
  add_mem' {f₁ f₂} hf₁ hf₂ _ hk x := by simp [hf₁ hk x, hf₂ hk x]
  smul_mem' _ {f} hf _ hk x := by simp [hf hk x]

/-- The spherical Hecke algebra carrier `ℋ_R(G, K)` of finitely supported `K`-bi-invariant
`R`-valued functions on the left coset space `G ⧸ K`. -/
structure SphericalHecke (G : Type*) [Group G] (K : Subgroup G) (R : Type*) [CommRing R] where
  /-- Underlying finitely supported function on left `K`-cosets `G ⧸ K`. -/
  toFinsupp : (G ⧸ K) →₀ R
  /-- Invariance under left translation by elements of `K`. -/
  left_invariant' : ∀ ⦃k : G⦄, k ∈ K → ∀ x : G ⧸ K, toFinsupp (k • x) = toFinsupp x

section CarrierAPI

variable {G : Type*} [Group G] {K : Subgroup G} {R : Type*} [CommRing R]

/-- Membership characterization for `sphericalSubmodule G K R`. -/
@[simp]
theorem mem_sphericalSubmodule_iff {f : (G ⧸ K) →₀ R} :
    f ∈ sphericalSubmodule G K R ↔ ∀ ⦃k : G⦄, k ∈ K → ∀ x : G ⧸ K, f (k • x) = f x :=
  Iff.rfl

namespace SphericalHecke

/-- Coercion of spherical Hecke elements to functions `(G ⧸ K) → R`. -/
instance instFunLike : FunLike (SphericalHecke G K R) (G ⧸ K) R where
  coe f := f.toFinsupp
  coe_injective f₁ f₂ h := by
    cases f₁
    cases f₂
    congr
    exact DFunLike.coe_injective h

@[simp]
theorem toFinsupp_apply (f : SphericalHecke G K R) (x : G ⧸ K) : f.toFinsupp x = f x := rfl

/-- Extensionality of spherical Hecke elements on left cosets `x : G ⧸ K`. -/
@[ext]
theorem ext {f₁ f₂ : SphericalHecke G K R} (h : ∀ x : G ⧸ K, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Injectivity of `SphericalHecke.toFinsupp`. -/
theorem toFinsupp_injective :
    Function.Injective (toFinsupp : SphericalHecke G K R → ((G ⧸ K) →₀ R)) := by
  intro f₁ f₂ h
  ext x
  exact congrArg (fun u : (G ⧸ K) →₀ R => u x) h

/-- Left-`K`-invariance of `f : SphericalHecke G K R` on `G ⧸ K`. -/
theorem apply_smul_of_mem (f : SphericalHecke G K R) {k : G} (hk : k ∈ K) (x : G ⧸ K) :
    f (k • x) = f x :=
  f.left_invariant' hk x

/-- `leftTranslate k` fixes `f.toFinsupp` for every `k ∈ K`. -/
@[simp]
theorem leftTranslate_toFinsupp_of_mem (f : SphericalHecke G K R) {k : G} (hk : k ∈ K) :
    leftTranslate k f.toFinsupp = f.toFinsupp := by
  ext x
  exact f.apply_smul_of_mem (K.inv_mem hk) x

/-- Left `K`-invariance on group representatives: `f ⟦k * g⟧ = f ⟦g⟧` for `k ∈ K`. -/
theorem apply_mk_mul_left_of_mem (f : SphericalHecke G K R) {k : G} (hk : k ∈ K) (g : G) :
    f (QuotientGroup.mk (k * g)) = f (QuotientGroup.mk g) :=
  f.apply_smul_of_mem hk (QuotientGroup.mk g)

/-- Right `K`-invariance on group representatives: `f ⟦g * k⟧ = f ⟦g⟧` for `k ∈ K`. -/
theorem apply_mk_mul_right_of_mem (f : SphericalHecke G K R) (g : G) {k : G} (hk : k ∈ K) :
    f (QuotientGroup.mk (g * k)) = f (QuotientGroup.mk g) := by
  rw [QuotientGroup.mk_mul_of_mem g hk]

/-- Full `K`-bi-invariance on `G`: `f ⟦k₁ * g * k₂⟧ = f ⟦g⟧` for all `k₁, k₂ ∈ K` and `g : G`. -/
theorem apply_mk_biInvariant (f : SphericalHecke G K R) {k₁ k₂ : G}
    (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (g : G) :
    f (QuotientGroup.mk (k₁ * g * k₂)) = f (QuotientGroup.mk g) := by
  rw [QuotientGroup.mk_mul_of_mem (k₁ * g) hk₂]
  exact f.apply_mk_mul_left_of_mem hk₁ g

/-- Automatic double-coset commensurability: every left coset `x : G ⧸ K` in the support of `f`
has a finite `K`-orbit `MulAction.orbit K x`. -/
theorem finite_orbit_of_apply_ne_zero (f : SphericalHecke G K R) {x : G ⧸ K} (hx : f x ≠ 0) :
    (MulAction.orbit K x).Finite := by
  refine f.toFinsupp.support.finite_toSet.subset ?_
  rintro y ⟨k, rfl⟩
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  change f ((k : G) • x) ≠ 0
  rw [f.apply_smul_of_mem k.2 x]
  exact hx

instance instZero : Zero (SphericalHecke G K R) := ⟨⟨0, fun _ _ _ => rfl⟩⟩

instance instInhabited : Inhabited (SphericalHecke G K R) := ⟨0⟩

instance instAdd : Add (SphericalHecke G K R) where
  add f₁ f₂ := ⟨f₁.toFinsupp + f₂.toFinsupp, fun _ hk x => by
    simp [f₁.apply_smul_of_mem hk x, f₂.apply_smul_of_mem hk x]⟩

instance instNeg : Neg (SphericalHecke G K R) where
  neg f := ⟨-f.toFinsupp, fun _ hk x => by simp [f.apply_smul_of_mem hk x]⟩

instance instSub : Sub (SphericalHecke G K R) where
  sub f₁ f₂ := ⟨f₁.toFinsupp - f₂.toFinsupp, fun _ hk x => by
    simp [f₁.apply_smul_of_mem hk x, f₂.apply_smul_of_mem hk x]⟩

instance instSMulNat : SMul ℕ (SphericalHecke G K R) where
  smul n f := ⟨n • f.toFinsupp, fun _ hk x => by simp [f.apply_smul_of_mem hk x]⟩

instance instSMulInt : SMul ℤ (SphericalHecke G K R) where
  smul z f := ⟨z • f.toFinsupp, fun _ hk x => by simp [f.apply_smul_of_mem hk x]⟩

instance instSMul : SMul R (SphericalHecke G K R) where
  smul r f := ⟨r • f.toFinsupp, fun _ hk x => by simp [f.apply_smul_of_mem hk x]⟩

@[simp] theorem toFinsupp_zero : (0 : SphericalHecke G K R).toFinsupp = 0 := rfl

@[simp] theorem zero_apply (x : G ⧸ K) : (0 : SphericalHecke G K R) x = 0 := rfl

@[simp] theorem toFinsupp_add (f₁ f₂ : SphericalHecke G K R) :
    (f₁ + f₂).toFinsupp = f₁.toFinsupp + f₂.toFinsupp := rfl

@[simp] theorem add_apply (f₁ f₂ : SphericalHecke G K R) (x : G ⧸ K) :
    (f₁ + f₂) x = f₁ x + f₂ x := rfl

@[simp] theorem toFinsupp_neg (f : SphericalHecke G K R) : (-f).toFinsupp = -f.toFinsupp := rfl

@[simp] theorem neg_apply (f : SphericalHecke G K R) (x : G ⧸ K) : (-f) x = -f x := rfl

@[simp] theorem toFinsupp_sub (f₁ f₂ : SphericalHecke G K R) :
    (f₁ - f₂).toFinsupp = f₁.toFinsupp - f₂.toFinsupp := rfl

@[simp] theorem sub_apply (f₁ f₂ : SphericalHecke G K R) (x : G ⧸ K) :
    (f₁ - f₂) x = f₁ x - f₂ x := rfl

@[simp] theorem toFinsupp_smul (r : R) (f : SphericalHecke G K R) :
    (r • f).toFinsupp = r • f.toFinsupp := rfl

@[simp] theorem smul_apply (r : R) (f : SphericalHecke G K R) (x : G ⧸ K) :
    (r • f) x = r * f x := rfl

instance instAddCommGroup : AddCommGroup (SphericalHecke G K R) :=
  toFinsupp_injective.addCommGroup toFinsupp rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instModule : Module R (SphericalHecke G K R) :=
  Function.Injective.module R
    { toFun := toFinsupp, map_zero' := rfl, map_add' := fun _ _ => rfl }
    toFinsupp_injective (fun _ _ => rfl)

/-- `R`-linear equivalence between `SphericalHecke G K R` and `sphericalSubmodule G K R`. -/
def equivSphericalSubmodule : SphericalHecke G K R ≃ₗ[R] sphericalSubmodule G K R where
  toFun f := ⟨f.toFinsupp, f.left_invariant'⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end SphericalHecke

end CarrierAPI

/-! ### 2. Coset Convolution Product and the `R`-Algebra Structure on `SphericalHecke` -/

section Convolution

variable {G : Type*} [Group G] {K : Subgroup G} {R : Type*} [CommRing R]

namespace SphericalHecke

/-- Representative-independence of `y ↦ leftTranslate y f.toFinsupp`: if `y₁⁻¹ * y₂ ∈ K`, then
`leftTranslate y₁ f.toFinsupp = leftTranslate y₂ f.toFinsupp` because `f` is left-`K`-invariant. -/
theorem leftTranslate_eq_of_leftRel (f : SphericalHecke G K R) {y₁ y₂ : G}
    (h : QuotientGroup.leftRel K y₁ y₂) :
    leftTranslate y₁ f.toFinsupp = leftTranslate y₂ f.toFinsupp := by
  have hk : y₁⁻¹ * y₂ ∈ K := QuotientGroup.leftRel_apply.mp h
  have hy₂ : y₂ = y₁ * (y₁⁻¹ * y₂) := (mul_inv_cancel_left y₁ y₂).symm
  rw [hy₂, leftTranslate_mul, f.leftTranslate_toFinsupp_of_mem hk]

/-- Canonical representative-free left coset translation of `f : SphericalHecke G K R` by a coset
`yK : G ⧸ K`, returning an element of `(G ⧸ K) →₀ R`. -/
def cosetTranslate (f : SphericalHecke G K R) (yK : G ⧸ K) : (G ⧸ K) →₀ R :=
  Quotient.liftOn' yK (fun y => leftTranslate y f.toFinsupp)
    (fun _ _ h => f.leftTranslate_eq_of_leftRel h)

@[simp]
theorem cosetTranslate_mk (f : SphericalHecke G K R) (y : G) :
    cosetTranslate f (QuotientGroup.mk y) = leftTranslate y f.toFinsupp := rfl

@[simp]
theorem cosetTranslate_mk_apply (f : SphericalHecke G K R) (y x : G) :
    cosetTranslate f (QuotientGroup.mk y) (QuotientGroup.mk x) =
      f (QuotientGroup.mk (y⁻¹ * x)) := rfl

/-- `leftTranslate g` acts equivariantly on `cosetTranslate f yK`. -/
@[simp]
theorem leftTranslate_cosetTranslate (f : SphericalHecke G K R) (g : G) (yK : G ⧸ K) :
    leftTranslate g (cosetTranslate f yK) = cosetTranslate f (g • yK) := by
  refine QuotientGroup.induction_on yK fun y => ?_
  exact (leftTranslate_mul g y f.toFinsupp).symm

@[simp]
theorem cosetTranslate_zero (yK : G ⧸ K) :
    cosetTranslate (0 : SphericalHecke G K R) yK = 0 := by
  refine QuotientGroup.induction_on yK fun y => ?_
  simp

theorem cosetTranslate_add (f₁ f₂ : SphericalHecke G K R) (yK : G ⧸ K) :
    cosetTranslate (f₁ + f₂) yK = cosetTranslate f₁ yK + cosetTranslate f₂ yK := by
  refine QuotientGroup.induction_on yK fun y => ?_
  exact map_add (leftTranslate y) f₁.toFinsupp f₂.toFinsupp

theorem cosetTranslate_smul (r : R) (f : SphericalHecke G K R) (yK : G ⧸ K) :
    cosetTranslate (r • f) yK = r • cosetTranslate f yK := by
  refine QuotientGroup.induction_on yK fun y => ?_
  exact map_smul (leftTranslate y) r f.toFinsupp

/-- Scalar embedding `R → SphericalHecke G K R` supported on the identity coset `⟦1⟧ = K`. -/
def scalar (r : R) : SphericalHecke G K R where
  toFinsupp := Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ K) r
  left_invariant' k hk x := by
    let e0 : G ⧸ K := QuotientGroup.mk (1 : G)
    have hk0 : k⁻¹ • e0 = e0 := by
      change (QuotientGroup.mk (k⁻¹ * 1) : G ⧸ K) = QuotientGroup.mk 1
      rw [mul_one, ← one_mul k⁻¹, QuotientGroup.mk_mul_of_mem 1 (K.inv_mem hk)]
    have h1 := Finsupp.equivMapDomain_apply (MulAction.toPerm k⁻¹) (Finsupp.single e0 r) x
    rw [Finsupp.equivMapDomain_single, MulAction.toPerm_apply, hk0,
      MulAction.toPerm_symm_apply, inv_inv] at h1
    exact h1.symm

@[simp]
theorem toFinsupp_scalar (r : R) :
    (scalar r : SphericalHecke G K R).toFinsupp =
      Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ K) r := rfl

/-- `cosetTranslate (scalar r) yK` is the point-mass `Finsupp.single yK r`. -/
@[simp]
theorem cosetTranslate_scalar (r : R) (yK : G ⧸ K) :
    cosetTranslate (scalar r : SphericalHecke G K R) yK = Finsupp.single yK r := by
  refine QuotientGroup.induction_on yK fun y => ?_
  rw [cosetTranslate_mk, toFinsupp_scalar, leftTranslate_single]
  change Finsupp.single (QuotientGroup.mk (y * 1)) r = Finsupp.single (QuotientGroup.mk y) r
  rw [mul_one]

/-- Multiplicative identity `1 = single ⟦1⟧ 1` in `SphericalHecke G K R`. -/
instance instOne : One (SphericalHecke G K R) := ⟨scalar 1⟩

@[simp]
theorem toFinsupp_one :
    (1 : SphericalHecke G K R).toFinsupp =
      Finsupp.single (QuotientGroup.mk (1 : G) : G ⧸ K) 1 := rfl

@[simp]
theorem cosetTranslate_one (yK : G ⧸ K) :
    cosetTranslate (1 : SphericalHecke G K R) yK = Finsupp.single yK 1 :=
  cosetTranslate_scalar 1 yK

/-- Underlying `Finsupp` of the convolution product `f₁ * f₂` on `SphericalHecke G K R`. -/
def convFinsupp (f₁ f₂ : SphericalHecke G K R) : (G ⧸ K) →₀ R :=
  f₁.toFinsupp.sum fun yK c => c • cosetTranslate f₂ yK

/-- Left-`K`-invariance of `convFinsupp f₁ f₂`. -/
theorem convFinsupp_left_invariant (f₁ f₂ : SphericalHecke G K R) {k : G} (hk : k ∈ K)
    (x : G ⧸ K) :
    convFinsupp f₁ f₂ (k • x) = convFinsupp f₁ f₂ x := by
  have hlin : leftTranslate k⁻¹ (convFinsupp f₁ f₂) = convFinsupp f₁ f₂ := by
    unfold convFinsupp
    rw [map_finsuppSum]
    simp only [map_smul, leftTranslate_cosetTranslate]
    have hsum := sum_leftTranslate k⁻¹ f₁.toFinsupp (fun yK c => c • cosetTranslate f₂ yK)
    rw [← hsum, f₁.leftTranslate_toFinsupp_of_mem (K.inv_mem hk)]
  have heval := congrArg (fun u : (G ⧸ K) →₀ R => u x) hlin
  simpa using heval

/-- Explicit coset convolution product on `SphericalHecke G K R`. -/
instance instMul : Mul (SphericalHecke G K R) where
  mul f₁ f₂ := ⟨convFinsupp f₁ f₂, fun _ hk x => convFinsupp_left_invariant f₁ f₂ hk x⟩

@[simp]
theorem toFinsupp_mul (f₁ f₂ : SphericalHecke G K R) :
    (f₁ * f₂).toFinsupp = f₁.toFinsupp.sum (fun yK c => c • cosetTranslate f₂ yK) := rfl

/-- Pointwise evaluation of convolution `(f₁ * f₂) x` on `G ⧸ K`. -/
theorem mul_apply (f₁ f₂ : SphericalHecke G K R) (x : G ⧸ K) :
    (f₁ * f₂) x = f₁.toFinsupp.sum (fun yK c => c * cosetTranslate f₂ yK x) := by
  change (f₁.toFinsupp.sum fun yK c => c • cosetTranslate f₂ yK) x = _
  rw [Finsupp.sum, Finset.sum_apply']
  rfl

/-- Explicit convolution formula on coset representatives `⟦x⟧`. -/
theorem mul_apply_mk (f₁ f₂ : SphericalHecke G K R) (x : G) :
    (f₁ * f₂) (QuotientGroup.mk x) =
      f₁.toFinsupp.sum (fun yK c => c * cosetTranslate f₂ yK (QuotientGroup.mk x)) :=
  mul_apply f₁ f₂ (QuotientGroup.mk x)

/-- Interaction of `cosetTranslate` with convolution, driving associativity without choices. -/
theorem cosetTranslate_mul (f₂ f₃ : SphericalHecke G K R) (yK : G ⧸ K) :
    cosetTranslate (f₂ * f₃) yK =
      (cosetTranslate f₂ yK).sum (fun zK d => d • cosetTranslate f₃ zK) := by
  refine QuotientGroup.induction_on yK fun y => ?_
  rw [cosetTranslate_mk, toFinsupp_mul, map_finsuppSum]
  simp only [map_smul, leftTranslate_cosetTranslate]
  exact (sum_leftTranslate y f₂.toFinsupp (fun zK d => d • cosetTranslate f₃ zK)).symm

protected theorem one_mul (f : SphericalHecke G K R) : 1 * f = f := by
  apply toFinsupp_injective
  rw [toFinsupp_mul, toFinsupp_one,
    Finsupp.sum_single_index (zero_smul R (cosetTranslate f (QuotientGroup.mk (1 : G)))),
    one_smul, cosetTranslate_mk, leftTranslate_one]

protected theorem mul_one (f : SphericalHecke G K R) : f * 1 = f := by
  apply toFinsupp_injective
  rw [toFinsupp_mul]
  simp only [cosetTranslate_one, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact Finsupp.sum_single f.toFinsupp

protected theorem zero_mul (f : SphericalHecke G K R) : 0 * f = 0 := by
  apply toFinsupp_injective
  simp [toFinsupp_mul]

protected theorem mul_zero (f : SphericalHecke G K R) : f * 0 = 0 := by
  apply toFinsupp_injective
  simp [toFinsupp_mul, Finsupp.sum]

protected theorem left_distrib (f₁ f₂ f₃ : SphericalHecke G K R) :
    f₁ * (f₂ + f₃) = f₁ * f₂ + f₁ * f₃ := by
  apply toFinsupp_injective
  simp only [toFinsupp_mul, toFinsupp_add, cosetTranslate_add, smul_add, Finsupp.sum_add]

protected theorem right_distrib (f₁ f₂ f₃ : SphericalHecke G K R) :
    (f₁ + f₂) * f₃ = f₁ * f₃ + f₂ * f₃ := by
  apply toFinsupp_injective
  simp only [toFinsupp_mul, toFinsupp_add]
  exact Finsupp.sum_add_index' (fun _ => zero_smul R _) (fun _ _ _ => add_smul _ _ _)

/-- Associativity of convolution on `SphericalHecke G K R`. -/
protected theorem mul_assoc (f₁ f₂ f₃ : SphericalHecke G K R) :
    f₁ * f₂ * f₃ = f₁ * (f₂ * f₃) := by
  apply toFinsupp_injective
  simp only [toFinsupp_mul]
  refine (Finsupp.sum_sum_index
    (fun zK => zero_smul R (cosetTranslate f₃ zK))
    (fun _ _ _ => add_smul _ _ _)).trans ?_
  refine Finsupp.sum_congr fun yK _ => ?_
  rw [Finsupp.sum_smul_index' (fun zK => zero_smul R (cosetTranslate f₃ zK)),
    cosetTranslate_mul, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun zK _ => ?_
  rw [smul_eq_mul, mul_smul]

/-- `SphericalHecke G K R` is an associative unital ring under coset convolution. -/
instance instRingSphericalHecke : Ring (SphericalHecke G K R) where
  left_distrib := SphericalHecke.left_distrib
  right_distrib := SphericalHecke.right_distrib
  zero_mul := SphericalHecke.zero_mul
  mul_zero := SphericalHecke.mul_zero
  mul_assoc := SphericalHecke.mul_assoc
  one_mul := SphericalHecke.one_mul
  mul_one := SphericalHecke.mul_one
  natCast n := scalar n
  natCast_zero := toFinsupp_injective (by simp [scalar])
  natCast_succ n := toFinsupp_injective (by simp [scalar, Finsupp.single_add])
  intCast z := scalar z
  intCast_ofNat n := by
    change (scalar ((Int.ofNat n : ℤ) : R) : SphericalHecke G K R) = scalar (n : R)
    exact congrArg scalar (Int.cast_natCast n)
  intCast_negSucc n := by
    change (scalar ((Int.negSucc n : ℤ) : R) : SphericalHecke G K R) =
      -scalar ((n + 1 : ℕ) : R)
    apply toFinsupp_injective
    simp [scalar]

/-- `scalar : R →+* SphericalHecke G K R` as a ring homomorphism into the center. -/
def scalarRingHom : R →+* SphericalHecke G K R where
  toFun := scalar
  map_one' := rfl
  map_zero' := toFinsupp_injective (by simp)
  map_add' r s := toFinsupp_injective (by simp [Finsupp.single_add])
  map_mul' r s := by
    apply toFinsupp_injective
    simp only [toFinsupp_mul, toFinsupp_scalar]
    rw [Finsupp.sum_single_index
      (zero_smul R (cosetTranslate (scalar s) (QuotientGroup.mk (1 : G)))),
      cosetTranslate_scalar, Finsupp.smul_single, smul_eq_mul]

/-- `SphericalHecke G K R` is an `R`-algebra via `scalarRingHom`. -/
instance instAlgebraSphericalHecke : Algebra R (SphericalHecke G K R) where
  algebraMap := scalarRingHom
  commutes' r f := by
    apply toFinsupp_injective
    have hL : (scalarRingHom r * f).toFinsupp = r • f.toFinsupp := by
      change (scalar r * f).toFinsupp = r • f.toFinsupp
      rw [toFinsupp_mul, toFinsupp_scalar,
        Finsupp.sum_single_index (zero_smul R (cosetTranslate f (QuotientGroup.mk (1 : G)))),
        cosetTranslate_mk, leftTranslate_one]
    have hR : (f * scalarRingHom r).toFinsupp = r • f.toFinsupp := by
      change (f * scalar r).toFinsupp = r • f.toFinsupp
      calc
        (f * scalar r).toFinsupp =
            f.toFinsupp.sum (fun yK c => c • Finsupp.single yK r) := by
          rw [toFinsupp_mul]
          refine Finsupp.sum_congr fun yK _ => ?_
          rw [cosetTranslate_scalar]
        _ = f.toFinsupp.sum (fun yK c => r • Finsupp.single yK c) := by
          refine Finsupp.sum_congr fun yK _ => ?_
          rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_comm]
        _ = r • f.toFinsupp.sum Finsupp.single := Finsupp.smul_sum.symm
        _ = r • f.toFinsupp := by rw [Finsupp.sum_single]
    exact hL.trans hR.symm
  smul_def' r f := by
    apply toFinsupp_injective
    symm
    change (scalar r * f).toFinsupp = r • f.toFinsupp
    rw [toFinsupp_mul, toFinsupp_scalar,
      Finsupp.sum_single_index (zero_smul R (cosetTranslate f (QuotientGroup.mk (1 : G)))),
      cosetTranslate_mk, leftTranslate_one]

@[simp]
theorem algebraMap_apply (r : R) :
    algebraMap R (SphericalHecke G K R) r = scalar r := rfl

end SphericalHecke

end Convolution

/-! ### 3. Gelfand's Anti-Involution Criterion for Commutativity (Cartier 1979 §1.5) -/

section Gelfand

/-- A bundled group anti-involution `τ : G → G` satisfying `τ (x * y) = τ y * τ x` and
`τ (τ x) = x`. -/
structure AntiInvolution (G : Type*) [Group G] where
  /-- Underlying map `G → G`. -/
  toFun : G → G
  /-- Anti-multiplicativity `τ (x * y) = τ y * τ x`. -/
  map_mul' : ∀ x y : G, toFun (x * y) = toFun y * toFun x
  /-- Involutivity `τ (τ x) = x`. -/
  involutive' : Function.Involutive toFun

namespace AntiInvolution

section Basic

variable {G : Type*} [Group G]

instance instFunLike : FunLike (AntiInvolution G) G G where
  coe := toFun
  coe_injective τ₁ τ₂ h := by
    cases τ₁
    cases τ₂
    congr

@[simp] theorem map_mul (τ : AntiInvolution G) (x y : G) : τ (x * y) = τ y * τ x := τ.map_mul' x y

@[simp] theorem apply_apply (τ : AntiInvolution G) (x : G) : τ (τ x) = x := τ.involutive' x

@[simp]
theorem map_one (τ : AntiInvolution G) : τ 1 = 1 := by
  apply mul_left_cancel (a := τ 1)
  rw [← τ.map_mul, one_mul, mul_one]

@[simp]
theorem map_inv (τ : AntiInvolution G) (x : G) : τ x⁻¹ = (τ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← τ.map_mul, mul_inv_cancel, τ.map_one]

end Basic

/-- Group inversion `g ↦ g⁻¹` is an anti-involution on every group `G`. -/
def inv (G : Type*) [Group G] : AntiInvolution G where
  toFun g := g⁻¹
  map_mul' := mul_inv_rev
  involutive' := inv_inv

/-- On any commutative group `G`, the identity map is an anti-involution. -/
def ofCommGroup (G : Type*) [CommGroup G] : AntiInvolution G where
  toFun g := g
  map_mul' := mul_comm
  involutive' _ := rfl

end AntiInvolution

section GelfandCriterion

variable {G : Type*} [Group G] {K : Subgroup G} {R : Type*} [CommRing R]

private theorem finsupp_sum_mul_comm {α : Type*} (u₁ u₂ : α →₀ R) :
    u₁.sum (fun z c => c * u₂ z) = u₂.sum (fun z d => d * u₁ z) := by
  classical
  have h₁ : u₁.sum (fun z c => c * u₂ z) =
      ∑ z ∈ u₁.support ∪ u₂.support, u₁ z * u₂ z := by
    refine Finset.sum_subset Finset.subset_union_left ?_
    intro z _ hz
    dsimp only
    rw [Finsupp.notMem_support_iff.mp hz, zero_mul]
  have h₂ : u₂.sum (fun z d => d * u₁ z) =
      ∑ z ∈ u₁.support ∪ u₂.support, u₂ z * u₁ z := by
    refine Finset.sum_subset Finset.subset_union_right ?_
    intro z _ hz
    dsimp only
    rw [Finsupp.notMem_support_iff.mp hz, zero_mul]
  rw [h₁, h₂]
  exact Finset.sum_congr rfl fun z _ => mul_comm (u₁ z) (u₂ z)

/-- If an anti-involution `τ` maps `K` into `K`, then `g ∈ K ↔ τ g ∈ K`. -/
theorem mem_iff_antiInvolution_mem (τ : AntiInvolution G) (hK : ∀ ⦃k : G⦄, k ∈ K → τ k ∈ K)
    {g : G} : g ∈ K ↔ τ g ∈ K :=
  ⟨fun hg => hK hg, fun hg => τ.apply_apply g ▸ hK hg⟩

/-- Coset bijection `G ⧸ K ≃ G ⧸ K` sending `⟦y⟧ ↦ ⟦g * (τ y)⁻¹⟧` with inverse
`⟦z⟧ ↦ ⟦τ (z⁻¹ * g)⟧`, used to reindex the Gelfand convolution sum. -/
def gelfandCosetEquiv (τ : AntiInvolution G) (hK : ∀ ⦃k : G⦄, k ∈ K → τ k ∈ K) (g : G) :
    G ⧸ K ≃ G ⧸ K where
  toFun := Quotient.map' (fun y => g * (τ y)⁻¹) fun y₁ y₂ h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    let k := y₁⁻¹ * y₂
    have hy₂ : τ y₂ = τ k * τ y₁ := by
      have hm : y₁ * k = y₂ := mul_inv_cancel_left y₁ y₂
      rw [← hm, τ.map_mul]
    have hcalc : (g * (τ y₁)⁻¹)⁻¹ * (g * (τ y₂)⁻¹) = (τ k)⁻¹ := by
      rw [hy₂]
      simp [mul_assoc]
    rw [hcalc]
    exact K.inv_mem (hK h)
  invFun := Quotient.map' (fun z => τ (z⁻¹ * g)) fun z₁ z₂ h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    let k := z₁⁻¹ * z₂
    have hz₂ : τ (z₂⁻¹ * g) = τ (z₁⁻¹ * g) * (τ k)⁻¹ := by
      have hm : z₂⁻¹ * g = k⁻¹ * (z₁⁻¹ * g) := by simp [k, mul_assoc]
      rw [hm, τ.map_mul, τ.map_inv]
    have hcalc : (τ (z₁⁻¹ * g))⁻¹ * τ (z₂⁻¹ * g) = (τ k)⁻¹ := by
      rw [hz₂, inv_mul_cancel_left]
    rw [hcalc]
    exact K.inv_mem (hK h)
  left_inv yK := QuotientGroup.induction_on yK fun y => by
    change QuotientGroup.mk (τ ((g * (τ y)⁻¹)⁻¹ * g)) = QuotientGroup.mk y
    have hsimp : (g * (τ y)⁻¹)⁻¹ * g = τ y := by simp [mul_assoc]
    rw [hsimp, τ.apply_apply]
  right_inv zK := QuotientGroup.induction_on zK fun z => by
    change QuotientGroup.mk (g * (τ (τ (z⁻¹ * g)))⁻¹) = QuotientGroup.mk z
    rw [τ.apply_apply]
    simp

@[simp]
theorem gelfandCosetEquiv_mk (τ : AntiInvolution G) (hK : ∀ ⦃k : G⦄, k ∈ K → τ k ∈ K)
    (g y : G) :
    gelfandCosetEquiv τ hK g (QuotientGroup.mk y) = QuotientGroup.mk (g * (τ y)⁻¹) := rfl

@[simp]
theorem gelfandCosetEquiv_symm_mk (τ : AntiInvolution G) (hK : ∀ ⦃k : G⦄, k ∈ K → τ k ∈ K)
    (g z : G) :
    (gelfandCosetEquiv τ hK g).symm (QuotientGroup.mk z) = QuotientGroup.mk (τ (z⁻¹ * g)) := rfl

/-- Under the Gelfand double-coset hypothesis `∀ g, ∃ k₁ ∈ K, ∃ k₂ ∈ K, τ g = k₁ * g * k₂`,
every `f : SphericalHecke G K R` satisfies `f ⟦τ g⟧ = f ⟦g⟧`. -/
theorem apply_mk_antiInvolution (τ : AntiInvolution G)
    (hdc : ∀ g : G, ∃ k₁ ∈ K, ∃ k₂ ∈ K, τ g = k₁ * g * k₂)
    (f : SphericalHecke G K R) (g : G) :
    f (QuotientGroup.mk (τ g)) = f (QuotientGroup.mk g) := by
  rcases hdc g with ⟨k₁, hk₁, k₂, hk₂, hτg⟩
  rw [hτg]
  exact f.apply_mk_biInvariant hk₁ hk₂ g

/-- **Gelfand's Commutativity Criterion** (Cartier 1979 §1.5): if `τ : AntiInvolution G`
stabilizes `K` and satisfies `τ g ∈ K g K` for every `g : G`, then convolution on
`SphericalHecke G K R` is commutative (`f₁ * f₂ = f₂ * f₁`). -/
theorem mul_comm_of_antiInvolution (τ : AntiInvolution G) (hK : ∀ ⦃k : G⦄, k ∈ K → τ k ∈ K)
    (hdc : ∀ g : G, ∃ k₁ ∈ K, ∃ k₂ ∈ K, τ g = k₁ * g * k₂)
    (f₁ f₂ : SphericalHecke G K R) :
    f₁ * f₂ = f₂ * f₁ := by
  ext xK
  refine QuotientGroup.induction_on xK fun g => ?_
  rw [← apply_mk_antiInvolution τ hdc (f₁ * f₂) g]
  rw [SphericalHecke.mul_apply_mk, SphericalHecke.mul_apply_mk]
  let e := gelfandCosetEquiv τ hK g
  let u₁ : (G ⧸ K) →₀ R := Finsupp.equivMapDomain e f₁.toFinsupp
  have hu₁ : ∀ zK : G ⧸ K,
      u₁ zK = SphericalHecke.cosetTranslate f₁ zK (QuotientGroup.mk g) := by
    intro zK
    refine QuotientGroup.induction_on zK fun z => ?_
    change f₁.toFinsupp (e.symm (QuotientGroup.mk z)) = f₁ (QuotientGroup.mk (z⁻¹ * g))
    rw [gelfandCosetEquiv_symm_mk]
    exact apply_mk_antiInvolution τ hdc f₁ (z⁻¹ * g)
  have hu₂ : ∀ zK : G ⧸ K,
      SphericalHecke.cosetTranslate f₂ (e.symm zK) (QuotientGroup.mk (τ g)) =
        f₂.toFinsupp zK := by
    intro zK
    refine QuotientGroup.induction_on zK fun z => ?_
    rw [gelfandCosetEquiv_symm_mk, SphericalHecke.cosetTranslate_mk_apply]
    rw [← apply_mk_antiInvolution τ hdc f₂ ((τ (z⁻¹ * g))⁻¹ * τ g)]
    have hcalc : τ ((τ (z⁻¹ * g))⁻¹ * τ g) = z := by
      rw [τ.map_mul, τ.apply_apply, τ.map_inv, τ.apply_apply]
      simp
    rw [hcalc]
    rfl
  have hreidx : f₁.toFinsupp.sum
      (fun yK c => c * SphericalHecke.cosetTranslate f₂ yK (QuotientGroup.mk (τ g))) =
      u₁.sum (fun zK c => c * f₂.toFinsupp zK) := by
    rw [Finsupp.sum_equivMapDomain]
    refine Finsupp.sum_congr fun yK _ => ?_
    rw [← hu₂ (e yK), Equiv.symm_apply_apply]
  rw [hreidx, finsupp_sum_mul_comm u₁ f₂.toFinsupp]
  refine Finsupp.sum_congr fun zK _ => ?_
  rw [hu₁ zK]

/-- Commutative ring structure induced on `SphericalHecke G K R` by a Gelfand anti-involution. -/
abbrev commRingOfAntiInvolution (τ : AntiInvolution G)
    (hK : ∀ ⦃k : G⦄, k ∈ K → τ k ∈ K)
    (hdc : ∀ g : G, ∃ k₁ ∈ K, ∃ k₂ ∈ K, τ g = k₁ * g * k₂) :
    CommRing (SphericalHecke G K R) where
  __ := (inferInstance : Ring (SphericalHecke G K R))
  mul_comm := mul_comm_of_antiInvolution τ hK hdc

/-- For any commutative group `M` and subgroup `M_K : Subgroup M`, convolution on
`SphericalHecke M M_K R` is commutative. -/
theorem mul_comm_of_commGroup {M : Type*} [CommGroup M] {M_K : Subgroup M}
    (f₁ f₂ : SphericalHecke M M_K R) :
    f₁ * f₂ = f₂ * f₁ :=
  mul_comm_of_antiInvolution (AntiInvolution.ofCommGroup M) (fun _ hk => hk)
    (fun m => ⟨1, M_K.one_mem, 1, M_K.one_mem, by
      change m = 1 * m * 1
      simp⟩) f₁ f₂

end GelfandCriterion

end Gelfand

/-! ### 4. Normal Subgroup Isomorphism and Unramified Character Twists -/

section NormalAndTwist

section NormalIso

variable {G : Type*} [Group G] {K : Subgroup G} [K.Normal] {R : Type*} [CommRing R]

/-- When `K` is normal in `G`, left multiplication by `k ∈ K` acts trivially on `G ⧸ K`. -/
theorem smul_eq_self_of_mem_normal {k : G} (hk : k ∈ K) (x : G ⧸ K) : k • x = x := by
  refine QuotientGroup.induction_on x fun g => ?_
  change ((k * g : G) : G ⧸ K) = (g : G ⧸ K)
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).mpr hk, one_mul]

/-- When `K` is normal, every finitely supported function on `G ⧸ K` belongs to
`SphericalHecke G K R`. -/
def ofFinsuppNormal (f : (G ⧸ K) →₀ R) : SphericalHecke G K R where
  toFinsupp := f
  left_invariant' _ hk x := by rw [smul_eq_self_of_mem_normal hk x]

/-- When `K` is normal, `cosetTranslate f yK` equals left translation on `G ⧸ K`. -/
theorem cosetTranslate_eq_equivMapDomain_normal (f : SphericalHecke G K R) (yK : G ⧸ K) :
    SphericalHecke.cosetTranslate f yK =
      Finsupp.equivMapDomain (Equiv.mulLeft yK) f.toFinsupp := by
  refine QuotientGroup.induction_on yK fun y => ?_
  ext xK
  refine QuotientGroup.induction_on xK fun x => ?_
  rw [SphericalHecke.cosetTranslate_mk_apply, Finsupp.equivMapDomain_apply]
  rfl

variable (G K R) in
/-- **Normal Subgroup Isomorphism** (Cartier 1979 §2.2): when `K` is normal in `G`,
`SphericalHecke G K R` is canonically `R`-algebra isomorphic to `MonoidAlgebra R (G ⧸ K)`. -/
def normalAlgEquiv :
    SphericalHecke G K R ≃ₐ[R] MonoidAlgebra R (G ⧸ K) where
  toFun f := MonoidAlgebra.ofCoeff f.toFinsupp
  invFun p := ofFinsuppNormal p.coeff
  left_inv _ := SphericalHecke.toFinsupp_injective rfl
  right_inv p := by
    ext x
    rfl
  map_add' f₁ f₂ := by rw [SphericalHecke.toFinsupp_add, MonoidAlgebra.ofCoeff_add]
  map_mul' f₁ f₂ := by
    rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_ofCoeff, SphericalHecke.toFinsupp_mul,
      MonoidAlgebra.mul_def, MonoidAlgebra.coeff_finsuppSum]
    refine Finsupp.sum_congr fun yK _ => ?_
    rw [MonoidAlgebra.coeff_finsuppSum, cosetTranslate_eq_equivMapDomain_normal]
    conv_lhs => rw [← Finsupp.sum_single f₂.toFinsupp]
    have hlin : Finsupp.equivMapDomain (Equiv.mulLeft yK)
        (f₂.toFinsupp.sum Finsupp.single) =
        f₂.toFinsupp.sum (fun zK d => Finsupp.single (yK * zK) d) := by
      change Finsupp.domCongr (Equiv.mulLeft yK) (f₂.toFinsupp.sum Finsupp.single) = _
      rw [map_finsuppSum]
      refine Finsupp.sum_congr fun zK _ => ?_
      exact Finsupp.equivMapDomain_single (Equiv.mulLeft yK) zK _
    rw [hlin, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun zK _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, MonoidAlgebra.coeff_single]
  commutes' r := by
    rw [← MonoidAlgebra.coeff_inj, MonoidAlgebra.coeff_ofCoeff, SphericalHecke.algebraMap_apply,
      SphericalHecke.toFinsupp_scalar]
    rfl

@[simp]
theorem normalAlgEquiv_apply (f : SphericalHecke G K R) :
    normalAlgEquiv G K R f = MonoidAlgebra.ofCoeff f.toFinsupp := rfl

@[simp]
theorem normalAlgEquiv_symm_apply (p : MonoidAlgebra R (G ⧸ K)) :
    ((normalAlgEquiv G K R).symm p).toFinsupp = p.coeff := rfl

end NormalIso

section TrivialSubgroup

variable {G : Type*} [Group G] {R : Type*} [CommRing R]

/-- Basis element `[g] ∈ SphericalHecke G ⊥ R` supported on the singleton coset `⟦g⟧`. -/
def botBasis (g : G) : SphericalHecke G (⊥ : Subgroup G) R :=
  ofFinsuppNormal (Finsupp.single (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) 1)

@[simp]
theorem toFinsupp_botBasis (g : G) :
    (botBasis g : SphericalHecke G (⊥ : Subgroup G) R).toFinsupp =
      Finsupp.single (QuotientGroup.mk g : G ⧸ (⊥ : Subgroup G)) 1 := rfl

@[simp]
theorem botBasis_one : (botBasis (1 : G) : SphericalHecke G (⊥ : Subgroup G) R) = 1 :=
  SphericalHecke.toFinsupp_injective rfl

/-- Multiplication of basis elements in `SphericalHecke G ⊥ R` tracks group multiplication. -/
@[simp]
theorem botBasis_mul (g₁ g₂ : G) :
    (botBasis g₁ : SphericalHecke G (⊥ : Subgroup G) R) * botBasis g₂ = botBasis (g₁ * g₂) := by
  apply SphericalHecke.toFinsupp_injective
  rw [SphericalHecke.toFinsupp_mul, toFinsupp_botBasis,
    Finsupp.sum_single_index
      (zero_smul R (SphericalHecke.cosetTranslate (botBasis g₂) (QuotientGroup.mk g₁))),
    one_smul, SphericalHecke.cosetTranslate_mk, toFinsupp_botBasis, leftTranslate_single]
  rfl

variable (G R) in
/-- Canonical `R`-algebra isomorphism `SphericalHecke G ⊥ R ≃ₐ[R] MonoidAlgebra R G`. -/
def botAlgEquiv :
    SphericalHecke G (⊥ : Subgroup G) R ≃ₐ[R] MonoidAlgebra R G :=
  (normalAlgEquiv G (⊥ : Subgroup G) R).trans
    (MonoidAlgebra.domCongr R R (QuotientGroup.quotientBot (G := G)))

@[simp]
theorem botAlgEquiv_botBasis (g : G) :
    botAlgEquiv G R (botBasis g) = MonoidAlgebra.single g 1 := by
  rw [botAlgEquiv, AlgEquiv.trans_apply, normalAlgEquiv_apply, toFinsupp_botBasis,
    MonoidAlgebra.ofCoeff_single, MonoidAlgebra.domCongr_single]
  rfl

end TrivialSubgroup

section CharacterTwist

variable {H : Type*} [Group H] {H_K : Subgroup H} {R : Type*} [CommRing R]

/-- Unramified character `χ : H →* Rˣ` trivial on `H_K` descended to `H ⧸ H_K`. -/
def cosetChar (χ : H →* Rˣ) (hχ : ∀ ⦃k : H⦄, k ∈ H_K → χ k = 1) (x : H ⧸ H_K) : Rˣ :=
  Quotient.liftOn' x χ fun h₁ h₂ hrel => by
    have hk : h₁⁻¹ * h₂ ∈ H_K := QuotientGroup.leftRel_apply.mp hrel
    have hh₂ : h₂ = h₁ * (h₁⁻¹ * h₂) := (mul_inv_cancel_left h₁ h₂).symm
    rw [hh₂, map_mul, hχ hk, mul_one]

@[simp]
theorem cosetChar_mk (χ : H →* Rˣ) (hχ : ∀ ⦃k : H⦄, k ∈ H_K → χ k = 1) (h : H) :
    cosetChar χ hχ (QuotientGroup.mk h) = χ h := rfl

@[simp]
theorem cosetChar_smul (χ : H →* Rˣ) (hχ : ∀ ⦃k : H⦄, k ∈ H_K → χ k = 1)
    (h : H) (x : H ⧸ H_K) :
    cosetChar χ hχ (h • x) = χ h * cosetChar χ hχ x := by
  refine QuotientGroup.induction_on x fun y => ?_
  exact map_mul χ h y

/-- Pointwise multiplication of `f : SphericalHecke H H_K R` by `χ : H →* Rˣ` trivial on `H_K`. -/
def charTwist (χ : H →* Rˣ) (hχ : ∀ ⦃k : H⦄, k ∈ H_K → χ k = 1)
    (f : SphericalHecke H H_K R) : SphericalHecke H H_K R where
  toFinsupp := f.toFinsupp.sum fun x r => Finsupp.single x ((cosetChar χ hχ x : R) * r)
  left_invariant' k hk x := by
    have heval : ∀ y : H ⧸ H_K,
        (f.toFinsupp.sum fun z r => Finsupp.single z ((cosetChar χ hχ z : R) * r)) y =
        (cosetChar χ hχ y : R) * f y := by
      intro y
      classical
      rw [Finsupp.sum, Finset.sum_apply']
      simp only [Finsupp.single_apply]
      rw [Finset.sum_ite_eq']
      split_ifs with hy
      · rfl
      · rw [← SphericalHecke.toFinsupp_apply, Finsupp.notMem_support_iff.mp hy, mul_zero]
    rw [heval (k • x), heval x, cosetChar_smul, Units.val_mul, hχ hk, Units.val_one, one_mul,
      f.apply_smul_of_mem hk x]

@[simp]
theorem charTwist_apply (χ : H →* Rˣ) (hχ : ∀ ⦃k : H⦄, k ∈ H_K → χ k = 1)
    (f : SphericalHecke H H_K R) (x : H ⧸ H_K) :
    charTwist χ hχ f x = (cosetChar χ hχ x : R) * f x := by
  classical
  change (f.toFinsupp.sum fun z r => Finsupp.single z ((cosetChar χ hχ z : R) * r)) x = _
  rw [Finsupp.sum, Finset.sum_apply']
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hx
  · rfl
  · rw [← SphericalHecke.toFinsupp_apply, Finsupp.notMem_support_iff.mp hx, mul_zero]

/-- Twisting `SphericalHecke H H_K R` by `χ : H →* Rˣ` trivial on `H_K` is an `R`-algebra
automorphism. -/
def charTwistAlgEquiv (χ : H →* Rˣ) (hχ : ∀ ⦃k : H⦄, k ∈ H_K → χ k = 1) :
    SphericalHecke H H_K R ≃ₐ[R] SphericalHecke H H_K R where
  toFun := charTwist χ hχ
  invFun := charTwist
    { toFun := fun h => (χ h)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        ext
        simp [mul_comm] }
    (fun k hk => by simp [hχ hk])
  left_inv f := by
    ext x
    refine QuotientGroup.induction_on x fun h => ?_
    simp [charTwist_apply, ← mul_assoc]
  right_inv f := by
    ext x
    refine QuotientGroup.induction_on x fun h => ?_
    simp [charTwist_apply, ← mul_assoc]
  map_add' f₁ f₂ := by
    ext x
    simp [charTwist_apply, mul_add]
  map_mul' f₁ f₂ := by
    ext xK
    refine QuotientGroup.induction_on xK fun x => ?_
    rw [charTwist_apply, cosetChar_mk, SphericalHecke.mul_apply_mk, SphericalHecke.mul_apply_mk]
    change (χ x : R) * f₁.toFinsupp.sum (fun yK c =>
        c * SphericalHecke.cosetTranslate f₂ yK (QuotientGroup.mk x)) =
      (f₁.toFinsupp.sum fun yK r => Finsupp.single yK ((cosetChar χ hχ yK : R) * r)).sum
        (fun yK c => c * SphericalHecke.cosetTranslate (charTwist χ hχ f₂) yK (QuotientGroup.mk x))
    rw [Finsupp.mul_sum,
      Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    refine Finsupp.sum_congr fun yK _ => ?_
    rw [Finsupp.sum_single_index (zero_mul _)]
    refine QuotientGroup.induction_on yK fun y => ?_
    simp only [cosetChar_mk, SphericalHecke.cosetTranslate_mk_apply, charTwist_apply]
    have hχmul : (χ x : R) = (χ y : R) * (χ (y⁻¹ * x) : R) := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
    rw [hχmul]
    ring
  commutes' r := by
    ext xK
    refine QuotientGroup.induction_on xK fun x => ?_
    rw [SphericalHecke.algebraMap_apply, charTwist_apply, cosetChar_mk]
    change (χ x : R) *
        Finsupp.single (QuotientGroup.mk (1 : H) : H ⧸ H_K) r (QuotientGroup.mk x) =
      Finsupp.single (QuotientGroup.mk (1 : H) : H ⧸ H_K) r (QuotientGroup.mk x)
    classical
    rw [Finsupp.single_apply]
    split_ifs with hx
    · have h1 : (1 : H)⁻¹ * x ∈ H_K := QuotientGroup.eq.mp hx
      rw [inv_one, one_mul] at h1
      rw [hχ h1, Units.val_one, one_mul]
    · rw [mul_zero]

@[simp]
theorem charTwistAlgEquiv_apply_mk (χ : H →* Rˣ) (hχ : ∀ ⦃k : H⦄, k ∈ H_K → χ k = 1)
    (f : SphericalHecke H H_K R) (h : H) :
    charTwistAlgEquiv χ hχ f (QuotientGroup.mk h) = (χ h : R) * f (QuotientGroup.mk h) :=
  charTwist_apply χ hχ f (QuotientGroup.mk h)

end CharacterTwist

end NormalAndTwist

/-! ### 5. Unramified `GL₁` Laurent Witness and `S₃` Non-Commutativity Counterexample -/

section Witnesses

/-- Canonical `R`-algebra isomorphism identifying `SphericalHecke (Multiplicative ℤ) ⊥ R` with
the Laurent polynomial ring `MonoidAlgebra R (Multiplicative ℤ)`. -/
def laurentIntAlgEquiv (R : Type*) [CommRing R] :
    SphericalHecke (Multiplicative ℤ) (⊥ : Subgroup (Multiplicative ℤ)) R ≃ₐ[R]
      MonoidAlgebra R (Multiplicative ℤ) :=
  botAlgEquiv (Multiplicative ℤ) R

/-- Laurent monomial generator `T^n ∈ SphericalHecke (Multiplicative ℤ) ⊥ R` for `n : ℤ`. -/
def laurentGenerator (R : Type*) [CommRing R] (n : ℤ) :
    SphericalHecke (Multiplicative ℤ) (⊥ : Subgroup (Multiplicative ℤ)) R :=
  botBasis (Multiplicative.ofAdd n)

/-- Convolution of Laurent generators obeys `T^a * T^b = T^(a + b)`. -/
@[simp]
theorem laurentGenerator_mul_laurentGenerator (R : Type*) [CommRing R] (a b : ℤ) :
    laurentGenerator R a * laurentGenerator R b = laurentGenerator R (a + b) := by
  unfold laurentGenerator
  rw [botBasis_mul, ofAdd_add]

/-- Non-vacuity witness: `SphericalHecke (Multiplicative ℤ) ⊥ ℤ` is nontrivial and commutative. -/
theorem nontrivial_and_comm_laurentInt :
    Nontrivial (SphericalHecke (Multiplicative ℤ) (⊥ : Subgroup (Multiplicative ℤ)) ℤ) ∧
      ∀ f₁ f₂ : SphericalHecke (Multiplicative ℤ) (⊥ : Subgroup (Multiplicative ℤ)) ℤ,
        f₁ * f₂ = f₂ * f₁ := by
  refine ⟨⟨laurentGenerator ℤ 0, laurentGenerator ℤ 1, ?_⟩, mul_comm_of_commGroup⟩
  intro h
  have himg := congrArg (laurentIntAlgEquiv ℤ) h
  unfold laurentIntAlgEquiv laurentGenerator at himg
  rw [botAlgEquiv_botBasis, botAlgEquiv_botBasis] at himg
  have hcoeff := congrArg (fun p => p.coeff (Multiplicative.ofAdd 0)) himg
  simp at hcoeff

/-- Canonical group-inversion anti-involution on $S_3 = \mathrm{Perm}(\mathrm{Fin}\, 3)$. -/
def permFin3InvAntiInvolution : AntiInvolution (Equiv.Perm (Fin 3)) :=
  AntiInvolution.inv (Equiv.Perm (Fin 3))

/-- Conjugated-inversion anti-involution $\sigma \mapsto (0\;1)\sigma^{-1}(0\;1)$ on $S_3$. -/
def permFin3ConjSwapAntiInvolution : AntiInvolution (Equiv.Perm (Fin 3)) where
  toFun g := Equiv.swap 0 1 * g⁻¹ * Equiv.swap 0 1
  map_mul' := by decide
  involutive' := by
    unfold Function.Involutive
    decide

/-- Although `S_3` admits multiple distinct anti-involutions (`g ↦ g⁻¹` and
`g ↦ (0 1) g⁻¹ (0 1)`), none preserves trivial double cosets. -/
theorem witness_distinct_antiInvolutions_perm_fin3 :
    permFin3InvAntiInvolution ≠ permFin3ConjSwapAntiInvolution := by
  intro heq
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hc := congrArg (fun τ : AntiInvolution (Equiv.Perm (Fin 3)) => τ.toFun c 0) heq
  dsimp [permFin3InvAntiInvolution, AntiInvolution.inv, permFin3ConjSwapAntiInvolution, c] at hc
  exact absurd hc (by decide)

/-- On `Equiv.Perm (Fin 3)` with `K = ⊥`, the Gelfand double-coset condition fails for every
anti-involution `τ`. -/
theorem not_exists_antiInvolution_doubleCoset_perm_fin3 :
    ¬ ∃ τ : AntiInvolution (Equiv.Perm (Fin 3)),
      ∀ g : Equiv.Perm (Fin 3), ∃ k₁ ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))),
        ∃ k₂ ∈ (⊥ : Subgroup (Equiv.Perm (Fin 3))), τ g = k₁ * g * k₂ := by
  rintro ⟨τ, hdc⟩
  have hτ_id : ∀ g : Equiv.Perm (Fin 3), τ g = g := by
    intro g
    rcases hdc g with ⟨k₁, hk₁, k₂, hk₂, h⟩
    rw [Subgroup.mem_bot] at hk₁ hk₂
    subst hk₁
    subst hk₂
    simpa using h
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hcomm : σ₁ * σ₂ = σ₂ * σ₁ := by
    calc
      σ₁ * σ₂ = τ (σ₁ * σ₂) := (hτ_id (σ₁ * σ₂)).symm
      _ = τ σ₂ * τ σ₁ := τ.map_mul σ₁ σ₂
      _ = σ₂ * σ₁ := by rw [hτ_id σ₂, hτ_id σ₁]
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hcomm
  have hL : (σ₁ * σ₂) 0 = 1 := by decide
  have hR : (σ₂ * σ₁) 0 = 2 := by decide
  rw [hL, hR] at h0
  exact absurd h0 (by decide)

/-- **Sharpness of Gelfand's Criterion**: for `G = Equiv.Perm (Fin 3)` (`S₃`) and `K = ⊥`,
`SphericalHecke (Equiv.Perm (Fin 3)) ⊥ ℤ` is **non-commutative** (`∃ f₁ f₂, f₁ * f₂ ≠ f₂ * f₁`). -/
theorem exists_mul_ne_mul_comm_perm_fin3 :
    ∃ f₁ f₂ : SphericalHecke (Equiv.Perm (Fin 3)) (⊥ : Subgroup (Equiv.Perm (Fin 3))) ℤ,
      f₁ * f₂ ≠ f₂ * f₁ := by
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨botBasis σ₁, botBasis σ₂, ?_⟩
  intro heq
  have himg := congrArg (botAlgEquiv (Equiv.Perm (Fin 3)) ℤ) heq
  rw [botBasis_mul, botBasis_mul, botAlgEquiv_botBasis, botAlgEquiv_botBasis] at himg
  have hcoeff := congrArg (fun p => p.coeff (σ₁ * σ₂)) himg
  have hne : σ₂ * σ₁ ≠ σ₁ * σ₂ := by
    intro h
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
    have hR : (σ₁ * σ₂) 0 = 1 := by decide
    have hL : (σ₂ * σ₁) 0 = 2 := by decide
    rw [hL, hR] at h0
    exact absurd h0 (by decide)
  simp only [MonoidAlgebra.coeff_single] at hcoeff
  classical
  have hzero : Finsupp.single (σ₂ * σ₁) (1 : ℤ) (σ₁ * σ₂) = 0 := by
    simp [hne]
  rw [Finsupp.single_eq_same, hzero] at hcoeff
  exact one_ne_zero hcoeff

end Witnesses

end

end UnramifiedUnitarySatake.SphericalHeckeAlgebra

end
