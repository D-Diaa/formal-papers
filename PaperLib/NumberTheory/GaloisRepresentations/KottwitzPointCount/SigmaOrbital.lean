module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Twisted Orbital Integrals, Twisted Trace Identities, and Base-Change Transfer

Finite-group model of Kottwitz's $\sigma$-twisted orbital integrals, the twisted Arthur–Selberg
geometric trace expansion, endoscopic and base-change norm-transfer pairs (`TwistedTransferPair`),
the Unit-Element and Normal-Subgroup Fundamental Lemmas, and the Saito–Shintani quadratic
base-change Fundamental Lemma for `G = H × H` under coordinate swap (`swapMulEquiv H`) and product
norm (`baseChangeNorm H`), instantiated concretely on `Equiv.Perm (Fin 3)`,
`Multiplicative (ZMod 3)`, and `Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)` alongside sharpness
counterexamples.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
  **5** (1992), 373–444, Sections 4–5.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*, Ann. of Math.
  (2) **173** (2011), 1645–1741, Sections 3.2 and 4.2.
* H. Saito (1975); T. Shintani, Proc. Sympos. Pure Math. **33** (1979), Part 2, 97–110.
-/

@[expose] public section

namespace KottwitzTwistedOrbital

/-! ### 1. Twisted Conjugation, Twisted Centralizers, and Orbital Sums -/

section TwistedConj
variable {G : Type*} [Group G]

/-- The `σ`-twisted conjugation action `(g, δ) ↦ g * δ * (σ g)⁻¹` on a group `G`. -/
def twistedConj (σ : G ≃* G) (g δ : G) : G := g * δ * (σ g)⁻¹
/-- Definitional unfolding of `twistedConj`. -/
@[scoped simp] theorem twistedConj_apply (σ : G ≃* G) (g δ : G) :
    twistedConj σ g δ = g * δ * (σ g)⁻¹ := rfl
/-- Triviality of `σ`-twisted conjugation by the identity element `1 : G`. -/
@[scoped simp] theorem twistedConj_one (σ : G ≃* G) (δ : G) : twistedConj σ 1 δ = δ := by
  simp only [twistedConj_apply, one_mul, map_one, inv_one, mul_one]
/-- Associativity of `σ`-twisted conjugation under group multiplication `g₁ * g₂`. -/
theorem twistedConj_mul (σ : G ≃* G) (g₁ g₂ δ : G) :
    twistedConj σ (g₁ * g₂) δ = twistedConj σ g₁ (twistedConj σ g₂ δ) := by
  simp only [twistedConj_apply, map_mul, mul_inv_rev]
  group
/-- Left-inverse cancellation for `σ`-twisted conjugation by `g⁻¹` followed by `g`. -/
@[scoped simp] theorem twistedConj_inv_cancel_left (σ : G ≃* G) (g δ : G) :
    twistedConj σ g⁻¹ (twistedConj σ g δ) = δ := by
  rw [← twistedConj_mul, inv_mul_cancel, twistedConj_one]
/-- Right-inverse cancellation for `σ`-twisted conjugation by `g` followed by `g⁻¹`. -/
@[scoped simp] theorem twistedConj_inv_cancel_right (σ : G ≃* G) (g δ : G) :
    twistedConj σ g (twistedConj σ g⁻¹ δ) = δ := by
  rw [← twistedConj_mul, mul_inv_cancel, twistedConj_one]
/-- For `σ = MulEquiv.refl G`, `σ`-twisted conjugation reduces to ordinary conjugation. -/
@[scoped simp] theorem twistedConj_refl (g δ : G) :
    twistedConj (MulEquiv.refl G) g δ = g * δ * g⁻¹ := rfl
/-- Bijection `G ≃ G` induced by `σ`-twisted conjugation by a fixed `g : G`. -/
def twistedConjEquiv (σ : G ≃* G) (g : G) : G ≃ G where
  toFun δ := twistedConj σ g δ
  invFun δ := twistedConj σ g⁻¹ δ
  left_inv δ := twistedConj_inv_cancel_left σ g δ
  right_inv δ := twistedConj_inv_cancel_right σ g δ
/-- Evaluation of `twistedConjEquiv`. -/
@[scoped simp] theorem twistedConjEquiv_apply (σ : G ≃* G) (g δ : G) :
    twistedConjEquiv σ g δ = g * δ * (σ g)⁻¹ := rfl
/-- Evaluation of the inverse of `twistedConjEquiv`. -/
@[scoped simp] theorem twistedConjEquiv_symm_apply (σ : G ≃* G) (g δ : G) :
    (twistedConjEquiv σ g).symm δ = g⁻¹ * δ * σ g := by
  simp only [twistedConjEquiv, Equiv.coe_fn_symm_mk, twistedConj_apply, map_inv, inv_inv]
/-- Relation asserting that `δ₁` and `δ₂` lie in the same `σ`-conjugacy class of `G`. -/
def IsTwistedConj (σ : G ≃* G) (δ₁ δ₂ : G) : Prop := ∃ g : G, g * δ₁ * (σ g)⁻¹ = δ₂
/-- Reflexivity of `σ`-conjugacy `IsTwistedConj`. -/
theorem IsTwistedConj.refl (σ : G ≃* G) (δ : G) : IsTwistedConj σ δ δ := by
  refine ⟨1, ?_⟩
  simp only [one_mul, map_one, inv_one, mul_one]
/-- Symmetry of `σ`-conjugacy `IsTwistedConj`. -/
theorem IsTwistedConj.symm {σ : G ≃* G} {δ₁ δ₂ : G} (h : IsTwistedConj σ δ₁ δ₂) :
    IsTwistedConj σ δ₂ δ₁ := by
  rcases h with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  have h_inv : (σ g⁻¹)⁻¹ = σ g := by rw [map_inv, inv_inv]
  rw [h_inv]
  group
/-- Transitivity of `σ`-conjugacy `IsTwistedConj`. -/
theorem IsTwistedConj.trans {σ : G ≃* G} {δ₁ δ₂ δ₃ : G}
    (h₁₂ : IsTwistedConj σ δ₁ δ₂) (h₂₃ : IsTwistedConj σ δ₂ δ₃) :
    IsTwistedConj σ δ₁ δ₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩
  rcases h₂₃ with ⟨g₂, rfl⟩
  refine ⟨g₂ * g₁, ?_⟩
  rw [map_mul, mul_inv_rev]
  group
/-- `IsTwistedConj σ` is an equivalence relation on `G`. -/
theorem equivalence_isTwistedConj (σ : G ≃* G) : Equivalence (IsTwistedConj σ) :=
  ⟨IsTwistedConj.refl σ, IsTwistedConj.symm, IsTwistedConj.trans⟩
/-- The `Setoid` of `σ`-conjugacy classes `B(G, σ)` on a group `G`. -/
def twistedConjSetoid (σ : G ≃* G) : Setoid G where
  r := IsTwistedConj σ
  iseqv := equivalence_isTwistedConj σ
/-- The `σ`-twisted centralizer subgroup `I_δ = {g ∈ G | g * δ * (σ g)⁻¹ = δ}`. -/
def twistedCentralizer (σ : G ≃* G) (δ : G) : Subgroup G where
  carrier := {g : G | g * δ * (σ g)⁻¹ = δ}
  one_mem' := by
    simp only [Set.mem_ofPred, one_mul, map_one, inv_one, mul_one]
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    simp only [Set.mem_ofPred] at hg₁ hg₂ ⊢
    calc
      (g₁ * g₂) * δ * (σ (g₁ * g₂))⁻¹
          = g₁ * (g₂ * δ * (σ g₂)⁻¹) * (σ g₁)⁻¹ := by
            rw [map_mul, mul_inv_rev]
            group
      _ = g₁ * δ * (σ g₁)⁻¹ := by rw [hg₂]
      _ = δ := hg₁
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred] at hg ⊢
    calc
      g⁻¹ * δ * (σ g⁻¹)⁻¹
          = g⁻¹ * (g * δ * (σ g)⁻¹) * σ g := by
            nth_rw 1 [← hg]
            rw [map_inv, inv_inv]
      _ = δ := by group
/-- Membership criterion for `twistedCentralizer σ δ`. -/
@[scoped simp] theorem mem_twistedCentralizer_iff (σ : G ≃* G) (δ g : G) :
    g ∈ twistedCentralizer σ δ ↔ g * δ * (σ g)⁻¹ = δ := Iff.rfl
/-- At `δ = 1`, `g ∈ twistedCentralizer σ 1` iff `σ g = g`. -/
theorem mem_twistedCentralizer_one_iff (σ : G ≃* G) (g : G) :
    g ∈ twistedCentralizer σ 1 ↔ σ g = g := by
  rw [mem_twistedCentralizer_iff, mul_one, mul_inv_eq_one]
  exact eq_comm
/-- Inner conjugation by `h` maps `twistedCentralizer σ δ` isomorphically onto
`twistedCentralizer σ (h * δ * (σ h)⁻¹)`. -/
def twistedCentralizerConjEquiv (σ : G ≃* G) (h δ : G) :
    twistedCentralizer σ δ ≃* twistedCentralizer σ (h * δ * (σ h)⁻¹) where
  toFun g := ⟨h * g.1 * h⁻¹, by
    have hg : g.1 * δ * (σ g.1)⁻¹ = δ := g.2
    change (h * g.1 * h⁻¹) * (h * δ * (σ h)⁻¹) * (σ (h * g.1 * h⁻¹))⁻¹ = h * δ * (σ h)⁻¹
    calc
      (h * g.1 * h⁻¹) * (h * δ * (σ h)⁻¹) * (σ (h * g.1 * h⁻¹))⁻¹
          = h * (g.1 * δ * (σ g.1)⁻¹) * (σ h)⁻¹ := by
            simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
            group
      _ = h * δ * (σ h)⁻¹ := by rw [hg]⟩
  invFun g := ⟨h⁻¹ * g.1 * h, by
    have hg : g.1 * (h * δ * (σ h)⁻¹) * (σ g.1)⁻¹ = h * δ * (σ h)⁻¹ := g.2
    change (h⁻¹ * g.1 * h) * δ * (σ (h⁻¹ * g.1 * h))⁻¹ = δ
    calc
      (h⁻¹ * g.1 * h) * δ * (σ (h⁻¹ * g.1 * h))⁻¹
          = h⁻¹ * (g.1 * (h * δ * (σ h)⁻¹) * (σ g.1)⁻¹) * σ h := by
            simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
            group
      _ = h⁻¹ * (h * δ * (σ h)⁻¹) * σ h := by rw [hg]
      _ = δ := by group⟩
  left_inv g := by
    ext
    dsimp only
    group
  right_inv g := by
    ext
    dsimp only
    group
  map_mul' g₁ g₂ := by
    ext
    simp only [Subgroup.coe_mul]
    group
end TwistedConj

section OrbitalSums
variable {G R : Type*} [Group G] [Fintype G] [CommRing R]

/-- Finite-model untwisted orbital integral `O_γ(f) = ∑ g : G, f (g * γ * g⁻¹)`. -/
def orbitalSum (f : G → R) (γ : G) : R := ∑ g : G, f (g * γ * g⁻¹)
/-- Finite-model `σ`-twisted orbital integral `TO_{δ,σ}(f) = ∑ g : G, f (g * δ * (σ g)⁻¹)`. -/
def twistedOrbitalSum (σ : G ≃* G) (f : G → R) (δ : G) : R := ∑ g : G, f (g * δ * (σ g)⁻¹)
/-- Definitional unfolding of `orbitalSum`. -/
theorem orbitalSum_def (f : G → R) (γ : G) : orbitalSum f γ = ∑ g : G, f (g * γ * g⁻¹) := rfl
/-- Definitional unfolding of `twistedOrbitalSum`. -/
theorem twistedOrbitalSum_def (σ : G ≃* G) (f : G → R) (δ : G) :
    twistedOrbitalSum σ f δ = ∑ g : G, f (g * δ * (σ g)⁻¹) := rfl
/-- For `σ = MulEquiv.refl G`, `twistedOrbitalSum` reduces identically to `orbitalSum`. -/
@[scoped simp] theorem twistedOrbitalSum_refl (f : G → R) (γ : G) :
    twistedOrbitalSum (MulEquiv.refl G) f γ = orbitalSum f γ := rfl
/-- Untwisted orbital integral of the zero function is zero. -/
@[scoped simp] theorem orbitalSum_zero (γ : G) : orbitalSum (0 : G → R) γ = 0 := by
  simp only [orbitalSum, Pi.zero_apply, Finset.sum_const_zero]
/-- Additivity of `orbitalSum` in the test function `f`. -/
theorem orbitalSum_add (f₁ f₂ : G → R) (γ : G) :
    orbitalSum (f₁ + f₂) γ = orbitalSum f₁ γ + orbitalSum f₂ γ := by
  simp only [orbitalSum, Pi.add_apply, Finset.sum_add_distrib]
/-- Negation linearity of `orbitalSum`. -/
theorem orbitalSum_neg (f : G → R) (γ : G) : orbitalSum (-f) γ = -orbitalSum f γ := by
  simp only [orbitalSum, Pi.neg_apply, Finset.sum_neg_distrib]
/-- Subtraction linearity of `orbitalSum`. -/
theorem orbitalSum_sub (f₁ f₂ : G → R) (γ : G) :
    orbitalSum (f₁ - f₂) γ = orbitalSum f₁ γ - orbitalSum f₂ γ := by
  simp only [orbitalSum, Pi.sub_apply, Finset.sum_sub_distrib]
/-- Scalar multiplication linearity of `orbitalSum`. -/
theorem orbitalSum_smul (c : R) (f : G → R) (γ : G) :
    orbitalSum (c • f) γ = c * orbitalSum f γ := by
  simp only [orbitalSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
/-- Untwisted orbital integral of a constant function equals `|G| * c`. -/
theorem orbitalSum_const (c : R) (γ : G) :
    orbitalSum (fun _ : G ↦ c) γ = (Fintype.card G : R) * c := by
  simp only [orbitalSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- Twisted orbital integral of the zero function is zero. -/
@[scoped simp] theorem twistedOrbitalSum_zero (σ : G ≃* G) (δ : G) :
    twistedOrbitalSum σ (0 : G → R) δ = 0 := by
  simp only [twistedOrbitalSum, Pi.zero_apply, Finset.sum_const_zero]
/-- Additivity of `twistedOrbitalSum` in the test function `f`. -/
theorem twistedOrbitalSum_add (σ : G ≃* G) (f₁ f₂ : G → R) (δ : G) :
    twistedOrbitalSum σ (f₁ + f₂) δ =
      twistedOrbitalSum σ f₁ δ + twistedOrbitalSum σ f₂ δ := by
  simp only [twistedOrbitalSum, Pi.add_apply, Finset.sum_add_distrib]
/-- Negation linearity of `twistedOrbitalSum`. -/
theorem twistedOrbitalSum_neg (σ : G ≃* G) (f : G → R) (δ : G) :
    twistedOrbitalSum σ (-f) δ = -twistedOrbitalSum σ f δ := by
  simp only [twistedOrbitalSum, Pi.neg_apply, Finset.sum_neg_distrib]
/-- Subtraction linearity of `twistedOrbitalSum`. -/
theorem twistedOrbitalSum_sub (σ : G ≃* G) (f₁ f₂ : G → R) (δ : G) :
    twistedOrbitalSum σ (f₁ - f₂) δ =
      twistedOrbitalSum σ f₁ δ - twistedOrbitalSum σ f₂ δ := by
  simp only [twistedOrbitalSum, Pi.sub_apply, Finset.sum_sub_distrib]
/-- Scalar multiplication linearity of `twistedOrbitalSum`. -/
theorem twistedOrbitalSum_smul (σ : G ≃* G) (c : R) (f : G → R) (δ : G) :
    twistedOrbitalSum σ (c • f) δ = c * twistedOrbitalSum σ f δ := by
  simp only [twistedOrbitalSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
/-- Twisted orbital integral of a constant function equals `|G| * c`. -/
theorem twistedOrbitalSum_const (σ : G ≃* G) (c : R) (δ : G) :
    twistedOrbitalSum σ (fun _ : G ↦ c) δ = (Fintype.card G : R) * c := by
  simp only [twistedOrbitalSum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- `R`-linear operator sending `f : G → R` to `δ ↦ twistedOrbitalSum σ f δ`. -/
def twistedOrbitalLinearMap (σ : G ≃* G) : (G → R) →ₗ[R] (G → R) where
  toFun f δ := twistedOrbitalSum σ f δ
  map_add' f₁ f₂ := by
    ext δ
    exact twistedOrbitalSum_add σ f₁ f₂ δ
  map_smul' c f := by
    ext δ
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    exact twistedOrbitalSum_smul σ c f δ
/-- Evaluation of `twistedOrbitalLinearMap`. -/
@[scoped simp] theorem twistedOrbitalLinearMap_apply (σ : G ≃* G) (f : G → R) (δ : G) :
    twistedOrbitalLinearMap σ f δ = twistedOrbitalSum σ f δ := rfl
/-- Invariance of `twistedOrbitalSum σ f` under `σ`-twisted conjugation `δ ↦ g * δ * (σ g)⁻¹`.
-/
theorem twistedOrbitalSum_conj (σ : G ≃* G) (f : G → R) (g δ : G) :
    twistedOrbitalSum σ f (g * δ * (σ g)⁻¹) = twistedOrbitalSum σ f δ := by
  unfold twistedOrbitalSum
  let rMul : G ≃ G :=
    { toFun := fun h ↦ h * g, invFun := fun h ↦ h * g⁻¹,
      left_inv := fun _ ↦ by group, right_inv := fun _ ↦ by group }
  refine Fintype.sum_equiv rMul _ _ (fun h ↦ ?_)
  simp only [rMul, Equiv.coe_fn_mk, map_mul, mul_inv_rev]
  exact congrArg f (by group)
/-- Invariance of `orbitalSum f` under ordinary conjugation `γ ↦ g * γ * g⁻¹`. -/
theorem orbitalSum_conj (f : G → R) (g γ : G) : orbitalSum f (g * γ * g⁻¹) = orbitalSum f γ := by
  rw [← twistedOrbitalSum_refl, ← twistedOrbitalSum_refl]
  exact twistedOrbitalSum_conj (MulEquiv.refl G) f g γ
/-- Equal `σ`-twisted orbital integrals on `σ`-conjugate elements. -/
theorem twistedOrbitalSum_eq_of_isTwistedConj {σ : G ≃* G} (f : G → R) {δ₁ δ₂ : G}
    (h : IsTwistedConj σ δ₁ δ₂) :
    twistedOrbitalSum σ f δ₁ = twistedOrbitalSum σ f δ₂ := by
  rcases h with ⟨g, rfl⟩
  exact (twistedOrbitalSum_conj σ f g δ₁).symm
/-- Summing `twistedOrbitalSum σ f δ` over all `δ : G` yields `|G| * ∑ δ : G, f δ`. -/
theorem sum_twistedOrbitalSum (σ : G ≃* G) (f : G → R) :
    ∑ δ : G, twistedOrbitalSum σ f δ = (Fintype.card G : R) * ∑ δ : G, f δ := by
  unfold twistedOrbitalSum
  rw [Finset.sum_comm]
  have h_inner : ∀ g : G, ∑ δ : G, f (g * δ * (σ g)⁻¹) = ∑ δ : G, f δ := by
    intro g
    exact Equiv.sum_comp (twistedConjEquiv σ g) f
  simp only [h_inner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end OrbitalSums

section OrbitSupportAndMultiplicity
variable {G R : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing R]

/-- The `σ`-conjugacy orbit `{g * δ * (σ g)⁻¹ | g ∈ G}` of `δ` as a `Finset G`. -/
def twistedOrbit (σ : G ≃* G) (δ : G) : Finset G :=
  Finset.univ.image (fun g : G ↦ g * δ * (σ g)⁻¹)
/-- Support sum of `f` over the `σ`-conjugacy orbit of `δ` (counting each orbit point once). -/
def twistedOrbitSupportSum (σ : G ≃* G) (f : G → R) (δ : G) : R :=
  ∑ x ∈ Finset.univ.image (fun g : G ↦ g * δ * (σ g)⁻¹), f x
/-- Definitional relation `twistedOrbitSupportSum σ f δ = ∑ x ∈ twistedOrbit σ δ, f x`. -/
theorem twistedOrbitSupportSum_eq_sum_twistedOrbit (σ : G ≃* G) (f : G → R) (δ : G) :
    twistedOrbitSupportSum σ f δ = ∑ x ∈ twistedOrbit σ δ, f x := rfl
/-- Support sum of the zero function is zero. -/
@[scoped simp] theorem twistedOrbitSupportSum_zero (σ : G ≃* G) (δ : G) :
    twistedOrbitSupportSum σ (0 : G → R) δ = 0 := by
  simp only [twistedOrbitSupportSum, Pi.zero_apply, Finset.sum_const_zero]
/-- Additivity of `twistedOrbitSupportSum`. -/
theorem twistedOrbitSupportSum_add (σ : G ≃* G) (f₁ f₂ : G → R) (δ : G) :
    twistedOrbitSupportSum σ (f₁ + f₂) δ =
      twistedOrbitSupportSum σ f₁ δ + twistedOrbitSupportSum σ f₂ δ := by
  simp only [twistedOrbitSupportSum, Pi.add_apply, Finset.sum_add_distrib]
/-- Scalar multiplication linearity of `twistedOrbitSupportSum`. -/
theorem twistedOrbitSupportSum_smul (σ : G ≃* G) (c : R) (f : G → R) (δ : G) :
    twistedOrbitSupportSum σ (c • f) δ = c * twistedOrbitSupportSum σ f δ := by
  simp only [twistedOrbitSupportSum, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
/-- Membership characterization for `twistedOrbit σ δ`. -/
theorem mem_twistedOrbit_iff (σ : G ≃* G) (δ x : G) :
    x ∈ twistedOrbit σ δ ↔ IsTwistedConj σ δ x := by
  simp only [twistedOrbit, Finset.mem_image, Finset.mem_univ, true_and, IsTwistedConj]
/-- Every element `δ` belongs to its own `σ`-orbit `twistedOrbit σ δ`. -/
theorem self_mem_twistedOrbit (σ : G ≃* G) (δ : G) : δ ∈ twistedOrbit σ δ := by
  rw [mem_twistedOrbit_iff]
  exact IsTwistedConj.refl σ δ
/-- Every `σ`-conjugacy orbit `twistedOrbit σ δ` is nonempty. -/
theorem twistedOrbit_nonempty (σ : G ≃* G) (δ : G) : (twistedOrbit σ δ).Nonempty :=
  ⟨δ, self_mem_twistedOrbit σ δ⟩
/-- Invariance of `twistedOrbit σ` under `σ`-twisted conjugation. -/
theorem twistedOrbit_conj (σ : G ≃* G) (g δ : G) :
    twistedOrbit σ (g * δ * (σ g)⁻¹) = twistedOrbit σ δ := by
  ext x
  rw [mem_twistedOrbit_iff, mem_twistedOrbit_iff]
  constructor
  · intro hx
    exact IsTwistedConj.trans ⟨g, rfl⟩ hx
  · intro hx
    exact IsTwistedConj.trans (IsTwistedConj.symm ⟨g, rfl⟩) hx
/-- Two `σ`-orbits coincide if and only if their basepoints are `σ`-conjugate. -/
theorem twistedOrbit_eq_iff_isTwistedConj (σ : G ≃* G) (δ₁ δ₂ : G) :
    twistedOrbit σ δ₁ = twistedOrbit σ δ₂ ↔ IsTwistedConj σ δ₁ δ₂ := by
  constructor
  · intro h_eq
    have h_mem : δ₂ ∈ twistedOrbit σ δ₁ := by
      rw [h_eq]
      exact self_mem_twistedOrbit σ δ₂
    exact (mem_twistedOrbit_iff σ δ₁ δ₂).mp h_mem
  · rintro ⟨g, rfl⟩
    exact (twistedOrbit_conj σ g δ₁).symm
/-- Invariance of `twistedOrbitSupportSum σ f` under `σ`-twisted conjugation. -/
theorem twistedOrbitSupportSum_conj (σ : G ≃* G) (f : G → R) (g δ : G) :
    twistedOrbitSupportSum σ f (g * δ * (σ g)⁻¹) = twistedOrbitSupportSum σ f δ := by
  rw [twistedOrbitSupportSum_eq_sum_twistedOrbit, twistedOrbitSupportSum_eq_sum_twistedOrbit,
    twistedOrbit_conj]
/-- Every fiber of `g ↦ g * δ * (σ g)⁻¹` over an orbit point `x = g₀ * δ * (σ g₀)⁻¹` has
cardinality equal to `Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ}`. -/
theorem card_fiber_twistedConj_eq (σ : G ≃* G) (δ g₀ x : G) (hx : g₀ * δ * (σ g₀)⁻¹ = x) :
    (Finset.univ.filter (fun g : G ↦ g * δ * (σ g)⁻¹ = x)).card =
      Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ} := by
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun g _ ↦ g₀⁻¹ * g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    calc
      (g₀⁻¹ * g) * δ * (σ (g₀⁻¹ * g))⁻¹
          = g₀⁻¹ * (g * δ * (σ g)⁻¹) * σ g₀ := by
            simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
            group
      _ = g₀⁻¹ * (g₀ * δ * (σ g₀)⁻¹) * σ g₀ := by rw [hg, ← hx]
      _ = δ := by group
  · intro g₁ _ g₂ _ h_eq
    exact mul_left_cancel h_eq
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
    refine ⟨g₀ * h, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      calc
        (g₀ * h) * δ * (σ (g₀ * h))⁻¹
            = g₀ * (h * δ * (σ h)⁻¹) * (σ g₀)⁻¹ := by
              rw [map_mul, mul_inv_rev]
              group
        _ = g₀ * δ * (σ g₀)⁻¹ := by rw [hh]
        _ = x := hx
    · group
/-- Orbit–stabilizer cardinality formula for `σ`-twisted conjugation:
`|G| = |I_δ| * |twistedOrbit σ δ|`. -/
theorem card_eq_card_centralizer_mul_card_twistedOrbit (σ : G ≃* G) (δ : G) : Fintype.card G =
      Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ} * (twistedOrbit σ δ).card := by
  have h_part :
      (∑ x ∈ twistedOrbit σ δ,
        (Finset.univ.filter (fun g : G ↦ g * δ * (σ g)⁻¹ = x)).card) =
        (Finset.univ : Finset G).card := by
    simpa only [Finset.card_eq_sum_ones] using
      Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := twistedOrbit σ δ)
        (g := fun g : G ↦ g * δ * (σ g)⁻¹)
        (fun g _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ g))
        (fun _ : G ↦ (1 : ℕ))
  rw [← Finset.card_univ, ← h_part]
  have h_const :
      ∀ x ∈ twistedOrbit σ δ,
        (Finset.univ.filter (fun g : G ↦ g * δ * (σ g)⁻¹ = x)).card =
          Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ} := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨g₀, _, hg₀⟩
    exact card_fiber_twistedConj_eq σ δ g₀ x hg₀
  rw [Finset.sum_congr rfl h_const, Finset.sum_const, smul_eq_mul, mul_comm]
/-- Positivity of the `σ`-twisted centralizer cardinality `|I_δ| > 0`. -/
theorem card_twistedCentralizer_pos (σ : G ≃* G) (δ : G) :
    0 < Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ} := by
  have h_ne : Nonempty {g : G // g * δ * (σ g)⁻¹ = δ} :=
    ⟨⟨1, by simp only [one_mul, map_one, inv_one, mul_one]⟩⟩
  exact Fintype.card_pos
/-- Invariance of the `σ`-twisted centralizer cardinality along `σ`-conjugacy orbits. -/
theorem card_twistedCentralizer_conj (σ : G ≃* G) (h δ : G) :
    Fintype.card {g : G // g * (h * δ * (σ h)⁻¹) * (σ g)⁻¹ = h * δ * (σ h)⁻¹} =
      Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ} :=
  Fintype.card_congr (twistedCentralizerConjEquiv σ h δ).toEquiv.symm
/-- **Centralizer-Multiplicity Factorization** (Kottwitz 1992, §4): the `σ`-twisted orbital
integral equals the `σ`-twisted centralizer cardinality times the orbit support sum. -/
theorem twistedOrbitalSum_eq_card_centralizer_mul_supportSum (σ : G ≃* G) (f : G → R) (δ : G) :
    twistedOrbitalSum σ f δ =
      (Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ} : R) *
        twistedOrbitSupportSum σ f δ := by
  unfold twistedOrbitalSum twistedOrbitSupportSum
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image (fun g : G ↦ g * δ * (σ g)⁻¹))
    (g := fun g : G ↦ g * δ * (σ g)⁻¹)
    (fun g _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ g))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rcases Finset.mem_image.mp hx with ⟨g₀, _, hg₀⟩
  have h_val :
      ∀ g ∈ Finset.univ.filter (fun g : G ↦ g * δ * (σ g)⁻¹ = x),
        f (g * δ * (σ g)⁻¹) = f x := by
    intro g hg
    rw [(Finset.mem_filter.mp hg).2]
  rw [Finset.sum_congr rfl h_val, Finset.sum_const, nsmul_eq_mul,
    card_fiber_twistedConj_eq σ δ g₀ x hg₀]
end OrbitSupportAndMultiplicity

/-! ### 2. Twisted Convolution Operators and Finite Twisted Arthur–Selberg Trace Identity -/

section KernelDefs
/-- Indicator function `1_{1}` of the identity element in a type with `1` and decidable equality.
-/
def unitIndicator (M : Type*) [One M] [DecidableEq M] (S : Type*) [CommRing S] : M → S :=
  fun x ↦ if x = 1 then 1 else 0
/-- Evaluation of `unitIndicator` at `1`. -/
@[scoped simp]
theorem unitIndicator_one (M : Type*) [One M] [DecidableEq M] (S : Type*) [CommRing S] :
    unitIndicator M S 1 = 1 := by simp only [unitIndicator, ↓reduceIte]
/-- Evaluation of `unitIndicator` away from `1`. -/
theorem unitIndicator_of_ne_one {M : Type*} [One M] [DecidableEq M] (S : Type*) [CommRing S]
    {x : M} (hx : x ≠ 1) :
    unitIndicator M S x = 0 := by simp only [unitIndicator, hx, ↓reduceIte]
/-- Left-invariant right-regular convolution kernel matrix `M_f(x, y) = f (x⁻¹ * y)`. -/
def convKernelMatrix {G R : Type*} [Group G] (f : G → R) : Matrix G G R := fun x y ↦ f (x⁻¹ * y)
/-- Entry evaluation for `convKernelMatrix`. -/
@[scoped simp] theorem convKernelMatrix_apply {G R : Type*} [Group G] (f : G → R) (x y : G) :
    convKernelMatrix f x y = f (x⁻¹ * y) := rfl
/-- Additivity of `convKernelMatrix`. -/
theorem convKernelMatrix_add {G R : Type*} [Group G] [CommRing R] (f₁ f₂ : G → R) :
    convKernelMatrix (f₁ + f₂) = convKernelMatrix f₁ + convKernelMatrix f₂ := by
  ext x y
  rfl
/-- Scalar linearity of `convKernelMatrix`. -/
theorem convKernelMatrix_smul {G R : Type*} [Group G] [CommRing R] (c : R) (f : G → R) :
    convKernelMatrix (c • f) = c • convKernelMatrix f := by
  ext x y
  rfl
/-- `convKernelMatrix` maps `unitIndicator` to the identity matrix `1 : Matrix G G R`. -/
@[scoped simp]
theorem convKernelMatrix_unitIndicator {G R : Type*} [Group G] [DecidableEq G] [CommRing R] :
    convKernelMatrix (unitIndicator G R) = (1 : Matrix G G R) := by
  ext x y
  simp only [convKernelMatrix_apply, unitIndicator, Matrix.one_apply, inv_mul_eq_one]
/-- The `σ`-shift permutation matrix `P_σ(x, y) = 1` if `x = σ y` and `0` otherwise. -/
def sigmaShiftMatrix {G R : Type*} [Group G] [DecidableEq G] [CommRing R]
    (σ : G ≃* G) : Matrix G G R :=
  fun x y ↦ if x = σ y then 1 else 0
/-- Entry evaluation for `sigmaShiftMatrix`. -/
@[scoped simp] theorem sigmaShiftMatrix_apply {G R : Type*} [Group G] [DecidableEq G] [CommRing R]
    (σ : G ≃* G) (x y : G) :
    sigmaShiftMatrix (R := R) σ x y = if x = σ y then 1 else 0 := rfl
/-- General `(δ₀, σ)`-twisted shift permutation matrix `P_{δ₀,σ}(x, y) = [x = δ₀ * σ y]`. -/
def twistedShiftMatrix {G R : Type*} [Group G] [DecidableEq G] [CommRing R]
    (σ : G ≃* G) (δ₀ : G) : Matrix G G R :=
  fun x y ↦ if x = δ₀ * σ y then 1 else 0
/-- Entry evaluation for `twistedShiftMatrix`. -/
@[scoped simp]
theorem twistedShiftMatrix_apply {G R : Type*} [Group G] [DecidableEq G] [CommRing R]
    (σ : G ≃* G) (δ₀ x y : G) :
    twistedShiftMatrix (R := R) σ δ₀ x y = if x = δ₀ * σ y then 1 else 0 := rfl
/-- At `δ₀ = 1`, `twistedShiftMatrix σ 1` coincides with `sigmaShiftMatrix σ`. -/
@[scoped simp] theorem twistedShiftMatrix_one {G R : Type*} [Group G] [DecidableEq G] [CommRing R]
    (σ : G ≃* G) :
    twistedShiftMatrix (R := R) σ 1 = sigmaShiftMatrix (R := R) σ := by
  ext x y
  simp only [twistedShiftMatrix_apply, sigmaShiftMatrix_apply, one_mul]
/-- Automorphic kernel matrix `K_{S,f}(x, y) = ∑ γ ∈ S, f (x⁻¹ * γ * y)` associated to a finite
subset `S ⊆ G` (such as a finite discrete subgroup `Γ ≤ G`). -/
def automorphicKernelMatrix {G R : Type*} [Group G] [CommRing R]
    (S : Finset G) (f : G → R) : Matrix G G R :=
  fun x y ↦ ∑ γ ∈ S, f (x⁻¹ * γ * y)
/-- Entry evaluation of `automorphicKernelMatrix`. -/
@[scoped simp] theorem automorphicKernelMatrix_apply {G R : Type*} [Group G] [CommRing R]
    (S : Finset G) (f : G → R) (x y : G) :
    automorphicKernelMatrix S f x y = ∑ γ ∈ S, f (x⁻¹ * γ * y) := rfl
end KernelDefs

section GroupConvAlgebra
variable {G R : Type*} [Group G] [Fintype G] [CommRing R]

/-- Finite group convolution `(f₁ ⋆ f₂)(g) = ∑ h : G, f₁ h * f₂ (h⁻¹ * g)`. -/
def groupConv (f₁ f₂ : G → R) (g : G) : R := ∑ h : G, f₁ h * f₂ (h⁻¹ * g)
/-- Definitional unfolding of `groupConv`. -/
@[scoped simp] theorem groupConv_apply (f₁ f₂ : G → R) (g : G) :
    groupConv f₁ f₂ g = ∑ h : G, f₁ h * f₂ (h⁻¹ * g) := rfl
/-- Associativity of finite group convolution `groupConv`. -/
theorem groupConv_assoc (f₁ f₂ f₃ : G → R) :
    groupConv (groupConv f₁ f₂) f₃ = groupConv f₁ (groupConv f₂ f₃) := by
  ext g
  simp only [groupConv_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ ↦ ?_)
  let lMul : G ≃ G :=
    { toFun := fun w ↦ u * w, invFun := fun w ↦ u⁻¹ * w,
      left_inv := fun _ ↦ by group, right_inv := fun _ ↦ by group }
  rw [← Equiv.sum_comp lMul]
  simp only [lMul, Equiv.coe_fn_mk, inv_mul_cancel_left, mul_inv_rev, mul_assoc]
/-- `convKernelMatrix` intertwines `groupConv` with matrix multiplication. -/
theorem convKernelMatrix_groupConv (f₁ f₂ : G → R) :
    convKernelMatrix (groupConv f₁ f₂) = convKernelMatrix f₁ * convKernelMatrix f₂ := by
  ext x z
  simp only [convKernelMatrix_apply, groupConv_apply, Matrix.mul_apply]
  let lMul : G ≃ G :=
    { toFun := fun h ↦ x * h, invFun := fun h ↦ x⁻¹ * h,
      left_inv := fun _ ↦ by group, right_inv := fun _ ↦ by group }
  refine Fintype.sum_equiv lMul _ _ (fun h ↦ ?_)
  simp only [lMul, Equiv.coe_fn_mk, inv_mul_cancel_left, mul_inv_rev, mul_assoc]
end GroupConvAlgebra

section TwistedTraceAndClassDecomposition
variable {G R : Type*} [Group G] [Fintype G] [DecidableEq G] [CommRing R]

/-- Left identity law `unitIndicator ⋆ f = f` for group convolution. -/
@[scoped simp] theorem unitIndicator_groupConv (f : G → R) :
    groupConv (unitIndicator G R) f = f := by
  ext g
  simp only [groupConv_apply, unitIndicator, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_one]
/-- Right identity law `f ⋆ unitIndicator = f` for group convolution. -/
@[scoped simp] theorem groupConv_unitIndicator (f : G → R) :
    groupConv f (unitIndicator G R) = f := by
  ext g
  unfold groupConv unitIndicator
  have h_iff : ∀ h : G, (h⁻¹ * g = 1) ↔ (h = g) := fun _ ↦ inv_mul_eq_one
  simp only [h_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
/-- Semidirect covariance of `convKernelMatrix` and `sigmaShiftMatrix`: conjugating `M_f` by
`sigmaShiftMatrix σ` yields `P_{σ⁻¹} * M_f * P_σ = M_{f ∘ σ}`. -/
theorem sigmaShiftMatrix_inv_mul_convKernelMatrix_mul (σ : G ≃* G) (f : G → R) :
    sigmaShiftMatrix (R := R) σ.symm * convKernelMatrix f * sigmaShiftMatrix (R := R) σ =
      convKernelMatrix (f ∘ σ) := by
  ext x z
  simp only [Matrix.mul_apply, sigmaShiftMatrix_apply, convKernelMatrix_apply, Function.comp_apply,
    ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  have h_lhs : ∀ y : G, (x = σ.symm y) ↔ (σ x = y) := by
    intro y
    exact ⟨fun h ↦ by rw [h, MulEquiv.apply_symm_apply],
      fun h ↦ by rw [← h, MulEquiv.symm_apply_apply]⟩
  simp only [h_lhs, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq', ← map_inv, ← map_mul]
/-- Entry evaluation of the product `convKernelMatrix f * twistedShiftMatrix σ δ₀`. -/
theorem convKernelMatrix_mul_twistedShiftMatrix_apply (σ : G ≃* G) (f : G → R) (δ₀ x z : G) :
    (convKernelMatrix f * twistedShiftMatrix (R := R) σ δ₀) x z =
      f (x⁻¹ * δ₀ * σ z) := by
  simp only [Matrix.mul_apply, convKernelMatrix_apply, twistedShiftMatrix_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
/-- **Twisted Shift Operator Trace Identity**: the matrix trace of
`convKernelMatrix f * twistedShiftMatrix σ δ₀` equals `twistedOrbitalSum σ f δ₀`. -/
theorem trace_convKernelMatrix_mul_twistedShiftMatrix (σ : G ≃* G) (f : G → R) (δ₀ : G) :
    (convKernelMatrix f * twistedShiftMatrix (R := R) σ δ₀).trace =
      twistedOrbitalSum σ f δ₀ := by
  simp only [Matrix.trace, Matrix.diag_apply,
    convKernelMatrix_mul_twistedShiftMatrix_apply]
  unfold twistedOrbitalSum
  refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun x ↦ ?_)
  simp only [Equiv.inv_apply, inv_inv, map_inv]
/-- **Identity-Element Twisted Trace Formula**: `(convKernelMatrix f * sigmaShiftMatrix σ).trace`
equals the identity `σ`-twisted orbital sum `twistedOrbitalSum σ f 1`. -/
theorem trace_convKernelMatrix_mul_sigmaShiftMatrix (σ : G ≃* G) (f : G → R) :
    (convKernelMatrix f * sigmaShiftMatrix (R := R) σ).trace =
      twistedOrbitalSum σ f 1 := by
  rw [← twistedShiftMatrix_one, trace_convKernelMatrix_mul_twistedShiftMatrix]
/-- **Finite Twisted Arthur–Selberg Subset Trace Identity**: the trace of
`automorphicKernelMatrix S f * sigmaShiftMatrix σ` equals the sum of `twistedOrbitalSum σ f δ`
over `δ ∈ S`. -/
theorem trace_automorphicKernelMatrix_mul_sigmaShiftMatrix
    (σ : G ≃* G) (S : Finset G) (f : G → R) :
    (automorphicKernelMatrix S f * sigmaShiftMatrix (R := R) σ).trace =
      ∑ δ ∈ S, twistedOrbitalSum σ f δ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    automorphicKernelMatrix_apply, sigmaShiftMatrix_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun δ _ ↦ ?_)
  unfold twistedOrbitalSum
  refine Fintype.sum_equiv (Equiv.inv G) _ _ (fun x ↦ ?_)
  simp only [Equiv.inv_apply, inv_inv, map_inv]
/-- Finite set `B(G, σ)` of all `σ`-conjugacy orbits `twistedOrbit σ δ` in `G`. -/
def twistedClasses (σ : G ≃* G) : Finset (Finset G) := Finset.univ.image (twistedOrbit σ)
/-- Membership in `twistedClasses σ`. -/
theorem mem_twistedClasses_iff (σ : G ≃* G) (O : Finset G) :
    O ∈ twistedClasses σ ↔ ∃ δ : G, twistedOrbit σ δ = O := by
  simp only [twistedClasses, Finset.mem_image, Finset.mem_univ, true_and]
/-- Distinct `σ`-conjugacy classes in `twistedClasses σ` are disjoint. -/
theorem pairwiseDisjoint_twistedClasses (σ : G ≃* G) :
    (twistedClasses σ : Set (Finset G)).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ h_ne
  change Disjoint O₁ O₂
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases (mem_twistedClasses_iff σ O₁).mp hO₁ with ⟨δ₁, rfl⟩
  rcases (mem_twistedClasses_iff σ O₂).mp hO₂ with ⟨δ₂, rfl⟩
  have h₁ : IsTwistedConj σ δ₁ x := (mem_twistedOrbit_iff σ δ₁ x).mp hx₁
  have h₂ : IsTwistedConj σ δ₂ x := (mem_twistedOrbit_iff σ δ₂ x).mp hx₂
  have h_eq : twistedOrbit σ δ₁ = twistedOrbit σ δ₂ :=
    (twistedOrbit_eq_iff_isTwistedConj σ δ₁ δ₂).mpr
      (IsTwistedConj.trans h₁ (IsTwistedConj.symm h₂))
  exact h_ne h_eq
/-- The disjoint union of all `σ`-conjugacy classes in `twistedClasses σ` is `Finset.univ`. -/
theorem biUnion_twistedClasses_eq_univ (σ : G ≃* G) :
    (twistedClasses σ).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨twistedOrbit σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x),
    self_mem_twistedOrbit σ x⟩
/-- **Class-Sum Decomposition** of `∑ δ : G, f δ` over `O ∈ twistedClasses σ`. -/
theorem sum_eq_sum_twistedClasses (σ : G ≃* G) (f : G → R) :
    ∑ δ : G, f δ = ∑ O ∈ twistedClasses σ, ∑ x ∈ O, f x := by
  conv_lhs => rw [← biUnion_twistedClasses_eq_univ σ]
  exact Finset.sum_biUnion (pairwiseDisjoint_twistedClasses σ)
/-- Existence of a finite set of `σ`-conjugacy class representatives `reps : Finset G` in
bijection with `twistedClasses σ`. -/
theorem exists_transversal_twistedClasses (σ : G ≃* G) : ∃ reps : Finset G,
      Set.BijOn (twistedOrbit σ) (reps : Set G) (twistedClasses σ : Set (Finset G)) := by
  classical
  let pick : Finset G → G := fun O ↦
    if h : ∃ δ : G, twistedOrbit σ δ = O then Classical.choose h else 1
  refine ⟨(twistedClasses σ).image pick, ?_, ?_, ?_⟩
  · intro δ _
    exact Finset.mem_image_of_mem (twistedOrbit σ) (Finset.mem_univ δ)
  · intro δ₁ hδ₁ δ₂ hδ₂ h_orb
    rcases Finset.mem_image.mp hδ₁ with ⟨O₁, hO₁, rfl⟩
    rcases Finset.mem_image.mp hδ₂ with ⟨O₂, hO₂, rfl⟩
    have h_ex₁ : ∃ δ : G, twistedOrbit σ δ = O₁ := (mem_twistedClasses_iff σ O₁).mp hO₁
    have h_ex₂ : ∃ δ : G, twistedOrbit σ δ = O₂ := (mem_twistedClasses_iff σ O₂).mp hO₂
    have h_p₁ : twistedOrbit σ (pick O₁) = O₁ := by
      simp only [pick, h_ex₁, ↓reduceDIte]
      exact Classical.choose_spec h_ex₁
    have h_p₂ : twistedOrbit σ (pick O₂) = O₂ := by
      simp only [pick, h_ex₂, ↓reduceDIte]
      exact Classical.choose_spec h_ex₂
    have h_O_eq : O₁ = O₂ := by
      rw [← h_p₁, ← h_p₂]
      exact h_orb
    rw [h_O_eq]
  · intro O hO
    have h_ex : ∃ δ : G, twistedOrbit σ δ = O := (mem_twistedClasses_iff σ O).mp hO
    refine ⟨pick O, Finset.mem_image_of_mem pick hO, ?_⟩
    simp only [pick, h_ex, ↓reduceDIte]
    exact Classical.choose_spec h_ex
/-- For any transversal `reps` of `twistedClasses σ`, `∑ δ : G, f δ` decomposes into the sum of
`twistedOrbitSupportSum σ f δ` over `δ ∈ reps`. -/
theorem sum_eq_sum_transversal_supportSum (σ : G ≃* G) (f : G → R) {reps : Finset G}
    (h_bij : Set.BijOn (twistedOrbit σ) (reps : Set G) (twistedClasses σ : Set (Finset G))) :
    ∑ δ : G, f δ = ∑ δ ∈ reps, twistedOrbitSupportSum σ f δ := by
  rw [sum_eq_sum_twistedClasses σ f]
  exact (Finset.sum_bij (fun δ _ ↦ twistedOrbit σ δ)
    (fun δ hδ ↦ h_bij.mapsTo hδ)
    (fun δ₁ hδ₁ δ₂ hδ₂ h_eq ↦ h_bij.injOn hδ₁ hδ₂ h_eq)
    (fun O hO ↦ by
      rcases h_bij.surjOn hO with ⟨δ, hδ, rfl⟩
      exact ⟨δ, hδ, rfl⟩)
    (fun _ _ ↦ rfl)).symm
/-- **Kottwitz Rational Geometric Class Expansion**: over any characteristic-zero field `K`, for
every transversal `reps` of `twistedClasses σ`, `∑ δ : G, f δ` equals the sum of normalized `σ`
-twisted orbital integrals `|I_δ|⁻¹ * twistedOrbitalSum σ f δ`. -/
theorem sum_eq_sum_transversal_inv_centralizer_mul_twistedOrbitalSum
    {K : Type*} [Field K] [CharZero K] (σ : G ≃* G) (f : G → K) {reps : Finset G}
    (h_bij : Set.BijOn (twistedOrbit σ) (reps : Set G) (twistedClasses σ : Set (Finset G))) :
    ∑ δ : G, f δ =
      ∑ δ ∈ reps,
        (Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ} : K)⁻¹ *
          twistedOrbitalSum σ f δ := by
  rw [sum_eq_sum_transversal_supportSum σ f h_bij]
  refine Finset.sum_congr rfl (fun δ _ ↦ ?_)
  rw [twistedOrbitalSum_eq_card_centralizer_mul_supportSum]
  have h_ne : (Fintype.card {g : G // g * δ * (σ g)⁻¹ = δ} : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (card_twistedCentralizer_pos σ δ))
  rw [inv_mul_cancel_left₀ h_ne]
end TwistedTraceAndClassDecomposition

/-! ### 3. Norm Maps, Fundamental Lemma Transfer Pairs, and Unit-Element Matching -/

section NormTransferPairs
/-- Compatibility predicate stating that `normMap : G → H` carries `σ`-conjugacy orbits in `G`
into conjugacy classes in `H`. -/
def IsNormMap {G H : Type*} [Group G] [Group H] (σ : G ≃* G) (normMap : G → H) : Prop :=
  ∀ g δ : G, ∃ h : H, normMap (g * δ * (σ g)⁻¹) = h * normMap δ * h⁻¹
/-- Strict `σ`-orbit invariance `normMap (g * δ * (σ g)⁻¹) = normMap δ` implies `IsNormMap`. -/
theorem IsNormMap.of_orbit_const {G H : Type*} [Group G] [Group H] {σ : G ≃* G} {normMap : G → H}
    (h_const : ∀ g δ : G, normMap (g * δ * (σ g)⁻¹) = normMap δ) :
    IsNormMap σ normMap := by
  intro g δ
  refine ⟨1, ?_⟩
  simp only [h_const g δ, one_mul, inv_one, mul_one]
/-- Along any `IsNormMap σ normMap`, `δ ↦ orbitalSum f (normMap δ)` is `σ`-conjugacy invariant.
-/
theorem IsNormMap.orbitalSum_comp_conj {G H R : Type*} [Group G] [Group H] [Fintype H]
    [CommRing R] {σ : G ≃* G} {normMap : G → H} (hN : IsNormMap σ normMap)
    (f : H → R) (g δ : G) :
    orbitalSum f (normMap (g * δ * (σ g)⁻¹)) = orbitalSum f (normMap δ) := by
  rcases hN g δ with ⟨h, h_eq⟩
  rw [h_eq, orbitalSum_conj]
/-- **Fundamental Lemma Norm-Transfer Pair**: pairs a test function `ϕ : G → R` on a finite group
`G` equipped with `σ : G ≃* G` and a transferred function `f : H → R` on `H` whose untwisted
orbital integrals match the `σ`-twisted orbital integrals of `ϕ` along `normMap : G → H`. -/
@[ext] structure TwistedTransferPair {G H : Type*} (R : Type*)
    [Group G] [Fintype G] [Group H] [Fintype H] [CommRing R]
    (σ : G ≃* G) (normMap : G → H) where
  /-- Test function on the twisted group `G`. -/
  ϕ : G → R
  /-- Transferred test function on the target group `H`. -/
  f : H → R
  /-- Compatibility of `normMap` mapping `σ`-conjugacy classes in `G` into conjugacy classes in
  `H`. -/
  normMap_conj : ∀ g δ : G, ∃ h : H, normMap (g * δ * (σ g)⁻¹) = h * normMap δ * h⁻¹
  /-- Exact orbital integral transfer identity `TO_{δ,σ}(ϕ) = O_{N(δ)}(f)` for all `δ : G`. -/
  orbital_eq : ∀ δ : G, twistedOrbitalSum σ ϕ δ = orbitalSum f (normMap δ)

section TransferAlgebra
variable {G H R : Type*} [Group G] [Fintype G] [Group H] [Fintype H] [CommRing R]
variable {σ : G ≃* G} {normMap : G → H}

/-- Every `TwistedTransferPair` witnesses `IsNormMap σ normMap`. -/
theorem TwistedTransferPair.isNormMap (p : TwistedTransferPair R σ normMap) :
    IsNormMap σ normMap :=
  p.normMap_conj
/-- Zero `TwistedTransferPair` attached to a valid norm map `hN : IsNormMap σ normMap`. -/
def TwistedTransferPair.zero (hN : IsNormMap σ normMap) : TwistedTransferPair R σ normMap where
  ϕ := 0
  f := 0
  normMap_conj := hN
  orbital_eq δ := by rw [twistedOrbitalSum_zero, orbitalSum_zero]
/-- Pointwise sum of two `TwistedTransferPair` s along the same `(σ, normMap)`. -/
def TwistedTransferPair.add (p₁ p₂ : TwistedTransferPair R σ normMap) :
    TwistedTransferPair R σ normMap where
  ϕ := p₁.ϕ + p₂.ϕ
  f := p₁.f + p₂.f
  normMap_conj := p₁.normMap_conj
  orbital_eq δ := by
    rw [twistedOrbitalSum_add, orbitalSum_add, p₁.orbital_eq δ, p₂.orbital_eq δ]
/-- Pointwise negation of a `TwistedTransferPair`. -/
def TwistedTransferPair.neg (p : TwistedTransferPair R σ normMap) :
    TwistedTransferPair R σ normMap where
  ϕ := -p.ϕ
  f := -p.f
  normMap_conj := p.normMap_conj
  orbital_eq δ := by rw [twistedOrbitalSum_neg, orbitalSum_neg, p.orbital_eq δ]
/-- Pointwise difference of two `TwistedTransferPair` s. -/
def TwistedTransferPair.sub (p₁ p₂ : TwistedTransferPair R σ normMap) :
    TwistedTransferPair R σ normMap where
  ϕ := p₁.ϕ - p₂.ϕ
  f := p₁.f - p₂.f
  normMap_conj := p₁.normMap_conj
  orbital_eq δ := by
    rw [twistedOrbitalSum_sub, orbitalSum_sub, p₁.orbital_eq δ, p₂.orbital_eq δ]
/-- Scalar multiple `c • p` of a `TwistedTransferPair`. -/
def TwistedTransferPair.smul (c : R) (p : TwistedTransferPair R σ normMap) :
    TwistedTransferPair R σ normMap where
  ϕ := c • p.ϕ
  f := c • p.f
  normMap_conj := p.normMap_conj
  orbital_eq δ := by rw [twistedOrbitalSum_smul, orbitalSum_smul, p.orbital_eq δ]
/-- Projection `ϕ` of `TwistedTransferPair.add`. -/
@[scoped simp] theorem TwistedTransferPair.add_ϕ (p₁ p₂ : TwistedTransferPair R σ normMap) :
    (p₁.add p₂).ϕ = p₁.ϕ + p₂.ϕ := rfl
/-- Projection `f` of `TwistedTransferPair.add`. -/
@[scoped simp] theorem TwistedTransferPair.add_f (p₁ p₂ : TwistedTransferPair R σ normMap) :
    (p₁.add p₂).f = p₁.f + p₂.f := rfl
/-- Projection `ϕ` of `TwistedTransferPair.smul`. -/
@[scoped simp] theorem TwistedTransferPair.smul_ϕ (c : R) (p : TwistedTransferPair R σ normMap) :
    (p.smul c).ϕ = c • p.ϕ := rfl
/-- Projection `f` of `TwistedTransferPair.smul`. -/
@[scoped simp] theorem TwistedTransferPair.smul_f (c : R) (p : TwistedTransferPair R σ normMap) :
    (p.smul c).f = c • p.f := rfl
/-- `R`-submodule of `((G → R) × (H → R))` consisting of all function pairs `(ϕ, f)` whose `σ`
-twisted and untwisted orbital integrals match along `normMap`. -/
def transferSubmodule (σ : G ≃* G) (normMap : G → H) : Submodule R ((G → R) × (H → R)) where
  carrier := {pair | ∀ δ : G, twistedOrbitalSum σ pair.1 δ = orbitalSum pair.2 (normMap δ)}
  zero_mem' δ := by
    simp only [Prod.fst_zero, Prod.snd_zero, twistedOrbitalSum_zero, orbitalSum_zero]
  add_mem' {a b} ha hb δ := by
    simp only [Prod.fst_add, Prod.snd_add, twistedOrbitalSum_add, orbitalSum_add, ha δ, hb δ]
  smul_mem' c {a} ha δ := by
    simp only [Prod.smul_fst, Prod.smul_snd, twistedOrbitalSum_smul, orbitalSum_smul, ha δ]
/-- Membership characterization for `transferSubmodule σ normMap`. -/
@[scoped simp] theorem mem_transferSubmodule_iff (σ : G ≃* G) (normMap : G → H)
    (pair : (G → R) × (H → R)) :
    pair ∈ transferSubmodule σ normMap ↔
      ∀ δ : G, twistedOrbitalSum σ pair.1 δ = orbitalSum pair.2 (normMap δ) := Iff.rfl
/-- Identity transfer pair `(f, f)` when `H = G`, `σ = MulEquiv.refl G`, and `normMap = id`. -/
def reflTransferPair (f : G → R) : TwistedTransferPair R (MulEquiv.refl G) (id : G → G) where
  ϕ := f
  f := f
  normMap_conj g _ := ⟨g, rfl⟩
  orbital_eq δ := twistedOrbitalSum_refl f δ
end TransferAlgebra

section DirectProductTransfer
/-- Product factorization of `twistedOrbitalSum` on `G₁ × G₂` for pure tensor test functions. -/
theorem twistedOrbitalSum_prod {G₁ G₂ R : Type*}
    [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂] [CommRing R]
    (σ₁ : G₁ ≃* G₁) (σ₂ : G₂ ≃* G₂) (ϕ₁ : G₁ → R) (ϕ₂ : G₂ → R) (δ : G₁ × G₂) :
    twistedOrbitalSum (σ₁.prodCongr σ₂) (fun x : G₁ × G₂ ↦ ϕ₁ x.1 * ϕ₂ x.2) δ =
      twistedOrbitalSum σ₁ ϕ₁ δ.1 * twistedOrbitalSum σ₂ ϕ₂ δ.2 := by
  unfold twistedOrbitalSum
  rw [Fintype.sum_prod_type]
  change (∑ x : G₁, ∑ y : G₂, ϕ₁ (x * δ.1 * (σ₁ x)⁻¹) * ϕ₂ (y * δ.2 * (σ₂ y)⁻¹)) = _
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
/-- Product factorization of `orbitalSum` on `H₁ × H₂` for pure tensor test functions. -/
theorem orbitalSum_prod {H₁ H₂ R : Type*}
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂] [CommRing R]
    (f₁ : H₁ → R) (f₂ : H₂ → R) (γ : H₁ × H₂) :
    orbitalSum (fun y : H₁ × H₂ ↦ f₁ y.1 * f₂ y.2) γ =
      orbitalSum f₁ γ.1 * orbitalSum f₂ γ.2 := by
  rw [← twistedOrbitalSum_refl, ← twistedOrbitalSum_refl, ← twistedOrbitalSum_refl]
  exact twistedOrbitalSum_prod (MulEquiv.refl H₁) (MulEquiv.refl H₂) f₁ f₂ γ
/-- External tensor product of two `TwistedTransferPair` s over `G₁ × G₂` and `H₁ × H₂`. -/
def TwistedTransferPair.prod {G₁ G₂ H₁ H₂ R : Type*}
    [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group H₁] [Fintype H₁] [Group H₂] [Fintype H₂] [CommRing R]
    {σ₁ : G₁ ≃* G₁} {σ₂ : G₂ ≃* G₂} {norm₁ : G₁ → H₁} {norm₂ : G₂ → H₂}
    (p₁ : TwistedTransferPair R σ₁ norm₁) (p₂ : TwistedTransferPair R σ₂ norm₂) :
    TwistedTransferPair R (σ₁.prodCongr σ₂) (Prod.map norm₁ norm₂) where
  ϕ x := p₁.ϕ x.1 * p₂.ϕ x.2
  f y := p₁.f y.1 * p₂.f y.2
  normMap_conj g δ := by
    rcases p₁.normMap_conj g.1 δ.1 with ⟨h₁, hh₁⟩
    rcases p₂.normMap_conj g.2 δ.2 with ⟨h₂, hh₂⟩
    refine ⟨(h₁, h₂), ?_⟩
    ext
    · exact hh₁
    · exact hh₂
  orbital_eq δ := by
    rw [twistedOrbitalSum_prod, orbitalSum_prod, Prod.map_apply,
      p₁.orbital_eq δ.1, p₂.orbital_eq δ.2]
end DirectProductTransfer

section UnitAndNormalSubgroupFundamentalLemma
variable {G H R : Type*} [Group G] [Fintype G] [DecidableEq G]
variable [Group H] [Fintype H] [DecidableEq H] [CommRing R]

/-- Evaluation of the untwisted orbital integral of `unitIndicator H R`: equal to `|H|` at `1`
and `0` away from `1`. -/
theorem orbitalSum_unitIndicator (γ : H) :
    orbitalSum (unitIndicator H R) γ = if γ = 1 then (Fintype.card H : R) else 0 := by
  unfold orbitalSum unitIndicator
  have h_conj_one : ∀ h : H, (h * γ * h⁻¹ = 1) ↔ (γ = 1) := by
    intro h
    constructor
    · intro h_eq
      calc
        γ = h⁻¹ * (h * γ * h⁻¹) * h := by group
        _ = h⁻¹ * 1 * h := by rw [h_eq]
        _ = 1 := by group
    · rintro rfl
      group
  simp only [h_conj_one]
  by_cases hγ : γ = 1
  · simp only [hγ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · simp only [hγ, ↓reduceIte, Finset.sum_const_zero]
private lemma card_twistedCentralizer_one_eq_card_fixed (σ : G ≃* G) :
    Fintype.card {g : G // g * 1 * (σ g)⁻¹ = 1} = Fintype.card {g : G // σ g = g} :=
  Fintype.card_congr (Equiv.subtypeEquivRight (fun g ↦ mem_twistedCentralizer_one_iff σ g))
/-- Evaluation of the `σ`-twisted orbital integral of `unitIndicator G R`: equal to `|G^σ|` when
`δ ∈ twistedOrbit σ 1` and `0` otherwise. -/
theorem twistedOrbitalSum_unitIndicator (σ : G ≃* G) (δ : G) :
    twistedOrbitalSum σ (unitIndicator G R) δ =
      if δ ∈ twistedOrbit σ 1 then (Fintype.card {g : G // σ g = g} : R) else 0 := by
  rw [twistedOrbitalSum_eq_card_centralizer_mul_supportSum]
  by_cases h_mem : δ ∈ twistedOrbit σ 1
  · simp only [h_mem, ↓reduceIte]
    have h_conj : IsTwistedConj σ 1 δ := (mem_twistedOrbit_iff σ 1 δ).mp h_mem
    rcases h_conj with ⟨g₀, rfl⟩
    rw [card_twistedCentralizer_conj σ g₀ 1, card_twistedCentralizer_one_eq_card_fixed σ]
    have h_supp : twistedOrbitSupportSum σ (unitIndicator G R) (g₀ * 1 * (σ g₀)⁻¹) = 1 := by
      rw [twistedOrbitSupportSum_conj σ (unitIndicator G R) g₀ 1,
        twistedOrbitSupportSum_eq_sum_twistedOrbit]
      unfold unitIndicator
      simp only [Finset.sum_ite_eq', self_mem_twistedOrbit σ 1, ↓reduceIte]
    rw [h_supp, mul_one]
  · simp only [h_mem, ↓reduceIte]
    have h_not_one : (1 : G) ∉ twistedOrbit σ δ := by
      intro h_one
      have h_c : IsTwistedConj σ δ 1 := (mem_twistedOrbit_iff σ δ 1).mp h_one
      exact h_mem ((mem_twistedOrbit_iff σ 1 δ).mpr (IsTwistedConj.symm h_c))
    have h_supp_zero : twistedOrbitSupportSum σ (unitIndicator G R) δ = 0 := by
      rw [twistedOrbitSupportSum_eq_sum_twistedOrbit]
      unfold unitIndicator
      simp only [Finset.sum_ite_eq', h_not_one, ↓reduceIte]
    rw [h_supp_zero, mul_zero]
/-- **Unit-Element Fundamental Lemma** (normalized integral form, valid over any `CommRing R`):
whenever `normMap : G → H` satisfies `IsNormMap σ normMap` and
`normMap δ = 1 ↔ IsTwistedConj σ δ 1`, the scaled unit indicators `|H| • 1_{1_G}` and
`|G^σ| • 1_{1_H}` form a `TwistedTransferPair`. -/
def unitElementTransferPair (σ : G ≃* G) (normMap : G → H) (hN : IsNormMap σ normMap)
    (h_ker : ∀ δ : G, normMap δ = 1 ↔ IsTwistedConj σ δ 1) :
    TwistedTransferPair R σ normMap where
  ϕ := (Fintype.card H : R) • unitIndicator G R
  f := (Fintype.card {g : G // σ g = g} : R) • unitIndicator H R
  normMap_conj := hN
  orbital_eq δ := by
    rw [twistedOrbitalSum_smul, orbitalSum_smul, twistedOrbitalSum_unitIndicator,
      orbitalSum_unitIndicator]
    have h_iff : (δ ∈ twistedOrbit σ 1) ↔ (normMap δ = 1) := by
      rw [mem_twistedOrbit_iff, h_ker δ]
      exact ⟨IsTwistedConj.symm, IsTwistedConj.symm⟩
    by_cases h₁ : normMap δ = 1
    · have h₂ : δ ∈ twistedOrbit σ 1 := h_iff.mpr h₁
      simp only [h₁, h₂, ↓reduceIte, mul_comm]
    · have h₂ : δ ∉ twistedOrbit σ 1 := fun hc ↦ h₁ (h_iff.mp hc)
      simp only [h₁, h₂, ↓reduceIte, mul_zero]
/-- **Unscaled Unit-Element Fundamental Lemma**: when `|G^σ| = |H|` (as holds for endoscopic
fixed-point groups `H = G^σ` and for Saito–Shintani base change `G = H × H`), the unscaled
identity indicators `(unitIndicator G R, unitIndicator H R)` form a `TwistedTransferPair`. -/
def unscaledUnitElementTransferPair (σ : G ≃* G) (normMap : G → H) (hN : IsNormMap σ normMap)
    (h_ker : ∀ δ : G, normMap δ = 1 ↔ IsTwistedConj σ δ 1)
    (h_card : Fintype.card {g : G // σ g = g} = Fintype.card H) :
    TwistedTransferPair R σ normMap where
  ϕ := unitIndicator G R
  f := unitIndicator H R
  normMap_conj := hN
  orbital_eq δ := by
    rw [twistedOrbitalSum_unitIndicator, orbitalSum_unitIndicator, h_card]
    have h_iff : (δ ∈ twistedOrbit σ 1) ↔ (normMap δ = 1) := by
      rw [mem_twistedOrbit_iff, h_ker δ]
      exact ⟨IsTwistedConj.symm, IsTwistedConj.symm⟩
    by_cases h₁ : normMap δ = 1
    · have h₂ : δ ∈ twistedOrbit σ 1 := h_iff.mpr h₁
      simp only [h₁, h₂, ↓reduceIte]
    · have h₂ : δ ∉ twistedOrbit σ 1 := fun hc ↦ h₁ (h_iff.mp hc)
      simp only [h₁, h₂, ↓reduceIte]
/-- Characteristic indicator function `1_K : M → S` of a subgroup `K : Subgroup M` with explicit
decidable membership predicate. -/
def subgroupIndicator {M : Type*} [Group M] (K : Subgroup M) [DecidablePred (· ∈ K)]
    (S : Type*) [CommRing S] : M → S :=
  fun x ↦ if x ∈ K then 1 else 0
private lemma conj_mem_normal_iff {M : Type*} [Group M] (K : Subgroup M) [hK : K.Normal]
    (m y : M) : m * y * m⁻¹ ∈ K ↔ y ∈ K := by
  constructor
  · intro hm
    have h_back : m⁻¹ * (m * y * m⁻¹) * (m⁻¹)⁻¹ ∈ K := hK.conj_mem (m * y * m⁻¹) hm m⁻¹
    have h_simp : m⁻¹ * (m * y * m⁻¹) * (m⁻¹)⁻¹ = y := by group
    rwa [h_simp] at h_back
  · intro hy
    exact hK.conj_mem y hy m
/-- **Normal-Subgroup Fundamental Lemma**: if `K_G ◁ G` satisfies `g * (σ g)⁻¹ ∈ K_G` for all
`g : G` (trivial induced `σ`-action on `G ⧸ K_G`) and `K_H ◁ H` matches `K_G` via
`normMap δ ∈ K_H ↔ δ ∈ K_G`, then `|H| • 1_{K_G}` transfers to `|G| • 1_{K_H}`. -/
def normalSubgroupTransferPair (σ : G ≃* G) (normMap : G → H)
    (K_G : Subgroup G) [K_G.Normal] [DecidablePred (· ∈ K_G)]
    (K_H : Subgroup H) [K_H.Normal] [DecidablePred (· ∈ K_H)]
    (hN : IsNormMap σ normMap) (h_cob : ∀ g : G, g * (σ g)⁻¹ ∈ K_G)
    (h_pre : ∀ δ : G, normMap δ ∈ K_H ↔ δ ∈ K_G) :
    TwistedTransferPair R σ normMap where
  ϕ := (Fintype.card H : R) • subgroupIndicator K_G R
  f := (Fintype.card G : R) • subgroupIndicator K_H R
  normMap_conj := hN
  orbital_eq δ := by
    rw [twistedOrbitalSum_smul, orbitalSum_smul]
    have h_mem_G : ∀ g : G, (g * δ * (σ g)⁻¹ ∈ K_G) ↔ (δ ∈ K_G) := by
      intro g
      have h_decomp : g * δ * (σ g)⁻¹ = (g * δ * g⁻¹) * (g * (σ g)⁻¹) := by group
      rw [h_decomp, Subgroup.mul_mem_cancel_right K_G (h_cob g), conj_mem_normal_iff K_G g δ]
    have h_mem_H : ∀ h : H, (h * normMap δ * h⁻¹ ∈ K_H) ↔ (normMap δ ∈ K_H) :=
      fun h ↦ conj_mem_normal_iff K_H h (normMap δ)
    unfold twistedOrbitalSum orbitalSum subgroupIndicator
    simp only [h_mem_G, h_mem_H, ← h_pre δ]
    by_cases h_in : normMap δ ∈ K_H
    · simp only [h_in, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        mul_comm]
    · simp only [h_in, ↓reduceIte, Finset.sum_const_zero, mul_zero]
end UnitAndNormalSubgroupFundamentalLemma
end NormTransferPairs

/-! ### 4. Saito–Shintani Finite Base-Change Fundamental Lemma (`G = H × H`) -/

section SaitoShintaniBaseChange
/-- Coordinate-swap multiplicative automorphism `(x, y) ↦ (y, x)` on `H × H`, modeling quadratic
Galois conjugation on the restriction of scalars `Res_{E/F} H`. -/
def swapMulEquiv (H : Type*) [Mul H] : H × H ≃* H × H where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
/-- Evaluation of `swapMulEquiv`. -/
@[scoped simp] theorem swapMulEquiv_apply {H : Type*} [Mul H] (p : H × H) :
    swapMulEquiv H p = (p.2, p.1) := rfl
/-- Base-change norm map `N(d₁, d₂) = d₁ * d₂` from `H × H` to `H`. -/
def baseChangeNorm (H : Type*) [Mul H] (δ : H × H) : H := δ.1 * δ.2
/-- Evaluation of `baseChangeNorm`. -/
@[scoped simp] theorem baseChangeNorm_apply {H : Type*} [Mul H] (δ : H × H) :
    baseChangeNorm H δ = δ.1 * δ.2 := rfl
/-- Pure tensor product test function `(ϕ₁ ⊗ ϕ₂)(d₁, d₂) = ϕ₁ d₁ * ϕ₂ d₂` on `H × H`. -/
def tensorFun {H R : Type*} [CommRing R] (ϕ₁ ϕ₂ : H → R) (δ : H × H) : R := ϕ₁ δ.1 * ϕ₂ δ.2
/-- Evaluation of `tensorFun`. -/
@[scoped simp] theorem tensorFun_apply {H R : Type*} [CommRing R] (ϕ₁ ϕ₂ : H → R) (δ : H × H) :
    tensorFun ϕ₁ ϕ₂ δ = ϕ₁ δ.1 * ϕ₂ δ.2 := rfl
/-- `baseChangeNorm H` maps `swapMulEquiv H`-twisted conjugates to `H`-conjugates:
`baseChangeNorm H (g * δ * (swapMulEquiv H g)⁻¹) = g.1 * baseChangeNorm H δ * g.1⁻¹`. -/
theorem baseChangeNorm_twistedConj {H : Type*} [Group H] (g δ : H × H) :
    baseChangeNorm H (g * δ * (swapMulEquiv H g)⁻¹) =
      g.1 * baseChangeNorm H δ * g.1⁻¹ := by
  simp only [baseChangeNorm_apply, swapMulEquiv_apply, Prod.inv_mk, Prod.fst_mul, Prod.snd_mul]
  group
/-- `baseChangeNorm H` is a valid norm map (`IsNormMap (swapMulEquiv H) (baseChangeNorm H)`). -/
theorem isNormMap_baseChangeNorm (H : Type*) [Group H] :
    IsNormMap (swapMulEquiv H) (baseChangeNorm H) := fun g δ ↦
  ⟨g.1, baseChangeNorm_twistedConj g δ⟩
/-- Norm-one characterization for quadratic base change: `d₁ * d₂ = 1` iff `(d₁, d₂)` is
`swapMulEquiv H`-conjugate to `(1, 1)`. -/
theorem baseChangeNorm_eq_one_iff_isTwistedConj_one {H : Type*} [Group H] (δ : H × H) :
    baseChangeNorm H δ = 1 ↔ IsTwistedConj (swapMulEquiv H) δ 1 := by
  constructor
  · intro h_one
    refine ⟨(1, δ.1), ?_⟩
    ext
    · simp only [swapMulEquiv_apply, Prod.inv_mk, Prod.fst_mul, one_mul, Prod.fst_one,
        mul_inv_cancel]
    · simp only [swapMulEquiv_apply, Prod.inv_mk, Prod.snd_mul, inv_one, mul_one, Prod.snd_one]
      exact h_one
  · rintro ⟨g, h_eq⟩
    have h_norm : baseChangeNorm H (g * δ * (swapMulEquiv H g)⁻¹) = baseChangeNorm H 1 :=
      congrArg (baseChangeNorm H) h_eq
    rw [baseChangeNorm_twistedConj] at h_norm
    simp only [baseChangeNorm_apply, Prod.fst_one, Prod.snd_one, mul_one] at h_norm
    calc
      baseChangeNorm H δ = g.1⁻¹ * (g.1 * (δ.1 * δ.2) * g.1⁻¹) * g.1 := by
        rw [baseChangeNorm_apply]
        group
      _ = g.1⁻¹ * 1 * g.1 := by rw [h_norm]
      _ = 1 := by group
/-- The `swapMulEquiv H`-fixed subgroup of `H × H` is the diagonal copy of `H`, hence has
cardinality `Fintype.card H`. -/
theorem card_swapFixed_eq_card (H : Type*) [Group H] [Fintype H] [DecidableEq H] :
    Fintype.card {g : H × H // swapMulEquiv H g = g} = Fintype.card H := by
  refine Fintype.card_congr ?_
  refine
    { toFun := fun g ↦ g.1.1
      invFun := fun h ↦ ⟨(h, h), rfl⟩
      left_inv := fun g ↦ by
        ext
        · rfl
        · dsimp only
          have hg : (g.1.2, g.1.1) = (g.1.1, g.1.2) := g.2
          exact (Prod.mk.inj hg).2
      right_inv := fun _ ↦ rfl }
/-- **Saito–Shintani Base-Change Orbital Identity**: for every finite group `H`, commutative ring
`R`, test functions `ϕ₁, ϕ₂ : H → R`, and `δ = (d₁, d₂) : H × H`, the `swap`-twisted orbital
integral of `ϕ₁ ⊗ ϕ₂` at `δ` equals the untwisted orbital integral of the convolution `ϕ₁ ⋆ ϕ₂` at
`d₁ * d₂`. -/
theorem twistedOrbitalSum_swap_tensorFun {H R : Type*} [Group H] [Fintype H]
    [CommRing R] (ϕ₁ ϕ₂ : H → R) (δ : H × H) :
    twistedOrbitalSum (swapMulEquiv H) (tensorFun ϕ₁ ϕ₂) δ =
      orbitalSum (groupConv ϕ₁ ϕ₂) (baseChangeNorm H δ) := by
  unfold twistedOrbitalSum orbitalSum groupConv tensorFun baseChangeNorm
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ (fun g₁ ↦ ?_)
  let shearEquiv : H ≃ H :=
    { toFun := fun g₂ ↦ g₁ * δ.1 * g₂⁻¹, invFun := fun u ↦ u⁻¹ * g₁ * δ.1,
      left_inv := fun g₂ ↦ by group, right_inv := fun u ↦ by group }
  refine Fintype.sum_equiv shearEquiv _ _ (fun g₂ ↦ ?_)
  simp only [shearEquiv, Equiv.coe_fn_mk, swapMulEquiv_apply, Prod.inv_mk, Prod.fst_mul,
    Prod.snd_mul]
  have h_arg : g₂ * δ.2 * g₁⁻¹ = (g₁ * δ.1 * g₂⁻¹)⁻¹ * (g₁ * (δ.1 * δ.2) * g₁⁻¹) := by
    group
  rw [h_arg]
/-- **Saito–Shintani Base-Change Fundamental Lemma**: for every finite group `H` and test
functions `ϕ₁, ϕ₂ : H → R`, `(tensorFun ϕ₁ ϕ₂, groupConv ϕ₁ ϕ₂)` is a `TwistedTransferPair` for
`(H × H, swapMulEquiv H)` over `(H, baseChangeNorm H)`. -/
def saitoShintaniTransferPair {H R : Type*} [Group H] [Fintype H] [CommRing R] (ϕ₁ ϕ₂ : H → R) :
    TwistedTransferPair R (swapMulEquiv H) (baseChangeNorm H) where
  ϕ := tensorFun ϕ₁ ϕ₂
  f := groupConv ϕ₁ ϕ₂
  normMap_conj := isNormMap_baseChangeNorm H
  orbital_eq := twistedOrbitalSum_swap_tensorFun ϕ₁ ϕ₂
/-- Pure tensor decomposition of `unitIndicator (H × H) R` into `unitIndicator H R` factors. -/
theorem unitIndicator_prod_eq_tensorFun (H : Type*) [Group H] [DecidableEq H]
    (R : Type*) [CommRing R] :
    unitIndicator (H × H) R = tensorFun (unitIndicator H R) (unitIndicator H R) := by
  ext ⟨d₁, d₂⟩
  unfold unitIndicator tensorFun
  by_cases h₁ : d₁ = 1
  · subst h₁
    by_cases h₂ : d₂ = 1
    · subst h₂
      have hp : ((1, 1) : H × H) = 1 := rfl
      simp only [hp, ↓reduceIte, mul_one]
    · have hp : ((1, d₂) : H × H) ≠ 1 := fun hc ↦ h₂ (congrArg Prod.snd hc)
      simp only [hp, h₂, ↓reduceIte, mul_zero]
  · have hp : ((d₁, d₂) : H × H) ≠ 1 := fun hc ↦ h₁ (congrArg Prod.fst hc)
    simp only [hp, h₁, ↓reduceIte, zero_mul]
/-- **Saito–Shintani Unit-Element Base-Change Pair**:
`(unitIndicator (H × H) R, unitIndicator H R)` forms a `TwistedTransferPair` along
`(swapMulEquiv H, baseChangeNorm H)`. -/
def saitoShintaniUnitTransferPair (H R : Type*) [Group H] [Fintype H] [DecidableEq H]
    [CommRing R] :
    TwistedTransferPair R (swapMulEquiv H) (baseChangeNorm H) :=
  unscaledUnitElementTransferPair (swapMulEquiv H) (baseChangeNorm H)
    (isNormMap_baseChangeNorm H)
    baseChangeNorm_eq_one_iff_isTwistedConj_one
    (card_swapFixed_eq_card H)
end SaitoShintaniBaseChange

/-! ### 5. Concrete Ground Producers on `S₃`, `ZMod 3`, and `GL₂(𝔽₂)` -/

section ConcreteGroundProducers
/-- **Ground Producer 1a**: Saito–Shintani non-abelian base-change unit transfer pair on
`Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)`. -/
def perm3SaitoShintaniUnitPair : TwistedTransferPair ℤ
      (swapMulEquiv (Equiv.Perm (Fin 3)))
      (baseChangeNorm (Equiv.Perm (Fin 3))) :=
  saitoShintaniUnitTransferPair (Equiv.Perm (Fin 3)) ℤ
/-- **Ground Producer 1b**: General Saito–Shintani convolution transfer family on
`Equiv.Perm (Fin 3)`. -/
def perm3SaitoShintaniConvPair (ϕ₁ ϕ₂ : Equiv.Perm (Fin 3) → ℤ) : TwistedTransferPair ℤ
      (swapMulEquiv (Equiv.Perm (Fin 3)))
      (baseChangeNorm (Equiv.Perm (Fin 3))) :=
  saitoShintaniTransferPair ϕ₁ ϕ₂
/-- Explicit evaluation of `perm3SaitoShintaniUnitPair` at `1`, confirming non-vacuity (`= 6`).
-/
theorem perm3SaitoShintaniUnitPair_eval_one : twistedOrbitalSum
      (swapMulEquiv (Equiv.Perm (Fin 3)))
      perm3SaitoShintaniUnitPair.ϕ 1 = 6 := by
  rw [perm3SaitoShintaniUnitPair.orbital_eq 1]
  change orbitalSum (unitIndicator (Equiv.Perm (Fin 3)) ℤ) (baseChangeNorm _ 1) = 6
  rw [baseChangeNorm_apply, Prod.fst_one, Prod.snd_one, mul_one, orbitalSum_unitIndicator]
  simp only [↓reduceIte, Fintype.card_perm, Fintype.card_fin]
  decide
/-- **Ground Producer 2**: Trivial `σ = MulEquiv.refl` identity transfer pair on the non-abelian
symmetric group `Equiv.Perm (Fin 3)`. -/
def perm3ReflUnitPair : TwistedTransferPair ℤ
      (MulEquiv.refl (Equiv.Perm (Fin 3)))
      (id : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)) :=
  reflTransferPair (unitIndicator (Equiv.Perm (Fin 3)) ℤ)
/-- Explicit evaluation of `perm3ReflUnitPair` at `1` (`= 6`) and at `Equiv.swap 0 1` (`= 0`). -/
theorem perm3ReflUnitPair_eval_one_and_swap :
    twistedOrbitalSum (MulEquiv.refl (Equiv.Perm (Fin 3))) perm3ReflUnitPair.ϕ 1 = 6 ∧
      twistedOrbitalSum (MulEquiv.refl (Equiv.Perm (Fin 3))) perm3ReflUnitPair.ϕ
        (Equiv.swap 0 1) = 0 := by
  constructor
  · rw [perm3ReflUnitPair.orbital_eq 1]
    change orbitalSum (unitIndicator (Equiv.Perm (Fin 3)) ℤ) 1 = 6
    rw [orbitalSum_unitIndicator]
    simp only [↓reduceIte, Fintype.card_perm, Fintype.card_fin]
    decide
  · rw [perm3ReflUnitPair.orbital_eq (Equiv.swap 0 1)]
    change orbitalSum (unitIndicator (Equiv.Perm (Fin 3)) ℤ) (Equiv.swap 0 1) = 0
    have h_ne : (Equiv.swap (0 : Fin 3) 1) ≠ 1 := by decide
    rw [orbitalSum_unitIndicator]
    simp only [h_ne, ↓reduceIte]
/-- Inversion multiplicative automorphism `a ↦ a⁻¹` on any commutative group `A`. -/
def commGroupInvEquiv (A : Type*) [CommGroup A] : A ≃* A where
  toFun a := a⁻¹
  invFun a := a⁻¹
  left_inv a := inv_inv a
  right_inv a := inv_inv a
  map_mul' a b := by rw [mul_inv_rev, mul_comm]
/-- Evaluation of `commGroupInvEquiv`. -/
@[scoped simp] theorem commGroupInvEquiv_apply {A : Type*} [CommGroup A] (a : A) :
    commGroupInvEquiv A a = a⁻¹ := rfl
/-- Concrete inversion automorphism on the cyclic group `Multiplicative (ZMod 3)`. -/
abbrev zmod3InvEquiv : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) :=
  commGroupInvEquiv (Multiplicative (ZMod 3))
/-- On `Multiplicative (ZMod 3)`, every element `δ` is `zmod3InvEquiv`-conjugate to `1` (a
single transitive `σ`-conjugacy orbit of size `3`). -/
theorem isTwistedConj_zmod3Inv_one (δ : Multiplicative (ZMod 3)) :
    IsTwistedConj zmod3InvEquiv δ 1 := by
  refine ⟨δ, ?_⟩
  change δ * δ * (δ⁻¹)⁻¹ = 1
  rw [inv_inv]
  revert δ
  decide
/-- The `zmod3InvEquiv`-fixed subgroup of `Multiplicative (ZMod 3)` has cardinality `1`. -/
theorem card_fixed_zmod3Inv :
    Fintype.card {g : Multiplicative (ZMod 3) // zmod3InvEquiv g = g} = 1 := by decide
/-- **Ground Producer 3a**: Non-trivial outer-involution unit transfer pair on
`Multiplicative (ZMod 3)` along the trivial norm `fun _ ↦ 1`, matching `3 • 1_{1}` on the twisted
side with `1 • 1_{1}` on the untwisted side (both orbital sums equal `3` everywhere). -/
def zmod3InvUnitTransferPair : TwistedTransferPair ℤ zmod3InvEquiv
      (fun _ : Multiplicative (ZMod 3) ↦ (1 : Multiplicative (ZMod 3))) :=
  unitElementTransferPair zmod3InvEquiv (fun _ ↦ 1)
    (IsNormMap.of_orbit_const (fun _ _ ↦ rfl))
    (fun δ ↦ ⟨fun _ ↦ isTwistedConj_zmod3Inv_one δ, fun _ ↦ rfl⟩)
/-- Every `zmod3InvEquiv`-twisted orbital sum of `zmod3InvUnitTransferPair.ϕ` evaluates to `3`.
-/
theorem zmod3InvUnitTransferPair_eval (δ : Multiplicative (ZMod 3)) :
    twistedOrbitalSum zmod3InvEquiv zmod3InvUnitTransferPair.ϕ δ = 3 := by
  rw [zmod3InvUnitTransferPair.orbital_eq δ]
  change orbitalSum
    ((Fintype.card {g : Multiplicative (ZMod 3) // zmod3InvEquiv g = g} : ℤ) •
      unitIndicator (Multiplicative (ZMod 3)) ℤ) 1 = 3
  rw [card_fixed_zmod3Inv, Nat.cast_one, one_smul, orbitalSum_unitIndicator]
  simp only [↓reduceIte]
  decide
/-- Contragredient (inverse-transpose) multiplicative automorphism `g ↦ (g⁻¹)ᵀ` on
`Matrix.GeneralLinearGroup n K`, underlying twisted endoscopy of classical groups in `GL_n`. -/
def glContragredientEquiv (n K : Type*) [DecidableEq n] [Fintype n] [CommRing K] :
    Matrix.GeneralLinearGroup n K ≃* Matrix.GeneralLinearGroup n K where
  toFun g :=
    ⟨(↑g⁻¹ : Matrix n n K).transpose, (↑g : Matrix n n K).transpose,
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  invFun g :=
    ⟨(↑g⁻¹ : Matrix n n K).transpose, (↑g : Matrix n n K).transpose,
      by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]⟩
  left_inv g := by
    apply Units.ext
    exact Matrix.transpose_transpose (↑g : Matrix n n K)
  right_inv g := by
    apply Units.ext
    exact Matrix.transpose_transpose (↑g : Matrix n n K)
  map_mul' g h := by
    apply Units.ext
    change (↑(g * h)⁻¹ : Matrix n n K).transpose =
      (↑g⁻¹ : Matrix n n K).transpose * (↑h⁻¹ : Matrix n n K).transpose
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
/-- `glContragredientEquiv`-twisted conjugation on `GL_n(K)` acts as matrix congruence
`g * δ * gᵀ`. -/
theorem val_twistedConj_glContragredientEquiv {n K : Type*} [DecidableEq n] [Fintype n]
    [CommRing K] (g δ : Matrix.GeneralLinearGroup n K) :
    (↑(twistedConj (glContragredientEquiv n K) g δ) : Matrix n n K) =
      (↑g : Matrix n n K) * (↑δ : Matrix n n K) * (↑g : Matrix n n K).transpose := by
  simp only [twistedConj_apply, Units.val_mul]
  rfl
/-- **Ground Producer 3b**: Saito–Shintani non-abelian base-change unit transfer pair on
`Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)` (`GL₂(𝔽₂)` of order `6`). -/
def gl2F2SaitoShintaniUnitPair : TwistedTransferPair ℤ
      (swapMulEquiv (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)))
      (baseChangeNorm (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2))) :=
  saitoShintaniUnitTransferPair (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) ℤ
/-- **Ground Producer 3c**: Identity transfer pair on the finite general linear group
`Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)` (`GL₂(𝔽₂)`). -/
def gl2F2ReflUnitPair : TwistedTransferPair ℤ
      (MulEquiv.refl (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)))
      (id : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) →
        Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) :=
  reflTransferPair (unitIndicator (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) ℤ)
/-- Explicit evaluation confirming `|GL₂(𝔽₂)| = 6` via `gl2F2SaitoShintaniUnitPair` at `1`. -/
theorem gl2F2SaitoShintaniUnitPair_eval_one : twistedOrbitalSum
      (swapMulEquiv (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)))
      gl2F2SaitoShintaniUnitPair.ϕ 1 = 6 := by
  rw [gl2F2SaitoShintaniUnitPair.orbital_eq 1]
  change orbitalSum
    (unitIndicator (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) ℤ)
    (baseChangeNorm _ 1) = 6
  rw [baseChangeNorm_apply, Prod.fst_one, Prod.snd_one, mul_one, orbitalSum_unitIndicator]
  simp only [↓reduceIte]
  decide
/-- Explicit evaluation of the contragredient twisted trace on `GL₂(𝔽₂)`: the orthogonal fixed
subgroup `{g : GL₂(𝔽₂) // g * gᵀ = 1}` has cardinality `2`, so the identity twisted trace of
`unitIndicator` under `glContragredientEquiv` equals `2`. -/
theorem trace_gl2F2_contragredient_unitIndicator :
    (convKernelMatrix (unitIndicator (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) ℤ) *
      sigmaShiftMatrix (R := ℤ) (glContragredientEquiv (Fin 2) (ZMod 2))).trace = 2 := by
  rw [trace_convKernelMatrix_mul_sigmaShiftMatrix, twistedOrbitalSum_unitIndicator]
  simp only [self_mem_twistedOrbit, ↓reduceIte]
  decide
end ConcreteGroundProducers

/-! ### 6. Hypothesis-Sharpness Counterexamples -/

section SharpnessCounterexamples
/-- **Sharpness Counterexample 1 (Failure of Transfer Without Convolution Matching)**: in
Saito–Shintani base change on `Equiv.Perm (Fin 3)`, pairing `ϕ = 1_{1} ⊗ 1_{1}` with the constant
function `f = 1` (instead of `1_{1} ⋆ 1_{1} = 1_{1}`) violates the orbital transfer identity at
`(Equiv.swap 0 1, 1)`. -/
theorem not_orbital_eq_perm3_swap_mismatched_const :
    ¬ (∀ δ : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
        twistedOrbitalSum (swapMulEquiv (Equiv.Perm (Fin 3)))
          (tensorFun (unitIndicator (Equiv.Perm (Fin 3)) ℤ)
            (unitIndicator (Equiv.Perm (Fin 3)) ℤ)) δ =
          orbitalSum (fun _ : Equiv.Perm (Fin 3) ↦ (1 : ℤ))
            (baseChangeNorm (Equiv.Perm (Fin 3)) δ)) := by
  intro h_all
  have h_eval := h_all (Equiv.swap 0 1, 1)
  rw [twistedOrbitalSum_swap_tensorFun, groupConv_unitIndicator,
    orbitalSum_unitIndicator] at h_eval
  have h_norm_ne :
      baseChangeNorm (Equiv.Perm (Fin 3)) (Equiv.swap 0 1, 1) ≠ 1 := by
    rw [baseChangeNorm_apply, mul_one]
    decide
  simp only [h_norm_ne, ↓reduceIte] at h_eval
  rw [orbitalSum_const, mul_one, Fintype.card_perm, Fintype.card_fin] at h_eval
  have h_card : ((Nat.factorial 3 : ℕ) : ℤ) = 6 := by decide
  rw [h_card] at h_eval
  exact absurd h_eval (by decide)
/-- **Sharpness Counterexample 2 (Unscaled Constant Functions Fail Base-Change Transfer)**: for
any finite group `H` with `2 ≤ Fintype.card H` (such as `ZMod 3` or `S₃`), pairing the
constant-`1` function on `H × H` with the unscaled constant-`1` function on `H` (omitting the
convolution factor `(1 ⋆ 1) = |H| • 1`) violates orbital matching at `δ = 1`. -/
theorem not_orbital_eq_swap_const_one_of_two_le_card {H : Type*} [Group H] [Fintype H]
    (h_card : 2 ≤ Fintype.card H) :
    ¬ (∀ δ : H × H,
        twistedOrbitalSum (swapMulEquiv H) (fun _ : H × H ↦ (1 : ℤ)) δ =
          orbitalSum (fun _ : H ↦ (1 : ℤ)) (baseChangeNorm H δ)) := by
  intro h_all
  have h_one := h_all 1
  rw [twistedOrbitalSum_const, orbitalSum_const, mul_one, mul_one, Fintype.card_prod,
    Nat.cast_mul] at h_one
  have h_pos : (0 : ℤ) < (Fintype.card H : ℤ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 0 < 2) h_card
  have h_gt_one : (1 : ℤ) < (Fintype.card H : ℤ) := by
    exact_mod_cast Nat.lt_of_lt_of_le (by decide : 1 < 2) h_card
  have h_sub : ((Fintype.card H : ℤ) - 1) * (Fintype.card H : ℤ) = 0 := by
    calc
      ((Fintype.card H : ℤ) - 1) * (Fintype.card H : ℤ)
          = (Fintype.card H : ℤ) * (Fintype.card H : ℤ) - (Fintype.card H : ℤ) := by ring
      _ = (Fintype.card H : ℤ) - (Fintype.card H : ℤ) := by rw [h_one]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp h_sub with h_lhs | h_rhs
  · have h_eq_one : (Fintype.card H : ℤ) = 1 := sub_eq_zero.mp h_lhs
    exact (ne_of_gt h_gt_one) h_eq_one
  · exact (ne_of_gt h_pos) h_rhs
/-- **Sharpness Counterexample 3 (Divergence of Twisted vs. Untwisted Orbital Sums)**: on
`Multiplicative (ZMod 3)` under `zmod3InvEquiv`, the twisted orbital integral of `1_{1}` at `1`
is `1` whereas the untwisted orbital integral is `3`, witnessing `|I_1| = 1 ≠ 3 = |Z_G(1)|`. -/
theorem twistedOrbitalSum_ne_orbitalSum_zmod3Inv :
    twistedOrbitalSum zmod3InvEquiv (unitIndicator (Multiplicative (ZMod 3)) ℤ) 1 ≠
      orbitalSum (unitIndicator (Multiplicative (ZMod 3)) ℤ) 1 ∧
      Fintype.card {g : Multiplicative (ZMod 3) // g * 1 * (zmod3InvEquiv g)⁻¹ = 1} ≠
        Fintype.card {g : Multiplicative (ZMod 3) // g * 1 * g⁻¹ = 1} := by
  constructor
  · rw [twistedOrbitalSum_unitIndicator, orbitalSum_unitIndicator]
    simp only [self_mem_twistedOrbit, ↓reduceIte, card_fixed_zmod3Inv]
    decide
  · rw [card_twistedCentralizer_one_eq_card_fixed, card_fixed_zmod3Inv]
    decide
/-- **Sharpness Counterexample 4 (Non-Existence of Transfer When Norm Collapses Distinct
Orbits)**: along the constant norm `fun _ ↦ 1` on `Equiv.Perm (Fin 3)` with `σ = MulEquiv.refl`,
the identity indicator `unitIndicator (Equiv.Perm (Fin 3)) ℤ` admits NO transfer function `f` on
`Equiv.Perm (Fin 3)` because `1` and `Equiv.swap 0 1` have distinct orbital sums (`6 ≠ 0`) yet
equal norm images. -/
theorem not_exists_transfer_of_collapsed_norm_perm3 : ¬ ∃ f : Equiv.Perm (Fin 3) → ℤ,
        ∀ δ : Equiv.Perm (Fin 3),
          twistedOrbitalSum (MulEquiv.refl (Equiv.Perm (Fin 3)))
            (unitIndicator (Equiv.Perm (Fin 3)) ℤ) δ =
            orbitalSum f 1 := by
  rintro ⟨f, hf⟩
  have h₁ :
      twistedOrbitalSum (MulEquiv.refl (Equiv.Perm (Fin 3)))
        (unitIndicator (Equiv.Perm (Fin 3)) ℤ) 1 = 6 :=
    perm3ReflUnitPair_eval_one_and_swap.1
  have h₂ :
      twistedOrbitalSum (MulEquiv.refl (Equiv.Perm (Fin 3)))
        (unitIndicator (Equiv.Perm (Fin 3)) ℤ) (Equiv.swap 0 1) = 0 :=
    perm3ReflUnitPair_eval_one_and_swap.2
  have h_eq : (6 : ℤ) = 0 := by
    rw [← h₁, hf 1, ← hf (Equiv.swap 0 1), h₂]
  exact absurd h_eq (by decide)
end SharpnessCounterexamples
end KottwitzTwistedOrbital
