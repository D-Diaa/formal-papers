module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Kaehler.Basic

import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Universal Kähler Exterior Derivative, Cartan–Palais Duality, and Conormal Submodules

This module constructs the coordinate-free exterior differential calculus of Kähler `1`-forms on
an arbitrary commutative `k`-algebra `A`:

1. **Universal Kähler exterior derivative**: via `KaehlerDifferential.quotKerTotalEquiv` and
   `KaehlerDifferential.kerTotal`, we construct the unique `k`-linear exterior derivative
   `KaehlerDifferential.extDeriv k A : Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k]` sending
   `a • D k A b` to `ι(D k A a) * ι(D k A b)`, and prove exactness `d(D k A b) = 0`, the
   `A`-scalar Leibniz rule `d(a • ω) = ι(D k A a) * ι ω + a • dω`, degree-two image membership in
   `⋀[A]^2 Ω[A⁄k]`, and uniqueness among `k`-linear maps.
2. **Bivector contraction and Cartan–Palais duality**: using interior contractions
   `CliffordAlgebra.contractLeft` and `ExteriorAlgebra.algebraMapInv`, we construct the `A`-linear
   bivector pairing `KaehlerDifferential.bivectorPair v w` along two derivations
   `v w : Derivation k A A` and prove the Cartan–Palais identity relating
   `bivectorPair v w (extDeriv k A ω)` to the commutator Lie bracket `⁅v, w⁆`.
3. **Conormal submodules and degree-two differential ideal pieces**: for an `A`-submodule
   `F ≤ Derivation k A A` and `M ≤ Ω[A⁄k]`, we define `KaehlerDifferential.conormalSubmodule F` and
   `KaehlerDifferential.wedgeOneSubmodule M` and show that `bivectorPair v w` vanishes on
   `wedgeOneSubmodule (conormalSubmodule F)` whenever `v, w ∈ F`.

## Main declarations

* `KaehlerDifferential.extDeriv`: universal `k`-linear exterior derivative
  `Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k]`.
* `KaehlerDifferential.extDeriv_smul`, `KaehlerDifferential.extDeriv_mem_exteriorPower_two`,
  `KaehlerDifferential.extDeriv_unique`: Leibniz rule, degree-two image, and uniqueness of
  `extDeriv`.
* `KaehlerDifferential.bivectorPair`: `A`-linear bivector contraction along two derivations
  `v w : Derivation k A A` on `ExteriorAlgebra A Ω[A⁄k]`.
* `KaehlerDifferential.bivectorPair_extDeriv`: Cartan–Palais duality formula for `extDeriv`.
* `KaehlerDifferential.conormalSubmodule`: conormal `A`-submodule `{ω | ∀ v ∈ F, ⟨ω, v⟩ = 0}` in
  `Ω[A⁄k]`.
* `KaehlerDifferential.wedgeOneSubmodule`: degree-two submodule `M ∧ Ω[A⁄k]` in
  `ExteriorAlgebra A Ω[A⁄k]`.
* `KaehlerDifferential.bivectorPair_eq_zero_of_mem_wedgeOneSubmodule`: vanishing of bivector
  contractions along `F` on `wedgeOneSubmodule (conormalSubmodule F)`.
* `KaehlerDifferential.extDeriv_X_zero_smul_D_X_one_ne_zero`: `[Nontrivial]` non-vacuity and
  non-tautology witness for `extDeriv` on `MvPolynomial (Fin 2) k`.
-/

public section

namespace KaehlerDifferential

/-! ### Universal Kähler exterior derivative, bivector pairing, and Cartan–Palais duality -/

section ExtDeriv

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

variable (k A) in
/-- Pre-quotient `k`-linear exterior derivative `(A →₀ A) →ₗ[k] ExteriorAlgebra A Ω[A⁄k]` sending
`Finsupp.single b a` to `ι(D k A a) * ι(D k A b)`. -/
noncomputable def extDerivTotal : (A →₀ A) →ₗ[k] ExteriorAlgebra A Ω[A⁄k] :=
  Finsupp.lsum k fun b : A ↦
    (LinearMap.mulRight A (ExteriorAlgebra.ι A (D k A b))).restrictScalars k ∘ₗ
      (ExteriorAlgebra.ι A).restrictScalars k ∘ₗ (D k A).toLinearMap

variable (k A) in
/-- Definitional unfolding of `KaehlerDifferential.extDerivTotal`. -/
theorem extDerivTotal_def :
    extDerivTotal k A =
      Finsupp.lsum k fun b : A ↦
        (LinearMap.mulRight A (ExteriorAlgebra.ι A (D k A b))).restrictScalars k ∘ₗ
          (ExteriorAlgebra.ι A).restrictScalars k ∘ₗ (D k A).toLinearMap := by
  rfl

/-- Evaluation of `extDerivTotal k A` on a single generator `Finsupp.single b a`. -/
@[simp, grind =]
theorem extDerivTotal_single (b a : A) :
    extDerivTotal k A (Finsupp.single b a) =
      ExteriorAlgebra.ι A (D k A a) * ExteriorAlgebra.ι A (D k A b) := by
  simp [extDerivTotal]

/-- `extDerivTotal k A` vanishes on `kerTotal k A`. -/
theorem extDerivTotal_eq_zero_of_mem_kerTotal {f : A →₀ A} (hf : f ∈ kerTotal k A) :
    extDerivTotal k A f = 0 := by
  suffices h : ∀ s : A, extDerivTotal k A (s • f) = 0 by simpa only [one_smul] using h 1
  refine Submodule.span_induction (fun g hg s ↦ ?_) (fun s ↦ by simp)
    (fun g₁ g₂ _ _ h₁ h₂ s ↦ by rw [smul_add, map_add, h₁ s, h₂ s, add_zero])
    (fun c g _ hg s ↦ by simpa only [mul_smul] using hg (s * c)) hf
  rcases hg with (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨r, rfl⟩
  · simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub, map_add,
      extDerivTotal_single, mul_add]
    abel
  · simp only [smul_sub, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, map_sub, map_add,
      extDerivTotal_single, Derivation.leibniz, map_smul, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm]
    let u₁ := s • (ExteriorAlgebra.ι A (D k A x) * ExteriorAlgebra.ι A (D k A y))
    let u₂ := x • (ExteriorAlgebra.ι A (D k A s) * ExteriorAlgebra.ι A (D k A y))
    let u₃ := s • (ExteriorAlgebra.ι A (D k A y) * ExteriorAlgebra.ι A (D k A x))
    let u₄ := y • (ExteriorAlgebra.ι A (D k A s) * ExteriorAlgebra.ι A (D k A x))
    have hxy : u₁ + u₃ = 0 := by
      dsimp only [u₁, u₃]
      rw [← smul_add, ExteriorAlgebra.ι_add_mul_swap, smul_zero]
    change (u₁ + u₂) + (u₃ + u₄) - (u₂ + u₄) = 0
    calc
      (u₁ + u₂) + (u₃ + u₄) - (u₂ + u₄) = u₁ + u₃ := by abel
      _ = 0 := hxy
  · simp only [Finsupp.smul_single, smul_eq_mul, mul_one, extDerivTotal_single,
      Derivation.map_algebraMap, map_zero, mul_zero]

variable (k A) in
/-- Quotient descent of `extDerivTotal` across `kerTotal k A`. -/
private noncomputable def extDerivQuot :
    ((A →₀ A) ⧸ kerTotal k A) →ₗ[k] ExteriorAlgebra A Ω[A⁄k] where
  toFun q := Quotient.liftOn' q (extDerivTotal k A) fun f₁ f₂ h ↦ by
    rw [← sub_eq_zero, ← map_sub]
    exact extDerivTotal_eq_zero_of_mem_kerTotal ((Submodule.quotientRel_def (kerTotal k A)).mp h)
  map_add' q₁ q₂ := Submodule.Quotient.induction_on _ q₁ fun f₁ ↦
    Submodule.Quotient.induction_on _ q₂ fun f₂ ↦ map_add (extDerivTotal k A) f₁ f₂
  map_smul' r q := Submodule.Quotient.induction_on _ q fun f ↦ by
    change extDerivTotal k A (r • f) = r • extDerivTotal k A f
    exact map_smul (extDerivTotal k A) r f

variable (k A) in
/-- The universal `k`-linear exterior derivative `d : Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k]` on
Kähler `1`-forms of a commutative `k`-algebra `A`, characterized by
`extDeriv k A (a • D k A b) = ι(D k A a) * ι(D k A b)`. -/
noncomputable def extDeriv : Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k] :=
  extDerivQuot k A ∘ₗ (quotKerTotalEquiv k A).symm.toLinearMap.restrictScalars k

variable (k A) in
/-- Definitional unfolding of `KaehlerDifferential.extDeriv`. -/
theorem extDeriv_def (ω : Ω[A⁄k]) :
    extDeriv k A ω =
      Quotient.liftOn' ((quotKerTotalEquiv k A).symm ω) (extDerivTotal k A)
        (fun _ _ h ↦ sub_eq_zero.mp <| (map_sub (extDerivTotal k A) _ _).symm.trans <|
          extDerivTotal_eq_zero_of_mem_kerTotal
            ((Submodule.quotientRel_def (kerTotal k A)).mp h)) := by
  rfl

/-- Action of `extDeriv k A` on a rank-one generator `a • D k A b`. -/
@[simp, grind =]
theorem extDeriv_smul_D (a b : A) :
    extDeriv k A (a • D k A b) =
      ExteriorAlgebra.ι A (D k A a) * ExteriorAlgebra.ι A (D k A b) := by
  have hsymm : (quotKerTotalEquiv k A).symm (a • D k A b) =
      (kerTotal k A).mkQ (Finsupp.single b a) := by
    rw [LinearEquiv.map_smul]
    have hd : (quotKerTotalEquiv k A).symm (D k A b) =
        (kerTotal k A).mkQ (Finsupp.single b 1) :=
      congr($(quotKerTotalEquiv_symm_comp_D k A) b)
    rw [hd, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  change extDerivQuot k A ((quotKerTotalEquiv k A).symm (a • D k A b)) = _
  rw [hsymm]
  exact extDerivTotal_single b a

/-- Exact Kähler `1`-forms `D k A b` are closed under `extDeriv k A`. -/
@[simp, grind =]
theorem extDeriv_D (b : A) : extDeriv k A (D k A b) = 0 := by
  have h := extDeriv_smul_D (k := k) (A := A) 1 b
  rw [one_smul, Derivation.map_one_eq_zero, map_zero, zero_mul] at h
  exact h

/-- Leibniz rule for the universal Kähler exterior derivative under `A`-scalar multiplication:
`d(a • ω) = ι(D k A a) * ι(ω) + a • dω`. -/
theorem extDeriv_smul (a : A) (ω : Ω[A⁄k]) :
    extDeriv k A (a • ω) =
      ExteriorAlgebra.ι A (D k A a) * ExteriorAlgebra.ι A ω + a • extDeriv k A ω := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective k A ω
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, smul_add, mul_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
    abel
  | single b c =>
    simp only [Finsupp.linearCombination_single, smul_smul, extDeriv_smul_D, Derivation.leibniz,
      map_add, map_smul, add_mul, smul_mul_assoc, mul_smul_comm]
    abel

/-- Every value `extDeriv k A ω` lies in the second exterior power `⋀[A]^2 Ω[A⁄k]`. -/
theorem extDeriv_mem_exteriorPower_two (ω : Ω[A⁄k]) :
    extDeriv k A ω ∈ ⋀[A]^2 Ω[A⁄k] := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective k A ω
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact add_mem h₁ h₂
  | single b a =>
    rw [Finsupp.linearCombination_single, extDeriv_smul_D]
    exact SetLike.mul_mem_graded (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)
      (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)

/-- Uniqueness of the universal Kähler exterior derivative among `k`-linear maps
`Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k]` sending `a • D k A b` to `ι(D k A a) * ι(D k A b)`. -/
theorem extDeriv_unique (L : Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k])
    (hL : ∀ a b : A, L (a • D k A b) =
      ExteriorAlgebra.ι A (D k A a) * ExteriorAlgebra.ι A (D k A b)) :
    L = extDeriv k A := by
  refine LinearMap.ext fun ω ↦ ?_
  obtain ⟨f, rfl⟩ := linearCombination_surjective k A ω
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single b a => simp [hL]

/-- `A`-linear bivector contraction `⟨-, v ∧ w⟩ : ExteriorAlgebra A Ω[A⁄k] →ₗ[A] A` along two
derivations `v w : Derivation k A A`, defined by contracting on the left against `v` then `w` and
extracting the degree-zero scalar component via `ExteriorAlgebra.algebraMapInv`. -/
noncomputable def bivectorPair (v w : Derivation k A A) : ExteriorAlgebra A Ω[A⁄k] →ₗ[A] A :=
  ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
    CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A Ω[A⁄k])) w.liftKaehlerDifferential ∘ₗ
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A Ω[A⁄k])) v.liftKaehlerDifferential

/-- Definitional unfolding of `KaehlerDifferential.bivectorPair`. -/
theorem bivectorPair_def (v w : Derivation k A A) :
    bivectorPair v w =
      ExteriorAlgebra.algebraMapInv.toLinearMap ∘ₗ
        CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A Ω[A⁄k]))
          w.liftKaehlerDifferential ∘ₗ
          CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm A Ω[A⁄k]))
            v.liftKaehlerDifferential := by
  rfl

/-- Evaluation of `bivectorPair v w` on a decomposable `2`-form `ι ω₁ * ι ω₂`. -/
@[simp, grind =]
theorem bivectorPair_ι_mul_ι (v w : Derivation k A A) (ω₁ ω₂ : Ω[A⁄k]) :
    bivectorPair v w (ExteriorAlgebra.ι A ω₁ * ExteriorAlgebra.ι A ω₂) =
      v.liftKaehlerDifferential ω₁ * w.liftKaehlerDifferential ω₂ -
        v.liftKaehlerDifferential ω₂ * w.liftKaehlerDifferential ω₁ := by
  have ha₁ : ExteriorAlgebra.algebraMapInv
      (algebraMap A (ExteriorAlgebra A Ω[A⁄k]) (w.liftKaehlerDifferential ω₂)) =
      w.liftKaehlerDifferential ω₂ :=
    ExteriorAlgebra.algebraMap_leftInverse Ω[A⁄k] (w.liftKaehlerDifferential ω₂)
  have ha₂ : ExteriorAlgebra.algebraMapInv
      (algebraMap A (ExteriorAlgebra A Ω[A⁄k]) (v.liftKaehlerDifferential ω₂)) =
      v.liftKaehlerDifferential ω₂ :=
    ExteriorAlgebra.algebraMap_leftInverse Ω[A⁄k] (v.liftKaehlerDifferential ω₂)
  simp only [bivectorPair, LinearMap.comp_apply, CliffordAlgebra.contractLeft_ι_mul,
    CliffordAlgebra.contractLeft_ι, map_sub, map_smul, AlgHom.toLinearMap_apply,
    CliffordAlgebra.contractLeft_algebraMap, mul_zero, sub_zero, smul_eq_mul]
  rw [ha₁, ha₂]
  ring

/-- Cartan–Palais duality formula for the universal Kähler exterior derivative:
`⟨dω, v ∧ w⟩ = v(⟨ω, w⟩) - w(⟨ω, v⟩) - ⟨ω, ⁅v, w⁆⟩` for all `ω : Ω[A⁄k]` and
`v w : Derivation k A A`. -/
theorem bivectorPair_extDeriv (v w : Derivation k A A) (ω : Ω[A⁄k]) :
    bivectorPair v w (extDeriv k A ω) =
      v (w.liftKaehlerDifferential ω) - w (v.liftKaehlerDifferential ω) -
        ⁅v, w⁆.liftKaehlerDifferential ω := by
  obtain ⟨f, rfl⟩ := linearCombination_surjective k A ω
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
    ring
  | single b a =>
    simp only [Finsupp.linearCombination_single, extDeriv_smul_D, bivectorPair_ι_mul_ι,
      map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, Derivation.leibniz,
      Derivation.commutator_apply]
    ring

/-! ### Conormal submodules and degree-two differential ideal pieces -/

/-- The conormal `A`-submodule `N*_F ⊆ Ω[A⁄k]` of an `A`-submodule `F` of `Derivation k A A`,
consisting of all Kähler `1`-forms annihilated by every derivation in `F`. -/
noncomputable def conormalSubmodule (F : Submodule A (Derivation k A A)) : Submodule A Ω[A⁄k] where
  carrier := {ω : Ω[A⁄k] | ∀ ⦃v : Derivation k A A⦄, v ∈ F → v.liftKaehlerDifferential ω = 0}
  zero_mem' := fun _ _ ↦ map_zero _
  add_mem' := fun h₁ h₂ _ hv ↦ by rw [map_add, h₁ hv, h₂ hv, add_zero]
  smul_mem' := fun _ _ hω _ hv ↦ by rw [map_smul, hω hv, smul_zero]

/-- Definitional unfolding of the carrier set of `KaehlerDifferential.conormalSubmodule`. -/
theorem conormalSubmodule_def (F : Submodule A (Derivation k A A)) :
    (conormalSubmodule F : Set Ω[A⁄k]) =
      {ω : Ω[A⁄k] | ∀ ⦃v : Derivation k A A⦄, v ∈ F → v.liftKaehlerDifferential ω = 0} := by
  rfl

/-- Membership characterization for `KaehlerDifferential.conormalSubmodule`. -/
@[grind =]
theorem mem_conormalSubmodule_iff {F : Submodule A (Derivation k A A)} {ω : Ω[A⁄k]} :
    ω ∈ conormalSubmodule F ↔
      ∀ ⦃v : Derivation k A A⦄, v ∈ F → v.liftKaehlerDifferential ω = 0 := by
  rfl

/-- `conormalSubmodule` is antitone with respect to inclusion of derivation submodules. -/
theorem conormalSubmodule_anti {F₁ F₂ : Submodule A (Derivation k A A)} (h : F₁ ≤ F₂) :
    conormalSubmodule F₂ ≤ conormalSubmodule F₁ :=
  fun _ hω _ hv ↦ mem_conormalSubmodule_iff.mp hω (h hv)

/-- The conormal submodule of the zero derivation submodule `⊥` is the entire module `⊤`. -/
@[simp]
theorem conormalSubmodule_bot :
    conormalSubmodule (⊥ : Submodule A (Derivation k A A)) = ⊤ := by
  ext ω
  simp only [mem_conormalSubmodule_iff, Submodule.mem_bot, Submodule.mem_top, iff_true]
  rintro v rfl
  have hz : (0 : Derivation k A A).liftKaehlerDifferential = 0 :=
    (linearMapEquivDerivation k A).symm.map_zero
  rw [hz, LinearMap.zero_apply]

/-- The degree-two piece `M ∧ Ω[A⁄k]` of the exterior ideal generated by an `A`-submodule
`M ⊆ Ω[A⁄k]`, defined as the `A`-span of all products `ι η * ι θ` with `η ∈ M` and `θ : Ω[A⁄k]`. -/
noncomputable def wedgeOneSubmodule (M : Submodule A Ω[A⁄k]) :
    Submodule A (ExteriorAlgebra A Ω[A⁄k]) :=
  Submodule.span A
    {ξ : ExteriorAlgebra A Ω[A⁄k] |
      ∃ η ∈ M, ∃ θ : Ω[A⁄k], ξ = ExteriorAlgebra.ι A η * ExteriorAlgebra.ι A θ}

/-- Definitional unfolding of `KaehlerDifferential.wedgeOneSubmodule`. -/
theorem wedgeOneSubmodule_def (M : Submodule A Ω[A⁄k]) :
    wedgeOneSubmodule M =
      Submodule.span A
        {ξ : ExteriorAlgebra A Ω[A⁄k] |
          ∃ η ∈ M, ∃ θ : Ω[A⁄k], ξ = ExteriorAlgebra.ι A η * ExteriorAlgebra.ι A θ} := by
  rfl

/-- Membership characterization for `KaehlerDifferential.wedgeOneSubmodule`. -/
@[grind =]
theorem mem_wedgeOneSubmodule_iff {M : Submodule A Ω[A⁄k]} {ξ : ExteriorAlgebra A Ω[A⁄k]} :
    ξ ∈ wedgeOneSubmodule M ↔
      ξ ∈ Submodule.span A
        {ζ : ExteriorAlgebra A Ω[A⁄k] |
          ∃ η ∈ M, ∃ θ : Ω[A⁄k], ζ = ExteriorAlgebra.ι A η * ExteriorAlgebra.ι A θ} := by
  rfl

/-- Left wedge generator inclusion `ι η * ι θ ∈ wedgeOneSubmodule M` for `η ∈ M`. -/
theorem ι_mul_ι_mem_wedgeOneSubmodule {M : Submodule A Ω[A⁄k]} {η : Ω[A⁄k]} (hη : η ∈ M)
    (θ : Ω[A⁄k]) :
    ExteriorAlgebra.ι A η * ExteriorAlgebra.ι A θ ∈ wedgeOneSubmodule M :=
  Submodule.subset_span ⟨η, hη, θ, rfl⟩

/-- Right wedge generator inclusion `ι θ * ι η ∈ wedgeOneSubmodule M` for `η ∈ M`. -/
theorem ι_mul_ι_mem_wedgeOneSubmodule_right {M : Submodule A Ω[A⁄k]} (θ : Ω[A⁄k]) {η : Ω[A⁄k]}
    (hη : η ∈ M) :
    ExteriorAlgebra.ι A θ * ExteriorAlgebra.ι A η ∈ wedgeOneSubmodule M := by
  have hswap : ExteriorAlgebra.ι A η * ExteriorAlgebra.ι A θ +
      ExteriorAlgebra.ι A θ * ExteriorAlgebra.ι A η = 0 :=
    ExteriorAlgebra.ι_add_mul_swap η θ
  have hneg : ExteriorAlgebra.ι A θ * ExteriorAlgebra.ι A η =
      -(ExteriorAlgebra.ι A η * ExteriorAlgebra.ι A θ) := eq_neg_of_add_eq_zero_right hswap
  rw [hneg]
  exact neg_mem (ι_mul_ι_mem_wedgeOneSubmodule hη θ)

/-- Bivector contraction against any pair of derivations `v, w ∈ F` annihilates every element of
`wedgeOneSubmodule (conormalSubmodule F)`. -/
theorem bivectorPair_eq_zero_of_mem_wedgeOneSubmodule {F : Submodule A (Derivation k A A)}
    {ξ : ExteriorAlgebra A Ω[A⁄k]} (hξ : ξ ∈ wedgeOneSubmodule (conormalSubmodule F))
    {v w : Derivation k A A} (hv : v ∈ F) (hw : w ∈ F) :
    bivectorPair v w ξ = 0 := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (map_zero _)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun a x _ hx ↦ by rw [map_smul, hx, smul_zero]) hξ
  obtain ⟨η, hη, θ, rfl⟩ := hx
  rw [bivectorPair_ι_mul_ι, mem_conormalSubmodule_iff.mp hη hv,
    mem_conormalSubmodule_iff.mp hη hw, zero_mul, mul_zero, sub_zero]

end ExtDeriv

section Witness

/-- Non-vacuity and non-tautology witness for `extDeriv` over any nontrivial commutative ring `k`:
on `MvPolynomial (Fin 2) k`, the non-closed `1`-form `X 0 • D (X 1)` has nonzero exterior
derivative while the exact `1`-form `D (X 1)` has vanishing exterior derivative. -/
theorem extDeriv_X_zero_smul_D_X_one_ne_zero (k : Type*) [CommRing k] [Nontrivial k] :
    extDeriv k (MvPolynomial (Fin 2) k)
        (MvPolynomial.X (R := k) (0 : Fin 2) •
          D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 1)) ≠ 0 ∧
      extDeriv k (MvPolynomial (Fin 2) k)
        (D k (MvPolynomial (Fin 2) k) (MvPolynomial.X 1)) = 0 := by
  refine ⟨fun h ↦ ?_, extDeriv_D (MvPolynomial.X 1)⟩
  have hpair := congrArg
    (bivectorPair (MvPolynomial.pderiv (R := k) (0 : Fin 2))
      (MvPolynomial.pderiv (R := k) (1 : Fin 2))) h
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [extDeriv_smul_D, bivectorPair_ι_mul_ι, Derivation.liftKaehlerDifferential_comp_D,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h01,
    mul_one, mul_zero, sub_zero, map_zero] at hpair
  exact one_ne_zero hpair

end Witness

end KaehlerDifferential
