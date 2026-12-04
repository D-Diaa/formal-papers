/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.ClassicalGroups.BesselHomBound.SplitForm
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twisted Bessel Hom-Submodules, Linear-Algebraic Descent Reduction, and Matrix Realizations

Building on `PaperLib.RepresentationTheory.ClassicalGroups.BesselHomBound.SplitForm` (`besselForm`,
`formUnitaryGroup`, `besselRad`, `besselPsi`, `besselChi`), this module develops twisted Bessel
Hom-submodules, linear-algebraic descent reduction over a commutative ring or field `K`, and
definite and indefinite unitary matrix realizations.

## Main definitions

* `semidirectChar`, `besselHomSub`, `charTwistRep`, `besselHomEquivInvariants`, `unitaryHomSub`,
  `ambientHomSub`, `corankHomSub`, `corankEquivInv`, `BesselPair`, `pairHomSub`, `descentHom`,
  `EulerFamily`, `localFactor`, `eulerProd`, `baseProd`.
* `stdFormRep`, `contraBesselRep`, `stdTraceForm`, `indefFormTwo`, `indefFormThree`, `pairTwoOne`,
  `pairThreeTwo`, `traceStepHom`, `eulerTwoPlaces`, `eulerThreePlaces`, `sumHomEquiv`,
  `abelianDegRep`.

## Main results

* `besselHomSub_subsingleton`, `unitaryHomSub_zero_eq`, `descentHom_injective`,
  `finrank_tower_le_one`, `finrank_besselHom_le_one`, `eq_div_smul_of_le_one`,
  `existsUnique_smul_of_le_one`, `existsUnique_bessel_smul`, `localFunctional_eq_smul`,
  `eulerProd_factorization`, `eulerProd_ne_zero_iff`. (Deep analytic multiplicity-one theorems
  of Aizenbud–Gourevitch–Rallis–Schiffmann, Sun–Zhu, and Gan–Gross–Prasad are background
  motivation and are not formalized here.)
* `finrank_std_unitaryHom`, `finrank_indef_two_unitaryHom`, `finrank_indef_three_unitaryHom`,
  `besselRad_two_one_noncomm`, `besselRad_noncomm_of_two_le_r`, `pairTwoOne_rank`,
  `pairThreeTwo_rank`, `traceStepHom_injective`, `eulerTwoPlaces_fields`,
  `eulerThreePlaces_fields`, `finrank_sumHomEquiv`, `reducible_sum_finrank_two`,
  `degenerate_char_finrank_two`, `zero_base_rank_two`.

All declarations compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* D. Ginzburg, S. Rallis, D. Soudry, *The Descent Map from Automorphic Representations of GL(n) to
  Classical Groups*, World Scientific (2011), DOI `10.1142/7742`.
* P. Garrett, *Buildings and Classical Groups*, Springer (1997), DOI `10.1007/978-94-011-5340-9`.
* A. Aizenbud, D. Gourevitch, S. Rallis, G. Schiffmann, Ann. of Math. 172 (2010), 1407–1434,
  DOI `10.4007/annals.2010.172.1407`.
* B. Sun, C.-B. Zhu, Ann. of Math. 175 (2012), 23–74, DOI `10.4007/annals.2012.175.1.2`.
* W. T. Gan, B. H. Gross, D. Prasad, Astérisque 346 (2012), 1–109.
* W. T. Gan, A. Ichino, Invent. Math. 206 (2016), 705–799, DOI `10.1007/s00222-016-0662-8`.
-/

public section

namespace PaperLib.RepresentationTheory.ClassicalGroups.BesselHomBound

open scoped Matrix TensorProduct

/-! ### Section 3: Twisted Hom-Submodules and Linear-Algebraic Descent Reduction -/

/-- Canonical extension of a `G`-invariant character `ψ : N →* M` to `N ⋊[φ] G →* M`. -/
@[expose] def semidirectChar {G N : Type*} [Group G] [Group N] (φ : G →* MulAut N)
    {M : Type*} [CommMonoid M] (ψ : N →* M) (hψ : ∀ (g : G) (u : N), ψ (φ g u) = ψ u) :
    (N ⋊[φ] G) →* M where
  toFun x := ψ x.left
  map_one' := by simp
  map_mul' x y := by rw [SemidirectProduct.mul_left, map_mul, hψ]

/-- `semidirectChar` is trivial on `inr G`. -/
@[scoped simp] theorem semidirectChar_inr {G N : Type*} [Group G] [Group N] (φ : G →* MulAut N)
    {M : Type*} [CommMonoid M] (ψ : N →* M) (hψ : ∀ (g : G) (u : N), ψ (φ g u) = ψ u) (g : G) :
    semidirectChar φ ψ hψ (SemidirectProduct.inr g) = 1 := by simp [semidirectChar]

/-- On `⟨u, g⟩`, `semidirectChar` evaluates to `ψ u`. -/
theorem semidirectChar_mk {G N : Type*} [Group G] [Group N] (φ : G →* MulAut N)
    {M : Type*} [CommMonoid M] (ψ : N →* M) (hψ : ∀ (g : G) (u : N), ψ (φ g u) = ψ u)
    (u : N) (g : G) : semidirectChar φ ψ hψ ⟨u, g⟩ = ψ u := rfl

/-- Submodule of `(N ⋊[φ] G, χ)`-equivariant `K`-linear functionals on `W₁ ⊗[K] W₀`. -/
@[expose] def besselHomSub {G N : Type*} [Group G] [Group N] (φ : G →* MulAut N) {K W₁ W₀ : Type*}
    [CommRing K] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (π₁ : Representation K (N ⋊[φ] G) W₁) (π₀ : Representation K G W₀)
    (χ : (N ⋊[φ] G) →* Kˣ) : Submodule K ((W₁ ⊗[K] W₀) →ₗ[K] K) :=
  Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk {Λ | ∀ (g : G) (u : N) (w₁ : W₁) (w₀ : W₀),
      Λ (π₁ ⟨u, g⟩ w₁ ⊗ₜ[K] π₀ g w₀) = (χ ⟨u, g⟩ : K) * Λ (w₁ ⊗ₜ[K] w₀)}
      fun {_ _} h₁ h₂ g u w₁ w₀ ↦ by
        simp only [LinearMap.add_apply, h₁ g u w₁ w₀, h₂ g u w₁ w₀, mul_add])
    (fun _ _ _ _ ↦ by simp))
    fun c {_} hΛ g u w₁ w₀ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, hΛ g u w₁ w₀]; ring

/-- Membership criterion for `besselHomSub`. -/
theorem mem_besselHomSub_iff {G N : Type*} [Group G] [Group N] (φ : G →* MulAut N)
    {K W₁ W₀ : Type*} [CommRing K] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (π₁ : Representation K (N ⋊[φ] G) W₁) (π₀ : Representation K G W₀)
    (χ : (N ⋊[φ] G) →* Kˣ) (Λ : (W₁ ⊗[K] W₀) →ₗ[K] K) :
    Λ ∈ besselHomSub φ π₁ π₀ χ ↔ ∀ (g : G) (u : N) (w₁ : W₁) (w₀ : W₀),
      Λ (π₁ ⟨u, g⟩ w₁ ⊗ₜ[K] π₀ g w₀) = (χ ⟨u, g⟩ : K) * Λ (w₁ ⊗ₜ[K] w₀) := Iff.rfl

/-- One-dimensional representation of `G'` on `K` via left multiplication by `χ`. -/
@[expose] def charTwistRep {G' K : Type*} [Group G'] [CommRing K] (χ : G' →* Kˣ) :
    Representation K G' K where
  toFun g := LinearMap.mulLeft K (χ g : K)
  map_one' := LinearMap.ext fun _ ↦ by simp
  map_mul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Linear isomorphism identifying `besselHomSub` with `Representation.invariants`. -/
@[expose] noncomputable def besselHomEquivInvariants {G N : Type*} [Group G] [Group N]
    (φ : G →* MulAut N) {K W₁ W₀ : Type*} [CommRing K] [AddCommGroup W₁] [Module K W₁]
    [AddCommGroup W₀] [Module K W₀] (π₁ : Representation K (N ⋊[φ] G) W₁)
    (π₀ : Representation K G W₀) (χ : (N ⋊[φ] G) →* Kˣ) :
    besselHomSub φ π₁ π₀ χ ≃ₗ[K]
      (Representation.linHom (π₁.tprod (π₀.comp SemidirectProduct.rightHom))
        (charTwistRep χ)).invariants :=
  LinearEquiv.ofEq _ _ (by
    ext Λ; rw [Representation.mem_invariants]
    refine ⟨fun hΛ x ↦ TensorProduct.ext' fun w₁ w₀ ↦ ?_, fun hinv g u w₁ w₀ ↦ ?_⟩
    · have hx := hΛ (x⁻¹).right (x⁻¹).left w₁ w₀
      have hmk : (⟨(x⁻¹).left, (x⁻¹).right⟩ : N ⋊[φ] G) = x⁻¹ := by cases x⁻¹; rfl
      rw [hmk] at hx
      simp only [Representation.linHom_apply, LinearMap.comp_apply, Representation.tprod_apply,
        MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right, TensorProduct.map_tmul]
      change (χ x : K) * Λ (π₁ x⁻¹ w₁ ⊗ₜ[K] π₀ (x⁻¹).right w₀) = Λ (w₁ ⊗ₜ[K] w₀)
      rw [hx, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        one_mul]
    · have hx := LinearMap.congr_fun (hinv ⟨u, g⟩⁻¹) (w₁ ⊗ₜ[K] w₀)
      simp only [Representation.linHom_apply, LinearMap.comp_apply, Representation.tprod_apply,
        MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right, inv_inv,
        TensorProduct.map_tmul] at hx
      change (χ ⟨u, g⟩⁻¹ : K) * Λ (π₁ ⟨u, g⟩ w₁ ⊗ₜ[K] π₀ g w₀) = Λ (w₁ ⊗ₜ[K] w₀) at hx
      rw [← hx, ← mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        one_mul])

/-- Unitary Bessel Hom-submodule twisted by `besselChi J₀ c₀ r ψ₀`. -/
@[expose] def unitaryHomSub {E K : Type*} [CommRing E] [StarRing E] [CommRing K] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (ψ₀ : AddChar E Kˣ) {W₁ W₀ : Type*}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (π₁ : Representation K (besselRad J₀ c₀ r ⋊[besselConj J₀ c₀ r] formUnitaryGroup J₀) W₁)
    (π₀ : Representation K (formUnitaryGroup J₀) W₀) : Submodule K ((W₁ ⊗[K] W₀) →ₗ[K] K) :=
  besselHomSub (besselConj J₀ c₀ r) π₁ π₀ (besselChi J₀ c₀ r ψ₀)

/-- Ambient unitary Bessel Hom-submodule obtained by restricting along `besselEmbed J₀ c₀ r`. -/
@[expose] def ambientHomSub {E K : Type*} [CommRing E] [StarRing E] [CommRing K] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (ψ₀ : AddChar E Kˣ) {W₁ W₀ : Type*}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (ρ₁ : Representation K (formUnitaryGroup (besselForm J₀ c₀ r)) W₁)
    (π₀ : Representation K (formUnitaryGroup J₀) W₀) : Submodule K ((W₁ ⊗[K] W₀) →ₗ[K] K) :=
  unitaryHomSub J₀ c₀ r ψ₀ (ρ₁.comp (besselEmbed J₀ c₀ r)) π₀

/-- Corank-one `G`-invariant submodule of `K`-linear forms on `W₁ ⊗[K] W₀`. -/
@[expose] def corankHomSub {G K W₁ W₀ : Type*} [Group G] [CommRing K] [AddCommGroup W₁]
    [Module K W₁] [AddCommGroup W₀] [Module K W₀] (σ₁ : Representation K G W₁)
    (π₀ : Representation K G W₀) : Submodule K ((W₁ ⊗[K] W₀) →ₗ[K] K) :=
  Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk {Λ | ∀ (g : G) (w₁ : W₁) (w₀ : W₀),
      Λ (σ₁ g w₁ ⊗ₜ[K] π₀ g w₀) = Λ (w₁ ⊗ₜ[K] w₀)}
      fun {_ _} h₁ h₂ g w₁ w₀ ↦ by simp only [LinearMap.add_apply, h₁ g w₁ w₀, h₂ g w₁ w₀])
    (fun _ _ _ ↦ by simp))
    fun _ {_} hΛ g w₁ w₀ ↦ by simp only [LinearMap.smul_apply, smul_eq_mul, hΛ g w₁ w₀]

/-- Linear isomorphism identifying `corankHomSub σ₁ π₀` with `Representation.invariants`. -/
@[expose] noncomputable def corankEquivInv {G K W₁ W₀ : Type*} [Group G] [CommRing K]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (σ₁ : Representation K G W₁) (π₀ : Representation K G W₀) :
    corankHomSub σ₁ π₀ ≃ₗ[K]
      (Representation.linHom (σ₁.tprod π₀) (1 : Representation K G K)).invariants :=
  LinearEquiv.ofEq _ _ (by
    ext Λ; rw [Representation.mem_invariants]
    refine ⟨fun hΛ g ↦ TensorProduct.ext' fun w₁ w₀ ↦ hΛ g⁻¹ w₁ w₀,
      fun hinv g w₁ w₀ ↦ by simpa using LinearMap.congr_fun (hinv g⁻¹) (w₁ ⊗ₜ[K] w₀)⟩)

/-- Underlying linear-functional coercion of `corankEquivInv` acts as the identity. -/
@[scoped simp] theorem coe_corankEquivInv {G K W₁ W₀ : Type*} [Group G] [CommRing K]
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (σ₁ : Representation K G W₁) (π₀ : Representation K G W₀) (Λ : corankHomSub σ₁ π₀) :
    ((corankEquivInv σ₁ π₀ Λ :
      (Representation.linHom (σ₁.tprod π₀) (1 : Representation K G K)).invariants) :
      (W₁ ⊗[K] W₀) →ₗ[K] K) = (Λ : (W₁ ⊗[K] W₀) →ₗ[K] K) := rfl

/-- When `[Subsingleton N]` and `χ` vanishes on `inr G`, `besselHomSub` equals `corankHomSub`. -/
theorem besselHomSub_subsingleton {G N K W₁ W₀ : Type*} [Group G] [Group N] [Subsingleton N]
    (φ : G →* MulAut N) [CommRing K] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀]
    [Module K W₀] (π₁ : Representation K (N ⋊[φ] G) W₁) (π₀ : Representation K G W₀)
    (χ : (N ⋊[φ] G) →* Kˣ) (hχ : ∀ g : G, χ (SemidirectProduct.inr g) = 1) :
    besselHomSub φ π₁ π₀ χ = corankHomSub (π₁.comp SemidirectProduct.inr) π₀ := by
  ext Λ; rw [mem_besselHomSub_iff]
  refine ⟨fun hΛ g w₁ w₀ ↦ ?_, fun hΛ g u w₁ w₀ ↦ ?_⟩
  · have h1 := hΛ g 1 w₁ w₀
    change Λ (π₁ (SemidirectProduct.inr g) w₁ ⊗ₜ[K] π₀ g w₀) =
      (χ (SemidirectProduct.inr g) : K) * Λ (w₁ ⊗ₜ[K] w₀) at h1
    rwa [hχ g, Units.val_one, one_mul] at h1
  · rw [Subsingleton.elim u 1]
    change Λ (π₁ (SemidirectProduct.inr g) w₁ ⊗ₜ[K] π₀ g w₀) =
      (χ (SemidirectProduct.inr g) : K) * Λ (w₁ ⊗ₜ[K] w₀)
    rw [hχ g, Units.val_one, one_mul]; exact hΛ g w₁ w₀

/-- At Witt step `r = 0`, `unitaryHomSub` equals the corank-one invariant space `corankHomSub`. -/
theorem unitaryHomSub_zero_eq {E K : Type*} [CommRing E] [StarRing E] [CommRing K] (n : ℕ)
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (ψ₀ : AddChar E Kˣ) {W₁ W₀ : Type*}
    [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (π₁ : Representation K (besselRad J₀ c₀ 0 ⋊[besselConj J₀ c₀ 0] formUnitaryGroup J₀) W₁)
    (π₀ : Representation K (formUnitaryGroup J₀) W₀) :
    unitaryHomSub J₀ c₀ 0 ψ₀ π₁ π₀ = corankHomSub (π₁.comp SemidirectProduct.inr) π₀ := by
  have hsub : Subsingleton (besselRad J₀ c₀ 0) :=
    ⟨fun u v ↦ (besselRad_zero_eq_one J₀ c₀ u).trans (besselRad_zero_eq_one J₀ c₀ v).symm⟩
  exact besselHomSub_subsingleton (besselConj J₀ c₀ 0) π₁ π₀ (besselChi J₀ c₀ 0 ψ₀)
    (besselChi_inr J₀ c₀ 0 ψ₀)

/-- Local odd-codimension unitary Bessel representation pair at `(n, r)` over `(E, K)`. -/
structure BesselPair (E K : Type*) [CommRing E] [StarRing E] [CommRing K] (n r : ℕ)
    (W₁ W₀ : Type*) [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀] where
  /-- Core Hermitian form `J₀` on `E^n`. -/
  coreForm : Matrix (Fin n) (Fin n) E
  /-- Self-adjoint norm `c₀` of the anisotropic line. -/
  lineNorm : E
  /-- Additive character `ψ₀ : E → Kˣ` inducing the generic Bessel character. -/
  unipChar : AddChar E Kˣ
  /-- Representation `π₁` of `N_r(coreForm, lineNorm) ⋊ U(coreForm)` on `W₁`. -/
  bigRep : Representation K
    (besselRad coreForm lineNorm r ⋊[besselConj coreForm lineNorm r] formUnitaryGroup coreForm) W₁
  /-- Representation `π₀` of the core unitary group `U(coreForm)` on `W₀`. -/
  smallRep : Representation K (formUnitaryGroup coreForm) W₀

/-- Twisted Bessel Hom-submodule associated to a `BesselPair`. -/
@[expose] def pairHomSub {E K : Type*} [CommRing E] [StarRing E] [CommRing K] {n r : ℕ}
    {W₁ W₀ : Type*} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (P : BesselPair E K n r W₁ W₀) : Submodule K ((W₁ ⊗[K] W₀) →ₗ[K] K) :=
  unitaryHomSub P.coreForm P.lineNorm r P.unipChar P.bigRep P.smallRep

/-- Iterated linear-algebraic descent map `V_r →ₗ[K] V₀` along a sequence `stepHom`. -/
@[expose] def descentHom {K : Type*} [CommRing K] {V : ℕ → Type*} [∀ r, AddCommGroup (V r)]
    [∀ r, Module K (V r)] (stepHom : ∀ r : ℕ, V (r + 1) →ₗ[K] V r) : ∀ r : ℕ, V r →ₗ[K] V 0
  | 0 => LinearMap.id
  | r + 1 => (descentHom stepHom r).comp (stepHom r)

/-- At `r = 0`, `descentHom` is the identity linear map on `V 0`. -/
@[scoped simp] theorem descentHom_zero {K : Type*} [CommRing K] {V : ℕ → Type*}
    [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)] (stepHom : ∀ r : ℕ, V (r + 1) →ₗ[K] V r) :
    descentHom stepHom 0 = LinearMap.id := rfl

/-- At `r + 1`, `descentHom` factors as `stepHom r` followed by `descentHom stepHom r`. -/
@[scoped simp] theorem descentHom_succ {K : Type*} [CommRing K] {V : ℕ → Type*}
    [∀ r, AddCommGroup (V r)] [∀ r, Module K (V r)]
    (stepHom : ∀ r : ℕ, V (r + 1) →ₗ[K] V r) (r : ℕ) :
    descentHom stepHom (r + 1) = (descentHom stepHom r).comp (stepHom r) := rfl

/-- Iterated composition of injective linear maps `stepHom s` (`s < r`) is injective. -/
theorem descentHom_injective {K : Type*} [CommRing K] {V : ℕ → Type*} [∀ r, AddCommGroup (V r)]
    [∀ r, Module K (V r)] (stepHom : ∀ r : ℕ, V (r + 1) →ₗ[K] V r) (r : ℕ)
    (hStep : ∀ s : ℕ, s < r → Function.Injective (stepHom s)) :
    Function.Injective (descentHom stepHom r) := by
  induction r with
  | zero => exact Function.injective_id
  | succ r ih =>
      rw [descentHom_succ, LinearMap.coe_comp]
      exact (ih (fun s hs ↦ hStep s (Nat.lt_succ_of_lt hs))).comp (hStep r (Nat.lt_succ_self r))

/-- Linear-algebraic dimension bound `dim_K V_r ≤ 1` from an injective tower into `V₀`. -/
theorem finrank_tower_le_one {K : Type*} [Field K] {V : ℕ → Type*} [∀ r, AddCommGroup (V r)]
    [∀ r, Module K (V r)] (stepHom : ∀ r : ℕ, V (r + 1) →ₗ[K] V r) (r : ℕ) [Module.Finite K (V 0)]
    (hStep : ∀ s : ℕ, s < r → Function.Injective (stepHom s))
    (hZero : Module.finrank K (V 0) ≤ 1) :
    Module.Finite K (V r) ∧ Module.finrank K (V r) ≤ 1 :=
  ⟨Module.Finite.of_injective (descentHom stepHom r) (descentHom_injective stepHom r hStep),
    le_trans (LinearMap.finrank_le_finrank_of_injective (descentHom_injective stepHom r hStep))
      hZero⟩

/-- Linear-algebraic dimension bound for `besselHomSub` given an injective descent map. -/
theorem finrank_besselHom_le_one {G N K W₁ W₀ U₁ U₀ : Type*} [Group G] [Group N]
    (φ : G →* MulAut N) [Field K] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    [AddCommGroup U₁] [Module K U₁] [AddCommGroup U₀] [Module K U₀]
    (π₁ : Representation K (N ⋊[φ] G) W₁) (π₀ : Representation K G W₀) (χ : (N ⋊[φ] G) →* Kˣ)
    (σ₁ : Representation K G U₁) (σ₀ : Representation K G U₀)
    [Module.Finite K (corankHomSub σ₁ σ₀)]
    (desc : besselHomSub φ π₁ π₀ χ →ₗ[K] corankHomSub σ₁ σ₀)
    (hDesc : Function.Injective desc) (hCorank : Module.finrank K (corankHomSub σ₁ σ₀) ≤ 1) :
    Module.Finite K (besselHomSub φ π₁ π₀ χ) ∧ Module.finrank K (besselHomSub φ π₁ π₀ χ) ≤ 1 := by
  have hnoeth : IsNoetherian K (corankHomSub σ₁ σ₀) :=
    (IsNoetherian.iff_fg (K := K) (V := corankHomSub σ₁ σ₀)).mpr inferInstance
  exact ⟨Module.Finite.of_injective desc hDesc,
    le_trans (LinearMap.finrank_le_finrank_of_injective hDesc) hCorank⟩

private theorem submodule_finrank_one_eq_smul {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] (H : Submodule K M) [Module.Finite K H] (hRank : Module.finrank K H ≤ 1)
    {e₀ : M} (hMem₀ : e₀ ∈ H) (he₀ : e₀ ≠ 0) :
    Module.finrank K H = 1 ∧ ∀ x ∈ H, ∃ c : K, x = c • e₀ := by
  let x₀ : H := ⟨e₀, hMem₀⟩; have hx₀ : x₀ ≠ 0 := fun h ↦ he₀ (congrArg Subtype.val h)
  have hspan : Module.finrank K (K ∙ x₀) = 1 := finrank_span_singleton hx₀
  have heq : Module.finrank K H = 1 := le_antisymm hRank (hspan ▸ Submodule.finrank_le (K ∙ x₀))
  refine ⟨heq, fun x hx ↦ ?_⟩
  have htop : (K ∙ x₀) = ⊤ := Submodule.eq_top_of_finrank_eq (hspan.trans heq.symm)
  rcases Submodule.mem_span_singleton.mp (htop.symm ▸ Submodule.mem_top : (⟨x, hx⟩ : H) ∈ _) with
    ⟨c, hc⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Guarded evaluation proportionality when `dim_K H ≤ 1` and `Λ₀ v₀ ≠ 0`. -/
theorem eq_div_smul_of_le_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H : Submodule K (V →ₗ[K] K)) [Module.Finite K H] (hRank : Module.finrank K H ≤ 1)
    {Λ₀ : V →ₗ[K] K} (hMem₀ : Λ₀ ∈ H) {v₀ : V} (hEval : Λ₀ v₀ ≠ 0) :
    Module.finrank K H = 1 ∧ ∀ Λ ∈ H, Λ = (Λ v₀ / Λ₀ v₀) • Λ₀ := by
  have ⟨hrk, hex⟩ := submodule_finrank_one_eq_smul H hRank hMem₀ (fun h ↦ hEval (by simp [h]))
  refine ⟨hrk, fun Λ hΛ ↦ ?_⟩
  rcases hex Λ hΛ with ⟨c, rfl⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]; rw [mul_div_cancel_right₀ _ hEval]

/-- Unique scalar proportionality on `H` given `dim_K H ≤ 1` and `Λ₀ ≠ 0`. -/
theorem existsUnique_smul_of_le_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (H : Submodule K (V →ₗ[K] K)) [Module.Finite K H] (hRank : Module.finrank K H ≤ 1)
    {Λ₀ : V →ₗ[K] K} (hMem₀ : Λ₀ ∈ H) (hNe₀ : Λ₀ ≠ 0) {Λ : V →ₗ[K] K} (hMem : Λ ∈ H) :
    ∃! c : K, Λ = c • Λ₀ := by
  have hex : ∃ v₀ : V, Λ₀ v₀ ≠ 0 := by
    by_contra hall; refine hNe₀ (LinearMap.ext fun v ↦ ?_); by_contra hv; exact hall ⟨v, hv⟩
  rcases hex with ⟨v₀, hEval⟩
  refine ⟨Λ v₀ / Λ₀ v₀, (eq_div_smul_of_le_one H hRank hMem₀ hEval).2 Λ hMem, fun c hc ↦ ?_⟩
  have hv := LinearMap.congr_fun hc v₀; simp only [LinearMap.smul_apply, smul_eq_mul] at hv
  exact eq_div_of_mul_eq hEval hv.symm

/-- Unique scalar proportionality for twisted Bessel functionals in `besselHomSub`. -/
theorem existsUnique_bessel_smul {G N K W₁ W₀ : Type*} [Group G] [Group N] (φ : G →* MulAut N)
    [Field K] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₀] [Module K W₀]
    (π₁ : Representation K (N ⋊[φ] G) W₁) (π₀ : Representation K G W₀) (χ : (N ⋊[φ] G) →* Kˣ)
    [Module.Finite K (besselHomSub φ π₁ π₀ χ)]
    (hRank : Module.finrank K (besselHomSub φ π₁ π₀ χ) ≤ 1) {Λ₀ Λ : (W₁ ⊗[K] W₀) →ₗ[K] K}
    (hMem₀ : Λ₀ ∈ besselHomSub φ π₁ π₀ χ) (hNe₀ : Λ₀ ≠ 0)
    (hMem : Λ ∈ besselHomSub φ π₁ π₀ χ) : ∃! c : K, Λ = c • Λ₀ :=
  existsUnique_smul_of_le_one (besselHomSub φ π₁ π₀ χ) hRank hMem₀ hNe₀ hMem

/-- Family of local test vectors and normalized/comparison linear functionals over `K`. -/
structure EulerFamily (K : Type*) [CommRing K] (ι : Type*) (W : ι → Type*)
    [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)] where
  /-- Distinguished spherical or local test vector `v_v^0 ∈ W v`. -/
  sphericalVec : ∀ v : ι, W v
  /-- Normalized local functional `Λ_v^0 : W v →ₗ[K] K`. -/
  baseFunctional : ∀ v : ι, W v →ₗ[K] K
  /-- Comparison local functional `Λ_v : W v →ₗ[K] K`. -/
  localFunctional : ∀ v : ι, W v →ₗ[K] K

/-- Local proportionality eigenvalue `c_v = Λ_v(v_v^0)` evaluated on `sphericalVec`. -/
@[expose] def localFactor {K : Type*} [CommRing K] {ι : Type*} {W : ι → Type*}
    [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)] (F : EulerFamily K ι W) (v : ι) : K :=
  F.localFunctional v (F.sphericalVec v)

/-- Finite-place restricted Euler product `∏_{v ∈ S} Λ_v(w_v)`. -/
@[expose] def eulerProd {K : Type*} [CommRing K] {ι : Type*} {W : ι → Type*}
    [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)] (F : EulerFamily K ι W) (S : Finset ι)
    (w : ∀ v : ι, W v) : K :=
  ∏ v ∈ S, F.localFunctional v (w v)

/-- Finite-place restricted Euler product `∏_{v ∈ S} Λ_v^0(w_v)` of base functionals. -/
@[expose] def baseProd {K : Type*} [CommRing K] {ι : Type*} {W : ι → Type*}
    [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)] (F : EulerFamily K ι W) (S : Finset ι)
    (w : ∀ v : ι, W v) : K :=
  ∏ v ∈ S, F.baseFunctional v (w v)

/-- Under `dim_K H_v ≤ 1` and `Λ_v^0(v_v^0) = 1`, `Λ_v` scales `Λ_v^0` by `localFactor F v`. -/
theorem localFunctional_eq_smul {K : Type*} [Field K] {ι : Type*} {W : ι → Type*}
    [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)] (F : EulerFamily K ι W) (v : ι)
    (H : Submodule K (W v →ₗ[K] K)) [Module.Finite K H] (hRank : Module.finrank K H ≤ 1)
    (hBase : F.baseFunctional v ∈ H) (hLoc : F.localFunctional v ∈ H)
    (hNorm : F.baseFunctional v (F.sphericalVec v) = 1) :
    F.localFunctional v = localFactor F v • F.baseFunctional v := by
  have hdiv := (eq_div_smul_of_le_one H hRank hBase (hNorm ▸ one_ne_zero)).2
    (F.localFunctional v) hLoc
  rwa [hNorm, div_one] at hdiv

/-- Finite-place Euler factorization of product functionals across `S`. -/
theorem eulerProd_factorization {K : Type*} [CommRing K] {ι : Type*} {W : ι → Type*}
    [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)] (F : EulerFamily K ι W) (S : Finset ι)
    (c : ι → K) (hProp : ∀ v ∈ S, F.localFunctional v = c v • F.baseFunctional v)
    (hNorm : ∀ v ∈ S, F.baseFunctional v (F.sphericalVec v) = 1) (w : ∀ v : ι, W v) :
    eulerProd F S w = (∏ v ∈ S, c v) * baseProd F S w ∧
      eulerProd F S F.sphericalVec = ∏ v ∈ S, c v := by
  have hfac : ∀ u : ∀ v : ι, W v, eulerProd F S u = (∏ v ∈ S, c v) * baseProd F S u := fun u ↦ by
    dsimp [eulerProd, baseProd]; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv ↦ by rw [hProp v hv, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨hfac w, ?_⟩
  rw [hfac F.sphericalVec]; dsimp [baseProd]; rw [Finset.prod_eq_one hNorm, mul_one]

/-- Nonvanishing criterion for the factored finite-place Euler product on `sphericalVec`. -/
theorem eulerProd_ne_zero_iff {K : Type*} [CommRing K] [IsDomain K] {ι : Type*} {W : ι → Type*}
    [∀ v, AddCommGroup (W v)] [∀ v, Module K (W v)] (F : EulerFamily K ι W) (S : Finset ι)
    (c : ι → K) (hProp : ∀ v ∈ S, F.localFunctional v = c v • F.baseFunctional v)
    (hNorm : ∀ v ∈ S, F.baseFunctional v (F.sphericalVec v) = 1) :
    eulerProd F S F.sphericalVec ≠ 0 ↔ ∀ v ∈ S, c v ≠ 0 := by
  rw [(eulerProd_factorization F S c hProp hNorm F.sphericalVec).2]; exact Finset.prod_ne_zero_iff

/-! ### Section 4: Concrete Definite & Indefinite Matrix Realizations and Sharpness -/

/-- Standard `n`-dimensional defining representation of `formUnitaryGroup J₀`. -/
@[expose] def stdFormRep {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) : Representation E (formUnitaryGroup J₀) (Fin n → E) where
  toFun h := Matrix.mulVecLin h.1.val
  map_one' := LinearMap.ext fun v ↦ by
    change Matrix.mulVecLin (1 : Matrix (Fin n) (Fin n) E) v = v
    rw [Matrix.mulVecLin_one]; rfl
  map_mul' h₁ h₂ := LinearMap.ext fun v ↦ by
    change Matrix.mulVecLin (h₁.1.val * h₂.1.val) v =
      Matrix.mulVecLin h₁.1.val (Matrix.mulVecLin h₂.1.val v)
    rw [Matrix.mulVecLin_mul]; rfl

/-- Contragredient `formUnitaryGroup J₀` representation twisted by `besselChi J₀ c₀ r ψ₀`. -/
@[expose] def contraBesselRep {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (ψ₀ : AddChar E Eˣ) :
    Representation E (besselRad J₀ c₀ r ⋊[besselConj J₀ c₀ r] formUnitaryGroup J₀)
      (Fin n → E) where
  toFun g := (besselChi J₀ c₀ r ψ₀ g : E) • Matrix.mulVecLin (g.right⁻¹).1.valᵀ
  map_one' := LinearMap.ext fun v ↦ by
    change (besselChi J₀ c₀ r ψ₀ 1 : E) • Matrix.mulVecLin ((1 : Matrix (Fin n) (Fin n) E)ᵀ) v = v
    rw [map_one, Units.val_one, one_smul, Matrix.transpose_one, Matrix.mulVecLin_one]; rfl
  map_mul' g₁ g₂ := LinearMap.ext fun v ↦ funext fun i ↦ by
    have htr : ((g₁ * g₂).right⁻¹).1.valᵀ = (g₁.right⁻¹).1.valᵀ * (g₂.right⁻¹).1.valᵀ := by
      change (g₁.right * g₂.right)⁻¹.1.valᵀ = _
      rw [mul_inv_rev, Subgroup.coe_mul, Units.val_mul, Matrix.transpose_mul]
    change (besselChi J₀ c₀ r ψ₀ (g₁ * g₂) : E) * (Matrix.mulVecLin _ v i) =
      (besselChi J₀ c₀ r ψ₀ g₁ : E) * (Matrix.mulVecLin (g₁.right⁻¹).1.valᵀ
        ((besselChi J₀ c₀ r ψ₀ g₂ : E) • Matrix.mulVecLin (g₂.right⁻¹).1.valᵀ v) i)
    rw [map_mul, Units.val_mul, htr, Matrix.mulVecLin_mul, LinearMap.comp_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Bilinear coordinate trace functional `Λ_tr` on `(E^n) ⊗[E] (E^n)`. -/
@[expose] def stdTraceForm (E : Type*) [CommRing E] (n : ℕ) :
    ((Fin n → E) ⊗[E] (Fin n → E)) →ₗ[E] E :=
  TensorProduct.lift
    { toFun := fun w₁ ↦ {
        toFun := fun w₀ ↦ ∑ i : Fin n, w₁ i * w₀ i
        map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Finset.mul_sum, mul_assoc] }

private def stdBasis (E : Type*) [Zero E] [One E] (n : ℕ) (i : Fin n) : Fin n → E := Pi.single i 1

private theorem stdTraceForm_single (E : Type*) [CommRing E] (n : ℕ) (i : Fin n) :
    stdTraceForm E n (stdBasis E n i ⊗ₜ[E] stdBasis E n i) = 1 := by
  change ∑ k : Fin n, stdBasis E n i k * stdBasis E n i k = 1
  rw [Finset.sum_eq_single i]
  · simp [stdBasis]
  · exact fun k _ hki ↦ by simp [stdBasis, Pi.single_eq_of_ne hki]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ i))

private theorem stdTraceForm_mem_unitaryHomSub {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (ψ₀ : AddChar E Eˣ) :
    stdTraceForm E n ∈ unitaryHomSub J₀ c₀ r ψ₀ (contraBesselRep J₀ c₀ r ψ₀) (stdFormRep J₀) := by
  rw [unitaryHomSub, mem_besselHomSub_iff]; intro h u w₁ w₀
  change dotProduct ((besselChi J₀ c₀ r ψ₀ ⟨u, h⟩ : E) • ((h⁻¹).1.valᵀ *ᵥ w₁)) (h.1.val *ᵥ w₀) =
    (besselChi J₀ c₀ r ψ₀ ⟨u, h⟩ : E) * dotProduct w₁ w₀
  rw [smul_dotProduct, smul_eq_mul]; congr 1
  have hv : ((h.1.val *ᵥ w₀) ᵥ* (h⁻¹).1.valᵀ) = w₀ := by
    rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
      show (h⁻¹).1.val * h.1.val = 1 from by
        rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, Units.val_one],
      Matrix.one_mulVec]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, hv, dotProduct_comm]

private def signDiagUnitary {E : Type*} [CommRing E] [StarRing E] (n : ℕ)
    (d : Fin n → E) (i : Fin n) : formUnitaryGroup (Matrix.diagonal d) :=
  let D : Matrix (Fin n) (Fin n) E := Matrix.diagonal fun k : Fin n ↦ if k = i then (-1 : E) else 1
  have hDsq : D * D = 1 := by
    ext a b; rw [Matrix.diagonal_mul_diagonal]
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i <;> simp [hai]
    · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  ⟨⟨D, D, hDsq, hDsq⟩, by
    rw [mem_formUnitaryGroup]; ext a b
    have hDc : Dᴴ = D := by
      ext x y; by_cases hxy : x = y
      · subst hxy; by_cases hxi : x = i <;> simp [D, hxi]
      · simp [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hxy,
          Matrix.diagonal_apply_ne _ (Ne.symm hxy)]
    change (Dᴴ * Matrix.diagonal d * D) a b = Matrix.diagonal d a b
    rw [hDc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    by_cases hab : a = b
    · subst hab; by_cases hai : a = i <;> simp [hai]
    · simp [Matrix.diagonal_apply_ne _ hab]⟩

private theorem stdFormRep_signDiag {E : Type*} [CommRing E] [StarRing E] (n : ℕ)
    (d : Fin n → E) (i j : Fin n) :
    stdFormRep (Matrix.diagonal d) (signDiagUnitary n d i) (stdBasis E n j) =
      if j = i then -stdBasis E n j else stdBasis E n j := by
  ext a; change (Matrix.diagonal (fun k : Fin n ↦ if k = i then (-1 : E) else 1) *ᵥ
    stdBasis E n j) a = _
  rw [Matrix.mulVec_diagonal]
  by_cases hji : j = i
  · subst hji; by_cases haj : a = j <;> simp [stdBasis, haj]
  · by_cases haj : a = j <;> simp [stdBasis, hji, haj]

private def swapPermUnitary {E : Type*} [CommRing E] [StarRing E] (n : ℕ)
    (i j : Fin n) : formUnitaryGroup (1 : Matrix (Fin n) (Fin n) E) :=
  let P : Matrix (Fin n) (Fin n) E := Matrix.of fun a b ↦ if b = Equiv.swap i j a then 1 else 0
  have hPsq : P * P = 1 := by
    ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap i j a)]
    · by_cases hab : a = b
      · subst hab; simp [P]
      · simp [P, Matrix.one_apply_ne hab, Ne.symm hab]
    · intro k _ hka; simp [P, hka]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  ⟨⟨P, P, hPsq, hPsq⟩, by
    rw [mem_formUnitaryGroup, Matrix.mul_one]
    have hPc : Pᴴ = P := by
      ext a b; simp only [P, Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hab : a = Equiv.swap i j b
      · rw [ite_eq_left hab, ite_eq_left (by rw [hab, Equiv.swap_apply_self]), star_one]
      · rw [ite_eq_right hab, ite_eq_right (fun h ↦ hab (by rw [h, Equiv.swap_apply_self])),
          star_zero]
    rw [hPc, hPsq]⟩

private theorem stdFormRep_swapPerm {E : Type*} [CommRing E] [StarRing E] (n : ℕ)
    (i j : Fin n) :
    stdFormRep (1 : Matrix (Fin n) (Fin n) E) (swapPermUnitary n i j) (stdBasis E n i) =
      stdBasis E n j := by
  ext a; change ∑ b : Fin n, (swapPermUnitary n i j).1.val a b * stdBasis E n i b = stdBasis E n j a
  rw [Finset.sum_eq_single i]
  · by_cases haj : a = j
    · subst haj; simp [swapPermUnitary, stdBasis]
    · simp [swapPermUnitary, stdBasis, haj, show i ≠ Equiv.swap i j a from
        fun h ↦ haj (by have hs := congrArg (Equiv.swap i j) h; simpa using hs.symm)]
  · exact fun b _ hbi ↦ by simp [stdBasis, Pi.single_eq_of_ne hbi]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ i))

private theorem contra_signDiag {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (d : Fin n → E) (c₀ : E) (r : ℕ) (ψ₀ : AddChar E Eˣ) (i : Fin n) (w : Fin n → E) :
    contraBesselRep (Matrix.diagonal d) c₀ r ψ₀ ⟨1, signDiagUnitary n d i⟩ w =
      stdFormRep (Matrix.diagonal d) (signDiagUnitary n d i) w := by
  have hinv : (signDiagUnitary n d i)⁻¹ = signDiagUnitary n d i := Subtype.ext <| Units.ext rfl
  change (besselChi (Matrix.diagonal d) c₀ r ψ₀ ⟨1, signDiagUnitary n d i⟩ : E) •
      Matrix.mulVecLin (((signDiagUnitary n d i)⁻¹).1.valᵀ) w =
    Matrix.mulVecLin (signDiagUnitary n d i).1.val w
  rw [besselChi_mk, map_one, Units.val_one, one_smul, hinv,
    show (signDiagUnitary n d i).1.valᵀ = (signDiagUnitary n d i).1.val from
      Matrix.diagonal_transpose _]

private theorem contra_swapPerm {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (c₀ : E) (r : ℕ) (ψ₀ : AddChar E Eˣ) (i j : Fin n) (w : Fin n → E) :
    contraBesselRep (1 : Matrix (Fin n) (Fin n) E) c₀ r ψ₀ ⟨1, swapPermUnitary n i j⟩ w =
      stdFormRep (1 : Matrix (Fin n) (Fin n) E) (swapPermUnitary n i j) w := by
  have hinv : (swapPermUnitary (E := E) n i j)⁻¹ = swapPermUnitary n i j :=
    Subtype.ext <| Units.ext rfl
  change (besselChi (1 : Matrix (Fin n) (Fin n) E) c₀ r ψ₀ ⟨1, swapPermUnitary n i j⟩ : E) •
      Matrix.mulVecLin (((swapPermUnitary (E := E) n i j)⁻¹).1.valᵀ) w =
    Matrix.mulVecLin (swapPermUnitary n i j).1.val w
  rw [besselChi_mk, map_one, Units.val_one, one_smul, hinv]
  have htr : (swapPermUnitary (E := E) n i j).1.valᵀ = (swapPermUnitary n i j).1.val := by
    ext a b; simp only [Matrix.transpose_apply, swapPermUnitary, Matrix.of_apply]
    by_cases h : a = Equiv.swap i j b
    · rw [ite_eq_left h, ite_eq_left (by rw [h, Equiv.swap_apply_self])]
    · rw [ite_eq_right h, ite_eq_right (fun hba ↦ h (by rw [hba, Equiv.swap_apply_self]))]
  rw [htr]

private theorem offDiag_zero_of_signDiag {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (d : Fin n → E) (c₀ : E) (r : ℕ) (ψ₀ : AddChar E Eˣ) (h2 : (2 : E) ≠ 0)
    {Λ : ((Fin n → E) ⊗[E] (Fin n → E)) →ₗ[E] E}
    (hΛ : Λ ∈ unitaryHomSub (Matrix.diagonal d) c₀ r ψ₀
      (contraBesselRep (Matrix.diagonal d) c₀ r ψ₀) (stdFormRep (Matrix.diagonal d)))
    {i j : Fin n} (hij : i ≠ j) : Λ (stdBasis E n i ⊗ₜ[E] stdBasis E n j) = 0 := by
  have hinv := hΛ (signDiagUnitary n d i) 1 (stdBasis E n i) (stdBasis E n j)
  rw [besselChi_mk, map_one, Units.val_one, one_mul, contra_signDiag,
    stdFormRep_signDiag, stdFormRep_signDiag] at hinv
  simp only [↓reduceIte, hij.symm, TensorProduct.neg_tmul, map_neg] at hinv
  have hsum : (2 : E) * Λ (stdBasis E n i ⊗ₜ[E] stdBasis E n j) = 0 := by linear_combination -hinv
  exact (mul_eq_zero.mp hsum).resolve_left h2

private theorem finrank_submodule_eq_one_of_span {K M : Type*} [Field K] [AddCommGroup M]
    [Module K M] (H : Submodule K M) (e₀ : H) (he₀ : e₀ ≠ 0)
    (htop : ∀ x : H, ∃ c : K, x = c • e₀) : Module.finrank K H = 1 := by
  have hspan : (K ∙ e₀) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    rcases htop x with ⟨c, rfl⟩; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  calc Module.finrank K H = Module.finrank K (⊤ : Submodule K H) :=
      (LinearEquiv.finrank_eq Submodule.topEquiv).symm
    _ = Module.finrank K (K ∙ e₀) := by rw [hspan]
    _ = 1 := finrank_span_singleton (K := K) he₀

private theorem finrank_one_of_diag_eq {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (hn : 1 ≤ n) (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (ψ₀ : AddChar E Eˣ)
    (hmem : stdTraceForm E n ∈
      unitaryHomSub J₀ c₀ r ψ₀ (contraBesselRep J₀ c₀ r ψ₀) (stdFormRep J₀))
    (hoff : ∀ Λ ∈ unitaryHomSub J₀ c₀ r ψ₀ (contraBesselRep J₀ c₀ r ψ₀) (stdFormRep J₀),
      ∀ i j : Fin n, i ≠ j → Λ (stdBasis E n i ⊗ₜ[E] stdBasis E n j) = 0)
    (hdiag : ∀ Λ ∈ unitaryHomSub J₀ c₀ r ψ₀ (contraBesselRep J₀ c₀ r ψ₀) (stdFormRep J₀),
      ∀ i : Fin n, Λ (stdBasis E n i ⊗ₜ[E] stdBasis E n i) =
        Λ (stdBasis E n ⟨0, hn⟩ ⊗ₜ[E] stdBasis E n ⟨0, hn⟩)) :
    Module.finrank E (unitaryHomSub J₀ c₀ r ψ₀ (contraBesselRep J₀ c₀ r ψ₀) (stdFormRep J₀)) =
      1 := by
  let H := unitaryHomSub J₀ c₀ r ψ₀ (contraBesselRep J₀ c₀ r ψ₀) (stdFormRep J₀)
  let i₀ : Fin n := ⟨0, hn⟩; let e₀ : H := ⟨stdTraceForm E n, hmem⟩
  have he₀ : e₀ ≠ 0 := fun h0 ↦ one_ne_zero (by
    rw [← stdTraceForm_single E n i₀]
    exact LinearMap.congr_fun (congrArg Subtype.val h0) (stdBasis E n i₀ ⊗ₜ[E] stdBasis E n i₀))
  refine finrank_submodule_eq_one_of_span H e₀ he₀ fun ⟨Λ, hΛ⟩ ↦ ?_
  refine ⟨Λ (stdBasis E n i₀ ⊗ₜ[E] stdBasis E n i₀),
    Subtype.ext (TensorProduct.ext' fun w₁ w₀ ↦ ?_)⟩
  have hw₁ : w₁ = ∑ i : Fin n, w₁ i • stdBasis E n i := funext fun _ ↦ by
    simp [stdBasis, Finset.sum_apply, Pi.single_apply]
  have hw₀ : w₀ = ∑ j : Fin n, w₀ j • stdBasis E n j := funext fun _ ↦ by
    simp [stdBasis, Finset.sum_apply, Pi.single_apply]
  change Λ (w₁ ⊗ₜ[E] w₀) = Λ (stdBasis E n i₀ ⊗ₜ[E] stdBasis E n i₀) * (∑ i : Fin n, w₁ i * w₀ i)
  conv_lhs => rw [hw₁, hw₀]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, map_sum, map_smul, smul_eq_mul]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [hdiag Λ hΛ i]; ring
  · exact fun j _ hji ↦ by simp [hoff Λ hΛ j i hji]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ i))

/-- Multiplicity one for `(contraBesselRep 1 c₀ r ψ₀, stdFormRep 1)` over any field (`2 ≠ 0`). -/
theorem finrank_std_unitaryHom {E : Type*} [Field E] [StarRing E] (n r : ℕ) (hn : 1 ≤ n)
    (h2 : (2 : E) ≠ 0) (c₀ : E) (ψ₀ : AddChar E Eˣ) :
    stdTraceForm E n ∈ unitaryHomSub (1 : Matrix (Fin n) (Fin n) E) c₀ r ψ₀
        (contraBesselRep 1 c₀ r ψ₀) (stdFormRep 1) ∧
      Module.finrank E (unitaryHomSub (1 : Matrix (Fin n) (Fin n) E) c₀ r ψ₀
        (contraBesselRep 1 c₀ r ψ₀) (stdFormRep 1)) = 1 := by
  have hone : (1 : Matrix (Fin n) (Fin n) E) = Matrix.diagonal (fun _ ↦ (1 : E)) := by
    simp [Matrix.diagonal_one]
  have hmem := stdTraceForm_mem_unitaryHomSub (1 : Matrix (Fin n) (Fin n) E) c₀ r ψ₀
  refine ⟨hmem, finrank_one_of_diag_eq hn _ c₀ r ψ₀ hmem ?_ ?_⟩
  · intro Λ hΛ i j hij; rw [hone] at hΛ
    exact offDiag_zero_of_signDiag (fun _ ↦ (1 : E)) c₀ r ψ₀ h2 hΛ hij
  · intro Λ hΛ i
    have hinv := hΛ (swapPermUnitary n ⟨0, hn⟩ i) 1 (stdBasis E n ⟨0, hn⟩) (stdBasis E n ⟨0, hn⟩)
    rwa [besselChi_mk, map_one, Units.val_one, one_mul, contra_swapPerm, stdFormRep_swapPerm]
      at hinv

/-- Indefinite rank-`2` Hermitian form `diag(1, -1)` defining `U(1, 1)`. -/
@[expose] def indefFormTwo : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- Indefinite rank-`3` Hermitian form `diag(1, -1, 1)` defining `U(2, 1)`. -/
@[expose] def indefFormThree : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, 1]

private noncomputable def indefBoostTwo : formUnitaryGroup indefFormTwo :=
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![5 / 3, 4 / 3], ![4 / 3, 5 / 3]]
  let Binv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![5 / 3, -4 / 3], ![-4 / 3, 5 / 3]]
  have hBB : B * Binv = 1 ∧ Binv * B = 1 := by
    constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;> {
      dsimp [B, Binv]; simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]; norm_num }
  ⟨⟨B, Binv, hBB.1, hBB.2⟩, by
    rw [mem_formUnitaryGroup]; ext a b; fin_cases a <;> fin_cases b <;> {
      dsimp [B, indefFormTwo]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_div₀]; norm_num }⟩

private theorem indefBoostTwo_mulVec_zero :
    stdFormRep indefFormTwo indefBoostTwo (stdBasis ℂ 2 0) =
      (5 / 3 : ℂ) • stdBasis ℂ 2 0 + (4 / 3 : ℂ) • stdBasis ℂ 2 1 := by
  change indefBoostTwo.1.val *ᵥ stdBasis ℂ 2 0 = _
  ext a; fin_cases a <;> {
    simp only [indefBoostTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      stdBasis, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num }

private noncomputable def indefBoostThree : formUnitaryGroup indefFormThree :=
  let B : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![5 / 3, 4 / 3, 0], ![4 / 3, 5 / 3, 0], ![0, 0, 1]]
  let Binv : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of ![![5 / 3, -4 / 3, 0], ![-4 / 3, 5 / 3, 0], ![0, 0, 1]]
  have hBB : B * Binv = 1 ∧ Binv * B = 1 := by
    constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;> {
      dsimp [B, Binv]; simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply]; norm_num }
  ⟨⟨B, Binv, hBB.1, hBB.2⟩, by
    rw [mem_formUnitaryGroup]; ext a b; fin_cases a <;> fin_cases b <;> {
      dsimp [B, indefFormThree]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, star_div₀, star_one, star_zero]; norm_num }⟩

private theorem indefBoostThree_mulVec_zero :
    stdFormRep indefFormThree indefBoostThree (stdBasis ℂ 3 0) =
      (5 / 3 : ℂ) • stdBasis ℂ 3 0 + (4 / 3 : ℂ) • stdBasis ℂ 3 1 := by
  change indefBoostThree.1.val *ᵥ stdBasis ℂ 3 0 = _
  ext a; fin_cases a <;> {
    simp only [indefBoostThree, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      stdBasis, Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; norm_num }

private def indefSwapZeroTwo : formUnitaryGroup indefFormThree :=
  let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]
  have hPsq : P * P = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> {
      dsimp [P]; simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.one_apply]; norm_num }
  ⟨⟨P, P, hPsq, hPsq⟩, by
    rw [mem_formUnitaryGroup]; ext a b; fin_cases a <;> fin_cases b <;> {
      dsimp [P, indefFormThree]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.diagonal_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, star_one, star_zero]; norm_num }⟩

private theorem boost_diag01_eq {n : ℕ} (hn : 2 ≤ n) (J₀ : Matrix (Fin n) (Fin n) ℂ)
    (c₀ : ℂ) (r : ℕ) (ψ₀ : AddChar ℂ ℂˣ) (hboost : formUnitaryGroup J₀)
    {Λ : ((Fin n → ℂ) ⊗[ℂ] (Fin n → ℂ)) →ₗ[ℂ] ℂ}
    (hΛ : Λ ∈ unitaryHomSub J₀ c₀ r ψ₀ (contraBesselRep J₀ c₀ r ψ₀) (stdFormRep J₀))
    (hoff01 : Λ (stdBasis ℂ n ⟨0, by omega⟩ ⊗ₜ[ℂ] stdBasis ℂ n ⟨1, by omega⟩) = 0)
    (hoff10 : Λ (stdBasis ℂ n ⟨1, by omega⟩ ⊗ₜ[ℂ] stdBasis ℂ n ⟨0, by omega⟩) = 0)
    (h1 : contraBesselRep J₀ c₀ r ψ₀ ⟨1, hboost⟩ (stdBasis ℂ n ⟨0, by omega⟩) =
      (5 / 3 : ℂ) • stdBasis ℂ n ⟨0, by omega⟩ - (4 / 3 : ℂ) • stdBasis ℂ n ⟨1, by omega⟩)
    (h2 : stdFormRep J₀ hboost (stdBasis ℂ n ⟨0, by omega⟩) =
      (5 / 3 : ℂ) • stdBasis ℂ n ⟨0, by omega⟩ + (4 / 3 : ℂ) • stdBasis ℂ n ⟨1, by omega⟩) :
    Λ (stdBasis ℂ n ⟨1, by omega⟩ ⊗ₜ[ℂ] stdBasis ℂ n ⟨1, by omega⟩) =
      Λ (stdBasis ℂ n ⟨0, by omega⟩ ⊗ₜ[ℂ] stdBasis ℂ n ⟨0, by omega⟩) := by
  have hinv := hΛ hboost 1 (stdBasis ℂ n ⟨0, by omega⟩) (stdBasis ℂ n ⟨0, by omega⟩)
  rw [besselChi_mk, map_one, Units.val_one, one_mul, h1, h2] at hinv
  simp only [TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul,
    TensorProduct.tmul_smul, map_sub, map_add, map_smul, hoff01, hoff10, smul_eq_mul] at hinv
  have hdiff : (16 / 9 : ℂ) * (Λ (stdBasis ℂ n ⟨1, by omega⟩ ⊗ₜ[ℂ] stdBasis ℂ n ⟨1, by omega⟩) -
      Λ (stdBasis ℂ n ⟨0, by omega⟩ ⊗ₜ[ℂ] stdBasis ℂ n ⟨0, by omega⟩)) = 0 := by
    linear_combination -hinv
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (by norm_num))

/-- Multiplicity one for the indefinite `U(1, 1)` pair
`(contraBesselRep indefFormTwo, stdFormRep)`. -/
theorem finrank_indef_two_unitaryHom (r : ℕ) (c₀ : ℂ) (ψ₀ : AddChar ℂ ℂˣ) :
    stdTraceForm ℂ 2 ∈ unitaryHomSub indefFormTwo c₀ r ψ₀
        (contraBesselRep indefFormTwo c₀ r ψ₀) (stdFormRep indefFormTwo) ∧
      Module.finrank ℂ (unitaryHomSub indefFormTwo c₀ r ψ₀
        (contraBesselRep indefFormTwo c₀ r ψ₀) (stdFormRep indefFormTwo)) = 1 := by
  have hmem := stdTraceForm_mem_unitaryHomSub indefFormTwo c₀ r ψ₀
  refine ⟨hmem, finrank_one_of_diag_eq (by decide) indefFormTwo c₀ r ψ₀ hmem
    (fun Λ hΛ i j hij ↦ offDiag_zero_of_signDiag _ c₀ r ψ₀ two_ne_zero hΛ hij) ?_⟩
  intro Λ hΛ i; fin_cases i
  · rfl
  · refine boost_diag01_eq le_rfl indefFormTwo c₀ r ψ₀ indefBoostTwo hΛ
      (offDiag_zero_of_signDiag ![1, -1] c₀ r ψ₀ two_ne_zero hΛ (by decide : (0 : Fin 2) ≠ 1))
      (offDiag_zero_of_signDiag ![1, -1] c₀ r ψ₀ two_ne_zero hΛ (by decide : (1 : Fin 2) ≠ 0))
      ?_ indefBoostTwo_mulVec_zero
    have hinv : (indefBoostTwo⁻¹).1.val = Matrix.of ![![5 / 3, -4 / 3], ![-4 / 3, 5 / 3]] := rfl
    change (besselChi indefFormTwo c₀ r ψ₀ ⟨1, indefBoostTwo⟩ : ℂ) •
        ((indefBoostTwo⁻¹).1.valᵀ *ᵥ stdBasis ℂ 2 0) = _
    rw [besselChi_mk, map_one, Units.val_one, one_smul, hinv]
    ext a; fin_cases a <;> {
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, stdBasis, Pi.single_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num }

/-- Multiplicity one for the indefinite `U(2, 1)` pair
`(contraBesselRep indefFormThree, stdFormRep)`. -/
theorem finrank_indef_three_unitaryHom (r : ℕ) (c₀ : ℂ) (ψ₀ : AddChar ℂ ℂˣ) :
    stdTraceForm ℂ 3 ∈ unitaryHomSub indefFormThree c₀ r ψ₀
        (contraBesselRep indefFormThree c₀ r ψ₀) (stdFormRep indefFormThree) ∧
      Module.finrank ℂ (unitaryHomSub indefFormThree c₀ r ψ₀
        (contraBesselRep indefFormThree c₀ r ψ₀) (stdFormRep indefFormThree)) = 1 := by
  have hmem := stdTraceForm_mem_unitaryHomSub indefFormThree c₀ r ψ₀
  refine ⟨hmem, finrank_one_of_diag_eq (by decide) indefFormThree c₀ r ψ₀ hmem
    (fun Λ hΛ i j hij ↦ offDiag_zero_of_signDiag _ c₀ r ψ₀ two_ne_zero hΛ hij) ?_⟩
  intro Λ hΛ i; fin_cases i
  · rfl
  · refine boost_diag01_eq (by decide) indefFormThree c₀ r ψ₀ indefBoostThree hΛ
      (offDiag_zero_of_signDiag ![1, -1, 1] c₀ r ψ₀ two_ne_zero hΛ (by decide : (0 : Fin 3) ≠ 1))
      (offDiag_zero_of_signDiag ![1, -1, 1] c₀ r ψ₀ two_ne_zero hΛ (by decide : (1 : Fin 3) ≠ 0))
      ?_ indefBoostThree_mulVec_zero
    have hinv : (indefBoostThree⁻¹).1.val =
        Matrix.of ![![5 / 3, -4 / 3, 0], ![-4 / 3, 5 / 3, 0], ![0, 0, 1]] := rfl
    change (besselChi indefFormThree c₀ r ψ₀ ⟨1, indefBoostThree⟩ : ℂ) •
        ((indefBoostThree⁻¹).1.valᵀ *ᵥ stdBasis ℂ 3 0) = _
    rw [besselChi_mk, map_one, Units.val_one, one_smul, hinv]
    ext a; fin_cases a <;> {
      simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, stdBasis, Pi.single_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num }
  · have hinv := hΛ indefSwapZeroTwo 1 (stdBasis ℂ 3 0) (stdBasis ℂ 3 0)
    rw [besselChi_mk, map_one, Units.val_one, one_mul] at hinv
    have hinv_val : (indefSwapZeroTwo⁻¹).1.val =
        Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] := rfl
    have h1 : contraBesselRep indefFormThree c₀ r ψ₀ ⟨1, indefSwapZeroTwo⟩ (stdBasis ℂ 3 0) =
        stdBasis ℂ 3 2 := by
      change (besselChi indefFormThree c₀ r ψ₀ ⟨1, indefSwapZeroTwo⟩ : ℂ) •
          ((indefSwapZeroTwo⁻¹).1.valᵀ *ᵥ stdBasis ℂ 3 0) = _
      rw [besselChi_mk, map_one, Units.val_one, one_smul, hinv_val]
      ext a; fin_cases a <;> {
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, stdBasis, Pi.single_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]; norm_num }
    have h2 : stdFormRep indefFormThree indefSwapZeroTwo (stdBasis ℂ 3 0) = stdBasis ℂ 3 2 := by
      change indefSwapZeroTwo.1.val *ᵥ stdBasis ℂ 3 0 = _
      ext a; fin_cases a <;> {
        simp only [indefSwapZeroTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.of_apply, stdBasis, Pi.single_apply]; norm_num }
    rwa [h1, h2] at hinv

section LocalUnip
private theorem besselGrade_lt {n r : ℕ} {i : Fin (n + 2 * r + 1)} (hi : (i : ℕ) < r) :
    besselGrade n r i = (i : ℕ) := by
  change (if (i : ℕ) < r then (i : ℕ) else _) = (i : ℕ); exact ite_eq_left hi

private theorem besselGrade_gt {n r : ℕ} {i : Fin (n + 2 * r + 1)} (hi : r + n < (i : ℕ)) :
    besselGrade n r i = r + ((i : ℕ) - (r + n)) := by
  change (if (i : ℕ) < r then _ else if (i : ℕ) ≤ r + n then _ else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem single_mul_apply {E ι : Type*} [NonAssocSemiring E] [DecidableEq ι] [Fintype ι]
    (u v : ι) (c : E) (M : Matrix ι ι E) (x y : ι) :
    (Matrix.single u v c * M) x y = if x = u then c * M v y else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single v]
  · by_cases hxu : x = u <;> simp [hxu, Ne.symm]
  · intro k _ hkv; simp [hkv.symm]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ v))

private theorem mul_single_apply {E ι : Type*} [NonAssocSemiring E] [DecidableEq ι] [Fintype ι]
    (M : Matrix ι ι E) (u v : ι) (c : E) (x y : ι) :
    (M * Matrix.single u v c) x y = if y = v then M x u * c else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single u]
  · by_cases hyv : y = v <;> simp [hyv, Ne.symm]
  · intro k _ hku; simp [hku.symm]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ u))

private theorem besselForm_hyp_entry {E : Type*} [Zero E] [One E] {n r : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) {i i' : Fin (n + 2 * r + 1)}
    (hi : (i : ℕ) < r ∨ r + n < (i : ℕ)) (hsum : (i : ℕ) + (i' : ℕ) = n + 2 * r)
    (y : Fin (n + 2 * r + 1)) :
    besselForm J₀ c₀ r i y = (if y = i' then 1 else 0) ∧
      besselForm J₀ c₀ r y i = (if y = i' then 1 else 0) := by
  have hi_lt := i.isLt; have hy_lt := y.isLt; have hi'_lt := i'.isLt; refine ⟨?_, ?_⟩
  · change (if _ : _ then _ else if _ then _ else if _ then _ else _) = _
    rw [dite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases hy : y = i'
    · subst hy
      rw [ite_eq_left (hi.elim (fun h ↦ Or.inl ⟨h, by omega, hsum⟩)
        (fun h ↦ Or.inr ⟨h, by omega, hsum⟩)), ite_eq_left rfl]
    · rw [ite_eq_right (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact hy (Fin.ext (by omega))),
        ite_eq_right hy]
  · change (if _ : _ then _ else if _ then _ else if _ then _ else _) = _
    by_cases hyc : r ≤ (y : ℕ) ∧ (y : ℕ) < r + n
    · rw [dite_eq_left hyc, dite_eq_right (by omega), ite_eq_right (fun hy ↦ by subst hy; omega)]
    · rw [dite_eq_right hyc, ite_eq_right (by omega)]
      by_cases hy : y = i'
      · subst hy
        rw [ite_eq_left (hi.elim (fun h ↦ Or.inr ⟨by omega, h, by omega⟩)
          (fun h ↦ Or.inl ⟨by omega, h, by omega⟩)), ite_eq_left rfl]
      · rw [ite_eq_right (by rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact hy (Fin.ext (by omega))),
          ite_eq_right hy]

private theorem besselForm_aniso_entry {E : Type*} [Zero E] [One E] {n r : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) {irn : Fin (n + 2 * r + 1)}
    (hrn : (irn : ℕ) = r + n) (y : Fin (n + 2 * r + 1)) :
    besselForm J₀ c₀ r irn y = (if y = irn then c₀ else 0) ∧
      besselForm J₀ c₀ r y irn = (if y = irn then c₀ else 0) := by
  have hy_lt := y.isLt; refine ⟨?_, ?_⟩
  · change (if _ : _ then _ else if _ then _ else if _ then _ else _) = _
    rw [dite_eq_right (by omega)]
    by_cases hy : y = irn
    · subst hy; rw [ite_eq_left ⟨hrn, hrn⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h ↦ hy (Fin.ext (h.2.trans hrn.symm))), ite_eq_right (by omega),
        ite_eq_right hy]
  · change (if _ : _ then _ else if _ then _ else if _ then _ else _) = _
    by_cases hyc : r ≤ (y : ℕ) ∧ (y : ℕ) < r + n
    · rw [dite_eq_left hyc, dite_eq_right (by omega), ite_eq_right (fun hy ↦ by subst hy; omega)]
    · rw [dite_eq_right hyc]; by_cases hy : y = irn
      · subst hy; rw [ite_eq_left ⟨hrn, hrn⟩, ite_eq_left rfl]
      · rw [ite_eq_right (fun h ↦ hy (Fin.ext (h.1.trans hrn.symm))), ite_eq_right (by omega),
          ite_eq_right hy]

private theorem single_mul_besselForm_hyp {E : Type*} [NonAssocSemiring E] {n r : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (p i i' : Fin (n + 2 * r + 1))
    (hi : (i : ℕ) < r ∨ r + n < (i : ℕ)) (hsum : (i : ℕ) + (i' : ℕ) = n + 2 * r) (t : E) :
    Matrix.single p i t * besselForm J₀ c₀ r = Matrix.single p i' t := by
  ext x y; rw [single_mul_apply, Matrix.single_apply, (besselForm_hyp_entry J₀ c₀ hi hsum y).1]
  by_cases hx : p = x <;> by_cases hy : i' = y <;> simp [hx, hy, eq_comm]

private theorem besselForm_mul_single_hyp {E : Type*} [NonAssocSemiring E] {n r : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (i i' q : Fin (n + 2 * r + 1))
    (hi : (i : ℕ) < r ∨ r + n < (i : ℕ)) (hsum : (i : ℕ) + (i' : ℕ) = n + 2 * r) (t : E) :
    besselForm J₀ c₀ r * Matrix.single i q t = Matrix.single i' q t := by
  ext x y; rw [mul_single_apply, Matrix.single_apply, (besselForm_hyp_entry J₀ c₀ hi hsum x).2]
  by_cases hx : i' = x <;> by_cases hy : q = y <;> simp [hx, hy, eq_comm]

private theorem single_mul_besselForm_aniso {E : Type*} [NonAssocSemiring E] {n r : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (p irn : Fin (n + 2 * r + 1))
    (hrn : (irn : ℕ) = r + n) (t : E) :
    Matrix.single p irn t * besselForm J₀ c₀ r = Matrix.single p irn (t * c₀) := by
  ext x y; rw [single_mul_apply, Matrix.single_apply, (besselForm_aniso_entry J₀ c₀ hrn y).1]
  by_cases hx : p = x <;> by_cases hy : irn = y <;> simp [hx, hy, eq_comm]

private theorem besselForm_mul_single_aniso {E : Type*} [NonAssocSemiring E] {n r : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (irn q : Fin (n + 2 * r + 1))
    (hrn : (irn : ℕ) = r + n) (t : E) :
    besselForm J₀ c₀ r * Matrix.single irn q t = Matrix.single irn q (c₀ * t) := by
  ext x y; rw [mul_single_apply, Matrix.single_apply, (besselForm_aniso_entry J₀ c₀ hrn x).2]
  by_cases hx : irn = x <;> by_cases hy : q = y <;> simp [hx, hy, eq_comm]

private theorem one_add_preserves_form {E ι : Type*} [Ring E] [StarRing E] [Fintype ι]
    [DecidableEq ι] (J X : Matrix ι ι E) (h : Xᴴ * J * X + Xᴴ * J + J * X = 0) :
    (1 + X)ᴴ * J * (1 + X) = J := by
  calc
    (1 + X)ᴴ * J * (1 + X) = J + (Xᴴ * J * X + Xᴴ * J + J * X) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_add, Matrix.mul_one]
      abel
    _ = J := by rw [h, add_zero]

private def unipFlagOne {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (hr : 2 ≤ r) : besselRad J₀ c₀ r :=
  let i0 : Fin (n + 2 * r + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 2 * r + 1) := ⟨1, by omega⟩
  let i0' : Fin (n + 2 * r + 1) := ⟨n + 2 * r, by omega⟩
  let i1' : Fin (n + 2 * r + 1) := ⟨n + 2 * r - 1, by omega⟩
  let X : Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E :=
    Matrix.single i0 i1 1 - Matrix.single i1' i0' 1
  have hne : i1 ≠ i0 ∧ i1 ≠ i1' ∧ i0' ≠ i0 ∧ i0' ≠ i1' :=
    ⟨Fin.ne_of_val_ne (by dsimp [i1, i0]; omega), Fin.ne_of_val_ne (by dsimp [i1, i1']; omega),
      Fin.ne_of_val_ne (by dsimp [i0', i0]; omega), Fin.ne_of_val_ne (by dsimp [i0', i1']; omega)⟩
  have hsq : X * X = 0 := by
    dsimp [X]; simp only [Matrix.sub_mul, Matrix.mul_sub,
      Matrix.single_mul_single_of_ne _ _ _ _ hne.1, Matrix.single_mul_single_of_ne _ _ _ _ hne.2.1,
      Matrix.single_mul_single_of_ne _ _ _ _ hne.2.2.1,
      Matrix.single_mul_single_of_ne _ _ _ _ hne.2.2.2, sub_self]
  ⟨⟨⟨1 + X, 1 - X,
    by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hsq]; abel,
    by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, hsq]; abel⟩, by
    rw [mem_formUnitaryGroup]; refine one_add_preserves_form (besselForm J₀ c₀ r) X ?_
    have hXJ : Xᴴ * besselForm J₀ c₀ r = Matrix.single i1 i0' 1 - Matrix.single i0' i1 1 := by
      dsimp [X]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_single,
        Matrix.conjTranspose_single, star_one, Matrix.sub_mul,
        single_mul_besselForm_hyp J₀ c₀ i1 i0 i0' (Or.inl (by dsimp [i0]; omega))
          (by dsimp [i0, i0']; omega),
        single_mul_besselForm_hyp J₀ c₀ i0' i1' i1 (Or.inr (by dsimp [i1']; omega))
          (by dsimp [i1', i1]; omega)]
    have hJX : besselForm J₀ c₀ r * X = Matrix.single i0' i1 1 - Matrix.single i1 i0' 1 := by
      dsimp [X]; rw [Matrix.mul_sub,
        besselForm_mul_single_hyp J₀ c₀ i0 i0' i1 (Or.inl (by dsimp [i0]; omega))
          (by dsimp [i0, i0']; omega),
        besselForm_mul_single_hyp J₀ c₀ i1' i1 i0' (Or.inr (by dsimp [i1']; omega))
          (by dsimp [i1', i1]; omega)]
    rw [show Xᴴ * besselForm J₀ c₀ r * X = 0 from by
      rw [hXJ]; dsimp [X]; simp only [Matrix.sub_mul, Matrix.mul_sub,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.2.2.1,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.2.2.2,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.1,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.2.1, sub_self], hXJ, hJX]; abel⟩,
   (mem_besselRad_iff _ _ _ _).mpr fun p q hpq ↦ by
    change (1 + X) p q = (1 : Matrix _ _ E) p q
    have hg0 : besselGrade n r i0 = 0 := besselGrade_lt (by dsimp [i0]; omega)
    have hg1 : besselGrade n r i1 = 1 := besselGrade_lt (by dsimp [i1]; omega)
    have hg1' : besselGrade n r i1' = 2 * r - 1 := by
      rw [besselGrade_gt (by dsimp [i1']; omega)]; dsimp [i1']; omega
    have hg0' : besselGrade n r i0' = 2 * r := by
      rw [besselGrade_gt (by dsimp [i0']; omega)]; dsimp [i0']; omega
    have h0 : X p q = 0 := by
      change (Matrix.single i0 i1 (1 : E) p q - Matrix.single i1' i0' (1 : E) p q) = 0
      rw [Matrix.single_apply, Matrix.single_apply, ite_eq_right (by rintro ⟨rfl, rfl⟩; omega),
        ite_eq_right (by rintro ⟨rfl, rfl⟩; omega), sub_zero]
    rw [Matrix.add_apply, h0, add_zero]⟩

private theorem unipFlagOne_val {E : Type*} [CommRing E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (hr : 2 ≤ r) :
    (unipFlagOne J₀ c₀ r hr).1.1.val =
      1 + (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : E) -
        Matrix.single ⟨n + 2 * r - 1, by omega⟩ ⟨n + 2 * r, by omega⟩ 1) := rfl

private def unipAnchorElem {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (hc₀ : star c₀ = c₀)
    (hc₀_ne : c₀ ≠ 0) (h2 : (2 : E) ≠ 0) (k : Fin r) (t : E) : besselRad J₀ c₀ r :=
  let ik : Fin (n + 2 * r + 1) := ⟨k, by omega⟩; let irn : Fin (n + 2 * r + 1) := ⟨r + n, by omega⟩
  let ik' : Fin (n + 2 * r + 1) := ⟨n + 2 * r - k, by omega⟩
  let Y : E → Matrix (Fin (n + 2 * r + 1)) (Fin (n + 2 * r + 1)) E := fun s ↦
    Matrix.single ik irn s + Matrix.single irn ik' (-c₀⁻¹ * star s) +
      Matrix.single ik ik' (-(2 * c₀)⁻¹ * (s * star s))
  have hk := k.isLt; have h2c : 2 * c₀ ≠ 0 := mul_ne_zero h2 hc₀_ne
  have hhalf : ∀ x : E, -(2 * c₀)⁻¹ * x + -(2 * c₀)⁻¹ * x + c₀⁻¹ * x = 0 := fun x ↦ by
    rw [← add_mul, ← add_mul, show -(2 * c₀)⁻¹ + -(2 * c₀)⁻¹ + c₀⁻¹ = 0 from by
      field_simp [h2, hc₀_ne, h2c]; ring, zero_mul]
  have hne : ik ≠ irn ∧ ik ≠ ik' ∧ irn ≠ ik' :=
    ⟨Fin.ne_of_val_ne (by dsimp [ik, irn]; omega), Fin.ne_of_val_ne (by dsimp [ik, ik']; omega),
      Fin.ne_of_val_ne (by dsimp [irn, ik']; omega)⟩
  have hmul : ∀ s : E, (1 + Y s) * (1 + Y (-s)) = 1 := fun s ↦ by
    have hYmul : Y s * Y (-s) = Matrix.single ik ik' (c₀⁻¹ * (s * star s)) := by
      dsimp [Y]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.1.symm,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.2.1.symm,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.2.2.symm, add_zero, zero_add, star_neg]
      congr 1; ring
    have hYsum : Y s + Y (-s) = Matrix.single ik ik' (-(c₀⁻¹ * (s * star s))) := by
      rw [show -(c₀⁻¹ * (s * star s)) = -(2 * c₀)⁻¹ * (s * star s) +
          -(2 * c₀)⁻¹ * (-s * star (-s)) from by
        rw [star_neg, neg_mul_neg]; exact (eq_neg_of_add_eq_zero_left (hhalf _)).symm,
        Matrix.single_add]
      dsimp [Y]; ext a b
      simp only [Matrix.add_apply, Matrix.single_apply, star_neg, mul_neg, neg_mul, neg_neg]
      split_ifs <;> abel
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, ← add_assoc,
      add_assoc (1 : Matrix (Fin (n + 2 * r + 1)) _ E) (Y (-s)) (Y s), add_comm (Y (-s)) (Y s),
      hYsum, hYmul, add_assoc (1 : Matrix (Fin (n + 2 * r + 1)) _ E), ← Matrix.single_add,
      neg_add_cancel, Matrix.single_zero, add_zero]
  ⟨⟨⟨1 + Y t, 1 + Y (-t), hmul t, by simpa [neg_neg] using hmul (-t)⟩, by
    rw [mem_formUnitaryGroup]; refine one_add_preserves_form (besselForm J₀ c₀ r) (Y t) ?_
    have hYJ : (Y t)ᴴ * besselForm J₀ c₀ r = Matrix.single irn ik' (star t) +
        Matrix.single ik' irn (-t) + Matrix.single ik' ik' (-(2 * c₀)⁻¹ * (t * star t)) := by
      rw [show (Y t)ᴴ = Matrix.single irn ik (star t) + Matrix.single ik' irn (-c₀⁻¹ * t) +
          Matrix.single ik' ik (-(2 * c₀)⁻¹ * (t * star t)) from by
        dsimp [Y]; simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_single, star_mul,
          star_neg, star_inv₀, star_star, hc₀, show star (2 : E) = 2 by simp, mul_comm c₀ 2]
        rw [mul_comm t (-c₀⁻¹), mul_comm (t * star t) (-(2 * c₀)⁻¹)],
        Matrix.add_mul, Matrix.add_mul,
        single_mul_besselForm_hyp J₀ c₀ ik' ik ik' (Or.inl hk) (by dsimp [ik, ik']; omega),
        single_mul_besselForm_hyp J₀ c₀ irn ik ik' (Or.inl hk) (by dsimp [ik, ik']; omega),
        single_mul_besselForm_aniso J₀ c₀ ik' irn rfl,
        show (-c₀⁻¹ * t) * c₀ = -t from by field_simp [hc₀_ne]]
    have hJY : besselForm J₀ c₀ r * Y t = Matrix.single ik' irn t +
        Matrix.single irn ik' (-star t) + Matrix.single ik' ik' (-(2 * c₀)⁻¹ * (t * star t)) := by
      dsimp [Y]; rw [Matrix.mul_add, Matrix.mul_add,
        besselForm_mul_single_hyp J₀ c₀ ik ik' irn (Or.inl hk) (by dsimp [ik, ik']; omega),
        besselForm_mul_single_aniso J₀ c₀ irn ik' rfl,
        besselForm_mul_single_hyp J₀ c₀ ik ik' ik' (Or.inl hk) (by dsimp [ik, ik']; omega),
        show c₀ * (-c₀⁻¹ * star t) = -star t from by field_simp [hc₀_ne]]
    rw [show (Y t)ᴴ * besselForm J₀ c₀ r * Y t = Matrix.single ik' ik' (c₀⁻¹ * (t * star t)) from by
      rw [hYJ]; dsimp [Y]; simp only [Matrix.add_mul, Matrix.mul_add, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.2.1.symm,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.2.2.symm,
        Matrix.single_mul_single_of_ne _ _ _ _ hne.1.symm, add_zero, zero_add]
      congr 1; ring, hYJ, hJY, eq_neg_of_add_eq_zero_right (hhalf (t * star t))]
    ext a b
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.single_apply]; split_ifs <;> abel⟩,
   (mem_besselRad_iff _ _ _ _).mpr fun p q hpq ↦ by
    change (1 + Y t) p q = (1 : Matrix _ _ E) p q
    have hg_k : besselGrade n r ik = (k : ℕ) := besselGrade_lt hk
    have hg_rn : besselGrade n r irn = r := by
      change (if (r + n : ℕ) < r then _ else if r + n ≤ r + n then r else _) = r
      rw [ite_eq_right (by omega), ite_eq_left le_rfl]
    have hg_k' : besselGrade n r ik' = 2 * r - (k : ℕ) := by
      rw [besselGrade_gt (by dsimp [ik']; omega)]; dsimp [ik']; omega
    have h0 : Y t p q = 0 := by
      change (Matrix.single ik irn t p q + Matrix.single irn ik' (-c₀⁻¹ * star t) p q +
        Matrix.single ik ik' (-(2 * c₀)⁻¹ * (t * star t)) p q) = 0
      rw [Matrix.single_apply, Matrix.single_apply, Matrix.single_apply,
        ite_eq_right (by rintro ⟨rfl, rfl⟩; omega),
        ite_eq_right (by rintro ⟨rfl, rfl⟩; omega),
        ite_eq_right (by rintro ⟨rfl, rfl⟩; omega), add_zero, add_zero]
    rw [Matrix.add_apply, h0, add_zero]⟩

private theorem unipAnchorElem_val {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (hc₀ : star c₀ = c₀)
    (hc₀_ne : c₀ ≠ 0) (h2 : (2 : E) ≠ 0) (k : Fin r) (t : E) :
    (unipAnchorElem J₀ c₀ r hc₀ hc₀_ne h2 k t).1.1.val = 1 +
      (Matrix.single ⟨k, by omega⟩ ⟨r + n, by omega⟩ t +
        Matrix.single ⟨r + n, by omega⟩ ⟨n + 2 * r - k, by omega⟩ (-c₀⁻¹ * star t) +
        Matrix.single ⟨k, by omega⟩ ⟨n + 2 * r - k, by omega⟩
          (-(2 * c₀)⁻¹ * (t * star t))) := rfl
end LocalUnip

/-- Heisenberg non-commutativity of `besselRad indefFormTwo 1 1` inside `U(3, 2)`. -/
theorem besselRad_two_one_noncomm :
    ∃ u₁ u₂ : besselRad indefFormTwo 1 1, u₁ * u₂ ≠ u₂ * u₁ := by
  let u₁ := unipAnchorElem indefFormTwo 1 1 (by simp) one_ne_zero two_ne_zero ⟨0, by decide⟩ 1
  let u₂ :=
    unipAnchorElem indefFormTwo 1 1 (by simp) one_ne_zero two_ne_zero ⟨0, by decide⟩ Complex.I
  refine ⟨u₁, u₂, fun heq ↦ ?_⟩
  have hmat : (u₁ * u₂).1.1.val 0 4 = (u₂ * u₁).1.1.val 0 4 := by rw [heq]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
    Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_five, Fin.sum_univ_five] at hmat
  rw [show u₁.1.1.val = _ from unipAnchorElem_val _ _ _ _ _ _ _ _,
    show u₂.1.1.val = _ from unipAnchorElem_val _ _ _ _ _ _ _ _] at hmat
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.reduceEq,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, inv_one, star_one, Complex.star_def,
    Complex.conj_I] at hmat
  have him := congrArg Complex.im hmat; norm_num at him

/-- Non-commutativity of `besselRad J₀ c₀ r` over any field (`2 ≠ 0`, `c₀* = c₀ ≠ 0`) when
`2 ≤ r`. -/
theorem besselRad_noncomm_of_two_le_r {E : Type*} [Field E] [StarRing E] {n : ℕ}
    (J₀ : Matrix (Fin n) (Fin n) E) (c₀ : E) (r : ℕ) (hr : 2 ≤ r)
    (hc₀ : star c₀ = c₀) (hc₀_ne : c₀ ≠ 0) (h2 : (2 : E) ≠ 0) :
    ∃ u₁ u₂ : besselRad J₀ c₀ r, u₁ * u₂ ≠ u₂ * u₁ := by
  let u₁ := unipFlagOne J₀ c₀ r hr
  let u₂ := unipAnchorElem J₀ c₀ r hc₀ hc₀_ne h2 ⟨1, by omega⟩ 1
  refine ⟨u₁, u₂, fun heq ↦ ?_⟩
  let i0 : Fin (n + 2 * r + 1) := ⟨0, by omega⟩; let i1 : Fin (n + 2 * r + 1) := ⟨1, by omega⟩
  let irn : Fin (n + 2 * r + 1) := ⟨r + n, by omega⟩
  have hmat : (u₁ * u₂).1.1.val i0 irn = (u₂ * u₁).1.1.val i0 irn := by rw [heq]
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
    Units.val_mul, Units.val_mul, Matrix.mul_apply, Matrix.mul_apply] at hmat
  have hu1_row : ∀ x : Fin (n + 2 * r + 1), u₁.1.1.val i0 x =
      (if x = i0 then 1 else 0) + (if x = i1 then 1 else 0) := fun x ↦ by
    rw [show u₁.1.1.val = _ from unipFlagOne_val J₀ c₀ r hr]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply,
      Fin.ext_iff, i0, i1]
    by_cases h0 : (x : ℕ) = 0 <;> by_cases h1 : (x : ℕ) = 1 <;>
      simp [h0, h1, eq_comm, show (0 : ℕ) ≠ n + 2 * r - 1 by omega]
  have hu2_col : ∀ x : Fin (n + 2 * r + 1), u₂.1.1.val x irn =
      if x = i1 then 1 else if x = irn then 1 else 0 := fun x ↦ by
    rw [show u₂.1.1.val = _ from unipAnchorElem_val J₀ c₀ r hc₀ hc₀_ne h2 ⟨1, by omega⟩ 1]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.ext_iff, i1, irn]
    by_cases h1 : (x : ℕ) = 1 <;> by_cases hrn : (x : ℕ) = r + n <;>
      simp [h1, hrn, eq_comm, show r + n ≠ 1 by omega, show r + n ≠ n + 2 * r - 1 by omega]
  have hu2_row : ∀ x : Fin (n + 2 * r + 1), u₂.1.1.val i0 x =
      if x = i0 then 1 else 0 := fun x ↦ by
    rw [show u₂.1.1.val = _ from unipAnchorElem_val J₀ c₀ r hc₀ hc₀_ne h2 ⟨1, by omega⟩ 1]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.ext_iff, i0]
    by_cases hx0 : (x : ℕ) = 0
    · simp [hx0, eq_comm, show (0 : ℕ) ≠ n + 2 * r - 1 by omega]
    · simp [hx0, eq_comm, show (0 : ℕ) ≠ 1 by omega, show r ≠ 0 by omega]
  have hlhs : (∑ x : Fin (n + 2 * r + 1), u₁.1.1.val i0 x * u₂.1.1.val x irn) = 1 := by
    rw [Finset.sum_eq_single i1]
    · rw [hu1_row i1, hu2_col i1]
      simp [show i1 ≠ i0 from Fin.ne_of_val_ne (by dsimp [i1, i0]; omega)]
    · intro x _ hx1; rw [hu1_row x, hu2_col x]
      by_cases hx0 : x = i0
      · subst hx0; simp [show i0 ≠ i1 from Fin.ne_of_val_ne (by dsimp [i0, i1]; omega),
          show i0 ≠ irn from Fin.ne_of_val_ne (by dsimp [i0, irn]; omega)]
      · simp [hx0, hx1]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  have hrhs : (∑ x : Fin (n + 2 * r + 1), u₂.1.1.val i0 x * u₁.1.1.val x irn) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_; rw [hu2_row x]
    by_cases hx0 : x = i0
    · subst hx0; rw [ite_eq_left rfl, one_mul, hu1_row irn,
        ite_eq_right (Fin.ne_of_val_ne (by dsimp [irn, i0]; omega)),
        ite_eq_right (Fin.ne_of_val_ne (by dsimp [irn, i1]; omega)), add_zero]
    · rw [ite_eq_right hx0, zero_mul]
  exact one_ne_zero (hlhs.symm.trans (hmat.trans hrhs))

/-- Concrete indefinite `U(1, 1) ⊂ U(3, 2)` Bessel pair at `(n, r) = (2, 1)` with `α = 2π/3`. -/
@[expose] noncomputable def pairTwoOne : BesselPair ℂ ℂ 2 1 (Fin 2 → ℂ) (Fin 2 → ℂ) where
  coreForm := indefFormTwo
  lineNorm := 1
  unipChar := Circle.toUnits.compAddChar (complexBesselAddChar (2 * Real.pi / 3))
  bigRep := contraBesselRep indefFormTwo 1 1
    (Circle.toUnits.compAddChar (complexBesselAddChar (2 * Real.pi / 3)))
  smallRep := stdFormRep indefFormTwo

/-- Non-scalar `U(1, 1)` action, nontrivial unitary character (`α ≠ 0`), and dim `1` for
`pairTwoOne`. -/
theorem pairTwoOne_rank :
    (∃ h : formUnitaryGroup indefFormTwo, ∃ w : Fin 2 → ℂ,
      ∀ c : ℂ, pairTwoOne.smallRep h w ≠ c • w) ∧
      (unitaryBesselPsi indefFormTwo 1 1 (2 * Real.pi / 3) ≠ 1 ∧
        ∀ u, ‖(unitaryBesselPsi indefFormTwo 1 1 (2 * Real.pi / 3) u : ℂ)‖ = 1) ∧
      Module.finrank ℂ (pairHomSub pairTwoOne) = 1 := by
  refine ⟨⟨indefBoostTwo, stdBasis ℂ 2 0, fun c hc ↦ ?_⟩,
    ⟨unitaryBesselPsi_ne_one indefFormTwo 1 1 (by norm_num [Real.pi_ne_zero]) (by decide)
        (by simp) one_ne_zero,
      norm_unitaryBesselPsi indefFormTwo 1 1 (2 * Real.pi / 3)⟩,
    (finrank_indef_two_unitaryHom 1 1
      (Circle.toUnits.compAddChar (complexBesselAddChar (2 * Real.pi / 3)))).2⟩
  have h1 := congrFun hc 1
  change (stdFormRep indefFormTwo indefBoostTwo (stdBasis ℂ 2 0)) 1 = (c • stdBasis ℂ 2 0) 1 at h1
  rw [indefBoostTwo_mulVec_zero] at h1; simp [stdBasis] at h1

/-- Concrete indefinite `U(2, 1) ⊂ U(5, 3)` Bessel pair at `(n, r) = (3, 2)` with `α = π/2`. -/
@[expose] noncomputable def pairThreeTwo : BesselPair ℂ ℂ 3 2 (Fin 3 → ℂ) (Fin 3 → ℂ) where
  coreForm := indefFormThree
  lineNorm := 1
  unipChar := Circle.toUnits.compAddChar (complexBesselAddChar (Real.pi / 2))
  bigRep := contraBesselRep indefFormThree 1 2
    (Circle.toUnits.compAddChar (complexBesselAddChar (Real.pi / 2)))
  smallRep := stdFormRep indefFormThree

/-- Non-scalar `U(2, 1)` action, fourth-root unitary character (`= i`), and dim `1` for
`pairThreeTwo`. -/
theorem pairThreeTwo_rank :
    (∃ h : formUnitaryGroup indefFormThree, ∃ w : Fin 3 → ℂ,
      ∀ c : ℂ, pairThreeTwo.smallRep h w ≠ c • w) ∧
      (∃ u : besselRad indefFormThree 1 2,
        (unitaryBesselPsi indefFormThree 1 2 (Real.pi / 2) u : ℂ) = Complex.I ∧
        ‖(unitaryBesselPsi indefFormThree 1 2 (Real.pi / 2) u : ℂ)‖ = 1) ∧
      Module.finrank ℂ (pairHomSub pairThreeTwo) = 1 := by
  let u := anchorUnip indefFormThree 1 2 (by simp) one_ne_zero two_ne_zero ⟨1, by decide⟩ 1
  refine ⟨⟨indefBoostThree, stdBasis ℂ 3 0, fun c hc ↦ ?_⟩,
    ⟨u, ?_, norm_unitaryBesselPsi indefFormThree 1 2 (Real.pi / 2) u⟩,
    (finrank_indef_three_unitaryHom 2 1
      (Circle.toUnits.compAddChar (complexBesselAddChar (Real.pi / 2)))).2⟩
  · have h1 := congrFun hc 1
    change (stdFormRep indefFormThree indefBoostThree (stdBasis ℂ 3 0)) 1 =
      (c • stdBasis ℂ 3 0) 1 at h1
    rw [indefBoostThree_mulVec_zero] at h1; simp [stdBasis] at h1
  · change (Circle.exp (((Real.pi : ℂ) / 2 *
        rootSum (n := 3) (J₀ := indefFormThree) (c₀ := 1) (r := 2) u).re) : ℂ) = Complex.I
    rw [show rootSum (n := 3) (J₀ := indefFormThree) (c₀ := 1) (r := 2) u = 1 from
        rootSum_anchorUnip indefFormThree 1 2 (by decide) (by simp) one_ne_zero two_ne_zero 1,
      mul_one, show ((Real.pi : ℂ) / 2).re = Real.pi / 2 by norm_num,
      Circle.coe_exp, Complex.exp_mul_I]
    norm_cast; simp

/-- Single-step Bessel trace reduction map from `r + 1` to `r` for `J₀ = 1` over any field. -/
@[expose] noncomputable def traceStepHom {E : Type*} [Field E] [StarRing E] (n : ℕ) (hn : 1 ≤ n)
    (h2 : (2 : E) ≠ 0) (c₀ : E) (ψ₀ : AddChar E Eˣ) (r : ℕ) :
    unitaryHomSub (1 : Matrix (Fin n) (Fin n) E) c₀ (r + 1) ψ₀
        (contraBesselRep 1 c₀ (r + 1) ψ₀) (stdFormRep 1) →ₗ[E]
      unitaryHomSub (1 : Matrix (Fin n) (Fin n) E) c₀ r ψ₀
        (contraBesselRep 1 c₀ r ψ₀) (stdFormRep 1) where
  toFun Λ :=
    ⟨(Λ.1 (Pi.single ⟨0, hn⟩ (1 : E) ⊗ₜ[E] Pi.single ⟨0, hn⟩ (1 : E))) • stdTraceForm E n,
      Submodule.smul_mem _ _ (finrank_std_unitaryHom n r hn h2 c₀ ψ₀).1⟩
  map_add' _ _ := Subtype.ext (by simp [add_smul])
  map_smul' _ _ := Subtype.ext (by simp [mul_smul])

/-- Every step `traceStepHom` is injective for `n ≥ 1` and `2 ≠ 0`. -/
theorem traceStepHom_injective {E : Type*} [Field E] [StarRing E] (n : ℕ) (hn : 1 ≤ n)
    (h2 : (2 : E) ≠ 0) (c₀ : E) (ψ₀ : AddChar E Eˣ) (r : ℕ) :
    Function.Injective (traceStepHom n hn h2 c₀ ψ₀ r) := by
  rw [injective_iff_map_eq_zero]; intro Λ h0
  have hmem := (finrank_std_unitaryHom n (r + 1) hn h2 c₀ ψ₀).1
  have hrk := (finrank_std_unitaryHom n (r + 1) hn h2 c₀ ψ₀).2
  have hev := stdTraceForm_single E n ⟨0, hn⟩
  have hfree : Module.Free E (unitaryHomSub (1 : Matrix (Fin n) (Fin n) E) c₀ (r + 1) ψ₀
      (contraBesselRep 1 c₀ (r + 1) ψ₀) (stdFormRep 1)) :=
    Module.Free.of_divisionRing E (unitaryHomSub (1 : Matrix (Fin n) (Fin n) E) c₀ (r + 1) ψ₀
      (contraBesselRep 1 c₀ (r + 1) ψ₀) (stdFormRep 1))
  have hfin : Module.Finite E (unitaryHomSub (1 : Matrix (Fin n) (Fin n) E) c₀ (r + 1) ψ₀
      (contraBesselRep 1 c₀ (r + 1) ψ₀) (stdFormRep 1)) :=
    Module.finite_of_finrank_pos (by rw [hrk]; exact zero_lt_one)
  have hprop := (eq_div_smul_of_le_one _ (le_of_eq hrk) hmem (hev ▸ one_ne_zero)).2 Λ.1 Λ.2
  rw [hev, div_one] at hprop; exact Subtype.ext (hprop.trans (congrArg Subtype.val h0))

/-- Two-place `EulerFamily` with local factors `(2, 3)` and trace base functionals. -/
@[expose] def eulerTwoPlaces : EulerFamily ℂ (Fin 2) (fun _ ↦ (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) where
  sphericalVec := fun _ ↦ Pi.single 0 (1 : ℂ) ⊗ₜ[ℂ] Pi.single 0 (1 : ℂ)
  baseFunctional := fun _ ↦ stdTraceForm ℂ 2
  localFunctional := fun v ↦ (if v = 0 then (2 : ℂ) else 3) • stdTraceForm ℂ 2

/-- Closed field verification and Euler product evaluation `= 6` for `eulerTwoPlaces`. -/
theorem eulerTwoPlaces_fields :
    eulerTwoPlaces.baseFunctional 0 (eulerTwoPlaces.sphericalVec 0) = 1 ∧
      localFactor eulerTwoPlaces 1 = 3 ∧
      eulerProd eulerTwoPlaces Finset.univ eulerTwoPlaces.sphericalVec = 6 := by
  have hev : stdTraceForm ℂ 2 (Pi.single 0 (1 : ℂ) ⊗ₜ[ℂ] Pi.single 0 (1 : ℂ)) = 1 :=
    stdTraceForm_single ℂ 2 0
  refine ⟨hev, ?_, ?_⟩
  · dsimp [localFactor, eulerTwoPlaces]; rw [hev]; norm_num
  · dsimp [eulerProd, eulerTwoPlaces]; rw [Fin.prod_univ_two, hev]; norm_num

/-- Three-place `EulerFamily` with local factors `(2, 3, 5)` and trace base functionals. -/
@[expose] def eulerThreePlaces : EulerFamily ℂ (Fin 3) (fun _ ↦ (Fin 3 → ℂ) ⊗[ℂ] (Fin 3 → ℂ)) where
  sphericalVec := fun _ ↦ Pi.single 0 (1 : ℂ) ⊗ₜ[ℂ] Pi.single 0 (1 : ℂ)
  baseFunctional := fun _ ↦ stdTraceForm ℂ 3
  localFunctional := fun v ↦ (if v = 0 then (2 : ℂ) else if v = 1 then 3 else 5) • stdTraceForm ℂ 3

/-- Closed field verification and Euler product evaluation `= 30` for `eulerThreePlaces`. -/
theorem eulerThreePlaces_fields :
    eulerThreePlaces.baseFunctional 0 (eulerThreePlaces.sphericalVec 0) = 1 ∧
      localFactor eulerThreePlaces 2 = 5 ∧
      eulerProd eulerThreePlaces Finset.univ eulerThreePlaces.sphericalVec = 30 := by
  have hev : stdTraceForm ℂ 3 (Pi.single 0 (1 : ℂ) ⊗ₜ[ℂ] Pi.single 0 (1 : ℂ)) = 1 :=
    stdTraceForm_single ℂ 3 0
  refine ⟨hev, ?_, ?_⟩
  · dsimp [localFactor, eulerThreePlaces]; rw [hev]; norm_num
  · dsimp [eulerProd, eulerThreePlaces]; rw [Fin.prod_univ_three, hev]; norm_num

/-- Direct-sum decomposition of `besselHomSub` for a reducible direct sum `π₁.prod π₁'`. -/
@[expose] noncomputable def sumHomEquiv {G N K : Type*} [Group G] [Group N] (φ : G →* MulAut N)
    [CommRing K] {W₁ W₁' W₀ : Type*} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₁']
    [Module K W₁'] [AddCommGroup W₀] [Module K W₀] (π₁ : Representation K (N ⋊[φ] G) W₁)
    (π₁' : Representation K (N ⋊[φ] G) W₁') (π₀ : Representation K G W₀)
    (χ : (N ⋊[φ] G) →* Kˣ) :
    besselHomSub φ (π₁.prod π₁') π₀ χ ≃ₗ[K]
      besselHomSub φ π₁ π₀ χ × besselHomSub φ π₁' π₀ χ where
  toFun Λ :=
    (⟨Λ.1.comp (TensorProduct.map (LinearMap.inl K W₁ W₁') LinearMap.id), fun g u w₁ w₀ ↦ by
        have hp : (π₁.prod π₁') ⟨u, g⟩ (w₁, 0) = (π₁ ⟨u, g⟩ w₁, 0) :=
          Prod.ext (by simp [Representation.prod]) (by simp [Representation.prod])
        have h := Λ.2 g u (w₁, 0) w₀; rwa [hp] at h⟩,
     ⟨Λ.1.comp (TensorProduct.map (LinearMap.inr K W₁ W₁') LinearMap.id), fun g u w₁' w₀ ↦ by
        have hp : (π₁.prod π₁') ⟨u, g⟩ (0, w₁') = (0, π₁' ⟨u, g⟩ w₁') :=
          Prod.ext (by simp [Representation.prod]) (by simp [Representation.prod])
        have h := Λ.2 g u (0, w₁') w₀; rwa [hp] at h⟩)
  invFun P :=
    ⟨(P.1.1.coprod P.2.1).comp (TensorProduct.prodLeft K K W₁ W₁' W₀).toLinearMap,
      fun g u ⟨w₁, w₁'⟩ w₀ ↦ by
        change P.1.1 (π₁ ⟨u, g⟩ w₁ ⊗ₜ[K] π₀ g w₀) + P.2.1 (π₁' ⟨u, g⟩ w₁' ⊗ₜ[K] π₀ g w₀) =
          (χ ⟨u, g⟩ : K) * (P.1.1 (w₁ ⊗ₜ[K] w₀) + P.2.1 (w₁' ⊗ₜ[K] w₀))
        rw [P.1.2 g u w₁ w₀, P.2.2 g u w₁' w₀, mul_add]⟩
  map_add' _ _ := Prod.ext rfl rfl
  map_smul' _ _ := Prod.ext rfl rfl
  left_inv Λ := Subtype.ext (TensorProduct.ext' fun ⟨w₁, w₁'⟩ w₀ ↦ by
    have hsplit : ((w₁, w₁') : W₁ × W₁') = (w₁, 0) + (0, w₁') := by simp
    change Λ.1 ((w₁, 0) ⊗ₜ[K] w₀) + Λ.1 ((0, w₁') ⊗ₜ[K] w₀) = Λ.1 ((w₁, w₁') ⊗ₜ[K] w₀)
    conv_rhs => rw [hsplit, TensorProduct.add_tmul, map_add])
  right_inv P := by
    rcases P with ⟨⟨Λ₁, h₁⟩, ⟨Λ₂, h₂⟩⟩
    exact Prod.ext (Subtype.ext (TensorProduct.ext' fun _ _ ↦ by simp))
      (Subtype.ext (TensorProduct.ext' fun _ _ ↦ by simp))

/-- Dimension additivity of `besselHomSub` under direct sums induced by `sumHomEquiv`. -/
theorem finrank_sumHomEquiv {G N K : Type*} [Group G] [Group N] (φ : G →* MulAut N)
    [Field K] {W₁ W₁' W₀ : Type*} [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₁']
    [Module K W₁'] [AddCommGroup W₀] [Module K W₀] (π₁ : Representation K (N ⋊[φ] G) W₁)
    (π₁' : Representation K (N ⋊[φ] G) W₁') (π₀ : Representation K G W₀)
    (χ : (N ⋊[φ] G) →* Kˣ) [Module.Finite K (besselHomSub φ π₁ π₀ χ)]
    [Module.Finite K (besselHomSub φ π₁' π₀ χ)] :
    Module.finrank K (besselHomSub φ (π₁.prod π₁') π₀ χ) =
      Module.finrank K (besselHomSub φ π₁ π₀ χ) + Module.finrank K (besselHomSub φ π₁' π₀ χ) ∧
      Function.Bijective (sumHomEquiv φ π₁ π₁' π₀ χ) := by
  have hfree₁ : Module.Free K (besselHomSub φ π₁ π₀ χ) :=
    Module.Free.of_divisionRing K (besselHomSub φ π₁ π₀ χ)
  have hfree₂ : Module.Free K (besselHomSub φ π₁' π₀ χ) :=
    Module.Free.of_divisionRing K (besselHomSub φ π₁' π₀ χ)
  exact ⟨(LinearEquiv.finrank_eq (sumHomEquiv φ π₁ π₁' π₀ χ)).trans Module.finrank_prod,
    (sumHomEquiv φ π₁ π₁' π₀ χ).bijective⟩

/-- Sharpness 1 (irreducibility needed): reducible `pairTwoOne.bigRep.prod pairTwoOne.bigRep`.
-/
theorem reducible_sum_finrank_two :
    Module.finrank ℂ (unitaryHomSub indefFormTwo 1 1
      (Circle.toUnits.compAddChar (complexBesselAddChar (2 * Real.pi / 3)))
      (pairTwoOne.bigRep.prod pairTwoOne.bigRep) pairTwoOne.smallRep) = 2 ∧
    1 < Module.finrank ℂ (unitaryHomSub indefFormTwo 1 1
      (Circle.toUnits.compAddChar (complexBesselAddChar (2 * Real.pi / 3)))
      (pairTwoOne.bigRep.prod pairTwoOne.bigRep) pairTwoOne.smallRep) := by
  have heq : Module.finrank ℂ (unitaryHomSub indefFormTwo 1 1
      (Circle.toUnits.compAddChar (complexBesselAddChar (2 * Real.pi / 3)))
      (pairTwoOne.bigRep.prod pairTwoOne.bigRep) pairTwoOne.smallRep) = 2 := by
    have hrk : Module.finrank ℂ (pairHomSub pairTwoOne) = 1 := pairTwoOne_rank.2.2
    have hfin : Module.Finite ℂ (besselHomSub
        (besselConj pairTwoOne.coreForm pairTwoOne.lineNorm 1)
        pairTwoOne.bigRep pairTwoOne.smallRep
        (besselChi pairTwoOne.coreForm pairTwoOne.lineNorm 1 pairTwoOne.unipChar)) :=
      Module.finite_of_finrank_pos (by change 0 < Module.finrank ℂ (pairHomSub pairTwoOne); omega)
    change Module.finrank ℂ (besselHomSub (besselConj pairTwoOne.coreForm pairTwoOne.lineNorm 1)
      (pairTwoOne.bigRep.prod pairTwoOne.bigRep) pairTwoOne.smallRep
      (besselChi pairTwoOne.coreForm pairTwoOne.lineNorm 1 pairTwoOne.unipChar)) = 2
    rw [(finrank_sumHomEquiv (besselConj pairTwoOne.coreForm pairTwoOne.lineNorm 1)
      pairTwoOne.bigRep pairTwoOne.bigRep pairTwoOne.smallRep
      (besselChi pairTwoOne.coreForm pairTwoOne.lineNorm 1 pairTwoOne.unipChar)).1]
    change Module.finrank ℂ (pairHomSub pairTwoOne) + Module.finrank ℂ (pairHomSub pairTwoOne) = 2
    omega
  exact ⟨heq, by omega⟩

/-- Representation of `(Multiplicative ℂ) ⋊ U(1, 1)` acting trivially on `(ℂ, +)` on two lines. -/
@[expose] noncomputable def abelianDegRep :
    Representation ℂ (Multiplicative ℂ ⋊[1] formUnitaryGroup indefFormTwo)
      ((Fin 2 → ℂ) × (Fin 2 → ℂ)) :=
  let lineRep : Representation ℂ
      (Multiplicative ℂ ⋊[1] formUnitaryGroup indefFormTwo) (Fin 2 → ℂ) :=
    (contraBesselRep indefFormTwo 1 0 1).comp
      (@SemidirectProduct.map (Multiplicative ℂ) (formUnitaryGroup indefFormTwo)
        (besselRad indefFormTwo 1 0) (formUnitaryGroup indefFormTwo) _ _ _ _ 1
        (besselConj indefFormTwo 1 0) 1 (MonoidHom.id (formUnitaryGroup indefFormTwo)) (fun _ ↦
          MonoidHom.ext fun _ ↦ (besselRad_zero_eq_one indefFormTwo 1 _).symm))
  Representation.prod lineRep lineRep

/-- Sharpness 2 (genericity needed): degenerate `χ = 1` gives Bessel dimension `2 > 1`. -/
theorem degenerate_char_finrank_two :
    Module.finrank ℂ (besselHomSub
      (1 : formUnitaryGroup indefFormTwo →* MulAut (Multiplicative ℂ))
      abelianDegRep (stdFormRep indefFormTwo) 1) = 2 ∧
    1 < Module.finrank ℂ (besselHomSub
      (1 : formUnitaryGroup indefFormTwo →* MulAut (Multiplicative ℂ))
      abelianDegRep (stdFormRep indefFormTwo) 1) := by
  let lineRep : Representation ℂ
      (Multiplicative ℂ ⋊[1] formUnitaryGroup indefFormTwo) (Fin 2 → ℂ) :=
    (contraBesselRep indefFormTwo 1 0 1).comp
      (@SemidirectProduct.map (Multiplicative ℂ) (formUnitaryGroup indefFormTwo)
        (besselRad indefFormTwo 1 0) (formUnitaryGroup indefFormTwo) _ _ _ _ 1
        (besselConj indefFormTwo 1 0) 1 (MonoidHom.id (formUnitaryGroup indefFormTwo)) (fun _ ↦
          MonoidHom.ext fun _ ↦ (besselRad_zero_eq_one indefFormTwo 1 _).symm))
  have hsingle : besselHomSub (1 : formUnitaryGroup indefFormTwo →* MulAut (Multiplicative ℂ))
      lineRep (stdFormRep indefFormTwo) 1 =
      unitaryHomSub indefFormTwo 1 0 1 (contraBesselRep indefFormTwo 1 0 1)
        (stdFormRep indefFormTwo) := by
    ext Λ; rw [unitaryHomSub, mem_besselHomSub_iff, mem_besselHomSub_iff]
    refine ⟨fun hΛ h u w₁ w₀ ↦ ?_, fun hΛ h u w₁ w₀ ↦ ?_⟩
    · rw [besselRad_zero_eq_one indefFormTwo 1 u, besselChi_mk, map_one, Units.val_one]
      have h1 := hΛ h 1 w₁ w₀; rwa [MonoidHom.one_apply, Units.val_one] at h1
    · have h1 := hΛ h 1 w₁ w₀; rw [besselChi_mk, map_one, Units.val_one] at h1
      simpa [lineRep] using h1
  have hrk2 : Module.finrank ℂ (besselHomSub
      (1 : formUnitaryGroup indefFormTwo →* MulAut (Multiplicative ℂ))
      abelianDegRep (stdFormRep indefFormTwo) 1) = 2 := by
    have hfin : Module.Finite ℂ (besselHomSub
        (1 : formUnitaryGroup indefFormTwo →* MulAut (Multiplicative ℂ))
        lineRep (stdFormRep indefFormTwo) 1) := by
      rw [hsingle]; exact Module.finite_of_finrank_pos
        (by rw [(finrank_indef_two_unitaryHom 0 1 1).2]; exact zero_lt_one)
    change Module.finrank ℂ (besselHomSub 1 (Representation.prod lineRep lineRep)
      (stdFormRep indefFormTwo) 1) = 2
    rw [(finrank_sumHomEquiv 1 lineRep lineRep (stdFormRep indefFormTwo) 1).1,
      hsingle, (finrank_indef_two_unitaryHom 0 1 1).2]
  exact ⟨hrk2, by omega⟩

/-- Sharpness 3 (`Λ₀ ≠ 0` needed): `Λ₀ = 0` fails existence and uniqueness in `pairTwoOne`. -/
theorem zero_base_rank_two :
    (0 : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ) ∈ pairHomSub pairTwoOne ∧
      stdTraceForm ℂ 2 ∈ pairHomSub pairTwoOne ∧
      (¬ ∃ c : ℂ, stdTraceForm ℂ 2 = c • (0 : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ)) ∧
      (¬ ∃! c : ℂ, (0 : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ) =
        c • (0 : ((Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ)) := by
  refine ⟨Submodule.zero_mem _,
    (finrank_indef_two_unitaryHom 1 1
      (Circle.toUnits.compAddChar (complexBesselAddChar (2 * Real.pi / 3)))).1,
    fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, _, huniq⟩ ↦ ?_⟩
  · rw [smul_zero] at hc
    exact one_ne_zero ((stdTraceForm_single ℂ 2 0).symm.trans
      (LinearMap.congr_fun hc (Pi.single 0 (1 : ℂ) ⊗ₜ[ℂ] Pi.single 0 (1 : ℂ))))
  · exact one_ne_zero ((huniq 1 (by simp)).trans (huniq 0 (by simp)).symm)

end PaperLib.RepresentationTheory.ClassicalGroups.BesselHomBound

end
