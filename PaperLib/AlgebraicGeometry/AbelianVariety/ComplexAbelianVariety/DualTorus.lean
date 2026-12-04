/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.Polarization
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexAbelianVariety.TorusDolbeault
public import PaperLib.Geometry.Complex.TorusCharacter

/-!
# Dual Complex Tori, the Appell–Humbert Picard Group, and Principal Polarization Maps

This module constructs the dual complex torus `DualComplexTorus Γ` (`(V →L⋆[ℂ] ℂ) / Γ̂`) of a
complex torus `V / Γ`, proves its contravariant functoriality and unitary character isomorphism
with `TauCeti.UnitaryCharacterGroup Γ`, develops the Appell–Humbert Picard group
`TorusLineBundle Γ` and its flat subgroup `PicardZero Γ`, bridges smooth periodic `∂̄`-closed
`(0, 1)`-forms (`TorusDolbeault`) to `PicardZero Γ`, proves existence of polarizing line bundles,
establishes translation pullback and the Theorem of the Square, and characterizes principal
polarizations via bijectivity of `polarizationTorusHom` and `lineBundlePolarizationHom`.

## Main definitions

* `PaperLib.AlgebraicGeometry.instFiniteDimensionalRealAntilinearDual`,
  `PaperLib.AlgebraicGeometry.antilinearDualEquiv`,
  `PaperLib.AlgebraicGeometry.antilinearDualEquivRealDual`,
  `PaperLib.AlgebraicGeometry.dualTorusLattice`,
  `PaperLib.AlgebraicGeometry.instDiscreteTopologyDualTorusLattice`,
  `PaperLib.AlgebraicGeometry.instIsZLatticeDualTorusLattice`,
  `PaperLib.AlgebraicGeometry.DualComplexTorus`:
  finite-dimensional real topology on `V →L⋆[ℂ] ℂ`, algebraic and real-dual identifications, dual
  lattice `Γ̂ = {ℓ | ∀ γ ∈ Γ, (ℓ γ).im ∈ ℤ}`, and dual complex torus `(V →L⋆[ℂ] ℂ) / Γ̂`.
* `PaperLib.AlgebraicGeometry.ComplexTorusHom.dual`,
  `PaperLib.AlgebraicGeometry.ComplexTorusEnd.dualAntiHom`,
  `PaperLib.AlgebraicGeometry.dualComplexTorusEquivUnitaryChar`:
  contravariant functoriality on dual tori, injective ring anti-homomorphism on endomorphism rings,
  and additive isomorphism `DualComplexTorus Γ ≃+ Additive (TauCeti.UnitaryCharacterGroup Γ)`.
* `PaperLib.AlgebraicGeometry.TorusLineBundle`, `PaperLib.AlgebraicGeometry.firstChernHom`,
  `PaperLib.AlgebraicGeometry.PicardZero`,
  `PaperLib.AlgebraicGeometry.picardZeroEquivUnitaryChar`,
  `PaperLib.AlgebraicGeometry.dualComplexTorusEquivPicardZero`:
  Appell–Humbert group `Pic(V / Γ)`, flat subgroup `Pic⁰(V / Γ)`, and isomorphism
  `DualComplexTorus Γ ≃+ Additive (PicardZero Γ)`.
* `PaperLib.AlgebraicGeometry.translateLineBundle`,
  `PaperLib.AlgebraicGeometry.lineBundlePolarizationHom`,
  `PaperLib.AlgebraicGeometry.polarizationLinearMap`,
  `PaperLib.AlgebraicGeometry.polarizationTorusHom`,
  `PaperLib.AlgebraicGeometry.principalPolarizationDualAddEquiv`,
  `PaperLib.AlgebraicGeometry.principalPolarizationDualDiffeomorph`,
  `PaperLib.AlgebraicGeometry.principalPolarizationPicardZeroEquiv`:
  translation pullback on `TorusLineBundle Γ`, the analytic polarization map `ϕ_H`, and
  self-duality equivalences for principal polarizations.

## Main results

* `PaperLib.AlgebraicGeometry.exists_gauge_const_antilinear_of_periodic_closed`,
  `PaperLib.AlgebraicGeometry.exists_torusLineBundle_of_isHermitianPolarization`:
  Dolbeault `∂̄`-gauge bridge to `PicardZero Γ`, and existence of Appell–Humbert line bundles for
  every Hermitian polarization.
* `PaperLib.AlgebraicGeometry.translateLineBundle_add_mul_inv`,
  `PaperLib.AlgebraicGeometry.isTorusIsogeny_polarizationTorusHom`,
  `PaperLib.AlgebraicGeometry.dualComplexTorusEquivPicardZero_polarizationTorusHom`,
  `PaperLib.AlgebraicGeometry.bijective_polarizationTorusHom_iff_isPrincipalPolarization`:
  the Theorem of the Square, isogeny and compatibility of `ϕ_H` with `ϕ_L`, and self-duality
  isomorphism criteria for principal polarizations, verified on `GaussianPiTorus n` alongside a
  degree-`4` non-principal sharpness witness on `PaperLib.Geometry.Complex.gaussianLattice`.

## References

* Ch. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Springer, 2004, Ch. 2
  (§§2.2–2.4).
* D. Mumford, *Abelian Varieties*, Oxford Univ. Press, 1970, Ch. I (§2) and Ch. II (§6).
-/

public section

open Function Set ComplexConjugate
open scoped ContDiff Manifold Real

namespace PaperLib.AlgebraicGeometry

noncomputable section

/-! ### Part 1: Antilinear dual space, real dual equivalence, and the dual torus lattice -/

section AntilinearDual

private def toRealLinearOfAntilinear {V : Type*} [AddCommGroup V] [Module ℂ V]
    (φ : V →ₗ⋆[ℂ] ℂ) : V →ₗ[ℝ] ℂ where
  toFun := φ
  map_add' := φ.map_add
  map_smul' r v := by rw [← Complex.coe_smul, φ.map_smulₛₗ]; simp [Complex.real_smul]

private def toRealCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ℓ : V →L⋆[ℂ] ℂ) : V →L[ℝ] ℂ where
  toLinearMap := toRealLinearOfAntilinear ℓ.toLinearMap
  cont := ℓ.continuous

private def forgetAntilinearToRealLinear {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    (V →L⋆[ℂ] ℂ) →ₗ[ℝ] (V →ₗ[ℝ] ℂ) where
  toFun ℓ := toRealLinearOfAntilinear ℓ.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma smul_re_im_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ) (v : V) :
    c • v = c.re • v + c.im • (Complex.I • v) := by
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]

private def antilinearOfRealDual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f : Module.Dual ℝ V) : V →ₗ⋆[ℂ] ℂ where
  toFun v := -(f (Complex.I • v) : ℂ) + (f v : ℂ) * Complex.I
  map_add' v w := by simp only [smul_add, map_add, Complex.ofReal_add]; ring
  map_smul' c v := by
    have hIc : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
      rw [smul_re_im_eq c v, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im,
        smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg, neg_smul, add_comm]
    rw [hIc, smul_re_im_eq c v]
    simp only [map_add, map_smul, smul_eq_mul, starRingEnd_apply]
    exact Complex.ext (by simp) (by simp)

/-- The continuous antilinear dual `V →L⋆[ℂ] ℂ` of a finite-dimensional real normed complex vector
space `V` is finite-dimensional over `ℝ` (hence automatically locally compact). -/
scoped instance instFiniteDimensionalRealAntilinearDual {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (V →L⋆[ℂ] ℂ) :=
  Module.Finite.of_injective forgetAntilinearToRealLinear
    fun _ _ h ↦ ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun h v

section FiniteDimensionalEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]

/-- Canonical `ℂ`-linear equivalence between algebraic antilinear functionals `V →ₗ⋆[ℂ] ℂ` and
continuous antilinear functionals `V →L⋆[ℂ] ℂ` on a finite-dimensional space `V`. -/
def antilinearDualEquiv : (V →ₗ⋆[ℂ] ℂ) ≃ₗ[ℂ] (V →L⋆[ℂ] ℂ) where
  toFun φ := ⟨φ, (toRealLinearOfAntilinear φ).continuous_of_finiteDimensional⟩
  invFun ℓ := ℓ.toLinearMap
  left_inv _ := LinearMap.ext fun _ ↦ rfl
  right_inv _ := ContinuousLinearMap.ext fun _ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional characterization of `antilinearDualEquiv` via `toLinearMap`. -/
theorem antilinearDualEquiv_def (φ : V →ₗ⋆[ℂ] ℂ) : (antilinearDualEquiv φ).toLinearMap = φ := by
  rfl
@[simp, grind =] theorem antilinearDualEquiv_apply (φ : V →ₗ⋆[ℂ] ℂ) (v : V) :
    antilinearDualEquiv φ v = φ v := by rfl
@[simp, grind =] theorem antilinearDualEquiv_symm_apply (ℓ : V →L⋆[ℂ] ℂ) (v : V) :
    antilinearDualEquiv.symm ℓ v = ℓ v := by rfl

/-- Canonical `ℝ`-linear equivalence `(V →L⋆[ℂ] ℂ) ≃ₗ[ℝ] Module.Dual ℝ V` sending `ℓ` to
`v ↦ (ℓ v).im`, with inverse `f ↦ (v ↦ -f(I • v) + f(v) I)`. -/
def antilinearDualEquivRealDual : (V →L⋆[ℂ] ℂ) ≃ₗ[ℝ] Module.Dual ℝ V where
  toFun ℓ :=
    { toFun := fun v ↦ (ℓ v).im
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r v ↦ by rw [← Complex.coe_smul, ℓ.map_smulₛₗ]; simp }
  invFun f := antilinearDualEquiv (antilinearOfRealDual f)
  left_inv ℓ := ContinuousLinearMap.ext fun v ↦ by
    have hI : (ℓ (Complex.I • v)).im = -(ℓ v).re := by rw [ℓ.map_smulₛₗ]; simp
    change -(ℓ (Complex.I • v)).im + ((ℓ v).im : ℂ) * Complex.I = ℓ v
    rw [hI]; exact Complex.ext (by simp) (by simp)
  right_inv f := LinearMap.ext fun v ↦ by
    change (-(f (Complex.I • v) : ℂ) + (f v : ℂ) * Complex.I).im = f v; simp
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp

/-- Definitional formula for `antilinearDualEquivRealDual` on an antilinear functional `ℓ`. -/
theorem antilinearDualEquivRealDual_def (ℓ : V →L⋆[ℂ] ℂ) (v : V) :
    antilinearDualEquivRealDual ℓ v = (ℓ v).im := by rfl
@[simp, grind =] theorem antilinearDualEquivRealDual_apply (ℓ : V →L⋆[ℂ] ℂ) (v : V) :
    antilinearDualEquivRealDual ℓ v = (ℓ v).im := by rfl
@[simp, grind =] theorem antilinearDualEquivRealDual_symm_apply (f : Module.Dual ℝ V) (v : V) :
    antilinearDualEquivRealDual.symm f v = -(f (Complex.I • v) : ℂ) + (f v : ℂ) * Complex.I := by
  rfl

/-- The real dimension of `V →L⋆[ℂ] ℂ` equals the real dimension of `V`. -/
theorem finrank_real_antilinearDual :
    Module.finrank ℝ (V →L⋆[ℂ] ℂ) = Module.finrank ℝ V :=
  antilinearDualEquivRealDual.finrank_eq.trans (Subspace.dual_finrank_eq (K := ℝ) (V := V))

end FiniteDimensionalEquiv

/-- The **dual torus lattice** `Γ̂ = {ℓ : V →L⋆[ℂ] ℂ | ∀ γ ∈ Γ, ∃ m : ℤ, (ℓ γ).im = m}` inside the
continuous antilinear dual `V →L⋆[ℂ] ℂ`. -/
def dualTorusLattice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Γ : Submodule ℤ V) : Submodule ℤ (V →L⋆[ℂ] ℂ) where
  carrier := {ℓ : V →L⋆[ℂ] ℂ | ∀ γ ∈ Γ, ∃ m : ℤ, (ℓ γ).im = m}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ γ hγ := by
    obtain ⟨m₁, hm₁⟩ := h₁ γ hγ; obtain ⟨m₂, hm₂⟩ := h₂ γ hγ
    exact ⟨m₁ + m₂, by simp [hm₁, hm₂]⟩
  smul_mem' k {ℓ} hℓ γ hγ := by
    obtain ⟨m, hm⟩ := hℓ γ hγ; refine ⟨k * m, ?_⟩
    change ((k • (ℓ γ) : ℂ)).im = ↑(k * m); rw [zsmul_eq_mul]; simp [hm]

/-- Definitional carrier of `dualTorusLattice Γ`. -/
theorem dualTorusLattice_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Γ : Submodule ℤ V) :
    (dualTorusLattice Γ : Set (V →L⋆[ℂ] ℂ)) =
      {ℓ : V →L⋆[ℂ] ℂ | ∀ γ ∈ Γ, ∃ m : ℤ, (ℓ γ).im = m} := by rfl

@[grind =] theorem mem_dualTorusLattice_iff {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {Γ : Submodule ℤ V} {ℓ : V →L⋆[ℂ] ℂ} :
    ℓ ∈ dualTorusLattice Γ ↔ ∀ γ ∈ Γ, ∃ m : ℤ, (ℓ γ).im = m := by rfl

private lemma dualTorusLattice_eq_span_dualBasis {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    [Finite ι] [DecidableEq ι] (b : Module.Basis ι ℝ V) :
    let _ := Fintype.ofFinite ι
    dualTorusLattice (Submodule.span ℤ (Set.range b)) =
      Submodule.span ℤ (Set.range (b.dualBasis.map antilinearDualEquivRealDual.symm)) := by
  let _ := Fintype.ofFinite ι
  let b' : Module.Basis ι ℝ (V →L⋆[ℂ] ℂ) := b.dualBasis.map antilinearDualEquivRealDual.symm
  ext ℓ
  rw [b'.mem_span_iff_repr_mem ℤ ℓ, mem_dualTorusLattice_iff]
  have hrepr (i : ι) : b'.repr ℓ i = (ℓ (b i)).im := by simp [b']
  refine ⟨fun hℓ i ↦ ?_, fun hi γ hγ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hℓ (b i) (Submodule.subset_span (Set.mem_range_self i))
    exact ⟨m, hm.symm.trans (hrepr i).symm⟩
  · refine Submodule.span_induction (p := fun w _ ↦ ∃ m : ℤ, (ℓ w).im = m)
      (fun w hw ↦ by
        obtain ⟨i, rfl⟩ := hw; obtain ⟨m, hm⟩ := hi i
        exact ⟨m, (hrepr i).symm.trans hm.symm⟩)
      ⟨0, by simp⟩
      (fun _ _ _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂, by simp [hm₁, hm₂]⟩)
      (fun k w _ ⟨m, hm⟩ ↦ ⟨k * m, by
        rw [← Int.cast_smul_eq_zsmul ℝ, ← Complex.coe_smul, ℓ.map_smulₛₗ]; simp [hm]⟩) hγ

/-- For any full discrete lattice `Γ` in `V`, `dualTorusLattice Γ` has discrete topology. -/
instance instDiscreteTopologyDualTorusLattice {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    DiscreteTopology (dualTorusLattice Γ) := by
  classical
  obtain ⟨ι, _, _, b, rfl⟩ := ZLattice.exists_basis_span_eq ℝ Γ
  rw [dualTorusLattice_eq_span_dualBasis b]; infer_instance

/-- For any full discrete lattice `Γ` in `V`, `dualTorusLattice Γ` is a full `ℤ`-lattice in
`V →L⋆[ℂ] ℂ`. -/
instance instIsZLatticeDualTorusLattice {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    IsZLattice ℝ (dualTorusLattice Γ) := by
  refine ⟨?_⟩; classical
  obtain ⟨ι, _, _, b, rfl⟩ := ZLattice.exists_basis_span_eq ℝ Γ
  rw [dualTorusLattice_eq_span_dualBasis b]; exact ZSpan.span_top _

/-- The **dual complex torus** `(V →L⋆[ℂ] ℂ) / dualTorusLattice Γ` of `(V, Γ)`. -/
abbrev DualComplexTorus {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Γ : Submodule ℤ V) :=
  AddAction.orbitRel.Quotient (dualTorusLattice Γ) (V →L⋆[ℂ] ℂ)

end AntilinearDual

/-! ### Part 2: Contravariant functoriality and unitary character isomorphism -/

section DualFunctorialityAndCharacters

section DualLinear

variable {V V' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [LocallyCompactSpace V']
  {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
  {Γ' : Submodule ℤ V'} [DiscreteTopology Γ']

/-- Continuous `ℂ`-linear pullback `(V' →L⋆[ℂ] ℂ) →ₗ[ℂ] (V →L⋆[ℂ] ℂ)` along `f.liftLinearMap`. -/
def ComplexTorusHom.dualLinearMap (f : ComplexTorusHom Γ Γ') :
    (V' →L⋆[ℂ] ℂ) →ₗ[ℂ] (V →L⋆[ℂ] ℂ) :=
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  let A : V →L[ℂ] V' := f.liftLinearMap.toContinuousLinearMap
  { toFun := fun ℓ' ↦ ℓ'.comp A
    map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }

@[simp, grind =] theorem ComplexTorusHom.dualLinearMap_apply (f : ComplexTorusHom Γ Γ')
    (ℓ' : V' →L⋆[ℂ] ℂ) (v : V) :
    f.dualLinearMap ℓ' v = ℓ' (f.liftLinearMap v) := by rfl

private lemma ComplexTorusHom.dualLinearMap_mem_comap (f : ComplexTorusHom Γ Γ') :
    dualTorusLattice Γ' ≤ (dualTorusLattice Γ).comap (f.dualLinearMap.restrictScalars ℤ) :=
  fun _ hℓ' γ hγ ↦ hℓ' (f.liftLinearMap γ) (f.liftLinearMap_mem_comap hγ)

end DualLinear

section DualHom

variable {V V' V'' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup V''] [NormedSpace ℂ V''] [FiniteDimensional ℝ V'']
  {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
  {Γ' : Submodule ℤ V'} [DiscreteTopology Γ'] [IsZLattice ℝ Γ']
  {Γ'' : Submodule ℤ V''} [DiscreteTopology Γ''] [IsZLattice ℝ Γ'']

/-- **Contravariant dual morphism** `f̂ : DualComplexTorus Γ' → DualComplexTorus Γ` induced by a
complex torus morphism `f : V / Γ → V' / Γ'` via pullback of continuous antilinear forms. -/
def ComplexTorusHom.dual (f : ComplexTorusHom Γ Γ') :
    ComplexTorusHom (dualTorusLattice Γ') (dualTorusLattice Γ) :=
  ComplexTorusHom.ofLinearMap f.dualLinearMap f.dualLinearMap_mem_comap

@[simp] theorem ComplexTorusHom.dual_mk (f : ComplexTorusHom Γ Γ') (ℓ' : V' →L⋆[ℂ] ℂ) :
    f.dual (Quotient.mk (AddAction.orbitRel (dualTorusLattice Γ') (V' →L⋆[ℂ] ℂ)) ℓ') =
      Quotient.mk (AddAction.orbitRel (dualTorusLattice Γ) (V →L⋆[ℂ] ℂ)) (f.dualLinearMap ℓ') :=
  ComplexTorusHom.ofLinearMap_mk _ _ ℓ'

@[simp] theorem ComplexTorusHom.liftLinearMap_dual (f : ComplexTorusHom Γ Γ') :
    f.dual.liftLinearMap = f.dualLinearMap :=
  ComplexTorusHom.liftLinearMap_ofLinearMap _ _

@[simp] theorem ComplexTorusHom.dual_id :
    (ComplexTorusHom.id Γ).dual = ComplexTorusHom.id (dualTorusLattice Γ) := by
  have hid : (ComplexTorusHom.id Γ).liftLinearMap = LinearMap.id :=
    ((ComplexTorusHom.id Γ).liftLinearMap_unique (by simp) rfl).symm
  ext q; induction q using Quotient.inductionOn with | h ℓ =>
  rw [ComplexTorusHom.dual_mk, ComplexTorusHom.id_apply]; congr 1; ext v; simp [hid]

/-- Contravariant functoriality `(g.comp f).dual = f.dual.comp g.dual`. -/
@[simp] theorem ComplexTorusHom.dual_comp (g : ComplexTorusHom Γ' Γ'') (f : ComplexTorusHom Γ Γ') :
    (g.comp f).dual = f.dual.comp g.dual := by
  have hcomp : (g.comp f).liftLinearMap = g.liftLinearMap.comp f.liftLinearMap :=
    ((g.comp f).liftLinearMap_unique
      (fun _ hx ↦ g.liftLinearMap_mem_comap (f.liftLinearMap_mem_comap hx))
      (funext fun x ↦ by simp)).symm
  ext q; induction q using Quotient.inductionOn with | h ℓ'' =>
  rw [ComplexTorusHom.dual_mk, ComplexTorusHom.comp_apply, ComplexTorusHom.dual_mk,
    ComplexTorusHom.dual_mk]
  congr 1; ext v; simp [hcomp]

@[simp] theorem ComplexTorusHom.dual_zero : (0 : ComplexTorusHom Γ Γ').dual = 0 := by
  have h0 : (0 : ComplexTorusHom Γ Γ').liftLinearMap = 0 :=
    congrArg Subtype.val (ComplexTorusHom.equivLinearMap (Γ := Γ) (Γ' := Γ')).map_zero
  ext q; induction q using Quotient.inductionOn with | h ℓ' =>
  rw [ComplexTorusHom.dual_mk, ComplexTorusHom.zero_apply,
    (dualTorusLattice Γ).orbitRelQuotient_mk_eq_zero_iff]
  have hzero : (0 : ComplexTorusHom Γ Γ').dualLinearMap ℓ' = 0 := by ext v; simp [h0]
  rw [hzero]; exact (dualTorusLattice Γ).zero_mem

/-- Additivity of `ComplexTorusHom.dual`. -/
theorem ComplexTorusHom.dual_add (f₁ f₂ : ComplexTorusHom Γ Γ') :
    (f₁ + f₂).dual = f₁.dual + f₂.dual := by
  have hadd : (f₁ + f₂).liftLinearMap = f₁.liftLinearMap + f₂.liftLinearMap :=
    congrArg Subtype.val ((ComplexTorusHom.equivLinearMap (Γ := Γ) (Γ' := Γ')).map_add f₁ f₂)
  ext q; induction q using Quotient.inductionOn with | h ℓ' =>
  rw [ComplexTorusHom.dual_mk, ComplexTorusHom.add_apply, ComplexTorusHom.dual_mk,
    ComplexTorusHom.dual_mk, ← (dualTorusLattice Γ).orbitRelQuotient_mk_add]
  congr 1; ext v; simp [hadd]

/-- The contravariant dual of a complex torus isogeny is a complex torus isogeny. -/
theorem ComplexTorusHom.IsTorusIsogeny.dual {f : ComplexTorusHom Γ Γ'}
    (hf : TauCeti.IsTorusIsogeny f.toAddMonoidHom) :
    TauCeti.IsTorusIsogeny f.dual.toAddMonoidHom := by
  rw [ComplexTorusHom.isTorusIsogeny_iff_bijective_liftLinearMap,
    ComplexTorusHom.liftLinearMap_dual]
  have hbij := (ComplexTorusHom.isTorusIsogeny_iff_bijective_liftLinearMap f).mp hf
  have : FiniteDimensional ℂ V' := .of_restrictScalars_finite ℝ ℂ V'
  let e : V ≃ₗ[ℂ] V' := LinearEquiv.ofBijective f.liftLinearMap hbij
  let Ainv : V' →L[ℂ] V := e.symm.toContinuousLinearMap
  refine ⟨fun ℓ₁ ℓ₂ h ↦ ContinuousLinearMap.ext fun v' ↦ ?_,
    fun ℓ ↦ ⟨ℓ.comp Ainv, ContinuousLinearMap.ext fun v ↦ ?_⟩⟩
  · obtain ⟨v, rfl⟩ := hbij.2 v'; exact DFunLike.congr_fun h v
  · change ℓ (e.symm (e v)) = ℓ v; rw [e.symm_apply_apply]

variable (Γ) in
/-- Contravariant ring homomorphism into `(ComplexTorusEnd (dualTorusLattice Γ))ᵐᵒᵖ` sending an
endomorphism `f` to `MulOpposite.op f.dual`. -/
def ComplexTorusEnd.dualAntiHom :
    ComplexTorusEnd Γ →+* (ComplexTorusEnd (dualTorusLattice Γ))ᵐᵒᵖ where
  toFun f := MulOpposite.op f.dual
  map_one' := congrArg MulOpposite.op ComplexTorusHom.dual_id
  map_mul' f g := congrArg MulOpposite.op (ComplexTorusHom.dual_comp f g)
  map_zero' := congrArg MulOpposite.op ComplexTorusHom.dual_zero
  map_add' f g := by rw [ComplexTorusHom.dual_add, MulOpposite.op_add]

@[simp] theorem ComplexTorusEnd.unop_dualAntiHom_apply (f : ComplexTorusEnd Γ) :
    MulOpposite.unop (ComplexTorusEnd.dualAntiHom Γ f) = f.dual := by rfl

/-- `ComplexTorusEnd.dualAntiHom Γ` is injective. -/
theorem ComplexTorusEnd.dualAntiHom_injective :
    Injective (ComplexTorusEnd.dualAntiHom Γ) := by
  intro f g h
  have hlin : f.dualLinearMap = g.dualLinearMap := by
    rw [← f.liftLinearMap_dual, ← g.liftLinearMap_dual, MulOpposite.op_injective h]
  apply analyticRep_injective Γ
  ext v; by_contra hne
  let bR := Module.finBasis ℝ V
  have hfun : bR.equivFun (f.liftLinearMap v - g.liftLinearMap v) ≠ 0 :=
    bR.equivFun.map_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hfun
  let ℓ : V →L⋆[ℂ] ℂ := antilinearDualEquivRealDual.symm (bR.coord i)
  have heq : (ℓ (f.liftLinearMap v)).im = (ℓ (g.liftLinearMap v)).im :=
    congrArg Complex.im (DFunLike.congr_fun (DFunLike.congr_fun hlin ℓ) v)
  have hzero : bR.coord i (f.liftLinearMap v - g.liftLinearMap v) = 0 := by
    rw [map_sub, sub_eq_zero]; simpa [ℓ] using heq
  exact hi hzero

end DualHom

section UnitaryCharEquiv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The unitary character `γ ↦ exp(2π i (ℓ γ).im)` on `Γ` attached to `ℓ : V →L⋆[ℂ] ℂ`. -/
def unitaryCharOfAntilinear (Γ : Submodule ℤ V) (ℓ : V →L⋆[ℂ] ℂ) :
    TauCeti.UnitaryCharacterGroup Γ where
  toFun x := Circle.exp (2 * Real.pi * (ℓ (Multiplicative.toAdd x).1).im)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Submodule.coe_add, map_add, Complex.add_im, mul_add, Circle.exp_add]

@[simp, grind =] theorem unitaryCharOfAntilinear_apply (Γ : Submodule ℤ V) (ℓ : V →L⋆[ℂ] ℂ)
    (x : Multiplicative Γ) :
    unitaryCharOfAntilinear Γ ℓ x =
      Circle.exp (2 * Real.pi * (ℓ (Multiplicative.toAdd x).1).im) := by rfl

private lemma unitaryCharOfAntilinear_eq_one_iff {Γ : Submodule ℤ V} {ℓ : V →L⋆[ℂ] ℂ} :
    unitaryCharOfAntilinear Γ ℓ = 1 ↔ ℓ ∈ dualTorusLattice Γ := by
  rw [DFunLike.ext_iff, mem_dualTorusLattice_iff]
  refine ⟨fun h γ hγ ↦ ?_, fun h x ↦ ?_⟩
  · have h1 := h (Multiplicative.ofAdd ⟨γ, hγ⟩)
    simp only [unitaryCharOfAntilinear_apply, toAdd_ofAdd, MonoidHom.one_apply,
      Circle.exp_eq_one] at h1
    obtain ⟨m, hm⟩ := h1
    exact ⟨m, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)⟩
  · obtain ⟨m, hm⟩ := h (Multiplicative.toAdd x).1 (Multiplicative.toAdd x).2
    simp only [unitaryCharOfAntilinear_apply, hm, MonoidHom.one_apply]
    exact Circle.exp_two_pi_mul_int m

private def unitaryCharAddHom (Γ : Submodule ℤ V) :
    (V →L⋆[ℂ] ℂ) →+ Additive (TauCeti.UnitaryCharacterGroup Γ) where
  toFun ℓ := Additive.ofMul (unitaryCharOfAntilinear Γ ℓ)
  map_zero' := Additive.toMul.injective <| MonoidHom.ext fun _ ↦ by simp
  map_add' ℓ₁ ℓ₂ := Additive.toMul.injective <| MonoidHom.ext fun x ↦ by
    change unitaryCharOfAntilinear Γ (ℓ₁ + ℓ₂) x =
      unitaryCharOfAntilinear Γ ℓ₁ x * unitaryCharOfAntilinear Γ ℓ₂ x
    simp [mul_add, Circle.exp_add]

private def dualTorusToUnitaryCharHom (Γ : Submodule ℤ V) :
    DualComplexTorus Γ →+ Additive (TauCeti.UnitaryCharacterGroup Γ) where
  toFun q := Quotient.liftOn q (unitaryCharAddHom Γ) fun ℓ₁ ℓ₂ hrel ↦ by
    have hmem : ℓ₁ - ℓ₂ ∈ dualTorusLattice Γ :=
      (dualTorusLattice Γ).orbitRel_apply_iff_sub_mem.mp hrel
    have h0 : unitaryCharAddHom Γ (ℓ₁ - ℓ₂) = 0 :=
      Additive.toMul.injective (unitaryCharOfAntilinear_eq_one_iff.mpr hmem)
    exact sub_eq_zero.mp ((map_sub (unitaryCharAddHom Γ) ℓ₁ ℓ₂).symm.trans h0)
  map_zero' := by
    rw [← (dualTorusLattice Γ).orbitRelQuotient_mk_zero]; exact map_zero (unitaryCharAddHom Γ)
  map_add' q₁ q₂ := by
    induction q₁ using Quotient.inductionOn with | h ℓ₁ =>
    induction q₂ using Quotient.inductionOn with | h ℓ₂ =>
    rw [← (dualTorusLattice Γ).orbitRelQuotient_mk_add]; exact map_add (unitaryCharAddHom Γ) ℓ₁ ℓ₂

/-- **Unitary character isomorphism for the dual complex torus**: for a full discrete lattice `Γ`
in `V`, `DualComplexTorus Γ` is canonically isomorphic as an additive group to
`Additive (TauCeti.UnitaryCharacterGroup Γ)` via `[ℓ] ↦ (γ ↦ exp(2π i (ℓ γ).im))`. -/
def dualComplexTorusEquivUnitaryChar [FiniteDimensional ℝ V]
    (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    DualComplexTorus Γ ≃+ Additive (TauCeti.UnitaryCharacterGroup Γ) :=
  AddEquiv.ofBijective (dualTorusToUnitaryCharHom Γ)
    ⟨(injective_iff_map_eq_zero _).mpr fun q hq ↦ by
        induction q using Quotient.inductionOn with | h ℓ =>
        exact (dualTorusLattice Γ).orbitRelQuotient_mk_eq_zero_iff.mpr
          (unitaryCharOfAntilinear_eq_one_iff.mp (congrArg Additive.toMul hq)),
      fun χ ↦ by
        have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
        have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
        let b := Module.Free.chooseBasis ℤ Γ
        let bR : Module.Basis _ ℝ V := b.ofZLatticeBasis ℝ Γ
        let θ : _ → ℝ := fun i ↦
          Complex.arg ((Additive.toMul χ) (Multiplicative.ofAdd (b i))) / (2 * Real.pi)
        let ℓ : V →L⋆[ℂ] ℂ := antilinearDualEquivRealDual.symm (bR.constr ℝ θ)
        refine ⟨Quotient.mk (AddAction.orbitRel (dualTorusLattice Γ) (V →L⋆[ℂ] ℂ)) ℓ, ?_⟩
        apply Additive.toMul.injective
        apply MonoidHom.toAdditiveRight.injective
        apply AddMonoidHom.toIntLinearMap_injective
        refine b.ext fun i ↦ ?_
        change Additive.ofMul (unitaryCharOfAntilinear Γ ℓ (Multiplicative.ofAdd (b i))) =
          Additive.ofMul ((Additive.toMul χ) (Multiplicative.ofAdd (b i)))
        congr 1
        have hb : (b i : V) = bR i := (b.ofZLatticeBasis_apply ℝ Γ i).symm
        have hbi : (ℓ (b i).1).im = θ i := by simp [ℓ, hb]
        rw [unitaryCharOfAntilinear_apply, toAdd_ofAdd, hbi]
        dsimp only [θ]
        rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Circle.exp_arg]⟩

@[simp, grind =] theorem dualComplexTorusEquivUnitaryChar_mk [FiniteDimensional ℝ V]
    (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ] (ℓ : V →L⋆[ℂ] ℂ) :
    dualComplexTorusEquivUnitaryChar Γ
      (Quotient.mk (AddAction.orbitRel (dualTorusLattice Γ) (V →L⋆[ℂ] ℂ)) ℓ) =
      Additive.ofMul (unitaryCharOfAntilinear Γ ℓ) := by rfl

end UnitaryCharEquiv

end DualFunctorialityAndCharacters

/-! ### Part 3: Appell–Humbert Picard group, `PicardZero`, Dolbeault bridge, and existence -/

section AppellHumbert

section AlgebraicPicard

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Appell–Humbert datum (`Pic(V / Γ)`)** representing an isomorphism class of holomorphic line
bundles on the complex torus `V / Γ` as a pair `(H, α)` consisting of a conjugate-symmetric
sesquilinear form `chernForm : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` with integer-valued imaginary part on `Γ × Γ`
and a unitary semicharacter `semichar : Γ → Circle` satisfying
`semichar (γ₁ + γ₂) = semichar γ₁ * semichar γ₂ * exp(π i (chernForm γ₁ γ₂).im)`. -/
structure TorusLineBundle (Γ : Submodule ℤ V) where
  /-- The Hermitian first Chern form `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`. -/
  chernForm : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ
  /-- Conjugate symmetry `star (chernForm y x) = chernForm x y`. -/
  conj_symm : ∀ x y : V, star (chernForm y x) = chernForm x y
  /-- Integrality of `(chernForm x y).im` on `Γ × Γ`. -/
  im_int : ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ m : ℤ, (chernForm x y).im = m
  /-- The unitary Appell–Humbert semicharacter `α : Γ → Circle`. -/
  semichar : Γ → Circle
  /-- Semicharacter cocycle law `α(γ₁ + γ₂) = α(γ₁) α(γ₂) exp(π i Im H(γ₁, γ₂))`. -/
  semichar_add : ∀ γ₁ γ₂ : Γ,
    semichar (γ₁ + γ₂) = semichar γ₁ * semichar γ₂ * Circle.exp (Real.pi * (chernForm γ₁.1 γ₂.1).im)

namespace TorusLineBundle

variable {Γ : Submodule ℤ V}

/-- Two Appell–Humbert line bundles coincide iff their Chern forms and semicharacters agree. -/
@[ext] theorem ext {L₁ L₂ : TorusLineBundle Γ} (hH : L₁.chernForm = L₂.chernForm)
    (hα : ∀ γ : Γ, L₁.semichar γ = L₂.semichar γ) : L₁ = L₂ := by
  cases L₁; cases L₂; simp only [mk.injEq]; exact ⟨hH, funext hα⟩

/-- Diagonal imaginary part `(L.chernForm x x).im` vanishes by conjugate symmetry. -/
@[simp] theorem chernForm_self_im (L : TorusLineBundle Γ) (x : V) :
    (L.chernForm x x).im = 0 := by
  have h := congrArg Complex.im (L.conj_symm x x)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

/-- Skew-symmetry `(L.chernForm y x).im = -(L.chernForm x y).im` of the imaginary part. -/
theorem chernForm_im_skew (L : TorusLineBundle Γ) (x y : V) :
    (L.chernForm y x).im = -(L.chernForm x y).im := by
  have h := congrArg Complex.im (L.conj_symm x y)
  simp only [Complex.star_def, Complex.conj_im] at h; linarith

@[simp, grind =] theorem semichar_zero (L : TorusLineBundle Γ) : L.semichar 0 = 1 := by
  have h := L.semichar_add 0 0
  simp only [add_zero, ZeroMemClass.coe_zero, map_zero, Complex.zero_im, mul_zero,
    Circle.exp_zero, mul_one] at h
  exact mul_left_cancel (show L.semichar 0 * L.semichar 0 = L.semichar 0 * 1 by rw [← h, mul_one])

@[simp, grind =] theorem semichar_neg (L : TorusLineBundle Γ) (γ : Γ) :
    L.semichar (-γ) = (L.semichar γ)⁻¹ := by
  have h := L.semichar_add γ (-γ)
  have him0 : (L.chernForm γ.1 (-γ).1).im = 0 := by
    rw [Submodule.coe_neg, map_neg, Complex.neg_im, L.chernForm_self_im, neg_zero]
  rw [add_neg_cancel, semichar_zero, him0, mul_zero, Circle.exp_zero, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- **Appell–Humbert integrality necessity**: if a conjugate-symmetric form `H` admits any map
`α : Γ → Circle` satisfying the Appell–Humbert semicharacter identity, then `(H x y).im` is
necessarily integer-valued on `Γ × Γ`. -/
theorem exists_int_im_of_semichar_add {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hconj : ∀ x y : V, star (H y x) = H x y) {α : Γ → Circle}
    (hα : ∀ γ₁ γ₂ : Γ, α (γ₁ + γ₂) = α γ₁ * α γ₂ * Circle.exp (Real.pi * (H γ₁.1 γ₂.1).im)) :
    ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ m : ℤ, (H x y).im = m := by
  intro x hx y hy
  have h12 := hα ⟨x, hx⟩ ⟨y, hy⟩
  have h21 := hα ⟨y, hy⟩ ⟨x, hx⟩
  rw [add_comm (⟨y, hy⟩ : Γ) ⟨x, hx⟩, mul_comm (α ⟨y, hy⟩) (α ⟨x, hx⟩), h12] at h21
  have hexp : Circle.exp (Real.pi * (H x y).im) = Circle.exp (Real.pi * (H y x).im) :=
    mul_left_cancel h21
  have hskew : (H y x).im = -(H x y).im := by
    have hc := congrArg Complex.im (hconj x y)
    simp only [Complex.star_def, Complex.conj_im] at hc; linarith
  rw [hskew, mul_neg, Circle.exp_eq_exp] at hexp
  obtain ⟨m, hm⟩ := hexp
  exact ⟨m, mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)⟩

/-- Trivial holomorphic line bundle `𝒪_{V / Γ}` (`chernForm = 0`, `semichar = 1`). -/
instance : One (TorusLineBundle Γ) where
  one :=
    { chernForm := 0
      conj_symm := fun _ _ ↦ by simp
      im_int := fun _ _ _ _ ↦ ⟨0, by simp⟩
      semichar := fun _ ↦ 1
      semichar_add := fun _ _ ↦ by simp }

/-- Tensor product `L₁ ⊗ L₂` of Appell–Humbert line bundles. -/
instance : Mul (TorusLineBundle Γ) where
  mul L₁ L₂ :=
    { chernForm := L₁.chernForm + L₂.chernForm
      conj_symm := fun x y ↦ by simp [L₁.conj_symm x y, L₂.conj_symm x y]
      im_int := fun x hx y hy ↦ by
        obtain ⟨m₁, hm₁⟩ := L₁.im_int x hx y hy; obtain ⟨m₂, hm₂⟩ := L₂.im_int x hx y hy
        exact ⟨m₁ + m₂, by simp [hm₁, hm₂]⟩
      semichar := fun γ ↦ L₁.semichar γ * L₂.semichar γ
      semichar_add := fun γ₁ γ₂ ↦ by
        rw [L₁.semichar_add, L₂.semichar_add]
        simp only [LinearMap.add_apply, Complex.add_im, mul_add, Circle.exp_add]; ac_rfl }

/-- Dual holomorphic line bundle `L⁻¹` (`chernForm = -L.chernForm`, `semichar = L.semichar⁻¹`). -/
instance : Inv (TorusLineBundle Γ) where
  inv L :=
    { chernForm := -L.chernForm
      conj_symm := fun x y ↦ by simp [L.conj_symm x y]
      im_int := fun x hx y hy ↦ by
        obtain ⟨m, hm⟩ := L.im_int x hx y hy; exact ⟨-m, by simp [hm]⟩
      semichar := fun γ ↦ (L.semichar γ)⁻¹
      semichar_add := fun γ₁ γ₂ ↦ by
        rw [L.semichar_add]
        simp only [LinearMap.neg_apply, Complex.neg_im, mul_neg, Circle.exp_neg, mul_inv] }

@[simp, grind =] theorem one_chernForm : (1 : TorusLineBundle Γ).chernForm = 0 := by rfl
@[simp, grind =] theorem one_semichar (γ : Γ) : (1 : TorusLineBundle Γ).semichar γ = 1 := by rfl
@[simp, grind =] theorem mul_chernForm (L₁ L₂ : TorusLineBundle Γ) :
    (L₁ * L₂).chernForm = L₁.chernForm + L₂.chernForm := by rfl
@[simp, grind =] theorem mul_semichar (L₁ L₂ : TorusLineBundle Γ) (γ : Γ) :
    (L₁ * L₂).semichar γ = L₁.semichar γ * L₂.semichar γ := by rfl
@[simp, grind =] theorem inv_chernForm (L : TorusLineBundle Γ) :
    L⁻¹.chernForm = -L.chernForm := by rfl
@[simp, grind =] theorem inv_semichar (L : TorusLineBundle Γ) (γ : Γ) :
    L⁻¹.semichar γ = (L.semichar γ)⁻¹ := by rfl

/-- Commutative Picard group structure on `TorusLineBundle Γ` under tensor product. -/
instance instCommGroup : CommGroup (TorusLineBundle Γ) where
  mul_assoc _ _ _ := ext (add_assoc _ _ _) fun _ ↦ mul_assoc _ _ _
  one_mul _ := ext (zero_add _) fun _ ↦ one_mul _
  mul_one _ := ext (add_zero _) fun _ ↦ mul_one _
  inv_mul_cancel _ := ext (neg_add_cancel _) fun _ ↦ inv_mul_cancel _
  mul_comm _ _ := ext (add_comm _ _) fun _ ↦ mul_comm _ _

@[simp, grind =] theorem div_chernForm (L₁ L₂ : TorusLineBundle Γ) :
    (L₁ / L₂).chernForm = L₁.chernForm - L₂.chernForm := by
  rw [div_eq_mul_inv, mul_chernForm, inv_chernForm, sub_eq_add_neg]
@[simp, grind =] theorem div_semichar (L₁ L₂ : TorusLineBundle Γ) (γ : Γ) :
    (L₁ / L₂).semichar γ = L₁.semichar γ / L₂.semichar γ := by
  rw [div_eq_mul_inv, mul_semichar, inv_semichar, div_eq_mul_inv]
@[simp, grind =] theorem pow_chernForm (L : TorusLineBundle Γ) (n : ℕ) :
    (L ^ n).chernForm = n • L.chernForm := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, mul_chernForm, ih, succ_nsmul]
@[simp, grind =] theorem zpow_chernForm (L : TorusLineBundle Γ) (k : ℤ) :
    (L ^ k).chernForm = k • L.chernForm := by
  cases k with | ofNat n => simp | negSucc n => simp [negSucc_zsmul]

private def evalSemicharHom (γ : Γ) : TorusLineBundle Γ →* Circle where
  toFun L := L.semichar γ
  map_one' := one_semichar γ
  map_mul' L₁ L₂ := mul_semichar L₁ L₂ γ

@[simp, grind =] theorem pow_semichar (L : TorusLineBundle Γ) (n : ℕ) (γ : Γ) :
    (L ^ n).semichar γ = L.semichar γ ^ n := (evalSemicharHom γ).map_pow L n
@[simp, grind =] theorem zpow_semichar (L : TorusLineBundle Γ) (k : ℤ) (γ : Γ) :
    (L ^ k).semichar γ = L.semichar γ ^ k := (evalSemicharHom γ).map_zpow L k

end TorusLineBundle

/-- The first Chern homomorphism `c₁ : TorusLineBundle Γ →* Multiplicative (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)`. -/
def firstChernHom (Γ : Submodule ℤ V) :
    TorusLineBundle Γ →* Multiplicative (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) where
  toFun L := Multiplicative.ofAdd L.chernForm
  map_one' := by simp
  map_mul' _ _ := by simp [ofAdd_add]

/-- Definitional formula for `firstChernHom`. -/
theorem firstChernHom_def (Γ : Submodule ℤ V) (L : TorusLineBundle Γ) :
    firstChernHom Γ L = Multiplicative.ofAdd L.chernForm := by rfl
@[simp, grind =] theorem toAdd_firstChernHom_apply (Γ : Submodule ℤ V) (L : TorusLineBundle Γ) :
    Multiplicative.toAdd (firstChernHom Γ L) = L.chernForm := by rfl

/-- Additive form of the first Chern homomorphism
`Additive (TorusLineBundle Γ) →+ (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ)`. -/
def firstChernAddHom (Γ : Submodule ℤ V) :
    Additive (TorusLineBundle Γ) →+ (V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :=
  (firstChernHom Γ).toAdditiveLeft
@[simp, grind =] theorem firstChernAddHom_apply (Γ : Submodule ℤ V)
    (L : Additive (TorusLineBundle Γ)) :
    firstChernAddHom Γ L = (Additive.toMul L).chernForm := by rfl

/-- The flat Picard subgroup `Pic⁰(V / Γ) = ker(firstChernHom Γ)` of topologically trivial
holomorphic line bundles (`L.chernForm = 0`). -/
def PicardZero (Γ : Submodule ℤ V) : Subgroup (TorusLineBundle Γ) := (firstChernHom Γ).ker
/-- Definitional characterization of `PicardZero Γ` as `(firstChernHom Γ).ker`. -/
theorem picardZero_def (Γ : Submodule ℤ V) : PicardZero Γ = (firstChernHom Γ).ker := by rfl
@[simp, grind =] theorem mem_picardZero_iff {Γ : Submodule ℤ V} {L : TorusLineBundle Γ} :
    L ∈ PicardZero Γ ↔ L.chernForm = 0 := by
  rw [picardZero_def, MonoidHom.mem_ker, firstChernHom_def, ofAdd_eq_one]

/-- Canonical group isomorphism `PicardZero Γ ≃* TauCeti.UnitaryCharacterGroup Γ` identifying flat
line bundles `(0, α)` with unitary characters of `Γ`. -/
def picardZeroEquivUnitaryChar (Γ : Submodule ℤ V) :
    PicardZero Γ ≃* TauCeti.UnitaryCharacterGroup Γ where
  toFun L :=
    { toFun := fun x ↦ L.1.semichar (Multiplicative.toAdd x)
      map_one' := L.1.semichar_zero
      map_mul' := fun x y ↦ by
        have hH : L.1.chernForm = 0 := mem_picardZero_iff.mp L.2
        have h := L.1.semichar_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
        rw [hH] at h; simpa using h }
  invFun χ :=
    ⟨{ chernForm := 0
       conj_symm := fun _ _ ↦ by simp
       im_int := fun _ _ _ _ ↦ ⟨0, by simp⟩
       semichar := fun γ ↦ χ (Multiplicative.ofAdd γ)
       semichar_add := fun γ₁ γ₂ ↦ by simp [ofAdd_add, map_mul] },
      mem_picardZero_iff.mpr rfl⟩
  left_inv L := Subtype.ext <| TorusLineBundle.ext (mem_picardZero_iff.mp L.2).symm fun _ ↦ rfl
  right_inv _ := MonoidHom.ext fun _ ↦ rfl
  map_mul' _ _ := MonoidHom.ext fun _ ↦ rfl

@[simp, grind =] theorem picardZeroEquivUnitaryChar_apply {Γ : Submodule ℤ V}
    (L : PicardZero Γ) (x : Multiplicative Γ) :
    picardZeroEquivUnitaryChar Γ L x = L.1.semichar (Multiplicative.toAdd x) := by rfl
@[simp, grind =] theorem picardZeroEquivUnitaryChar_symm_chernForm {Γ : Submodule ℤ V}
    (χ : TauCeti.UnitaryCharacterGroup Γ) :
    ((picardZeroEquivUnitaryChar Γ).symm χ : TorusLineBundle Γ).chernForm = 0 := by rfl
@[simp, grind =] theorem picardZeroEquivUnitaryChar_symm_semichar {Γ : Submodule ℤ V}
    (χ : TauCeti.UnitaryCharacterGroup Γ) (γ : Γ) :
    ((picardZeroEquivUnitaryChar Γ).symm χ : TorusLineBundle Γ).semichar γ =
      χ (Multiplicative.ofAdd γ) := by rfl

end AlgebraicPicard

section VecDelBarHelpers

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Chain rule for `vecDelBar` composed with `Complex.exp`. -/
theorem vecDelBar_cexp {u : V → ℂ} {z : V} (hu : DifferentiableAt ℝ u z) (w : V) :
    vecDelBar (fun x ↦ Complex.exp (u x)) z w = Complex.exp (u z) * vecDelBar u z w := by
  have hf : fderiv ℝ (fun x ↦ Complex.exp (u x)) z = Complex.exp (u z) • fderiv ℝ u z :=
    hu.hasFDerivAt.cexp.fderiv
  rw [vecDelBar_def, vecDelBar_def, hf]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- The conjugate-Wirtinger `(0, 1)`-derivative of a continuous antilinear functional `ℓ` is `ℓ`
itself at every basepoint. -/
@[simp] theorem vecDelBar_antilinear (ℓ : V →L⋆[ℂ] ℂ) (z w : V) :
    vecDelBar (fun x ↦ ℓ x) z w = ℓ w := by
  have hf : fderiv ℝ (fun x ↦ ℓ x) z = toRealCLM ℓ := (toRealCLM ℓ).hasFDerivAt.fderiv
  rw [vecDelBar_def, hf]
  change (1 / 2 : ℂ) * (ℓ w + Complex.I * ℓ (Complex.I • w)) = ℓ w
  rw [ℓ.map_smulₛₗ, starRingEnd_apply, Complex.star_def, Complex.conj_I, smul_eq_mul]
  linear_combination -(1 / 2 : ℂ) * (ℓ w) * Complex.I_sq

/-- For any continuous antilinear functional `ℓ : V →L⋆[ℂ] ℂ`, the purely imaginary function
`x ↦ 2 * I * (ℓ x).im` (`= ℓ x - conj (ℓ x)`) has `vecDelBar` equal to `ℓ`. -/
theorem vecDelBar_two_I_mul_im (ℓ : V →L⋆[ℂ] ℂ) (z w : V) :
    vecDelBar (fun x ↦ 2 * Complex.I * ((ℓ x).im : ℂ)) z w = ℓ w := by
  let h : V →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun x ↦ conj (ℓ x)
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun c x ↦ by rw [ℓ.map_smulₛₗ]; simp }
      cont := Complex.continuous_conj.comp ℓ.continuous }
  have hf_h : fderiv ℝ (fun x ↦ h x) z = h.restrictScalars ℝ :=
    (h.restrictScalars ℝ).hasFDerivAt.fderiv
  have hdel_h : vecDelBar (fun x ↦ h x) z w = 0 := by
    rw [vecDelBar_def, hf_h]
    change (1 / 2 : ℂ) * (h w + Complex.I * h (Complex.I • w)) = 0
    rw [h.map_smul, smul_eq_mul]
    linear_combination (1 / 2 : ℂ) * (h w) * Complex.I_sq
  have hsub : (fun x ↦ 2 * Complex.I * ((ℓ x).im : ℂ)) = fun x ↦ ℓ x - h x := by
    ext x; change 2 * Complex.I * ((ℓ x).im : ℂ) = ℓ x - conj (ℓ x)
    exact Complex.ext (by simp) (by simp; ring)
  have hf : fderiv ℝ (fun x ↦ ℓ x - h x) z =
      fderiv ℝ (fun x ↦ ℓ x) z - fderiv ℝ (fun x ↦ h x) z :=
    fderiv_sub (toRealCLM ℓ).differentiableAt (h.restrictScalars ℝ).differentiableAt
  rw [hsub, vecDelBar_def, hf]
  simp only [sub_apply]
  have hlin : (1 / 2 : ℂ) * (fderiv ℝ (fun x ↦ ℓ x) z w - fderiv ℝ (fun x ↦ h x) z w +
      Complex.I * (fderiv ℝ (fun x ↦ ℓ x) z (Complex.I • w) -
        fderiv ℝ (fun x ↦ h x) z (Complex.I • w))) =
      vecDelBar (fun x ↦ ℓ x) z w - vecDelBar (fun x ↦ h x) z w := by
    rw [vecDelBar_def, vecDelBar_def]; ring
  rw [hlin, vecDelBar_antilinear, hdel_h, sub_zero]

end VecDelBarHelpers

section AnalyticPicardZeroAndDolbeault

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- **Canonical dual-torus / `Pic⁰` isomorphism**: `DualComplexTorus Γ` is additively isomorphic to
`Additive (PicardZero Γ)`, sending `[ℓ]` to the flat line bundle with semicharacter
`γ ↦ exp(2π i (ℓ γ).im)`. -/
def dualComplexTorusEquivPicardZero :
    DualComplexTorus Γ ≃+ Additive (PicardZero Γ) :=
  (dualComplexTorusEquivUnitaryChar Γ).trans (picardZeroEquivUnitaryChar Γ).symm.toAdditive

/-- Definitional composition of `dualComplexTorusEquivPicardZero`. -/
theorem dualComplexTorusEquivPicardZero_def :
    dualComplexTorusEquivPicardZero Γ =
      (dualComplexTorusEquivUnitaryChar Γ).trans
        (picardZeroEquivUnitaryChar Γ).symm.toAdditive := by rfl

@[simp, grind =] theorem dualComplexTorusEquivPicardZero_mk_chernForm (ℓ : V →L⋆[ℂ] ℂ) :
    ((Additive.toMul (dualComplexTorusEquivPicardZero Γ
      (Quotient.mk (AddAction.orbitRel (dualTorusLattice Γ) (V →L⋆[ℂ] ℂ)) ℓ)) :
        PicardZero Γ) : TorusLineBundle Γ).chernForm = 0 := by rfl

@[simp, grind =] theorem dualComplexTorusEquivPicardZero_mk_semichar (ℓ : V →L⋆[ℂ] ℂ) (γ : Γ) :
    ((Additive.toMul (dualComplexTorusEquivPicardZero Γ
      (Quotient.mk (AddAction.orbitRel (dualTorusLattice Γ) (V →L⋆[ℂ] ℂ)) ℓ)) :
        PicardZero Γ) : TorusLineBundle Γ).semichar γ =
      Circle.exp (2 * Real.pi * (ℓ γ.1).im) := by rfl

/-- **Dolbeault `∂̄`-gauge bridge to `PicardZero Γ`**: every smooth `Γ`-periodic `∂̄`-closed
`(0, 1)`-form `η : V → (V →ₗ⋆[ℂ] ℂ)` is gauged by a smooth nowhere-vanishing `Γ`-periodic function
`g = exp(-u)` (`η + ∂̄g / g = ℓ`) to a constant continuous antilinear functional `ℓ : V →L⋆[ℂ] ℂ`,
and admits a global smooth nowhere-vanishing `(∂̄ + η)`-holomorphic section `s : V → ℂ`
(`∂̄s + η s = 0`) whose lattice periods are the unitary character of
`dualComplexTorusEquivPicardZero Γ [-(π⁻¹ • ℓ)] ∈ PicardZero Γ`. -/
theorem exists_gauge_const_antilinear_of_periodic_closed
    {η : V → V →ₗ⋆[ℂ] ℂ}
    (hSmooth : ∀ w, ContDiff ℝ ∞ fun z ↦ η z w)
    (hPer : ∀ z, ∀ γ ∈ Γ, η (z + γ) = η z)
    (hClosed : ∀ z u w, vecDelBar (fun y ↦ η y w) z u = vecDelBar (fun y ↦ η y u) z w) :
    ∃ (ℓ : V →L⋆[ℂ] ℂ) (g s : V → ℂ),
      ContDiff ℝ ∞ g ∧ (∀ z, g z ≠ 0) ∧ (∀ z, ∀ γ ∈ Γ, g (z + γ) = g z) ∧
      (∀ z w, η z w + vecDelBar g z w / g z = ℓ w) ∧
      ContDiff ℝ ∞ s ∧ (∀ z, s z ≠ 0) ∧ (∀ z w, vecDelBar s z w + η z w * s z = 0) ∧
      (∀ z (γ : Γ), s (z + γ.1) =
        (((Additive.toMul (dualComplexTorusEquivPicardZero Γ
          (Quotient.mk (AddAction.orbitRel (dualTorusLattice Γ) (V →L⋆[ℂ] ℂ))
            (-(Real.pi⁻¹ • ℓ)))) : PicardZero Γ) : TorusLineBundle Γ).semichar γ : ℂ) * s z) := by
  obtain ⟨ℓ₀, u, huSmooth, huPer, hη⟩ :=
    exists_eq_const_add_vecDelBar_of_periodic_closed (Γ := Γ) hSmooth hPer hClosed
  let ℓ : V →L⋆[ℂ] ℂ := antilinearDualEquiv ℓ₀
  let g : V → ℂ := fun z ↦ Complex.exp (-u z)
  let F : V → ℂ := fun z ↦ 2 * Complex.I * ((ℓ z).im : ℂ)
  let s : V → ℂ := fun z ↦ Complex.exp (-u z - F z)
  have huDiff : Differentiable ℝ u := huSmooth.differentiable (by simp)
  have hFSmooth : ContDiff ℝ ∞ F :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (Complex.imCLM.contDiff.comp (toRealCLM ℓ).contDiff))
  have hFDiff : Differentiable ℝ F := hFSmooth.differentiable (by simp)
  have hdel_neg_u (z w : V) : vecDelBar (fun x ↦ -u x) z w = -vecDelBar u z w := by
    rw [vecDelBar_def, vecDelBar_def, show (fun x : V ↦ -u x) = -u from rfl, fderiv_neg]
    simp only [neg_apply]; ring
  refine ⟨ℓ, g, s, huSmooth.neg.cexp, fun _ ↦ Complex.exp_ne_zero _,
    fun z γ hγ ↦ by simp [g, huPer z γ hγ], fun z w ↦ ?_, (huSmooth.neg.sub hFSmooth).cexp,
    fun _ ↦ Complex.exp_ne_zero _, fun z w ↦ ?_, fun z γ ↦ ?_⟩
  · have hdelg : vecDelBar g z w = g z * (-vecDelBar u z w) := by
      rw [show g = fun x ↦ Complex.exp (-u x) from rfl,
        vecDelBar_cexp (u := fun x ↦ -u x) (huDiff z).neg w, hdel_neg_u]
    rw [hdelg, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), hη z w]
    change ℓ w + vecDelBar u z w + -vecDelBar u z w = ℓ w; ring
  · have hdels : vecDelBar s z w = s z * (-vecDelBar u z w - ℓ w) := by
      rw [show s = fun x ↦ Complex.exp (-u x - F x) from rfl,
        vecDelBar_cexp (u := fun x ↦ -u x - F x) ((huDiff z).neg.sub (hFDiff z)) w]
      congr 1
      have hf_neg : DifferentiableAt ℝ (fun x ↦ -u x) z := (huDiff z).neg
      rw [vecDelBar_def, show (fun x : V ↦ -u x - F x) = (fun x ↦ -u x) - F from rfl,
        fderiv_sub hf_neg (hFDiff z)]
      simp only [sub_apply]
      have hlin : (1 / 2 : ℂ) * (fderiv ℝ (fun x ↦ -u x) z w - fderiv ℝ F z w +
          Complex.I * (fderiv ℝ (fun x ↦ -u x) z (Complex.I • w) -
            fderiv ℝ F z (Complex.I • w))) =
          vecDelBar (fun x ↦ -u x) z w - vecDelBar F z w := by
        rw [vecDelBar_def, vecDelBar_def]; ring
      rw [hlin, hdel_neg_u, vecDelBar_two_I_mul_im ℓ z w]
    rw [hdels, hη z w]
    change s z * (-vecDelBar u z w - ℓ w) + (ℓ w + vecDelBar u z w) * s z = 0; ring
  · rw [dualComplexTorusEquivPicardZero_mk_semichar, Circle.coe_exp]
    have him : ((-(Real.pi⁻¹ • ℓ)) γ.1).im = -Real.pi⁻¹ * (ℓ γ.1).im := by simp [neg_mul]
    have hexp_arg : ((2 * Real.pi * ((-(Real.pi⁻¹ • ℓ)) γ.1).im : ℝ) : ℂ) * Complex.I = -F γ.1 := by
      rw [him, show 2 * Real.pi * (-Real.pi⁻¹ * (ℓ γ.1).im) = -2 * (ℓ γ.1).im by
        field_simp [Real.pi_ne_zero]]
      dsimp only [F]; push_cast; ring
    have hFadd : F (z + γ.1) = F z + F γ.1 := by
      dsimp only [F]; rw [map_add, Complex.add_im, Complex.ofReal_add]; ring
    dsimp only [s]
    rw [huPer z γ.1 γ.2, hFadd, hexp_arg, ← Complex.exp_add]; congr 1; ring

end AnalyticPicardZeroAndDolbeault

section ExistenceOfLineBundle

/-- **Appell–Humbert surjectivity (`c₁` onto integer-valued Hermitian forms)**: on any complex
space `V` with a finitely generated free `ℤ`-submodule `Γ`, every conjugate-symmetric form
`H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ` whose imaginary part is integer-valued on `Γ × Γ` is `L.chernForm` for
some `L : TorusLineBundle Γ`. -/
theorem exists_torusLineBundle_of_conj_symm_im_int
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Γ : Submodule ℤ V} [Module.Finite ℤ Γ] [Module.Free ℤ Γ]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hconj : ∀ x y : V, star (H y x) = H x y)
    (him : ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ m : ℤ, (H x y).im = m) :
    ∃ L : TorusLineBundle Γ, L.chernForm = H := by
  let n := Module.finrank ℤ Γ
  let b : Module.Basis (Fin n) ℤ Γ := Module.finBasis ℤ Γ
  let Eij : Fin n → Fin n → ℤ := fun i j ↦ (him (b i).1 (b i).2 (b j).1 (b j).2).choose
  have hEij (i j : Fin n) : (Eij i j : ℝ) = (H (b i).1 (b j).1).im :=
    (him (b i).1 (b i).2 (b j).1 (b j).2).choose_spec.symm
  have hskew (x y : V) : (H y x).im = -(H x y).im := by
    have hc := congrArg Complex.im (hconj x y)
    simp only [Complex.star_def, Complex.conj_im] at hc; linarith
  have hEij_skew (i j : Fin n) : Eij j i = -Eij i j :=
    Int.cast_injective (α := ℝ) (by rw [hEij, Int.cast_neg, hEij, hskew])
  have hEij_diag (i : Fin n) : Eij i i = 0 := by have := hEij_skew i i; omega
  let B₀ : Γ → Γ → ℤ := fun x y ↦
    ∑ i : Fin n, ∑ j : Fin n, if i < j then b.repr x i * b.repr y j * Eij i j else 0
  have hB₀_add_left (x₁ x₂ y : Γ) : B₀ (x₁ + x₂) y = B₀ x₁ y + B₀ x₂ y := by
    dsimp only [B₀]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs; · simp only [map_add, Finsupp.coe_add, Pi.add_apply]; ring
    · simp
  have hB₀_add_right (x y₁ y₂ : Γ) : B₀ x (y₁ + y₂) = B₀ x y₁ + B₀ x y₂ := by
    dsimp only [B₀]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs; · simp only [map_add, Finsupp.coe_add, Pi.add_apply]; ring
    · simp
  have hB₀_alt (x y : Γ) : (B₀ x y : ℝ) - (B₀ y x : ℝ) = (H x.1 y.1).im := by
    have hswap : B₀ y x =
        ∑ i : Fin n, ∑ j : Fin n, if j < i then -(b.repr x i * b.repr y j * Eij i j) else 0 := by
      dsimp only [B₀]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hji; · rw [hEij_skew j i]; ring
      · rfl
    have hdiff : B₀ x y - B₀ y x =
        ∑ i : Fin n, ∑ j : Fin n, b.repr x i * b.repr y j * Eij i j := by
      rw [hswap, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, asymm hij]
      · simp [hEij_diag i]
      · simp [hji, asymm hji]
    have hcast : (B₀ x y : ℝ) - (B₀ y x : ℝ) = ((B₀ x y - B₀ y x : ℤ) : ℝ) := by push_cast; rfl
    rw [hcast, hdiff]; push_cast
    simp_rw [hEij, ← hermitianImForm_apply]
    have hcoe (u : Γ) : (u : V) = ∑ i : Fin n, (b.repr u i : ℝ) • (b i : V) := by
      have h1 := congrArg (Γ.subtype : Γ → V) (b.sum_repr u).symm
      rw [map_sum] at h1
      refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [Submodule.coe_subtype, Submodule.coe_smul_of_tower, Int.cast_smul_eq_zsmul]
    conv_rhs => rw [hcoe x, hcoe y]
    rw [map_sum (hermitianImForm H), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨{
    chernForm := H
    conj_symm := hconj
    im_int := him
    semichar := fun γ ↦ Circle.exp (Real.pi * (B₀ γ γ : ℝ))
    semichar_add := fun γ₁ γ₂ ↦ ?_ }, rfl⟩
  have hexpand : B₀ (γ₁ + γ₂) (γ₁ + γ₂) =
      B₀ γ₁ γ₁ + B₀ γ₂ γ₂ + (B₀ γ₁ γ₂ - B₀ γ₂ γ₁) + 2 * B₀ γ₂ γ₁ := by
    rw [hB₀_add_left, hB₀_add_right, hB₀_add_right]; ring
  have hreal : Real.pi * (B₀ (γ₁ + γ₂) (γ₁ + γ₂) : ℝ) =
      Real.pi * (B₀ γ₁ γ₁ : ℝ) + Real.pi * (B₀ γ₂ γ₂ : ℝ) +
        Real.pi * (H γ₁.1 γ₂.1).im + (B₀ γ₂ γ₁ : ℝ) * (2 * Real.pi) := by
    have halt := hB₀_alt γ₁ γ₂
    rw [hexpand]; push_cast; linear_combination Real.pi * halt
  rw [hreal, Circle.exp_add, Circle.exp_add, Circle.exp_add,
    Circle.exp_int_mul_two_pi (B₀ γ₂ γ₁), mul_one]

/-- **Existence of Polarizing Line Bundle**: for every Hermitian polarization `H` on `(V, Γ)`,
there exists a holomorphic line bundle `L : TorusLineBundle Γ` with `L.chernForm = H`. -/
theorem exists_torusLineBundle_of_isHermitianPolarization
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianPolarization Γ H) :
    ∃ L : TorusLineBundle Γ, L.chernForm = H := by
  have : Module.Finite ℤ Γ := ZLattice.module_finite ℝ Γ
  have : Module.Free ℤ Γ := ZLattice.module_free ℝ Γ
  exact exists_torusLineBundle_of_conj_symm_im_int hH.isHermitianMetric.conj_symm
    fun _ hx _ hy ↦ hH.exists_int_im hx hy

end ExistenceOfLineBundle

end AppellHumbert

/-! ### Part 4: Translation pullback, Theorem of the Square, and principal polarization maps -/

section TranslationAndPolarizationMap

section AlgebraicTranslation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Γ : Submodule ℤ V}

private def translateLineBundleVec (v : V) (L : TorusLineBundle Γ) : TorusLineBundle Γ where
  chernForm := L.chernForm
  conj_symm := L.conj_symm
  im_int := L.im_int
  semichar γ := L.semichar γ * Circle.exp (2 * Real.pi * (L.chernForm v γ.1).im)
  semichar_add γ₁ γ₂ := by
    rw [L.semichar_add]
    have hadd : 2 * Real.pi * (L.chernForm v (γ₁ + γ₂).1).im =
        2 * Real.pi * (L.chernForm v γ₁.1).im + 2 * Real.pi * (L.chernForm v γ₂.1).im := by
      simp only [Submodule.coe_add, map_add, Complex.add_im]; ring
    rw [hadd, Circle.exp_add]; ac_rfl

/-- Pullback `T_x^* L` of an Appell–Humbert line bundle `L : TorusLineBundle Γ` along translation
by `x ∈ V / Γ`, shifting `L.semichar γ` by `exp(2π i (L.chernForm v γ).im)` for `x = [v]`. -/
def translateLineBundle (x : AddAction.orbitRel.Quotient Γ V) (L : TorusLineBundle Γ) :
    TorusLineBundle Γ :=
  Quotient.liftOn x (fun v ↦ translateLineBundleVec v L) fun v₁ v₂ hrel ↦ by
    have hmem : v₁ - v₂ ∈ Γ := Γ.orbitRel_apply_iff_sub_mem.mp hrel
    refine TorusLineBundle.ext rfl fun γ ↦ ?_
    dsimp only [translateLineBundleVec]; congr 1
    obtain ⟨m, hm⟩ := L.im_int (v₁ - v₂) hmem γ.1 γ.2
    have hdecomp : 2 * Real.pi * (L.chernForm v₁ γ.1).im =
        2 * Real.pi * (L.chernForm v₂ γ.1).im + (m : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [(add_sub_cancel v₂ v₁).symm]
      simp only [map_add, LinearMap.add_apply, Complex.add_im, hm]; ring
    rw [hdecomp, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

@[simp, grind =] theorem translateLineBundle_mk_semichar (v : V) (L : TorusLineBundle Γ) (γ : Γ) :
    (translateLineBundle (Quotient.mk (AddAction.orbitRel Γ V) v) L).semichar γ =
      L.semichar γ * Circle.exp (2 * Real.pi * (L.chernForm v γ.1).im) := by rfl
@[simp, grind =] theorem translateLineBundle_chernForm (x : AddAction.orbitRel.Quotient Γ V)
    (L : TorusLineBundle Γ) :
    (translateLineBundle x L).chernForm = L.chernForm := by
  induction x using Quotient.inductionOn; rfl
@[simp] theorem translateLineBundle_zero (L : TorusLineBundle Γ) :
    translateLineBundle (0 : AddAction.orbitRel.Quotient Γ V) L = L := by
  rw [← Γ.orbitRelQuotient_mk_zero]
  refine TorusLineBundle.ext rfl fun γ ↦ ?_; rw [translateLineBundle_mk_semichar]; simp

/-- Translation action law `translateLineBundle (x + y) L = translateLineBundle x
(translateLineBundle y L)`. -/
theorem translateLineBundle_add (x y : AddAction.orbitRel.Quotient Γ V) (L : TorusLineBundle Γ) :
    translateLineBundle (x + y) L = translateLineBundle x (translateLineBundle y L) := by
  induction x using Quotient.inductionOn with | h v =>
  induction y using Quotient.inductionOn with | h w =>
  rw [← Γ.orbitRelQuotient_mk_add]
  refine TorusLineBundle.ext (by simp) fun γ ↦ ?_
  simp only [translateLineBundle_mk_semichar, translateLineBundle_chernForm, map_add,
    LinearMap.add_apply, Complex.add_im, mul_add, Circle.exp_add]; ac_rfl

theorem translateLineBundle_one (x : AddAction.orbitRel.Quotient Γ V) :
    translateLineBundle x (1 : TorusLineBundle Γ) = 1 := by
  induction x using Quotient.inductionOn with | h v =>
  exact TorusLineBundle.ext rfl fun γ ↦ by simp

/-- Translation pullback distributes over tensor product of line bundles. -/
theorem translateLineBundle_mul (x : AddAction.orbitRel.Quotient Γ V)
    (L₁ L₂ : TorusLineBundle Γ) :
    translateLineBundle x (L₁ * L₂) = translateLineBundle x L₁ * translateLineBundle x L₂ := by
  induction x using Quotient.inductionOn with | h v =>
  refine TorusLineBundle.ext rfl fun γ ↦ ?_
  simp only [translateLineBundle_mk_semichar, TorusLineBundle.mul_semichar,
    TorusLineBundle.mul_chernForm, LinearMap.add_apply, Complex.add_im, mul_add, Circle.exp_add]
  ac_rfl

/-- Translation pullback commutes with dualizing a line bundle. -/
theorem translateLineBundle_inv (x : AddAction.orbitRel.Quotient Γ V) (L : TorusLineBundle Γ) :
    translateLineBundle x L⁻¹ = (translateLineBundle x L)⁻¹ := by
  induction x using Quotient.inductionOn with | h v =>
  refine TorusLineBundle.ext rfl fun γ ↦ ?_
  simp only [translateLineBundle_mk_semichar, TorusLineBundle.inv_semichar,
    TorusLineBundle.inv_chernForm, LinearMap.neg_apply, Complex.neg_im, mul_neg, Circle.exp_neg,
    mul_inv]

/-- Every flat line bundle `L ∈ PicardZero Γ` is translation-invariant (`T_x^* L = L`). -/
@[simp] theorem translateLineBundle_eq_self_of_mem_picardZero {L : TorusLineBundle Γ}
    (hL : L ∈ PicardZero Γ) (x : AddAction.orbitRel.Quotient Γ V) :
    translateLineBundle x L = L := by
  induction x using Quotient.inductionOn with | h v =>
  have hH : L.chernForm = 0 := mem_picardZero_iff.mp hL
  exact TorusLineBundle.ext rfl fun γ ↦ by simp [hH]

/-- **Theorem of the Square**: for every `L : TorusLineBundle Γ` and `x, y ∈ V / Γ`,
`T_{x + y}^* L ⊗ L⁻¹ = (T_x^* L ⊗ L⁻¹) ⊗ (T_y^* L ⊗ L⁻¹)`. -/
theorem translateLineBundle_add_mul_inv (x y : AddAction.orbitRel.Quotient Γ V)
    (L : TorusLineBundle Γ) :
    translateLineBundle (x + y) L * L⁻¹ =
      (translateLineBundle x L * L⁻¹) * (translateLineBundle y L * L⁻¹) := by
  induction x using Quotient.inductionOn with | h v =>
  induction y using Quotient.inductionOn with | h w =>
  rw [← Γ.orbitRelQuotient_mk_add]
  refine TorusLineBundle.ext (by simp) fun γ ↦ ?_
  simp only [TorusLineBundle.mul_semichar, TorusLineBundle.inv_semichar,
    translateLineBundle_mk_semichar, map_add, LinearMap.add_apply, Complex.add_im, mul_add,
    Circle.exp_add]
  have hcancel (u : Circle) : L.semichar γ * u * (L.semichar γ)⁻¹ = u := by
    rw [mul_right_comm _ _ (L.semichar γ)⁻¹, mul_inv_cancel, one_mul]
  rw [hcancel, hcancel, hcancel]

/-- For every `x ∈ V / Γ` and `L : TorusLineBundle Γ`, `T_x^* L ⊗ L⁻¹` lies in `PicardZero Γ`. -/
theorem translateLineBundle_mul_inv_mem_picardZero (x : AddAction.orbitRel.Quotient Γ V)
    (L : TorusLineBundle Γ) :
    translateLineBundle x L * L⁻¹ ∈ PicardZero Γ := by simp

/-- **Mumford's polarization homomorphism** `ϕ_L : V / Γ →+ Additive (PicardZero Γ)` sending `x`
to `T_x^* L ⊗ L⁻¹` (additive by the Theorem of the Square). -/
def lineBundlePolarizationHom (L : TorusLineBundle Γ) :
    AddAction.orbitRel.Quotient Γ V →+ Additive (PicardZero Γ) where
  toFun x := Additive.ofMul ⟨translateLineBundle x L * L⁻¹,
    translateLineBundle_mul_inv_mem_picardZero x L⟩
  map_zero' := Additive.toMul.injective <| Subtype.ext <| by simp
  map_add' x y := Additive.toMul.injective <| Subtype.ext <| translateLineBundle_add_mul_inv x y L

@[simp, grind =] theorem lineBundlePolarizationHom_mk_chernForm (L : TorusLineBundle Γ) (v : V) :
    ((Additive.toMul (lineBundlePolarizationHom L
      (Quotient.mk (AddAction.orbitRel Γ V) v)) : PicardZero Γ) : TorusLineBundle Γ).chernForm =
      0 :=
  mem_picardZero_iff.mp (Additive.toMul (lineBundlePolarizationHom L _)).2

@[simp, grind =] theorem lineBundlePolarizationHom_mk_semichar (L : TorusLineBundle Γ)
    (v : V) (γ : Γ) :
    ((Additive.toMul (lineBundlePolarizationHom L
      (Quotient.mk (AddAction.orbitRel Γ V) v)) : PicardZero Γ) : TorusLineBundle Γ).semichar γ =
      Circle.exp (2 * Real.pi * (L.chernForm v γ.1).im) := by
  change (translateLineBundle (Quotient.mk (AddAction.orbitRel Γ V) v) L * L⁻¹).semichar γ = _
  rw [TorusLineBundle.mul_semichar, TorusLineBundle.inv_semichar, translateLineBundle_mk_semichar,
    mul_right_comm _ _ (L.semichar γ)⁻¹, mul_inv_cancel, one_mul]

/-- `lineBundlePolarizationHom L` depends only on the first Chern form `L.chernForm`. -/
theorem lineBundlePolarizationHom_eq_of_chernForm_eq {L₁ L₂ : TorusLineBundle Γ}
    (h : L₁.chernForm = L₂.chernForm) :
    lineBundlePolarizationHom L₁ = lineBundlePolarizationHom L₂ := by
  refine AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| Subtype.ext <| ?_
  induction x using Quotient.inductionOn with | h v =>
  refine TorusLineBundle.ext (by simp) fun γ ↦ ?_
  rw [lineBundlePolarizationHom_mk_semichar, lineBundlePolarizationHom_mk_semichar, h]

@[simp] theorem lineBundlePolarizationHom_eq_zero_of_mem_picardZero {L : TorusLineBundle Γ}
    (hL : L ∈ PicardZero Γ) :
    lineBundlePolarizationHom L = 0 := by
  rw [lineBundlePolarizationHom_eq_of_chernForm_eq (L₂ := 1) (mem_picardZero_iff.mp hL)]
  refine AddMonoidHom.ext fun x ↦ Additive.toMul.injective <| Subtype.ext <| ?_
  change translateLineBundle x 1 * 1⁻¹ = 1; simp

end AlgebraicTranslation

section AnalyticPolarization

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]

/-- The `ℂ`-linear map `V →ₗ[ℂ] (V →L⋆[ℂ] ℂ)` sending `v` to `antilinearDualEquiv (H v)` attached
to a sesquilinear form `H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ`. -/
def polarizationLinearMap (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) : V →ₗ[ℂ] (V →L⋆[ℂ] ℂ) :=
  antilinearDualEquiv.toLinearMap.comp H
/-- Definitional composition of `polarizationLinearMap H`. -/
theorem polarizationLinearMap_def (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    polarizationLinearMap H = antilinearDualEquiv.toLinearMap.comp H := by rfl
@[simp, grind =] theorem polarizationLinearMap_apply (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (v w : V) :
    polarizationLinearMap H v w = H v w := by rfl

/-- For any Hermitian metric `H`, `polarizationLinearMap H : V →ₗ[ℂ] (V →L⋆[ℂ] ℂ)` is bijective. -/
theorem IsHermitianMetric.bijective_polarizationLinearMap {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
    (hH : IsHermitianMetric H) :
    Bijective (polarizationLinearMap H) := by
  have hinj : Injective (polarizationLinearMap H) :=
    (injective_iff_map_eq_zero _).mpr fun v hv ↦
      hH.self_eq_zero_iff.mp (DFunLike.congr_fun hv v)
  have hsurj : Surjective ((polarizationLinearMap H).restrictScalars ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_real_antilinearDual (V := V)).symm).mp hinj
  exact ⟨hinj, hsurj⟩

/-- The preimage of `dualTorusLattice Γ` under `polarizationLinearMap H` is precisely
`polarizationDualLattice Γ H`. -/
@[simp] theorem comap_dualTorusLattice_polarizationLinearMap
    (Γ : Submodule ℤ V) (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) :
    (dualTorusLattice Γ).comap ((polarizationLinearMap H).restrictScalars ℤ) =
      polarizationDualLattice Γ H := by
  ext v; simp [mem_dualTorusLattice_iff, mem_polarizationDualLattice_iff]

/-- Analytic characterization of `PicardZero Γ` as the kernel of translation action (`ϕ_L = 0`). -/
theorem lineBundlePolarizationHom_eq_zero_iff_mem_picardZero
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ] (L : TorusLineBundle Γ) :
    lineBundlePolarizationHom L = 0 ↔ L ∈ PicardZero Γ := by
  refine ⟨fun h0 ↦ mem_picardZero_iff.mpr ?_, lineBundlePolarizationHom_eq_zero_of_mem_picardZero⟩
  have hmem (v : V) : polarizationLinearMap L.chernForm v ∈ dualTorusLattice Γ := by
    rw [← (dualTorusLattice Γ).orbitRelQuotient_mk_eq_zero_iff]
    apply (dualComplexTorusEquivPicardZero Γ).injective
    rw [map_zero]
    have hv := DFunLike.congr_fun h0 (Quotient.mk (AddAction.orbitRel Γ V) v)
    refine Eq.trans ?_ hv
    refine Additive.toMul.injective <| Subtype.ext <| TorusLineBundle.ext ?_ fun γ ↦ ?_
    · rw [dualComplexTorusEquivPicardZero_mk_chernForm, lineBundlePolarizationHom_mk_chernForm]
    · rw [dualComplexTorusEquivPicardZero_mk_semichar, lineBundlePolarizationHom_mk_semichar,
        polarizationLinearMap_apply]
  have hcont : Continuous ((polarizationLinearMap L.chernForm).restrictScalars ℝ) :=
    ((polarizationLinearMap L.chernForm).restrictScalars ℝ).continuous_of_finiteDimensional
  ext v w
  have hconst := isPreconnected_univ.constant_of_mapsTo
    (isDiscrete_iff_discreteTopology.mpr (inferInstance : DiscreteTopology (dualTorusLattice Γ)))
    hcont.continuousOn (fun x _ ↦ hmem x) (mem_univ v) (mem_univ 0)
  simpa using DFunLike.congr_fun hconst w

/-- **Analytic polarization homomorphism** `ϕ_H : V / Γ → DualComplexTorus Γ` descended from
`polarizationLinearMap H` for a Hermitian polarization `H` on `(V, Γ)`. -/
def polarizationTorusHom (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitianPolarization Γ H) :
    ComplexTorusHom Γ (dualTorusLattice Γ) :=
  ComplexTorusHom.ofLinearMap (polarizationLinearMap H)
    (by simpa using hH.le_polarizationDualLattice)

@[simp] theorem polarizationTorusHom_mk (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitianPolarization Γ H) (v : V) :
    polarizationTorusHom Γ H hH (Quotient.mk (AddAction.orbitRel Γ V) v) =
      Quotient.mk (AddAction.orbitRel (dualTorusLattice Γ) (V →L⋆[ℂ] ℂ))
        (polarizationLinearMap H v) :=
  ComplexTorusHom.ofLinearMap_mk _ _ v

@[simp] theorem liftLinearMap_polarizationTorusHom
    (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitianPolarization Γ H) :
    (polarizationTorusHom Γ H hH).liftLinearMap = polarizationLinearMap H :=
  ComplexTorusHom.liftLinearMap_ofLinearMap _ _

/-- Every Hermitian polarization `H` induces a torus isogeny
`polarizationTorusHom Γ H hH : V / Γ → DualComplexTorus Γ`. -/
theorem isTorusIsogeny_polarizationTorusHom
    (Γ : Submodule ℤ V) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hH : IsHermitianPolarization Γ H) :
    TauCeti.IsTorusIsogeny (polarizationTorusHom Γ H hH).toAddMonoidHom := by
  rw [ComplexTorusHom.isTorusIsogeny_iff_bijective_liftLinearMap,
    liftLinearMap_polarizationTorusHom]
  exact hH.isHermitianMetric.bijective_polarizationLinearMap

/-- Every polarized complex torus `(V / Γ, H)` is isogenous to its dual complex torus
`DualComplexTorus Γ`. -/
theorem areIsogenous_dualTorusLattice_of_isHermitianPolarization
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianPolarization Γ H) :
    AreIsogenous Γ (dualTorusLattice Γ) :=
  ⟨polarizationTorusHom Γ H hH, isTorusIsogeny_polarizationTorusHom Γ H hH⟩

/-- **Compatibility of analytic and Appell–Humbert polarization maps**: whenever `L :
TorusLineBundle Γ` has `L.chernForm = H`, `dualComplexTorusEquivPicardZero Γ` intertwines
`polarizationTorusHom Γ H hH` with `lineBundlePolarizationHom L`. -/
theorem dualComplexTorusEquivPicardZero_polarizationTorusHom
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianPolarization Γ H)
    {L : TorusLineBundle Γ} (hLH : L.chernForm = H)
    (x : AddAction.orbitRel.Quotient Γ V) :
    dualComplexTorusEquivPicardZero Γ (polarizationTorusHom Γ H hH x) =
      lineBundlePolarizationHom L x := by
  induction x using Quotient.inductionOn with | h v =>
  refine Additive.toMul.injective <| Subtype.ext <| TorusLineBundle.ext ?_ fun γ ↦ ?_
  · rw [polarizationTorusHom_mk, dualComplexTorusEquivPicardZero_mk_chernForm,
      lineBundlePolarizationHom_mk_chernForm]
  · rw [polarizationTorusHom_mk, dualComplexTorusEquivPicardZero_mk_semichar,
      lineBundlePolarizationHom_mk_semichar, polarizationLinearMap_apply, hLH]

/-- **Principal polarization self-duality theorem**: for a Hermitian polarization `H` on `(V, Γ)`,
`polarizationTorusHom Γ H hH : V / Γ → DualComplexTorus Γ` is bijective if and only if
`IsPrincipalPolarization Γ H`. -/
theorem bijective_polarizationTorusHom_iff_isPrincipalPolarization
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianPolarization Γ H) :
    Bijective (polarizationTorusHom Γ H hH) ↔ IsPrincipalPolarization Γ H := by
  have hle : Γ ≤ (dualTorusLattice Γ).comap ((polarizationLinearMap H).restrictScalars ℤ) := by
    simpa using hH.le_polarizationDualLattice
  have hcoe : ⇑(polarizationTorusHom Γ H hH) =
      ⇑(Γ.orbitRelQuotientMap (dualTorusLattice Γ)
        ((polarizationLinearMap H).restrictScalars ℤ) hle) :=
    funext fun x ↦ Quotient.inductionOn x fun v ↦ by simp
  have hsurj : Surjective (polarizationTorusHom Γ H hH) :=
    (isTorusIsogeny_polarizationTorusHom Γ H hH).1
  rw [Bijective, and_iff_left hsurj, hcoe, Submodule.orbitRelQuotientMap_injective_iff,
    comap_dualTorusLattice_polarizationLinearMap,
    isPrincipalPolarization_iff_polarizationDualLattice_eq, and_iff_right hH]
  exact ⟨fun h ↦ le_antisymm h hH.le_polarizationDualLattice, Eq.le⟩

/-- Characterization of principal polarizations via bijectivity of `lineBundlePolarizationHom L` for
a line bundle `L` with `L.chernForm = H`. -/
theorem bijective_lineBundlePolarizationHom_iff_isPrincipalPolarization
    {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ} (hH : IsHermitianPolarization Γ H)
    {L : TorusLineBundle Γ} (hLH : L.chernForm = H) :
    Bijective (lineBundlePolarizationHom L) ↔ IsPrincipalPolarization Γ H := by
  have hcomp : ⇑(lineBundlePolarizationHom L) =
      ⇑(dualComplexTorusEquivPicardZero Γ) ∘ ⇑(polarizationTorusHom Γ H hH) :=
    funext fun x ↦ (dualComplexTorusEquivPicardZero_polarizationTorusHom hH hLH x).symm
  have hbij_iff : Bijective (⇑(dualComplexTorusEquivPicardZero Γ) ∘
      ⇑(polarizationTorusHom Γ H hH)) ↔ Bijective (polarizationTorusHom Γ H hH) :=
    ⟨fun ⟨hinj, hsurj⟩ ↦
      ⟨fun _ _ hxy ↦ hinj (congrArg (dualComplexTorusEquivPicardZero Γ) hxy), fun q ↦ by
        obtain ⟨x, hx⟩ := hsurj (dualComplexTorusEquivPicardZero Γ q)
        exact ⟨x, (dualComplexTorusEquivPicardZero Γ).injective hx⟩⟩,
      (dualComplexTorusEquivPicardZero Γ).bijective.comp⟩
  rw [hcomp, hbij_iff, bijective_polarizationTorusHom_iff_isPrincipalPolarization hH]

section PrincipalIsomorphisms

variable {Γ : Submodule ℤ V} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
  {H : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}

/-- Additive isomorphism `V / Γ ≃+ DualComplexTorus Γ` induced by a principal polarization `hH`. -/
def principalPolarizationDualAddEquiv (hH : IsPrincipalPolarization Γ H) :
    AddAction.orbitRel.Quotient Γ V ≃+ DualComplexTorus Γ :=
  AddEquiv.ofBijective (polarizationTorusHom Γ H hH.isHermitianPolarization).toAddMonoidHom
    ((bijective_polarizationTorusHom_iff_isPrincipalPolarization
      hH.isHermitianPolarization).mpr hH)

@[simp, grind =] theorem principalPolarizationDualAddEquiv_apply (hH : IsPrincipalPolarization Γ H)
    (x : AddAction.orbitRel.Quotient Γ V) :
    principalPolarizationDualAddEquiv hH x =
      polarizationTorusHom Γ H hH.isHermitianPolarization x := by rfl

private lemma map_polarizationLinearEquiv_eq_dualTorusLattice (hH : IsPrincipalPolarization Γ H) :
    Γ.map (((LinearEquiv.ofBijective (polarizationLinearMap H)
      hH.isHermitianPolarization.isHermitianMetric.bijective_polarizationLinearMap).toLinearMap
        ).restrictScalars ℤ) = dualTorusLattice Γ := by
  let e := LinearEquiv.ofBijective (polarizationLinearMap H)
    hH.isHermitianPolarization.isHermitianMetric.bijective_polarizationLinearMap
  have hpol : polarizationDualLattice Γ H = Γ :=
    (isPrincipalPolarization_iff_polarizationDualLattice_eq.mp hH).2
  have hcomap : (dualTorusLattice Γ).comap (e.toLinearMap.restrictScalars ℤ) = Γ := by
    change (dualTorusLattice Γ).comap ((polarizationLinearMap H).restrictScalars ℤ) = Γ
    rw [comap_dualTorusLattice_polarizationLinearMap, hpol]
  calc Γ.map (e.toLinearMap.restrictScalars ℤ)
      = ((dualTorusLattice Γ).comap (e.toLinearMap.restrictScalars ℤ)).map
          (e.toLinearMap.restrictScalars ℤ) := congrArg (Submodule.map _) hcomap.symm
    _ = dualTorusLattice Γ :=
        Submodule.map_comap_eq_of_surjective (e.restrictScalars ℤ).surjective (dualTorusLattice Γ)

/-- Holomorphic inverse morphism `DualComplexTorus Γ → V / Γ` of `polarizationTorusHom` for a
principal polarization `hH`. -/
def principalPolarizationDualInvHom (hH : IsPrincipalPolarization Γ H) :
    ComplexTorusHom (dualTorusLattice Γ) Γ :=
  let e := LinearEquiv.ofBijective (polarizationLinearMap H)
    hH.isHermitianPolarization.isHermitianMetric.bijective_polarizationLinearMap
  ComplexTorusHom.ofLinearMap e.symm.toLinearMap
    (Submodule.map_le_iff_le_comap.mp
      ((Submodule.map_symm_eq_iff (e.restrictScalars ℤ)).mpr
        (map_polarizationLinearEquiv_eq_dualTorusLattice hH)).le)

@[simp] theorem principalPolarizationDualInvHom_comp (hH : IsPrincipalPolarization Γ H) :
    (principalPolarizationDualInvHom hH).comp
      (polarizationTorusHom Γ H hH.isHermitianPolarization) = ComplexTorusHom.id Γ := by
  let e := LinearEquiv.ofBijective (polarizationLinearMap H)
    hH.isHermitianPolarization.isHermitianMetric.bijective_polarizationLinearMap
  ext x; induction x using Quotient.inductionOn with | h v =>
  rw [ComplexTorusHom.comp_apply, polarizationTorusHom_mk, ComplexTorusHom.id_apply]
  change ComplexTorusHom.ofLinearMap e.symm.toLinearMap _ _ = _
  rw [ComplexTorusHom.ofLinearMap_mk]; congr 1; exact e.symm_apply_apply v

@[simp] theorem comp_principalPolarizationDualInvHom (hH : IsPrincipalPolarization Γ H) :
    (polarizationTorusHom Γ H hH.isHermitianPolarization).comp
      (principalPolarizationDualInvHom hH) = ComplexTorusHom.id (dualTorusLattice Γ) := by
  let e := LinearEquiv.ofBijective (polarizationLinearMap H)
    hH.isHermitianPolarization.isHermitianMetric.bijective_polarizationLinearMap
  ext q; induction q using Quotient.inductionOn with | h ℓ =>
  rw [ComplexTorusHom.comp_apply, ComplexTorusHom.id_apply]
  change polarizationTorusHom Γ H hH.isHermitianPolarization
    (ComplexTorusHom.ofLinearMap e.symm.toLinearMap _ _) = _
  rw [ComplexTorusHom.ofLinearMap_mk, polarizationTorusHom_mk]; congr 1; exact e.apply_symm_apply ℓ

/-- Biholomorphic diffeomorphism `V / Γ ≃ₘ^∞ DualComplexTorus Γ` induced by a principal
polarization `hH`. -/
def principalPolarizationDualDiffeomorph (hH : IsPrincipalPolarization Γ H) :
    AddAction.orbitRel.Quotient Γ V ≃ₘ^∞⟮𝓘(ℂ, V), 𝓘(ℂ, V →L⋆[ℂ] ℂ)⟯ DualComplexTorus Γ where
  toFun := polarizationTorusHom Γ H hH.isHermitianPolarization
  invFun := principalPolarizationDualInvHom hH
  left_inv x := DFunLike.congr_fun (principalPolarizationDualInvHom_comp hH) x
  right_inv q := DFunLike.congr_fun (comp_principalPolarizationDualInvHom hH) q
  contMDiff_toFun := (polarizationTorusHom Γ H hH.isHermitianPolarization).contMDiff_toFun
  contMDiff_invFun := (principalPolarizationDualInvHom hH).contMDiff_toFun

@[simp] theorem coe_principalPolarizationDualDiffeomorph (hH : IsPrincipalPolarization Γ H) :
    ⇑(principalPolarizationDualDiffeomorph hH) =
      ⇑(polarizationTorusHom Γ H hH.isHermitianPolarization) := by rfl

@[simp] theorem coe_principalPolarizationDualDiffeomorph_symm (hH : IsPrincipalPolarization Γ H) :
    ⇑(principalPolarizationDualDiffeomorph hH).symm =
      ⇑(principalPolarizationDualInvHom hH) := by rfl

/-- Canonical additive isomorphism `V / Γ ≃+ Additive (PicardZero Γ)` induced by a principal
polarization `hH : IsPrincipalPolarization Γ H`. -/
def principalPolarizationPicardZeroEquiv (hH : IsPrincipalPolarization Γ H) :
    AddAction.orbitRel.Quotient Γ V ≃+ Additive (PicardZero Γ) :=
  (principalPolarizationDualAddEquiv hH).trans (dualComplexTorusEquivPicardZero Γ)

theorem principalPolarizationPicardZeroEquiv_eq_lineBundlePolarizationHom
    (hH : IsPrincipalPolarization Γ H) {L : TorusLineBundle Γ} (hLH : L.chernForm = H)
    (x : AddAction.orbitRel.Quotient Γ V) :
    principalPolarizationPicardZeroEquiv hH x = lineBundlePolarizationHom L x :=
  dualComplexTorusEquivPicardZero_polarizationTorusHom hH.isHermitianPolarization hLH x

end PrincipalIsomorphisms

end AnalyticPolarization

end TranslationAndPolarizationMap

/-! ### Part 5: Gaussian product tori verification and non-principal sharpness witness -/

section GaussianVerification

/-- Self-duality additive isomorphism `GaussianPiTorus n ≃+ DualComplexTorus (gaussianPiLattice n)`
induced by `gaussianHermitian n` for every `n : ℕ`. -/
def gaussianPiDualAddEquiv (n : ℕ) :
    GaussianPiTorus n ≃+ DualComplexTorus (gaussianPiLattice n) :=
  principalPolarizationDualAddEquiv (V := Fin n → ℂ) (isPrincipalPolarization_gaussianHermitian n)

/-- Biholomorphic self-duality diffeomorphism between `GaussianPiTorus n` and
`DualComplexTorus (gaussianPiLattice n)` for every `n : ℕ`. -/
def gaussianPiDualDiffeomorph (n : ℕ) :
    GaussianPiTorus n ≃ₘ^∞⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, (Fin n → ℂ) →L⋆[ℂ] ℂ)⟯
      DualComplexTorus (gaussianPiLattice n) :=
  principalPolarizationDualDiffeomorph (V := Fin n → ℂ)
    (isPrincipalPolarization_gaussianHermitian n)

/-- Canonical principal-polarization isomorphism
`GaussianPiTorus n ≃+ Additive (PicardZero (gaussianPiLattice n))` for every `n : ℕ`. -/
def gaussianPiPicardZeroEquiv (n : ℕ) :
    GaussianPiTorus n ≃+ Additive (PicardZero (gaussianPiLattice n)) :=
  principalPolarizationPicardZeroEquiv (V := Fin n → ℂ)
    (isPrincipalPolarization_gaussianHermitian n)

/-- For every `n : ℕ`, `GaussianPiTorus n` carries an Appell–Humbert line bundle `L` with
`L.chernForm = gaussianHermitian n` whose polarization homomorphism `ϕ_L` is bijective. -/
theorem exists_principal_torusLineBundle_gaussianPi (n : ℕ) :
    ∃ L : TorusLineBundle (gaussianPiLattice n),
      L.chernForm = gaussianHermitian n ∧ Bijective (lineBundlePolarizationHom L) := by
  have hprin := isPrincipalPolarization_gaussianHermitian n
  obtain ⟨L, hL⟩ := exists_torusLineBundle_of_isHermitianPolarization hprin.isHermitianPolarization
  exact ⟨L, hL,
    (bijective_lineBundlePolarizationHom_iff_isPrincipalPolarization
      hprin.isHermitianPolarization hL).mpr hprin⟩

section
open PaperLib.Geometry.Complex (gaussianLattice)

/-- `(2 : ℂ) • complexStdHermitian` is a Hermitian polarization on `gaussianLattice`. -/
theorem isHermitianPolarization_two_smul_complexStdHermitian :
    IsHermitianPolarization gaussianLattice ((2 : ℂ) • complexStdHermitian) := by
  have hstd := isPrincipalPolarization_complexStdHermitian_gaussianLattice.isHermitianPolarization
  refine isHermitianPolarization_iff.mpr ⟨isHermitianMetric_iff.mpr ⟨fun x y ↦ ?_, fun x hx ↦ ?_⟩,
    fun x hx y hy ↦ ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, star_mul', star_ofNat,
      hstd.isHermitianMetric.conj_symm x y]
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    have hpos := hstd.isHermitianMetric.self_re_pos hx
    have hre : ((2 : ℂ) * complexStdHermitian x x).re = 2 * (complexStdHermitian x x).re := by simp
    linarith
  · obtain ⟨m, hm⟩ := hstd.exists_int_im hx hy
    refine ⟨2 * m, ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul]
    have him : ((2 : ℂ) * complexStdHermitian x y).im = 2 * (complexStdHermitian x y).im := by simp
    rw [him, hm]; push_cast; rfl

/-- **Hypothesis-sharpness witness**: `(2 : ℂ) • complexStdHermitian` is a Hermitian polarization on
`gaussianLattice` that is **not** a principal polarization (Gram determinant `4 ≠ 1`). -/
theorem not_isPrincipalPolarization_two_smul_complexStdHermitian :
    ¬ IsPrincipalPolarization gaussianLattice ((2 : ℂ) • complexStdHermitian) := by
  intro hprin2
  have hprin1 := isPrincipalPolarization_complexStdHermitian_gaussianLattice
  obtain ⟨b, _, hb_det1⟩ := exists_symplectic_basis_of_isPrincipalPolarization hprin1
  have hb_det2 := hprin2.det_toMatrix_hermitianImIntForm_eq_one b
  have hmat : LinearMap.BilinForm.toMatrix b
      (hermitianImIntForm gaussianLattice ((2 : ℂ) • complexStdHermitian)
        hprin2.isHermitianPolarization) =
      (2 : ℤ) • LinearMap.BilinForm.toMatrix b
        (hermitianImIntForm gaussianLattice complexStdHermitian
          hprin1.isHermitianPolarization) := by
    ext i j; apply Int.cast_injective (α := ℝ)
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.smul_apply,
      LinearMap.BilinForm.toMatrix_apply, smul_eq_mul, Int.cast_mul, Int.cast_ofNat,
      cast_hermitianImIntForm_apply, cast_hermitianImIntForm_apply]
    change ((2 : ℂ) * complexStdHermitian (b i).1 (b j).1).im =
      2 * (complexStdHermitian (b i).1 (b j).1).im
    simp
  have hcard : Fintype.card (Fin (Module.finrank ℂ ℂ) ⊕ Fin (Module.finrank ℂ ℂ)) = 2 := by simp
  rw [hmat, Matrix.det_smul, hcard, hb_det1] at hb_det2
  norm_num at hb_det2

/-- On `gaussianLattice`, `polarizationTorusHom` for `(2 : ℂ) • complexStdHermitian` is a
complex torus isogeny that is **not** bijective. -/
theorem not_bijective_polarizationTorusHom_two_smul_complexStdHermitian :
    TauCeti.IsTorusIsogeny
      (polarizationTorusHom gaussianLattice ((2 : ℂ) • complexStdHermitian)
        isHermitianPolarization_two_smul_complexStdHermitian).toAddMonoidHom ∧
    ¬ Bijective (polarizationTorusHom gaussianLattice ((2 : ℂ) • complexStdHermitian)
        isHermitianPolarization_two_smul_complexStdHermitian) :=
  ⟨isTorusIsogeny_polarizationTorusHom _ _ _,
    mt (bijective_polarizationTorusHom_iff_isPrincipalPolarization
      isHermitianPolarization_two_smul_complexStdHermitian).mp
      not_isPrincipalPolarization_two_smul_complexStdHermitian⟩

end

end GaussianVerification

end

end PaperLib.AlgebraicGeometry
