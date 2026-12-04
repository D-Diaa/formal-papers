module

public import PaperLib.Geometry.Finsler.LorentzFinsler.EulerHomogeneity
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.EulerField

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Fiberwise Homogeneity, Slit-Bundle Non-Regularity, and Conic Cartan--Liouville Geometry

This module develops fiberwise positive homogeneity on bundles and product phase spaces, null
dispersion cones and mass shells, the manifold Euler--energy formula, degree-one slit-bundle
non-regularity, and Poincaré--Cartan Liouville dilation identities on open fiberwise conic subsets
of tangent bundles:

- **Fiberwise homogeneity, null cones, and mass shells**: `LorentzFinsler.IsFiberHomogeneous` and
  `LorentzFinsler.IsFiberHomogeneousOn` on real-scaled bundles `Bundle.TotalSpace F V` (bridged to
  `LorentzFinsler.IsPosHomogeneousOn`), `LorentzFinsler.IsSndPosHomogeneousOn` on `Q × P`, and
  level sets `LorentzFinsler.nullCone` and `LorentzFinsler.massShell`.
- **Manifold Euler--energy formula and degree-one slit-bundle non-regularity**:
  `(FL v) v = p * L v`, `E_L(v) = (p - 1) * L v` (`E_L = L` in degree `2` and `E_L = 0` in degree
  `1`), bridge `TauCeti.fiberHessian L v = LorentzFinsler.fundamentalTensor _ v.2`, and radial
  annihilation `TauCeti.fiberHessian L v v.2 = 0` with failure of fiber-Hessian invertibility on
  the slit tangent bundle `{v | v.2 ≠ 0}` for positively `1`-homogeneous Lagrangians.
- **Conic Poincaré--Cartan forms and Liouville dilation property in degree `2`**:
  rough Cartan forms `LorentzFinsler.roughCartanForm` (`θ_L = (FL)^* λ`) and
  `LorentzFinsler.roughCartanTwoForm` (`ω_L = -dθ_L`), local smoothness of `TauCeti.legendreMap` on
  open `U ⊆ TM`, Euler-field equivariance `d(FL)_v(Z_{TM}(v)) = Z_{T^*M}(FL(v))`, pullback
  agreement `ω_L = (FL)^* ω` on `U`, `ι_{Z_{TM}} θ_L = 0`, `ι_{Z_{TM}} ω_L = -θ_L`, and
  `L_{Z_{TM}} ω_L = ω_L` on any open conic `U ⊆ TM`, plus global `cartanTwoForm` corollaries.

## Main declarations

- `LorentzFinsler.IsFiberHomogeneous`, `LorentzFinsler.IsFiberHomogeneousOn`,
  `LorentzFinsler.IsSndPosHomogeneousOn`, `LorentzFinsler.nullCone`, `LorentzFinsler.massShell`,
  `LorentzFinsler.isFiberHomogeneousOn_iff_forall_isPosHomogeneousOn`,
  `LorentzFinsler.isSndPosHomogeneousOn_iff_forall_isPosHomogeneousOn`.
- `LorentzFinsler.legendreMap_snd_apply_self_of_eventually`,
  `LorentzFinsler.lagrangianEnergy_eq_of_eventually`,
  `LorentzFinsler.fiberHessian_apply_self_eq_zero_of_isFiberHomogeneousOn_slit`,
  `LorentzFinsler.not_forall_slit_isInvertible_fiberHessian_of_one_homogeneous`,
  `LorentzFinsler.not_isRegularLagrangian_of_isFiberHomogeneousOn_slit`.
- `LorentzFinsler.roughCartanForm`, `LorentzFinsler.roughCartanTwoForm`,
  `LorentzFinsler.contMDiffAt_legendreMap_of_isOpen`,
  `LorentzFinsler.mfderiv_legendreMap_vectorBundleEulerField_of_isOpen`,
  `LorentzFinsler.roughCartanForm_interior_vectorBundleEulerField_of_isOpen`,
  `LorentzFinsler.roughCartanTwoForm_interior_vectorBundleEulerField_of_isOpen`,
  `LorentzFinsler.mlieDerivForm_roughCartanTwoForm_vectorBundleEulerField_of_isOpen`,
  `LorentzFinsler.isLiouvilleVectorField_cartanTwoForm_vectorBundleEulerField`,
  `LorentzFinsler.exists_not_isFiberHomogeneousOn`.
-/

@[expose] public section

noncomputable section

open Bundle Filter PaperLib.LorentzFinsler Set
open scoped ContDiff Manifold Topology

namespace LorentzFinsler

/-! ### 1. Fiberwise homogeneous functions, null dispersion cones, and mass shells -/

section FiberHomogeneousAndNullCone

section BundleHomogeneity

variable {B F : Type*} {V : B → Type*} [∀ b, SMul ℝ (V b)]

/-- A real-valued function `L` on `Bundle.TotalSpace F V` is positively fiberwise homogeneous of
degree `p` if scaling any fiber vector by `t > 0` scales `L` by `t ^ p`. -/
def IsFiberHomogeneous (p : ℝ) (L : TotalSpace F V → ℝ) : Prop :=
  ∀ (z : TotalSpace F V) ⦃t : ℝ⦄, 0 < t → L ⟨z.proj, t • z.2⟩ = t ^ p * L z

/-- Definitional equality for `LorentzFinsler.IsFiberHomogeneous`. -/
theorem isFiberHomogeneous_def (p : ℝ) (L : TotalSpace F V → ℝ) :
    IsFiberHomogeneous p L =
      (∀ (z : TotalSpace F V) ⦃t : ℝ⦄, 0 < t → L ⟨z.proj, t • z.2⟩ = t ^ p * L z) := rfl

/-- Pointwise characterization of `LorentzFinsler.IsFiberHomogeneous`. -/
@[simp, grind =]
theorem isFiberHomogeneous_iff {p : ℝ} {L : TotalSpace F V → ℝ} :
    IsFiberHomogeneous p L ↔
      ∀ (z : TotalSpace F V) ⦃t : ℝ⦄, 0 < t → L ⟨z.proj, t • z.2⟩ = t ^ p * L z := Iff.rfl

/-- A real-valued function `L` on `Bundle.TotalSpace F V` is positively fiberwise homogeneous of
degree `p` on `A` if `L ⟨z.proj, t • z.2⟩ = t ^ p * L z` for all `z ∈ A` and `t > 0`. -/
def IsFiberHomogeneousOn (p : ℝ) (A : Set (TotalSpace F V)) (L : TotalSpace F V → ℝ) : Prop :=
  ∀ ⦃z : TotalSpace F V⦄, z ∈ A → ∀ ⦃t : ℝ⦄, 0 < t → L ⟨z.proj, t • z.2⟩ = t ^ p * L z

/-- Definitional equality for `LorentzFinsler.IsFiberHomogeneousOn`. -/
theorem isFiberHomogeneousOn_def (p : ℝ) (A : Set (TotalSpace F V)) (L : TotalSpace F V → ℝ) :
    IsFiberHomogeneousOn p A L =
      (∀ ⦃z : TotalSpace F V⦄, z ∈ A → ∀ ⦃t : ℝ⦄, 0 < t → L ⟨z.proj, t • z.2⟩ = t ^ p * L z) := rfl

/-- Pointwise characterization of `LorentzFinsler.IsFiberHomogeneousOn`. -/
@[simp, grind =]
theorem isFiberHomogeneousOn_iff {p : ℝ} {A : Set (TotalSpace F V)} {L : TotalSpace F V → ℝ} :
    IsFiberHomogeneousOn p A L ↔
      ∀ ⦃z : TotalSpace F V⦄, z ∈ A → ∀ ⦃t : ℝ⦄, 0 < t → L ⟨z.proj, t • z.2⟩ = t ^ p * L z :=
  Iff.rfl

/-- A bundle function `L` satisfies `LorentzFinsler.IsFiberHomogeneousOn p A L` if and only if each
fiber restriction `v ↦ L ⟨b, v⟩` satisfies `LorentzFinsler.IsPosHomogeneousOn` on the fiber slice of
`A` over `b`. -/
theorem isFiberHomogeneousOn_iff_forall_isPosHomogeneousOn {p : ℝ} {A : Set (TotalSpace F V)}
    {L : TotalSpace F V → ℝ} :
    IsFiberHomogeneousOn p A L ↔
      ∀ b : B, IsPosHomogeneousOn p {v : V b | (⟨b, v⟩ : TotalSpace F V) ∈ A}
        (fun v ↦ L ⟨b, v⟩) := by
  refine ⟨fun h b ↦ isPosHomogeneousOn_iff.mpr fun v hv t ht ↦ ?_, fun h z hz t ht ↦ ?_⟩
  · simpa only [smul_eq_mul] using h hv ht
  · simpa only [smul_eq_mul] using isPosHomogeneousOn_iff.mp (h z.proj) hz ht

/-- Positive fiberwise homogeneity on `Set.univ` equals `LorentzFinsler.IsFiberHomogeneous`. -/
theorem isFiberHomogeneousOn_univ_iff (p : ℝ) (L : TotalSpace F V → ℝ) :
    IsFiberHomogeneousOn p univ L ↔ IsFiberHomogeneous p L := by simp

/-- Every bundle function is vacuously positively fiberwise `p`-homogeneous on `∅`. -/
theorem isFiberHomogeneousOn_empty (p : ℝ) (L : TotalSpace F V → ℝ) :
    IsFiberHomogeneousOn p ∅ L := by simp

/-- Global positive fiberwise homogeneity implies positive fiberwise homogeneity on every subset. -/
theorem IsFiberHomogeneous.isFiberHomogeneousOn {p : ℝ} {L : TotalSpace F V → ℝ}
    (h : IsFiberHomogeneous p L) (A : Set (TotalSpace F V)) : IsFiberHomogeneousOn p A L :=
  fun z _ _ ht ↦ h z ht

/-- Positive fiberwise homogeneity on a subset is antitone in the domain subset. -/
theorem IsFiberHomogeneousOn.mono {p : ℝ} {A A' : Set (TotalSpace F V)} {L : TotalSpace F V → ℝ}
    (hsub : A ⊆ A') (h : IsFiberHomogeneousOn p A' L) : IsFiberHomogeneousOn p A L :=
  fun _ hz ↦ h (hsub hz)

/-- Pointwise sum of positively `p`-homogeneous bundle functions. -/
theorem IsFiberHomogeneous.add {p : ℝ} {L₁ L₂ : TotalSpace F V → ℝ}
    (h₁ : IsFiberHomogeneous p L₁) (h₂ : IsFiberHomogeneous p L₂) :
    IsFiberHomogeneous p (fun z ↦ L₁ z + L₂ z) := by
  intro z t ht; dsimp only; rw [h₁ z ht, h₂ z ht]; ring

/-- Constant multiple of a positively `p`-homogeneous bundle function. -/
theorem IsFiberHomogeneous.const_mul {p : ℝ} {L : TotalSpace F V → ℝ} (c : ℝ)
    (h : IsFiberHomogeneous p L) : IsFiberHomogeneous p (fun z ↦ c * L z) := by
  intro z t ht; dsimp only; rw [h z ht]; ring

/-- Product of positively `p`- and `q`-homogeneous bundle functions is `(p + q)`-homogeneous. -/
theorem IsFiberHomogeneous.mul {p q : ℝ} {L₁ L₂ : TotalSpace F V → ℝ}
    (h₁ : IsFiberHomogeneous p L₁) (h₂ : IsFiberHomogeneous q L₂) :
    IsFiberHomogeneous (p + q) (fun z ↦ L₁ z * L₂ z) := by
  intro z t ht; dsimp only; rw [h₁ z ht, h₂ z ht, Real.rpow_add ht]; ring

/-- Positive fiberwise homogeneity on `A` yields `L ⟨z.proj, t • z.2⟩ = t ^ p * L z` near `1`. -/
theorem IsFiberHomogeneousOn.eventually_nhds_one {p : ℝ} {A : Set (TotalSpace F V)}
    {L : TotalSpace F V → ℝ} (h : IsFiberHomogeneousOn p A L) {z : TotalSpace F V} (hz : z ∈ A) :
    ∀ᶠ t : ℝ in 𝓝 1, L ⟨z.proj, t • z.2⟩ = t ^ p * L z := by
  filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using h hz ht

/-- Global positive fiberwise homogeneity yields `L ⟨z.proj, t • z.2⟩ = t ^ p * L z` near `1`. -/
theorem IsFiberHomogeneous.eventually_nhds_one {p : ℝ} {L : TotalSpace F V → ℝ}
    (h : IsFiberHomogeneous p L) (z : TotalSpace F V) :
    ∀ᶠ t : ℝ in 𝓝 1, L ⟨z.proj, t • z.2⟩ = t ^ p * L z :=
  (h.isFiberHomogeneousOn univ).eventually_nhds_one (mem_univ z)

end BundleHomogeneity

/-- A positively `p`-homogeneous function with `p > 0` vanishes along the zero section. -/
theorem IsFiberHomogeneous.apply_zero_of_pos {B F : Type*} {V : B → Type*}
    [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)] {p : ℝ} {L : TotalSpace F V → ℝ}
    (hp : 0 < p) (h : IsFiberHomogeneous p L) (b : B) : L ⟨b, 0⟩ = 0 := by
  have h2 := h ⟨b, 0⟩ zero_lt_two; simp only [smul_zero] at h2
  have hgt : (1 : ℝ) < (2 : ℝ) ^ p := Real.one_lt_rpow (by norm_num) hp
  nlinarith

section ProductHomogeneity

variable {Q P : Type*} [SMul ℝ P]

/-- A real-valued function `H : Q × P → ℝ` on a product phase space is positively homogeneous of
degree `p` in the second factor on `U ⊆ Q × P` if `H (z.1, t • z.2) = t ^ p * H z` for all
`z ∈ U` and `t > 0`. -/
def IsSndPosHomogeneousOn (p : ℝ) (U : Set (Q × P)) (H : Q × P → ℝ) : Prop :=
  ∀ ⦃z : Q × P⦄, z ∈ U → ∀ ⦃t : ℝ⦄, 0 < t → H (z.1, t • z.2) = t ^ p * H z

/-- Definitional equality for `LorentzFinsler.IsSndPosHomogeneousOn`. -/
theorem isSndPosHomogeneousOn_def (p : ℝ) (U : Set (Q × P)) (H : Q × P → ℝ) :
    IsSndPosHomogeneousOn p U H =
      (∀ ⦃z : Q × P⦄, z ∈ U → ∀ ⦃t : ℝ⦄, 0 < t → H (z.1, t • z.2) = t ^ p * H z) := rfl

/-- Pointwise characterization of `LorentzFinsler.IsSndPosHomogeneousOn`. -/
@[simp, grind =]
theorem isSndPosHomogeneousOn_iff {p : ℝ} {U : Set (Q × P)} {H : Q × P → ℝ} :
    IsSndPosHomogeneousOn p U H ↔
      ∀ ⦃z : Q × P⦄, z ∈ U → ∀ ⦃t : ℝ⦄, 0 < t → H (z.1, t • z.2) = t ^ p * H z := Iff.rfl

/-- A product-space function `H` satisfies `LorentzFinsler.IsSndPosHomogeneousOn p U H` if and only
if each second-factor slice `ξ ↦ H (q, ξ)` satisfies `LorentzFinsler.IsPosHomogeneousOn` on
`{ξ | (q, ξ) ∈ U}`. -/
theorem isSndPosHomogeneousOn_iff_forall_isPosHomogeneousOn {p : ℝ} {U : Set (Q × P)}
    {H : Q × P → ℝ} :
    IsSndPosHomogeneousOn p U H ↔
      ∀ q : Q, IsPosHomogeneousOn p {ξ : P | (q, ξ) ∈ U} (fun ξ ↦ H (q, ξ)) := by
  refine ⟨fun h q ↦ isPosHomogeneousOn_iff.mpr fun ξ hξ t ht ↦ ?_, fun h z hz t ht ↦ ?_⟩
  · simpa only [smul_eq_mul] using h hξ ht
  · simpa only [smul_eq_mul] using isPosHomogeneousOn_iff.mp (h z.1) hz ht

/-- Every product-space function is vacuously second-factor positively homogeneous on `∅`. -/
theorem isSndPosHomogeneousOn_empty (p : ℝ) (H : Q × P → ℝ) :
    IsSndPosHomogeneousOn p ∅ H := by simp

/-- Second-factor positive homogeneity on a product subset is antitone in `U`. -/
theorem IsSndPosHomogeneousOn.mono {p : ℝ} {U U' : Set (Q × P)} {H : Q × P → ℝ}
    (hsub : U ⊆ U') (h : IsSndPosHomogeneousOn p U' H) : IsSndPosHomogeneousOn p U H :=
  fun _ hz ↦ h (hsub hz)

/-- Second-factor positive homogeneity on `U` yields `H (z.1, t • z.2) = t ^ p * H z` near `1`. -/
theorem IsSndPosHomogeneousOn.eventually_nhds_one {p : ℝ} {U : Set (Q × P)} {H : Q × P → ℝ}
    (h : IsSndPosHomogeneousOn p U H) {z : Q × P} (hz : z ∈ U) :
    ∀ᶠ t : ℝ in 𝓝 1, H (z.1, t • z.2) = t ^ p * H z := by
  filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht using h hz ht

end ProductHomogeneity

/-- The **null dispersion cone** `{z | H z = 0}` of a dispersion or Hamiltonian function `H`. -/
def nullCone {P : Type*} (H : P → ℝ) : Set P := {z | H z = 0}

/-- Definitional equality for `LorentzFinsler.nullCone`. -/
theorem nullCone_def {P : Type*} (H : P → ℝ) : nullCone H = {z | H z = 0} := rfl

/-- Pointwise membership characterization of `LorentzFinsler.nullCone`. -/
@[simp, grind =]
theorem mem_nullCone_iff {P : Type*} {H : P → ℝ} {z : P} : z ∈ nullCone H ↔ H z = 0 := Iff.rfl

/-- The **mass shell** `{z | H z = c}` of level `c ∈ ℝ` for `H : P → ℝ`. -/
def massShell {P : Type*} (c : ℝ) (H : P → ℝ) : Set P := {z | H z = c}

/-- Definitional equality for `LorentzFinsler.massShell`. -/
theorem massShell_def {P : Type*} (c : ℝ) (H : P → ℝ) : massShell c H = {z | H z = c} := rfl

/-- Pointwise membership characterization of `LorentzFinsler.massShell`. -/
@[simp, grind =]
theorem mem_massShell_iff {P : Type*} {c : ℝ} {H : P → ℝ} {z : P} :
    z ∈ massShell c H ↔ H z = c := Iff.rfl

/-- The zero-level mass shell coincides with the null dispersion cone. -/
@[simp, grind =]
theorem massShell_zero_eq_nullCone {P : Type*} (H : P → ℝ) : massShell 0 H = nullCone H := rfl

/-- Any nonzero-level mass shell is disjoint from the null cone. -/
theorem disjoint_massShell_nullCone {P : Type*} {c : ℝ} (hc : c ≠ 0) (H : P → ℝ) :
    Disjoint (massShell c H) (nullCone H) :=
  Set.disjoint_left.mpr fun _ hzc hz0 ↦ hc (hzc.symm.trans hz0)

/-- Every point of `nullCone H` lies in `nullCone (fun y ↦ f y * H y)`. -/
theorem mem_nullCone_mul_of_mem_nullCone {P : Type*} {H : P → ℝ} (f : P → ℝ) {z : P}
    (hz : z ∈ nullCone H) : z ∈ nullCone (fun y ↦ f y * H y) := by
  simp [mem_nullCone_iff.mp hz]

/-- Multiplying `H` by a nowhere-vanishing conformal factor preserves `nullCone H`. -/
theorem nullCone_mul_eq_of_ne_zero {P : Type*} {f H : P → ℝ} (hf : ∀ z, f z ≠ 0) :
    nullCone (fun y ↦ f y * H y) = nullCone H := by
  ext z; simp [mul_eq_zero, hf z]

/-- Positive fiber dilations preserve `nullCone H` for fiberwise homogeneous `H`. -/
theorem IsFiberHomogeneous.smul_mem_nullCone {B F : Type*} {V : B → Type*} [∀ b, SMul ℝ (V b)]
    {p : ℝ} {H : TotalSpace F V → ℝ} (hhom : IsFiberHomogeneous p H) {z : TotalSpace F V}
    (hz : z ∈ nullCone H) {t : ℝ} (ht : 0 < t) :
    (⟨z.proj, t • z.2⟩ : TotalSpace F V) ∈ nullCone H := by
  rw [mem_nullCone_iff, hhom z ht, mem_nullCone_iff.mp hz, mul_zero]

/-- Positive fiber dilations scale `massShell c H` to `massShell (t ^ p * c) H`. -/
theorem IsFiberHomogeneous.smul_mem_massShell {B F : Type*} {V : B → Type*} [∀ b, SMul ℝ (V b)]
    {p c : ℝ} {H : TotalSpace F V → ℝ} (hhom : IsFiberHomogeneous p H) {z : TotalSpace F V}
    (hz : z ∈ massShell c H) {t : ℝ} (ht : 0 < t) :
    (⟨z.proj, t • z.2⟩ : TotalSpace F V) ∈ massShell (t ^ p * c) H := by
  rw [mem_massShell_iff, hhom z ht, mem_massShell_iff.mp hz]

/-- Positive covector rescalings preserve `nullCone H` on `U` under `IsSndPosHomogeneousOn`. -/
theorem IsSndPosHomogeneousOn.smul_mem_nullCone {Q P : Type*} [SMul ℝ P] {p : ℝ} {U : Set (Q × P)}
    {H : Q × P → ℝ} (hhom : IsSndPosHomogeneousOn p U H) {z : Q × P} (hzU : z ∈ U)
    (hz : z ∈ nullCone H) {t : ℝ} (ht : 0 < t) : (z.1, t • z.2) ∈ nullCone H := by
  rw [mem_nullCone_iff, hhom hzU ht, mem_nullCone_iff.mp hz, mul_zero]

end FiberHomogeneousAndNullCone

/-! ### 2. Manifold Euler--energy formula and degree-one slit-bundle non-regularity -/

section EulerEnergyAndDegeneracy

/-- **Vector-bundle Euler homogeneous theorem.** Along `TauCeti.vectorBundleEulerField`, any
function `G` on a real vector bundle differentiable at `z` with
`G ⟨z.proj, t • z.2⟩ = t ^ p * G z` near `t = 1` satisfies `dG_z(Z z) = p * G z`. -/
theorem mvfderiv_vectorBundleEulerField_of_eventually {E H B F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace B] [ChartedSpace H B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : B → Type*} [∀ b, AddCommMonoid (V b)] [∀ b, Module ℝ (V b)]
    [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {G : TotalSpace F V → ℝ} {z : TotalSpace F V} {p : ℝ}
    (hG : MDifferentiableAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ) G z)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, G ⟨z.proj, t • z.2⟩ = t ^ p * G z) :
    mvfderiv (I.prod 𝓘(ℝ, F)) G z (TauCeti.vectorBundleEulerField I z) = p * G z := by
  have hrhs : HasDerivAt (fun t : ℝ ↦ t ^ p * G z) (p * G z) 1 := by
    have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ p) p 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p) (Or.inl one_ne_zero)
    exact hp1.mul_const (G z)
  have hGγ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ)
      (G ∘ fun t : ℝ ↦ (⟨z.proj, t • z.2⟩ : TotalSpace F V)) 1
      ((1 : ℝ →L[ℝ] ℝ).smulRight (p * G z)) :=
    (hrhs.congr_of_eventuallyEq heq).hasFDerivAt.hasMFDerivAt
  rw [mvfderiv_apply_eq_mfderiv_apply, TauCeti.mfderiv_vectorBundleEulerField hG, hGγ.mfderiv]
  exact one_smul ℝ (p * G z)

section TangentEuler

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Fiberwise Euler identity for `TauCeti.legendreMap` under local ray homogeneity.** If
`L : TangentBundle I M → ℝ` is fiberwise differentiable at `v` and satisfies
`L ⟨v.proj, t • v.2⟩ = t ^ p * L v` near `t = 1`, then `(FL v) v = p * L v`. -/
theorem legendreMap_snd_apply_self_of_eventually {L : TangentBundle I M → ℝ}
    {v : TangentBundle I M} {p : ℝ}
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, L ⟨v.proj, t • v.2⟩ = t ^ p * L v) :
    (TauCeti.legendreMap L v).2 v.2 = p * L v := by
  let y : E := v.2
  let φ : E → ℝ := fun w ↦ L (TotalSpace.mk' E v.proj w)
  have hray : HasDerivAt (fun t : ℝ ↦ t • y) y 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const y
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (t • y)) (fderiv ℝ φ y y) 1 := by
    have hφ1 : HasFDerivAt φ (fderiv ℝ φ y) ((1 : ℝ) • y) := by
      simpa only [one_smul] using hdiff.hasFDerivAt
    exact hφ1.comp_hasDerivAt 1 hray
  have hrhs : HasDerivAt (fun t : ℝ ↦ t ^ p * L v) (p * L v) 1 := by
    have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ p) p 1 := by
      simpa using Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p) (Or.inl one_ne_zero)
    exact hp1.mul_const (L v)
  have hsnd : ((TauCeti.legendreMap L v).2 : E →L[ℝ] ℝ) = fderiv ℝ φ y :=
    TauCeti.legendreMap_snd L v
  exact (DFunLike.congr_fun hsnd y).trans (hcomp.unique (hrhs.congr_of_eventuallyEq heq))

/-- **Fiberwise Lagrangian energy formula:** `TauCeti.lagrangianEnergy L v = (p - 1) * L v` under
fiberwise differentiability at `v` and `L ⟨v.proj, t • v.2⟩ = t ^ p * L v` near `t = 1`. -/
theorem lagrangianEnergy_eq_of_eventually {L : TangentBundle I M → ℝ}
    {v : TangentBundle I M} {p : ℝ}
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2)
    (heq : ∀ᶠ t : ℝ in 𝓝 1, L ⟨v.proj, t • v.2⟩ = t ^ p * L v) :
    TauCeti.lagrangianEnergy L v = (p - 1) * L v := by
  rw [TauCeti.lagrangianEnergy_apply, legendreMap_snd_apply_self_of_eventually hdiff heq]; ring

/-- Conic version of the fiberwise Euler identity deduced directly from
`LorentzFinsler.IsPosHomogeneousOn.fderiv_apply_self_real`. -/
theorem legendreMap_snd_apply_self_of_isFiberHomogeneousOn {L : TangentBundle I M → ℝ}
    {A : Set (TangentBundle I M)} {v : TangentBundle I M} {p : ℝ}
    (hhom : IsFiberHomogeneousOn p A L) (hv : v ∈ A)
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2) :
    (TauCeti.legendreMap L v).2 v.2 = p * L v := by
  let y : E := v.2
  have hsnd : ((TauCeti.legendreMap L v).2 : E →L[ℝ] ℝ) =
      fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) y := TauCeti.legendreMap_snd L v
  have hpos : IsPosHomogeneousOn p {w : E | TotalSpace.mk' E v.proj w ∈ A}
      (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) :=
    isFiberHomogeneousOn_iff_forall_isPosHomogeneousOn.mp hhom v.proj
  exact (DFunLike.congr_fun hsnd y).trans (hpos.fderiv_apply_self_real (v := y) hv hdiff)

/-- Conic version of the Lagrangian energy formula for `LorentzFinsler.IsFiberHomogeneousOn`. -/
theorem lagrangianEnergy_eq_of_isFiberHomogeneousOn {L : TangentBundle I M → ℝ}
    {A : Set (TangentBundle I M)} {v : TangentBundle I M} {p : ℝ}
    (hhom : IsFiberHomogeneousOn p A L) (hv : v ∈ A)
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2) :
    TauCeti.lagrangianEnergy L v = (p - 1) * L v := by
  rw [TauCeti.lagrangianEnergy_apply,
    legendreMap_snd_apply_self_of_isFiberHomogeneousOn hhom hv hdiff]; ring

/-- Global `LorentzFinsler.IsFiberHomogeneous` Euler identity for `TauCeti.legendreMap`. -/
theorem legendreMap_snd_apply_self_of_isFiberHomogeneous {L : TangentBundle I M → ℝ}
    {v : TangentBundle I M} {p : ℝ} (hhom : IsFiberHomogeneous p L)
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2) :
    (TauCeti.legendreMap L v).2 v.2 = p * L v :=
  legendreMap_snd_apply_self_of_isFiberHomogeneousOn (hhom.isFiberHomogeneousOn univ) (mem_univ v)
    hdiff

/-- Global `LorentzFinsler.IsFiberHomogeneous` formula for `TauCeti.lagrangianEnergy`. -/
theorem lagrangianEnergy_eq_of_isFiberHomogeneous {L : TangentBundle I M → ℝ}
    {v : TangentBundle I M} {p : ℝ} (hhom : IsFiberHomogeneous p L)
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2) :
    TauCeti.lagrangianEnergy L v = (p - 1) * L v :=
  lagrangianEnergy_eq_of_isFiberHomogeneousOn (hhom.isFiberHomogeneousOn univ) (mem_univ v) hdiff

/-- For a positively `2`-homogeneous Lagrangian, `TauCeti.lagrangianEnergy L v = L v` wherever `L`
is fiberwise differentiable. -/
theorem lagrangianEnergy_eq_self_of_two_homogeneous {L : TangentBundle I M → ℝ}
    {v : TangentBundle I M} (hhom : IsFiberHomogeneous 2 L)
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2) :
    TauCeti.lagrangianEnergy L v = L v := by
  rw [lagrangianEnergy_eq_of_isFiberHomogeneous hhom hdiff]; ring

/-- For a positively `1`-homogeneous Lagrangian, `TauCeti.lagrangianEnergy L v = 0` wherever `L`
is fiberwise differentiable, reflecting reparametrization invariance. -/
theorem lagrangianEnergy_eq_zero_of_one_homogeneous {L : TangentBundle I M → ℝ}
    {v : TangentBundle I M} (hhom : IsFiberHomogeneous 1 L)
    (hdiff : DifferentiableAt ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2) :
    TauCeti.lagrangianEnergy L v = 0 := by
  rw [lagrangianEnergy_eq_of_isFiberHomogeneous hhom hdiff]; ring

/-- At every `v : TangentBundle I M`, `TauCeti.fiberHessian L v` coincides with
`LorentzFinsler.fundamentalTensor` of the fiber restriction `w ↦ L (TotalSpace.mk' E v.proj w)`. -/
theorem fiberHessian_eq_fundamentalTensor (L : TangentBundle I M → ℝ) (v : TangentBundle I M) :
    (TauCeti.fiberHessian L v : E →L[ℝ] E →L[ℝ] ℝ) =
      fundamentalTensor (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2 := by
  rw [TauCeti.fiberHessian_def]
  exact (fundamentalTensor_def (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2).symm

/-- **Conic `(p - 1)`-homogeneity of the Legendre covector.** If `U ⊆ TangentBundle I M` has an open
fiber slice over `v.proj` and `L` is positively fiberwise `p`-homogeneous on `U`, then
`(TauCeti.legendreMap L ⟨v.proj, t • v.2⟩).2 = t ^ (p - 1) • (TauCeti.legendreMap L v).2` for
`v ∈ U` and `0 < t`. -/
theorem legendreMap_snd_smul_of_isFiberHomogeneousOn {L : TangentBundle I M → ℝ}
    {U : Set (TangentBundle I M)} {p : ℝ} (hhom : IsFiberHomogeneousOn p U L)
    {v : TangentBundle I M} (hopen : IsOpen {w : E | TotalSpace.mk' E v.proj w ∈ U})
    (hv : v ∈ U) {t : ℝ} (ht : 0 < t) :
    (TauCeti.legendreMap L ⟨v.proj, t • v.2⟩).2 =
      t ^ (p - 1) • (TauCeti.legendreMap L v).2 := by
  let φ : E → ℝ := fun w ↦ L (TotalSpace.mk' E v.proj w)
  let y : E := v.2
  let A : E ≃L[ℝ] E := Units.mk0 t ht.ne' • ContinuousLinearEquiv.refl ℝ E
  have hy : y ∈ {w : E | TotalSpace.mk' E v.proj w ∈ U} := hv
  have hev : φ ∘ A =ᶠ[𝓝 y] (t ^ p) • φ := by
    filter_upwards [hopen.mem_nhds hy] with w hw using hhom hw ht
  have hfderiv : (fderiv ℝ φ (t • y)).comp (A : E →L[ℝ] E) = t ^ p • fderiv ℝ φ y :=
    A.comp_right_fderiv.symm.trans
      (hev.fderiv_eq.trans (congrFun (fderiv_const_smul_field (t ^ p)) y))
  have hmodel : fderiv ℝ φ (t • y) = t ^ (p - 1) • fderiv ℝ φ y := by
    ext u
    have hu := DFunLike.congr_fun hfderiv (t⁻¹ • u)
    have hA : A (t⁻¹ • u) = u := smul_inv_smul₀ ht.ne' u
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hA] at hu
    simp only [smul_apply, map_smul, smul_eq_mul] at hu
    rw [smul_apply, smul_eq_mul, hu, sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]; ring
  have hs1 : ((TauCeti.legendreMap L ⟨v.proj, t • v.2⟩).2 : E →L[ℝ] ℝ) = fderiv ℝ φ (t • y) :=
    TauCeti.legendreMap_snd L ⟨v.proj, t • v.2⟩
  have hs2 : ((TauCeti.legendreMap L v).2 : E →L[ℝ] ℝ) = fderiv ℝ φ y :=
    TauCeti.legendreMap_snd L v
  exact hs1.trans (hmodel.trans (congrArg (t ^ (p - 1) • ·) hs2.symm))

/-- Global `(p - 1)`-homogeneity of the Legendre covector for `IsFiberHomogeneous`. -/
theorem legendreMap_snd_smul_of_isFiberHomogeneous {L : TangentBundle I M → ℝ} {p : ℝ}
    (hhom : IsFiberHomogeneous p L) (v : TangentBundle I M) {t : ℝ} (ht : 0 < t) :
    (TauCeti.legendreMap L ⟨v.proj, t • v.2⟩).2 =
      t ^ (p - 1) • (TauCeti.legendreMap L v).2 :=
  legendreMap_snd_smul_of_isFiberHomogeneousOn (hhom.isFiberHomogeneousOn univ) isOpen_univ
    (mem_univ v) ht

/-- For a positively `1`-homogeneous Lagrangian, `(TauCeti.legendreMap L v).2` is `0`-homogeneous
under positive fiber dilations `t > 0`. -/
theorem legendreMap_snd_smul_of_one_homogeneous {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneous 1 L) (v : TangentBundle I M) {t : ℝ} (ht : 0 < t) :
    (TauCeti.legendreMap L ⟨v.proj, t • v.2⟩).2 = (TauCeti.legendreMap L v).2 := by
  simpa using legendreMap_snd_smul_of_isFiberHomogeneous hhom v ht

/-- If `(TauCeti.legendreMap L ⟨v.proj, t • v.2⟩).2` is constant near `t = 1`, then
`TauCeti.fiberHessian L v` annihilates the radial direction `v.2`. -/
theorem fiberHessian_apply_self_eq_zero_of_eventually_legendreMap {L : TangentBundle I M → ℝ}
    {v : TangentBundle I M}
    (heq : ∀ᶠ t : ℝ in 𝓝 1,
      (TauCeti.legendreMap L ⟨v.proj, t • v.2⟩).2 = (TauCeti.legendreMap L v).2) :
    TauCeti.fiberHessian L v v.2 = 0 := by
  let y : E := v.2
  let D : E → E →L[ℝ] ℝ := fun w ↦ (TauCeti.legendreMap L (TotalSpace.mk' E v.proj w)).2
  have hH : (TauCeti.fiberHessian L v : E →L[ℝ] E →L[ℝ] ℝ) = fderiv ℝ D y :=
    TauCeti.fiberHessian_eq_fderiv_legendreMap L v
  have h0 : fderiv ℝ D y y = 0 := by
    by_cases hD : DifferentiableAt ℝ D y
    · have hray : HasDerivAt (fun t : ℝ ↦ t • y) y 1 := by
        simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const y
      have hcomp : HasDerivAt (fun t : ℝ ↦ D (t • y)) (fderiv ℝ D y y) 1 := by
        have hD1 : HasFDerivAt D (fderiv ℝ D y) ((1 : ℝ) • y) := by
          simpa only [one_smul] using hD.hasFDerivAt
        exact hD1.comp_hasDerivAt 1 hray
      have heq' : (fun t : ℝ ↦ D (t • y)) =ᶠ[𝓝 1] fun _ : ℝ ↦ D y := heq
      exact hcomp.unique ((hasDerivAt_const (1 : ℝ) (D y)).congr_of_eventuallyEq heq')
    · rw [fderiv_zero_of_not_differentiableAt hD, zero_apply]
  exact (DFunLike.congr_fun hH y).trans h0

/-- **Conic degree-one radial degeneracy of `TauCeti.fiberHessian`.** If `U ⊆ TangentBundle I M` has
an open fiber slice over `v.proj` and `L` is positively fiberwise `1`-homogeneous on `U`, then
`TauCeti.fiberHessian L v` annihilates `v.2` at every `v ∈ U`. -/
theorem fiberHessian_apply_self_eq_zero_of_isFiberHomogeneousOn {L : TangentBundle I M → ℝ}
    {U : Set (TangentBundle I M)} (hhom : IsFiberHomogeneousOn 1 U L)
    {v : TangentBundle I M} (hopen : IsOpen {w : E | TotalSpace.mk' E v.proj w ∈ U})
    (hv : v ∈ U) : TauCeti.fiberHessian L v v.2 = 0 := by
  refine fiberHessian_apply_self_eq_zero_of_eventually_legendreMap ?_
  filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
  simpa using legendreMap_snd_smul_of_isFiberHomogeneousOn hhom hopen hv ht

/-- At every nonzero vector `v ∈ U` in a subset `U ⊆ TangentBundle I M` with open fiber slice over
`v.proj`, the fiber Hessian of a positively `1`-homogeneous Lagrangian on `U` is not invertible. -/
theorem not_isInvertible_fiberHessian_of_isFiberHomogeneousOn {L : TangentBundle I M → ℝ}
    {U : Set (TangentBundle I M)} (hhom : IsFiberHomogeneousOn 1 U L)
    {v : TangentBundle I M} (hopen : IsOpen {w : E | TotalSpace.mk' E v.proj w ∈ U})
    (hv : v ∈ U) (hv0 : v.2 ≠ 0) : ¬ (TauCeti.fiberHessian L v).IsInvertible := by
  intro hinv; apply hv0 (hinv.injective ?_)
  rw [fiberHessian_apply_self_eq_zero_of_isFiberHomogeneousOn hhom hopen hv, map_zero]

/-- **Slit-bundle degree-one radial annihilation.** If `L : TangentBundle I M → ℝ` is positively
fiberwise `1`-homogeneous on `{v | v.2 ≠ 0}`, then `fiberHessian L v v.2 = 0` for `v.2 ≠ 0`. -/
theorem fiberHessian_apply_self_eq_zero_of_isFiberHomogeneousOn_slit {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneousOn 1 {v : TangentBundle I M | v.2 ≠ 0} L)
    {v : TangentBundle I M} (hv : v.2 ≠ 0) : TauCeti.fiberHessian L v v.2 = 0 :=
  fiberHessian_apply_self_eq_zero_of_isFiberHomogeneousOn hhom
    (isOpen_compl_singleton : IsOpen ({(0 : E)}ᶜ)) hv

/-- At every nonzero tangent vector `v.2 ≠ 0`, the fiber Hessian of a Lagrangian positively
fiberwise `1`-homogeneous on `{v | v.2 ≠ 0}` is not invertible. -/
theorem not_isInvertible_fiberHessian_of_isFiberHomogeneousOn_slit {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneousOn 1 {v : TangentBundle I M | v.2 ≠ 0} L)
    {v : TangentBundle I M} (hv : v.2 ≠ 0) : ¬ (TauCeti.fiberHessian L v).IsInvertible :=
  not_isInvertible_fiberHessian_of_isFiberHomogeneousOn hhom
    (isOpen_compl_singleton : IsOpen ({(0 : E)}ᶜ)) hv hv

/-- **Slit-bundle degree-one non-regularity obstruction.** On any nonempty manifold modeled on a
nontrivial normed space `E`, no Lagrangian positively fiberwise `1`-homogeneous on `{v | v.2 ≠ 0}`
has invertible fiber Hessians across `{v | v.2 ≠ 0}`. -/
theorem not_forall_slit_isInvertible_fiberHessian_of_one_homogeneous [Nonempty M] [Nontrivial E]
    {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneousOn 1 {v : TangentBundle I M | v.2 ≠ 0} L) :
    ¬ ∀ v : TangentBundle I M, v.2 ≠ 0 → (TauCeti.fiberHessian L v).IsInvertible := by
  intro hreg
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  exact not_isInvertible_fiberHessian_of_isFiberHomogeneousOn_slit hhom
    (v := TotalSpace.mk' E x w) hw (hreg (TotalSpace.mk' E x w) hw)

/-- On any nonempty manifold modeled on a nontrivial normed space `E`, no Lagrangian positively
fiberwise `1`-homogeneous on `{v | v.2 ≠ 0}` satisfies `TauCeti.IsRegularLagrangian L`. -/
theorem not_isRegularLagrangian_of_isFiberHomogeneousOn_slit [Nonempty M] [Nontrivial E]
    {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneousOn 1 {v : TangentBundle I M | v.2 ≠ 0} L) :
    ¬ TauCeti.IsRegularLagrangian L :=
  fun hreg ↦ not_forall_slit_isInvertible_fiberHessian_of_one_homogeneous hhom fun v _ ↦
    TauCeti.isRegularLagrangian_iff.mp hreg v

/-- **Global degree-one radial degeneracy of the fiber Hessian.** -/
theorem fiberHessian_apply_self_eq_zero_of_one_homogeneous {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneous 1 L) (v : TangentBundle I M) :
    TauCeti.fiberHessian L v v.2 = 0 :=
  fiberHessian_apply_self_eq_zero_of_isFiberHomogeneousOn (hhom.isFiberHomogeneousOn univ)
    isOpen_univ (mem_univ v)

/-- At every nonzero tangent vector `v`, the fiber Hessian of a globally positively `1`-homogeneous
Lagrangian is not invertible. -/
theorem not_isInvertible_fiberHessian_of_one_homogeneous {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneous 1 L) {v : TangentBundle I M} (hv : v.2 ≠ 0) :
    ¬ (TauCeti.fiberHessian L v).IsInvertible :=
  not_isInvertible_fiberHessian_of_isFiberHomogeneousOn_slit (hhom.isFiberHomogeneousOn _) hv

/-- **Global degree-one non-regularity obstruction** for `TauCeti.IsRegularLagrangian`. -/
theorem not_isRegularLagrangian_of_one_homogeneous [Nonempty M] [Nontrivial E]
    {L : TangentBundle I M → ℝ} (hhom : IsFiberHomogeneous 1 L) :
    ¬ TauCeti.IsRegularLagrangian L :=
  not_isRegularLagrangian_of_isFiberHomogeneousOn_slit (hhom.isFiberHomogeneousOn _)

/-- For a positively `2`-homogeneous Lagrangian, `(TauCeti.legendreMap L v).2` is positively
`1`-homogeneous under fiber dilations `t > 0`. -/
theorem legendreMap_snd_smul_of_two_homogeneous {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneous 2 L) (v : TangentBundle I M) {t : ℝ} (ht : 0 < t) :
    (TauCeti.legendreMap L ⟨v.proj, t • v.2⟩).2 = t • (TauCeti.legendreMap L v).2 := by
  have h := legendreMap_snd_smul_of_isFiberHomogeneous hhom v ht; norm_num at h; exact h

/-- **Positive `1`-homogeneity of `TauCeti.legendreMap`** for a positively `2`-homogeneous `L`. -/
theorem legendreMap_smul_of_two_homogeneous {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneous 2 L) (v : TangentBundle I M) {t : ℝ} (ht : 0 < t) :
    TauCeti.legendreMap L ⟨v.proj, t • v.2⟩ = ⟨v.proj, t • (TauCeti.legendreMap L v).2⟩ :=
  TotalSpace.ext (TauCeti.proj_legendreMap L ⟨v.proj, t • v.2⟩)
    (heq_of_eq (legendreMap_snd_smul_of_two_homogeneous hhom v ht))

end TangentEuler

end EulerEnergyAndDegeneracy

/-! ### 3. Conic Poincaré--Cartan forms and Liouville dilation property in degree `2` -/

section RoughCartanAndLocalLegendre

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem legendreMap_snd_comp_symmL [IsManifold I 1 M] (L : TangentBundle I M → ℝ)
    {x₀ : M} {v : TangentBundle I M}
    (hv : v.proj ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ((TauCeti.legendreMap L v).2 ∘L (trivializationAt E (TangentSpace I) x₀).symmL ℝ v.proj :
        E →L[ℝ] ℝ) =
      fderiv ℝ (fun u : E ↦ L (TotalSpace.mk' E v.proj
        ((trivializationAt E (TangentSpace I) x₀).symmL ℝ v.proj u)))
        (trivializationAt E (TangentSpace I) x₀ v).2 := by
  set e := trivializationAt E (TangentSpace I) x₀
  set A : E ≃L[ℝ] E := e.continuousLinearEquivAt ℝ v.proj hv
  have hA : ((A.symm : E →L[ℝ] E) : E → E) = e.symmL ℝ v.proj :=
    e.symm_continuousLinearEquivAt_eq hv
  have hfun : (fun u : E ↦ L (TotalSpace.mk' E v.proj (e.symmL ℝ v.proj u))) =
      (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) ∘ A.symm := by funext u; simp [← hA]
  have hv2 : A.symm (e v).2 = v.2 := e.symm_proj_apply v hv
  rw [TauCeti.legendreMap_snd, hfun, A.symm.comp_right_fderiv, hv2]
  ext u
  exact congrArg (fderiv ℝ (fun w : E ↦ L (TotalSpace.mk' E v.proj w)) v.2) (congrFun hA u).symm

/-- **Conic `1`-homogeneity of `TauCeti.legendreMap` on an open subset `U ⊆ TM`.** -/
theorem legendreMap_smul_of_isFiberHomogeneousOn [IsManifold I 1 M]
    {U : Set (TangentBundle I M)} (hU : IsOpen U) {L : TangentBundle I M → ℝ}
    (hhom : IsFiberHomogeneousOn 2 U L) {v : TangentBundle I M} (hv : v ∈ U) {t : ℝ}
    (ht : 0 < t) :
    TauCeti.legendreMap L ⟨v.proj, t • v.2⟩ = ⟨v.proj, t • (TauCeti.legendreMap L v).2⟩ := by
  have hmk : Continuous (fun w : E ↦ (TotalSpace.mk' E v.proj w : TangentBundle I M)) :=
    (contMDiff_tangentBundle_mk_constBase (n := 1) contMDiff_id v.proj).continuous
  have hsnd := legendreMap_snd_smul_of_isFiberHomogeneousOn hhom (hU.preimage hmk) hv ht
  norm_num at hsnd
  exact TotalSpace.ext (TauCeti.proj_legendreMap L ⟨v.proj, t • v.2⟩) (heq_of_eq hsnd)

section TwiceDifferentiableManifold

variable [IsManifold I 2 M]

/-- **Pointwise regularity of `TauCeti.legendreMap`.** If `L : TangentBundle I M → ℝ` is `C^n` at
`v₀` and `m + 1 ≤ n`, then `TauCeti.legendreMap L` is `C^m` at `v₀`. -/
theorem contMDiffAt_legendreMap {L : TangentBundle I M → ℝ} {m n : WithTop ℕ∞}
    {v₀ : TangentBundle I M} (hL : ContMDiffAt I.tangent 𝓘(ℝ, ℝ) n L v₀) (hmn : m + 1 ≤ n) :
    ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) m (TauCeti.legendreMap L) v₀ := by
  set e := trivializationAt E (TangentSpace I) v₀.proj
  have hbase := TotalSpace.eventually_proj_mem_baseSet_trivializationAt v₀
  have hg := TotalSpace.contMDiffAt_trivializationAt_snd (IB := I) (n := m) v₀
  have hv₀_base : v₀.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hmk_v₀ : TotalSpace.mk' E v₀.proj (e.symmL ℝ v₀.proj (e v₀).2) = v₀ := by
    have hsymm : e.symmL ℝ v₀.proj (e v₀).2 = v₀.2 := by
      have hA := e.symm_continuousLinearEquivAt_eq (R := ℝ) hv₀_base
      exact (congrFun hA (e v₀).2).symm.trans (e.symm_proj_apply v₀ hv₀_base)
    exact TotalSpace.ext rfl (heq_of_eq hsymm)
  have hk : ContMDiffAt (I.tangent.prod 𝓘(ℝ, E)) I.tangent n
      (fun p : TangentBundle I M × E ↦ TotalSpace.mk' E p.1.proj (e.symmL ℝ p.1.proj p.2))
      (v₀, (e v₀).2) := by
    have hproj : ContMDiffAt (I.tangent.prod 𝓘(ℝ, E)) I n
        (fun p : TangentBundle I M × E ↦ p.1.proj) (v₀, (e v₀).2) :=
      (contMDiffAt_proj (TangentSpace I)).comp (v₀, (e v₀).2)
        (contMDiffAt_fst (I := I.tangent) (J := 𝓘(ℝ, E)))
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨hproj, contMDiffAt_snd.congr_of_eventuallyEq ?_⟩
    filter_upwards [continuousAt_fst.preimage_mem_nhds hbase] with p hp
    rw [Trivialization.symmL_apply _ hp, Trivialization.apply_mk_symm _ hp]
  have hL_comp : ContMDiffAt (I.tangent.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) n
      (fun p : TangentBundle I M × E ↦ L (TotalSpace.mk' E p.1.proj (e.symmL ℝ p.1.proj p.2)))
      (v₀, (e v₀).2) := (hmk_v₀.symm ▸ hL).comp (v₀, (e v₀).2) hk
  have hd := ContMDiffAt.mfderiv (fun v u ↦ L (TotalSpace.mk' E v.proj (e.symmL ℝ v.proj u)))
    (fun v ↦ (e v).2) hL_comp hg hmn
  let F : TangentBundle I M → TauCeti.CotangentBundle I M :=
    fun v ↦ TotalSpace.mk' (E →L[ℝ] ℝ) v.proj (TauCeti.legendreMap L v).2
  have hF_eq : TauCeti.legendreMap L = F :=
    funext fun v ↦ TotalSpace.ext (TauCeti.proj_legendreMap L v) HEq.rfl
  rw [hF_eq, contMDiffAt_hom_bundle]
  refine ⟨contMDiffAt_proj (TangentSpace I), hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [hbase] with v hv
  simp only [F, ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rw [inTangentCoordinates_eq _ _ _ (by simp) (by simp),
    tangentBundleCore_coordChange_model_space, tangentBundleCore_coordChange_model_space]
  ext u
  refine (DFunLike.congr_fun (legendreMap_snd_comp_symmL L hv) u).trans ?_
  symm
  exact (mvfderiv_apply_eq_mfderiv_apply _ _ _).symm.trans
    (TauCeti.mvfderiv_eq_fderiv_apply
      (fun u' : E ↦ L (TotalSpace.mk' E v.proj (e.symmL ℝ v.proj u'))) (e v).2 u)

/-- **Local smoothness of `TauCeti.legendreMap` on an open subset `U ⊆ TM`.** -/
theorem contMDiffAt_legendreMap_of_isOpen {U : Set (TangentBundle I M)} (hU : IsOpen U)
    {L : TangentBundle I M → ℝ} (hL : ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ L U)
    {v₀ : TangentBundle I M} (hv₀ : v₀ ∈ U) :
    ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (TauCeti.legendreMap L) v₀ :=
  contMDiffAt_legendreMap ((hL v₀ hv₀).contMDiffAt (hU.mem_nhds hv₀)) le_rfl

/-- **Rough Poincaré--Cartan one-form** `θ_L = (FL)^* λ` of an arbitrary Lagrangian `L`. -/
def roughCartanForm (L : TangentBundle I M → ℝ) :
    TauCeti.RoughForm I.tangent (TangentBundle I M) ℝ 1 :=
  TauCeti.mpullback I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L)
    (TauCeti.CotangentBundle.liouvilleForm I M).1

/-- Definitional formula for `LorentzFinsler.roughCartanForm`. -/
theorem roughCartanForm_def (L : TangentBundle I M → ℝ) :
    roughCartanForm L =
      TauCeti.mpullback I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L)
        (TauCeti.CotangentBundle.liouvilleForm I M).1 := rfl

/-- **Rough Poincaré--Cartan two-form** `ω_L = -dθ_L` of an arbitrary Lagrangian `L`. -/
def roughCartanTwoForm (L : TangentBundle I M → ℝ) :
    TauCeti.RoughForm I.tangent (TangentBundle I M) ℝ 2 :=
  -TauCeti.mextDeriv (roughCartanForm L)

/-- Definitional formula for `LorentzFinsler.roughCartanTwoForm`. -/
theorem roughCartanTwoForm_def (L : TangentBundle I M → ℝ) :
    roughCartanTwoForm L = -TauCeti.mextDeriv (roughCartanForm L) := rfl

/-- **Euler-field equivariance of `TauCeti.legendreMap` on an open conic subset `U ⊆ TM`.** -/
theorem mfderiv_legendreMap_vectorBundleEulerField_of_isOpen {U : Set (TangentBundle I M)}
    (hU : IsOpen U) {L : TangentBundle I M → ℝ} (hL : ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ L U)
    (hhom : IsFiberHomogeneousOn 2 U L) {v : TangentBundle I M} (hv : v ∈ U) :
    mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L) v
        (TauCeti.vectorBundleEulerField I v) =
      TauCeti.vectorBundleEulerField I (TauCeti.legendreMap L v) := by
  have hd : MDifferentiableAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L) v :=
    ((contMDiffAt_legendreMap_of_isOpen hU hL hv).of_le (m := 1) (by simp)).mdifferentiableAt
      one_ne_zero
  rw [TauCeti.mfderiv_vectorBundleEulerField hd]
  let w := TauCeti.legendreMap L v
  have hev : (TauCeti.legendreMap L ∘ fun t : ℝ ↦ (⟨v.proj, t • v.2⟩ : TangentBundle I M))
      =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ ↦ (⟨w.proj, t • w.2⟩ : TauCeti.CotangentBundle I M) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact (legendreMap_smul_of_isFiberHomogeneousOn hU hhom hv ht).trans
      (TotalSpace.ext (TauCeti.proj_legendreMap L v).symm HEq.rfl)
  have hcurve :=
    ((TauCeti.hasMFDerivAt_vectorBundleEulerField (I := I) w).congr_of_eventuallyEq_abuse
      hev).mfderiv
  exact (DFunLike.congr_fun hcurve (1 : ℝ)).trans
    (one_smul ℝ (TauCeti.vectorBundleEulerField I w : E × (E →L[ℝ] ℝ)))

/-- **Vertical annihilation of `LorentzFinsler.roughCartanForm` on an open conic subset `U ⊆ TM`:**
`(roughCartanForm L).interior (TauCeti.vectorBundleEulerField I) v = 0` for every `v ∈ U`. -/
theorem roughCartanForm_interior_vectorBundleEulerField_of_isOpen {U : Set (TangentBundle I M)}
    (hU : IsOpen U) {L : TangentBundle I M → ℝ} (hL : ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ L U)
    (hhom : IsFiberHomogeneousOn 2 U L) {v : TangentBundle I M} (hv : v ∈ U) :
    (roughCartanForm L).interior (TauCeti.vectorBundleEulerField I) v = 0 := by
  rw [roughCartanForm_def,
    ← TauCeti.mpullback_interior_at _ _ _ _
      (mfderiv_legendreMap_vectorBundleEulerField_of_isOpen hU hL hhom hv),
    TauCeti.CotangentBundle.liouvilleForm_interior_vectorBundleEulerField,
    TauCeti.mpullback_zero, Pi.zero_apply]

end TwiceDifferentiableManifold

section SmoothManifoldCartan

variable [IsManifold I ∞ M]

/-- For globally smooth `L`, `roughCartanForm L` equals `(TauCeti.cartanForm L hL).1`. -/
theorem roughCartanForm_eq_cartanForm {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    roughCartanForm L = (TauCeti.cartanForm L hL).1 := by
  rw [TauCeti.cartanForm_eq_mpullback hL, TauCeti.SmoothForm.coe_mpullback, roughCartanForm_def]

/-- Coercion normal form identifying `(TauCeti.cartanForm L hL).1` with `roughCartanForm L`. -/
@[simp]
theorem coe_cartanForm_eq_roughCartanForm {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    (TauCeti.cartanForm L hL).1 = roughCartanForm L := (roughCartanForm_eq_cartanForm hL).symm

/-- For globally smooth `L`, `roughCartanTwoForm L` equals `(TauCeti.cartanTwoForm L hL).1`. -/
theorem roughCartanTwoForm_eq_cartanTwoForm {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    roughCartanTwoForm L = (TauCeti.cartanTwoForm L hL).1 := by
  rw [TauCeti.cartanTwoForm_eq_neg_mextDerivₗ, NegMemClass.coe_neg, TauCeti.mextDerivₗ_apply,
    coe_cartanForm_eq_roughCartanForm hL, roughCartanTwoForm_def]

/-- Coercion normal form for `(TauCeti.cartanTwoForm L hL).1`. -/
@[simp]
theorem coe_cartanTwoForm_eq_roughCartanTwoForm {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    (TauCeti.cartanTwoForm L hL).1 = roughCartanTwoForm L :=
  (roughCartanTwoForm_eq_cartanTwoForm hL).symm

/-- **Pullback identity for `roughCartanTwoForm` on an open subset `U ⊆ TM`.** -/
theorem roughCartanTwoForm_eq_mpullback_symplecticForm_of_isOpen {U : Set (TangentBundle I M)}
    (hU : IsOpen U) {L : TangentBundle I M → ℝ} (hL : ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ L U)
    {v : TangentBundle I M} (hv : v ∈ U) :
    roughCartanTwoForm L v =
      TauCeti.mpullback I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L)
        (TauCeti.CotangentBundle.symplecticForm I M).1 v := by
  have hf2 : ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 2 (TauCeti.legendreMap L) v :=
    (contMDiffAt_legendreMap_of_isOpen hU hL hv).of_le (by simp)
  have hliouv : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
      ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) [⋀^Fin 1]→L[ℝ] ℝ) y
        ((TauCeti.CotangentBundle.liouvilleForm I M).1 y))
      (TauCeti.legendreMap L v) :=
    (((TauCeti.CotangentBundle.liouvilleForm I M).contMDiff).of_le (by simp)).contMDiffAt
  rw [roughCartanTwoForm_def, Pi.neg_apply, roughCartanForm_def,
    ← TauCeti.mpullback_mextDeriv_at hf2 hliouv,
    TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDeriv]
  ext ξ; simp [TauCeti.mpullback_apply]

/-- **Interior contraction of `roughCartanTwoForm` on an open conic subset `U ⊆ TM`:**
`(roughCartanTwoForm L).interior (TauCeti.vectorBundleEulerField I) v = -(roughCartanForm L v)`. -/
theorem roughCartanTwoForm_interior_vectorBundleEulerField_of_isOpen {U : Set (TangentBundle I M)}
    (hU : IsOpen U) {L : TangentBundle I M → ℝ} (hL : ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ L U)
    (hhom : IsFiberHomogeneousOn 2 U L) {v : TangentBundle I M} (hv : v ∈ U) :
    (roughCartanTwoForm L).interior (TauCeti.vectorBundleEulerField I) v =
      -(roughCartanForm L v) := by
  have hpull := roughCartanTwoForm_eq_mpullback_symplecticForm_of_isOpen hU hL hv
  have hint : (roughCartanTwoForm L).interior (TauCeti.vectorBundleEulerField I) v =
      (TauCeti.mpullback I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L)
        (TauCeti.CotangentBundle.symplecticForm I M).1).interior
          (TauCeti.vectorBundleEulerField I) v := by
    rw [TauCeti.RoughForm.interior_apply_eq_curryLeft,
      TauCeti.RoughForm.interior_apply_eq_curryLeft, hpull]
  rw [hint,
    ← TauCeti.mpullback_interior_at _ _ _ _
      (mfderiv_legendreMap_vectorBundleEulerField_of_isOpen hU hL hhom hv),
    TauCeti.CotangentBundle.symplecticForm_interior_vectorBundleEulerField]
  ext ξ; simp [TauCeti.mpullback_apply, roughCartanForm_def]

/-- **Conic Cartan--Liouville dilation identity (`L_{Z_{TM}} ω_L = ω_L` on `U`).** -/
theorem mlieDerivForm_roughCartanTwoForm_vectorBundleEulerField_of_isOpen
    {U : Set (TangentBundle I M)} (hU : IsOpen U) {L : TangentBundle I M → ℝ}
    (hL : ContMDiffOn I.tangent 𝓘(ℝ, ℝ) ∞ L U) (hhom : IsFiberHomogeneousOn 2 U L)
    {v : TangentBundle I M} (hv : v ∈ U) :
    TauCeti.mlieDerivForm (TauCeti.vectorBundleEulerField I) (roughCartanTwoForm L) v =
      roughCartanTwoForm L v := by
  let ωPull : TauCeti.RoughForm I.tangent (TangentBundle I M) ℝ 2 :=
    TauCeti.mpullback I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L)
      (TauCeti.CotangentBundle.symplecticForm I M).1
  have hev_ω : ∀ᶠ y in 𝓝 v, roughCartanTwoForm L y = ωPull y := by
    filter_upwards [hU.mem_nhds hv] with y hy
    exact roughCartanTwoForm_eq_mpullback_symplecticForm_of_isOpen hU hL hy
  have hf : ContMDiffAt I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (TauCeti.legendreMap L) v :=
    contMDiffAt_legendreMap_of_isOpen hU hL hv
  have hω_smooth : ContMDiffAt I.tangent (I.tangent.prod 𝓘(ℝ, (E × E) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ((E × E) [⋀^Fin 2]→L[ℝ] ℝ) y (roughCartanTwoForm L y)) v := by
    have hpull_smooth : ContMDiffAt I.tangent (I.tangent.prod 𝓘(ℝ, (E × E) [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' ((E × E) [⋀^Fin 2]→L[ℝ] ℝ) y (ωPull y)) v :=
      ((TauCeti.CotangentBundle.symplecticForm I M).contMDiff.contMDiffAt).mpullback_form hf
        (by simp)
    exact hpull_smooth.congr_of_eventuallyEq (hev_ω.mono fun y hy ↦ by simp only [hy])
  have hZ : MDifferentiableAt I.tangent I.tangent.tangent
      (fun y ↦ (TauCeti.vectorBundleEulerField I y :
        TangentBundle I.tangent (TangentBundle I M))) v :=
    ((TauCeti.contMDiff_vectorBundleEulerField (m := 1)).mdifferentiable one_ne_zero) v
  have hdω : TauCeti.mextDeriv (roughCartanTwoForm L) v = 0 := by
    have hω_sec : ContMDiffAt (I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        ((I.prod 𝓘(ℝ, E →L[ℝ] ℝ)).prod 𝓘(ℝ, (E × (E →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ)) 1
        (fun y ↦ TotalSpace.mk' ((E × (E →L[ℝ] ℝ)) [⋀^Fin 2]→L[ℝ] ℝ) y
          ((TauCeti.CotangentBundle.symplecticForm I M).1 y))
        (TauCeti.legendreMap L v) :=
      (((TauCeti.CotangentBundle.symplecticForm I M).contMDiff).of_le (by simp)).contMDiffAt
    rw [TauCeti.mextDeriv_congr_of_eventuallyEq hev_ω,
      ← TauCeti.mpullback_mextDeriv_at (hf.of_le (by simp)) hω_sec,
      TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDeriv, TauCeti.mextDeriv_neg,
      TauCeti.SmoothForm.mextDeriv_mextDeriv, neg_zero, TauCeti.mpullback_zero, Pi.zero_apply]
  have hev_int : ∀ᶠ y in 𝓝 v,
      (roughCartanTwoForm L).interior (TauCeti.vectorBundleEulerField I) y =
        (-roughCartanForm L) y := by
    filter_upwards [hU.mem_nhds hv] with y hy
    exact roughCartanTwoForm_interior_vectorBundleEulerField_of_isOpen hU hL hhom hy
  rw [TauCeti.mlieDerivForm_eq_mextDeriv_interior_apply
      ((hω_smooth.of_le (m := 1) (by simp)).mdifferentiableAt one_ne_zero) hZ hdω,
    TauCeti.mextDeriv_congr_of_eventuallyEq hev_int, TauCeti.mextDeriv_neg, Pi.neg_apply]
  rfl

/-- **Global Legendre Euler-field intertwining** for globally smooth `2`-homogeneous `L`. -/
theorem mfderiv_legendreMap_vectorBundleEulerField {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hhom : IsFiberHomogeneous 2 L)
    (v : TangentBundle I M) :
    mfderiv I.tangent (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (TauCeti.legendreMap L) v
        (TauCeti.vectorBundleEulerField I v) =
      TauCeti.vectorBundleEulerField I (TauCeti.legendreMap L v) :=
  mfderiv_legendreMap_vectorBundleEulerField_of_isOpen isOpen_univ hL.contMDiffOn
    (hhom.isFiberHomogeneousOn univ) (mem_univ v)

/-- **Vertical annihilation of `TauCeti.cartanForm`:** `ι_Z θ_L = 0`. -/
theorem cartanForm_interior_vectorBundleEulerField {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) :
    TauCeti.RoughForm.interior (TauCeti.vectorBundleEulerField I)
      (TauCeti.cartanForm L hL).1 = 0 := by
  funext v; ext ξ
  rw [TauCeti.RoughForm.interior_apply, TauCeti.cartanForm_apply]
  simp only [Matrix.cons_val_zero, TauCeti.mfderiv_proj_vectorBundleEulerField]
  exact ((TauCeti.legendreMap L v).2).map_zero

/-- **Interior contraction of `TauCeti.cartanTwoForm` with the Euler vector field:**
`ι_Z ω_L = -θ_L` for any globally smooth positively `2`-homogeneous Lagrangian `L`. -/
theorem cartanTwoForm_interior_vectorBundleEulerField {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hhom : IsFiberHomogeneous 2 L) :
    TauCeti.RoughForm.interior (TauCeti.vectorBundleEulerField I)
      (TauCeti.cartanTwoForm L hL).1 = -(TauCeti.cartanForm L hL).1 := by
  funext v
  rw [coe_cartanTwoForm_eq_roughCartanTwoForm hL, coe_cartanForm_eq_roughCartanForm hL,
    Pi.neg_apply]
  exact roughCartanTwoForm_interior_vectorBundleEulerField_of_isOpen isOpen_univ hL.contMDiffOn
    (hhom.isFiberHomogeneousOn univ) (mem_univ v)

/-- **The Euler vector field of `TM` is a Liouville vector field for `TauCeti.cartanTwoForm`** of
any globally smooth positively `2`-homogeneous Lagrangian `L`: `L_Z ω_L = ω_L`. -/
theorem isLiouvilleVectorField_cartanTwoForm_vectorBundleEulerField {L : TangentBundle I M → ℝ}
    (hL : ContMDiff I.tangent 𝓘(ℝ, ℝ) ∞ L) (hhom : IsFiberHomogeneous 2 L) :
    TauCeti.IsLiouvilleVectorField (TauCeti.cartanTwoForm L hL).1
      (TauCeti.vectorBundleEulerField I) := by
  rw [TauCeti.isLiouvilleVectorField_iff, coe_cartanTwoForm_eq_roughCartanTwoForm hL]
  funext v
  exact mlieDerivForm_roughCartanTwoForm_vectorBundleEulerField_of_isOpen isOpen_univ
    hL.contMDiffOn (hhom.isFiberHomogeneousOn univ) (mem_univ v)

end SmoothManifoldCartan

end RoughCartanAndLocalLegendre

/-! ### 4. Separation witnesses for bundle homogeneity -/

section BundleHomogeneityWitnesses

/-- Positive nontrivial witness for `LorentzFinsler.IsFiberHomogeneous` on
`TangentBundle 𝓘(ℝ, ℝ) ℝ`. -/
theorem exists_isFiberHomogeneous_ne_zero :
    ∃ L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ, L ≠ 0 ∧ IsFiberHomogeneous 2 L := by
  refine ⟨fun v ↦ (NormedSpace.fromTangentSpace v.proj v.2) ^ 2, ?_, fun v t _ ↦ ?_⟩
  · intro h0
    have h1 : (NormedSpace.fromTangentSpace (0 : ℝ)
        ((TotalSpace.mk' ℝ (0 : ℝ) (1 : ℝ)).2)) ^ 2 = 0 := congrFun h0 _
    rw [NormedSpace.fromTangentSpace_apply] at h1; norm_num at h1
  · dsimp only; rw [map_smul, smul_eq_mul, Real.rpow_two]; ring

/-- Negative nontrivial witness for `LorentzFinsler.IsFiberHomogeneous` on
`TangentBundle 𝓘(ℝ, ℝ) ℝ`. -/
theorem exists_not_isFiberHomogeneous :
    ∃ L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ, ¬ IsFiberHomogeneous 2 L := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have h2 := h (TotalSpace.mk' ℝ (0 : ℝ) (1 : ℝ)) zero_lt_two
  norm_num at h2

/-- Negative nontrivial witness for `LorentzFinsler.IsFiberHomogeneousOn` on the slit tangent
bundle `{v | v.2 ≠ 0}` of `TangentBundle 𝓘(ℝ, ℝ) ℝ`. -/
theorem exists_not_isFiberHomogeneousOn :
    ∃ L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ, ¬ IsFiberHomogeneousOn 2 {v | v.2 ≠ 0} L := by
  refine ⟨fun _ ↦ 1, fun h ↦ ?_⟩
  have hv : TotalSpace.mk' ℝ (0 : ℝ) (1 : ℝ) ∈ {v : TangentBundle 𝓘(ℝ, ℝ) ℝ | v.2 ≠ 0} := by
    intro h0
    have h1 := congrArg (NormedSpace.fromTangentSpace (0 : ℝ)) h0
    rw [NormedSpace.fromTangentSpace_apply, map_zero] at h1
    exact one_ne_zero h1
  have h2 := h hv zero_lt_two
  norm_num at h2

/-- Separation witness between slit-bundle `1`-homogeneity `IsFiberHomogeneousOn 1 {v | v.2 ≠ 0}`
and global `IsFiberHomogeneous 1` on `TangentBundle 𝓘(ℝ, ℝ) ℝ`. -/
theorem exists_isFiberHomogeneousOn_slit_not_isFiberHomogeneous :
    ∃ L : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ,
      IsFiberHomogeneousOn 1 {v | v.2 ≠ 0} L ∧ ¬ IsFiberHomogeneous 1 L := by
  classical
  refine ⟨fun v ↦ if v.2 = 0 then 1 else ‖NormedSpace.fromTangentSpace v.proj v.2‖,
    fun v hv t ht ↦ ?_, fun hglob ↦ ?_⟩
  · have hv0 : v.2 ≠ 0 := hv
    have htv : t • v.2 ≠ 0 := smul_ne_zero ht.ne' hv0
    simp only [hv0, htv, ↓reduceIte, map_smul, norm_smul, Real.norm_of_nonneg ht.le, Real.rpow_one]
  · have h0 := hglob.apply_zero_of_pos zero_lt_one (0 : ℝ); simp at h0

end BundleHomogeneityWitnesses

end LorentzFinsler

end
