/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Compact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.KerProdEquiv

import Mathlib.Topology.Algebra.Group.Units

/-!
# $\mathbb{R}_{>0}$-Modulated Locally Compact Abelian Groups and Smooth Cutoffs

This module develops the foundational structure of an $\mathbb{R}_{>0}$-modulated Hausdorff locally
compact abelian group $(G, |\cdot|_G, \tau)$, its compact norm shells $G_K$ and
$G_{[1/\Lambda, \Lambda]}$, fiber Haar-measure vanishing $\mu_G(G_{\{t\}}) = 0$,
$(\Lambda, \varepsilon)$-cutoffs and smooth $(\Lambda, \varepsilon)$-cutoffs, and concrete
domain-authentic realizations on $\mathbb{R}_{>0}$, compact-fiber products
$K_1 \times \mathbb{R}_{>0}$, and the idele class group $C_K = \mathbb{I}_K / K^\times$ of any
number field $K$.

## Main declarations

- `MeasureTheory.nnrealUnitsLogHomeomorph`: homeomorphism $\mathbb{R}_{>0} \simeq_t \mathbb{R}$
  via $\log$ and $\exp$.
- `MeasureTheory.ModulatedGroup`: structure equipping a Hausdorff locally compact abelian group
  $G$ with a continuous proper module homomorphism $|\cdot|_G : G \to \mathbb{R}_{>0}$ and a
  continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$.
- `MeasureTheory.ModulatedGroup.ofSection`: canonical constructor deriving properness from
  compactness of the kernel $G^1 := \ker(|\cdot|_G)$ and a continuous section.
- `MeasureTheory.ModulatedGroup.normReal`, `MeasureTheory.ModulatedGroup.kernel`,
  `MeasureTheory.ModulatedGroup.isCompact_kernel`, `MeasureTheory.ModulatedGroup.splitEquiv`,
  `MeasureTheory.ModulatedGroup.sigmaCompactSpace`: real-valued module, compact kernel $G^1$,
  topological group splitting $G \simeq_{t*} G^1 \times \mathbb{R}_{>0}$, and $\sigma$-compactness.
- `MeasureTheory.ModulatedGroup.shell`, `MeasureTheory.ModulatedGroup.symmShell`,
  `MeasureTheory.ModulatedGroup.isCompact_shell`,
  `MeasureTheory.ModulatedGroup.isCompact_symmShell`,
  `MeasureTheory.ModulatedGroup.nonempty_interior_symmShell`,
  `MeasureTheory.ModulatedGroup.measure_shell_singleton_eq_zero`: compact norm shells,
  nonempty interior of $G_{[1/\Lambda, \Lambda]}$ for $\Lambda > 1$, and Haar nullity of fibers.
- `MeasureTheory.ModulatedGroup.IsCutoff`, `MeasureTheory.ModulatedGroup.IsSmoothCutoff`,
  `MeasureTheory.ModulatedGroup.exists_isSmoothCutoff`,
  `MeasureTheory.ModulatedGroup.isCutoff_sharpCutoff`: piecewise-smooth and smooth
  $(\Lambda, \varepsilon)$-cutoffs, existence of smooth cutoffs via logarithmic bump functions, and
  verification that the sharp shell indicator is a $(\Lambda, \varepsilon)$-cutoff with jump locus
  $\{\Lambda^{-1}, \Lambda\}$.
- `MeasureTheory.ModulatedGroup.nnrealUnits`, `MeasureTheory.ModulatedGroup.prodCompact`,
  `MeasureTheory.ModulatedGroup.ideleClassGroup`: concrete realizations on $\mathbb{R}_{>0}$,
  $K_1 \times \mathbb{R}_{>0}$, and the idele class group $C_K$ of any number field $K$.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal ContDiff

namespace MeasureTheory

/-! ### Logarithmic homeomorphism on `ℝ≥0ˣ` -/

section NNRealUnits

/-- Real value `((u : ℝ≥0) : ℝ)` of a positive real unit `u : ℝ≥0ˣ`. -/
@[expose] def nnrealUnitsToReal (u : ℝ≥0ˣ) : ℝ := ((u : ℝ≥0) : ℝ)

/-- Definitional formula for `MeasureTheory.nnrealUnitsToReal`. -/
theorem nnrealUnitsToReal_def (u : ℝ≥0ˣ) : nnrealUnitsToReal u = ((u : ℝ≥0) : ℝ) := rfl

@[simp, grind =]
theorem nnrealUnitsToReal_one : nnrealUnitsToReal 1 = 1 := rfl

@[simp, grind =]
theorem nnrealUnitsToReal_mul (u v : ℝ≥0ˣ) :
    nnrealUnitsToReal (u * v) = nnrealUnitsToReal u * nnrealUnitsToReal v := by
  simp [nnrealUnitsToReal]

@[simp, grind =]
theorem nnrealUnitsToReal_inv (u : ℝ≥0ˣ) :
    nnrealUnitsToReal u⁻¹ = (nnrealUnitsToReal u)⁻¹ := by
  simp [nnrealUnitsToReal]

/-- Every positive real unit has strictly positive real value. -/
theorem nnrealUnitsToReal_pos (u : ℝ≥0ˣ) : 0 < nnrealUnitsToReal u :=
  NNReal.coe_pos.mpr u.ne_zero.bot_lt

/-- Every positive real unit has nonzero real value. -/
theorem nnrealUnitsToReal_ne_zero (u : ℝ≥0ˣ) : nnrealUnitsToReal u ≠ 0 :=
  (nnrealUnitsToReal_pos u).ne'

/-- Coercion `ℝ≥0ˣ → ℝ` is continuous. -/
theorem continuous_nnrealUnitsToReal : Continuous nnrealUnitsToReal :=
  NNReal.continuous_coe.comp Units.continuous_val

/-- Exponential map `ℝ → ℝ≥0ˣ` sending `x` to `exp x` as a positive real unit. -/
@[expose] def expToNNRealUnits (x : ℝ) : ℝ≥0ˣ :=
  Units.mk0 ⟨Real.exp x, (Real.exp_pos x).le⟩
    (NNReal.coe_ne_zero.mp (Real.exp_pos x).ne')

@[simp, grind =]
theorem nnrealUnitsToReal_expToNNRealUnits (x : ℝ) :
    nnrealUnitsToReal (expToNNRealUnits x) = Real.exp x := rfl

@[simp, grind =]
theorem expToNNRealUnits_zero : expToNNRealUnits 0 = 1 := by
  ext
  change Real.exp 0 = 1
  exact Real.exp_zero

@[simp, grind =]
theorem expToNNRealUnits_add (x y : ℝ) :
    expToNNRealUnits (x + y) = expToNNRealUnits x * expToNNRealUnits y := by
  ext
  change Real.exp (x + y) = Real.exp x * Real.exp y
  exact Real.exp_add x y

@[simp, grind =]
theorem expToNNRealUnits_neg (x : ℝ) :
    expToNNRealUnits (-x) = (expToNNRealUnits x)⁻¹ := by
  ext
  change Real.exp (-x) = (Real.exp x)⁻¹
  exact Real.exp_neg x

/-- `expToNNRealUnits : ℝ → ℝ≥0ˣ` is continuous. -/
theorem continuous_expToNNRealUnits : Continuous expToNNRealUnits := by
  rw [Units.continuous_iff]
  refine ⟨Real.continuous_exp.subtype_mk _, ?_⟩
  have hinv : (fun x : ℝ ↦ (((expToNNRealUnits x)⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
      fun x ↦ ⟨Real.exp (-x), (Real.exp_pos (-x)).le⟩ := by
    ext x
    change (nnrealUnitsToReal (expToNNRealUnits x))⁻¹ = Real.exp (-x)
    rw [nnrealUnitsToReal_expToNNRealUnits, Real.exp_neg]
  rw [hinv]
  exact (Real.continuous_exp.comp continuous_neg).subtype_mk _

/-- Homeomorphism `ℝ≥0ˣ ≃ₜ ℝ` given by `u ↦ log u` and `x ↦ exp x`. -/
def nnrealUnitsLogHomeomorph : ℝ≥0ˣ ≃ₜ ℝ where
  toFun u := Real.log (nnrealUnitsToReal u)
  invFun := expToNNRealUnits
  left_inv u := by
    apply Units.ext; apply NNReal.eq
    exact Real.exp_log (nnrealUnitsToReal_pos u)
  right_inv x := Real.log_exp x
  continuous_toFun := continuous_nnrealUnitsToReal.log fun u ↦ nnrealUnitsToReal_ne_zero u
  continuous_invFun := continuous_expToNNRealUnits

@[simp, grind =]
theorem nnrealUnitsLogHomeomorph_apply (u : ℝ≥0ˣ) :
    nnrealUnitsLogHomeomorph u = Real.log (nnrealUnitsToReal u) := by rfl

@[simp, grind =]
theorem nnrealUnitsLogHomeomorph_symm_apply (x : ℝ) :
    nnrealUnitsLogHomeomorph.symm x = expToNNRealUnits x := by rfl

/-- Any compact subset `K ⊆ (0, ∞)` pulls back to a compact subset of `ℝ≥0ˣ`. -/
theorem isCompact_preimage_nnrealUnitsToReal {K : Set ℝ} (hK : IsCompact K)
    (hK_pos : ∀ t ∈ K, 0 < t) : IsCompact (nnrealUnitsToReal ⁻¹' K) := by
  have hlogK : IsCompact (Real.log '' K) :=
    hK.image_of_continuousOn fun t ht ↦ (Real.continuousAt_log (hK_pos t ht).ne').continuousWithinAt
  have heq : nnrealUnitsToReal ⁻¹' K = nnrealUnitsLogHomeomorph.symm '' (Real.log '' K) := by
    ext u
    simp only [mem_preimage, mem_image]
    constructor
    · intro hu
      exact ⟨Real.log (nnrealUnitsToReal u), ⟨nnrealUnitsToReal u, hu, rfl⟩,
        nnrealUnitsLogHomeomorph.left_inv u⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [nnrealUnitsLogHomeomorph_symm_apply, nnrealUnitsToReal_expToNNRealUnits,
        Real.exp_log (hK_pos t ht)]
      exact ht
  rw [heq]
  exact hlogK.image nnrealUnitsLogHomeomorph.symm.continuous

end NNRealUnits

/-! ### $\mathbb{R}_{>0}$-modulated Hausdorff locally compact abelian groups -/

/-- An $\mathbb{R}_{>0}$-modulated Hausdorff locally compact abelian group: a continuous proper
module homomorphism `norm : G →ₜ* ℝ≥0ˣ` together with a continuous homomorphic section
`sectionHom : ℝ≥0ˣ →ₜ* G`. -/
structure ModulatedGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] where
  /-- The continuous module homomorphism `| · |_G : G → ℝ>0`. -/
  norm : G →ₜ* ℝ≥0ˣ
  /-- Properness of the module homomorphism: preimages of compact subsets of `ℝ>0` are compact. -/
  isProperMap_norm : IsProperMap norm
  /-- A continuous homomorphic section `τ : ℝ>0 → G` of the module homomorphism. -/
  sectionHom : ℝ≥0ˣ →ₜ* G
  /-- Right-inverse identity `|τ(t)|_G = t` for every `t ∈ ℝ>0`. -/
  norm_sectionHom : Function.RightInverse sectionHom norm

namespace ModulatedGroup

section Basic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] (M : ModulatedGroup G)

/-- Construct a `ModulatedGroup G` from a continuous module homomorphism with a continuous
homomorphic section and compact kernel. -/
def ofSection (norm : G →ₜ* ℝ≥0ˣ) (sectionHom : ℝ≥0ˣ →ₜ* G)
    (hsec : Function.RightInverse sectionHom norm)
    (hker : IsCompact (norm.toMonoidHom.ker : Set G)) : ModulatedGroup G where
  norm := norm
  isProperMap_norm := by
    have : CompactSpace norm.toMonoidHom.ker := isCompact_iff_compactSpace.mp hker
    let e : G ≃ₜ* norm.toMonoidHom.ker × ℝ≥0ˣ :=
      ContinuousMulEquiv.kerProdOfRightInverse norm sectionHom hsec fun _ ↦ MonoidHom.mem_ker
    have hcomp : (norm : G → ℝ≥0ˣ) = Prod.snd ∘ e.toHomeomorph :=
      funext fun g ↦ (ContinuousMulEquiv.kerProdOfRightInverse_apply_snd norm sectionHom hsec
        (fun _ ↦ MonoidHom.mem_ker) g).symm
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp e.toHomeomorph.isProperMap
  sectionHom := sectionHom
  norm_sectionHom := hsec

/-- The module homomorphism `M.norm` is surjective onto `ℝ>0`. -/
theorem surjective_norm : Function.Surjective M.norm :=
  M.norm_sectionHom.surjective

@[simp, grind =]
theorem norm_sectionHom_apply (t : ℝ≥0ˣ) : M.norm (M.sectionHom t) = t :=
  M.norm_sectionHom t

/-- The real-valued module `|g|_G ∈ (0, ∞)` of an element `g ∈ G`. -/
@[expose] def normReal (g : G) : ℝ := nnrealUnitsToReal (M.norm g)

/-- Definitional formula for `MeasureTheory.ModulatedGroup.normReal`. -/
theorem normReal_def (g : G) : M.normReal g = nnrealUnitsToReal (M.norm g) := rfl

@[simp, grind =]
theorem normReal_one : M.normReal 1 = 1 := by
  simp [normReal]

@[simp, grind =]
theorem normReal_mul (g h : G) : M.normReal (g * h) = M.normReal g * M.normReal h := by
  simp [normReal]

@[simp, grind =]
theorem normReal_inv (g : G) : M.normReal g⁻¹ = (M.normReal g)⁻¹ := by
  simp [normReal]

/-- The real-valued module is strictly positive everywhere. -/
theorem normReal_pos (g : G) : 0 < M.normReal g :=
  nnrealUnitsToReal_pos (M.norm g)

/-- The real-valued module never vanishes. -/
theorem normReal_ne_zero (g : G) : M.normReal g ≠ 0 :=
  (M.normReal_pos g).ne'

/-- The real-valued module is continuous on `G`. -/
theorem continuous_normReal : Continuous M.normReal :=
  continuous_nnrealUnitsToReal.comp M.norm.continuous

/-- The real-valued module is Borel measurable on `G`. -/
theorem measurable_normReal [MeasurableSpace G] [BorelSpace G] : Measurable M.normReal :=
  M.continuous_normReal.measurable

/-- Logarithmic module `g ↦ log |g|_G`. -/
@[expose] def logNorm (g : G) : ℝ := Real.log (M.normReal g)

theorem logNorm_def (g : G) : M.logNorm g = Real.log (M.normReal g) := rfl

@[simp, grind =]
theorem logNorm_one : M.logNorm 1 = 0 := by
  simp [logNorm]

@[simp, grind =]
theorem logNorm_mul (g h : G) : M.logNorm (g * h) = M.logNorm g + M.logNorm h := by
  simp [logNorm, Real.log_mul (M.normReal_ne_zero g) (M.normReal_ne_zero h)]

@[simp, grind =]
theorem logNorm_inv (g : G) : M.logNorm g⁻¹ = -M.logNorm g := by
  simp [logNorm, Real.log_inv]

/-- `M.logNorm` is continuous on `G`. -/
theorem continuous_logNorm : Continuous M.logNorm :=
  M.continuous_normReal.log M.normReal_ne_zero

/-- `M.logNorm` is Borel measurable on `G`. -/
theorem measurable_logNorm [MeasurableSpace G] [BorelSpace G] : Measurable M.logNorm :=
  M.continuous_logNorm.measurable

/-- The kernel subgroup `G¹ := ker(| · |_G)` of elements of module `1`. -/
@[expose] def kernel : Subgroup G := M.norm.toMonoidHom.ker

@[simp, grind =]
theorem mem_kernel_iff {g : G} : g ∈ M.kernel ↔ M.norm g = 1 :=
  MonoidHom.mem_ker

/-- `g ∈ G¹` if and only if `|g|_G = 1` as a real number. -/
theorem mem_kernel_iff_normReal_eq_one {g : G} : g ∈ M.kernel ↔ M.normReal g = 1 := by
  rw [mem_kernel_iff]
  constructor
  · intro h; simp [normReal, h]
  · intro h
    apply Units.ext; apply NNReal.eq
    simpa [normReal, nnrealUnitsToReal] using h

/-- `G¹` is a closed subgroup of `G`. -/
theorem isClosed_kernel : IsClosed (M.kernel : Set G) :=
  isClosed_singleton.preimage M.norm.continuous

/-- `G¹` is a compact subgroup of `G`, being the fiber of the proper map `| · |_G` over `1`. -/
theorem isCompact_kernel : IsCompact (M.kernel : Set G) :=
  M.isProperMap_norm.isCompact_preimage isCompact_singleton

/-- The kernel `G¹` is a compact topological space. -/
theorem compactSpace_kernel : CompactSpace M.kernel :=
  isCompact_iff_compactSpace.mp M.isCompact_kernel

/-- The topological group splitting `G ≃ₜ* G¹ × ℝ>0` induced by the section `τ`. -/
def splitEquiv : G ≃ₜ* M.kernel × ℝ≥0ˣ :=
  ContinuousMulEquiv.kerProdOfRightInverse M.norm M.sectionHom M.norm_sectionHom
    fun _ ↦ mem_kernel_iff M

@[simp, grind =]
theorem coe_splitEquiv_fst (g : G) :
    ((M.splitEquiv g).1 : G) = g * (M.sectionHom (M.norm g))⁻¹ :=
  ContinuousMulEquiv.coe_kerProdOfRightInverse_apply_fst _ _ _ _ g

@[simp, grind =]
theorem splitEquiv_snd (g : G) : (M.splitEquiv g).2 = M.norm g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ g

@[simp, grind =]
theorem splitEquiv_symm_apply (p : M.kernel × ℝ≥0ˣ) :
    M.splitEquiv.symm p = (p.1 : G) * M.sectionHom p.2 :=
  ContinuousMulEquiv.kerProdOfRightInverse_symm_apply _ _ _ _ p

/-- The module homomorphism is an open quotient map onto `ℝ>0`. -/
theorem isOpenQuotientMap_norm : IsOpenQuotientMap M.norm :=
  MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    .of_inverse M.sectionHom.continuous M.norm.continuous M.norm_sectionHom

/-- Every element `g ∈ G` differs from `τ(|g|_G)` by a unique element of `G¹`. -/
theorem mul_inv_sectionHom_mem_kernel (g : G) :
    g * (M.sectionHom (M.norm g))⁻¹ ∈ M.kernel := by
  rw [← M.coe_splitEquiv_fst g]
  exact (M.splitEquiv g).1.2

/-- A `G¹`-invariant function `ρ : G → α` factors through `| · |_G` via `t ↦ ρ (τ t)`. -/
theorem eq_sectionHom_of_kernel_invariant {α : Type*} {ρ : G → α}
    (hinv : ∀ k ∈ M.kernel, ∀ g : G, ρ (k * g) = ρ g) (g : G) :
    ρ g = ρ (M.sectionHom (M.norm g)) := by
  have hk := M.mul_inv_sectionHom_mem_kernel g
  have h := hinv _ hk (M.sectionHom (M.norm g))
  rwa [inv_mul_cancel_right] at h

/-- A function `ρ : G → α` is `G¹`-invariant if and only if it depends only on `M.norm`. -/
theorem kernel_invariant_iff_eq_of_norm_eq {α : Type*} {ρ : G → α} :
    (∀ k ∈ M.kernel, ∀ g : G, ρ (k * g) = ρ g) ↔
      (∀ g₁ g₂ : G, M.norm g₁ = M.norm g₂ → ρ g₁ = ρ g₂) := by
  constructor
  · intro hinv g₁ g₂ hnorm
    rw [M.eq_sectionHom_of_kernel_invariant hinv g₁,
      M.eq_sectionHom_of_kernel_invariant hinv g₂, hnorm]
  · intro hnorm k hk g
    refine hnorm (k * g) g ?_
    rw [map_mul, M.mem_kernel_iff.mp hk, one_mul]

/-! ### Compact norm shells $G_K$ and $G_{[1/\Lambda, \Lambda]}$ -/

/-- The norm shell `G_K := {g ∈ G | |g|_G ∈ K}` over a subset `K ⊆ ℝ`. -/
@[expose] def shell (K : Set ℝ) : Set G := M.normReal ⁻¹' K

theorem shell_def (K : Set ℝ) : M.shell K = M.normReal ⁻¹' K := rfl

@[simp, grind =]
theorem mem_shell_iff {K : Set ℝ} {g : G} : g ∈ M.shell K ↔ M.normReal g ∈ K := Iff.rfl

/-- Preimage of a closed subset `K ⊆ ℝ` is closed in `G`. -/
theorem isClosed_shell {K : Set ℝ} (hK : IsClosed K) : IsClosed (M.shell K) :=
  hK.preimage M.continuous_normReal

/-- Preimage of a measurable subset `K ⊆ ℝ` is measurable in `G`. -/
theorem measurableSet_shell [MeasurableSpace G] [BorelSpace G] {K : Set ℝ}
    (hK : MeasurableSet K) : MeasurableSet (M.shell K) :=
  M.measurable_normReal hK

/-- For any compact subset `K ⊆ (0, ∞)`, the norm shell `G_K` is compact in `G`. -/
theorem isCompact_shell {K : Set ℝ} (hK : IsCompact K) (hK_pos : ∀ t ∈ K, 0 < t) :
    IsCompact (M.shell K) :=
  M.isProperMap_norm.isCompact_preimage (isCompact_preimage_nnrealUnitsToReal hK hK_pos)

/-- The symmetric norm shell `G_{[1/Λ, Λ]} := {g ∈ G | Λ⁻¹ ≤ |g|_G ≤ Λ}`. -/
@[expose] def symmShell (Λ : ℝ) : Set G := M.shell (Icc Λ⁻¹ Λ)

theorem symmShell_def (Λ : ℝ) : M.symmShell Λ = M.shell (Icc Λ⁻¹ Λ) := rfl

@[simp, grind =]
theorem mem_symmShell_iff {Λ : ℝ} {g : G} :
    g ∈ M.symmShell Λ ↔ Λ⁻¹ ≤ M.normReal g ∧ M.normReal g ≤ Λ := Iff.rfl

/-- `G_{[1/Λ, Λ]}` is closed in `G`. -/
theorem isClosed_symmShell (Λ : ℝ) : IsClosed (M.symmShell Λ) :=
  M.isClosed_shell isClosed_Icc

/-- `G_{[1/Λ, Λ]}` is measurable in `G`. -/
theorem measurableSet_symmShell [MeasurableSpace G] [BorelSpace G] (Λ : ℝ) :
    MeasurableSet (M.symmShell Λ) :=
  M.measurableSet_shell measurableSet_Icc

/-- For `Λ > 0`, the symmetric norm shell `G_{[1/Λ, Λ]}` is compact in `G`. -/
theorem isCompact_symmShell {Λ : ℝ} (hΛ : 0 < Λ) : IsCompact (M.symmShell Λ) :=
  M.isCompact_shell isCompact_Icc fun _ ht ↦ (inv_pos.mpr hΛ).trans_le ht.1

/-- `G_{[1/Λ, Λ]}` is symmetric under group inversion for `Λ > 0`. -/
theorem inv_mem_symmShell_iff {Λ : ℝ} (hΛ : 0 < Λ) {g : G} :
    g⁻¹ ∈ M.symmShell Λ ↔ g ∈ M.symmShell Λ := by
  have hg := M.normReal_pos g
  simp only [mem_symmShell_iff, normReal_inv]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(inv_le_comm₀ hg hΛ).mp h2, ?_⟩
    simpa using (le_inv_comm₀ (inv_pos.mpr hΛ) hg).mp h1
  · rintro ⟨h1, h2⟩
    refine ⟨(inv_le_inv₀ hΛ hg).mpr h2, ?_⟩
    simpa using (inv_le_inv₀ hg (inv_pos.mpr hΛ)).mpr h1

/-- For `Λ > 1`, `1 ∈ interior (G_{[1/Λ, Λ]})`, so `G_{[1/Λ, Λ]}` has nonempty interior. -/
theorem one_mem_interior_symmShell {Λ : ℝ} (hΛ : 1 < Λ) :
    (1 : G) ∈ interior (M.symmShell Λ) := by
  have hopen : IsOpen (M.shell (Ioo Λ⁻¹ Λ)) := isOpen_Ioo.preimage M.continuous_normReal
  have hsub : M.shell (Ioo Λ⁻¹ Λ) ⊆ M.symmShell Λ := fun _ hg ↦ ⟨hg.1.le, hg.2.le⟩
  have h1 : (1 : G) ∈ M.shell (Ioo Λ⁻¹ Λ) := by
    simp only [mem_shell_iff, normReal_one, mem_Ioo]
    exact ⟨inv_lt_one_of_one_lt₀ hΛ, hΛ⟩
  exact interior_maximal hsub hopen h1

/-- For `Λ > 1`, the compact symmetric shell `G_{[1/Λ, Λ]}` has nonempty interior. -/
theorem nonempty_interior_symmShell {Λ : ℝ} (hΛ : 1 < Λ) :
    (interior (M.symmShell Λ)).Nonempty :=
  ⟨1, M.one_mem_interior_symmShell hΛ⟩

include M in
/-- Every $\mathbb{R}_{>0}$-modulated group is $\sigma$-compact, exhausted by
`G_{[1/(n+1), n+1]}`. -/
theorem sigmaCompactSpace : SigmaCompactSpace G := by
  refine ⟨⟨fun n ↦ M.symmShell ((n : ℝ) + 1),
    fun n ↦ M.isCompact_symmShell (by positivity), ?_⟩⟩
  ext g
  simp only [mem_iUnion, mem_symmShell_iff, mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M.normReal g) (M.normReal g)⁻¹)
  refine ⟨n, ?_, ?_⟩
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hgt : (M.normReal g)⁻¹ < (n : ℝ) + 1 :=
      (le_max_right _ _).trans_lt (hn.trans (lt_add_one _))
    exact (inv_le_comm₀ hpos (M.normReal_pos g)).mpr hgt.le
  · exact (le_max_left _ _).trans (hn.le.trans (le_add_of_nonneg_right zero_le_one))

include M in
/-- Every $\mathbb{R}_{>0}$-modulated group is noncompact (since `M.normReal` is unbounded). -/
theorem noncompactSpace : NoncompactSpace G := by
  refine not_compactSpace_iff.mp fun _ ↦ ?_
  obtain ⟨C, hC⟩ := (isCompact_range M.continuous_normReal).bddAbove
  let t : ℝ≥0ˣ := expToNNRealUnits (max C 0 + 1)
  have hmem : M.normReal (M.sectionHom t) ∈ range M.normReal := ⟨M.sectionHom t, rfl⟩
  have hle := hC hmem
  have hval : M.normReal (M.sectionHom t) = Real.exp (max C 0 + 1) := by
    rw [normReal, M.norm_sectionHom_apply, nnrealUnitsToReal_expToNNRealUnits]
  rw [hval] at hle
  have hexp : max C 0 + 1 < Real.exp (max C 0 + 1) :=
    (Real.add_one_lt_exp (by positivity)).trans_le' (by linarith)
  linarith [le_max_left C 0]

/-! ### Haar measure of single norm fibers vanishes -/

/-- Any left-invariant locally finite Borel measure on an $\mathbb{R}_{>0}$-modulated group assigns
measure zero to every single fiber `G_{\{t\}} = {g ∈ G | |g|_G = t}`. -/
theorem measure_shell_singleton_eq_zero [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] (t : ℝ) :
    μ (M.shell {t}) = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · have hempty : M.shell {t} = ∅ := by
      ext g
      simp only [mem_shell_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
      exact (ht.trans_lt (M.normReal_pos g)).ne'
    rw [hempty, measure_empty]
  · -- First show `μ (M.kernel) = 0`: `n` disjoint cosets in `G_{[1/2, 2]}` bound `n * μ(G¹)`.
    have hker_zero : μ (M.kernel : Set G) = 0 := by
      have hfin : μ (M.symmShell 2) ≠ ⊤ := (M.isCompact_symmShell two_pos).measure_lt_top.ne
      by_contra hne
      have hpos : 0 < μ (M.kernel : Set G) := pos_iff_ne_zero.mpr hne
      have hle_all : ∀ n : ℕ, (n : ℝ≥0∞) * μ (M.kernel : Set G) ≤ μ (M.symmShell 2) := by
        intro n
        let u : Fin n → ℝ≥0ˣ := fun k ↦
          expToNNRealUnits ((Real.log 2 / ((n : ℝ) + 1)) * (k : ℝ))
        let f : Fin n → Set G := fun k ↦ (fun x ↦ M.sectionHom (u k) * x) '' (M.kernel : Set G)
        have hf_meas : ∀ k, MeasurableSet (f k) := fun k ↦ by
          have heq : f k = (fun x ↦ (M.sectionHom (u k))⁻¹ * x) ⁻¹' (M.kernel : Set G) := by
            ext x
            simp only [f, mem_image, SetLike.mem_coe, mem_preimage]
            constructor
            · rintro ⟨y, hy, rfl⟩; simpa using hy
            · intro hx; exact ⟨(M.sectionHom (u k))⁻¹ * x, hx, mul_inv_cancel_left _ _⟩
          rw [heq]
          exact M.isClosed_kernel.measurableSet.preimage (continuous_const_mul _).measurable
        have hf_disj : Pairwise fun j k ↦ Disjoint (f j) (f k) := by
          intro j k hjk
          rw [Set.disjoint_left]
          rintro x ⟨y, hy, rfl⟩ ⟨z, hz, heq⟩
          have hnorm := congrArg M.norm heq
          simp only [map_mul, M.mem_kernel_iff.mp hy, M.mem_kernel_iff.mp hz, mul_one,
            M.norm_sectionHom_apply] at hnorm
          have hlog := congrArg (fun v ↦ Real.log (nnrealUnitsToReal v)) hnorm
          simp only [u, nnrealUnitsToReal_expToNNRealUnits, Real.log_exp] at hlog
          have hc : Real.log 2 / ((n : ℝ) + 1) ≠ 0 :=
            div_ne_zero (Real.log_pos one_lt_two).ne' (by positivity)
          have hcast : (k : ℝ) = (j : ℝ) := mul_left_cancel₀ hc hlog
          exact hjk (Fin.ext (Nat.cast_injective hcast.symm))
        have hf_sub : (⋃ k : Fin n, f k) ⊆ M.symmShell 2 := by
          rintro x hx
          obtain ⟨k, ⟨y, hy, rfl⟩⟩ := mem_iUnion.mp hx
          rw [mem_symmShell_iff, normReal_mul, M.mem_kernel_iff_normReal_eq_one.mp hy, mul_one]
          have hval : M.normReal (M.sectionHom (u k)) =
              Real.exp ((Real.log 2 / ((n : ℝ) + 1)) * (k : ℝ)) := by
            simp [normReal, u]
          rw [hval]
          have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
          have hk_nonneg : (0 : ℝ) ≤ (Real.log 2 / ((n : ℝ) + 1)) * (k : ℝ) := by positivity
          have hk_lt : (k : ℝ) ≤ (n : ℝ) + 1 := by
            have hk' : (k : ℕ) < n := k.isLt
            have : (k : ℝ) < n := Nat.cast_lt.mpr hk'
            linarith
          have hk_le : (Real.log 2 / ((n : ℝ) + 1)) * (k : ℝ) ≤ Real.log 2 := by
            calc (Real.log 2 / ((n : ℝ) + 1)) * (k : ℝ)
                ≤ (Real.log 2 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by gcongr
              _ = Real.log 2 := div_mul_cancel₀ _ (by positivity)
          refine ⟨?_, ?_⟩
          · exact (by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans (Real.one_le_exp hk_nonneg)
          · exact (Real.exp_le_exp.mpr hk_le).trans_eq (Real.exp_log two_pos)
        have hf_mu : ∀ k : Fin n, μ (f k) = μ (M.kernel : Set G) := fun k ↦ by
          have heq : f k = (fun x ↦ (M.sectionHom (u k))⁻¹ * x) ⁻¹' (M.kernel : Set G) := by
            ext x
            simp only [f, mem_image, SetLike.mem_coe, mem_preimage]
            constructor
            · rintro ⟨y, hy, rfl⟩; simpa using hy
            · intro hx; exact ⟨(M.sectionHom (u k))⁻¹ * x, hx, mul_inv_cancel_left _ _⟩
          rw [heq, measure_preimage_mul]
        calc (n : ℝ≥0∞) * μ (M.kernel : Set G)
            = ∑ _k : Fin n, μ (M.kernel : Set G) := by simp
          _ = ∑ k : Fin n, μ (f k) := by simp_rw [hf_mu]
          _ = ∑' k : Fin n, μ (f k) := (tsum_fintype _).symm
          _ = μ (⋃ k : Fin n, f k) := (measure_iUnion hf_disj hf_meas).symm
          _ ≤ μ (M.symmShell 2) := measure_mono hf_sub
      -- Taking `n` large contradicts `μ (M.symmShell 2) < ∞`.
      rcases eq_or_ne (μ (M.kernel : Set G)) ∞ with htop | hker_fin
      · have h1 := hle_all 1
        rw [Nat.cast_one, one_mul, htop] at h1
        exact hfin (top_unique h1)
      · obtain ⟨n, hn⟩ := exists_nat_gt ((μ (M.symmShell 2)).toReal / (μ (M.kernel : Set G)).toReal)
        have hker_rpos : 0 < (μ (M.kernel : Set G)).toReal := ENNReal.toReal_pos hne hker_fin
        have hlt : (μ (M.symmShell 2)).toReal < (n : ℝ) * (μ (M.kernel : Set G)).toReal :=
          (div_lt_iff₀ hker_rpos).mp hn
        have hle := ENNReal.toReal_mono hfin (hle_all n)
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
        exact not_lt_of_ge hle hlt
    -- Translate `M.kernel` to `M.shell {t}` via `τ(t)`.
    let u : ℝ≥0ˣ := expToNNRealUnits (Real.log t)
    have hu_val : M.normReal (M.sectionHom u) = t := by
      simp [normReal, u, Real.exp_log ht]
    have hpre : M.shell {t} = (fun x ↦ (M.sectionHom u)⁻¹ * x) ⁻¹' (M.kernel : Set G) := by
      ext g
      simp only [mem_shell_iff, mem_singleton_iff, mem_preimage, SetLike.mem_coe,
        M.mem_kernel_iff_normReal_eq_one, normReal_mul, normReal_inv, hu_val]
      constructor
      · intro hg; rw [hg, inv_mul_cancel₀ ht.ne']
      · intro hg
        have := congrArg (t * ·) hg
        simpa [← mul_assoc, mul_inv_cancel₀ ht.ne'] using this
    rw [hpre, measure_preimage_mul, hker_zero]

/-! ### $(\Lambda, \varepsilon)$-cutoffs and smooth $(\Lambda, \varepsilon)$-cutoffs -/

/-- A function `ρ : G → ℂ` is a **`(Λ, ε)`-cutoff** on `M` (for real parameters `Λ, ε`) if:
1. `ρ` is real-valued, nonnegative, bounded by `1`, with uniform supremum `1` (attained via (6));
2. `ρ` is `G¹`-invariant, hence factors as `ρ g = (profile (|g|_G) : ℂ)` for a unique real profile
   `profile : ℝ → ℝ` on `(0, ∞)`;
3. `profile` is smooth (`C^∞`) on `(0, ∞) \ S` away from a finite set `S ⊆ (0, ∞)` of jump
   discontinuities, at each of which every derivative `iteratedDeriv n profile` admits finite left
   and right one-sided limits;
4. `ρ` is multiplicatively symmetric: `ρ g⁻¹ = ρ g`;
5. `tsupport ρ ⊆ G_{[1/Λ, Λ]}`;
6. `ρ g = 1` identically on `G_{[1/Λ + ε, Λ - ε]}`. -/
def IsCutoff (Λ ε : ℝ) (ρ : G → ℂ) : Prop :=
  ∃ (profile : ℝ → ℝ) (S : Finset ℝ),
    (∀ t ∈ S, 0 < t) ∧
    (∀ g : G, ρ g = (profile (M.normReal g) : ℂ)) ∧
    (∀ t > 0, 0 ≤ profile t ∧ profile t ≤ 1) ∧
    (sSup (Set.range fun g : G ↦ ‖ρ g‖) = 1) ∧
    ContDiffOn ℝ ∞ profile (Ioi 0 \ (S : Set ℝ)) ∧
    (∀ t₀ ∈ S, ∀ n : ℕ,
      (∃ lLeft : ℝ, Tendsto (iteratedDeriv n profile) (𝓝[<] t₀) (𝓝 lLeft)) ∧
      (∃ lRight : ℝ, Tendsto (iteratedDeriv n profile) (𝓝[>] t₀) (𝓝 lRight))) ∧
    (∀ g : G, ρ g⁻¹ = ρ g) ∧
    tsupport ρ ⊆ M.symmShell Λ ∧
    ∀ g ∈ M.shell (Icc (Λ⁻¹ + ε) (Λ - ε)), ρ g = 1

/-- Definitional unfolding of `MeasureTheory.ModulatedGroup.IsCutoff`. -/
theorem isCutoff_def (Λ ε : ℝ) (ρ : G → ℂ) :
    M.IsCutoff Λ ε ρ =
      (∃ (profile : ℝ → ℝ) (S : Finset ℝ),
        (∀ t ∈ S, 0 < t) ∧
        (∀ g : G, ρ g = (profile (M.normReal g) : ℂ)) ∧
        (∀ t > 0, 0 ≤ profile t ∧ profile t ≤ 1) ∧
        (sSup (Set.range fun g : G ↦ ‖ρ g‖) = 1) ∧
        ContDiffOn ℝ ∞ profile (Ioi 0 \ (S : Set ℝ)) ∧
        (∀ t₀ ∈ S, ∀ n : ℕ,
          (∃ lLeft : ℝ, Tendsto (iteratedDeriv n profile) (𝓝[<] t₀) (𝓝 lLeft)) ∧
          (∃ lRight : ℝ, Tendsto (iteratedDeriv n profile) (𝓝[>] t₀) (𝓝 lRight))) ∧
        (∀ g : G, ρ g⁻¹ = ρ g) ∧
        tsupport ρ ⊆ M.symmShell Λ ∧
        ∀ g ∈ M.shell (Icc (Λ⁻¹ + ε) (Λ - ε)), ρ g = 1) := by rfl

/-- A function `ρ : G → ℂ` is a **smooth `(Λ, ε)`-cutoff** on `M` if it satisfies all axioms of a
`(Λ, ε)`-cutoff with empty jump-discontinuity set (`ContDiffOn ℝ ∞ profile (Ioi 0)`). -/
def IsSmoothCutoff (Λ ε : ℝ) (ρ : G → ℂ) : Prop :=
  ∃ profile : ℝ → ℝ,
    (∀ g : G, ρ g = (profile (M.normReal g) : ℂ)) ∧
    (∀ t > 0, 0 ≤ profile t ∧ profile t ≤ 1) ∧
    (sSup (Set.range fun g : G ↦ ‖ρ g‖) = 1) ∧
    ContDiffOn ℝ ∞ profile (Ioi 0) ∧
    (∀ g : G, ρ g⁻¹ = ρ g) ∧
    tsupport ρ ⊆ M.symmShell Λ ∧
    ∀ g ∈ M.shell (Icc (Λ⁻¹ + ε) (Λ - ε)), ρ g = 1

/-- Definitional unfolding of `MeasureTheory.ModulatedGroup.IsSmoothCutoff`. -/
theorem isSmoothCutoff_def (Λ ε : ℝ) (ρ : G → ℂ) :
    M.IsSmoothCutoff Λ ε ρ =
      (∃ profile : ℝ → ℝ,
        (∀ g : G, ρ g = (profile (M.normReal g) : ℂ)) ∧
        (∀ t > 0, 0 ≤ profile t ∧ profile t ≤ 1) ∧
        (sSup (Set.range fun g : G ↦ ‖ρ g‖) = 1) ∧
        ContDiffOn ℝ ∞ profile (Ioi 0) ∧
        (∀ g : G, ρ g⁻¹ = ρ g) ∧
        tsupport ρ ⊆ M.symmShell Λ ∧
        ∀ g ∈ M.shell (Icc (Λ⁻¹ + ε) (Λ - ε)), ρ g = 1) := by rfl

section CutoffLemmas

variable {M}

/-- Every smooth `(Λ, ε)`-cutoff is a `(Λ, ε)`-cutoff (with empty jump set). -/
theorem IsSmoothCutoff.isCutoff {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsSmoothCutoff Λ ε ρ) :
    M.IsCutoff Λ ε ρ := by
  obtain ⟨profile, hprof, hbounds, hsup, hsmooth, hsymm, hsupp, hone⟩ := hρ
  refine ⟨profile, ∅, by simp, hprof, hbounds, hsup, ?_, by simp, hsymm, hsupp, hone⟩
  simpa using hsmooth

/-- Every smooth `(Λ, ε)`-cutoff is continuous on `G`. -/
theorem IsSmoothCutoff.continuous {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsSmoothCutoff Λ ε ρ) :
    Continuous ρ := by
  obtain ⟨profile, hprof, -, -, hsmooth, -, -, -⟩ := hρ
  have hfun : ρ = fun g ↦ (profile (M.normReal g) : ℂ) := funext hprof
  rw [hfun]
  refine Complex.continuous_ofReal.comp ?_
  rw [continuous_iff_continuousAt]
  intro g
  have hcont : ContinuousAt profile (M.normReal g) :=
    (hsmooth.continuousOn).continuousAt (isOpen_Ioi.mem_nhds (M.normReal_pos g))
  exact hcont.comp M.continuous_normReal.continuousAt

/-- Every `(Λ, ε)`-cutoff is real-valued (`(ρ g).im = 0`). -/
theorem IsCutoff.im_eq_zero {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) (g : G) :
    (ρ g).im = 0 := by
  obtain ⟨profile, _, _, hprof, _⟩ := hρ
  rw [hprof g, Complex.ofReal_im]

/-- Every `(Λ, ε)`-cutoff has nonnegative real part. -/
theorem IsCutoff.re_nonneg {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) (g : G) :
    0 ≤ (ρ g).re := by
  obtain ⟨profile, _, _, hprof, hbounds, _⟩ := hρ
  rw [hprof g, Complex.ofReal_re]
  exact (hbounds _ (M.normReal_pos g)).1

/-- Every `(Λ, ε)`-cutoff satisfies `‖ρ g‖ ≤ 1` pointwise. -/
theorem IsCutoff.norm_le_one {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) (g : G) :
    ‖ρ g‖ ≤ 1 := by
  obtain ⟨profile, _, _, hprof, hbounds, _⟩ := hρ
  rw [hprof g, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hbounds _ (M.normReal_pos g)).1]
  exact (hbounds _ (M.normReal_pos g)).2

/-- Every `(Λ, ε)`-cutoff is `G¹`-invariant. -/
theorem IsCutoff.kernel_invariant {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ)
    {k : G} (hk : k ∈ M.kernel) (g : G) : ρ (k * g) = ρ g := by
  obtain ⟨profile, _, _, hprof, _⟩ := hρ
  rw [hprof (k * g), hprof g, M.normReal_mul, M.mem_kernel_iff_normReal_eq_one.mp hk, one_mul]

/-- Every `(Λ, ε)`-cutoff is multiplicatively symmetric (`ρ g⁻¹ = ρ g`). -/
theorem IsCutoff.inv {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) (g : G) :
    ρ g⁻¹ = ρ g := by
  obtain ⟨_, _, _, _, _, _, _, _, hsymm, _, _⟩ := hρ
  exact hsymm g

/-- Every `(Λ, ε)`-cutoff is conjugate-invariant (`star (ρ g) = ρ g`). -/
theorem IsCutoff.star_eq {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) (g : G) :
    star (ρ g) = ρ g := by
  obtain ⟨profile, _, _, hprof, _⟩ := hρ
  rw [hprof g, Complex.star_def, Complex.conj_ofReal]

/-- The topological support of a `(Λ, ε)`-cutoff lies in `G_{[1/Λ, Λ]}`. -/
theorem IsCutoff.tsupport_subset {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) :
    tsupport ρ ⊆ M.symmShell Λ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hsupp, _⟩ := hρ
  exact hsupp

/-- Every `(Λ, ε)`-cutoff with `Λ > 0` has compact support. -/
theorem IsCutoff.hasCompactSupport {Λ ε : ℝ} (hΛ : 0 < Λ) {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) :
    HasCompactSupport ρ :=
  (M.isCompact_symmShell hΛ).of_isClosed_subset isClosed_closure hρ.tsupport_subset

/-- A `(Λ, ε)`-cutoff equals `1` on the inner shell `G_{[1/Λ + ε, Λ - ε]}`. -/
theorem IsCutoff.eq_one_on_inner {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ)
    {g : G} (hg : g ∈ M.shell (Icc (Λ⁻¹ + ε) (Λ - ε))) : ρ g = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hone⟩ := hρ
  exact hone g hg

/-- Every `(Λ, ε)`-cutoff vanishes outside `G_{[1/Λ, Λ]}`. -/
theorem IsCutoff.eq_zero_of_notMem_symmShell {Λ ε : ℝ} {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ)
    {g : G} (hg : g ∉ M.symmShell Λ) : ρ g = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hg (hρ.tsupport_subset h)

/-- Every `(Λ, ε)`-cutoff is Borel measurable on `G` (being continuous away from finitely many
closed norm fibers). -/
theorem IsCutoff.measurable [MeasurableSpace G] [BorelSpace G] {Λ ε : ℝ} {ρ : G → ℂ}
    (hρ : M.IsCutoff Λ ε ρ) : Measurable ρ := by
  obtain ⟨profile, S, -, hprof, -, -, hsmooth, -, -, -, -⟩ := hρ
  have hfun : ρ = fun g ↦ (profile (M.normReal g) : ℂ) := funext hprof
  rw [hfun]
  refine Complex.continuous_ofReal.measurable.comp (measurable_of_isOpen fun V hV ↦ ?_)
  set f : G → ℝ := fun g ↦ profile (M.normReal g)
  set U : Set G := M.shell (Ioi (0 : ℝ) \ (S : Set ℝ))
  have hU_open : IsOpen U :=
    (isOpen_Ioi.sdiff S.finite_toSet.isClosed).preimage M.continuous_normReal
  have hf_cont : ContinuousOn f U :=
    hsmooth.continuousOn.comp M.continuous_normReal.continuousOn fun _ hg ↦ hg
  have hdecomp : f ⁻¹' V = (U ∩ f ⁻¹' V) ∪ ⋃ t ∈ (S : Set ℝ), M.shell {t} ∩ f ⁻¹' V := by
    ext g
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_iUnion, mem_shell_iff, Set.mem_sdiff,
      mem_Ioi, Finset.mem_coe, mem_singleton_iff, U]
    constructor
    · intro hg
      by_cases hS : M.normReal g ∈ S
      · exact Or.inr ⟨M.normReal g, hS, rfl, hg⟩
      · exact Or.inl ⟨⟨M.normReal_pos g, hS⟩, hg⟩
    · rintro (⟨_, hg⟩ | ⟨_, _, _, hg⟩) <;> exact hg
  rw [hdecomp]
  refine (hf_cont.isOpen_inter_preimage hU_open hV).measurableSet.union ?_
  refine MeasurableSet.biUnion S.countable_toSet fun t _ ↦ ?_
  by_cases ht : profile t ∈ V
  · have heq : M.shell {t} ∩ f ⁻¹' V = M.shell {t} := by
      ext g
      simp only [mem_inter_iff, mem_shell_iff, mem_singleton_iff, mem_preimage, f,
        and_iff_left_iff_imp]
      intro hgt; rwa [hgt]
    rw [heq]
    exact M.measurableSet_shell (measurableSet_singleton t)
  · have heq : M.shell {t} ∩ f ⁻¹' V = ∅ := by
      ext g
      simp only [mem_inter_iff, mem_shell_iff, mem_singleton_iff, mem_preimage, mem_empty_iff_false,
        iff_false, not_and, f]
      intro hgt; rwa [hgt]
    rw [heq]
    exact MeasurableSet.empty

/-- Every `(Λ, ε)`-cutoff with `Λ > 0` belongs to `Lp` for every exponent `p : ℝ≥0∞` under any
locally finite Borel measure on `G`. -/
theorem IsCutoff.memLp [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsLocallyFiniteMeasure μ] {Λ ε : ℝ} (hΛ : 0 < Λ) {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ)
    (p : ℝ≥0∞) : MemLp ρ p μ := by
  have hfin : μ (M.symmShell Λ) ≠ ⊤ := (M.isCompact_symmShell hΛ).measure_lt_top.ne
  have hmem_ind : MemLp ((M.symmShell Λ).indicator fun _ ↦ (1 : ℝ)) p μ :=
    memLp_indicator_const p (M.measurableSet_symmShell Λ).nullMeasurableSet (1 : ℝ) (Or.inr hfin)
  refine hmem_ind.mono' hρ.measurable.aestronglyMeasurable (Eventually.of_forall fun g ↦ ?_)
  by_cases hg : g ∈ M.symmShell Λ
  · simp [Set.indicator_of_mem hg, hρ.norm_le_one g]
  · simp [Set.indicator_of_notMem hg, hρ.eq_zero_of_notMem_symmShell hg]

/-- Every `(Λ, ε)`-cutoff with `Λ > 0` is integrable with respect to any locally finite Borel
measure on `G`. -/
theorem IsCutoff.integrable [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsLocallyFiniteMeasure μ] {Λ ε : ℝ} (hΛ : 0 < Λ) {ρ : G → ℂ} (hρ : M.IsCutoff Λ ε ρ) :
    Integrable ρ μ :=
  memLp_one_iff_integrable.mp (hρ.memLp μ hΛ 1)

end CutoffLemmas

/-- Any left-invariant locally finite Borel measure assigns measure zero to the union of finitely
many norm fibers `G_S`. -/
theorem measure_shell_finset_eq_zero [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] (S : Finset ℝ) :
    μ (M.shell (S : Set ℝ)) = 0 := by
  have heq : M.shell (S : Set ℝ) = ⋃ t ∈ (S : Set ℝ), M.shell {t} := by
    ext g; simp
  rw [heq, measure_biUnion_null_iff S.countable_toSet]
  intro t _
  exact M.measure_shell_singleton_eq_zero μ t

/-- Existence of a smooth `(Λ, ε)`-cutoff on any $\mathbb{R}_{>0}$-modulated group whenever
`1 < Λ`, `0 < ε`, and `Λ⁻¹ + ε ≤ Λ - ε`. Constructed by pulling back a symmetric `ContDiffBump`
around `0 ∈ ℝ` along `g ↦ log |g|_G`. -/
theorem exists_isSmoothCutoff {Λ ε : ℝ} (hΛ : 1 < Λ) (hε : 0 < ε) (hgap : Λ⁻¹ + ε ≤ Λ - ε) :
    ∃ ρ : G → ℂ, M.IsSmoothCutoff Λ ε ρ := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hlogΛ_pos : 0 < Real.log Λ := Real.log_pos hΛ
  have hlo_pos : 0 < Λ⁻¹ + ε := by positivity
  have hhi_pos : 0 < Λ - ε := hlo_pos.trans_le hgap
  have hlo_gt : Λ⁻¹ < Λ⁻¹ + ε := lt_add_of_pos_right _ hε
  have hhi_lt : Λ - ε < Λ := sub_lt_self _ hε
  have hr1 : -Real.log (Λ⁻¹ + ε) < Real.log Λ := by
    have h := Real.log_lt_log (inv_pos.mpr hΛ_pos) hlo_gt
    rw [Real.log_inv] at h
    linarith
  have hr2 : Real.log (Λ - ε) < Real.log Λ := Real.log_lt_log hhi_pos hhi_lt
  set rIn : ℝ := max (max (-Real.log (Λ⁻¹ + ε)) (Real.log (Λ - ε))) (Real.log Λ / 2)
  set rOut : ℝ := Real.log Λ
  have hrIn_pos : 0 < rIn := lt_of_lt_of_le (half_pos hlogΛ_pos) (le_max_right _ _)
  have hrIn_lt : rIn < rOut :=
    max_lt (max_lt hr1 hr2) (half_lt_self hlogΛ_pos)
  let b : ContDiffBump (0 : ℝ) := ⟨rIn, rOut, hrIn_pos, hrIn_lt⟩
  let profile : ℝ → ℝ := fun t ↦ b (Real.log t)
  let ρ : G → ℂ := fun g ↦ (profile (M.normReal g) : ℂ)
  refine ⟨ρ, profile, fun _ ↦ rfl, fun t _ ↦ ⟨b.nonneg, b.le_one⟩, ?_, ?_, ?_, ?_, ?_⟩
  · -- `sSup (range fun g ↦ ‖ρ g‖) = 1`, attained at `g = 1`.
    have hle_all : ∀ g : G, ‖ρ g‖ ≤ 1 := fun g ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
      exact b.le_one
    have hat1 : ‖ρ 1‖ = 1 := by
      have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self hrIn_pos.le)
      simp [ρ, profile, hb0]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨g, rfl⟩; exact hle_all g
    · rw [← hat1]
      exact le_csSup ⟨1, by rintro _ ⟨g, rfl⟩; exact hle_all g⟩ ⟨1, rfl⟩
  · -- Smoothness of `t ↦ b (log t)` on `(0, ∞)`.
    exact b.contDiff.comp_contDiffOn
      (fun t (ht : 0 < t) ↦ (Real.contDiffAt_log.mpr ht.ne').contDiffWithinAt)
  · -- Multiplicative symmetry `ρ g⁻¹ = ρ g` via `b.neg`.
    intro g
    simp only [ρ, profile, normReal_inv, Real.log_inv]
    congr 1
    exact b.neg _
  · -- Support inside `G_{[1/Λ, Λ]}`.
    refine closure_minimal (fun g hg ↦ ?_) (M.isClosed_symmShell Λ)
    have hne : b (Real.log (M.normReal g)) ≠ 0 := by
      intro h0
      exact hg (by simp [ρ, profile, h0])
    have hmem : Real.log (M.normReal g) ∈ Metric.ball (0 : ℝ) rOut := by
      rw [← b.support_eq]
      exact hne
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hmem
    rw [mem_symmShell_iff]
    constructor
    · have h1 := Real.exp_le_exp.mpr hmem.1.le
      rwa [Real.exp_neg, Real.exp_log hΛ_pos, Real.exp_log (M.normReal_pos g)] at h1
    · have h2 := Real.exp_le_exp.mpr hmem.2.le
      rwa [Real.exp_log hΛ_pos, Real.exp_log (M.normReal_pos g)] at h2
  · -- Identically `1` on `G_{[1/Λ + ε, Λ - ε]}`.
    intro g hg
    have hlo_le : Real.log (Λ⁻¹ + ε) ≤ Real.log (M.normReal g) :=
      Real.log_le_log hlo_pos hg.1
    have hhi_le : Real.log (M.normReal g) ≤ Real.log (Λ - ε) :=
      Real.log_le_log (M.normReal_pos g) hg.2
    have h1 : -rIn ≤ Real.log (M.normReal g) := by
      have : -Real.log (Λ⁻¹ + ε) ≤ rIn :=
        (le_max_left _ _).trans (le_max_left _ _)
      linarith
    have h2 : Real.log (M.normReal g) ≤ rIn :=
      hhi_le.trans ((le_max_right _ _).trans (le_max_left _ _))
    have hball : Real.log (M.normReal g) ∈ Metric.closedBall (0 : ℝ) rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact abs_le.mpr ⟨h1, h2⟩
    simp [ρ, profile, b.one_of_mem_closedBall hball]

/-- The sharp shell indicator cutoff `1_{G_{[1/Λ, Λ]}} : G → ℂ`, providing a canonical non-smooth
`(Λ, ε)`-cutoff with jump-discontinuity locus `{Λ⁻¹, Λ}`. -/
@[expose] def sharpCutoff (Λ : ℝ) (g : G) : ℂ :=
  (M.symmShell Λ).indicator (fun _ ↦ (1 : ℂ)) g

theorem sharpCutoff_def (Λ : ℝ) (g : G) :
    M.sharpCutoff Λ g = (M.symmShell Λ).indicator (fun _ ↦ (1 : ℂ)) g := rfl

@[simp]
theorem sharpCutoff_of_mem {Λ : ℝ} {g : G} (hg : g ∈ M.symmShell Λ) :
    M.sharpCutoff Λ g = 1 :=
  Set.indicator_of_mem hg _

@[simp]
theorem sharpCutoff_of_notMem {Λ : ℝ} {g : G} (hg : g ∉ M.symmShell Λ) :
    M.sharpCutoff Λ g = 0 :=
  Set.indicator_of_notMem hg _

/-- The sharp shell indicator `1_{G_{[1/Λ, Λ]}}` is a `(Λ, ε)`-cutoff whenever `1 < Λ` and
`0 ≤ ε`. Its jump-discontinuity set is `{Λ⁻¹, Λ}`. -/
theorem isCutoff_sharpCutoff {Λ ε : ℝ} (hΛ : 1 < Λ) (hε : 0 ≤ ε) :
    M.IsCutoff Λ ε (M.sharpCutoff Λ) := by
  have hΛ_pos : 0 < Λ := zero_lt_one.trans hΛ
  have hinv_lt : Λ⁻¹ < Λ := (inv_lt_one_of_one_lt₀ hΛ).trans hΛ
  let profile : ℝ → ℝ := (Icc Λ⁻¹ Λ).indicator (fun _ ↦ (1 : ℝ))
  let S : Finset ℝ := {Λ⁻¹, Λ}
  have hprof_lt : ∀ x < Λ⁻¹, profile =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := fun x hx ↦
    Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
      Set.indicator_of_notMem (s := Icc Λ⁻¹ Λ) (fun h ↦ not_le_of_gt hy h.1) _
  have hprof_mid : ∀ x ∈ Ioo Λ⁻¹ Λ, profile =ᶠ[𝓝 x] (fun _ ↦ (1 : ℝ)) := fun x hx ↦
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦
      Set.indicator_of_mem (s := Icc Λ⁻¹ Λ) ⟨hy.1.le, hy.2.le⟩ _
  have hprof_gt : ∀ x > Λ, profile =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := fun x hx ↦
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦
      Set.indicator_of_notMem (s := Icc Λ⁻¹ Λ) (fun h ↦ not_le_of_gt hy h.2) _
  have hconst_deriv : ∀ (n : ℕ) (x : ℝ),
      iteratedDeriv n (fun _ : ℝ ↦ (1 : ℝ)) x = if n = 0 then 1 else 0 := fun n x ↦ by
    cases n with
    | zero => simp
    | succ k =>
      have h0 : deriv (fun _ : ℝ ↦ (1 : ℝ)) = 0 := funext fun y ↦ deriv_const y (1 : ℝ)
      simp [iteratedDeriv_succ', h0]
  refine ⟨profile, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact inv_pos.mpr hΛ_pos
    · exact hΛ_pos
  · intro g
    by_cases hg : g ∈ M.symmShell Λ
    · have hg' : M.normReal g ∈ Icc Λ⁻¹ Λ := hg
      simp [sharpCutoff, profile, Set.indicator_of_mem hg, Set.indicator_of_mem hg']
    · have hg' : M.normReal g ∉ Icc Λ⁻¹ Λ := hg
      simp [sharpCutoff, profile, Set.indicator_of_notMem hg, Set.indicator_of_notMem hg']
  · intro t _
    by_cases ht : t ∈ Icc Λ⁻¹ Λ <;> simp [profile, ht]
  · have hle_all : ∀ g : G, ‖M.sharpCutoff Λ g‖ ≤ 1 := fun g ↦ by
      by_cases hg : g ∈ M.symmShell Λ <;> simp [sharpCutoff, hg]
    have h1_mem : (1 : G) ∈ M.symmShell Λ := by
      simp [mem_symmShell_iff, (inv_lt_one_of_one_lt₀ hΛ).le, hΛ.le]
    have hat1 : ‖M.sharpCutoff Λ 1‖ = 1 := by simp [sharpCutoff, h1_mem]
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) ?_
    · rintro _ ⟨g, rfl⟩; exact hle_all g
    · rw [← hat1]
      exact le_csSup ⟨1, by rintro _ ⟨g, rfl⟩; exact hle_all g⟩ ⟨1, rfl⟩
  · intro x hx
    have hx_notS : x ≠ Λ⁻¹ ∧ x ≠ Λ := by
      simpa [S, Set.mem_sdiff, Finset.mem_coe] using hx.2
    rcases lt_or_gt_of_ne hx_notS.1 with h1 | h1
    · exact (contDiffAt_const.congr_of_eventuallyEq (hprof_lt x h1)).contDiffWithinAt
    · rcases lt_or_gt_of_ne hx_notS.2 with h2 | h2
      · exact (contDiffAt_const.congr_of_eventuallyEq (hprof_mid x ⟨h1, h2⟩)).contDiffWithinAt
      · exact (contDiffAt_const.congr_of_eventuallyEq (hprof_gt x h2)).contDiffWithinAt
  · intro t₀ ht₀ n
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht₀
    rcases ht₀ with ht₀ | ht₀
    · rw [ht₀]
      refine ⟨⟨0, tendsto_const_nhds.congr' ?_⟩,
        ⟨if n = 0 then 1 else 0, tendsto_const_nhds.congr' ?_⟩⟩
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x < Λ⁻¹)
        rw [(hprof_lt x hx).iteratedDeriv_eq n]
        simp
      · filter_upwards [Ioo_mem_nhdsGT hinv_lt] with x hx
        rw [(hprof_mid x hx).iteratedDeriv_eq n, hconst_deriv]
    · rw [ht₀]
      refine ⟨⟨if n = 0 then 1 else 0, tendsto_const_nhds.congr' ?_⟩,
        ⟨0, tendsto_const_nhds.congr' ?_⟩⟩
      · filter_upwards [Ioo_mem_nhdsLT hinv_lt] with x hx
        rw [(hprof_mid x hx).iteratedDeriv_eq n, hconst_deriv]
      · filter_upwards [self_mem_nhdsWithin] with x (hx : Λ < x)
        rw [(hprof_gt x hx).iteratedDeriv_eq n]
        simp
  · intro g
    by_cases hg : g ∈ M.symmShell Λ
    · simp [sharpCutoff, hg, (M.inv_mem_symmShell_iff hΛ_pos).mpr hg]
    · simp [sharpCutoff, hg, mt (M.inv_mem_symmShell_iff hΛ_pos).mp hg]
  · refine closure_minimal (fun g hg ↦ ?_) (M.isClosed_symmShell Λ)
    by_contra hnot
    exact hg (M.sharpCutoff_of_notMem hnot)
  · intro g hg
    refine M.sharpCutoff_of_mem ⟨?_, ?_⟩
    · linarith [hg.1]
    · linarith [hg.2]

end Basic

/-! ### Concrete realizations of $\mathbb{R}_{>0}$-modulated groups -/

section Instances

/-- The multiplicative group `ℝ>0 = ℝ≥0ˣ` is canonically an $\mathbb{R}_{>0}$-modulated group
with identity module and identity section. -/
def nnrealUnits : ModulatedGroup ℝ≥0ˣ where
  norm := ContinuousMonoidHom.id ℝ≥0ˣ
  isProperMap_norm := isProperMap_id
  sectionHom := ContinuousMonoidHom.id ℝ≥0ˣ
  norm_sectionHom _ := rfl

@[simp, grind =]
theorem nnrealUnits_norm (u : ℝ≥0ˣ) : nnrealUnits.norm u = u := by rfl

@[simp, grind =]
theorem nnrealUnits_normReal (u : ℝ≥0ˣ) : nnrealUnits.normReal u = nnrealUnitsToReal u := by rfl

@[simp, grind =]
theorem nnrealUnits_sectionHom (u : ℝ≥0ˣ) : nnrealUnits.sectionHom u = u := by rfl

/-- The product `K × ℝ≥0ˣ` of any compact Hausdorff abelian topological group `K` with `ℝ>0` is
an $\mathbb{R}_{>0}$-modulated group with projection module `Prod.snd` and section `t ↦ (1, t)`. -/
def prodCompact (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] : ModulatedGroup (K × ℝ≥0ˣ) where
  norm :=
    { toMonoidHom := MonoidHom.snd K ℝ≥0ˣ
      continuous_toFun := continuous_snd }
  isProperMap_norm := isProperMap_snd_of_compactSpace
  sectionHom :=
    { toMonoidHom := MonoidHom.inr K ℝ≥0ˣ
      continuous_toFun := continuous_const.prodMk continuous_id }
  norm_sectionHom _ := rfl

@[simp, grind =]
theorem prodCompact_norm (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (p : K × ℝ≥0ˣ) :
    (prodCompact K).norm p = p.2 := by rfl

@[simp, grind =]
theorem prodCompact_normReal (K : Type*) [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] (p : K × ℝ≥0ˣ) :
    (prodCompact K).normReal p = nnrealUnitsToReal p.2 := by rfl

@[simp, grind =]
theorem prodCompact_sectionHom (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (t : ℝ≥0ˣ) :
    (prodCompact K).sectionHom t = (1, t) := by rfl

/-- The compact kernel of `prodCompact K` is nontrivial whenever `K` is nontrivial. -/
theorem nontrivial_kernel_prodCompact (K : Type*) [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [Nontrivial K] :
    Nontrivial (prodCompact K).kernel := by
  obtain ⟨k, hk⟩ := exists_ne (1 : K)
  refine ⟨⟨⟨(k, 1), rfl⟩, ⟨(1, 1), rfl⟩, ?_⟩⟩
  intro h
  exact hk (congrArg (fun x : (prodCompact K).kernel ↦ (x : K × ℝ≥0ˣ).1) h)

/-- The idele class group `C_K = 𝕀_K / Kˣ` of any number field `K`, equipped with the idele class
norm and the continuous section at an infinite place `w`, is an $\mathbb{R}_{>0}$-modulated
Hausdorff locally compact abelian group. -/
def ideleClassGroup (K : Type*) [Field K] [NumberField K] (w : NumberField.InfinitePlace K) :
    ModulatedGroup (NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) :=
  ofSection
    { toMonoidHom := TauCeti.GlobalNumberFields.ideleClassNorm
      continuous_toFun := TauCeti.GlobalNumberFields.continuous_ideleClassNorm }
    (TauCeti.GlobalNumberFields.ideleClassNormSection K w)
    (TauCeti.GlobalNumberFields.ideleClassNorm_ideleClassNormSection w)
    (by
      have hker :
          ({ toMonoidHom := TauCeti.GlobalNumberFields.ideleClassNorm (K := K)
             continuous_toFun := TauCeti.GlobalNumberFields.continuous_ideleClassNorm } :
            NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K →ₜ* ℝ≥0ˣ).toMonoidHom.ker =
            TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K := by
        ext x
        simp [TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff]
      rw [hker]
      exact TauCeti.GlobalNumberFields.IdeleClassGroup.isCompact_normOne K)

@[simp]
theorem ideleClassGroup_norm (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K)
    (x : NumberField.IdeleClassGroup (NumberField.RingOfIntegers K) K) :
    (ideleClassGroup K w).norm x = TauCeti.GlobalNumberFields.ideleClassNorm x := by rfl

@[simp]
theorem ideleClassGroup_sectionHom (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) (t : ℝ≥0ˣ) :
    (ideleClassGroup K w).sectionHom t =
      TauCeti.GlobalNumberFields.ideleClassNormSection K w t := by rfl

/-- The kernel of `ModulatedGroup.ideleClassGroup K w` coincides with the compact norm-one idele
class group `C_K¹`. -/
theorem ideleClassGroup_kernel (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) :
    (ideleClassGroup K w).kernel = TauCeti.GlobalNumberFields.IdeleClassGroup.normOne K := by
  ext x
  simp [mem_kernel_iff, TauCeti.GlobalNumberFields.IdeleClassGroup.mem_normOne_iff]

end Instances

end ModulatedGroup

end MeasureTheory

