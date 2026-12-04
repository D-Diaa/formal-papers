/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.TiltingWittTheta
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.RingTheory.Perfectoid.DeRhamPeriod
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Fontaine Galois Actions, Cyclotomic Uniformizer, and Henselian Algebraic Lifts

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops the
Galois actions on $\mathbb{C}_\ell$ and Fontaine's de Rham period rings
$B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$ and
$B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$, the local decomposition representation
interface, Fontaine's cyclotomic uniformizer $t$, and the canonical
$G_{\mathbb{Q}_\ell}$-equivariant
Henselian $\mathbb{Q}_\ell$-algebra embeddings of $\overline{\mathbb{Q}}_\ell$ into
$B_{\mathrm{dR}}^+$ and $B_{\mathrm{dR}}$, following Tate (1967) and Fontaine (1994):

1. **Fontaine Galois actions and local decomposition interface**:
   `padicComplexGalEquiv`, `continuous_orbit_padicComplexGalEquiv`, `bDeRhamPlusGalEquiv`,
   `bDeRhamGalEquiv`, `padicToBDeRhamPlus`, `padicToBDeRham`, `glToRepresentation`,
   `localDecompSubgroup`, `localDecompToGlobal`, `localDecompQellRep`,
   `localCyclotomicCharacter_localDecompToGlobal`, and
   `cyclotomicCharacterPow_localDecompToGlobal`.
2. **Cyclotomic uniformizer and canonical Henselian algebraic lifting**:
   `fontaineThetaDeRhamField_bDeRhamPlusGalEquiv`, `fontaineThetaDeRhamField_padicToBDeRhamPlus`,
   `exists_padicBDeRham_cyclotomic_unit`, `padicAlgClToBDeRhamPlus`, and `padicAlgClToBDeRham`.

## Source correspondence

Corresponds to `PeriodLifts.tex` (`\label{sec:pra-pl-overview}`).
-/

public noncomputable section

open Ideal IsLocalRing Matrix NumberField Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped BigOperators PaperLib.FontaineTheory.DeRhamValuation
open scoped MatrixGroups nonZeroDivisors Topology

namespace PaperLib
namespace GaloisRepresentation

/-! ### 1. Fontaine Galois Actions and Local Decomposition Interface -/

section FontaineGaloisActions

private abbrev galEquiv {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  g

variable (ℓ : ℕ) [Fact ℓ.Prime]

private lemma uniformContinuous_padicAlgCl_gal (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    UniformContinuous (galEquiv g).toRingHom :=
  (AddMonoidHomClass.isometry_of_norm (galEquiv g).toRingHom
    (AlgEquiv.norm_apply (galEquiv g))).uniformContinuous

private def padicComplexGalRingHom (g : Field.absoluteGaloisGroup ℚ_[ℓ]) : ℂ_[ℓ] →+* ℂ_[ℓ] :=
  UniformSpace.Completion.mapRingHom (galEquiv g).toRingHom
    (uniformContinuous_padicAlgCl_gal ℓ g).continuous

private lemma padicComplexGalRingHom_coe (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : PadicAlgCl ℓ) :
    padicComplexGalRingHom ℓ g (x : ℂ_[ℓ]) = ((galEquiv g) x : ℂ_[ℓ]) :=
  UniformSpace.Completion.mapRingHom_coe (uniformContinuous_padicAlgCl_gal ℓ g).continuous x

private lemma continuous_padicComplexGalRingHom (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    Continuous (padicComplexGalRingHom ℓ g) :=
  UniformSpace.Completion.continuous_extension

/-- Canonical isometric ring automorphism of $\mathbb{C}_\ell$ induced by
$g \in \mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell)$. -/
def padicComplexGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) : ℂ_[ℓ] ≃+* ℂ_[ℓ] :=
  { padicComplexGalRingHom ℓ g with
    invFun := padicComplexGalRingHom ℓ g⁻¹
    left_inv := fun z ↦ by
      refine UniformSpace.Completion.induction_on z
        (isClosed_eq ((continuous_padicComplexGalRingHom ℓ g⁻¹).comp
          (continuous_padicComplexGalRingHom ℓ g)) continuous_id) fun x ↦ ?_
      change padicComplexGalRingHom ℓ g⁻¹
        (padicComplexGalRingHom ℓ g (x : ℂ_[ℓ])) = (x : ℂ_[ℓ])
      rw [padicComplexGalRingHom_coe, padicComplexGalRingHom_coe]
      exact congrArg (Coe.coe : PadicAlgCl ℓ → ℂ_[ℓ]) ((galEquiv g).symm_apply_apply x)
    right_inv := fun z ↦ by
      refine UniformSpace.Completion.induction_on z
        (isClosed_eq ((continuous_padicComplexGalRingHom ℓ g).comp
          (continuous_padicComplexGalRingHom ℓ g⁻¹)) continuous_id) fun x ↦ ?_
      change padicComplexGalRingHom ℓ g
        (padicComplexGalRingHom ℓ g⁻¹ (x : ℂ_[ℓ])) = (x : ℂ_[ℓ])
      rw [padicComplexGalRingHom_coe, padicComplexGalRingHom_coe]
      exact congrArg (Coe.coe : PadicAlgCl ℓ → ℂ_[ℓ]) ((galEquiv g).apply_symm_apply x) }

/-- Coercion compatibility of `padicComplexGalEquiv` on algebraic elements. -/
@[simp, grind =]
theorem padicComplexGalEquiv_coe (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    padicComplexGalEquiv ℓ g (x : ℂ_[ℓ]) = (AlgEquiv.toRingEquiv g x : ℂ_[ℓ]) :=
  padicComplexGalRingHom_coe ℓ g x

/-- Identity Galois element acts trivially on $\mathbb{C}_\ell$. -/
@[simp, grind =]
theorem padicComplexGalEquiv_one :
    padicComplexGalEquiv ℓ 1 = RingEquiv.refl ℂ_[ℓ] := by
  apply RingEquiv.ext
  intro z
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_padicComplexGalRingHom ℓ 1) continuous_id) fun x ↦ ?_
  change padicComplexGalEquiv ℓ 1 (x : ℂ_[ℓ]) = (x : ℂ_[ℓ])
  rw [padicComplexGalEquiv_coe]
  rfl

/-- Multiplicative composition law for `padicComplexGalEquiv`. -/
theorem padicComplexGalEquiv_mul (g h : Field.absoluteGaloisGroup ℚ_[ℓ]) (z : ℂ_[ℓ]) :
    padicComplexGalEquiv ℓ (g * h) z =
      padicComplexGalEquiv ℓ g (padicComplexGalEquiv ℓ h z) := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_padicComplexGalRingHom ℓ (g * h))
      ((continuous_padicComplexGalRingHom ℓ g).comp
        (continuous_padicComplexGalRingHom ℓ h))) fun x ↦ ?_
  rw [padicComplexGalEquiv_coe, padicComplexGalEquiv_coe, padicComplexGalEquiv_coe]
  rfl

/-- Every $g \in G_{\mathbb{Q}_\ell}$ acts isometrically on $\mathbb{C}_\ell$. -/
@[simp, grind =]
theorem norm_padicComplexGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (z : ℂ_[ℓ]) :
    ‖padicComplexGalEquiv ℓ g z‖ = ‖z‖ := by
  refine UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_norm.comp (continuous_padicComplexGalRingHom ℓ g))
      continuous_norm) fun x ↦ ?_
  change ‖padicComplexGalEquiv ℓ g (x : ℂ_[ℓ])‖ = ‖(x : ℂ_[ℓ])‖
  rw [padicComplexGalEquiv_coe, PadicComplex.norm_extends ℓ, PadicComplex.norm_extends ℓ]
  exact AlgEquiv.norm_apply (galEquiv g) x

/-- Continuity of the ring automorphism `padicComplexGalEquiv ℓ g` on $\mathbb{C}_\ell$. -/
theorem continuous_padicComplexGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    Continuous (padicComplexGalEquiv ℓ g) :=
  continuous_padicComplexGalRingHom ℓ g

/-- Orbital continuity of $g \mapsto g(z)$ from the Krull topology on $G_{\mathbb{Q}_\ell}$ to the
$p$-adic norm topology on $\mathbb{C}_\ell$. -/
theorem continuous_orbit_padicComplexGalEquiv (z : ℂ_[ℓ]) :
    Continuous (fun g : Field.absoluteGaloisGroup ℚ_[ℓ] ↦ padicComplexGalEquiv ℓ g z) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp UniformSpace.Completion.denseRange_coe z
    (ε / 2) (half_pos hε)
  have hnorm_zx : ‖z - (x : ℂ_[ℓ])‖ < ε / 2 := by
    rw [dist_comm, dist_eq_norm] at hx
    simpa only [norm_sub_rev] using hx
  let F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := IntermediateField.adjoin ℚ_[ℓ] {x}
  have _ : FiniteDimensional ℚ_[ℓ] F :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) x)
  let U : Set (Field.absoluteGaloisGroup ℚ_[ℓ]) :=
    (fun g : Field.absoluteGaloisGroup ℚ_[ℓ] ↦ g₀⁻¹ * g) ⁻¹'
      (F.fixingSubgroup : Set Gal(PadicAlgCl ℓ/ℚ_[ℓ]))
  have hU_open : IsOpen U := F.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)
  have hg₀_mem : g₀ ∈ U := by
    change g₀⁻¹ * g₀ ∈ F.fixingSubgroup
    rw [inv_mul_cancel]
    exact F.fixingSubgroup.one_mem
  refine Filter.eventually_of_mem (hU_open.mem_nhds hg₀_mem) fun g hg ↦ ?_
  have hfix : (galEquiv (g₀⁻¹ * g)) x = x :=
    (IntermediateField.mem_fixingSubgroup_iff F (g₀⁻¹ * g)).mp hg x
      (IntermediateField.mem_adjoin_simple_self ℚ_[ℓ] x)
  have hgx : (galEquiv g) x = (galEquiv g₀) x := by
    have h1 := congrArg (galEquiv g₀) hfix
    change (galEquiv (g₀ * (g₀⁻¹ * g))) x = (galEquiv g₀) x at h1
    rwa [mul_inv_cancel_left] at h1
  have hgxC : padicComplexGalEquiv ℓ g (x : ℂ_[ℓ]) = padicComplexGalEquiv ℓ g₀ (x : ℂ_[ℓ]) := by
    rw [padicComplexGalEquiv_coe, padicComplexGalEquiv_coe]
    exact congrArg (Coe.coe : PadicAlgCl ℓ → ℂ_[ℓ]) hgx
  rw [dist_eq_norm]
  have hsplit : padicComplexGalEquiv ℓ g z - padicComplexGalEquiv ℓ g₀ z =
      padicComplexGalEquiv ℓ g (z - (x : ℂ_[ℓ])) -
        padicComplexGalEquiv ℓ g₀ (z - (x : ℂ_[ℓ])) := by
    rw [map_sub, map_sub, hgxC, sub_sub_sub_cancel_right]
  rw [hsplit]
  calc ‖padicComplexGalEquiv ℓ g (z - (x : ℂ_[ℓ])) -
          padicComplexGalEquiv ℓ g₀ (z - (x : ℂ_[ℓ]))‖
      ≤ ‖padicComplexGalEquiv ℓ g (z - (x : ℂ_[ℓ]))‖ +
          ‖padicComplexGalEquiv ℓ g₀ (z - (x : ℂ_[ℓ]))‖ := norm_sub_le _ _
    _ = ‖z - (x : ℂ_[ℓ])‖ + ‖z - (x : ℂ_[ℓ])‖ := by
          rw [norm_padicComplexGalEquiv, norm_padicComplexGalEquiv]
    _ < ε / 2 + ε / 2 := add_lt_add hnorm_zx hnorm_zx
    _ = ε := add_halves ε

/-- Semiring Galois action of $G_{\mathbb{Q}_\ell}$ on $\mathbb{C}_\ell$. -/
scoped instance instMulSemiringActionPadicComplex :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) ℂ_[ℓ] where
  smul g z := padicComplexGalEquiv ℓ g z
  one_smul z := by
    change padicComplexGalEquiv ℓ 1 z = z
    rw [padicComplexGalEquiv_one]
    rfl
  mul_smul g h z := padicComplexGalEquiv_mul ℓ g h z
  smul_zero g := map_zero (padicComplexGalEquiv ℓ g)
  smul_add g x y := map_add (padicComplexGalEquiv ℓ g) x y
  smul_one g := map_one (padicComplexGalEquiv ℓ g)
  smul_mul g x y := map_mul (padicComplexGalEquiv ℓ g) x y

/-- $\mathbb{Q}_\ell$-linearity of the $G_{\mathbb{Q}_\ell}$-action on $\mathbb{C}_\ell$. -/
scoped instance instSMulCommClassPadicComplex :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ] ℂ_[ℓ] where
  smul_comm g c z := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change padicComplexGalEquiv ℓ g (algebraMap ℚ_[ℓ] ℂ_[ℓ] c * z) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] c * padicComplexGalEquiv ℓ g z
    rw [map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ],
      ← PadicComplex.coe_eq ℓ, padicComplexGalEquiv_coe]
    change ((galEquiv g) (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c) : ℂ_[ℓ]) = _
    rw [(galEquiv g).commutes, PadicComplex.coe_eq ℓ]

/-- Restricted $G_{\mathbb{Q}_\ell}$-action on `powerBoundedSubring ℂ_[ℓ]`. -/
scoped instance instMulSemiringActionPowerBoundedPadicComplex :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) where
  smul g x :=
    ⟨padicComplexGalEquiv ℓ g x.1,
      mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr <| by
        rw [norm_padicComplexGalEquiv]
        exact isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.2))⟩
  one_smul x := Subtype.ext (one_smul (Field.absoluteGaloisGroup ℚ_[ℓ]) x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)
  smul_zero _ := Subtype.ext (map_zero _)
  smul_add _ x y := Subtype.ext (map_add _ x.1 y.1)
  smul_one _ := Subtype.ext (map_one _)
  smul_mul _ x y := Subtype.ext (map_mul _ x.1 y.1)

private abbrev WittInvP :=
  Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))

/-- Canonical ring automorphism of Fontaine's integral de Rham period ring
`BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ` induced by
$g \in \mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell)$. -/
@[expose] def bDeRhamPlusGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ ≃+*
      BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g

/-- Identity Galois element acts trivially on `BDeRhamPlus`. -/
@[simp, grind =]
theorem bDeRhamPlusGalEquiv_one :
    bDeRhamPlusGalEquiv ℓ 1 = RingEquiv.refl (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  RingEquiv.ext (FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_one_apply ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]))

/-- Multiplicative composition law for `bDeRhamPlusGalEquiv`. -/
theorem bDeRhamPlusGalEquiv_mul (g h : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    bDeRhamPlusGalEquiv ℓ (g * h) x =
      bDeRhamPlusGalEquiv ℓ g (bDeRhamPlusGalEquiv ℓ h x) :=
  (FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_mul_apply ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g h x).symm

/-- Semiring Galois action of $G_{\mathbb{Q}_\ell}$ on `BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ`.
-/
scoped instance instMulSemiringActionBDeRhamPlus :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) where
  smul g z := bDeRhamPlusGalEquiv ℓ g z
  one_smul z := by
    change bDeRhamPlusGalEquiv ℓ 1 z = z
    rw [bDeRhamPlusGalEquiv_one]
    rfl
  mul_smul g h z := bDeRhamPlusGalEquiv_mul ℓ g h z
  smul_zero g := map_zero (bDeRhamPlusGalEquiv ℓ g)
  smul_add g x y := map_add (bDeRhamPlusGalEquiv ℓ g) x y
  smul_one g := map_one (bDeRhamPlusGalEquiv ℓ g)
  smul_mul g x y := map_mul (bDeRhamPlusGalEquiv ℓ g) x y

/-- Canonical ring automorphism of Fontaine's de Rham period field
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ` induced by
$g \in \mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell)$. -/
@[expose] def bDeRhamGalEquiv (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ ≃+*
      BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g

/-- Compatibility of `bDeRhamGalEquiv` with `algebraMap` from `BDeRhamPlus`. -/
@[simp, grind =]
theorem bDeRhamGalEquiv_algebraMap (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    bDeRhamGalEquiv ℓ g (algebraMap _ _ x) =
      algebraMap _ _ (bDeRhamPlusGalEquiv ℓ g x) :=
  FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g x

/-- Identity Galois element acts trivially on `BDeRham`. -/
@[simp, grind =]
theorem bDeRhamGalEquiv_one :
    bDeRhamGalEquiv ℓ 1 = RingEquiv.refl (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  apply RingEquiv.ext
  intro z
  have hhom : (bDeRhamGalEquiv ℓ 1).toRingHom =
      RingHom.id (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
    refine IsLocalization.ringHom_ext (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)⁰ ?_
    ext x
    change bDeRhamGalEquiv ℓ 1 (algebraMap _ _ x) = algebraMap _ _ x
    rw [bDeRhamGalEquiv_algebraMap, bDeRhamPlusGalEquiv_one, RingEquiv.refl_apply]
  exact RingHom.congr_fun hhom z

/-- Multiplicative composition law for `bDeRhamGalEquiv`. -/
theorem bDeRhamGalEquiv_mul (g h : Field.absoluteGaloisGroup ℚ_[ℓ])
    (z : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    bDeRhamGalEquiv ℓ (g * h) z =
      bDeRhamGalEquiv ℓ g (bDeRhamGalEquiv ℓ h z) := by
  have hhom : (bDeRhamGalEquiv ℓ (g * h)).toRingHom =
      (bDeRhamGalEquiv ℓ g).toRingHom.comp (bDeRhamGalEquiv ℓ h).toRingHom := by
    refine IsLocalization.ringHom_ext (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)⁰ ?_
    ext x
    change bDeRhamGalEquiv ℓ (g * h) (algebraMap _ _ x) =
      bDeRhamGalEquiv ℓ g (bDeRhamGalEquiv ℓ h (algebraMap _ _ x))
    rw [bDeRhamGalEquiv_algebraMap, bDeRhamGalEquiv_algebraMap, bDeRhamGalEquiv_algebraMap,
      bDeRhamPlusGalEquiv_mul]
  exact RingHom.congr_fun hhom z

/-- Semiring Galois action of $G_{\mathbb{Q}_\ell}$ on `BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
scoped instance instMulSemiringActionBDeRham :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) where
  smul g z := bDeRhamGalEquiv ℓ g z
  one_smul z := by
    change bDeRhamGalEquiv ℓ 1 z = z
    rw [bDeRhamGalEquiv_one]
    rfl
  mul_smul g h z := bDeRhamGalEquiv_mul ℓ g h z
  smul_zero g := map_zero (bDeRhamGalEquiv ℓ g)
  smul_add g x y := map_add (bDeRhamGalEquiv ℓ g) x y
  smul_one g := map_one (bDeRhamGalEquiv ℓ g)
  smul_mul g x y := map_mul (bDeRhamGalEquiv ℓ g) x y

private def padicIntToBDeRhamPlus :
    ℤ_[ℓ] →+* BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (algebraMap (WittInvP ℓ) (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
    ((algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])) (WittInvP ℓ)).comp
      (PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ])))

private def padicIntToBDeRham :
    ℤ_[ℓ] →+* BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp (padicIntToBDeRhamPlus ℓ)

private lemma isUnit_padicIntToBDeRhamPlus_nonZeroDivisors (y : (ℤ_[ℓ])⁰) :
    IsUnit (padicIntToBDeRhamPlus ℓ y) := by
  have hy : (y : ℤ_[ℓ]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
  have hℓ_witt : IsUnit (ℓ : WittInvP ℓ) := by
    simpa [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (S := WittInvP ℓ)
        (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
  have hℓ_plus : IsUnit (ℓ : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
    simpa [map_natCast] using
      hℓ_witt.map (algebraMap (WittInvP ℓ) (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ))
  have hy_eq := congrArg (padicIntToBDeRhamPlus ℓ) (PadicInt.unitCoeff_spec hy)
  rw [hy_eq, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff hy).isUnit.map (padicIntToBDeRhamPlus ℓ)).mul
    (hℓ_plus.pow (y : ℤ_[ℓ]).valuation)

private lemma isUnit_padicIntToBDeRham_nonZeroDivisors (y : (ℤ_[ℓ])⁰) :
    IsUnit (padicIntToBDeRham ℓ y) :=
  (isUnit_padicIntToBDeRhamPlus_nonZeroDivisors ℓ y).map
    (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ))

/-- Canonical ring homomorphism
$\mathbb{Q}_\ell \to+* B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$ lifting
$\mathbb{Z}_\ell \to A_{\mathrm{inf}}(\mathcal{O}_{\mathbb{C}_\ell}) \to
B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$. -/
def padicToBDeRhamPlus :
    ℚ_[ℓ] →+* BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  IsLocalization.lift (M := (ℤ_[ℓ])⁰) (S := ℚ_[ℓ])
    (isUnit_padicIntToBDeRhamPlus_nonZeroDivisors ℓ)

/-- Canonical ring homomorphism
$\mathbb{Q}_\ell \to+* B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$ lifting
$\mathbb{Z}_\ell \to A_{\mathrm{inf}}(\mathcal{O}_{\mathbb{C}_\ell}) \to
B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell}) \to
B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$. -/
def padicToBDeRham :
    ℚ_[ℓ] →+* BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  IsLocalization.lift (M := (ℤ_[ℓ])⁰) (S := ℚ_[ℓ])
    (isUnit_padicIntToBDeRham_nonZeroDivisors ℓ)

/-- Evaluation of `padicToBDeRhamPlus` on `ℤ_[ℓ]` via `PadicHodge.padicIntToAinf`. -/
theorem padicToBDeRhamPlus_coe_int (x : ℤ_[ℓ]) :
    padicToBDeRhamPlus ℓ (x : ℚ_[ℓ]) =
      algebraMap (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
        (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
          (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
          (PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ]) x)) :=
  IsLocalization.lift_eq (S := ℚ_[ℓ]) (isUnit_padicIntToBDeRhamPlus_nonZeroDivisors ℓ) x

/-- Factorization `padicToBDeRham = algebraMap ∘ padicToBDeRhamPlus`. -/
theorem algebraMap_padicToBDeRhamPlus (c : ℚ_[ℓ]) :
    algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (padicToBDeRhamPlus ℓ c) =
      padicToBDeRham ℓ c := by
  have hhom : (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp (padicToBDeRhamPlus ℓ) =
      padicToBDeRham ℓ := by
    refine IsLocalization.ringHom_ext (ℤ_[ℓ])⁰ ?_
    dsimp only [padicToBDeRhamPlus, padicToBDeRham]
    rw [RingHom.comp_assoc, IsLocalization.lift_comp (S := ℚ_[ℓ]),
      IsLocalization.lift_comp (S := ℚ_[ℓ])]
    rfl
  exact RingHom.congr_fun hhom c

private lemma ainfGaloisEquiv_padicIntToAinf (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : ℤ_[ℓ]) :
    PadicHodge.ainfGaloisEquiv ℓ (Field.absoluteGaloisGroup ℚ_[ℓ])
        (powerBoundedSubring ℂ_[ℓ]) g
        (PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ]) x) =
      PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ]) x := by
  refine WittVector.ext fun n ↦ ?_
  change (WittVector.map (PadicHodge.periodTiltMap ℓ
        (MulSemiringAction.toRingHom (Field.absoluteGaloisGroup ℚ_[ℓ])
          (powerBoundedSubring ℂ_[ℓ]) g))
      (WittVector.map (ZMod.castHom dvd_rfl _) (WittVector.fromPadicInt ℓ x))).coeff n =
    (WittVector.map (ZMod.castHom dvd_rfl _) (WittVector.fromPadicInt ℓ x)).coeff n
  rw [WittVector.map_coeff, WittVector.map_coeff]
  have hcast :
      (PadicHodge.periodTiltMap ℓ (MulSemiringAction.toRingHom
          (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g)).comp
        (ZMod.castHom dvd_rfl (PadicHodge.PeriodTilt ℓ (powerBoundedSubring ℂ_[ℓ]))) =
      ZMod.castHom dvd_rfl (PadicHodge.PeriodTilt ℓ (powerBoundedSubring ℂ_[ℓ])) :=
    RingHom.ext_zmod _ _
  exact RingHom.congr_fun hcast ((WittVector.fromPadicInt ℓ x).coeff n)

/-- $G_{\mathbb{Q}_\ell}$-invariance of `padicToBDeRhamPlus`. -/
@[simp, grind =]
theorem bDeRhamPlusGalEquiv_padicToBDeRhamPlus (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (c : ℚ_[ℓ]) :
    bDeRhamPlusGalEquiv ℓ g (padicToBDeRhamPlus ℓ c) = padicToBDeRhamPlus ℓ c := by
  have hhom : (bDeRhamPlusGalEquiv ℓ g).toRingHom.comp (padicToBDeRhamPlus ℓ) =
      padicToBDeRhamPlus ℓ := by
    refine IsLocalization.ringHom_ext (ℤ_[ℓ])⁰ ?_
    dsimp only [padicToBDeRhamPlus]
    rw [RingHom.comp_assoc, IsLocalization.lift_comp (S := ℚ_[ℓ])]
    ext x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      padicIntToBDeRhamPlus]
    change FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
      (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
      (AdicCompletion.of (RingHom.ker (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ)) _
        (algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])) _
          (PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ]) x))) = _
    rw [FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_of,
      FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv_algebraMap,
      ainfGaloisEquiv_padicIntToAinf]
    rfl
  exact RingHom.congr_fun hhom c

/-- $G_{\mathbb{Q}_\ell}$-invariance of `padicToBDeRham`. -/
@[simp, grind =]
theorem bDeRhamGalEquiv_padicToBDeRham (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (c : ℚ_[ℓ]) :
    bDeRhamGalEquiv ℓ g (padicToBDeRham ℓ c) = padicToBDeRham ℓ c := by
  rw [← algebraMap_padicToBDeRhamPlus, bDeRhamGalEquiv_algebraMap,
    bDeRhamPlusGalEquiv_padicToBDeRhamPlus]

/-- Canonical $\mathbb{Q}_\ell$-algebra structure on
`BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
scoped instance instAlgebraPadicBDeRhamPlus :
    Algebra ℚ_[ℓ] (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  (padicToBDeRhamPlus ℓ).toAlgebra

/-- Compatibility of the $G_{\mathbb{Q}_\ell}$-action on
`BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ` with $\mathbb{Q}_\ell$-scalar multiplication. -/
scoped instance instSMulCommClassPadicBDeRhamPlus :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) where
  smul_comm g c z := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change bDeRhamPlusGalEquiv ℓ g (padicToBDeRhamPlus ℓ c * z) =
      padicToBDeRhamPlus ℓ c * bDeRhamPlusGalEquiv ℓ g z
    rw [map_mul, bDeRhamPlusGalEquiv_padicToBDeRhamPlus]

/-- Canonical $\mathbb{Q}_\ell$-algebra structure on Fontaine's de Rham period field
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
scoped instance instAlgebraPadicBDeRham :
    Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  (padicToBDeRham ℓ).toAlgebra

/-- Compatibility of the $G_{\mathbb{Q}_\ell}$-action on `BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`
with its $\mathbb{Q}_\ell$-algebra scalar multiplication. -/
scoped instance instSMulCommClassPadicBDeRham :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) where
  smul_comm g c z := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change bDeRhamGalEquiv ℓ g (padicToBDeRham ℓ c * z) =
      padicToBDeRham ℓ c * bDeRhamGalEquiv ℓ g z
    rw [map_mul, bDeRhamGalEquiv_padicToBDeRham]

/-- Scalar-tower compatibility $\mathbb{Q}_\ell \to B_{\mathrm{dR}}^+ \to B_{\mathrm{dR}}$. -/
scoped instance instIsScalarTowerPadicBDeRhamPlusBDeRham :
    IsScalarTower ℚ_[ℓ] (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (algebraMap_padicToBDeRhamPlus ℓ c).symm

end FontaineGaloisActions

section LocalDecompInterface

/-- Canonical $k$-linear representation on $k^n$ (`Fin n → k`) attached to a matrix group
homomorphism $\rho : G \to \mathrm{GL}_n(k)$. -/
@[expose] def glToRepresentation {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) : Representation k G (Fin n → k) where
  toFun g := Matrix.toLin' (ρ g : Matrix (Fin n) (Fin n) k)
  map_one' := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [Matrix.toLin'_mul]

/-- Matrix-vector evaluation formula for `glToRepresentation`. -/
@[simp, grind =]
theorem glToRepresentation_apply {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) (g : G) (v : Fin n → k) :
    glToRepresentation ρ g v = (ρ g : Matrix (Fin n) (Fin n) k).mulVec v :=
  rfl

/-- Local decomposition subgroup $D_{\tau_\ell} \le G_{\mathbb{Q}_\ell}$ fixing the finite
extension $\mathbb{Q}_\ell(\tau_\ell(E)) \subseteq \overline{\mathbb{Q}}_\ell$. -/
@[expose] def localDecompSubgroup {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ) :
    Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]) :=
  (IntermediateField.adjoin ℚ_[ℓ]
    (Set.range fun i ↦ τ_ℓ (Module.finBasis ℚ E i))).fixingSubgroup

/-- Every $g \in D_{\tau_\ell}$ fixes $\tau_\ell(x)$ for all $x \in E$. -/
theorem localDecompFixesEmbedding {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    {g : Field.absoluteGaloisGroup ℚ_[ℓ]} (hg : g ∈ localDecompSubgroup ℓ τ_ℓ)
    (x : E) : AlgEquiv.toRingEquiv g (τ_ℓ x) = τ_ℓ x := by
  let b := Module.finBasis ℚ E
  rw [← b.sum_repr x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast, map_mul, map_ratCast]
  congr 1
  exact (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg (τ_ℓ (b i))
    (IntermediateField.subset_adjoin ℚ_[ℓ] _ ⟨i, rfl⟩)

/-- Canonical local-to-global Galois homomorphism $D_{\tau_\ell} \to* G_E$ induced by an
$E$-algebra extension $\mathrm{ext}_\tau : \overline{E} \to_{\mathrm{alg}}
\overline{\mathbb{Q}}_\ell$. -/
@[expose] def localDecompToGlobal {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ) :
    localDecompSubgroup ℓ τ_ℓ →* Field.absoluteGaloisGroup E where
  toFun g :=
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let gE : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { (g.1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) with
        commutes' := fun x ↦ localDecompFixesEmbedding ℓ τ_ℓ g.2 x }
    ext_τ.restrictNormalHom gE
  map_one' := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let g1 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { ((1 : localDecompSubgroup ℓ τ_ℓ).1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) with
        commutes' := fun x ↦ localDecompFixesEmbedding ℓ τ_ℓ (Subgroup.one_mem _) x }
    change (ext_τ.restrictNormalHom g1 : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) = 1
    have hg1 : g1 = 1 := AlgEquiv.ext fun _ ↦ rfl
    rw [hg1, map_one]
  map_mul' g₁ g₂ := by
    let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
    let g12 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { ((g₁ * g₂).1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) with
        commutes' := fun x ↦ localDecompFixesEmbedding ℓ τ_ℓ (g₁ * g₂).2 x }
    let g1 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { (g₁.1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) with
        commutes' := fun x ↦ localDecompFixesEmbedding ℓ τ_ℓ g₁.2 x }
    let g2 : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
      { (g₂.1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) with
        commutes' := fun x ↦ localDecompFixesEmbedding ℓ τ_ℓ g₂.2 x }
    change (ext_τ.restrictNormalHom g12 : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) =
      ext_τ.restrictNormalHom g1 * ext_τ.restrictNormalHom g2
    have hg12 : g12 = g1 * g2 := AlgEquiv.ext fun _ ↦ rfl
    rw [hg12, map_mul]

/-- Local $\mathbb{Q}_\ell$-linear representation of $D_{\tau_\ell}$ on $L^n$ (`Fin n → L`)
obtained by restricting $\rho_L : G_E \to \mathrm{GL}_n(L)$ along `localDecompToGlobal`. -/
@[expose] def localDecompQellRep {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L) :
    Representation ℚ_[ℓ] (localDecompSubgroup ℓ τ_ℓ) (Fin n → L) where
  toFun g :=
    (Matrix.toLin' (ρ_L (localDecompToGlobal ℓ τ_ℓ ext_τ g) :
      Matrix (Fin n) (Fin n) L)).restrictScalars ℚ_[ℓ]
  map_one' := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simp [Matrix.toLin'_mul]

/-- Matrix-vector evaluation formula for `localDecompQellRep`. -/
@[simp, grind =]
theorem localDecompQellRep_apply {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    (ρ_L : Field.absoluteGaloisGroup E →* GL (Fin n) L)
    (g : localDecompSubgroup ℓ τ_ℓ) (v : Fin n → L) :
    localDecompQellRep ℓ τ_ℓ ext_τ L ρ_L g v =
      (ρ_L (localDecompToGlobal ℓ τ_ℓ ext_τ g) : Matrix (Fin n) (Fin n) L).mulVec v :=
  rfl

/-- Local-to-global cyclotomic character compatibility along `localDecompToGlobal`. -/
theorem localCyclotomicCharacter_localDecompToGlobal
    {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (g : localDecompSubgroup ℓ τ_ℓ) :
    TauCeti.localCyclotomicCharacter ℓ E (localDecompToGlobal ℓ τ_ℓ ext_τ g) =
      TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g.1 := by
  let _ : Algebra E (PadicAlgCl ℓ) := τ_ℓ.toAlgebra
  rw [TauCeti.localCyclotomicCharacter_apply, TauCeti.localCyclotomicCharacter_apply]
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun r ↦ ?_
  have : NeZero (ℓ ^ r) := ⟨(pow_pos hp.out.pos r).ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) (ℓ ^ r)
  have hζ_ℓ : IsPrimitiveRoot (ext_τ ζ) (ℓ ^ r) := hζ.map_of_injective ext_τ.injective
  let gQ : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := g.1
  let gE : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
    { gQ with commutes' := localDecompFixesEmbedding ℓ τ_ℓ g.2 }
  let σE : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := localDecompToGlobal ℓ τ_ℓ ext_τ g
  have hcomm : ext_τ (σE ζ) = gQ (ext_τ ζ) := ext_τ.restrictNormalHom_commutes gE ζ
  have hspecE := cyclotomicCharacter.spec ℓ σE.toRingEquiv ζ hζ.pow_eq_one
  have hspecQ := cyclotomicCharacter.spec ℓ gQ.toRingEquiv (ext_τ ζ) hζ_ℓ.pow_eq_one
  let eE := ((cyclotomicCharacter (AlgebraicClosure E) ℓ
    (localDecompToGlobal ℓ τ_ℓ ext_τ g).toRingEquiv : ℤ_[ℓ]).toZModPow r).val
  let eQ := ((cyclotomicCharacter (AlgebraicClosure ℚ_[ℓ]) ℓ
    ((g.1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ)).toRingEquiv : ℤ_[ℓ]).toZModPow r).val
  have hpow_eq : (ext_τ ζ) ^ eE = (ext_τ ζ) ^ eQ := by
    calc (ext_τ ζ) ^ eE = ext_τ (ζ ^ eE) := (map_pow ext_τ ζ eE).symm
      _ = ext_τ (σE.toRingEquiv ζ) := congrArg ext_τ hspecE.symm
      _ = gQ.toRingEquiv (ext_τ ζ) := hcomm
      _ = (ext_τ ζ) ^ eQ := hspecQ
  apply ZMod.val_injective
  exact hζ_ℓ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow_eq

/-- Integer-power cyclotomic character naturality along `localDecompToGlobal`. -/
theorem cyclotomicCharacterPow_localDecompToGlobal
    {E A : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    [CommRing A] [Algebra ℤ_[ℓ] A]
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (m : ℤ) (g : localDecompSubgroup ℓ τ_ℓ) :
    TauCeti.cyclotomicCharacterPow ℓ E A m (localDecompToGlobal ℓ τ_ℓ ext_τ g) =
      TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] A m g.1 := by
  rw [TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply,
    localCyclotomicCharacter_localDecompToGlobal]

end LocalDecompInterface

/-! ### 2. Cyclotomic Uniformizer and Canonical Henselian Algebraic Lifting -/

section CyclotomicAndHenselianLift

/-- $G_{\mathbb{Q}_\ell}$-equivariance of $\theta_{\mathrm{dR}} : B_{\mathrm{dR}}^+ \to+*
\mathbb{C}_\ell$. -/
theorem fontaineThetaDeRhamField_bDeRhamPlusGalEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
        (bDeRhamPlusGalEquiv ℓ g x) =
      padicComplexGalEquiv ℓ g
        (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) x) := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  let eInv := IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])
  rw [IsPerfectoidField.fontaineThetaDeRhamField_apply,
    IsPerfectoidField.fontaineThetaDeRhamField_apply]
  change eInv (fontaineThetaDeRham PB ℓ
      (FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g x)) =
    padicComplexGalEquiv ℓ g (eInv (fontaineThetaDeRham PB ℓ x))
  rw [FontaineTheory.DeRhamValuation.fontaineThetaDeRham_bDeRhamPlusGaloisEquiv]
  have hhom : eInv.toRingHom.comp
        (FontaineTheory.DeRhamValuation.invertPGaloisEquiv ℓ
          (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g).toRingHom =
      (padicComplexGalEquiv ℓ g).toRingHom.comp eInv.toRingHom := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (ℓ : PB)) ?_
    ext r
    dsimp only [eInv, PB]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      FontaineTheory.DeRhamValuation.invertPGaloisEquiv_algebraMap]
    rw [IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap]
    rfl
  exact RingHom.congr_fun hhom (fontaineThetaDeRham PB ℓ x)

private lemma padicInt_exists_nat_add_pow_mul (ℓ : ℕ) [Fact ℓ.Prime] :
    ∀ (n : ℕ) (x : ℤ_[ℓ]), ∃ (m : ℕ) (y : ℤ_[ℓ]), x = (m : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) ^ n * y
  | 0, x => ⟨0, x, by simp⟩
  | n + 1, x => by
    obtain ⟨m, y, hxy⟩ := padicInt_exists_nat_add_pow_mul ℓ n x
    let r : ℕ := (PadicInt.toZMod y).val
    have hr_ker : y - (r : ℤ_[ℓ]) ∈ RingHom.ker (PadicInt.toZMod (p := ℓ)) := by
      rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hr_ker
    obtain ⟨z, hz⟩ := hr_ker
    refine ⟨m + ℓ ^ n * r, z, ?_⟩
    have hy : y = (r : ℤ_[ℓ]) + (ℓ : ℤ_[ℓ]) * z := eq_add_of_sub_eq' hz
    rw [hxy, hy, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ]
    ring

/-- Compatibility $\theta_{\mathrm{dR}}(\iota_{\mathbb{Q}_\ell}(c)) = \iota_{\mathbb{C}_\ell}(c)$
for all $c \in \mathbb{Q}_\ell$. -/
@[simp, grind =]
theorem fontaineThetaDeRhamField_padicToBDeRhamPlus (ℓ : ℕ) [Fact ℓ.Prime] (c : ℚ_[ℓ]) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
        (padicToBDeRhamPlus ℓ c) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] c := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  let padicIntToPB : ℤ_[ℓ] →+* PB :=
    { toFun := fun x ↦ ⟨algebraMap ℚ_[ℓ] ℂ_[ℓ] (x : ℚ_[ℓ]),
        mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr <| by
          rw [IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ],
            ← PadicComplex.coe_eq ℓ, PadicComplex.norm_extends ℓ, PadicAlgCl.norm_extends ℓ]
          exact PadicInt.norm_le_one x)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  have hθ_ainf : ∀ x : ℤ_[ℓ],
      WittVector.fontaineTheta PB ℓ (PadicHodge.padicIntToAinf ℓ PB x) = padicIntToPB x := by
    intro x
    let IPB : Ideal PB := Ideal.span {(ℓ : PB)}
    refine sub_eq_zero.mp (IsHausdorff.haus' (I := IPB) (M := PB) _ fun n ↦ ?_)
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
    obtain ⟨m, y, rfl⟩ := padicInt_exists_nat_add_pow_mul ℓ n x
    rw [map_add, map_natCast, map_mul, map_pow, map_natCast, map_add, map_natCast, map_mul,
      map_pow, map_natCast, map_add, map_natCast, map_mul, map_pow, map_natCast,
      add_sub_add_left_eq_sub, ← mul_sub]
    exact Ideal.mem_span_singleton.mpr ⟨WittVector.fontaineTheta PB ℓ
      (PadicHodge.padicIntToAinf ℓ PB y) - padicIntToPB y, rfl⟩
  have hhom : (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])).comp
      (padicToBDeRhamPlus ℓ) = algebraMap ℚ_[ℓ] ℂ_[ℓ] := by
    refine IsLocalization.ringHom_ext (ℤ_[ℓ])⁰ ?_
    dsimp only [padicToBDeRhamPlus]
    rw [RingHom.comp_assoc, IsLocalization.lift_comp (S := ℚ_[ℓ])]
    ext x
    simp only [RingHom.comp_apply, padicIntToBDeRhamPlus,
      IsPerfectoidField.fontaineThetaDeRhamField_apply, fontaineThetaDeRham_algebraMap,
      fontaineThetaInvertP_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap]
    exact congrArg Subtype.val (hθ_ainf x)
  exact RingHom.congr_fun hhom c

/-- Fontaine's cyclotomic uniformizer `t_plus` and period unit `u_t` on
$B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$. -/
theorem exists_padicBDeRham_cyclotomic_unit (ℓ : ℕ) [hp : Fact ℓ.Prime] :
    let PB := powerBoundedSubring ℂ_[ℓ]
    ∃ (t_plus : BDeRhamPlus PB ℓ) (u_t : (BDeRham PB ℓ)ˣ),
      Irreducible t_plus ∧
      IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) = Ideal.span {t_plus} ∧
      (u_t : BDeRham PB ℓ) = algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ) t_plus ∧
      ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (m : ℤ),
        g • ((u_t ^ m : (BDeRham PB ℓ)ˣ) : BDeRham PB ℓ) =
          algebraMap ℚ_[ℓ] (BDeRham PB ℓ)
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ]) *
            ((u_t ^ m : (BDeRham PB ℓ)ˣ) : BDeRham PB ℓ) := by
  intro PB
  have : NeZero ℓ := ⟨hp.out.ne_zero⟩
  obtain ⟨z₁, hz₁⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) ℓ
  have hz₁_pow : z₁ ^ ℓ = 1 := hz₁.pow_eq_one
  have hz₁_ne : z₁ ≠ 1 := hz₁.ne_one hp.out.one_lt
  choose pthRoot hpthRoot using
    fun w : PadicAlgCl ℓ ↦ IsAlgClosed.exists_pow_nat_eq w hp.out.pos
  let seqAux : ℕ → PadicAlgCl ℓ := fun k ↦ Nat.rec z₁ (fun _ prev ↦ pthRoot prev) k
  let seqAlg : ℕ → PadicAlgCl ℓ := fun n ↦ Nat.casesOn n 1 seqAux
  have hseq_pow : ∀ n : ℕ, (seqAlg (n + 1)) ^ ℓ = seqAlg n := fun n ↦ by
    cases n with
    | zero => exact hz₁_pow
    | succ n => exact hpthRoot (seqAux n)
  have hseq_one : ∀ n : ℕ, (seqAlg n) ^ (ℓ ^ n) = 1 := fun n ↦ by
    induction n with
    | zero => simp [seqAlg]
    | succ n ih => rw [pow_succ', pow_mul, hseq_pow, ih]
  let ιC : PadicAlgCl ℓ →+* ℂ_[ℓ] := algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
  have hseq_norm : ∀ n : ℕ, ‖ιC (seqAlg n)‖ ≤ 1 := fun n ↦ by
    rw [← PadicComplex.coe_eq ℓ, PadicComplex.norm_extends ℓ]
    have hpow1 : ‖seqAlg n‖ ^ (ℓ ^ n) = 1 := by rw [← norm_pow, hseq_one n, norm_one]
    by_contra! hgt
    linarith [one_lt_pow₀ hgt (pow_ne_zero n hp.out.ne_zero)]
  have hseq_memO : ∀ n : ℕ, ιC (seqAlg n) ∈ 𝓞_ℂ_[ℓ] := fun n ↦ by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe]
    exact hseq_norm n
  let eOPB : 𝓞_ℂ_[ℓ] ≃+* PB := FontaineTheory.thetaPadicComplexIntEquivPowerBounded ℓ
  let ζO : FontaineTheory.TiltPerfection.CompatibleRootSystem 𝓞_ℂ_[ℓ] ℓ :=
    ⟨fun n ↦ ⟨ιC (seqAlg n), hseq_memO n⟩, fun n ↦ Subtype.ext (by
      change (ιC (seqAlg (n + 1))) ^ ℓ = ιC (seqAlg n)
      rw [← map_pow, hseq_pow])⟩
  let ζ : FontaineTheory.TiltPerfection.CompatibleRootSystem PB ℓ :=
    Perfection.mapMonoidHom ℓ eOPB.toMonoidHom ζO
  have hζO : FontaineTheory.TiltPerfection.IsCyclotomicRootSystem ℓ ζO :=
    Subtype.ext (map_one ιC)
  have hζ : FontaineTheory.TiltPerfection.IsCyclotomicRootSystem ℓ ζ := by
    change eOPB (FontaineTheory.TiltPerfection.rootCoord ℓ 0 ζO) = 1
    rw [hζO, map_one]
  let _ : Fact ¬IsUnit (ℓ : 𝓞_ℂ_[ℓ]) := FontaineTheory.thetaFactNotIsUnitPadicComplexInt ℓ
  let _ : IsAdicComplete (Ideal.span {(ℓ : 𝓞_ℂ_[ℓ])}) 𝓞_ℂ_[ℓ] :=
    FontaineTheory.thetaIsAdicCompletePadicComplexInt ℓ
  let εO : FontaineTheory.TiltRing ℓ 𝓞_ℂ_[ℓ] := FontaineTheory.TiltPerfection.toPreTilt ℓ ζO
  let ε : FontaineTheory.TiltRing ℓ PB := FontaineTheory.TiltPerfection.toPreTilt ℓ ζ
  have hε_eq : ε = FontaineTheory.tiltRingHom ℓ eOPB.toRingHom εO :=
    (FontaineTheory.TiltPerfection.preTiltRingHom_toPreTilt ℓ eOPB.toRingHom ζO).symm
  have hεO_untilt : εO.untilt = 1 :=
    FontaineTheory.TiltPerfection.untilt_of_isCyclotomicRootSystem hζO
  have hζO1_ne : FontaineTheory.TiltPerfection.rootCoord ℓ 1 ζO ≠ 1 := fun h1 ↦
    hz₁_ne (ιC.injective ((congrArg Subtype.val h1).trans (map_one ιC).symm))
  have hεO1_untilt :
      ((frobeniusEquiv (FontaineTheory.TiltRing ℓ 𝓞_ℂ_[ℓ]) ℓ).symm εO).untilt ≠ 1 := by
    have h1 := FontaineTheory.TiltPerfection.untilt_iterate_frobeniusEquiv_symm_toPreTilt ζO 1
    rw [Function.iterate_one] at h1
    exact h1.symm ▸ hζO1_ne
  have hpC : (ℓ : ℂ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hkerO :=
    FontaineTheory.ThetaKernel.ker_fontaineTheta_eq_span_xiCyclotomic_of_valuationIntegers
      (PadicComplex.valued ℓ).v (PadicComplexInt.integers ℓ) hpC hεO_untilt hεO1_untilt
  have hwitt_xi : FontaineTheory.ainfRingHom ℓ eOPB.toRingHom
      (FontaineTheory.ThetaKernel.xiCyclotomic εO) =
      FontaineTheory.ThetaKernel.xiCyclotomic ε := by
    rw [FontaineTheory.ThetaKernel.xiCyclotomic_def,
      FontaineTheory.ThetaKernel.xiCyclotomic_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, FontaineTheory.ainfRingHom_teichmuller]
    congr 2
    apply (frobeniusEquiv (FontaineTheory.TiltRing ℓ PB) ℓ).injective
    rw [RingEquiv.apply_symm_apply, hε_eq, frobeniusEquiv_def, ← map_pow, ← frobeniusEquiv_def,
      RingEquiv.apply_symm_apply]
  have hainf_inv : ∀ w : FontaineTheory.AInfRing ℓ PB,
      FontaineTheory.ainfRingHom ℓ eOPB.toRingHom
        (FontaineTheory.ainfRingHom ℓ eOPB.symm.toRingHom w) = w := fun w ↦
    WittVector.ext fun n ↦ FontaineTheory.TiltPerfection.preTilt_ext fun k ↦ by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff k (w.coeff n))
      rw [FontaineTheory.coeff_ainfRingHom, FontaineTheory.coeff_ainfRingHom]
      have h1 := FontaineTheory.coeff_tiltRingHom_mk ℓ eOPB.symm.toRingHom k hr.symm
      have h2 := FontaineTheory.coeff_tiltRingHom_mk ℓ eOPB.toRingHom k h1
      rw [h2, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.coe_coe, eOPB.apply_symm_apply, hr]
  have hkerPB : RingHom.ker (WittVector.fontaineTheta PB ℓ) =
      Ideal.span {FontaineTheory.ThetaKernel.xiCyclotomic ε} := by
    ext w
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    constructor
    · intro hw0
      have hwO : FontaineTheory.ainfRingHom ℓ eOPB.symm.toRingHom w ∈
          RingHom.ker (WittVector.fontaineTheta 𝓞_ℂ_[ℓ] ℓ) := by
        rw [RingHom.mem_ker]
        apply eOPB.injective
        change eOPB.toRingHom _ = eOPB.toRingHom 0
        rw [map_zero, ← FontaineTheory.thetaRingHom_apply,
          ← (FontaineTheory.thetaRingHom_frobenius_and_functorial ℓ eOPB.toRingHom _).2,
          hainf_inv, FontaineTheory.thetaRingHom_apply]
        exact hw0
      rw [hkerO, Ideal.mem_span_singleton] at hwO
      obtain ⟨c, hc⟩ := hwO
      refine ⟨FontaineTheory.ainfRingHom ℓ eOPB.toRingHom c, ?_⟩
      have hm := congrArg (FontaineTheory.ainfRingHom ℓ eOPB.toRingHom) hc
      rwa [hainf_inv, map_mul, hwitt_xi] at hm
    · rintro ⟨c, rfl⟩
      have hm := (FontaineTheory.thetaRingHom_frobenius_and_functorial ℓ eOPB.toRingHom
        (FontaineTheory.ThetaKernel.xiCyclotomic εO *
          FontaineTheory.ainfRingHom ℓ eOPB.symm.toRingHom c)).2
      rw [map_mul, hwitt_xi, hainf_inv] at hm
      change WittVector.fontaineTheta PB ℓ _ = _ at hm
      rw [hm]
      have hxiO : WittVector.fontaineTheta 𝓞_ℂ_[ℓ] ℓ
          (FontaineTheory.ThetaKernel.xiCyclotomic εO) = 0 :=
        RingHom.mem_ker.mp (hkerO ▸ Ideal.mem_span_singleton_self _)
      change eOPB (WittVector.fontaineTheta 𝓞_ℂ_[ℓ] ℓ _) = 0
      rw [map_mul, hxiO, zero_mul, map_zero]
  have hcycPB :
      (∑ i ∈ Finset.range ℓ,
        (((frobeniusEquiv (FontaineTheory.TiltRing ℓ PB) ℓ).symm ε).untilt) ^ i) = 0 :=
    (FontaineTheory.ThetaKernel.xiCyclotomic_mem_ker_iff ε).mp
      (hkerPB ▸ Ideal.mem_span_singleton_self _)
  have hmaxPB : (RingHom.ker (fontaineThetaInvertP PB ℓ)).IsMaximal := by
    let eInv := IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])
    let φ := eInv.toRingHom.comp (fontaineThetaInvertP PB ℓ)
    have hF : Function.Surjective (fun x : ModP PB ℓ ↦ x ^ ℓ) :=
      @IsIntegralPerfectoid.frobenius_surjective ℓ hp PB _ inferInstance
    have hker_eq : RingHom.ker φ = RingHom.ker (fontaineThetaInvertP PB ℓ) :=
      Ideal.ext fun _ ↦ map_eq_zero_iff eInv eInv.injective
    exact hker_eq ▸ RingHom.ker_isMaximal_of_surjective φ
      (eInv.surjective.comp (surjective_fontaineThetaInvertP hF))
  have hp_reg : (ℓ : PB) ∈ PB⁰ :=
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hpC (congrArg Subtype.val h0))
  have hdist : WittVector.IsDistinguished (FontaineTheory.ThetaKernel.xiCyclotomic ε) :=
    FontaineTheory.ThetaKernel.isDistinguished_xiCyclotomic
      (FontaineTheory.TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)
  let t_plus : BDeRhamPlus PB ℓ :=
    FontaineTheory.FontaineLog.fontainePeriodT PB ℓ ε
      (FontaineTheory.TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)
  have hirr : Irreducible t_plus :=
    FontaineTheory.tDeRham_irreducible_of_cyclotomic hcycPB hkerPB hmaxPB
  have hmax_t : IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) = Ideal.span {t_plus} :=
    (FontaineTheory.bDeRhamPlus_maximalIdeal_eq_span_tDeRham hcycPB hkerPB hmaxPB).1
  let _ : Field (BDeRham PB ℓ) := IsFractionRing.toField (BDeRhamPlus PB ℓ)
  have ht_bdr_ne : algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ) t_plus ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (BDeRhamPlus PB ℓ) (BDeRham PB ℓ))).mpr
      hirr.ne_zero
  let u_t : (BDeRham PB ℓ)ˣ := Units.mk0 (algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ) t_plus)
    ht_bdr_ne
  have hact : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (n : ℕ),
      g • FontaineTheory.TiltPerfection.rootCoord ℓ n ζ =
        (FontaineTheory.TiltPerfection.rootCoord ℓ n ζ) ^
          (PadicInt.toZModPow n (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g : ℤ_[ℓ])).val := by
    intro g n
    apply Subtype.ext
    change padicComplexGalEquiv ℓ g (ιC (seqAlg n)) = (ιC (seqAlg n)) ^ _
    rw [← PadicComplex.coe_eq ℓ, padicComplexGalEquiv_coe,
      TauCeti.localCyclotomicCharacter_apply,
      cyclotomicCharacter.spec ℓ g.toRingEquiv (seqAlg n) (hseq_one n),
      PadicComplex.coe_eq ℓ, map_pow]
    rfl
  refine ⟨t_plus, u_t, hirr, hmax_t, rfl, fun g m ↦ ?_⟩
  change FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) PB g ((u_t ^ m : (BDeRham PB ℓ)ˣ) : BDeRham PB ℓ) = _
  rw [FontaineTheory.bDeRhamGaloisEquiv_tDeRham_zpow hp_reg hdist hkerPB ζ hζ
      (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ]) hact u_t rfl g m]
  congr 1
  have hhom_eq : ((algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ)).comp
      (FontaineTheory.bDeRhamPlusPadicIntHom ℓ PB)) =
      (algebraMap ℚ_[ℓ] (BDeRham PB ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]) := by
    ext a
    change padicIntToBDeRham ℓ a = padicToBDeRham ℓ (algebraMap ℤ_[ℓ] ℚ_[ℓ] a)
    exact (IsLocalization.lift_eq (S := ℚ_[ℓ]) (isUnit_padicIntToBDeRham_nonZeroDivisors ℓ) a).symm
  let u1 := Units.map ((algebraMap (BDeRhamPlus PB ℓ) (BDeRham PB ℓ)).comp
    (FontaineTheory.bDeRhamPlusPadicIntHom ℓ PB)).toMonoidHom
    (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g)
  let u2 := Units.map (algebraMap ℚ_[ℓ] (BDeRham PB ℓ)).toMonoidHom
    (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g)
  have hu_pow : u1 ^ m = u2 := by
    apply Units.ext
    change ((u1 ^ m : (BDeRham PB ℓ)ˣ) : BDeRham PB ℓ) =
      algebraMap ℚ_[ℓ] (BDeRham PB ℓ) (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ])
    have hu1_eq : u1 = Units.map ((algebraMap ℚ_[ℓ] (BDeRham PB ℓ)).comp
        (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toMonoidHom
        (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g) := by
      dsimp only [u1]
      rw [hhom_eq]
    rw [hu1_eq, ← map_zpow, TauCeti.cyclotomicCharacterPow_apply]
    rfl
  exact congrArg Units.val hu_pow

section HenselianAlgebraicLift

variable (ℓ : ℕ) [Fact ℓ.Prime]

private lemma isAdicComplete_maximalIdeal_bDeRhamPlus :
    IsAdicComplete (IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ))
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  let PB := powerBoundedSubring ℂ_[ℓ]
  let I := RingHom.ker (fontaineThetaInvertP PB ℓ)
  obtain ⟨ξ, hξ⟩ := IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := ℓ) (A := PB)
  have hI : I = Ideal.span {algebraMap _ (WittInvP ℓ) ξ} := ker_fontaineThetaInvertP_eq_span hξ
  have hfg : I.FG := hI ▸ Submodule.fg_span_singleton _
  have hmax : IsLocalRing.maximalIdeal (BDeRhamPlus PB ℓ) =
      I.map (algebraMap _ (BDeRhamPlus PB ℓ)) := by
    rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])]
    have hker_eq :
        RingHom.ker (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])) =
          RingHom.ker (fontaineThetaDeRham PB ℓ) := by
      rw [IsPerfectoidField.fontaineThetaDeRhamField_def]
      exact Ideal.ext fun _ ↦ map_eq_zero_iff
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ]))
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).injective
    rw [hker_eq, ker_fontaineThetaDeRham_eq_span hξ, hI, Ideal.map_span, Set.image_singleton]
    rfl
  exact hmax ▸ AdicCompletion.isAdicComplete_self I hfg

private lemma aeval_minpoly_derivative_ne_zero (x : PadicAlgCl ℓ) :
    Polynomial.aeval x (minpoly ℚ_[ℓ] x).derivative ≠ 0 := by
  have hx_int : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) x
  obtain ⟨u, v, huv⟩ := (minpoly.irreducible hx_int).separable
  intro h0
  have h1 := congrArg (Polynomial.aeval x) huv
  rw [map_add, map_mul, map_mul, map_one, minpoly.aeval ℚ_[ℓ] x, mul_zero, h0, mul_zero,
    add_zero] at h1
  exact zero_ne_one h1

private lemma exists_henselian_root_bDeRhamPlus (x : PadicAlgCl ℓ) :
    ∃ b : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ,
      ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval b = 0 ∧
      IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) b =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x := by
  let S := BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ
  let J := IsLocalRing.maximalIdeal S
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
  have hkerθ : RingHom.ker θ = J :=
    IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])
  let p_x : ℚ_[ℓ][X] := minpoly ℚ_[ℓ] x
  let f_x : S[X] := p_x.map (padicToBDeRhamPlus ℓ)
  have hf_monic : f_x.Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) x)).map (padicToBDeRhamPlus ℓ)
  obtain ⟨a₀, ha₀⟩ := IsPerfectoidField.surjective_fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
    (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x)
  have hθ_comp : θ.comp (padicToBDeRhamPlus ℓ) =
      (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
    ext c
    rw [RingHom.comp_apply, fontaineThetaDeRhamField_padicToBDeRhamPlus,
      IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ], RingHom.comp_apply]
  have hθ_eval : ∀ (q : ℚ_[ℓ][X]) (s : S),
      θ ((q.map (padicToBDeRhamPlus ℓ)).eval s) =
        q.eval₂ ((algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)))
          (θ s) := fun q s ↦ by rw [Polynomial.eval_map, Polynomial.hom_eval₂, hθ_comp]
  have hf_a0 : f_x.eval a₀ ∈ J := by
    rw [← hkerθ, RingHom.mem_ker, hθ_eval p_x a₀, ha₀,
      ← Polynomial.hom_eval₂ p_x (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
        (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) x,
      ← Polynomial.aeval_def, minpoly.aeval ℚ_[ℓ] x, map_zero]
  have hf'_a0 : IsUnit (f_x.derivative.eval a₀) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    change f_x.derivative.eval a₀ ∉ J
    rw [← hkerθ, RingHom.mem_ker]
    dsimp only [f_x]
    rw [Polynomial.derivative_map, hθ_eval p_x.derivative a₀, ha₀,
      ← Polynomial.hom_eval₂ p_x.derivative (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
        (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) x, ← Polynomial.aeval_def]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).injective).mpr
      (aeval_minpoly_derivative_ne_zero ℓ x)
  have hhens : HenselianRing S J :=
    @IsAdicComplete.henselianRing S _ J (isAdicComplete_maximalIdeal_bDeRhamPlus ℓ)
  obtain ⟨b, hb_root, hb_mod⟩ :=
    hhens.is_henselian f_x hf_monic a₀ hf_a0 (hf'_a0.map (Ideal.Quotient.mk J))
  refine ⟨b, hb_root, ?_⟩
  have hdiff : θ (b - a₀) = 0 := RingHom.mem_ker.mp (hkerθ.symm ▸ hb_mod)
  rwa [map_sub, ha₀, sub_eq_zero] at hdiff

private lemma eq_of_henselian_root_bDeRhamPlus {x : PadicAlgCl ℓ}
    {b₁ b₂ : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ}
    (hb₁ : ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval b₁ = 0)
    (hθ₁ : IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) b₁ =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x)
    (hb₂ : ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval b₂ = 0)
    (hθ₂ : IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) b₂ =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) :
    b₁ = b₂ := by
  let S := BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ
  let J := IsLocalRing.maximalIdeal S
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
  have hkerθ : RingHom.ker θ = J :=
    IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])
  let f_x : S[X] := (minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)
  have hsub_not_unit : ¬IsUnit (b₁ - b₂) := by
    rw [← IsLocalRing.notMem_maximalIdeal, not_not]
    change b₁ - b₂ ∈ J
    rw [← hkerθ, RingHom.mem_ker, map_sub, hθ₁, hθ₂, sub_self]
  have hθ_comp : θ.comp (padicToBDeRhamPlus ℓ) =
      (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).comp (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
    ext c
    rw [RingHom.comp_apply, fontaineThetaDeRhamField_padicToBDeRhamPlus,
      IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ], RingHom.comp_apply]
  have hderiv_unit : IsUnit (f_x.derivative.eval b₁) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    change f_x.derivative.eval b₁ ∉ J
    rw [← hkerθ, RingHom.mem_ker]
    dsimp only [f_x]
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.hom_eval₂, hθ_comp, hθ₁,
      ← Polynomial.hom_eval₂ (minpoly ℚ_[ℓ] x).derivative (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
        (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]) x, ← Polynomial.aeval_def]
    exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).injective).mpr
      (aeval_minpoly_derivative_ne_zero ℓ x)
  exact IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hb₁ hb₂ hsub_not_unit hderiv_unit

private def liftAlgClFun (x : PadicAlgCl ℓ) : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (exists_henselian_root_bDeRhamPlus ℓ x).choose

private lemma liftAlgClFun_eval (x : PadicAlgCl ℓ) :
    ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval (liftAlgClFun ℓ x) = 0 :=
  (exists_henselian_root_bDeRhamPlus ℓ x).choose_spec.1

private lemma liftAlgClFun_theta (x : PadicAlgCl ℓ) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) (liftAlgClFun ℓ x) =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x :=
  (exists_henselian_root_bDeRhamPlus ℓ x).choose_spec.2

private lemma exists_algHom_agreeing_with_liftAlgClFun (x y : PadicAlgCl ℓ) :
    ∃ (F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
      (φ : F →ₐ[ℚ_[ℓ]] BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ),
      x ∈ F ∧ y ∈ F ∧ ∀ u : F, φ u = liftAlgClFun ℓ u.1 := by
  let F : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
    IntermediateField.adjoin ℚ_[ℓ] ({x, y} : Set (PadicAlgCl ℓ))
  have _ : FiniteDimensional ℚ_[ℓ] F :=
    IntermediateField.finiteDimensional_adjoin fun z _ ↦
      Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) z
  have _ : Algebra.IsSeparable ℚ_[ℓ] F := Algebra.IsSeparable.of_integral ℚ_[ℓ] F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[ℓ] F
  let pb₀ : PowerBasis ℚ_[ℓ] (IntermediateField.adjoin ℚ_[ℓ] ({α} : Set F)) :=
    IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) α)
  let eF : IntermediateField.adjoin ℚ_[ℓ] ({α} : Set F) ≃ₐ[ℚ_[ℓ]] F :=
    (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv
  let pb : PowerBasis ℚ_[ℓ] F := pb₀.map eF
  let β : PadicAlgCl ℓ := (pb.gen : PadicAlgCl ℓ)
  have hmin_eq : minpoly ℚ_[ℓ] pb.gen = minpoly ℚ_[ℓ] β :=
    (minpoly.algebraMap_eq F.val.injective pb.gen).symm
  have haeval_β : Polynomial.aeval (liftAlgClFun ℓ β) (minpoly ℚ_[ℓ] pb.gen) = 0 := by
    rw [hmin_eq, Polynomial.aeval_def]
    change (minpoly ℚ_[ℓ] β).eval₂ (padicToBDeRhamPlus ℓ) (liftAlgClFun ℓ β) = 0
    rw [← Polynomial.eval_map]
    exact liftAlgClFun_eval ℓ β
  let φ : F →ₐ[ℚ_[ℓ]] BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
    pb.lift (liftAlgClFun ℓ β) haeval_β
  let θ_alg : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ →ₐ[ℚ_[ℓ]] ℂ_[ℓ] :=
    { IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) with
      commutes' := fontaineThetaDeRhamField_padicToBDeRhamPlus ℓ }
  let ιF_C : F →ₐ[ℚ_[ℓ]] ℂ_[ℓ] := (IsScalarTower.toAlgHom ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]).comp F.val
  have hθφ : θ_alg.comp φ = ιF_C := pb.algHom_ext <| by
    rw [AlgHom.comp_apply, pb.lift_gen (liftAlgClFun ℓ β) haeval_β]
    exact liftAlgClFun_theta ℓ β
  have hxF : x ∈ F := IntermediateField.subset_adjoin ℚ_[ℓ] _ (by simp)
  have hyF : y ∈ F := IntermediateField.subset_adjoin ℚ_[ℓ] _ (by simp)
  refine ⟨F, φ, hxF, hyF, fun u ↦ ?_⟩
  have hu_root : ((minpoly ℚ_[ℓ] u.1).map (padicToBDeRhamPlus ℓ)).eval (φ u) = 0 := by
    rw [Polynomial.eval_map]
    change Polynomial.aeval (φ u) (minpoly ℚ_[ℓ] (algebraMap F (PadicAlgCl ℓ) u)) = 0
    rw [minpoly.algebraMap_eq F.val.injective u, Polynomial.aeval_algHom_apply φ u,
      minpoly.aeval ℚ_[ℓ] u, map_zero]
  exact eq_of_henselian_root_bDeRhamPlus ℓ hu_root (AlgHom.congr_fun hθφ u)
    (liftAlgClFun_eval ℓ u.1) (liftAlgClFun_theta ℓ u.1)

/-- Canonical $G_{\mathbb{Q}_\ell}$-equivariant $\mathbb{Q}_\ell$-algebra homomorphism
$\overline{\mathbb{Q}}_\ell \to_{\mathrm{alg}} B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$
lifting the inclusion $\overline{\mathbb{Q}}_\ell \hookrightarrow \mathbb{C}_\ell$ along Fontaine's
$\theta_{\mathrm{dR}}$. -/
def padicAlgClToBDeRhamPlus :
    PadicAlgCl ℓ →ₐ[ℚ_[ℓ]] BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ where
  toFun := liftAlgClFun ℓ
  map_one' := by
    obtain ⟨E, φ, _, _, hφ⟩ := exists_algHom_agreeing_with_liftAlgClFun ℓ 1 1
    change liftAlgClFun ℓ ((1 : E).1) = 1
    rw [← hφ 1, map_one]
  map_mul' x y := by
    obtain ⟨E, φ, hxE, hyE, hφ⟩ := exists_algHom_agreeing_with_liftAlgClFun ℓ x y
    change liftAlgClFun ℓ ((⟨x, hxE⟩ * ⟨y, hyE⟩ : E).1) = _
    rw [← hφ (⟨x, hxE⟩ * ⟨y, hyE⟩), map_mul, hφ ⟨x, hxE⟩, hφ ⟨y, hyE⟩]
  map_zero' := by
    obtain ⟨E, φ, _, _, hφ⟩ := exists_algHom_agreeing_with_liftAlgClFun ℓ 0 0
    change liftAlgClFun ℓ ((0 : E).1) = 0
    rw [← hφ 0, map_zero]
  map_add' x y := by
    obtain ⟨E, φ, hxE, hyE, hφ⟩ := exists_algHom_agreeing_with_liftAlgClFun ℓ x y
    change liftAlgClFun ℓ ((⟨x, hxE⟩ + ⟨y, hyE⟩ : E).1) = _
    rw [← hφ (⟨x, hxE⟩ + ⟨y, hyE⟩), map_add, hφ ⟨x, hxE⟩, hφ ⟨y, hyE⟩]
  commutes' c := by
    obtain ⟨E, φ, _, _, hφ⟩ :=
      exists_algHom_agreeing_with_liftAlgClFun ℓ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c) 0
    change liftAlgClFun ℓ ((algebraMap ℚ_[ℓ] E c).1) = _
    rw [← hφ (algebraMap ℚ_[ℓ] E c), AlgHom.commutes]

/-- `padicAlgClToBDeRhamPlus ℓ` is a section of `fontaineThetaDeRhamField`. -/
@[simp, grind =]
theorem fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus (x : PadicAlgCl ℓ) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
        (padicAlgClToBDeRhamPlus ℓ x) =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x :=
  liftAlgClFun_theta ℓ x

/-- Injectivity of `padicAlgClToBDeRhamPlus ℓ`. -/
theorem injective_padicAlgClToBDeRhamPlus :
    Function.Injective (padicAlgClToBDeRhamPlus ℓ) :=
  (padicAlgClToBDeRhamPlus ℓ).toRingHom.injective

/-- $G_{\mathbb{Q}_\ell}$-equivariance of `padicAlgClToBDeRhamPlus ℓ`. -/
@[simp, grind =]
theorem bDeRhamPlusGalEquiv_padicAlgClToBDeRhamPlus
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    bDeRhamPlusGalEquiv ℓ g (padicAlgClToBDeRhamPlus ℓ x) =
      padicAlgClToBDeRhamPlus ℓ (AlgEquiv.toRingEquiv g x) := by
  let gE : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := g
  have hmin : minpoly ℚ_[ℓ] (AlgEquiv.toRingEquiv g x) = minpoly ℚ_[ℓ] x :=
    minpoly.algEquiv_eq gE x
  have hroot : ((minpoly ℚ_[ℓ] (AlgEquiv.toRingEquiv g x)).map (padicToBDeRhamPlus ℓ)).eval
      (bDeRhamPlusGalEquiv ℓ g (padicAlgClToBDeRhamPlus ℓ x)) = 0 := by
    have hcomp : padicToBDeRhamPlus ℓ =
        (bDeRhamPlusGalEquiv ℓ g).toRingHom.comp (padicToBDeRhamPlus ℓ) :=
      (RingHom.ext (bDeRhamPlusGalEquiv_padicToBDeRhamPlus ℓ g)).symm
    have hev : ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval
        (padicAlgClToBDeRhamPlus ℓ x) = 0 := liftAlgClFun_eval ℓ x
    rw [hmin, Polynomial.eval_map, hcomp]
    change Polynomial.eval₂ ((bDeRhamPlusGalEquiv ℓ g).toRingHom.comp (padicToBDeRhamPlus ℓ))
      ((bDeRhamPlusGalEquiv ℓ g).toRingHom (padicAlgClToBDeRhamPlus ℓ x)) (minpoly ℚ_[ℓ] x) = 0
    rw [← Polynomial.hom_eval₂ (minpoly ℚ_[ℓ] x) (padicToBDeRhamPlus ℓ)
        (bDeRhamPlusGalEquiv ℓ g).toRingHom (padicAlgClToBDeRhamPlus ℓ x),
      ← Polynomial.eval_map, hev, map_zero]
  have hθ : IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
      (bDeRhamPlusGalEquiv ℓ g (padicAlgClToBDeRhamPlus ℓ x)) =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (AlgEquiv.toRingEquiv g x) := by
    rw [fontaineThetaDeRhamField_bDeRhamPlusGalEquiv,
      fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus, ← PadicComplex.coe_eq ℓ,
      padicComplexGalEquiv_coe, PadicComplex.coe_eq ℓ]
  exact eq_of_henselian_root_bDeRhamPlus ℓ hroot hθ
    (liftAlgClFun_eval ℓ (AlgEquiv.toRingEquiv g x))
    (liftAlgClFun_theta ℓ (AlgEquiv.toRingEquiv g x))

/-- Canonical $G_{\mathbb{Q}_\ell}$-equivariant $\mathbb{Q}_\ell$-algebra embedding
$\overline{\mathbb{Q}}_\ell \to_{\mathrm{alg}} B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$. -/
@[expose] def padicAlgClToBDeRham :
    PadicAlgCl ℓ →ₐ[ℚ_[ℓ]] BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (IsScalarTower.toAlgHom ℚ_[ℓ] (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp (padicAlgClToBDeRhamPlus ℓ)

/-- Factorization of `padicAlgClToBDeRham` through `padicAlgClToBDeRhamPlus`. -/
@[simp, grind =]
theorem padicAlgClToBDeRham_apply (x : PadicAlgCl ℓ) :
    padicAlgClToBDeRham ℓ x =
      algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (padicAlgClToBDeRhamPlus ℓ x) :=
  rfl

/-- Injectivity of `padicAlgClToBDeRham ℓ`. -/
theorem injective_padicAlgClToBDeRham :
    Function.Injective (padicAlgClToBDeRham ℓ) := by
  let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
    IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
  exact (padicAlgClToBDeRham ℓ).toRingHom.injective

/-- $G_{\mathbb{Q}_\ell}$-equivariance of `padicAlgClToBDeRham ℓ`. -/
@[grind =]
theorem bDeRhamGalEquiv_padicAlgClToBDeRham
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    bDeRhamGalEquiv ℓ g (padicAlgClToBDeRham ℓ x) =
      padicAlgClToBDeRham ℓ (AlgEquiv.toRingEquiv g x) := by
  rw [padicAlgClToBDeRham_apply, bDeRhamGalEquiv_algebraMap,
    bDeRhamPlusGalEquiv_padicAlgClToBDeRhamPlus, padicAlgClToBDeRham_apply]

end HenselianAlgebraicLift

end CyclotomicAndHenselianLift

end GaloisRepresentation
end PaperLib
