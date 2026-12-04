/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.TiltingWittTheta
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.RingTheory.Perfectoid.DeRhamPeriod
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import TauCeti.NumberTheory.Padics.AlgebraicClosure

import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Fontaine's Cyclotomic Period Unit and Henselian $\overline{\mathbb{Q}}_\ell$-Section of $\theta$

Strictly below `PaperLib.NumberTheory.Automorphic.PolarizedGalois`, this module establishes under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the uniqueness of any
$A_{\mathrm{inf}}$-compatible $\mathbb{Q}_\ell$-algebra and $G_{\mathbb{Q}_\ell}$-action on
Fontaine's de Rham period field $B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$, Fontaine's
cyclotomic uniformizer $t^+$ and period unit
$u_t \in B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$ scaling by $\varepsilon_\ell(g)^m$,
and the canonical $G_{\mathbb{Q}_\ell}$-equivariant Henselian ring homomorphism
$\overline{\mathbb{Q}}_\ell \hookrightarrow B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$
splitting $\theta_{\mathrm{dR}}$ (following J.-M. Fontaine, *Ann. of Math.* **115** (1982) and
*Astérisque* **223** (1994)):

1. **Canonical isometric $\mathbb{C}_\ell$-automorphisms & $B_{\mathrm{dR}}$ action uniqueness**:
   `padicComplexGalEquiv`, `padicToBDeRhamPlus`, `padicToBDeRham`, `IsCanonicalBDeRhamAction`,
   `eq_padicToBDeRham_of_canonical`, `eq_bDeRhamGaloisEquiv_of_canonical`, and
   `isCanonicalBDeRhamAction_scoped`.
2. **Fontaine's cyclotomic period unit**: `exists_bDeRham_cyclotomic_period_unit` and
   `exists_bDeRham_cyclotomic_period_unit_canonical`.
3. **Henselian $\overline{\mathbb{Q}}_\ell$-section of $\theta_{\mathrm{dR}}$**:
   `padicAlgClToBDeRhamPlus`, `padicAlgClToBDeRham`,
   `fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus`, `padicAlgClToBDeRhamPlus_algebraMap`,
   `padicAlgClToBDeRham_algebraMap`, `bDeRhamPlusGaloisEquiv_padicAlgClToBDeRhamPlus`, and
   `smul_padicAlgClToBDeRham`.

## Source correspondence (`HenselianPeriodUnits.tex`, `\label{sec:pra-hpu-overview}`)

- `\label{def:pra-hpu-canonical-period}`: `padicComplexGalEquiv`, `padicComplexGalEquiv_coe`,
  `padicComplexGalEquiv_algebraMap`, `padicComplexGalEquiv_one`, `padicComplexGalEquiv_mul`,
  `norm_padicComplexGalEquiv`, `padicToBDeRhamPlus`, `padicToBDeRham`,
  `IsCanonicalBDeRhamAction`, `padicAlgClToBDeRhamPlus`, `padicAlgClToBDeRham`.
- `\label{thm:pra-hpu-cyclotomic-unit}`: `fontaineThetaDeRhamField_padicToBDeRhamPlus`,
  `eq_padicToBDeRham_of_canonical`, `eq_bDeRhamGaloisEquiv_of_canonical`,
  `isCanonicalBDeRhamAction_scoped`, `exists_bDeRham_cyclotomic_period_unit`,
  `exists_bDeRham_cyclotomic_period_unit_canonical`.
- `\label{thm:pra-hpu-henselian-section}`: `fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus`,
  `padicAlgClToBDeRhamPlus_algebraMap`, `padicAlgClToBDeRham_algebraMap`,
  `bDeRhamPlusGaloisEquiv_padicAlgClToBDeRhamPlus`, `smul_padicAlgClToBDeRham`.
-/

public section

noncomputable section

open Ideal IntermediateField Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped BigOperators PaperLib.FontaineTheory.DeRhamValuation nonZeroDivisors

namespace PaperLib.HenselianPeriodUnits

/-! ### 1. Canonical $\mathbb{C}_\ell$ and $B_{\mathrm{dR}}$ Actions and Cyclotomic Unit -/

section CyclotomicPeriodUnit

private abbrev galEquiv {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K :=
  g

private abbrev WittInvP (ℓ : ℕ) [Fact ℓ.Prime] :=
  Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))

private lemma uniformContinuous_padicAlgCl_gal (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    UniformContinuous (galEquiv g).toRingHom :=
  (AddMonoidHomClass.isometry_of_norm (galEquiv g).toRingHom
    (AlgEquiv.norm_apply (galEquiv g))).uniformContinuous

private def padicComplexGalRingHom (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) : ℂ_[ℓ] →+* ℂ_[ℓ] :=
  UniformSpace.Completion.mapRingHom (galEquiv g).toRingHom
    (uniformContinuous_padicAlgCl_gal ℓ g).continuous

private lemma padicComplexGalRingHom_coe (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    padicComplexGalRingHom ℓ g (x : ℂ_[ℓ]) = ((galEquiv g) x : ℂ_[ℓ]) :=
  UniformSpace.Completion.mapRingHom_coe (uniformContinuous_padicAlgCl_gal ℓ g).continuous x

private lemma continuous_padicComplexGalRingHom (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) :
    Continuous (padicComplexGalRingHom ℓ g) :=
  UniformSpace.Completion.continuous_extension

/-- Canonical isometric ring automorphism of $\mathbb{C}_\ell$ induced by
$g \in \mathrm{Gal}(\overline{\mathbb{Q}}_\ell / \mathbb{Q}_\ell)$. -/
def padicComplexGalEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) : ℂ_[ℓ] ≃+* ℂ_[ℓ] :=
  { padicComplexGalRingHom ℓ g with
    invFun := padicComplexGalRingHom ℓ g⁻¹
    left_inv := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq ((continuous_padicComplexGalRingHom ℓ g⁻¹).comp
        (continuous_padicComplexGalRingHom ℓ g)) continuous_id) fun x ↦ by
      change padicComplexGalRingHom ℓ g⁻¹ (padicComplexGalRingHom ℓ g (x : ℂ_[ℓ])) = (x : ℂ_[ℓ])
      rw [padicComplexGalRingHom_coe, padicComplexGalRingHom_coe]
      exact congrArg (Coe.coe : PadicAlgCl ℓ → ℂ_[ℓ]) ((galEquiv g).symm_apply_apply x)
    right_inv := fun z ↦ UniformSpace.Completion.induction_on z
      (isClosed_eq ((continuous_padicComplexGalRingHom ℓ g).comp
        (continuous_padicComplexGalRingHom ℓ g⁻¹)) continuous_id) fun x ↦ by
      change padicComplexGalRingHom ℓ g (padicComplexGalRingHom ℓ g⁻¹ (x : ℂ_[ℓ])) = (x : ℂ_[ℓ])
      rw [padicComplexGalRingHom_coe, padicComplexGalRingHom_coe]
      exact congrArg (Coe.coe : PadicAlgCl ℓ → ℂ_[ℓ]) ((galEquiv g).apply_symm_apply x) }

/-- `padicComplexGalEquiv` extends the natural Galois action on `PadicAlgCl ℓ`. -/
@[simp, grind =]
theorem padicComplexGalEquiv_coe (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    padicComplexGalEquiv ℓ g (x : ℂ_[ℓ]) = (AlgEquiv.toRingEquiv g x : ℂ_[ℓ]) :=
  padicComplexGalRingHom_coe ℓ g x

/-- Compatibility of `padicComplexGalEquiv` with `algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]`. -/
theorem padicComplexGalEquiv_algebraMap (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    padicComplexGalEquiv ℓ g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (AlgEquiv.toRingEquiv g x) := by
  rw [← PadicComplex.coe_eq ℓ, padicComplexGalEquiv_coe, PadicComplex.coe_eq ℓ]

/-- Identity law for `padicComplexGalEquiv`. -/
@[simp, grind =]
theorem padicComplexGalEquiv_one (ℓ : ℕ) [Fact ℓ.Prime] :
    padicComplexGalEquiv ℓ 1 = RingEquiv.refl ℂ_[ℓ] :=
  RingEquiv.ext fun z ↦ UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_padicComplexGalRingHom ℓ 1) continuous_id) fun x ↦ by
      change padicComplexGalEquiv ℓ 1 (x : ℂ_[ℓ]) = (x : ℂ_[ℓ])
      rw [padicComplexGalEquiv_coe]; rfl

/-- Composition law for `padicComplexGalEquiv`. -/
theorem padicComplexGalEquiv_mul (ℓ : ℕ) [Fact ℓ.Prime]
    (g h : Field.absoluteGaloisGroup ℚ_[ℓ]) (z : ℂ_[ℓ]) :
    padicComplexGalEquiv ℓ (g * h) z =
      padicComplexGalEquiv ℓ g (padicComplexGalEquiv ℓ h z) :=
  UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_padicComplexGalRingHom ℓ (g * h))
      ((continuous_padicComplexGalRingHom ℓ g).comp
        (continuous_padicComplexGalRingHom ℓ h))) fun x ↦ by
    rw [padicComplexGalEquiv_coe, padicComplexGalEquiv_coe, padicComplexGalEquiv_coe]; rfl

/-- Norm preservation of `padicComplexGalEquiv`. -/
@[simp, grind =]
theorem norm_padicComplexGalEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (z : ℂ_[ℓ]) :
    ‖padicComplexGalEquiv ℓ g z‖ = ‖z‖ :=
  UniformSpace.Completion.induction_on z
    (isClosed_eq (continuous_norm.comp (continuous_padicComplexGalRingHom ℓ g)) continuous_norm)
    fun x ↦ by
      change ‖padicComplexGalEquiv ℓ g (x : ℂ_[ℓ])‖ = ‖(x : ℂ_[ℓ])‖
      rw [padicComplexGalEquiv_coe, PadicComplex.norm_extends ℓ, PadicComplex.norm_extends ℓ]
      exact AlgEquiv.norm_apply (galEquiv g) x

/-- Scoped $G_{\mathbb{Q}_\ell}$-action on `powerBoundedSubring ℂ_[ℓ]`. -/
scoped instance instMulSemiringActionPB (ℓ : ℕ) [Fact ℓ.Prime] :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) where
  smul g x := ⟨padicComplexGalEquiv ℓ g x.1,
    mem_powerBoundedSubring.mpr (isPowerBounded_iff_norm_le_one.mpr <| by
      rw [norm_padicComplexGalEquiv]
      exact isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp x.2))⟩
  one_smul x := by
    apply Subtype.ext
    change padicComplexGalEquiv ℓ 1 x.1 = x.1
    simp
  mul_smul g h x := by exact Subtype.ext (padicComplexGalEquiv_mul ℓ g h x.1)
  smul_zero _ := by exact Subtype.ext (map_zero _)
  smul_add _ x y := by exact Subtype.ext (map_add _ x.1 y.1)
  smul_one _ := by exact Subtype.ext (map_one _)
  smul_mul _ x y := by exact Subtype.ext (map_mul _ x.1 y.1)

private lemma isUnit_bDeRhamPlusPadicIntHom_nonZeroDivisors (ℓ : ℕ) [Fact ℓ.Prime]
    (y : (ℤ_[ℓ])⁰) :
    IsUnit (FontaineTheory.bDeRhamPlusPadicIntHom ℓ (powerBoundedSubring ℂ_[ℓ]) y) := by
  have hy : (y : ℤ_[ℓ]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
  have hℓ_witt : IsUnit (ℓ : FontaineTheory.AInfInvertP ℓ (powerBoundedSubring ℂ_[ℓ])) := by
    simpa [map_natCast] using
      IsLocalization.Away.algebraMap_isUnit
        (S := FontaineTheory.AInfInvertP ℓ (powerBoundedSubring ℂ_[ℓ]))
        (ℓ : FontaineTheory.AInfRing ℓ (powerBoundedSubring ℂ_[ℓ]))
  have hℓ_S : IsUnit (ℓ : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
    simpa [map_natCast] using
      hℓ_witt.map (algebraMap _ (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ))
  have hy_eq := congrArg (FontaineTheory.bDeRhamPlusPadicIntHom ℓ (powerBoundedSubring ℂ_[ℓ]))
    (PadicInt.unitCoeff_spec hy)
  rw [hy_eq, map_mul, map_pow, map_natCast]
  exact ((PadicInt.unitCoeff hy).isUnit.map _).mul (hℓ_S.pow (y : ℤ_[ℓ]).valuation)

/-- Canonical ring homomorphism
$\mathbb{Q}_\ell \to+* B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$ lifting
`FontaineTheory.bDeRhamPlusPadicIntHom`. -/
def padicToBDeRhamPlus (ℓ : ℕ) [Fact ℓ.Prime] :
    ℚ_[ℓ] →+* BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  IsLocalization.lift (M := (ℤ_[ℓ])⁰) (S := ℚ_[ℓ])
    (isUnit_bDeRhamPlusPadicIntHom_nonZeroDivisors ℓ)

/-- Canonical ring homomorphism
$\mathbb{Q}_\ell \to+* B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$. -/
def padicToBDeRham (ℓ : ℕ) [Fact ℓ.Prime] :
    ℚ_[ℓ] →+* BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp (padicToBDeRhamPlus ℓ)

/-- Fontaine's $\theta_{\mathrm{dR}} : B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell}) \to+*
\mathbb{C}_\ell$ restricts along `padicToBDeRhamPlus ℓ` to `algebraMap ℚ_[ℓ] ℂ_[ℓ]`. -/
@[simp, grind =]
theorem fontaineThetaDeRhamField_padicToBDeRhamPlus (ℓ : ℕ) [Fact ℓ.Prime] (c : ℚ_[ℓ]) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) (padicToBDeRhamPlus ℓ c) =
      algebraMap ℚ_[ℓ] ℂ_[ℓ] c := by
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
  have hz : ∀ x : ℤ_[ℓ],
      θ (FontaineTheory.bDeRhamPlusPadicIntHom ℓ (powerBoundedSubring ℂ_[ℓ]) x) =
        algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] x) := by
    let φ₁ : ℤ_[ℓ] →+* powerBoundedSubring ℂ_[ℓ] :=
      (WittVector.fontaineTheta (powerBoundedSubring ℂ_[ℓ]) ℓ).comp
        (PadicHodge.padicIntToAinf ℓ (powerBoundedSubring ℂ_[ℓ]))
    have hnorm_le : ∀ x : ℤ_[ℓ],
        algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] x) ∈ powerBoundedSubring ℂ_[ℓ] := fun x ↦ by
      rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, norm_algebraMap']
      exact PadicInt.norm_le_one x
    let φ₂ : ℤ_[ℓ] →+* powerBoundedSubring ℂ_[ℓ] :=
      { toFun x := ⟨algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] x), hnorm_le x⟩
        map_one' := Subtype.ext (by simp)
        map_mul' _ _ := Subtype.ext (by simp)
        map_zero' := Subtype.ext (by simp)
        map_add' _ _ := Subtype.ext (by simp) }
    have hφ_eq : ∀ x : ℤ_[ℓ], φ₁ x = φ₂ x := fun x ↦ by
      refine sub_eq_zero.mp
        (IsHausdorff.haus' (I := Ideal.span {(ℓ : powerBoundedSubring ℂ_[ℓ])})
          (M := powerBoundedSubring ℂ_[ℓ]) _ fun n ↦ ?_)
      rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
        Ideal.mem_span_singleton]
      obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x)
      refine ⟨φ₁ d - φ₂ d, ?_⟩
      have hsub : x = (ℓ : ℤ_[ℓ]) ^ n * d + (x.appr n : ℤ_[ℓ]) := sub_eq_iff_eq_add.mp hd
      conv_lhs => rw [hsub]
      simp [map_add, map_mul, map_pow, map_natCast, mul_sub]
    intro x
    have hval := congrArg (Subtype.val : powerBoundedSubring ℂ_[ℓ] → ℂ_[ℓ]) (hφ_eq x)
    dsimp only [θ]
    rw [FontaineTheory.bDeRhamPlusPadicIntHom_apply,
      IsPerfectoidField.fontaineThetaDeRhamField_apply,
      fontaineThetaDeRham_algebraMap, fontaineThetaInvertP_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap]
    exact hval
  have hhom : θ.comp (padicToBDeRhamPlus ℓ) = algebraMap ℚ_[ℓ] ℂ_[ℓ] := by
    refine IsLocalization.ringHom_ext (ℤ_[ℓ])⁰ ?_
    ext x
    simp only [RingHom.comp_apply, padicToBDeRhamPlus, IsLocalization.lift_eq, hz x]
  exact RingHom.congr_fun hhom c

private lemma bDeRhamPlusGaloisEquiv_padicToBDeRhamPlus (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (c : ℚ_[ℓ]) :
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
        (padicToBDeRhamPlus ℓ c) =
      padicToBDeRhamPlus ℓ c := by
  let e := FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
  have hhom : e.toRingHom.comp (padicToBDeRhamPlus ℓ) = padicToBDeRhamPlus ℓ := by
    refine IsLocalization.ringHom_ext (ℤ_[ℓ])⁰ ?_
    ext x
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      padicToBDeRhamPlus, IsLocalization.lift_eq]
    exact FontaineTheory.bDeRhamPlusGaloisEquiv_bDeRhamPlusPadicIntHom ℓ g x
  exact RingHom.congr_fun hhom c

/-- Scoped `Field` instance on `BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
scoped instance instFieldBDeRham (ℓ : ℕ) [Fact ℓ.Prime] :
    Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)

/-- Scoped `Algebra ℚ_[ℓ]` instance on `BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
scoped instance instAlgebraPadicBDeRhamScoped (ℓ : ℕ) [Fact ℓ.Prime] :
    Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  (padicToBDeRham ℓ).toAlgebra

private lemma bDeRhamGaloisEquiv_one_apply (ℓ : ℕ) [Fact ℓ.Prime]
    (z : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) 1 z = z := by
  obtain ⟨⟨a, b⟩, hzb⟩ :=
    IsLocalization.surj (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)⁰ z
  dsimp only at hzb
  have hub : IsUnit (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) b) :=
    IsLocalization.map_units (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) b
  apply hub.mul_right_cancel
  have h1 := congrArg (FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) 1) hzb
  rw [map_mul, FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_one_apply,
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_one_apply] at h1
  exact h1.trans hzb.symm

private lemma bDeRhamGaloisEquiv_mul_apply (ℓ : ℕ) [Fact ℓ.Prime]
    (g h : Field.absoluteGaloisGroup ℚ_[ℓ])
    (z : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) (g * h) z =
      FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
        (FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
          (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) h z) := by
  obtain ⟨⟨a, b⟩, hzb⟩ :=
    IsLocalization.surj (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)⁰ z
  dsimp only at hzb
  let egh := FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) (g * h)
  have hub : IsUnit (egh (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) b)) :=
    (IsLocalization.map_units (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) b).map egh.toRingHom
  apply hub.mul_right_cancel
  have h1 := congrArg egh hzb
  have h2 := congrArg (fun u ↦
    FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
      (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
      (FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) h u)) hzb
  dsimp only [egh] at h1 ⊢
  rw [map_mul, FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap ℓ _ _ (g * h) a] at h1
  rw [map_mul, map_mul, FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_mul_apply,
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_mul_apply,
    ← FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap ℓ
      (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) (g * h) b] at h2
  exact h1.trans h2.symm

/-- Scoped $G_{\mathbb{Q}_\ell}$-action on `BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ` via
`FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv`. -/
scoped instance instMulSemiringActionBDeRhamScoped (ℓ : ℕ) [Fact ℓ.Prime] :
    MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) where
  smul g z := FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g z
  one_smul z := by exact bDeRhamGaloisEquiv_one_apply ℓ z
  mul_smul g h z := by exact bDeRhamGaloisEquiv_mul_apply ℓ g h z
  smul_zero _ := by exact map_zero _
  smul_add _ x y := by exact map_add _ x y
  smul_one _ := by exact map_one _
  smul_mul _ x y := by exact map_mul _ x y

/-- Scoped `SMulCommClass` compatibility on `BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
scoped instance instSMulCommClassPadicBDeRhamScoped (ℓ : ℕ) [Fact ℓ.Prime] :
    SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) where
  smul_comm g c z := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ _ (powerBoundedSubring ℂ_[ℓ]) g
        (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
          (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (padicToBDeRhamPlus ℓ c) * z) =
      algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
          (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (padicToBDeRhamPlus ℓ c) *
        FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ _ (powerBoundedSubring ℂ_[ℓ]) g z
    rw [map_mul, FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
      bDeRhamPlusGaloisEquiv_padicToBDeRhamPlus]

/-- Predicate characterizing any `Algebra ℚ_[ℓ]` and `MulSemiringAction G_{ℚ_[ℓ]}` on
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ` induced by `PadicHodge.padicIntToAinf` and
`PadicHodge.ainfGaloisEquiv` (avoiding global typeclass diamonds with `PolarizedGalois`). -/
@[expose] def IsCanonicalBDeRhamAction (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)] : Prop :=
  (∀ x : ℤ_[ℓ],
    algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (algebraMap ℤ_[ℓ] ℚ_[ℓ] x) =
      algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (FontaineTheory.bDeRhamPlusPadicIntHom ℓ (powerBoundedSubring ℂ_[ℓ]) x)) ∧
  ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
    ∃ ePlus : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ ≃+*
        BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ,
      (∀ x : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ,
        g • algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
            (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) x =
          algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
            (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) (ePlus x)) ∧
      ∀ w : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]),
        ePlus (algebraMap
            (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
            (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
            (algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
              (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))) w)) =
          algebraMap
            (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
            (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
            (algebraMap (PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ]))
              (Localization.Away (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
              (PadicHodge.ainfGaloisEquiv ℓ (Field.absoluteGaloisGroup ℚ_[ℓ])
                (powerBoundedSubring ℂ_[ℓ]) g w))

private lemma maximalIdeal_bDeRhamPlus_span_and_complete (ℓ : ℕ) [hp : Fact ℓ.Prime] :
    (∃ ξ_inv : WittInvP ℓ,
      IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) =
        Ideal.span
          {algebraMap (WittInvP ℓ) (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) ξ_inv}) ∧
    IsAdicComplete (IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ))
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  let I := RingHom.ker (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ)
  obtain ⟨ξ, hξ⟩ :=
    IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := ℓ) (A := powerBoundedSubring ℂ_[ℓ])
  let ξ_inv : WittInvP ℓ := algebraMap _ (WittInvP ℓ) ξ
  have hI : I = Ideal.span {ξ_inv} := ker_fontaineThetaInvertP_eq_span hξ
  have hfg : I.FG := hI ▸ Submodule.fg_span_singleton _
  have hmax : IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) =
      I.map (algebraMap _ (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)) := by
    rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])]
    have hker_eq :
        RingHom.ker (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])) =
          RingHom.ker (fontaineThetaDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
      rw [IsPerfectoidField.fontaineThetaDeRhamField_def]
      exact Ideal.ext fun _ ↦ map_eq_zero_iff
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ]))
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).injective
    rw [hker_eq, ker_fontaineThetaDeRham_eq_span hξ, hI, Ideal.map_span, Set.image_singleton]
    rfl
  exact ⟨⟨ξ_inv, by rw [hmax, hI, Ideal.map_span, Set.image_singleton]⟩,
    hmax ▸ AdicCompletion.isAdicComplete_self I hfg⟩

private lemma exists_wittInvP_sub_mem_maximalIdeal (ℓ : ℕ) [hp : Fact ℓ.Prime]
    (u : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    ∃ z : WittInvP ℓ,
      u - algebraMap (WittInvP ℓ) (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) z ∈
        IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
  have hF : Function.Surjective (fun y : ModP (powerBoundedSubring ℂ_[ℓ]) ℓ ↦ y ^ ℓ) :=
    @IsIntegralPerfectoid.frobenius_surjective ℓ hp (powerBoundedSubring ℂ_[ℓ]) _ inferInstance
  obtain ⟨z, hz⟩ := surjective_fontaineThetaInvertP hF
    ((IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).symm
      (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) u))
  refine ⟨z, ?_⟩
  rw [← IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ]),
    RingHom.mem_ker, map_sub,
    IsPerfectoidField.fontaineThetaDeRhamField_apply (x := algebraMap (WittInvP ℓ) _ z),
    fontaineThetaDeRham_algebraMap, hz, RingEquiv.apply_symm_apply, sub_self]

private lemma map_mem_maximalIdeal_local {S : Type*} [CommRing S] [IsLocalRing S]
    (e : S ≃+* S) {u : S} (hu : u ∈ IsLocalRing.maximalIdeal S) :
    e u ∈ IsLocalRing.maximalIdeal S := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hu ⊢
  exact fun hunit ↦ hu (by
    have hs := hunit.map e.symm.toRingHom
    rwa [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply] at hs)

private lemma ideal_pow_map_mem_local {S : Type*} [CommRing S] (I : Ideal S) (e : S ≃+* S)
    (hI : ∀ x ∈ I, e x ∈ I) : ∀ (n : ℕ) {x : S}, x ∈ I ^ n → e x ∈ I ^ n
  | 0, _, _ => by simp
  | n + 1, _, hx => by
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx
      (fun a ha b hb ↦ by
        rw [map_mul]
        exact Ideal.mul_mem_mul (ideal_pow_map_mem_local I e hI n ha) (hI b hb))
      (fun a b ha hb ↦ by rw [map_add]; exact (I ^ n * I).add_mem ha hb)

/-- Uniqueness of the canonical `ℚ_[ℓ]`-algebra map into `BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
theorem eq_padicToBDeRham_of_canonical (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ) (c : ℚ_[ℓ]) :
    algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) c = padicToBDeRham ℓ c := by
  have hhom : algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) = padicToBDeRham ℓ := by
    refine IsLocalization.ringHom_ext (ℤ_[ℓ])⁰ ?_
    ext x
    simp only [RingHom.comp_apply, hcan.1 x, padicToBDeRham, padicToBDeRhamPlus,
      IsLocalization.lift_eq]
  exact RingHom.congr_fun hhom c

/-- Uniqueness of the canonical $G_{\mathbb{Q}_\ell}$-action on
`BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ`. -/
theorem eq_bDeRhamGaloisEquiv_of_canonical (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ)
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (z : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    g • z = FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
      (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g z := by
  obtain ⟨e₁, he₁_alg, he₁_ainf⟩ := hcan.2 g
  let S := BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ
  let J := IsLocalRing.maximalIdeal S
  let e₂ : S ≃+* S := FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
  have hePlus : ∀ x : S, e₁ x = e₂ x := fun x ↦ by
    obtain ⟨⟨ξ_inv, hJ_span⟩, hcomp⟩ := maximalIdeal_bDeRhamPlus_span_and_complete ℓ
    let ϖ : S := algebraMap (WittInvP ℓ) S ξ_inv
    have happrox : ∀ k : ℕ, ∃ u : WittInvP ℓ, x - algebraMap (WittInvP ℓ) S u ∈ J ^ k := by
      intro k; induction k with
      | zero => rw [pow_zero, Ideal.one_eq_top]; exact ⟨0, Submodule.mem_top⟩
      | succ k ih =>
        obtain ⟨u, hu⟩ := ih
        dsimp only [J, S] at hu
        rw [hJ_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hu
        obtain ⟨r, hr⟩ := hu
        obtain ⟨w, hw⟩ := exists_wittInvP_sub_mem_maximalIdeal ℓ r
        refine ⟨u + ξ_inv ^ k * w, ?_⟩
        have hdiff : x - algebraMap (WittInvP ℓ) S (u + ξ_inv ^ k * w) =
            ϖ ^ k * (r - algebraMap (WittInvP ℓ) S w) := by
          dsimp only [S, ϖ]
          rw [map_add, ← sub_sub, hr, map_mul, map_pow, ← mul_sub]
        have hϖ_mem : ϖ ∈ J := by
          dsimp only [J, S, ϖ]
          rw [hJ_span]
          exact Ideal.mem_span_singleton_self _
        rw [hdiff, pow_succ]
        exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hϖ_mem k) hw
    have hwitt : ∀ u : WittInvP ℓ,
        e₁ (algebraMap (WittInvP ℓ) S u) = e₂ (algebraMap (WittInvP ℓ) S u) := by
      have hhom : (e₁.toRingHom.comp (algebraMap (WittInvP ℓ) S)) =
          (e₂.toRingHom.comp (algebraMap (WittInvP ℓ) S)) := by
        apply IsLocalization.ringHom_ext
          (Submonoid.powers (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
        ext w
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        rw [he₁_ainf w]
        change _ = e₂ (AdicCompletion.of _ _ (algebraMap _ (WittInvP ℓ) w))
        rw [FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_of,
          FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv_algebraMap]
        rfl
      exact fun u ↦ RingHom.congr_fun hhom u
    have hmem_all : ∀ k : ℕ, e₁ x - e₂ x ∈ (J ^ k • ⊤ : Ideal S) := fun k ↦ by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      obtain ⟨u, hu⟩ := happrox k
      let x₀ : S := algebraMap (WittInvP ℓ) S u
      have hsplit : e₁ x - e₂ x = e₁ (x - x₀) - e₂ (x - x₀) := by
        calc e₁ x - e₂ x
            = e₁ ((x - x₀) + x₀) - e₂ ((x - x₀) + x₀) := by rw [sub_add_cancel]
          _ = e₁ (x - x₀) - e₂ (x - x₀) := by
              rw [map_add, map_add, hwitt u, add_sub_add_right_eq_sub]
      rw [hsplit]
      exact (J ^ k).sub_mem
        (ideal_pow_map_mem_local J e₁ (fun _ ↦ map_mem_maximalIdeal_local e₁) k hu)
        (ideal_pow_map_mem_local J e₂ (fun _ ↦ map_mem_maximalIdeal_local e₂) k hu)
    have hbot : (⨅ k : ℕ, J ^ k • ⊤ : Ideal S) = ⊥ := hcomp.toIsHausdorff.iInf_pow_smul
    exact sub_eq_zero.mp (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_iInf.mpr hmem_all))
  obtain ⟨⟨a, b⟩, hzb⟩ := IsLocalization.surj S⁰ z
  dsimp only at hzb
  let eg := FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
  have hub : IsUnit (eg (algebraMap S (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) b)) :=
    (IsLocalization.map_units (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) b).map eg.toRingHom
  apply hub.mul_right_cancel
  have h1 : g • (z * algebraMap S (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) b) =
      g • algebraMap S (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) a := congrArg (g • ·) hzb
  dsimp only [S, eg] at h1 ⊢
  rw [smul_mul', he₁_alg a, he₁_alg b, hePlus a, hePlus b,
    ← FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap ℓ _
      (powerBoundedSubring ℂ_[ℓ]) g b] at h1
  have h2 := congrArg eg hzb
  dsimp only [S, eg] at h2
  rw [map_mul, FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap ℓ _ _ g a] at h2
  exact h1.trans h2.symm

/-- The scoped `BDeRham` instances satisfy `IsCanonicalBDeRhamAction ℓ`. -/
theorem isCanonicalBDeRhamAction_scoped (ℓ : ℕ) [Fact ℓ.Prime] :
    IsCanonicalBDeRhamAction ℓ := by
  refine ⟨fun x ↦ ?_, fun g ↦ ⟨FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g, fun x ↦ ?_, fun w ↦ ?_⟩⟩
  · change padicToBDeRham ℓ (algebraMap ℤ_[ℓ] ℚ_[ℓ] x) = _
    simp only [padicToBDeRham, RingHom.comp_apply, padicToBDeRhamPlus, IsLocalization.lift_eq]
  · exact FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap ℓ _
      (powerBoundedSubring ℂ_[ℓ]) g x
  · change FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ _ (powerBoundedSubring ℂ_[ℓ]) g
      (AdicCompletion.of _ _ (algebraMap _ (WittInvP ℓ) w)) = _
    rw [FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_of,
      FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv_algebraMap]
    rfl

/-- **Fontaine's Cyclotomic Period Unit Theorem** (Fontaine 1982, 1994): constructs the
irreducible cyclotomic uniformizer `t_plus ∈ BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ` generating
`maximalIdeal` and its unit `u_t ∈ (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ` transforming on all of
$G_{\mathbb{Q}_\ell}$ and for all $m \in \mathbb{Z}$ by
$g \cdot u_t^m = \varepsilon_\ell(g)^m u_t^m$. -/
theorem exists_bDeRham_cyclotomic_period_unit (ℓ : ℕ) [hp : Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ) :
    ∃ (t_plus : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (u_t : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ),
      Irreducible t_plus ∧
      IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) =
        Ideal.span {t_plus} ∧
      (u_t : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) =
        algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
          (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) t_plus ∧
      ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (m : ℤ),
        g • ((u_t ^ m : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ) :
            BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) =
          algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ]) *
            ((u_t ^ m : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ) :
              BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) := by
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
  have hseq_memO : ∀ n : ℕ, ιC (seqAlg n) ∈ 𝓞_ℂ_[ℓ] := fun n ↦ by
    rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe,
      PadicComplex.valuation_coe, ← PadicComplex.coe_eq ℓ, PadicComplex.norm_extends ℓ]
    have hpow1 : ‖seqAlg n‖ ^ (ℓ ^ n) = 1 := by rw [← norm_pow, hseq_one n, norm_one]
    by_contra! hgt
    linarith [one_lt_pow₀ hgt (pow_ne_zero n hp.out.ne_zero)]
  let eOPB : 𝓞_ℂ_[ℓ] ≃+* powerBoundedSubring ℂ_[ℓ] :=
    FontaineTheory.thetaPadicComplexIntEquivPowerBounded ℓ
  let ζO : FontaineTheory.TiltPerfection.CompatibleRootSystem 𝓞_ℂ_[ℓ] ℓ :=
    ⟨fun n ↦ ⟨ιC (seqAlg n), hseq_memO n⟩, fun n ↦ Subtype.ext (by
      change (ιC (seqAlg (n + 1))) ^ ℓ = ιC (seqAlg n); rw [← map_pow, hseq_pow])⟩
  let ζ : FontaineTheory.TiltPerfection.CompatibleRootSystem (powerBoundedSubring ℂ_[ℓ]) ℓ :=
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
  let ε : FontaineTheory.TiltRing ℓ (powerBoundedSubring ℂ_[ℓ]) :=
    FontaineTheory.TiltPerfection.toPreTilt ℓ ζ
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
    apply (frobeniusEquiv (FontaineTheory.TiltRing ℓ (powerBoundedSubring ℂ_[ℓ])) ℓ).injective
    rw [RingEquiv.apply_symm_apply, hε_eq, frobeniusEquiv_def, ← map_pow, ← frobeniusEquiv_def,
      RingEquiv.apply_symm_apply]
  have hainf_inv : ∀ w : FontaineTheory.AInfRing ℓ (powerBoundedSubring ℂ_[ℓ]),
      FontaineTheory.ainfRingHom ℓ eOPB.toRingHom
        (FontaineTheory.ainfRingHom ℓ eOPB.symm.toRingHom w) = w := fun w ↦
    WittVector.ext fun n ↦ FontaineTheory.TiltPerfection.preTilt_ext fun k ↦ by
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff k (w.coeff n))
      rw [FontaineTheory.coeff_ainfRingHom, FontaineTheory.coeff_ainfRingHom]
      have h1 := FontaineTheory.coeff_tiltRingHom_mk ℓ eOPB.symm.toRingHom k hr.symm
      have h2 := FontaineTheory.coeff_tiltRingHom_mk ℓ eOPB.toRingHom k h1
      rw [h2, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.coe_coe, eOPB.apply_symm_apply, hr]
  have hkerPB : RingHom.ker (WittVector.fontaineTheta (powerBoundedSubring ℂ_[ℓ]) ℓ) =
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
      change WittVector.fontaineTheta (powerBoundedSubring ℂ_[ℓ]) ℓ _ = _ at hm
      rw [hm]
      have hxiO : WittVector.fontaineTheta 𝓞_ℂ_[ℓ] ℓ
          (FontaineTheory.ThetaKernel.xiCyclotomic εO) = 0 :=
        RingHom.mem_ker.mp (hkerO ▸ Ideal.mem_span_singleton_self _)
      change eOPB (WittVector.fontaineTheta 𝓞_ℂ_[ℓ] ℓ _) = 0
      rw [map_mul, hxiO, zero_mul, map_zero]
  have hcycPB :
      (∑ i ∈ Finset.range ℓ,
        (((frobeniusEquiv (FontaineTheory.TiltRing ℓ (powerBoundedSubring ℂ_[ℓ])) ℓ).symm
          ε).untilt) ^ i) = 0 :=
    (FontaineTheory.ThetaKernel.xiCyclotomic_mem_ker_iff ε).mp
      (hkerPB ▸ Ideal.mem_span_singleton_self _)
  have hmaxPB : (RingHom.ker (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ)).IsMaximal := by
    let eInv := IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])
    let φ := eInv.toRingHom.comp (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ)
    have hF : Function.Surjective (fun x : ModP (powerBoundedSubring ℂ_[ℓ]) ℓ ↦ x ^ ℓ) :=
      @IsIntegralPerfectoid.frobenius_surjective ℓ hp (powerBoundedSubring ℂ_[ℓ]) _ inferInstance
    have hker_eq : RingHom.ker φ =
        RingHom.ker (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
      Ideal.ext fun _ ↦ map_eq_zero_iff eInv eInv.injective
    exact hker_eq ▸ RingHom.ker_isMaximal_of_surjective φ
      (eInv.surjective.comp (surjective_fontaineThetaInvertP hF))
  have hp_reg : (ℓ : powerBoundedSubring ℂ_[ℓ]) ∈ (powerBoundedSubring ℂ_[ℓ])⁰ :=
    mem_nonZeroDivisors_of_ne_zero (fun h0 ↦ hpC (congrArg Subtype.val h0))
  have hdist : WittVector.IsDistinguished (FontaineTheory.ThetaKernel.xiCyclotomic ε) :=
    FontaineTheory.ThetaKernel.isDistinguished_xiCyclotomic
      (FontaineTheory.TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)
  let t_plus : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
    FontaineTheory.FontaineLog.fontainePeriodT (powerBoundedSubring ℂ_[ℓ]) ℓ ε
      (FontaineTheory.TiltPerfection.untilt_of_isCyclotomicRootSystem hζ)
  have hirr : Irreducible t_plus :=
    FontaineTheory.tDeRham_irreducible_of_cyclotomic hcycPB hkerPB hmaxPB
  have hmax_t : IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) =
      Ideal.span {t_plus} :=
    (FontaineTheory.bDeRhamPlus_maximalIdeal_eq_span_tDeRham hcycPB hkerPB hmaxPB).1
  have ht_bdr_ne : algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) t_plus ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective
      (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ))).mpr hirr.ne_zero
  let u_t : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ :=
    Units.mk0 (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) t_plus) ht_bdr_ne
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
  rw [eq_bDeRhamGaloisEquiv_of_canonical ℓ hcan g,
    FontaineTheory.bDeRhamGaloisEquiv_tDeRham_zpow hp_reg hdist hkerPB ζ hζ
      (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ]) hact u_t rfl g m]
  congr 1
  have hhom_eq : ((algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
      (FontaineTheory.bDeRhamPlusPadicIntHom ℓ (powerBoundedSubring ℂ_[ℓ]))) =
      (algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ]) :=
    RingHom.ext fun a ↦ (hcan.1 a).symm
  let u1 := Units.map ((algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
    (FontaineTheory.bDeRhamPlusPadicIntHom ℓ (powerBoundedSubring ℂ_[ℓ]))).toMonoidHom
    (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g)
  let u2 := Units.map (algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).toMonoidHom
    (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g)
  have hu_pow : u1 ^ m = u2 := by
    apply Units.ext
    change ((u1 ^ m : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ) :
        BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) =
      algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ])
    have hu1_eq : u1 = Units.map ((algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
        (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toMonoidHom
        (TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g) := by
      dsimp only [u1]; rw [hhom_eq]
    rw [hu1_eq, ← map_zpow, TauCeti.cyclotomicCharacterPow_apply]; rfl
  exact congrArg Units.val hu_pow

/-- Unconditional specialization of `exists_bDeRham_cyclotomic_period_unit` to the canonical
`DeRhamValuation` Galois action. -/
theorem exists_bDeRham_cyclotomic_period_unit_canonical (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ (t_plus : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (u_t : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ),
      Irreducible t_plus ∧
      IsLocalRing.maximalIdeal (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) =
        Ideal.span {t_plus} ∧
      (u_t : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) =
        algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
          (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) t_plus ∧
      ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (m : ℤ),
        g • ((u_t ^ m : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ) :
            BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) =
          algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ]) *
            ((u_t ^ m : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ) :
              BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  exists_bDeRham_cyclotomic_period_unit ℓ (isCanonicalBDeRhamAction_scoped ℓ)

end CyclotomicPeriodUnit

/-! ### 2. Henselian $\overline{\mathbb{Q}}_\ell$-Section of $\theta_{\mathrm{dR}}$ -/

section HenselianSection

private lemma fontaineThetaDeRhamField_bDeRhamPlusGaloisEquiv (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ])
    (x : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
        (FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
          (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g x) =
      padicComplexGalEquiv ℓ g
        (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) x) := by
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
  let e := FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
  have hloc : ((padicComplexGalEquiv ℓ g).toRingHom.comp
        (IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).toRingHom).comp
        (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ) =
      ((IsPerfectoidField.powerBoundedSubringInvertPEquiv (p := ℓ) (K := ℂ_[ℓ])).toRingHom.comp
        (fontaineThetaInvertP (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp
        (FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv ℓ
          (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g).toRingHom := by
    apply IsLocalization.ringHom_ext
      (Submonoid.powers (ℓ : PadicHodge.Ainf ℓ (powerBoundedSubring ℂ_[ℓ])))
    ext w
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv_algebraMap,
      fontaineThetaInvertP_algebraMap,
      IsPerfectoidField.powerBoundedSubringInvertPEquiv_algebraMap,
      PadicHodge.fontaineTheta_ainfGaloisEquiv]
    rfl
  obtain ⟨z, hmem⟩ := exists_wittInvP_sub_mem_maximalIdeal ℓ x
  let x₀ : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ := algebraMap (WittInvP ℓ) _ z
  have hker := IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])
  have hθ_x0 : θ x₀ = θ x := by
    have h0 := RingHom.mem_ker.mp (hker.symm ▸ hmem)
    rw [map_sub] at h0; exact (sub_eq_zero.mp h0).symm
  have hθ_diff : θ (e (x - x₀)) = 0 :=
    RingHom.mem_ker.mp (hker.symm ▸ map_mem_maximalIdeal_local e hmem)
  have hx_decomp : x = (x - x₀) + x₀ := (sub_add_cancel x x₀).symm
  conv_lhs => rw [hx_decomp, map_add, map_add, hθ_diff, zero_add]
  have hg_x0 : e x₀ = algebraMap (WittInvP ℓ) _
      (FontaineTheory.DeRhamValuation.wittInvPGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g z) :=
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv_of ℓ
      (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g z
  rw [hg_x0, ← hθ_x0]
  dsimp only [θ]
  rw [IsPerfectoidField.fontaineThetaDeRhamField_apply,
    IsPerfectoidField.fontaineThetaDeRhamField_apply, fontaineThetaDeRham_algebraMap,
    fontaineThetaDeRham_algebraMap]
  exact (RingHom.congr_fun hloc z).symm

private lemma aeval_derivative_minpoly_ne_zero (ℓ : ℕ) [Fact ℓ.Prime] (x : PadicAlgCl ℓ) :
    Polynomial.aeval x (minpoly ℚ_[ℓ] x).derivative ≠ 0 := by
  have hx_int : IsIntegral ℚ_[ℓ] x := Algebra.IsIntegral.isIntegral x
  have hsep : (minpoly ℚ_[ℓ] x).Separable := (minpoly.irreducible hx_int).separable
  obtain ⟨u, v, huv⟩ := hsep
  intro h0
  have h1 := congrArg (Polynomial.aeval x) huv
  rw [map_add, map_mul, map_mul, minpoly.aeval, h0, mul_zero, mul_zero, add_zero, map_one] at h1
  exact zero_ne_one h1

private lemma theta_eval_map_padicToBDeRhamPlus (ℓ : ℕ) [Fact ℓ.Prime]
    (P : ℚ_[ℓ][X]) (z : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
        ((P.map (padicToBDeRhamPlus ℓ)).eval z) =
      (P.map (algebraMap ℚ_[ℓ] ℂ_[ℓ])).eval
        (IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) z) := by
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
  have hθ_comp : θ.comp (padicToBDeRhamPlus ℓ) = algebraMap ℚ_[ℓ] ℂ_[ℓ] :=
    RingHom.ext (fontaineThetaDeRhamField_padicToBDeRhamPlus ℓ)
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hθ_comp]

private lemma eval_map_padicComplex_eq_aeval (ℓ : ℕ) [Fact ℓ.Prime]
    (P : ℚ_[ℓ][X]) (x : PadicAlgCl ℓ) :
    (P.map (algebraMap ℚ_[ℓ] ℂ_[ℓ])).eval (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (Polynomial.aeval x P) := by
  rw [Polynomial.eval_map, IsScalarTower.algebraMap_eq ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ],
    ← Polynomial.hom_eval₂]
  rfl

private lemma existsUnique_hensel_lift_algCl (ℓ : ℕ) [Fact ℓ.Prime] (x : PadicAlgCl ℓ) :
    ∃! y : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ,
      ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval y = 0 ∧
      IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) y =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x := by
  let S := BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ
  let J := IsLocalRing.maximalIdeal S
  let θ := IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
  let ιC := algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
  have hkerθ : RingHom.ker θ = J :=
    IsPerfectoidField.ker_fontaineThetaDeRhamField_eq_maximalIdeal (p := ℓ) (K := ℂ_[ℓ])
  let f₀ : ℚ_[ℓ][X] := minpoly ℚ_[ℓ] x
  let f : S[X] := f₀.map (padicToBDeRhamPlus ℓ)
  have hf_monic : f.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  obtain ⟨a₀, ha₀⟩ :=
    IsPerfectoidField.surjective_fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) (ιC x)
  have hf_a0 : f.eval a₀ ∈ J := by
    rw [← hkerθ, RingHom.mem_ker]
    dsimp only [f]
    rw [theta_eval_map_padicToBDeRhamPlus, ha₀, eval_map_padicComplex_eq_aeval, minpoly.aeval,
      map_zero]
  have hderiv_unit : ∀ z : S, θ z = ιC x → IsUnit (f.derivative.eval z) := fun z hz ↦ by
    rw [← IsLocalRing.notMem_maximalIdeal]
    change f.derivative.eval z ∉ J
    rw [← hkerθ, RingHom.mem_ker]
    have hder_map : f.derivative = f₀.derivative.map (padicToBDeRhamPlus ℓ) :=
      Polynomial.derivative_map f₀ (padicToBDeRhamPlus ℓ)
    rw [hder_map, theta_eval_map_padicToBDeRhamPlus, hz, eval_map_padicComplex_eq_aeval]
    exact (map_ne_zero_iff ιC ιC.injective).mpr (aeval_derivative_minpoly_ne_zero ℓ x)
  have hcomp : IsAdicComplete J S := (maximalIdeal_bDeRhamPlus_span_and_complete ℓ).2
  have hhens : HenselianRing S J := @IsAdicComplete.henselianRing S _ J hcomp
  obtain ⟨y, hy_root, hy_mod⟩ :=
    hhens.is_henselian f hf_monic a₀ hf_a0 ((hderiv_unit a₀ ha₀).map (Ideal.Quotient.mk J))
  have hy_θ : θ y = ιC x := by
    have hdiff : θ (y - a₀) = 0 := RingHom.mem_ker.mp (hkerθ.symm ▸ hy_mod)
    rwa [map_sub, ha₀, sub_eq_zero] at hdiff
  refine ⟨y, ⟨hy_root, hy_θ⟩, fun y' ⟨hy'_root, hy'_θ⟩ ↦ ?_⟩
  have hnot_unit : ¬IsUnit (y' - y) := by
    rw [← IsLocalRing.notMem_maximalIdeal, not_not]
    change y' - y ∈ J
    rw [← hkerθ, RingHom.mem_ker, map_sub, hy'_θ, hy_θ, sub_self]
  exact IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hy'_root hy_root hnot_unit
    (hderiv_unit y' hy'_θ)

private def liftAlgClFun (ℓ : ℕ) [Fact ℓ.Prime] (x : PadicAlgCl ℓ) :
    BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (existsUnique_hensel_lift_algCl ℓ x).choose

private lemma liftAlgClFun_spec (ℓ : ℕ) [Fact ℓ.Prime] (x : PadicAlgCl ℓ) :
    ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval (liftAlgClFun ℓ x) = 0 ∧
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) (liftAlgClFun ℓ x) =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x :=
  (existsUnique_hensel_lift_algCl ℓ x).choose_spec.1

private lemma liftAlgClFun_unique (ℓ : ℕ) [Fact ℓ.Prime] (x : PadicAlgCl ℓ)
    {y : BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ}
    (hy_root : ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval y = 0)
    (hy_θ : IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ]) y =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) :
    y = liftAlgClFun ℓ x :=
  (existsUnique_hensel_lift_algCl ℓ x).choose_spec.2 y ⟨hy_root, hy_θ⟩

private lemma liftAlgClFun_aeval (ℓ : ℕ) [Fact ℓ.Prime] (γ : PadicAlgCl ℓ) (P : ℚ_[ℓ][X]) :
    liftAlgClFun ℓ (Polynomial.aeval γ P) =
      (P.map (padicToBDeRhamPlus ℓ)).eval (liftAlgClFun ℓ γ) := by
  symm
  apply liftAlgClFun_unique ℓ (Polynomial.aeval γ P)
  · let x := Polynomial.aeval γ P
    have hcomp_zero : Polynomial.aeval γ ((minpoly ℚ_[ℓ] x).comp P) = 0 := by
      rw [Polynomial.aeval_comp]; exact minpoly.aeval ℚ_[ℓ] x
    obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ_[ℓ] γ hcomp_zero
    have hmap := congrArg (Polynomial.map (padicToBDeRhamPlus ℓ)) hQ
    rw [Polynomial.map_comp, Polynomial.map_mul] at hmap
    have hev := congrArg (fun R ↦ Polynomial.eval (liftAlgClFun ℓ γ) R) hmap
    rw [Polynomial.eval_comp, Polynomial.eval_mul, (liftAlgClFun_spec ℓ γ).1, zero_mul] at hev
    exact hev
  · rw [theta_eval_map_padicToBDeRhamPlus, (liftAlgClFun_spec ℓ γ).2,
      eval_map_padicComplex_eq_aeval]

private lemma exists_common_aeval_algCl (ℓ : ℕ) [Fact ℓ.Prime] (x y : PadicAlgCl ℓ) :
    ∃ (γ : PadicAlgCl ℓ) (Px Py : ℚ_[ℓ][X]),
      Polynomial.aeval γ Px = x ∧ Polynomial.aeval γ Py = y := by
  let Ex : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := ℚ_[ℓ]⟮x⟯
  let Ey : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := ℚ_[ℓ]⟮y⟯
  have _ : FiniteDimensional ℚ_[ℓ] Ex :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have _ : FiniteDimensional ℚ_[ℓ] Ey :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  let K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := Ex ⊔ Ey
  obtain ⟨γK, hγK⟩ := Field.exists_primitive_element ℚ_[ℓ] K
  let pb : PowerBasis ℚ_[ℓ] K :=
    PowerBasis.ofAdjoinSimpleEqTop (Algebra.IsIntegral.isIntegral γK) hγK
  have hgen : pb.gen = γK := Subtype.ext (by simp [pb])
  let xK : K := ⟨x, (le_sup_left : Ex ≤ K) (IntermediateField.mem_adjoin_simple_self ℚ_[ℓ] x)⟩
  let yK : K := ⟨y, (le_sup_right : Ey ≤ K) (IntermediateField.mem_adjoin_simple_self ℚ_[ℓ] y)⟩
  obtain ⟨Px, hPx⟩ := pb.exists_eq_aeval' xK
  obtain ⟨Py, hPy⟩ := pb.exists_eq_aeval' yK
  rw [hgen] at hPx hPy
  refine ⟨(γK : PadicAlgCl ℓ), Px, Py, ?_, ?_⟩
  · exact (Polynomial.aeval_algHom_apply K.val γK Px).trans
      (congrArg (K.val : K → PadicAlgCl ℓ) hPx.symm)
  · exact (Polynomial.aeval_algHom_apply K.val γK Py).trans
      (congrArg (K.val : K → PadicAlgCl ℓ) hPy.symm)

/-- Canonical Henselian ring homomorphism
$\overline{\mathbb{Q}}_\ell \to+* B_{\mathrm{dR}}^+(\mathcal{O}_{\mathbb{C}_\ell})$ splitting
Fontaine's $\theta_{\mathrm{dR}}$ on $\overline{\mathbb{Q}}_\ell$. -/
def padicAlgClToBDeRhamPlus (ℓ : ℕ) [Fact ℓ.Prime] :
    PadicAlgCl ℓ →+* BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ where
  toFun := liftAlgClFun ℓ
  map_zero' := by simpa using liftAlgClFun_aeval ℓ 0 0
  map_one' := by simpa using liftAlgClFun_aeval ℓ 0 1
  map_add' x y := by
    obtain ⟨γ, Px, Py, rfl, rfl⟩ := exists_common_aeval_algCl ℓ x y
    rw [← map_add, liftAlgClFun_aeval, liftAlgClFun_aeval, liftAlgClFun_aeval, Polynomial.map_add,
      Polynomial.eval_add]
  map_mul' x y := by
    obtain ⟨γ, Px, Py, rfl, rfl⟩ := exists_common_aeval_algCl ℓ x y
    rw [← map_mul, liftAlgClFun_aeval, liftAlgClFun_aeval, liftAlgClFun_aeval, Polynomial.map_mul,
      Polynomial.eval_mul]

/-- Canonical Henselian field embedding
$\overline{\mathbb{Q}}_\ell \to+* B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})$. -/
def padicAlgClToBDeRham (ℓ : ℕ) [Fact ℓ.Prime] :
    PadicAlgCl ℓ →+* BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ :=
  (algebraMap (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)).comp (padicAlgClToBDeRhamPlus ℓ)

/-- `padicAlgClToBDeRhamPlus ℓ` splits `fontaineThetaDeRhamField` over `algebraMap _ ℂ_[ℓ]`. -/
@[simp, grind =]
theorem fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus (ℓ : ℕ) [Fact ℓ.Prime]
    (x : PadicAlgCl ℓ) :
    IsPerfectoidField.fontaineThetaDeRhamField (p := ℓ) (K := ℂ_[ℓ])
        (padicAlgClToBDeRhamPlus ℓ x) =
      algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x :=
  (liftAlgClFun_spec ℓ x).2

/-- `padicAlgClToBDeRhamPlus ℓ` extends `padicToBDeRhamPlus ℓ` on `ℚ_[ℓ]`. -/
theorem padicAlgClToBDeRhamPlus_algebraMap (ℓ : ℕ) [Fact ℓ.Prime] (c : ℚ_[ℓ]) :
    padicAlgClToBDeRhamPlus ℓ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c) = padicToBDeRhamPlus ℓ c := by
  simpa [padicAlgClToBDeRhamPlus] using liftAlgClFun_aeval ℓ 0 (Polynomial.C c)

/-- `padicAlgClToBDeRham ℓ` extends `algebraMap ℚ_[ℓ] (BDeRham _ ℓ)` under any canonical action. -/
theorem padicAlgClToBDeRham_algebraMap (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ) (c : ℚ_[ℓ]) :
    padicAlgClToBDeRham ℓ (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) c) =
      algebraMap ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) c := by
  rw [eq_padicToBDeRham_of_canonical ℓ hcan c]
  change algebraMap _ _ (padicAlgClToBDeRhamPlus ℓ _) = algebraMap _ _ (padicToBDeRhamPlus ℓ c)
  rw [padicAlgClToBDeRhamPlus_algebraMap]

/-- $G_{\mathbb{Q}_\ell}$-equivariance of `padicAlgClToBDeRhamPlus ℓ`. -/
theorem bDeRhamPlusGaloisEquiv_padicAlgClToBDeRhamPlus (ℓ : ℕ) [Fact ℓ.Prime]
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
        (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
        (padicAlgClToBDeRhamPlus ℓ x) =
      padicAlgClToBDeRhamPlus ℓ (AlgEquiv.toRingEquiv g x) := by
  let e := FontaineTheory.DeRhamValuation.bDeRhamPlusGaloisEquiv ℓ
    (Field.absoluteGaloisGroup ℚ_[ℓ]) (powerBoundedSubring ℂ_[ℓ]) g
  apply liftAlgClFun_unique ℓ ((galEquiv g) x)
  · rw [minpoly.algEquiv_eq (galEquiv g) x]
    have hcomp : e.toRingHom.comp (padicToBDeRhamPlus ℓ) = padicToBDeRhamPlus ℓ :=
      RingHom.ext (bDeRhamPlusGaloisEquiv_padicToBDeRhamPlus ℓ g)
    change ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval
      (e.toRingHom (liftAlgClFun ℓ x)) = 0
    calc ((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval (e.toRingHom (liftAlgClFun ℓ x))
        = eval₂ (padicToBDeRhamPlus ℓ) (e.toRingHom (liftAlgClFun ℓ x)) (minpoly ℚ_[ℓ] x) := by
            rw [Polynomial.eval_map]
      _ = eval₂ (e.toRingHom.comp (padicToBDeRhamPlus ℓ)) (e.toRingHom (liftAlgClFun ℓ x))
            (minpoly ℚ_[ℓ] x) := by rw [hcomp]
      _ = e.toRingHom (eval₂ (padicToBDeRhamPlus ℓ) (liftAlgClFun ℓ x) (minpoly ℚ_[ℓ] x)) :=
            (Polynomial.hom_eval₂ (minpoly ℚ_[ℓ] x) (padicToBDeRhamPlus ℓ) e.toRingHom
              (liftAlgClFun ℓ x)).symm
      _ = e.toRingHom (((minpoly ℚ_[ℓ] x).map (padicToBDeRhamPlus ℓ)).eval (liftAlgClFun ℓ x)) := by
            rw [Polynomial.eval_map]
      _ = 0 := by rw [(liftAlgClFun_spec ℓ x).1, map_zero]
  · rw [fontaineThetaDeRhamField_bDeRhamPlusGaloisEquiv,
      fontaineThetaDeRhamField_padicAlgClToBDeRhamPlus, padicComplexGalEquiv_algebraMap]
    rfl

/-- $G_{\mathbb{Q}_\ell}$-equivariance of `padicAlgClToBDeRham ℓ` under any canonical action. -/
theorem smul_padicAlgClToBDeRham (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ)
    (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ) :
    g • padicAlgClToBDeRham ℓ x = padicAlgClToBDeRham ℓ (AlgEquiv.toRingEquiv g x) := by
  rw [eq_bDeRhamGaloisEquiv_of_canonical ℓ hcan g]
  change FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv ℓ _ (powerBoundedSubring ℂ_[ℓ]) g
      (algebraMap _ _ (padicAlgClToBDeRhamPlus ℓ x)) = _
  rw [FontaineTheory.DeRhamValuation.bDeRhamGaloisEquiv_algebraMap,
    bDeRhamPlusGaloisEquiv_padicAlgClToBDeRhamPlus]
  rfl

end HenselianSection

end PaperLib.HenselianPeriodUnits
