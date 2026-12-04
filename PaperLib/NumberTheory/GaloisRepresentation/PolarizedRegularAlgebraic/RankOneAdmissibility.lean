/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CaraianiLocalGlobal
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.HenselianPeriodUnits
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.UnramifiedGaloisDescent
public import Mathlib.FieldTheory.Normal.Closure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hilbert-90 Open-Kernel Period Units and Potentially Cyclotomic Local $v \mid \ell$ Admissibility

Strictly below `PaperLib.NumberTheory.Automorphic.PolarizedGalois`, building on
`HenselianPeriodUnits` and `CaraianiLocalGlobal`, this module establishes under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) Hilbert's Theorem 90 open-kernel period units in
$\mathbb{C}_\ell^\times$ and $B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$, Fontaine's
potential $B_{\mathrm{dR}}$-admissibility descent along open subgroups of $G_{\mathbb{Q}_\ell}$, and
both $B_{\mathrm{dR}}$-admissibility and the $\mathbb{C}_\ell$-Hodge–Tate basis equation for locally
potentially cyclotomic $L$-valued characters above $\ell$ (following J.-M. Fontaine (1982, 1994) and
S. Sen (1980)):

1. **Cyclotomic period unit & Hilbert's Theorem 90 open-kernel period units**:
   `exists_bDeRham_cyclotomic_period_unit`, `exists_hilbert90_algCl_unit`, and
   `exists_openKernel_padicComplex_and_bDeRham_units`.
2. **Local-to-global cyclotomic naturality & potential $B_{\mathrm{dR}}$-admissibility descent**:
   `localCyclotomicCharacter_localDecompToGlobal`, `cyclotomicCharacterPow_localDecompToGlobal`, and
   `isPeriodAdmissible_bDeRham_iff_openNormal`.
3. **Potentially cyclotomic rank-$1$ $L$-valued characters above $\ell$**:
   `rankOneGLHom`, `rankOneGLHom_apply`,
   `rankOneLChar_bDeRhamAdmissible_and_hodgeTateBasis_of_eventually_cyclotomic`, and
   `rankOneLChar_bDeRhamAdmissible_and_hodgeTateBasis`.

## Source correspondence (`RankOneAdmissibility.tex`, `\label{sec:pra-roa-overview}`)

- `\label{def:pra-roa-rank-one-hom}`: `rankOneGLHom`, `rankOneGLHom_apply`.
- `\label{thm:pra-roa-hilbert90-units}`: `exists_bDeRham_cyclotomic_period_unit`,
  `exists_hilbert90_algCl_unit`, `exists_openKernel_padicComplex_and_bDeRham_units`.
- `\label{thm:pra-roa-rank-one-admissibility}`: `localCyclotomicCharacter_localDecompToGlobal`,
  `cyclotomicCharacterPow_localDecompToGlobal`, `isPeriodAdmissible_bDeRham_iff_openNormal`,
  `rankOneLChar_bDeRhamAdmissible_and_hodgeTateBasis_of_eventually_cyclotomic`,
  `rankOneLChar_bDeRhamAdmissible_and_hodgeTateBasis`.
-/

public section

noncomputable section

open PaperLib.AutomorphicForm IntermediateField NumberField TauCeti TauCeti.Huber TauCeti.Perfectoid
open PaperLib.CaraianiLocalGlobal
open PaperLib.HenselianPeriodUnits
  (IsCanonicalBDeRhamAction padicAlgClToBDeRham smul_padicAlgClToBDeRham)
open scoped BigOperators PaperLib.FontaineTheory.UnramifiedGaloisDescent MatrixGroups TensorProduct

namespace PaperLib.RankOneAdmissibility

/-! ### 1. Cyclotomic Period Unit Re-export and Hilbert-90 Open-Kernel Period Units -/

section Hilbert90PeriodUnits

/-- **Fontaine's Cyclotomic Period Unit Theorem** (forwarded from `HenselianPeriodUnits`):
produces `t_plus` and `u_t ∈ (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ` scaling on all of
$G_{\mathbb{Q}_\ell}$ and for all $m \in \mathbb{Z}$ by
$g \cdot u_t^m = \varepsilon_\ell(g)^m u_t^m$. -/
theorem exists_bDeRham_cyclotomic_period_unit (ℓ : ℕ) [Fact ℓ.Prime]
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
              BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
  PaperLib.HenselianPeriodUnits.exists_bDeRham_cyclotomic_period_unit ℓ hcan

/-- **Hilbert's Theorem 90 for Open-Kernel Characters on $G_F \le G_{\mathbb{Q}_\ell}$**: if
$F / \mathbb{Q}_\ell$ is a finite subextension of $\overline{\mathbb{Q}}_\ell$ and
$\eta : F.\mathrm{fixingSubgroup} \to* F^\times$ vanishes on $F.\mathrm{fixingSubgroup} \sqcap
M_0.\mathrm{fixingSubgroup}$ for some finite extension $M_0 / \mathbb{Q}_\ell$, there exists a unit
$b \in (\overline{\mathbb{Q}}_\ell)^\times$ satisfying $g(b) = \eta(g) \cdot b$ for all
$g \in F.\mathrm{fixingSubgroup}$. -/
theorem exists_hilbert90_algCl_unit (ℓ : ℕ) [Fact ℓ.Prime]
    (F M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] F] [FiniteDimensional ℚ_[ℓ] M₀]
    (η : F.fixingSubgroup →* Fˣ)
    (hker : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (hg : g ∈ F.fixingSubgroup),
      g ∈ M₀.fixingSubgroup → η ⟨g, hg⟩ = 1) :
    ∃ b : (PadicAlgCl ℓ)ˣ,
      ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (hg : g ∈ F.fixingSubgroup),
        AlgEquiv.toRingEquiv g (b : PadicAlgCl ℓ) =
          ((η ⟨g, hg⟩ : F) : PadicAlgCl ℓ) * (b : PadicAlgCl ℓ) := by
  let K₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := F ⊔ M₀
  let M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
    IntermediateField.normalClosure ℚ_[ℓ] K₀ (PadicAlgCl ℓ)
  have hFM : F ≤ M := (le_sup_left : F ≤ K₀).trans (IntermediateField.le_normalClosure K₀)
  have hM0M : M₀ ≤ M := (le_sup_right : M₀ ≤ K₀).trans (IntermediateField.le_normalClosure K₀)
  let _ : Algebra F M := (IntermediateField.inclusion hFM).toAlgebra
  have _ : IsScalarTower ℚ_[ℓ] F M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower F M (PadicAlgCl ℓ) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FiniteDimensional F M := FiniteDimensional.right ℚ_[ℓ] F M
  have _ : Normal F M := Normal.tower_top_of_normal ℚ_[ℓ] F M
  let _ : Fintype (M ≃ₐ[F] M) := AlgEquiv.fintype F M
  let toGalF : F.fixingSubgroup →* (PadicAlgCl ℓ ≃ₐ[F] PadicAlgCl ℓ) :=
    { toFun g :=
        { (g.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
          commutes' := fun y ↦ (IntermediateField.mem_fixingSubgroup_iff F g.1).mp g.2 y.1 y.2 }
      map_one' := AlgEquiv.ext fun _ ↦ rfl
      map_mul' _ _ := AlgEquiv.ext fun _ ↦ rfl }
  let resM : F.fixingSubgroup →* (M ≃ₐ[F] M) :=
    (AlgEquiv.restrictNormalHom M).comp toGalF
  have hres_surj : Function.Surjective resM := fun τ ↦ by
    obtain ⟨σF, hσF⟩ := AlgEquiv.restrictNormalHom_surjective (PadicAlgCl ℓ) τ
    let σQ : Field.absoluteGaloisGroup ℚ_[ℓ] := σF.restrictScalars ℚ_[ℓ]
    have hfixF : σQ ∈ F.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff F σQ).mpr fun y hy ↦ σF.commutes ⟨y, hy⟩
    refine ⟨⟨σQ, hfixF⟩, ?_⟩
    have hto : toGalF ⟨σQ, hfixF⟩ = σF := AlgEquiv.ext fun _ ↦ rfl
    change AlgEquiv.restrictNormalHom M (toGalF ⟨σQ, hfixF⟩) = τ
    rw [hto, hσF]
  have hker_le : resM.ker ≤ η.ker := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg ⊢
    let gQ : Field.absoluteGaloisGroup ℚ_[ℓ] := g.1
    apply hker gQ g.2
    refine (IntermediateField.mem_fixingSubgroup_iff M₀ gQ).mpr fun y hy ↦ ?_
    have hyM : y ∈ M := hM0M hy
    have hcomm : ((resM g ⟨y, hyM⟩ : M) : PadicAlgCl ℓ) = AlgEquiv.toRingEquiv gQ y :=
      (toGalF g).restrictNormal_commutes M ⟨y, hyM⟩
    rw [hg, AlgEquiv.one_apply] at hcomm
    exact hcomm.symm
  let ηBar : (M ≃ₐ[F] M) →* Fˣ := QuotientGroup.lift resM.ker η hker_le
    |>.comp (QuotientGroup.quotientKerEquivOfSurjective resM hres_surj).symm.toMonoidHom
  have hηBar_res : ∀ g : F.fixingSubgroup, ηBar (resM g) = η g := fun g ↦ by
    have hmk : (QuotientGroup.quotientKerEquivOfSurjective resM hres_surj).symm (resM g) =
        QuotientGroup.mk g := by
      apply (QuotientGroup.quotientKerEquivOfSurjective resM hres_surj).injective
      rw [MulEquiv.apply_symm_apply]; rfl
    change QuotientGroup.lift resM.ker η hker_le
      ((QuotientGroup.quotientKerEquivOfSurjective resM hres_surj).symm (resM g)) = η g
    rw [hmk]; rfl
  have hlin : LinearIndependent M (fun (σ : M ≃ₐ[F] M) (x : M) ↦ σ x) :=
    (linearIndependent_monoidHom M M).comp
      (fun σ : M ≃ₐ[F] M ↦ σ.toRingHom.toMonoidHom)
      (fun σ₁ σ₂ h ↦ AlgEquiv.ext fun x ↦ DFunLike.congr_fun h x)
  have hne_fn : (∑ σ : (M ≃ₐ[F] M),
      (algebraMap F M ((ηBar σ : F)⁻¹)) • (fun x : M ↦ σ x)) ≠ 0 := by
    intro h0
    have hc := Fintype.linearIndependent_iff.mp hlin
      (fun σ ↦ algebraMap F M ((ηBar σ : F)⁻¹)) h0 1
    rw [map_one, Units.val_one, inv_one, map_one] at hc
    exact one_ne_zero hc
  have hex_α : ∃ α : M,
      (∑ σ : (M ≃ₐ[F] M), algebraMap F M ((ηBar σ : F)⁻¹) * σ α) ≠ 0 := by
    by_contra! hall
    exact hne_fn (funext fun α ↦ by
      rw [Finset.sum_apply]
      simpa only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] using hall α)
  obtain ⟨α, hα⟩ := hex_α
  let bM : M := ∑ σ : (M ≃ₐ[F] M), algebraMap F M ((ηBar σ : F)⁻¹) * σ α
  have hb_ne : (bM : PadicAlgCl ℓ) ≠ 0 :=
    (map_ne_zero_iff M.val M.val.injective).mpr hα
  refine ⟨Units.mk0 (bM : PadicAlgCl ℓ) hb_ne, fun g hg ↦ ?_⟩
  let τ : M ≃ₐ[F] M := resM ⟨g, hg⟩
  have hτ_bM : τ bM = algebraMap F M (ηBar τ : F) * bM := by
    dsimp only [bM]
    rw [map_sum, Finset.mul_sum]
    have hbij : ∑ σ : (M ≃ₐ[F] M), τ (algebraMap F M ((ηBar σ : F)⁻¹) * σ α) =
        ∑ σ' : (M ≃ₐ[F] M),
          τ (algebraMap F M ((ηBar (τ⁻¹ * σ') : F)⁻¹) * (τ⁻¹ * σ') α) :=
      Fintype.sum_bijective (fun σ ↦ τ * σ) (Group.mulLeft_bijective τ) _ _ fun σ ↦ by simp
    rw [hbij]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [map_mul, τ.commutes, show τ ((τ⁻¹ * σ') α) = σ' α by
      change (τ * (τ⁻¹ * σ')) α = σ' α; simp]
    rw [map_mul ηBar, map_inv ηBar, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv,
      mul_comm _ (ηBar τ : F), map_mul, mul_assoc]
  have hcomm_bM : AlgEquiv.toRingEquiv g (bM : PadicAlgCl ℓ) = ((τ bM : M) : PadicAlgCl ℓ) :=
    ((toGalF ⟨g, hg⟩).restrictNormal_commutes M bM).symm
  change AlgEquiv.toRingEquiv g (bM : PadicAlgCl ℓ) =
    ((η ⟨g, hg⟩ : F) : PadicAlgCl ℓ) * (bM : PadicAlgCl ℓ)
  exact hcomm_bM.trans (by rw [hτ_bM, hηBar_res ⟨g, hg⟩]; rfl)

/-- **Henselian & Hilbert-90 Open-Kernel Period Units**: lifts any open-kernel character
$\eta : F.\mathrm{fixingSubgroup} \to* F^\times$ simultaneously to units $c_\eta \in
\mathbb{C}_\ell^\times$ and $v_\eta \in B_{\mathrm{dR}}(\mathcal{O}_{\mathbb{C}_\ell})^\times$
transforming semilinearly by $\eta$ on $F.\mathrm{fixingSubgroup}$. -/
theorem exists_openKernel_padicComplex_and_bDeRham_units (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ)
    (padicGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hcoe : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      padicGal g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (AlgEquiv.toRingEquiv g x))
    (F M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] F] [FiniteDimensional ℚ_[ℓ] M₀]
    (η : F.fixingSubgroup →* Fˣ)
    (hker : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (hg : g ∈ F.fixingSubgroup),
      g ∈ M₀.fixingSubgroup → η ⟨g, hg⟩ = 1) :
    ∃ (c_η : ℂ_[ℓ]ˣ) (v_η : (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)ˣ),
      (∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (hg : g ∈ F.fixingSubgroup),
        padicGal g (c_η : ℂ_[ℓ]) =
          algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] ((η ⟨g, hg⟩ : F) : PadicAlgCl ℓ) * (c_η : ℂ_[ℓ])) ∧
      (∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (hg : g ∈ F.fixingSubgroup),
        g • (v_η : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) =
          padicAlgClToBDeRham ℓ ((η ⟨g, hg⟩ : F) : PadicAlgCl ℓ) *
            (v_η : BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)) := by
  obtain ⟨b, hb⟩ := exists_hilbert90_algCl_unit ℓ F M₀ η hker
  refine ⟨Units.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).toMonoidHom b,
    Units.map (padicAlgClToBDeRham ℓ).toMonoidHom b, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · change padicGal g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (b : PadicAlgCl ℓ)) = _
    rw [hcoe, hb g hg, map_mul]; rfl
  · change g • padicAlgClToBDeRham ℓ (b : PadicAlgCl ℓ) = _
    rw [smul_padicAlgClToBDeRham ℓ hcan, hb g hg, map_mul]; rfl

end Hilbert90PeriodUnits

/-! ### 2. Potential $B_{\mathrm{dR}}$-Admissibility and Rank-$1$ Local $v \mid \ell$ Theorems -/

section RankOneLocalAdmissibility

/-- Local-to-global cyclotomic character compatibility along
`CaraianiLocalGlobal.localDecompToGlobal`. -/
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
  let gE : PadicAlgCl ℓ ≃ₐ[E] PadicAlgCl ℓ :=
    { (g.1 : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]) with
      commutes' := localDecompSubgroup_fixes_embedding ℓ τ_ℓ g.2 }
  have hcomm : ext_τ (AlgEquiv.toRingEquiv (localDecompToGlobal ℓ τ_ℓ ext_τ g) ζ) =
      AlgEquiv.toRingEquiv g.1 (ext_τ ζ) :=
    ext_τ.restrictNormalHom_commutes gE ζ
  have hspecE := cyclotomicCharacter.spec ℓ
    (AlgEquiv.toRingEquiv (localDecompToGlobal ℓ τ_ℓ ext_τ g)) ζ hζ.pow_eq_one
  have hspecQ := cyclotomicCharacter.spec ℓ (AlgEquiv.toRingEquiv g.1) (ext_τ ζ) hζ_ℓ.pow_eq_one
  let eE := ((cyclotomicCharacter (AlgebraicClosure E) ℓ
    (AlgEquiv.toRingEquiv (localDecompToGlobal ℓ τ_ℓ ext_τ g)) : ℤ_[ℓ]).toZModPow r).val
  let eQ := ((cyclotomicCharacter (AlgebraicClosure ℚ_[ℓ]) ℓ
    (AlgEquiv.toRingEquiv g.1) : ℤ_[ℓ]).toZModPow r).val
  have hpow_eq : (ext_τ ζ) ^ eE = (ext_τ ζ) ^ eQ := by
    calc (ext_τ ζ) ^ eE = ext_τ (ζ ^ eE) := (map_pow ext_τ ζ eE).symm
      _ = ext_τ (AlgEquiv.toRingEquiv (localDecompToGlobal ℓ τ_ℓ ext_τ g) ζ) :=
            congrArg ext_τ hspecE.symm
      _ = AlgEquiv.toRingEquiv g.1 (ext_τ ζ) := hcomm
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

private lemma isPeriodAdmissible_iff_of_normal_faithful
    {H F B V : Type*} [Group H] [Field F] [Field B] [Algebra F B]
    [MulSemiringAction H B] [SMulCommClass H F B]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (N : Subgroup H) [N.Normal] [Finite (H ⧸ N)]
    [FaithfulSMul (H ⧸ N) (PadicHodge.periodFixedField N F B)]
    (ρ : Representation F H V) :
    PadicHodge.IsPeriodAdmissible B ρ ↔
      PadicHodge.IsPeriodAdmissible B (ρ.comp N.subtype) := by
  rw [PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap B ρ,
    PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap B (ρ.comp N.subtype)]
  refine ⟨fun ⟨_, hsurjH⟩ ↦ ⟨PadicHodge.injective_fontaineComparisonMap B (ρ.comp N.subtype), ?_⟩,
    fun ⟨_, hsurjN⟩ ↦ ⟨PadicHodge.injective_fontaineComparisonMap B ρ, ?_⟩⟩
  · intro z
    obtain ⟨t, rfl⟩ := hsurjH z
    rw [← LinearMap.mem_range]
    refine TensorProduct.inductionOn t
      (fun b d ↦ ⟨b ⊗ₜ[PadicHodge.periodFixedField N F B] ⟨d.1, fun n ↦ d.2 n.1⟩, rfl⟩)
      (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
  · classical
    cases nonempty_fintype (H ⧸ N)
    let L0 := PadicHodge.periodFixedField N F B
    obtain ⟨c, hc1, hc0⟩ :=
      FontaineTheory.UnramifiedGaloisDescent.exists_dedekind_trace_weights (G := H ⧸ N) L0
    have hd_mem : ∀ d : PadicHodge.fontaineDieudonne B (ρ.comp N.subtype),
        d.1 ∈ LinearMap.range (PadicHodge.fontaineComparisonMap B ρ) := by
      intro d
      let actQ : (H ⧸ N) → B ⊗[F] V → B ⊗[F] V := fun q w ↦
        if hw : ∀ n : N, PadicHodge.periodDiagLin B ρ n.1 w = w then
          Quotient.liftOn' q (fun h : H ↦ PadicHodge.periodDiagLin B ρ h w) fun h₁ h₂ hrel ↦ by
            have hn : h₁⁻¹ * h₂ ∈ N := QuotientGroup.leftRel_apply.mp hrel
            have hmul : h₂ = h₁ * (h₁⁻¹ * h₂) := by group
            conv_rhs => rw [hmul]
            rw [FontaineTheory.UnramifiedGaloisDescent.periodDiagLin_mul, LinearMap.comp_apply,
              hw ⟨h₁⁻¹ * h₂, hn⟩]
        else 0
      have hactQ_mk : ∀ (h : H) {w : B ⊗[F] V}
          (_hw : ∀ n : N, PadicHodge.periodDiagLin B ρ n.1 w = w),
          actQ (QuotientGroup.mk h) w = PadicHodge.periodDiagLin B ρ h w := fun h {w} _hw ↦ by
        dsimp only [actQ]; split_ifs; rfl
      have hyd_inv : ∀ (y : L0) (n : N),
          PadicHodge.periodDiagLin B ρ n.1 ((y : B) • d.1) = (y : B) • d.1 := fun y n ↦ by
        have hy_n : n.1 • (y : B) = (y : B) := y.2 n
        have hd_n : PadicHodge.periodDiagLin B ρ n.1 d.1 = d.1 := d.2 n
        rw [PadicHodge.periodDiagLin_smul, hy_n, hd_n]
      let trY : L0 → PadicHodge.fontaineDieudonne B ρ := fun y ↦
        ⟨∑ q : H ⧸ N, actQ q ((y : B) • d.1), fun h ↦ by
          rw [map_sum]
          have hstep : ∀ q : H ⧸ N,
              PadicHodge.periodDiagLin B ρ h (actQ q ((y : B) • d.1)) =
                actQ (QuotientGroup.mk h * q) ((y : B) • d.1) := fun q ↦
            QuotientGroup.induction_on q fun h' ↦ by
              rw [hactQ_mk h' (hyd_inv y), ← QuotientGroup.mk_mul, hactQ_mk (h * h') (hyd_inv y),
                FontaineTheory.UnramifiedGaloisDescent.periodDiagLin_mul, LinearMap.comp_apply]
          simp_rw [hstep]
          exact Fintype.sum_bijective (fun q : H ⧸ N ↦ QuotientGroup.mk h * q)
            (Group.mulLeft_bijective (QuotientGroup.mk h)) _ _ fun _ ↦ rfl⟩
      refine ⟨∑ y ∈ c.support, (c y : B) ⊗ₜ[PadicHodge.periodFixedField H F B] trY y, ?_⟩
      simp only [map_sum, PadicHodge.fontaineComparisonMap_tmul, trY]
      have hexp : ∀ y ∈ c.support,
          (c y : B) • ∑ q : H ⧸ N, actQ q ((y : B) • d.1) =
            ∑ q : H ⧸ N, (((c y * (q • y) : L0) : B)) • actQ q d.1 := fun y _ ↦ by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ QuotientGroup.induction_on q fun h ↦ ?_
        rw [hactQ_mk h (hyd_inv y), hactQ_mk h d.2, PadicHodge.periodDiagLin_smul, smul_smul]; rfl
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      rw [Finset.sum_eq_single (1 : H ⧸ N)]
      · have hsum1 : (∑ x ∈ c.support, ((c x * ((1 : H ⧸ N) • x) : L0) : B)) = 1 := by
          simp_rw [one_smul]; exact_mod_cast congrArg Subtype.val hc1
        rw [hsum1, one_smul]
        change actQ (QuotientGroup.mk 1) d.1 = d.1
        rw [hactQ_mk 1 d.2, FontaineTheory.UnramifiedGaloisDescent.periodDiagLin_one,
          LinearMap.id_apply]
      · intro q _ hq_ne
        have hsum0 : (∑ x ∈ c.support, ((c x * (q • x) : L0) : B)) = 0 := by
          exact_mod_cast congrArg Subtype.val (hc0 q hq_ne)
        rw [hsum0, zero_smul]
      · exact fun hm ↦ absurd (Finset.mem_univ (1 : H ⧸ N)) hm
    intro z
    obtain ⟨t, rfl⟩ := hsurjN z
    rw [← LinearMap.mem_range]
    refine TensorProduct.inductionOn t
      (fun b d ↦ by
        rw [PadicHodge.fontaineComparisonMap_tmul]; exact Submodule.smul_mem _ b (hd_mem d))
      (fun _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)

/-- **Fontaine Potential $B_{\mathrm{dR}}$-Admissibility Descent Along Open Subgroups**: for any
subgroup $H \le G_{\mathbb{Q}_\ell}$ and any finite normal extension $M / \mathbb{Q}_\ell$ inside
$\overline{\mathbb{Q}}_\ell$, the Henselian embedding `padicAlgClToBDeRham ℓ` ensures $H / (H \cap
G_M)$ acts faithfully on $(B_{\mathrm{dR}})^{H \cap G_M}$, so $\rho$ is $B_{\mathrm{dR}}$-admissible
on $H$ if and only if $\rho|_{H \cap G_M}$ is $B_{\mathrm{dR}}$-admissible. -/
theorem isPeriodAdmissible_bDeRham_iff_openNormal (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ)
    (H : Subgroup (Field.absoluteGaloisGroup ℚ_[ℓ]))
    (M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] M] [Normal ℚ_[ℓ] M]
    {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] H V) :
    let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
      IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    PadicHodge.IsPeriodAdmissible (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) ρ ↔
      PadicHodge.IsPeriodAdmissible (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
        (ρ.comp (M.fixingSubgroup.comap H.subtype).subtype) := by
  let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
    IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
  let B := BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ
  let N : Subgroup H := M.fixingSubgroup.comap H.subtype
  let ψ : H →* (M ≃ₐ[ℚ_[ℓ]] M) :=
    (AlgEquiv.restrictNormalHom M).comp H.subtype
  have hker_eq : N = ψ.ker := by
    ext h
    change h.1 ∈ M.fixingSubgroup ↔ ψ h = 1
    refine (IntermediateField.mem_fixingSubgroup_iff M h.1).trans
      ⟨fun hh ↦ AlgEquiv.ext fun y ↦ Subtype.ext ?_, fun hh y hy ↦ ?_⟩
    · exact ((h.1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ).restrictNormal_commutes M y).trans
        (hh y.1 y.2)
    · have hc := (h.1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ).restrictNormal_commutes M ⟨y, hy⟩
      change ((ψ h ⟨y, hy⟩ : M) : PadicAlgCl ℓ) = AlgEquiv.toRingEquiv h.1 y at hc
      rw [hh, AlgEquiv.one_apply] at hc
      exact hc.symm
  have _ : N.Normal := hker_eq ▸ ψ.normal_ker
  let _ : Fintype (M ≃ₐ[ℚ_[ℓ]] M) := AlgEquiv.fintype ℚ_[ℓ] M
  have _ : Finite (H ⧸ N) := by
    rw [hker_eq]
    exact Finite.of_equiv ψ.range (QuotientGroup.quotientKerEquivRange ψ).symm.toEquiv
  have _ : FaithfulSMul (H ⧸ N) (PadicHodge.periodFixedField N ℚ_[ℓ] B) :=
    ⟨fun {q₁ q₂} hq ↦ by
      rcases QuotientGroup.mk_surjective q₁ with ⟨h₁, rfl⟩
      rcases QuotientGroup.mk_surjective q₂ with ⟨h₂, rfl⟩
      refine QuotientGroup.eq.mpr ?_
      change h₁.1⁻¹ * h₂.1 ∈ M.fixingSubgroup
      refine (IntermediateField.mem_fixingSubgroup_iff M (h₁.1⁻¹ * h₂.1)).mpr fun y hy ↦ ?_
      let yB : PadicHodge.periodFixedField N ℚ_[ℓ] B :=
        ⟨padicAlgClToBDeRham ℓ y,
          (PadicHodge.mem_periodFixedField_iff N ℚ_[ℓ] B).mpr fun n ↦ by
            change n.1.1 • padicAlgClToBDeRham ℓ y = padicAlgClToBDeRham ℓ y
            exact (smul_padicAlgClToBDeRham ℓ hcan n.1.1 y).trans
              (congrArg (padicAlgClToBDeRham ℓ)
                ((IntermediateField.mem_fixingSubgroup_iff M n.1.1).mp n.2 y hy))⟩
      have hval := congrArg (Subtype.val : PadicHodge.periodFixedField N ℚ_[ℓ] B → B) (hq yB)
      change h₁.1 • padicAlgClToBDeRham ℓ y = h₂.1 • padicAlgClToBDeRham ℓ y at hval
      rw [smul_padicAlgClToBDeRham ℓ hcan, smul_padicAlgClToBDeRham ℓ hcan] at hval
      have h12 : AlgEquiv.toRingEquiv h₁.1 y = AlgEquiv.toRingEquiv h₂.1 y :=
        (padicAlgClToBDeRham ℓ).injective hval
      let g1 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := h₁.1
      let g2 : PadicAlgCl ℓ ≃ₐ[ℚ_[ℓ]] PadicAlgCl ℓ := h₂.1
      have h12' : g1 y = g2 y := h12
      change (g1⁻¹ * g2) y = y
      rw [AlgEquiv.mul_apply, ← h12']
      exact g1.symm_apply_apply y⟩
  exact isPeriodAdmissible_iff_of_normal_faithful N ρ

/-- Canonical embedding of a multiplicative character $\chi_L : G \to* L^\times$ as a $1 \times 1$
matrix representation $G \to* \mathrm{GL}_1(L)$. -/
@[expose] def rankOneGLHom {G L : Type*} [Group G] [CommRing L]
    (χ_L : G →* Lˣ) : G →* GL (Fin 1) L where
  toFun g := diagonalGL (fun _ : Fin 1 ↦ χ_L g)
  map_one' := by
    apply Units.ext; ext i j; fin_cases i; fin_cases j; simp [coe_diagonalGL]
  map_mul' g₁ g₂ := by
    apply Units.ext; ext i j; fin_cases i; fin_cases j; simp [coe_diagonalGL]

/-- Matrix entries of `rankOneGLHom χ_L`. -/
@[simp, grind =]
theorem rankOneGLHom_apply {G L : Type*} [Group G] [CommRing L]
    (χ_L : G →* Lˣ) (g : G) (i j : Fin 1) :
    (rankOneGLHom χ_L g : Matrix (Fin 1) (Fin 1) L) i j = (χ_L g : L) := by
  fin_cases i; fin_cases j; simp [rankOneGLHom, coe_diagonalGL]

private lemma isPeriodAdmissible_of_scalar_unit
    {F H B V : Type*} [Field F] [Group H] [Field B] [Algebra F B]
    [MulSemiringAction H B] [SMulCommClass H F B]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F H V) (c : H → F) (u : Bˣ)
    (hρ : ∀ (h : H) (v : V), ρ h v = c h • v)
    (hu : ∀ h : H, h • ((u⁻¹ : Bˣ) : B) * algebraMap F B (c h) = ((u⁻¹ : Bˣ) : B)) :
    PadicHodge.IsPeriodAdmissible B ρ := by
  rw [PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap]
  refine ⟨PadicHodge.injective_fontaineComparisonMap B ρ, ?_⟩
  let dVec : V → PadicHodge.fontaineDieudonne B ρ := fun v ↦
    ⟨((u⁻¹ : Bˣ) : B) ⊗ₜ[F] v, fun h ↦ by
      rw [PadicHodge.periodDiagLin_tmul, hρ h v, ← TensorProduct.smul_tmul,
        Algebra.smul_def, mul_comm (algebraMap F B (c h)), hu h]⟩
  intro z
  rw [← LinearMap.mem_range]
  refine TensorProduct.inductionOn z
    (fun b v ↦ ⟨(b * (u : B)) ⊗ₜ[PadicHodge.periodFixedField H F B] dVec v, by
      rw [PadicHodge.fontaineComparisonMap_tmul]
      dsimp only [dVec]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, Units.mul_inv, mul_one]⟩)
    (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)

/-- **Potentially Cyclotomic Rank-$1$ $L$-Character Local $v \mid \ell$ Theorem**: if an $L$-valued
character $\chi_L : \mathrm{Gal}(\overline{E}/E) \to* L^\times$ (`[FiniteDimensional ℚ_[ℓ] L]`)
agrees with `cyclotomicCharacterPow ℓ ℚ_[ℓ] L m` on an open subgroup `M₀.fixingSubgroup ∩
D_{τ_ℓ}` (`[FiniteDimensional ℚ_[ℓ] M₀]`), then `localDecompQellRep` of `rankOneGLHom χ_L` is
Fontaine $B_{\mathrm{dR}}$-admissible and admits an explicit $\mathbb{C}_\ell$-Hodge–Tate basis of
weight $m$ on $G_{L \cdot E_w}$. -/
theorem rankOneLChar_bDeRhamAdmissible_and_hodgeTateBasis_of_eventually_cyclotomic
    {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ)
    (padicGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hcoe : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      padicGal g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (AlgEquiv.toRingEquiv g x))
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] M₀]
    (χ_L : Field.absoluteGaloisGroup E →* Lˣ) (m : ℤ)
    (hevent : ∀ g ∈ M₀.fixingSubgroup, ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
      χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) =
        TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m g) :
    let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
      IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    let ρ : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ) :=
      (Matrix.GeneralLinearGroup.map L.val.toRingHom).comp (rankOneGLHom χ_L)
    PadicHodge.IsPeriodAdmissible (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (localDecompQellRep ℓ τ_ℓ ext_τ L (rankOneGLHom χ_L)) ∧
    ∃ P : GL (Fin 1) ℂ_[ℓ],
      ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
        (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
        ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
          Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
              (ρ (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)) *
            Matrix.GeneralLinearGroup.map (padicGal g).toRingHom P =
          P * diagonalGL (fun _ : Fin 1 ↦
            Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g)) := by
  intro _ ρ
  let B := BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ
  let E_loc : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
    IntermediateField.adjoin ℚ_[ℓ] (Set.range fun i ↦ τ_ℓ (Module.finBasis ℚ E i))
  let F_loc : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := L ⊔ E_loc
  let K₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := F_loc ⊔ M₀
  let M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
    IntermediateField.normalClosure ℚ_[ℓ] K₀ (PadicAlgCl ℓ)
  have hM0M : M₀ ≤ M := (le_sup_right : M₀ ≤ K₀).trans (IntermediateField.le_normalClosure K₀)
  have hLF : L ≤ F_loc := le_sup_left
  have hEF : E_loc ≤ F_loc := le_sup_right
  obtain ⟨_, u_t, _, _, _, hut_act⟩ := exists_bDeRham_cyclotomic_period_unit ℓ hcan
  refine ⟨?_, ?_⟩
  · refine (isPeriodAdmissible_bDeRham_iff_openNormal ℓ hcan (localDecompSubgroup ℓ τ_ℓ) M
      (localDecompQellRep ℓ τ_ℓ ext_τ L (rankOneGLHom χ_L))).mpr ?_
    let N : Subgroup (localDecompSubgroup ℓ τ_ℓ) :=
      M.fixingSubgroup.comap (localDecompSubgroup ℓ τ_ℓ).subtype
    let ρN := (localDecompQellRep ℓ τ_ℓ ext_τ L (rankOneGLHom χ_L)).comp N.subtype
    refine isPeriodAdmissible_of_scalar_unit (B := B) ρN
      (fun n : N ↦ (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m n.1.1 : ℚ_[ℓ]))
      (u_t ^ m) (fun n v ↦ ?_) (fun n ↦ ?_)
    · have hnM0 : n.1.1 ∈ M₀.fixingSubgroup :=
        (IntermediateField.mem_fixingSubgroup_iff M₀ n.1.1).mpr fun y hy ↦
          (IntermediateField.mem_fixingSubgroup_iff M n.1.1).mp n.2 y (hM0M hy)
      have hχ := hevent n.1.1 hnM0 n.1.2
      have hcycL : (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m n.1.1 : L) =
          algebraMap ℚ_[ℓ] L
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m n.1.1 : ℚ_[ℓ]) := by
        rw [TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply]
        exact IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] L _
      funext j; rw [Subsingleton.elim j 0]
      change (Matrix.mulVec (rankOneGLHom χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ n.1)).val v) 0 = _
      simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, rankOneGLHom_apply, hχ, hcycL, Pi.smul_apply, Algebra.smul_def]
    · have hu_inv : ((u_t ^ m)⁻¹ : Bˣ) = u_t ^ (-m) := (zpow_neg u_t m).symm
      have hut_n : n • (((u_t ^ m)⁻¹ : Bˣ) : B) =
          algebraMap ℚ_[ℓ] B
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (-m) n.1.1 : ℚ_[ℓ]) *
            (((u_t ^ m)⁻¹ : Bˣ) : B) := by
        rw [hu_inv]; exact hut_act n.1.1 (-m)
      have hprod1 : (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (-m) n.1.1 : ℚ_[ℓ]) *
          (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m n.1.1 : ℚ_[ℓ]) = 1 := by
        rw [TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply,
          ← Units.val_mul, ← map_mul, ← zpow_add, neg_add_cancel, zpow_zero, map_one,
          Units.val_one]
      rw [hut_n]
      calc (algebraMap ℚ_[ℓ] B
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (-m) n.1.1 : ℚ_[ℓ]) *
              (((u_t ^ m)⁻¹ : Bˣ) : B)) *
            algebraMap ℚ_[ℓ] B (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m n.1.1 : ℚ_[ℓ])
          = (algebraMap ℚ_[ℓ] B
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] (-m) n.1.1 : ℚ_[ℓ]) *
              algebraMap ℚ_[ℓ] B
                (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m n.1.1 : ℚ_[ℓ])) *
              (((u_t ^ m)⁻¹ : Bˣ) : B) := by ring
        _ = (((u_t ^ m)⁻¹ : Bˣ) : B) := by rw [← map_mul, hprod1, map_one, one_mul]
  · let inclLF : Lˣ →* F_locˣ := Units.map (IntermediateField.inclusion hLF).toRingHom.toMonoidHom
    have hF_le_decomp : ∀ g : F_loc.fixingSubgroup, g.1 ∈ localDecompSubgroup ℓ τ_ℓ := fun g ↦
      (IntermediateField.mem_fixingSubgroup_iff E_loc g.1).mpr fun y hy ↦
        (IntermediateField.mem_fixingSubgroup_iff F_loc g.1).mp g.2 y (hEF hy)
    let η : F_loc.fixingSubgroup →* F_locˣ :=
      { toFun g := inclLF (χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g.1, hF_le_decomp g⟩) *
          (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m g.1)⁻¹)
        map_one' := by
          change inclLF (χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ 1) *
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m 1)⁻¹) = 1
          rw [map_one, map_one, map_one, inv_one, mul_one, map_one]
        map_mul' g₁ g₂ := by
          let g₁Q : Field.absoluteGaloisGroup ℚ_[ℓ] := g₁.1
          let g₂Q : Field.absoluteGaloisGroup ℚ_[ℓ] := g₂.1
          let g₁₂Q : Field.absoluteGaloisGroup ℚ_[ℓ] := g₁Q * g₂Q
          have hm : (⟨g₁₂Q, hF_le_decomp (g₁ * g₂)⟩ : localDecompSubgroup ℓ τ_ℓ) =
              ⟨g₁Q, hF_le_decomp g₁⟩ * ⟨g₂Q, hF_le_decomp g₂⟩ := rfl
          change inclLF (χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g₁₂Q, hF_le_decomp (g₁ * g₂)⟩) *
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m (g₁Q * g₂Q))⁻¹) =
            inclLF (χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g₁Q, hF_le_decomp g₁⟩) *
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m g₁Q)⁻¹) *
            inclLF (χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g₂Q, hF_le_decomp g₂⟩) *
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m g₂Q)⁻¹)
          rw [hm, map_mul (localDecompToGlobal ℓ τ_ℓ ext_τ), map_mul χ_L,
            map_mul (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m), mul_inv, ← map_mul inclLF]
          congr 1; exact (mul_mul_mul_comm _ _ _ _).symm }
    have hη_ker : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (hg : g ∈ F_loc.fixingSubgroup),
        g ∈ M₀.fixingSubgroup → η ⟨g, hg⟩ = 1 := fun g hg hgM0 ↦ by
      dsimp only [η]
      rw [MonoidHom.coe_mk, OneHom.coe_mk, hevent g hgM0 (hF_le_decomp ⟨g, hg⟩),
        mul_inv_cancel, map_one]
    obtain ⟨c_η, _, hc_act, _⟩ :=
      exists_openKernel_padicComplex_and_bDeRham_units ℓ hcan padicGal hcoe F_loc M₀ η hη_ker
    refine ⟨diagonalGL (fun _ : Fin 1 ↦ c_η⁻¹), fun g hgL hg ↦ ?_⟩
    have hgF : g ∈ F_loc.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff F_loc g).mpr fun y hy ↦ by
        let predField : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) :=
          { carrier := {z | AlgEquiv.toRingEquiv g z = z}
            add_mem' := fun {a b} ha hb ↦ by
              change AlgEquiv.toRingEquiv g (a + b) = a + b; rw [map_add, ha, hb]
            zero_mem' := map_zero _
            mul_mem' := fun {a b} ha hb ↦ by
              change AlgEquiv.toRingEquiv g (a * b) = a * b; rw [map_mul, ha, hb]
            one_mem' := map_one _
            inv_mem' := fun {a} ha ↦ by
              change AlgEquiv.toRingEquiv g a⁻¹ = a⁻¹; rw [map_inv₀, ha]
            algebraMap_mem' := fun c ↦
              (g : AlgebraicClosure ℚ_[ℓ] ≃ₐ[ℚ_[ℓ]] AlgebraicClosure ℚ_[ℓ]).commutes c }
        have hsup_le : F_loc ≤ predField := sup_le (fun z hz ↦ hgL z hz)
          (fun z hz ↦ (IntermediateField.mem_fixingSubgroup_iff E_loc g).mp hg z hz)
        exact hsup_le hy
    have hc_g := hc_act g hgF
    have hc_inv : padicGal g ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) =
        ((Units.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).toMonoidHom
          (Units.map F_loc.val.toRingHom.toMonoidHom (η ⟨g, hgF⟩)))⁻¹ : ℂ_[ℓ]ˣ) *
          ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) := by
      let uη : ℂ_[ℓ]ˣ := Units.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).toMonoidHom
        (Units.map F_loc.val.toRingHom.toMonoidHom (η ⟨g, hgF⟩))
      have h1 : padicGal g (c_η : ℂ_[ℓ]) * padicGal g ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hc_g] at h1
      change padicGal g ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) = ((uη⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) * _
      apply mul_left_cancel₀ (uη * c_η).ne_zero
      calc ((uη * c_η : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) * padicGal g ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ])
          = 1 := h1
        _ = ((uη * c_η : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) *
              (((uη⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) * ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ])) := by
            simp [Units.val_mul, mul_assoc, mul_left_comm (c_η : ℂ_[ℓ])]
    have hcyc_C : algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
        ((TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m g : L) : PadicAlgCl ℓ) =
        algebraMap ℚ_[ℓ] ℂ_[ℓ] (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ]) := by
      rw [TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply]
      let z0 : ℤ_[ℓ] := ((TauCeti.localCyclotomicCharacter ℓ ℚ_[ℓ] g ^ m : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
      change algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) z0) =
        algebraMap ℚ_[ℓ] ℂ_[ℓ] (algebraMap ℤ_[ℓ] ℚ_[ℓ] z0)
      rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ) z0,
        ← IsScalarTower.algebraMap_apply ℚ_[ℓ] (PadicAlgCl ℓ) ℂ_[ℓ]]
    have hη_val : algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] ((η ⟨g, hgF⟩ : F_loc) : PadicAlgCl ℓ) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
          ((χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) : L) : PadicAlgCl ℓ) *
          (algebraMap ℚ_[ℓ] ℂ_[ℓ]
            (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ]))⁻¹ := by
      have hvalF : ((η ⟨g, hgF⟩ : F_loc) : PadicAlgCl ℓ) =
          ((χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) : L) : PadicAlgCl ℓ) *
            (((TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m g : L) : PadicAlgCl ℓ))⁻¹ := by
        dsimp only [η]
        change (((χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) *
          (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m g)⁻¹ : Lˣ) : L) : PadicAlgCl ℓ) = _
        rw [Units.val_mul, Units.val_inv_eq_inv_val]
        exact map_mul L.val _ _ |>.trans (congrArg _ (map_inv₀ L.val _))
      rw [hvalF, map_mul, map_inv₀, hcyc_C]
    apply Units.ext; ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [Units.val_mul, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.GeneralLinearGroup.val_map_apply, Matrix.map_apply,
      coe_diagonalGL, Matrix.diagonal_apply_eq, ρ, MonoidHom.comp_apply, rankOneGLHom_apply]
    change algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
        ((χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) : L) : PadicAlgCl ℓ) *
        padicGal g ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) =
      ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) *
        algebraMap ℚ_[ℓ] ℂ_[ℓ] (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ])
    rw [hc_inv]
    set χC : ℂ_[ℓ] := algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]
      ((χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) : L) : PadicAlgCl ℓ)
    set cycC : ℂ_[ℓ] :=
      algebraMap ℚ_[ℓ] ℂ_[ℓ] (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g : ℚ_[ℓ])
    have hχC_ne : χC ≠ 0 :=
      (Units.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).toMonoidHom
        (Units.map L.val.toRingHom.toMonoidHom
          (χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)))).ne_zero
    have hu_inv : (((Units.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ]).toMonoidHom
        (Units.map F_loc.val.toRingHom.toMonoidHom (η ⟨g, hgF⟩)))⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) =
        (χC * cycC⁻¹)⁻¹ := by
      rw [Units.val_inv_eq_inv_val]
      exact congrArg Inv.inv hη_val
    rw [hu_inv, mul_inv_rev, inv_inv]
    calc χC * (cycC * χC⁻¹ * ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]))
        = (χC * χC⁻¹) * cycC * ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) := by ring
      _ = ((c_η⁻¹ : ℂ_[ℓ]ˣ) : ℂ_[ℓ]) * cycC := by rw [mul_inv_cancel₀ hχC_ne, one_mul, mul_comm]

/-- **Open-Kernel $\times$ Cyclotomic Factorization Form of Rank-$1$ $L$-Character Local
Compatibility**: if $\chi_L|_{G_{L \cdot E_w}} = \eta \cdot \varepsilon_\ell^m$ where $\eta$
vanishes on `M₀.fixingSubgroup` (`[FiniteDimensional ℚ_[ℓ] M₀]`), then $\chi_L$ satisfies both
Fontaine $B_{\mathrm{dR}}$-admissibility and the $\mathbb{C}_\ell$-Hodge–Tate basis equation. -/
theorem rankOneLChar_bDeRhamAdmissible_and_hodgeTateBasis
    {E : Type*} [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    [Algebra ℚ_[ℓ] (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [MulSemiringAction (Field.absoluteGaloisGroup ℚ_[ℓ])
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    [SMulCommClass (Field.absoluteGaloisGroup ℚ_[ℓ]) ℚ_[ℓ]
      (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)]
    (hcan : IsCanonicalBDeRhamAction ℓ)
    (padicGal : Field.absoluteGaloisGroup ℚ_[ℓ] → ℂ_[ℓ] ≃+* ℂ_[ℓ])
    (hcoe : ∀ (g : Field.absoluteGaloisGroup ℚ_[ℓ]) (x : PadicAlgCl ℓ),
      padicGal g (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] x) =
        algebraMap (PadicAlgCl ℓ) ℂ_[ℓ] (AlgEquiv.toRingEquiv g x))
    (τ_ℓ : E →+* PadicAlgCl ℓ)
    (ext_τ :
      let _ := τ_ℓ.toAlgebra
      AlgebraicClosure E →ₐ[E] PadicAlgCl ℓ)
    (L M₀ : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] L] [FiniteDimensional ℚ_[ℓ] M₀]
    (χ_L : Field.absoluteGaloisGroup E →* Lˣ) (m : ℤ)
    (η : Field.absoluteGaloisGroup ℚ_[ℓ] → Lˣ)
    (hη_ker : ∀ g ∈ M₀.fixingSubgroup, η g = 1)
    (hfact : ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
      (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
      ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
        χ_L (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩) =
          η g * TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] L m g) :
    let _ : Field (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ) :=
      IsFractionRing.toField (BDeRhamPlus (powerBoundedSubring ℂ_[ℓ]) ℓ)
    let ρ : Field.absoluteGaloisGroup E →* GL (Fin 1) (PadicAlgCl ℓ) :=
      (Matrix.GeneralLinearGroup.map L.val.toRingHom).comp (rankOneGLHom χ_L)
    PadicHodge.IsPeriodAdmissible (BDeRham (powerBoundedSubring ℂ_[ℓ]) ℓ)
      (localDecompQellRep ℓ τ_ℓ ext_τ L (rankOneGLHom χ_L)) ∧
    ∃ P : GL (Fin 1) ℂ_[ℓ],
      ∀ g : Field.absoluteGaloisGroup ℚ_[ℓ],
        (∀ y ∈ L, AlgEquiv.toRingEquiv g y = y) →
        ∀ hg : g ∈ localDecompSubgroup ℓ τ_ℓ,
          Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgCl ℓ) ℂ_[ℓ])
              (ρ (localDecompToGlobal ℓ τ_ℓ ext_τ ⟨g, hg⟩)) *
            Matrix.GeneralLinearGroup.map (padicGal g).toRingHom P =
          P * diagonalGL (fun _ : Fin 1 ↦
            Units.map (algebraMap ℚ_[ℓ] ℂ_[ℓ]).toMonoidHom
              (TauCeti.cyclotomicCharacterPow ℓ ℚ_[ℓ] ℚ_[ℓ] m g)) := by
  refine rankOneLChar_bDeRhamAdmissible_and_hodgeTateBasis_of_eventually_cyclotomic ℓ hcan
    padicGal hcoe τ_ℓ ext_τ L (L ⊔ M₀) χ_L m fun g hgLM0 hg ↦ ?_
  have hgL : ∀ y ∈ L, AlgEquiv.toRingEquiv g y = y := fun y hy ↦
    (IntermediateField.mem_fixingSubgroup_iff (L ⊔ M₀) g).mp hgLM0 y
      ((le_sup_left : L ≤ L ⊔ M₀) hy)
  have hgM0 : g ∈ M₀.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff M₀ g).mpr fun y hy ↦
      (IntermediateField.mem_fixingSubgroup_iff (L ⊔ M₀) g).mp hgLM0 y
        ((le_sup_right : M₀ ≤ L ⊔ M₀) hy)
  rw [hfact g hgL hg, hη_ker g hgM0, one_mul]

end RankOneLocalAdmissibility

end PaperLib.RankOneAdmissibility
