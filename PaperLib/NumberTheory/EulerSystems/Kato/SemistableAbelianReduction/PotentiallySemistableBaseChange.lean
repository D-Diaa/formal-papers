/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction.RaynaudSemistableCriterion
public import PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
public import PaperLib.NumberTheory.GaloisRepresentation.FontaineTheory.CrystallineAdmissible.UnramifiedGaloisDescent
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fontaine's $D_{\mathrm{pst}}$ Finite-Base-Change Invariance and Saito–Carayol Regimes

Canonical formalization of Fontaine's potentially semistable Dieudonné functor $D_{\mathrm{pst}}$
under finite base change, Galois descent for period admissibility, and the Saito–Carayol
local–global compatibility classification across all four reduction regimes of $2$-dimensional
Weil–Deligne representations, integrated directly with `UnconditionalFontaineSaito`,
`UnramifiedGaloisDescent`, and `WeilDeligneRep`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Fontaine's $D_{\mathrm{pst}}$ Finite-Base-Change Invariance (`FontaineDpstBaseChange`)**:
   - Maximal finite-index fixed subfield $E_{\mathrm{fin}} = \bigcup_{H \le_{\mathrm{fi}} G} B^H$
     (`finiteIndexFixedField`) and $D_{\mathrm{pst}}(V) = \bigcup_{H \le_{\mathrm{fi}} G}
     (B \otimes_F V)^H$ (`fontaineDpst`), with persistence of admissibility to subgroups
     (`isPeriodAdmissible_subgroup_le`).
   - Canonical scalar-extension isomorphisms
     $B^{H_2} \otimes_{B^{H_1}} D_B(V|_{H_1}) \simeq_{B^{H_2}} D_B(V|_{H_2})$
     (`fontaineDieudonne_baseChange_equiv`) and
     $E_{\mathrm{fin}} \otimes_{B^H} D_B(V|_H) \simeq_{E_{\mathrm{fin}}} D_{\mathrm{pst}}(V)$
     (`fontaineDpst_baseChange_equiv`), yielding $\dim_{E_{\mathrm{fin}}} D_{\mathrm{pst}}(V) =
     \dim_{B^H} D_B(V|_H) = \dim_F V$ and exact invariant recovery $D_{\mathrm{pst}}(V)^H =
     D_B(V|_H)$.
   - Finite-order linear Weil–Deligne inertia action `dpstInertiaAction` on $D_B(V|_H)$ (trivial on
     $I \cap H$, hence of finite order dividing $[I : I \cap H]$), commuting with every
     $G$-equivariant period endomorphism ($\varphi$ and $N$).
   - Semilinear Galois descent (`isPeriodAdmissible_descent_of_finiteGalois`): if $V|_H$ is
     $B$-admissible for a normal finite-index subgroup $H \trianglelefteq G$ whose quotient $G / H$
     acts faithfully on $B^H$ (unramified descent), then $V$ is already $B$-admissible over $G$.
2. **Irreducibility, Character Conductors, Principal Series, and Dihedral Supercuspidals
   (`IrreduciblePrincipalSeriesSupercuspidal`)**:
   - Every finite-dimensional irreducible Weil–Deligne representation has vanishing monodromy
     ($N = 0$, `monodromy_eq_zero_of_isIrreducibleWDRep`); if ramified on $I$, it has trivial
     inertia invariants $V^I = 0$, local Euler polynomial $1$, and Artin conductor
     $a(V, F) = \dim V + \mathrm{sw}(V, F)$ (`inertiaFixed_eq_bot_of_isIrreducibleWDRep_ramified`).
   - Exact abelian character conductor $v_p(\mathrm{cond}\,\chi)$ (`charConductor`,
     `charConductor_eq_one_add_swan_of_not_le`) and principal series `principalSeriesWDRep` with
     exact conductor additivity $a(\chi_1 \oplus \chi_2) = c(\chi_1) + c(\chi_2)$, reducibility,
     and finite base change to good reduction.
   - Irreducibility criteria (`isIrreducibleWDRep_of_no_common_eigenvector`,
     `isIrreducibleWDRep_of_matrix_no_eigenvalue`, `isIrreducibleWDRep_dihedral_of_swap_diag`) and
     the explicit semidirect dihedral Weil group `DihedralWeilGroup d` ($\mathbb{Z} \ltimes
     \mathbb{Z}/d\mathbb{Z}$).
3. **Saito–Carayol Four-Regime Compatibility Classification (`SaitoCarayolFourRegimes`)**:
   - Exact predicates `IsGoodReductionWDRep`, `IsSteinbergWDRep`,
     `IsPotentiallyGoodPrincipalSeriesWDRep`, and `IsPotentiallyGoodSupercuspidalWDRep`, pairwise
     mutual exclusivity (`saito_carayol_four_regime_exclusivity`), and the unified characterization
     `saito_carayol_four_regime_characterization` integrated directly with
     `UnconditionalFontaineSaito.unconditional_fontaine_saito_all_slopes` and
     `UnconditionalFontaineSaito.unconditional_blochKato_comparison_all_slopes`.

## Main definitions

* `repRestrict`, `finiteIndexFixedField`, `fontaineDieudonneSubgroup`, `fontaineDpst`,
  `IsPotentiallyPeriodAdmissible`, `dpstInertiaAction`, `IsIrreducibleWDRep`, `charConductor`,
  `principalSeriesWDRep`, `DihedralWeilGroup`, `LocalReductionRegime`, `IsGoodReductionWDRep`,
  `IsSteinbergWDRep`, `IsPotentiallyGoodPrincipalSeriesWDRep`,
  `IsPotentiallyGoodSupercuspidalWDRep`.

## Main results

* `isPeriodAdmissible_subgroup_le`, `fontaineDieudonne_baseChange_equiv`,
  `fontaineDpst_baseChange_equiv`, `dpstInertiaAction_finiteOrder`,
  `isPeriodAdmissible_descent_of_finiteGalois`, `monodromy_eq_zero_of_isIrreducibleWDRep`,
  `inertiaFixed_eq_bot_of_isIrreducibleWDRep_ramified`, `charConductor_eq_one_add_swan_of_not_le`,
  `principalSeriesWDRep_properties`, `isIrreducibleWDRep_of_matrix_no_eigenvalue`,
  `isIrreducibleWDRep_dihedral_of_swap_diag`, `saito_carayol_four_regime_exclusivity`,
  `saito_carayol_four_regime_characterization`.

## References

* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*, Astérisque
  **223** (1994), 321–347.
* J.-M. Fontaine, *Représentations $p$-adiques semi-stables*, Astérisque **223** (1994), 113–184.
* H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de Hilbert*,
  Ann. Sci. ÉNS (4) **19** (1986), 409–468.
* T. Saito, *Modular forms and $p$-adic Hodge theory*, Invent. Math. **129** (1997), 607–620.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for $\mathrm{GL}(2)$*,
  Grundlehren der math. Wiss. **335**, Springer (2006).

## Tags

Fontaine Dpst, potentially semistable, finite base change, Galois descent, Saito-Carayol,
principal series, supercuspidal, dihedral Weil group, local Langlands
-/

public noncomputable section

open scoped TensorProduct
open Polynomial
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
open PaperLib.FontaineTheory.UnramifiedGaloisDescent
open NumberTheory.EulerSystems.HeckeFrobCharpol

namespace PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction

/-! ### 1. Fontaine's $D_{\mathrm{pst}}$ Finite-Base-Change Invariance and Galois Descent -/

section FontaineDpstBaseChange

/-- The top subgroup $\top \le G$ has finite index $1$. -/
theorem top_finiteIndex {G : Type*} [Group G] : (⊤ : Subgroup G).FiniteIndex := ⟨by simp⟩

/-- The intersection of two finite-index subgroups has finite index. -/
theorem subgroup_inf_finiteIndex {G : Type*} [Group G] (H₁ H₂ : Subgroup G)
    [H₁.FiniteIndex] [H₂.FiniteIndex] : (H₁ ⊓ H₂).FiniteIndex := by
  have _ : Finite (G ⧸ H₁) := Subgroup.finite_quotient_of_finiteIndex
  have _ : Finite (G ⧸ H₂) := Subgroup.finite_quotient_of_finiteIndex
  let φ : G ⧸ (H₁ ⊓ H₂) → (G ⧸ H₁) × (G ⧸ H₂) :=
    Quotient.lift (fun g : G ↦ (QuotientGroup.mk g, QuotientGroup.mk g)) fun g₁ g₂ hrel ↦ by
      change (QuotientGroup.leftRel (H₁ ⊓ H₂)) g₁ g₂ at hrel
      rw [QuotientGroup.leftRel_apply] at hrel
      exact Prod.ext (QuotientGroup.eq.mpr hrel.1) (QuotientGroup.eq.mpr hrel.2)
  have hφ : Function.Injective φ := fun x y hxy ↦ by
    induction x using QuotientGroup.induction_on with
    | H g₁ =>
      induction y using QuotientGroup.induction_on with
      | H g₂ =>
        have h1 : (QuotientGroup.mk g₁ : G ⧸ H₁) = QuotientGroup.mk g₂ := congrArg Prod.fst hxy
        have h2 : (QuotientGroup.mk g₁ : G ⧸ H₂) = QuotientGroup.mk g₂ := congrArg Prod.snd hxy
        exact QuotientGroup.eq.mpr ⟨QuotientGroup.eq.mp h1, QuotientGroup.eq.mp h2⟩
  have _ : Finite (G ⧸ (H₁ ⊓ H₂)) := Finite.of_injective φ hφ
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Restriction of an $F$-linear $G$-representation $\rho$ to a subgroup $H \le G$. -/
@[expose] def repRestrict {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (H : Subgroup G) : Representation F H V :=
  ρ.comp H.subtype

@[simp] theorem repRestrict_apply {G F V : Type*} [Group G] [Field F] [AddCommGroup V] [Module F V]
    (ρ : Representation F G V) (H : Subgroup G) (h : H) (v : V) :
    repRestrict ρ H h v = ρ h.1 v := rfl

/-- The maximal finite-index fixed subfield
$E_{\mathrm{fin}} = \bigcup_{H \le_{\mathrm{fi}} G} B^H \subseteq B$ (modeling $K_0^{\mathrm{unr}}$
inside $B_{\mathrm{st}}$). -/
@[expose] def finiteIndexFixedField (G F B : Type*) [Group G] [Field F] [Field B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] : IntermediateField F B where
  carrier := { b : B | ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ h ∈ H, h • b = b }
  add_mem' := by
    rintro x y ⟨H₁, hF₁, hx⟩ ⟨H₂, hF₂, hy⟩
    refine ⟨H₁ ⊓ H₂, subgroup_inf_finiteIndex H₁ H₂, fun h hh ↦ ?_⟩
    rw [smul_add, hx h hh.1, hy h hh.2]
  zero_mem' := ⟨⊤, top_finiteIndex, fun h _ ↦ smul_zero h⟩
  mul_mem' := by
    rintro x y ⟨H₁, hF₁, hx⟩ ⟨H₂, hF₂, hy⟩
    refine ⟨H₁ ⊓ H₂, subgroup_inf_finiteIndex H₁ H₂, fun h hh ↦ ?_⟩
    rw [smul_mul', hx h hh.1, hy h hh.2]
  one_mem' := ⟨⊤, top_finiteIndex, fun h _ ↦ smul_one h⟩
  inv_mem' := by
    rintro x ⟨H, hF, hx⟩
    refine ⟨H, hF, fun h hh ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp
    · apply mul_right_cancel₀ hx0
      calc (h • x⁻¹) * x = (h • x⁻¹) * (h • x) := by rw [hx h hh]
        _ = h • (x⁻¹ * x) := (smul_mul' h x⁻¹ x).symm
        _ = 1 := by rw [inv_mul_cancel₀ hx0, smul_one]
        _ = x⁻¹ * x := (inv_mul_cancel₀ hx0).symm
  algebraMap_mem' r := ⟨⊤, top_finiteIndex, fun h _ ↦ by
    rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]⟩

variable {G F : Type*} (B : Type*) [Group G] [Field F] [Field B] [Algebra F B]
  [MulSemiringAction G B] [SMulCommClass G F B]

theorem mem_finiteIndexFixedField_iff {b : B} :
    b ∈ finiteIndexFixedField G F B ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ h ∈ H, h • b = b := Iff.rfl

/-- Inclusion ring homomorphism $B^{H_1} \hookrightarrow B^{H_2}$ for $H_2 \le H_1 \le G$. -/
@[expose] def periodFixedInclusion {H₁ H₂ : Subgroup G} (hH : H₂ ≤ H₁) :
    PadicHodge.periodFixedField H₁ F B →+* PadicHodge.periodFixedField H₂ F B where
  toFun c := ⟨c.1, fun h ↦ c.2 ⟨h.1, hH h.2⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Inclusion ring homomorphism $B^H \hookrightarrow E_{\mathrm{fin}}$ for finite-index
$H \le G$. -/
@[expose] def periodFixedToFinInclusion (H : Subgroup G) [H.FiniteIndex] :
    PadicHodge.periodFixedField H F B →+* finiteIndexFixedField G F B where
  toFun c := ⟨c.1, ⟨H, inferInstance, fun h hh ↦ c.2 ⟨h, hh⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Fontaine's subgroup Dieudonné module $D_B(V|_H) = (B \otimes_F V)^H$ as a $B^H$-subspace of
$B \otimes_F V$. -/
@[expose] def fontaineDieudonneSubgroup (ρ : Representation F G V) (H : Subgroup G) :
    Submodule (PadicHodge.periodFixedField H F B) (B ⊗[F] V) :=
  PadicHodge.fontaineDieudonne (G := H) B (repRestrict ρ H)

theorem mem_fontaineDieudonneSubgroup_iff {ρ : Representation F G V} {H : Subgroup G}
    {z : B ⊗[F] V} :
    z ∈ fontaineDieudonneSubgroup B ρ H ↔
      ∀ h ∈ H, PadicHodge.periodDiagLin B ρ h z = z := by
  change (∀ h : H, PadicHodge.periodDiagLin (G := H) B (repRestrict ρ H) h z = z) ↔ _
  have hdiag : ∀ (h : H) (w : B ⊗[F] V),
      PadicHodge.periodDiagLin (G := H) B (repRestrict ρ H) h w =
        PadicHodge.periodDiagLin B ρ h.1 w := fun h w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul b v => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  simp_rw [hdiag]
  exact ⟨fun H' h hh ↦ H' ⟨h, hh⟩, fun H' ⟨h, hh⟩ ↦ H' h hh⟩

/-- **Fontaine's $D_{\mathrm{pst}}$ Module**:
$D_{\mathrm{pst}}(V) = \bigcup_{H \le_{\mathrm{fi}} G} (B \otimes_F V)^H$ as an
$E_{\mathrm{fin}}$-subspace of $B \otimes_F V$. -/
@[expose] def fontaineDpst (ρ : Representation F G V) :
    Submodule (finiteIndexFixedField G F B) (B ⊗[F] V) where
  carrier := { z : B ⊗[F] V |
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ h ∈ H, PadicHodge.periodDiagLin B ρ h z = z }
  zero_mem' := ⟨⊤, top_finiteIndex, fun h _ ↦ map_zero _⟩
  add_mem' := by
    rintro x y ⟨H₁, hF₁, hx⟩ ⟨H₂, hF₂, hy⟩
    refine ⟨H₁ ⊓ H₂, subgroup_inf_finiteIndex H₁ H₂, fun h hh ↦ ?_⟩
    rw [map_add, hx h hh.1, hy h hh.2]
  smul_mem' := by
    rintro c x ⟨H₂, hF₂, hx⟩
    obtain ⟨H₁, hF₁, hc⟩ := c.2
    refine ⟨H₁ ⊓ H₂, subgroup_inf_finiteIndex H₁ H₂, fun h hh ↦ ?_⟩
    change PadicHodge.periodDiagLin B ρ h ((c : B) • x) = (c : B) • x
    rw [PadicHodge.periodDiagLin_smul, hc h hh.1, hx h hh.2]

theorem mem_fontaineDpst_iff {ρ : Representation F G V} {z : B ⊗[F] V} :
    z ∈ fontaineDpst B ρ ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ h ∈ H, PadicHodge.periodDiagLin B ρ h z = z := Iff.rfl

/-- Potential $B$-admissibility: there exists a normal finite-index subgroup $H \trianglelefteq G$
(a finite Galois extension $L / K$) over which $V|_H$ is $B$-admissible. -/
@[expose] def IsPotentiallyPeriodAdmissible (ρ : Representation F G V) : Prop :=
  ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
    PadicHodge.IsPeriodAdmissible (G := H) B (repRestrict ρ H)

/-- **Persistence of $B$-Admissibility under Base Change**: if $H_2 \le H_1 \le G$ and $V|_{H_1}$
is $B$-admissible, then $V|_{H_2}$ is also $B$-admissible. -/
theorem isPeriodAdmissible_subgroup_le {ρ : Representation F G V} {H₁ H₂ : Subgroup G}
    (hH : H₂ ≤ H₁) (hadm : PadicHodge.IsPeriodAdmissible (G := H₁) B (repRestrict ρ H₁)) :
    PadicHodge.IsPeriodAdmissible (G := H₂) B (repRestrict ρ H₂) := by
  have _ : FiniteDimensional F V := hadm.1
  rw [PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap] at hadm ⊢
  refine ⟨PadicHodge.injective_fontaineComparisonMap (G := H₂) B (repRestrict ρ H₂), ?_⟩
  intro w
  obtain ⟨t, ht⟩ := hadm.2 w
  let E₁ := PadicHodge.periodFixedField H₁ F B
  let E₂ := PadicHodge.periodFixedField H₂ F B
  have hsub : ∀ d : fontaineDieudonneSubgroup B ρ H₁,
      d.1 ∈ fontaineDieudonneSubgroup B ρ H₂ := fun d ↦
    (mem_fontaineDieudonneSubgroup_iff B).mpr fun h hh ↦
      (mem_fontaineDieudonneSubgroup_iff B).mp d.2 h (hH hh)
  have hlift : ∀ x : B ⊗[PadicHodge.periodFixedField H₁ F B]
        PadicHodge.fontaineDieudonne (G := H₁) B (repRestrict ρ H₁),
      ∃ y : B ⊗[PadicHodge.periodFixedField H₂ F B]
        PadicHodge.fontaineDieudonne (G := H₂) B (repRestrict ρ H₂),
        PadicHodge.fontaineComparisonMap (G := H₂) B (repRestrict ρ H₂) y =
          PadicHodge.fontaineComparisonMap (G := H₁) B (repRestrict ρ H₁) x := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul b d => exact ⟨b ⊗ₜ[PadicHodge.periodFixedField H₂ F B] ⟨d.1, hsub d⟩, rfl⟩
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨y₁, hy₁⟩ := hx₁; obtain ⟨y₂, hy₂⟩ := hx₂
      exact ⟨y₁ + y₂, by rw [map_add, map_add, hy₁, hy₂]⟩
  obtain ⟨y, hy⟩ := hlift t
  exact ⟨y, hy.trans ht⟩

/-- Helper: a `B^H`-linearly independent family in `D_B(V|_H)` remains `B`-linearly independent
in `B ⊗_F V` (immediate from Artin–Fontaine comparison injectivity). -/
private theorem linearIndependent_B_of_fontaineDieudonneSubgroup
    {ρ : Representation F G V} {H : Subgroup G} {ι : Type*} [Finite ι]
    (w : ι → fontaineDieudonneSubgroup B ρ H)
    (hw : LinearIndependent (PadicHodge.periodFixedField H F B) w) :
    LinearIndependent B (fun i : ι ↦ (w i : B ⊗[F] V)) := by
  classical
  cases nonempty_fintype ι
  let E := PadicHodge.periodFixedField H F B
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hmap : PadicHodge.fontaineComparisonMap (G := H) B (repRestrict ρ H)
      (∑ i : ι, c i ⊗ₜ[PadicHodge.periodFixedField H F B] w i) = 0 := by
    rw [map_sum]
    exact hc
  have hzero : (∑ i : ι, c i ⊗ₜ[PadicHodge.periodFixedField H F B] w i) = 0 :=
    PadicHodge.injective_fontaineComparisonMap (G := H) B (repRestrict ρ H)
      (hmap.trans (map_zero _).symm)
  let W : Submodule E (fontaineDieudonneSubgroup B ρ H) := Submodule.span E (Set.range w)
  let bW : Module.Basis ι E W := Module.Basis.span hw
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
  let projW : fontaineDieudonneSubgroup B ρ H →ₗ[E] W :=
    Submodule.projectionOnto W W' hcompl
  let f : fontaineDieudonneSubgroup B ρ H →ₗ[E] E := (bW.coord j).comp projW
  have hfw : ∀ i : ι, f (w i) = if i = j then 1 else 0 := fun i ↦ by
    have hmem : w i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hproj : projW (w i) = ⟨w i, hmem⟩ :=
      Submodule.projectionOnto_apply_left hcompl ⟨w i, hmem⟩
    change bW.coord j (projW (w i)) = _
    rw [hproj, show (⟨w i, hmem⟩ : W) = bW i from (Module.Basis.span_apply hw i).symm,
      Module.Basis.coord_apply, bW.repr_self, Finsupp.single_apply, eq_comm]
  let Fmap : (B ⊗[E] fontaineDieudonneSubgroup B ρ H) →ₗ[E] B :=
    (TensorProduct.rid E B).toLinearMap.comp (LinearMap.lTensor B f)
  have h0 : Fmap (∑ i : ι, c i ⊗ₜ[E] w i) = 0 := by rw [hzero, map_zero]
  rw [map_sum] at h0
  have hterm : ∀ i : ι, Fmap (c i ⊗ₜ[E] w i) = if i = j then c i else 0 := fun i ↦ by
    change (f (w i) : E) • c i = _
    rw [hfw i]; split_ifs <;> simp
  simp_rw [hterm] at h0
  simpa using h0

/-- **Finite Base Change Isomorphism between Subgroup Dieudonné Modules**:
if $H_2 \le H_1 \le G$ and $V|_{H_1}$ is $B$-admissible, then scalar extension induces a canonical
$B^{H_2}$-linear isomorphism
$$B^{H_2} \otimes_{B^{H_1}} D_B(V|_{H_1}) \xrightarrow{\;\sim\;} D_B(V|_{H_2}).$$ -/
theorem fontaineDieudonne_baseChange_equiv [FiniteDimensional F V]
    {ρ : Representation F G V} {H₁ H₂ : Subgroup G} (hH : H₂ ≤ H₁)
    (hadm : PadicHodge.IsPeriodAdmissible (G := H₁) B (repRestrict ρ H₁)) :
    let E₁ := PadicHodge.periodFixedField H₁ F B
    let E₂ := PadicHodge.periodFixedField H₂ F B
    let _ : Algebra E₁ E₂ := (periodFixedInclusion B hH).toAlgebra
    ∃ e : E₂ ⊗[E₁] fontaineDieudonneSubgroup B ρ H₁ ≃ₗ[E₂] fontaineDieudonneSubgroup B ρ H₂,
      ∀ (c : E₂) (d : fontaineDieudonneSubgroup B ρ H₁),
        (e (c ⊗ₜ[E₁] d) : B ⊗[F] V) = (c : B) • d.1 := by
  intro E₁ E₂ _
  let _ : Module E₁ (fontaineDieudonneSubgroup B ρ H₂) :=
    Module.compHom (fontaineDieudonneSubgroup B ρ H₂) (periodFixedInclusion B hH)
  let _ : IsScalarTower E₁ E₂ (fontaineDieudonneSubgroup B ρ H₂) :=
    ⟨fun r c d ↦ Subtype.ext (mul_smul (r : B) (c : B) d.1)⟩
  have hsub : ∀ d : fontaineDieudonneSubgroup B ρ H₁,
      d.1 ∈ fontaineDieudonneSubgroup B ρ H₂ := fun d ↦
    (mem_fontaineDieudonneSubgroup_iff B).mpr fun h hh ↦
      (mem_fontaineDieudonneSubgroup_iff B).mp d.2 h (hH hh)
  let ψ : E₂ ⊗[E₁] fontaineDieudonneSubgroup B ρ H₁ →ₗ[E₂] fontaineDieudonneSubgroup B ρ H₂ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦
          { toFun := fun d ↦ c • ⟨d.1, hsub d⟩
            map_add' := fun d₁ d₂ ↦ Subtype.ext (smul_add (c : B) d₁.1 d₂.1)
            map_smul' := fun r d ↦ Subtype.ext <| by
              change (c : B) • ((r : B) • d.1) = (r : B) • ((c : B) • d.1)
              rw [smul_smul, mul_comm, ← smul_smul] }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun d ↦
          Subtype.ext (add_smul (c₁ : B) (c₂ : B) d.1)
        map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun d ↦
          Subtype.ext (mul_smul (c₁ : B) (c₂ : B) d.1) }
  have hψ_tmul : ∀ (c : E₂) (d : fontaineDieudonneSubgroup B ρ H₁),
      (ψ (c ⊗ₜ[E₁] d) : B ⊗[F] V) = (c : B) • d.1 := fun _ _ ↦ rfl
  have _ : FiniteDimensional E₁ (fontaineDieudonneSubgroup B ρ H₁) :=
    PadicHodge.finiteDimensional_fontaineDieudonne (G := H₁) B (repRestrict ρ H₁)
  have _ : FiniteDimensional E₂ (fontaineDieudonneSubgroup B ρ H₂) :=
    PadicHodge.finiteDimensional_fontaineDieudonne (G := H₂) B (repRestrict ρ H₂)
  let b₁ := Module.finBasis E₁ (fontaineDieudonneSubgroup B ρ H₁)
  let bT := b₁.baseChange E₂
  have _ : FiniteDimensional E₂ (E₂ ⊗[E₁] fontaineDieudonneSubgroup B ρ H₁) :=
    Module.Finite.of_basis bT
  -- Injectivity of ψ via B-linear independence of b₁
  have hψ_inj : Function.Injective ψ := by
    have hliB := linearIndependent_B_of_fontaineDieudonneSubgroup B b₁ b₁.linearIndependent
    have hliE₂ : LinearIndependent E₂ (fun i ↦ ψ (bT i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcB : ∑ i, ((c i : E₂) : B) • (b₁ i : B ⊗[F] V) = 0 := by
        have h1 := congrArg Subtype.val hc
        rw [Submodule.coe_sum, Submodule.coe_zero] at h1
        have hsmul : ∀ i, c i • (b₁ i : B ⊗[F] V) = ((c i : E₂) : B) • (b₁ i : B ⊗[F] V) :=
          fun _ ↦ rfl
        simpa only [SetLike.val_smul, bT, Module.Basis.baseChange_apply,
          hψ_tmul, OneMemClass.coe_one, one_smul, hsmul] using h1
      intro i
      exact Subtype.ext (Fintype.linearIndependent_iff.mp hliB (fun j ↦ (c j : B)) hcB i)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [← bT.sum_repr x] at hx ⊢
    rw [map_sum] at hx
    have hcoeff : ∀ i, bT.repr x i = 0 :=
      Fintype.linearIndependent_iff.mp hliE₂ (fun i ↦ bT.repr x i)
        (by simpa only [map_smul] using hx)
    simp [hcoeff]
  -- Equal E₂-dimensions give bijectivity
  have hadm₂ := isPeriodAdmissible_subgroup_le B hH hadm
  have hdim : Module.finrank E₂ (E₂ ⊗[E₁] fontaineDieudonneSubgroup B ρ H₁) =
      Module.finrank E₂ (fontaineDieudonneSubgroup B ρ H₂) := by
    have hd1 : Module.finrank E₁ (fontaineDieudonneSubgroup B ρ H₁) = Module.finrank F V := hadm.2
    have hd2 : Module.finrank E₂ (fontaineDieudonneSubgroup B ρ H₂) = Module.finrank F V := hadm₂.2
    rw [Module.finrank_eq_card_basis bT, Fintype.card_fin, hd1, hd2]
  have hψ_bij : Function.Bijective ψ :=
    ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hψ_inj⟩
  exact ⟨LinearEquiv.ofBijective ψ hψ_bij, hψ_tmul⟩

/-- **Fontaine's $D_{\mathrm{pst}}$ Finite-Base-Change Invariance Theorem**:
if $H \le G$ has finite index and $V|_H$ is $B$-admissible (semistable/crystalline over $L$), then:
1. Canonical base-change isomorphism:
   $E_{\mathrm{fin}} \otimes_{B^H} D_B(V|_H) \xrightarrow{\;\sim\;} D_{\mathrm{pst}}(V)$;
2. Exact dimension invariance:
   $\dim_{E_{\mathrm{fin}}} D_{\mathrm{pst}}(V) = \dim_{B^H} D_B(V|_H) = \dim_F V$;
3. Exact invariant recovery: $D_{\mathrm{pst}}(V)^H = D_B(V|_H)$ inside $B \otimes_F V$. -/
theorem fontaineDpst_baseChange_equiv [FiniteDimensional F V]
    {ρ : Representation F G V} (H : Subgroup G) [H.FiniteIndex]
    (hadm : PadicHodge.IsPeriodAdmissible (G := H) B (repRestrict ρ H)) :
    let E_H := PadicHodge.periodFixedField H F B
    let E_fin := finiteIndexFixedField G F B
    let _ : Algebra E_H E_fin := (periodFixedToFinInclusion B H).toAlgebra
    (∃ e : E_fin ⊗[E_H] fontaineDieudonneSubgroup B ρ H ≃ₗ[E_fin] fontaineDpst B ρ,
        ∀ (c : E_fin) (d : fontaineDieudonneSubgroup B ρ H),
          (e (c ⊗ₜ[E_H] d) : B ⊗[F] V) = (c : B) • d.1) ∧
      Module.finrank E_fin (fontaineDpst B ρ) = Module.finrank F V ∧
      (∀ z : B ⊗[F] V, z ∈ fontaineDieudonneSubgroup B ρ H ↔
        z ∈ fontaineDpst B ρ ∧ ∀ h ∈ H, PadicHodge.periodDiagLin B ρ h z = z) := by
  intro E_H E_fin _
  let _ : Module E_H (fontaineDpst B ρ) :=
    Module.compHom (fontaineDpst B ρ) (periodFixedToFinInclusion B H)
  let _ : IsScalarTower E_H E_fin (fontaineDpst B ρ) :=
    ⟨fun r c d ↦ Subtype.ext (mul_smul (r : B) (c : B) d.1)⟩
  have hsub : ∀ d : fontaineDieudonneSubgroup B ρ H, d.1 ∈ fontaineDpst B ρ := fun d ↦
    ⟨H, inferInstance, (mem_fontaineDieudonneSubgroup_iff B).mp d.2⟩
  let ψ : E_fin ⊗[E_H] fontaineDieudonneSubgroup B ρ H →ₗ[E_fin] fontaineDpst B ρ :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦
          { toFun := fun d ↦ c • ⟨d.1, hsub d⟩
            map_add' := fun d₁ d₂ ↦ Subtype.ext (smul_add (c : B) d₁.1 d₂.1)
            map_smul' := fun r d ↦ Subtype.ext <| by
              change (c : B) • ((r : B) • d.1) = (r : B) • ((c : B) • d.1)
              rw [smul_smul, mul_comm, ← smul_smul] }
        map_add' := fun c₁ c₂ ↦ LinearMap.ext fun d ↦
          Subtype.ext (add_smul (c₁ : B) (c₂ : B) d.1)
        map_smul' := fun c₁ c₂ ↦ LinearMap.ext fun d ↦
          Subtype.ext (mul_smul (c₁ : B) (c₂ : B) d.1) }
  have hψ_tmul : ∀ (c : E_fin) (d : fontaineDieudonneSubgroup B ρ H),
      (ψ (c ⊗ₜ[E_H] d) : B ⊗[F] V) = (c : B) • d.1 := fun _ _ ↦ rfl
  have _ : FiniteDimensional E_H (fontaineDieudonneSubgroup B ρ H) :=
    PadicHodge.finiteDimensional_fontaineDieudonne (G := H) B (repRestrict ρ H)
  let bH := Module.finBasis E_H (fontaineDieudonneSubgroup B ρ H)
  let bT := bH.baseChange E_fin
  have _ : FiniteDimensional E_fin (E_fin ⊗[E_H] fontaineDieudonneSubgroup B ρ H) :=
    Module.Finite.of_basis bT
  -- Injectivity via Artin-Fontaine B-linear independence
  have hψ_inj : Function.Injective ψ := by
    have hliB := linearIndependent_B_of_fontaineDieudonneSubgroup B bH bH.linearIndependent
    have hliFin : LinearIndependent E_fin (fun i ↦ ψ (bT i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcB : ∑ i, ((c i : E_fin) : B) • (bH i : B ⊗[F] V) = 0 := by
        have h1 := congrArg Subtype.val hc
        rw [Submodule.coe_sum, Submodule.coe_zero] at h1
        have hsmul : ∀ i, c i • (bH i : B ⊗[F] V) = ((c i : E_fin) : B) • (bH i : B ⊗[F] V) :=
          fun _ ↦ rfl
        simpa only [SetLike.val_smul, bT, Module.Basis.baseChange_apply,
          hψ_tmul, OneMemClass.coe_one, one_smul, hsmul] using h1
      intro i
      exact Subtype.ext (Fintype.linearIndependent_iff.mp hliB (fun j ↦ (c j : B)) hcB i)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [← bT.sum_repr x] at hx ⊢
    rw [map_sum] at hx
    have hcoeff : ∀ i, bT.repr x i = 0 :=
      Fintype.linearIndependent_iff.mp hliFin (fun i ↦ bT.repr x i)
        (by simpa only [map_smul] using hx)
    simp [hcoeff]
  -- Surjectivity: every z ∈ D_pst(V) lies in D_B(V|_{H ∩ H'}) = B^{H ∩ H'} · D_B(V|_H)
  have hψ_surj : Function.Surjective ψ := fun ⟨z, ⟨H', hF', hz'⟩⟩ ↦ by
    let H₂ : Subgroup G := H ⊓ H'
    have _ : H₂.FiniteIndex := subgroup_inf_finiteIndex H H'
    let _ : Algebra E_H (PadicHodge.periodFixedField H₂ F B) :=
      (periodFixedInclusion B (inf_le_left : H₂ ≤ H)).toAlgebra
    obtain ⟨e₂, he₂⟩ := fontaineDieudonne_baseChange_equiv B (inf_le_left : H₂ ≤ H) hadm
    have hz₂ : z ∈ fontaineDieudonneSubgroup B ρ H₂ :=
      (mem_fontaineDieudonneSubgroup_iff B).mpr fun h hh ↦ hz' h hh.2
    obtain ⟨t, ht⟩ := e₂.surjective ⟨z, hz₂⟩
    have hlift : ∀ x : PadicHodge.periodFixedField H₂ F B ⊗[E_H] fontaineDieudonneSubgroup B ρ H,
        ∃ y : E_fin ⊗[E_H] fontaineDieudonneSubgroup B ρ H,
          (ψ y : B ⊗[F] V) = (e₂ x : B ⊗[F] V) := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul c d =>
        exact ⟨⟨c.1, ⟨H₂, inferInstance, fun h hh ↦ c.2 ⟨h, hh⟩⟩⟩ ⊗ₜ[E_H] d, by
          rw [hψ_tmul, he₂]⟩
      | add x₁ x₂ hx₁ hx₂ =>
        obtain ⟨y₁, hy₁⟩ := hx₁; obtain ⟨y₂, hy₂⟩ := hx₂
        exact ⟨y₁ + y₂, by rw [map_add, map_add, Submodule.coe_add, Submodule.coe_add, hy₁, hy₂]⟩
    obtain ⟨y, hy⟩ := hlift t
    exact ⟨y, Subtype.ext (hy.trans (congrArg Subtype.val ht))⟩
  let e : E_fin ⊗[E_H] fontaineDieudonneSubgroup B ρ H ≃ₗ[E_fin] fontaineDpst B ρ :=
    LinearEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  have hdim : Module.finrank E_fin (fontaineDpst B ρ) = Module.finrank F V := by
    have hdH : Module.finrank E_H (fontaineDieudonneSubgroup B ρ H) = Module.finrank F V := hadm.2
    rw [← e.finrank_eq, Module.finrank_eq_card_basis bT, Fintype.card_fin, hdH]
  have hrec : ∀ z : B ⊗[F] V, z ∈ fontaineDieudonneSubgroup B ρ H ↔
      z ∈ fontaineDpst B ρ ∧ ∀ h ∈ H, PadicHodge.periodDiagLin B ρ h z = z := fun z ↦ by
    rw [mem_fontaineDieudonneSubgroup_iff]
    exact ⟨fun hz ↦ ⟨⟨H, inferInstance, hz⟩, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
  exact ⟨⟨e, hψ_tmul⟩, hdim, hrec⟩

/-- For a normal subgroup $H \trianglelefteq G$, every $g \in G$ stabilizes $D_B(V|_H)$. -/
theorem periodDiagLin_mem_fontaineDieudonneSubgroup_of_normal
    {ρ : Representation F G V} {H : Subgroup G} [H.Normal] (g : G)
    {z : B ⊗[F] V} (hz : z ∈ fontaineDieudonneSubgroup B ρ H) :
    PadicHodge.periodDiagLin B ρ g z ∈ fontaineDieudonneSubgroup B ρ H := by
  rw [mem_fontaineDieudonneSubgroup_iff] at hz ⊢
  intro h hh
  have hconj : g⁻¹ * h * g ∈ H := by
    simpa only [inv_inv, mul_assoc] using Subgroup.Normal.conj_mem' ‹H.Normal› h hh g
  have hcomp : PadicHodge.periodDiagLin B ρ h (PadicHodge.periodDiagLin B ρ g z) =
      PadicHodge.periodDiagLin B ρ g (PadicHodge.periodDiagLin B ρ (g⁻¹ * h * g) z) := by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← periodDiagLin_mul, ← periodDiagLin_mul]
    congr 1; group
  rw [hcomp, hz _ hconj]

/-- **Finite-Order Weil–Deligne Inertia Action on $D_{\mathrm{st}}(V|_{G_L})$**:
when $H \trianglelefteq G$ is normal and a subgroup $I \le G$ fixes $B^H$ pointwise (as inertia
does on the maximal unramified subfield $L_0 = B_{\mathrm{st}}^{G_L}$), $I$ acts $B^H$-linearly on
$D_B(V|_H)$ via `dpstInertiaAction`, trivially on $I \cap H$. -/
@[expose] def dpstInertiaAction {ρ : Representation F G V} {H : Subgroup G} [H.Normal]
    (I : Subgroup G) (hI_fix : ∀ σ ∈ I, ∀ c ∈ PadicHodge.periodFixedField H F B, σ • c = c) :
    I →* (fontaineDieudonneSubgroup B ρ H ≃ₗ[PadicHodge.periodFixedField H F B]
      fontaineDieudonneSubgroup B ρ H) where
  toFun σ :=
    { toFun := fun d ↦
        ⟨PadicHodge.periodDiagLin B ρ σ.1 d.1,
          periodDiagLin_mem_fontaineDieudonneSubgroup_of_normal B σ.1 d.2⟩
      invFun := fun d ↦
        ⟨PadicHodge.periodDiagLin B ρ σ.1⁻¹ d.1,
          periodDiagLin_mem_fontaineDieudonneSubgroup_of_normal B σ.1⁻¹ d.2⟩
      left_inv := fun d ↦ Subtype.ext <| by
        change (PadicHodge.periodDiagLin B ρ σ.1⁻¹).comp (PadicHodge.periodDiagLin B ρ σ.1) d.1 =
          d.1
        rw [← periodDiagLin_mul, inv_mul_cancel, periodDiagLin_one, LinearMap.id_apply]
      right_inv := fun d ↦ Subtype.ext <| by
        change (PadicHodge.periodDiagLin B ρ σ.1).comp (PadicHodge.periodDiagLin B ρ σ.1⁻¹) d.1 =
          d.1
        rw [← periodDiagLin_mul, mul_inv_cancel, periodDiagLin_one, LinearMap.id_apply]
      map_add' := fun d₁ d₂ ↦ Subtype.ext (map_add _ d₁.1 d₂.1)
      map_smul' := fun c d ↦ Subtype.ext <| by
        change PadicHodge.periodDiagLin B ρ σ.1 ((c : B) • d.1) =
          (c : B) • PadicHodge.periodDiagLin B ρ σ.1 d.1
        rw [PadicHodge.periodDiagLin_smul, hI_fix σ.1 σ.2 c.1 c.2] }
  map_one' := LinearEquiv.ext fun d ↦ Subtype.ext <| by
    change PadicHodge.periodDiagLin B ρ 1 d.1 = d.1
    rw [periodDiagLin_one, LinearMap.id_apply]
  map_mul' σ₁ σ₂ := LinearEquiv.ext fun d ↦ Subtype.ext <| by
    change PadicHodge.periodDiagLin B ρ (σ₁.1 * σ₂.1) d.1 =
      PadicHodge.periodDiagLin B ρ σ₁.1 (PadicHodge.periodDiagLin B ρ σ₂.1 d.1)
    rw [periodDiagLin_mul, LinearMap.comp_apply]

/-- **Finite-Order & Period-Operator Commutation of `dpstInertiaAction`**:
1. Every $\sigma \in I \cap H$ acts trivially on $D_B(V|_H)$;
2. When $H$ has finite index in $G$, every $\sigma \in I$ has finite order dividing
   $[I : I \cap H]$ on $D_B(V|_H)$;
3. Every $G$-equivariant $F$-linear operator $T : B \to_F B$ (e.g., Frobenius $\varphi$ or
   monodromy $N$ on $B_{\mathrm{st}}$) preserves $D_B(V|_H)$ and commutes with
   `dpstInertiaAction`. -/
theorem dpstInertiaAction_finiteOrder {ρ : Representation F G V} {H : Subgroup G} [H.Normal]
    [H.FiniteIndex] (I : Subgroup G)
    (hI_fix : ∀ σ ∈ I, ∀ c ∈ PadicHodge.periodFixedField H F B, σ • c = c) :
    (∀ σ : I, σ.1 ∈ H → dpstInertiaAction B (ρ := ρ) I hI_fix σ = 1) ∧
      (∀ σ : I,
        (dpstInertiaAction B (ρ := ρ) I hI_fix σ) ^ (H.subgroupOf I).index = 1) ∧
      (∀ (T : B →ₗ[F] B), (∀ (g : G) (b : B), T (g • b) = g • T b) →
        ∀ (σ : I) (d : fontaineDieudonneSubgroup B ρ H),
          (TensorProduct.map T (LinearMap.id (R := F) (M := V))) d.1 ∈
              fontaineDieudonneSubgroup B ρ H ∧
          (TensorProduct.map T (LinearMap.id (R := F) (M := V)))
              ((dpstInertiaAction B (ρ := ρ) I hI_fix σ d :
                fontaineDieudonneSubgroup B ρ H) : B ⊗[F] V) =
            PadicHodge.periodDiagLin B ρ σ.1
              ((TensorProduct.map T (LinearMap.id (R := F) (M := V))) d.1)) := by
  have htriv : ∀ σ : I, σ.1 ∈ H → dpstInertiaAction B (ρ := ρ) I hI_fix σ = 1 := fun σ hσH ↦
    LinearEquiv.ext fun d ↦ Subtype.ext ((mem_fontaineDieudonneSubgroup_iff B).mp d.2 σ.1 hσH)
  have hfin : ∀ σ : I,
      (dpstInertiaAction B (ρ := ρ) I hI_fix σ) ^ (H.subgroupOf I).index = 1 := fun σ ↦ by
    have _ : (H.subgroupOf I).Normal := Subgroup.normal_subgroupOf
    have _ : (H.subgroupOf I).FiniteIndex := inferInstance
    have _ : Finite (I ⧸ (H.subgroupOf I)) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (I ⧸ (H.subgroupOf I)) := Fintype.ofFinite _
    have hcard : Fintype.card (I ⧸ (H.subgroupOf I)) = (H.subgroupOf I).index := by
      rw [Fintype.card_eq_nat_card]; rfl
    have hq : (QuotientGroup.mk σ : I ⧸ (H.subgroupOf I)) ^ (H.subgroupOf I).index = 1 := by
      rw [← hcard]; exact pow_card_eq_one
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
    rw [← map_pow]
    exact htriv (σ ^ (H.subgroupOf I).index) hq
  refine ⟨htriv, hfin, fun T hT σ d ↦ ?_⟩
  have hcomm : ∀ (g : G) (z : B ⊗[F] V),
      (TensorProduct.map T LinearMap.id) (PadicHodge.periodDiagLin B ρ g z) =
        PadicHodge.periodDiagLin B ρ g ((TensorProduct.map T LinearMap.id) z) := fun g z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      change (T (g • b)) ⊗ₜ[F] (ρ g v) = (g • T b) ⊗ₜ[F] (ρ g v)
      rw [hT g b]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  refine ⟨(mem_fontaineDieudonneSubgroup_iff B).mpr fun h hh ↦ ?_, hcomm σ.1 d.1⟩
  rw [← hcomm h d.1, (mem_fontaineDieudonneSubgroup_iff B).mp d.2 h hh]

/-- **Semilinear Galois Descent for $B$-Admissibility (Unramified Descent)**:
if $H \trianglelefteq G$ is a normal finite-index subgroup, $V|_H$ is $B$-admissible, and the
residual action of $G / H$ on $B^H$ is faithful (so $B^H / B^G$ is a finite Galois extension with
group $G / H$, as in an unramified extension $L / K$ for $B = B_{\mathrm{st}}$), then $V$ is
already $B$-admissible over $G$. -/
theorem isPeriodAdmissible_descent_of_finiteGalois [FiniteDimensional F V]
    {ρ : Representation F G V} {H : Subgroup G} [H.Normal] [H.FiniteIndex]
    (hadm : PadicHodge.IsPeriodAdmissible (G := H) B (repRestrict ρ H))
    (hfaith : ∀ g : G, (∀ c ∈ PadicHodge.periodFixedField H F B, g • c = c) → g ∈ H) :
    PadicHodge.IsPeriodAdmissible B ρ := by
  classical
  have _ : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let E_H := PadicHodge.periodFixedField H F B
  -- Residual action of Q = G ⧸ H on E_H
  have hEH_stab : ∀ (g : G) (c : E_H), g • (c : B) ∈ E_H := fun g c ⟨h, hh⟩ ↦ by
    have hconj : g⁻¹ * h * g ∈ H := by
      simpa only [inv_inv, mul_assoc] using Subgroup.Normal.conj_mem' ‹H.Normal› h hh g
    change h • (g • (c : B)) = g • (c : B)
    have h1 : h • (g • (c : B)) = g • ((g⁻¹ * h * g) • (c : B)) := by
      rw [← mul_smul, ← mul_smul]; congr 1; group
    have hfix : (g⁻¹ * h * g) • (c : B) = c := c.2 ⟨g⁻¹ * h * g, hconj⟩
    rw [h1, hfix]
  let smulQ : (G ⧸ H) → E_H → E_H := fun q c ↦
    Quotient.liftOn' q (fun g ↦ (⟨g • (c : B), hEH_stab g c⟩ : E_H)) fun g₁ g₂ hrel ↦ by
      rw [QuotientGroup.leftRel_apply] at hrel
      apply Subtype.ext
      change g₁ • (c : B) = g₂ • (c : B)
      have h1 : g₂ • (c : B) = g₁ • ((g₁⁻¹ * g₂) • (c : B)) := by
        rw [← mul_smul]; congr 1; group
      have hfix : (g₁⁻¹ * g₂) • (c : B) = c := c.2 ⟨g₁⁻¹ * g₂, hrel⟩
      rw [h1, hfix]
  let _ : MulSemiringAction (G ⧸ H) E_H :=
    { smul := smulQ
      one_smul := fun c ↦ Subtype.ext (one_smul G c.1)
      mul_smul := fun q₁ q₂ c ↦ by
        induction q₁ using QuotientGroup.induction_on with
        | H g₁ =>
          induction q₂ using QuotientGroup.induction_on with
          | H g₂ => exact Subtype.ext (mul_smul g₁ g₂ c.1)
      smul_zero := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H g => exact Subtype.ext (smul_zero g)
      smul_add := fun q c₁ c₂ ↦ by
        induction q using QuotientGroup.induction_on with
        | H g => exact Subtype.ext (smul_add g c₁.1 c₂.1)
      smul_one := fun q ↦ by
        induction q using QuotientGroup.induction_on with
        | H g => exact Subtype.ext (smul_one g)
      smul_mul := fun q c₁ c₂ ↦ by
        induction q using QuotientGroup.induction_on with
        | H g => exact Subtype.ext (smul_mul' g c₁.1 c₂.1) }
  have _ : FaithfulSMul (G ⧸ H) E_H :=
    ⟨fun {q₁ q₂} hq ↦ by
      induction q₁ using QuotientGroup.induction_on with
      | H g₁ =>
        induction q₂ using QuotientGroup.induction_on with
        | H g₂ =>
          apply QuotientGroup.eq.mpr
          apply hfaith (g₁⁻¹ * g₂)
          intro b hb
          have h1 := congrArg Subtype.val (hq ⟨b, hb⟩)
          change g₁ • b = g₂ • b at h1
          rw [mul_smul, ← h1, inv_smul_smul]⟩
  -- Apply Dedekind dual trace weights to descend D_B(V|_H) to D_B(V)
  obtain ⟨c, hc1, hc0⟩ := exists_dedekind_trace_weights (G := G ⧸ H) E_H
  -- Well-defined residual diagonal action of Q = G ⧸ H on D_B(V|_H)
  let actQ : (G ⧸ H) → fontaineDieudonneSubgroup B ρ H → B ⊗[F] V := fun q d ↦
    Quotient.liftOn' q (fun g ↦ PadicHodge.periodDiagLin B ρ g d.1) fun g₁ g₂ hrel ↦ by
      rw [QuotientGroup.leftRel_apply] at hrel
      have h1 : PadicHodge.periodDiagLin B ρ g₂ d.1 =
          PadicHodge.periodDiagLin B ρ g₁
            (PadicHodge.periodDiagLin B ρ (g₁⁻¹ * g₂) d.1) := by
        rw [← LinearMap.comp_apply, ← periodDiagLin_mul]; congr 1; group
      rw [h1, (mem_fontaineDieudonneSubgroup_iff B).mp d.2 (g₁⁻¹ * g₂) hrel]
  have hactQ_mk : ∀ (g : G) (d : fontaineDieudonneSubgroup B ρ H),
      actQ (QuotientGroup.mk g) d = PadicHodge.periodDiagLin B ρ g d.1 := fun _ _ ↦ rfl
  have hactQ_smul : ∀ (q : G ⧸ H) (y : E_H) (d : fontaineDieudonneSubgroup B ρ H),
      actQ q (y • d) = ((q • y : E_H) : B) • actQ q d := fun q y d ↦ by
    induction q using QuotientGroup.induction_on with
    | H g =>
      rw [hactQ_mk, hactQ_mk]
      exact PadicHodge.periodDiagLin_smul B ρ g y.1 d.1
  have htrace_mem : ∀ (d : fontaineDieudonneSubgroup B ρ H),
      (∑ q : G ⧸ H, actQ q d) ∈ PadicHodge.fontaineDieudonne B ρ := fun d g ↦ by
    rw [map_sum]
    have hstep : ∀ q : G ⧸ H,
        PadicHodge.periodDiagLin B ρ g (actQ q d) = actQ (QuotientGroup.mk g * q) d := fun q ↦ by
      induction q using QuotientGroup.induction_on with
      | H g' =>
        change PadicHodge.periodDiagLin B ρ g (PadicHodge.periodDiagLin B ρ g' d.1) =
          PadicHodge.periodDiagLin B ρ (g * g') d.1
        rw [periodDiagLin_mul, LinearMap.comp_apply]
    simp_rw [hstep]
    exact Fintype.sum_bijective (fun q : G ⧸ H ↦ QuotientGroup.mk g * q)
      (Group.mulLeft_bijective _) _ _ fun _ ↦ rfl
  -- Every d ∈ D_B(V|_H) lies in range(fontaineComparisonMap B ρ)
  have hD_range : ∀ d : fontaineDieudonneSubgroup B ρ H,
      d.1 ∈ LinearMap.range (PadicHodge.fontaineComparisonMap B ρ) := fun d ↦ by
    refine ⟨∑ y ∈ c.support, (c y : B) ⊗ₜ[PadicHodge.periodFixedField G F B]
      ⟨∑ q : G ⧸ H, actQ q (y • d), htrace_mem (y • d)⟩, ?_⟩
    rw [map_sum]
    simp only [PadicHodge.fontaineComparisonMap_tmul]
    have hexp : ∀ y ∈ c.support,
        (c y : B) • ∑ q : G ⧸ H, actQ q (y • d) =
          ∑ q : G ⧸ H, (((c y * (q • y) : E_H) : B)) • actQ q d := fun y _ ↦ by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hactQ_smul, smul_smul]; rfl
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hcoeff : ∀ q : G ⧸ H,
        ∑ y ∈ c.support, (((c y * (q • y) : E_H) : B)) • actQ q d =
          (((∑ y ∈ c.support, c y * (q • y) : E_H) : B)) • actQ q d := fun q ↦ by
      rw [← Finset.sum_smul]
      congr 1
      change ∑ y ∈ c.support, (E_H.subtype) (c y * (q • y)) =
        E_H.subtype (∑ y ∈ c.support, c y * (q • y))
      rw [map_sum]
    simp_rw [hcoeff]
    rw [Finset.sum_eq_single (1 : G ⧸ H)]
    · have h1 : (∑ y ∈ c.support, c y * ((1 : G ⧸ H) • y)) = 1 := by simpa only [one_smul] using hc1
      rw [h1, OneMemClass.coe_one, one_smul]
      change PadicHodge.periodDiagLin B ρ 1 d.1 = d.1
      rw [periodDiagLin_one, LinearMap.id_apply]
    · intro q _ hq
      rw [hc0 q hq, ZeroMemClass.coe_zero, zero_smul]
    · exact fun h ↦ absurd (Finset.mem_univ 1) h
  -- Since V|_H is B-admissible, B · D_B(V|_H) = B ⊗_F V, hence comparison map for G is surjective
  rw [PadicHodge.isPeriodAdmissible_iff_bijective_comparisonMap] at hadm ⊢
  refine ⟨PadicHodge.injective_fontaineComparisonMap B ρ, fun w ↦ ?_⟩
  obtain ⟨t, ht⟩ := hadm.2 w
  have hlift : ∀ t : B ⊗[PadicHodge.periodFixedField H F B]
        PadicHodge.fontaineDieudonne (G := H) B (repRestrict ρ H),
      ∃ u : B ⊗[PadicHodge.periodFixedField G F B] PadicHodge.fontaineDieudonne B ρ,
        PadicHodge.fontaineComparisonMap B ρ u =
          PadicHodge.fontaineComparisonMap (G := H) B (repRestrict ρ H) t := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul b d =>
      rw [PadicHodge.fontaineComparisonMap_tmul]
      obtain ⟨u, hu⟩ := hD_range d
      exact ⟨b • u, by rw [map_smul, hu]⟩
    | add t₁ t₂ ht₁ ht₂ =>
      obtain ⟨u₁, hu₁⟩ := ht₁; obtain ⟨u₂, hu₂⟩ := ht₂
      exact ⟨u₁ + u₂, by rw [map_add, map_add, hu₁, hu₂]⟩
  obtain ⟨u, hu⟩ := hlift t
  exact ⟨u, hu.trans ht⟩

end FontaineDpstBaseChange

/-! ### 2. Irreducibility, Abelian Character Conductors, Principal Series, and Supercuspidals -/

section IrreduciblePrincipalSeriesSupercuspidal

variable {K W V : Type*} [Field K] [Group W] {ν : W →* Kˣ} [AddCommGroup V] [Module K V]

/-- **Irreducible Weil–Deligne Representation**: $V \ne 0$ and every Weil–Deligne subrepresentation
of $R$ is either $\bot$ or $\top$. -/
@[expose] def IsIrreducibleWDRep (R : WDRep K ν V) : Prop :=
  Nontrivial V ∧ ∀ S : WDSubrep R, S.toSubmodule = ⊥ ∨ S.toSubmodule = ⊤

/-- Every irreducible Weil–Deligne representation has vanishing monodromy ($N = 0$). -/
theorem monodromy_eq_zero_of_isIrreducibleWDRep
    {R : WDRep K ν V} (hirr : IsIrreducibleWDRep R) : R.monodromy = 0 := by
  have _ : Nontrivial V := hirr.1
  rcases hirr.2 R.monodromyFixedSubrep with hbot | htop
  · exfalso
    obtain ⟨m, hm⟩ := R.nilpotent_monodromy
    have hker_bot : LinearMap.ker R.monodromy = ⊥ := hbot
    have hinj : Function.Injective R.monodromy := LinearMap.ker_eq_bot.mp hker_bot
    have hpow_inj : ∀ k : ℕ, Function.Injective (R.monodromy ^ k) := fun k ↦ by
      induction k with
      | zero => exact Function.injective_id
      | succ k ih =>
        rw [pow_succ']
        exact hinj.comp ih
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h0 : (R.monodromy ^ m) v = (R.monodromy ^ m) 0 := by simp [hm]
    exact hv (hpow_inj m h0)
  · change R.monodromyFixed = ⊤ at htop
    exact LinearMap.ext fun v ↦
      R.mem_monodromyFixed.mp (htop ▸ Submodule.mem_top : v ∈ R.monodromyFixed)

/-- **Inertia Invariants & Conductor of Ramified Irreducible (Supercuspidal) WDReps**:
if $R$ is finite-dimensional, irreducible, and ramified on $I \trianglelefteq W$, then:
1. $N = 0$;
2. $V^I = 0$ (`R.inertiaFixed I = ⊥`) and $V^{I, N=0} = 0$;
3. Local Euler polynomial $P_R(X) = 1$;
4. Exact Artin conductor $a(R, F) = \dim_K V + \mathrm{sw}(R, F)$. -/
theorem inertiaFixed_eq_bot_of_isIrreducibleWDRep_ramified [FiniteDimensional K V]
    {R : WDRep K ν V} (hirr : IsIrreducibleWDRep R) (I : Subgroup W) [I.Normal]
    (hram : ¬ ∀ i ∈ I, R.rho i = 1) (F : RamificationFiltration I) (frob : W) :
    R.monodromy = 0 ∧
      R.inertiaFixed I = ⊥ ∧
      R.inertiaMonodromyFixed I = ⊥ ∧
      R.localEulerPoly I frob = 1 ∧
      R.wdArtinConductor F = (Module.finrank K V : ℚ) + R.swanConductor F := by
  have hN0 : R.monodromy = 0 := monodromy_eq_zero_of_isIrreducibleWDRep hirr
  let SI : WDSubrep R :=
    ⟨R.inertiaFixed I, fun w _ hv ↦ R.inertiaFixed_rho_mem I w hv,
      fun {v} _ ↦ by rw [hN0, LinearMap.zero_apply]; exact Submodule.zero_mem _⟩
  have hbot : R.inertiaFixed I = ⊥ := by
    rcases hirr.2 SI with h | h
    · exact h
    · exact absurd ((R.inertiaFixed_eq_top_iff I).mp h) hram
  have hmon_bot : R.inertiaMonodromyFixed I = ⊥ :=
    eq_bot_iff.mpr ((R.inertiaMonodromyFixed_le_inertiaFixed I).trans hbot.le)
  have heul : R.localEulerPoly I frob = 1 :=
    (R.localEulerPoly_eq_one_iff I frob).mpr hmon_bot
  have hcond : R.wdArtinConductor F = (Module.finrank K V : ℚ) + R.swanConductor F := by
    have hcod : R.inertiaCodim I = Module.finrank K V := by
      have hq := Submodule.finrank_quotient_add_finrank (R.inertiaFixed I)
      have h0 : Module.finrank K (R.inertiaFixed I) = 0 := by rw [hbot, finrank_bot]
      rw [R.inertiaCodim_eq_finrank_quotient I]
      rw [h0, add_zero] at hq; exact hq
    have hmc : R.monodromyConductor I = 0 :=
      (R.monodromyConductor_eq_zero_iff I).mpr fun v hv ↦ by
        rw [hbot, Submodule.mem_bot] at hv; simp [hv]
    change (R.inertiaCodim I : ℚ) + R.swanConductor F + (R.monodromyConductor I : ℚ) = _
    rw [hcod, hmc, Nat.cast_zero, add_zero]
  exact ⟨hN0, hbot, hmon_bot, heul, hcond⟩

/-- **Abelian Character Conductor $v_p(\mathrm{cond}\,\chi)$**: Weil–Deligne Artin conductor of the
$1$-dimensional character representation `WDRep.ofChar K ν χ` with respect to a ramification
filtration $F$. -/
@[expose] def charConductor (ν χ : W →* Kˣ) {I : Subgroup W} (F : RamificationFiltration I) : ℚ :=
  (WDRep.ofChar K ν χ).wdArtinConductor F

/-- Exact character conductor formula: $0$ when $I \le \ker \chi$ (unramified), and
$1 + \sum_{(G_j, w_j) \in F} w_j \cdot \mathbf{1}_{\neg (G_j \le \ker\chi)}$ when ramified. -/
theorem charConductor_formula (ν χ : W →* Kˣ) {I : Subgroup W} (F : RamificationFiltration I) :
    (I ≤ χ.ker → charConductor ν χ F = 0) ∧
      (¬ I ≤ χ.ker →
        charConductor ν χ F =
          1 + (F.steps.map fun p ↦
            @ite ℚ (p.1 ≤ χ.ker) (Classical.propDecidable _) 0 p.2).sum) := by
  classical
  have hcod : ∀ H : Subgroup W,
      (WDRep.ofChar K ν χ).inertiaCodim H = if H ≤ χ.ker then 0 else 1 := fun H ↦ by
    split_ifs with hH
    · exact ((WDRep.ofChar K ν χ).inertiaCodim_eq_zero_iff H).mpr fun h hh ↦ by
        ext x
        have h1 : χ h = 1 := hH hh
        change (χ h : K) * x = x
        rw [h1, Units.val_one, one_mul]
    · have hlt : (WDRep.ofChar K ν χ).inertiaFixed H ≠ ⊤ := fun htop ↦ by
        have htriv := ((WDRep.ofChar K ν χ).inertiaFixed_eq_top_iff H).mp htop
        apply hH; intro h hh
        have h1 := LinearEquiv.congr_fun (htriv h hh) (1 : K)
        change (χ h : K) * 1 = 1 at h1
        rw [mul_one] at h1
        exact Units.ext h1
      have hdim0 : Module.finrank K ((WDRep.ofChar K ν χ).inertiaFixed H) = 0 := by
        have hle := Submodule.finrank_le ((WDRep.ofChar K ν χ).inertiaFixed H)
        rw [Module.finrank_self] at hle
        by_contra hne
        exact hlt (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self]; omega))
      have hq := Submodule.finrank_quotient_add_finrank ((WDRep.ofChar K ν χ).inertiaFixed H)
      rw [(WDRep.ofChar K ν χ).inertiaCodim_eq_finrank_quotient H]
      rw [hdim0, add_zero, Module.finrank_self] at hq; exact hq
  have hmon0 : (WDRep.ofChar K ν χ).monodromyConductor I = 0 :=
    ((WDRep.ofChar K ν χ).monodromyConductor_eq_zero_iff I).mpr fun _ _ ↦ by simp
  refine ⟨fun hI ↦ ?_, fun hram ↦ ?_⟩
  · exact ((WDRep.ofChar K ν χ).wdArtinConductor_eq_zero_iff F).mpr
      ⟨fun i hi ↦ by
        ext x
        have h1 : χ i = 1 := hI hi
        change (χ i : K) * x = x
        rw [h1, Units.val_one, one_mul], rfl⟩
  · change ((WDRep.ofChar K ν χ).inertiaCodim I : ℚ) +
        (F.steps.map fun p ↦ p.2 * ((WDRep.ofChar K ν χ).inertiaCodim p.1 : ℚ)).sum +
        ((WDRep.ofChar K ν χ).monodromyConductor I : ℚ) = _
    rw [hcod I, ite_eq_right_iff.mpr (fun h ↦ absurd h hram), hmon0, Nat.cast_one, Nat.cast_zero,
      add_zero]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    rw [hcod p.1]
    split_ifs <;> simp

end IrreduciblePrincipalSeriesSupercuspidal

/-- **Principal Series Weil–Deligne Representation** $(\chi_1 \oplus \chi_2, 0)$ on $K \times K$. -/
@[expose] def principalSeriesWDRep (K : Type*) [Field K] {W : Type*} [Group W]
    (ν χ₁ χ₂ : W →* Kˣ) : WDRep K ν (K × K) :=
  (WDRep.ofChar K ν χ₁).directSum (WDRep.ofChar K ν χ₂)

section PrincipalSeriesAndDihedral

variable {K W V : Type*} [Field K] [Group W] {ν : W →* Kˣ} [AddCommGroup V] [Module K V]

/-- Complete characterization of principal series Weil–Deligne representations:
vanishing monodromy, reducibility, exact conductor additivity $a(\chi_1 \oplus \chi_2) =
c(\chi_1) + c(\chi_2)$, local Euler factors in the semi-ramified and doubly-ramified regimes, and
good reduction after finite-index inertia base change. -/
theorem principalSeriesWDRep_properties (ν χ₁ χ₂ : W →* Kˣ) (I : Subgroup W) [I.Normal]
    (F : RamificationFiltration I) (frob : W) :
    (principalSeriesWDRep K ν χ₁ χ₂).monodromy = 0 ∧
      ¬ IsIrreducibleWDRep (principalSeriesWDRep K ν χ₁ χ₂) ∧
      (principalSeriesWDRep K ν χ₁ χ₂).wdArtinConductor F =
        charConductor ν χ₁ F + charConductor ν χ₂ F ∧
      (I ≤ χ₁.ker → ¬ I ≤ χ₂.ker →
        Module.finrank K ((principalSeriesWDRep K ν χ₁ χ₂).inertiaFixed I) = 1 ∧
        (principalSeriesWDRep K ν χ₁ χ₂).localEulerPoly I frob = 1 - C (χ₁ frob : K) * X ∧
        (principalSeriesWDRep K ν χ₁ χ₂).wdArtinConductor F = charConductor ν χ₂ F) ∧
      (¬ I ≤ χ₁.ker → ¬ I ≤ χ₂.ker →
        (principalSeriesWDRep K ν χ₁ χ₂).inertiaFixed I = ⊥ ∧
        (principalSeriesWDRep K ν χ₁ χ₂).localEulerPoly I frob = 1) ∧
      (∀ I₀ : Subgroup W, I₀ ≤ χ₁.ker → I₀ ≤ χ₂.ker →
        ∀ i ∈ I₀, (principalSeriesWDRep K ν χ₁ χ₂).rho i = 1) := by
  have hN0 : (principalSeriesWDRep K ν χ₁ χ₂).monodromy = 0 :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have hred : ¬ IsIrreducibleWDRep (principalSeriesWDRep K ν χ₁ χ₂) := fun ⟨_, hall⟩ ↦ by
    let S₁ : WDSubrep (principalSeriesWDRep K ν χ₁ χ₂) :=
      ⟨LinearMap.range (LinearMap.inl K K K),
        fun w _ ⟨x, hx⟩ ↦ ⟨(χ₁ w : K) * x, by
          rw [← hx]; ext <;> simp [principalSeriesWDRep]⟩,
        fun {v} _ ↦ by rw [hN0, LinearMap.zero_apply]; exact Submodule.zero_mem _⟩
    rcases hall S₁ with hbot | htop
    · have hmem : ((1 : K), (0 : K)) ∈ S₁.toSubmodule := ⟨1, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact one_ne_zero (congrArg Prod.fst hmem)
    · have hmem : ((0 : K), (1 : K)) ∈ S₁.toSubmodule := htop ▸ Submodule.mem_top
      obtain ⟨x, hx⟩ := hmem
      exact one_ne_zero (congrArg Prod.snd hx).symm
  have hadd : (principalSeriesWDRep K ν χ₁ χ₂).wdArtinConductor F =
      charConductor ν χ₁ F + charConductor ν χ₂ F :=
    WDRep.wdArtinConductor_directSum (WDRep.ofChar K ν χ₁) (WDRep.ofChar K ν χ₂) F
  have hchar_unr : ∀ χ : W →* Kˣ, I ≤ χ.ker →
      (WDRep.ofChar K ν χ).inertiaFixed I = ⊤ ∧
      (WDRep.ofChar K ν χ).localEulerPoly I frob = 1 - C (χ frob : K) * X := fun χ hI ↦
    ⟨WDRep.inertiaFixed_ofChar_of_le (K := K) (ν := ν) χ hI,
      WDRep.localEulerPoly_ofChar_of_le (K := K) (ν := ν) χ I hI frob⟩
  have hchar_ram : ∀ χ : W →* Kˣ, ¬ I ≤ χ.ker →
      (WDRep.ofChar K ν χ).inertiaFixed I = ⊥ ∧
      (WDRep.ofChar K ν χ).localEulerPoly I frob = 1 := fun χ hram ↦
    ⟨WDRep.inertiaFixed_ofChar_of_not_le (K := K) (ν := ν) χ hram,
      WDRep.localEulerPoly_ofChar_of_not_le (K := K) (ν := ν) χ I hram frob⟩
  refine ⟨hN0, hred, hadd, fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_, fun I₀ hI₁ hI₂ i hi ↦ ?_⟩
  · have hu1 := hchar_unr χ₁ h1
    have hr2 := hchar_ram χ₂ h2
    have hdim : Module.finrank K ((principalSeriesWDRep K ν χ₁ χ₂).inertiaFixed I) = 1 := by
      rw [principalSeriesWDRep,
        ((WDRep.ofChar K ν χ₁).directSumInertiaFixedEquiv (WDRep.ofChar K ν χ₂) I).finrank_eq,
        Module.finrank_prod, hu1.1, hr2.1, finrank_top, finrank_bot, Module.finrank_self]
    have heul : (principalSeriesWDRep K ν χ₁ χ₂).localEulerPoly I frob =
        1 - C (χ₁ frob : K) * X := by
      rw [principalSeriesWDRep, WDRep.localEulerPoly_directSum, hu1.2, hr2.2, mul_one]
    have hc : (principalSeriesWDRep K ν χ₁ χ₂).wdArtinConductor F = charConductor ν χ₂ F := by
      rw [hadd, (charConductor_formula ν χ₁ F).1 h1, zero_add]
    exact ⟨hdim, heul, hc⟩
  · have hr1 := hchar_ram χ₁ h1
    have hr2 := hchar_ram χ₂ h2
    have hbot : (principalSeriesWDRep K ν χ₁ χ₂).inertiaFixed I = ⊥ := by
      rw [eq_bot_iff]; intro ⟨x, y⟩ hxy; rw [Submodule.mem_bot]
      have hx : x ∈ (WDRep.ofChar K ν χ₁).inertiaFixed I := fun i hi ↦ congrArg Prod.fst (hxy i hi)
      have hy : y ∈ (WDRep.ofChar K ν χ₂).inertiaFixed I := fun i hi ↦ congrArg Prod.snd (hxy i hi)
      rw [hr1.1, Submodule.mem_bot] at hx
      rw [hr2.1, Submodule.mem_bot] at hy
      exact Prod.ext hx hy
    have heul : (principalSeriesWDRep K ν χ₁ χ₂).localEulerPoly I frob = 1 := by
      rw [principalSeriesWDRep, WDRep.localEulerPoly_directSum, hr1.2, hr2.2, mul_one]
    exact ⟨hbot, heul⟩
  · apply LinearEquiv.ext; rintro ⟨x, y⟩
    have h1 : χ₁ i = 1 := hI₁ hi
    have h2 : χ₂ i = 1 := hI₂ hi
    exact Prod.ext (by change (χ₁ i : K) * x = x; rw [h1, Units.val_one, one_mul])
      (by change (χ₂ i : K) * y = y; rw [h2, Units.val_one, one_mul])

/-- **2D Irreducibility Criterion (No Common Eigenvector)**: a $2$-dimensional Weil–Deligne
representation $R$ with $N = 0$ is irreducible if and only if no nonzero vector $v \in V$ is a
simultaneous eigenvector of all $\rho(w)$ ($w \in W$). -/
theorem isIrreducibleWDRep_of_no_common_eigenvector [FiniteDimensional K V]
    (hdim : Module.finrank K V = 2) {R : WDRep K ν V} (_hN0 : R.monodromy = 0)
    (hno : ∀ v : V, v ≠ 0 → ¬ ∀ w : W, ∃ c : K, R.rho w v = c • v) :
    IsIrreducibleWDRep R := by
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K V)
  refine ⟨inferInstance, fun S ↦ ?_⟩
  have hle : Module.finrank K S.toSubmodule ≤ 2 := hdim ▸ Submodule.finrank_le S.toSubmodule
  rcases Nat.eq_zero_or_pos (Module.finrank K S.toSubmodule) with h0 | hpos
  · exact Or.inl (Submodule.finrank_eq_zero.mp h0)
  · rcases eq_or_lt_of_le hle with h2 | hlt
    · exact Or.inr (Submodule.eq_top_of_finrank_eq (h2.trans hdim.symm))
    · exfalso
      have h1 : Module.finrank K S.toSubmodule = 1 := by omega
      let bS : Module.Basis (Fin 1) K S.toSubmodule :=
        (Module.finBasis K S.toSubmodule).reindex (finCongr h1)
      let v : S.toSubmodule := bS 0
      refine hno v.1 (fun h0 ↦ bS.ne_zero 0 (Subtype.ext h0)) fun w ↦ ?_
      let y : S.toSubmodule := ⟨R.rho w v.1, S.rho_mem w v.2⟩
      have hy : y = bS.repr y 0 • v := by
        simpa only [Fin.sum_univ_one] using (bS.sum_repr y).symm
      exact ⟨bS.repr y 0, congrArg Subtype.val hy⟩

/-- **Matrix Eigenvalue Irreducibility Criterion**: if $\rho : W \to^* \mathrm{GL}_2(K)$ has $N = 0$
and some $w_0 \in W$ acts by a matrix $A = \rho(w_0)$ with NO eigenvalue in $K$ (i.e.
$\forall \mu \in K, \mu^2 - \mathrm{tr}(A)\mu + \det(A) \ne 0$), then the associated
Weil–Deligne representation on $K^2$ is irreducible. -/
theorem isIrreducibleWDRep_of_matrix_no_eigenvalue
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) K)
    {w₀ : W} (hno : ∀ μ : K,
      μ ^ 2 - ((ρ w₀).val 0 0 + (ρ w₀).val 1 1) * μ +
        ((ρ w₀).val 0 0 * (ρ w₀).val 1 1 - (ρ w₀).val 0 1 * (ρ w₀).val 1 0) ≠ 0) :
    IsIrreducibleWDRep
      (associatedWDRepOfMonodromy ν ρ 0 IsNilpotent.zero fun _ ↦ by simp) := by
  apply isIrreducibleWDRep_of_no_common_eigenvector (by rw [Module.finrank_fin_fun])
    (by rw [associatedWDRepOfMonodromy_monodromy, map_zero])
  intro v hv hall
  obtain ⟨μ, hμ⟩ := hall w₀
  let A := (ρ w₀).val
  have h0 : A 0 0 * v 0 + A 0 1 * v 1 = μ * v 0 := by
    have := congrFun hμ 0
    rw [associatedWDRepOfMonodromy_rho_apply] at this
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] using this
  have h1 : A 1 0 * v 0 + A 1 1 * v 1 = μ * v 1 := by
    have := congrFun hμ 1
    rw [associatedWDRepOfMonodromy_rho_apply] at this
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] using this
  have hpoly : μ ^ 2 - (A 0 0 + A 1 1) * μ + (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 0 := by
    have hv_or : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hv (funext fun i ↦ by fin_cases i <;> [exact hboth.1; exact hboth.2])
    rcases hv_or with hv0 | hv1
    · have heq : (μ ^ 2 - (A 0 0 + A 1 1) * μ + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * v 0 = 0 := by
        linear_combination (A 1 1 - μ) * h0 - A 0 1 * h1
      exact (mul_eq_zero.mp heq).resolve_right hv0
    · have heq : (μ ^ 2 - (A 0 0 + A 1 1) * μ + (A 0 0 * A 1 1 - A 0 1 * A 1 0)) * v 1 = 0 := by
        linear_combination -A 1 0 * h0 + (A 0 0 - μ) * h1
      exact (mul_eq_zero.mp heq).resolve_right hv1
  exact hno μ hpoly

/-- **Dihedral Induction Irreducibility Criterion (Valid over Every Field, Including Algebraically
Closed Fields)**: if $\rho : W \to^* \mathrm{GL}_2(K)$ ($N = 0$) contains an element acting as
$\mathrm{diag}(\zeta_1, \zeta_2)$ with $\zeta_1 \ne \zeta_2$ and an element acting as the swap
matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ (realizing $\mathrm{Ind}_{W_E}^{W_K}(\theta)$
for $\theta \ne \theta^\sigma$), then the associated Weil–Deligne representation is irreducible. -/
theorem isIrreducibleWDRep_dihedral_of_swap_diag
    (ρ : W →* Matrix.GeneralLinearGroup (Fin 2) K)
    {w₁ w₂ : W} {ζ₁ ζ₂ : K} (hζ : ζ₁ ≠ ζ₂)
    (hdiag : (ρ w₁).val = Matrix.of ![![ζ₁, 0], ![0, ζ₂]])
    (hswap : (ρ w₂).val = Matrix.of ![![0, 1], ![1, 0]]) :
    IsIrreducibleWDRep
      (associatedWDRepOfMonodromy ν ρ 0 IsNilpotent.zero fun _ ↦ by simp) := by
  apply isIrreducibleWDRep_of_no_common_eigenvector (by rw [Module.finrank_fin_fun])
    (by rw [associatedWDRepOfMonodromy_monodromy, map_zero])
  intro v hv hall
  obtain ⟨μ₁, hμ₁⟩ := hall w₁
  obtain ⟨μ₂, hμ₂⟩ := hall w₂
  have hd0 : ζ₁ * v 0 = μ₁ * v 0 := by
    have := congrFun hμ₁ 0
    rw [associatedWDRepOfMonodromy_rho_apply] at this
    simpa [hdiag, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hd1 : ζ₂ * v 1 = μ₁ * v 1 := by
    have := congrFun hμ₁ 1
    rw [associatedWDRepOfMonodromy_rho_apply] at this
    simpa [hdiag, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hs0 : v 1 = μ₂ * v 0 := by
    have := congrFun hμ₂ 0
    rw [associatedWDRepOfMonodromy_rho_apply] at this
    simpa [hswap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hs1 : v 0 = μ₂ * v 1 := by
    have := congrFun hμ₂ 1
    rw [associatedWDRepOfMonodromy_rho_apply] at this
    simpa [hswap, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  have hv0_ne : v 0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hs0
    exact hv (funext fun i ↦ by fin_cases i <;> [exact h0; exact hs0])
  have hv1_ne : v 1 ≠ 0 := by
    intro h1; rw [h1, mul_zero] at hs1
    exact hv (funext fun i ↦ by fin_cases i <;> [exact hs1; exact h1])
  have h1 : ζ₁ = μ₁ := mul_right_cancel₀ hv0_ne hd0
  have h2 : ζ₂ = μ₁ := mul_right_cancel₀ hv1_ne hd1
  exact hζ (h1.trans h2.symm)

end PrincipalSeriesAndDihedral

/-- **Dihedral Weil Group** $\mathbb{Z} \ltimes \mathbb{Z}/d\mathbb{Z}$ ($d \ge 1$), where
Frobenius acts on finite cyclic inertia $\mathbb{Z}/d\mathbb{Z}$ by inversion
($\mathrm{frob} \cdot \tau \cdot \mathrm{frob}^{-1} = \tau^{-1}$). -/
@[ext] structure DihedralWeilGroup (d : ℕ+) where
  /-- Frobenius exponent in $\mathbb{Z}$. -/
  frobExp : ℤ
  /-- Cyclic inertia coordinate in $\mathbb{Z}/d\mathbb{Z}$. -/
  inertia : ZMod d

/-- Sign $(-1)^n \in \mathbb{Z}/d\mathbb{Z}$ for the dihedral semidirect action. -/
@[expose] def dihedralSign (d : ℕ+) (n : ℤ) : ZMod d := if Even n then 1 else -1

@[simp] theorem dihedralSign_even (d : ℕ+) {n : ℤ} (hn : Even n) : dihedralSign d n = 1 := by
  simp [dihedralSign, hn]

@[simp] theorem dihedralSign_odd (d : ℕ+) {n : ℤ} (hn : ¬ Even n) : dihedralSign d n = -1 := by
  simp [dihedralSign, hn]

theorem dihedralSign_neg (d : ℕ+) (n : ℤ) : dihedralSign d (-n) = dihedralSign d n := by
  by_cases hn : Even n
  · rw [dihedralSign_even d hn, dihedralSign_even d (even_neg.mpr hn)]
  · rw [dihedralSign_odd d hn, dihedralSign_odd d (mt even_neg.mp hn)]

theorem dihedralSign_two (n : ℤ) : dihedralSign 2 n = 1 := by
  by_cases hn : Even n
  · exact dihedralSign_even 2 hn
  · rw [dihedralSign_odd 2 hn]; decide

private lemma dihedralSign_add (d : ℕ+) (a b : ℤ) :
    dihedralSign d (a + b) = dihedralSign d a * dihedralSign d b := by
  unfold dihedralSign
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, Int.even_add]

instance (d : ℕ+) : Group (DihedralWeilGroup d) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.frobExp + y.frobExp, x.inertia + dihedralSign d x.frobExp * y.inertia⟩
  inv x := ⟨-x.frobExp, -(dihedralSign d x.frobExp * x.inertia)⟩
  mul_assoc x y z := DihedralWeilGroup.ext (add_assoc _ _ _) <| by
    change x.inertia + dihedralSign d x.frobExp * y.inertia +
        dihedralSign d (x.frobExp + y.frobExp) * z.inertia =
      x.inertia + dihedralSign d x.frobExp * (y.inertia + dihedralSign d y.frobExp * z.inertia)
    rw [dihedralSign_add]; ring
  one_mul x := DihedralWeilGroup.ext (zero_add _) <| by
    change 0 + dihedralSign d 0 * x.inertia = x.inertia; simp [dihedralSign]
  mul_one x := DihedralWeilGroup.ext (add_zero _) <| by
    change x.inertia + dihedralSign d x.frobExp * 0 = x.inertia; ring
  inv_mul_cancel x := DihedralWeilGroup.ext (neg_add_cancel _) <| by
    change -(dihedralSign d x.frobExp * x.inertia) + dihedralSign d (-x.frobExp) * x.inertia = 0
    simp [dihedralSign, even_neg]

/-- Degree homomorphism
$\mathrm{DihedralWeilGroup}\,d \to^* \mathrm{Multiplicative}\,\mathbb{Z}$. -/
@[expose] def dihedralDeg (d : ℕ+) : DihedralWeilGroup d →* Multiplicative ℤ :=
  ⟨⟨fun x ↦ Multiplicative.ofAdd x.frobExp, rfl⟩, fun _ _ ↦ rfl⟩

/-- Normal finite cyclic inertia subgroup $I_d = \{x \mid x.\mathrm{frobExp} = 0\} \cong
\mathbb{Z}/d\mathbb{Z}$ inside `DihedralWeilGroup d`. -/
@[expose] def dihedralInertia (d : ℕ+) : Subgroup (DihedralWeilGroup d) := (dihedralDeg d).ker

instance (d : ℕ+) : (dihedralInertia d).Normal := MonoidHom.normal_ker _

theorem dihedralInertia_finite (d : ℕ+) : Finite (dihedralInertia d) := by
  have _ : NeZero (d : ℕ) := ⟨d.ne_zero⟩
  exact Finite.of_injective (fun x : dihedralInertia d ↦ x.1.inertia) fun ⟨⟨a₁, _⟩, h₁⟩
    ⟨⟨a₂, _⟩, h₂⟩ hab ↦
      Subtype.ext (DihedralWeilGroup.ext ((h₁ : a₁ = 0).trans (h₂ : a₂ = 0).symm) hab)

/-- Norm character $\nu_q : \mathrm{DihedralWeilGroup}\,d \to^* K^\times$ sending
$(a, b) \mapsto q^{-a}$ (trivial on inertia). -/
@[expose] def dihedralNorm {K : Type*} [Field K] (d : ℕ+) {q : K} (hq : q ≠ 0) :
    DihedralWeilGroup d →* Kˣ where
  toFun x := (Units.mk0 q hq) ^ (-x.frobExp)
  map_one' := by change (Units.mk0 q hq) ^ (-(0 : ℤ)) = 1; simp
  map_mul' x y := by
    change (Units.mk0 q hq) ^ (-(x.frobExp + y.frobExp)) = _
    rw [neg_add, zpow_add]

theorem dihedralInertia_le_ker_norm {K : Type*} [Field K] (d : ℕ+) {q : K} (hq : q ≠ 0) :
    dihedralInertia d ≤ (dihedralNorm d hq).ker := fun ⟨a, _⟩ ha ↦ by
  have ha0 : a = 0 := ha
  change (Units.mk0 q hq) ^ (-a) = 1
  rw [ha0, neg_zero, zpow_zero]

/-! ### 3. Saito–Carayol Four-Regime Compatibility Classification -/

section SaitoCarayolFourRegimes

/-- The four local reduction regimes of a $2$-dimensional Weil–Deligne representation over a
$p$-adic field (Saito 1997, Carayol 1986, Bushnell–Henniart 2006). -/
inductive LocalReductionRegime : Type
  | good
  | steinberg
  | potentiallyGoodPrincipalSeries
  | potentiallyGoodSupercuspidal
  deriving DecidableEq

variable {K W V : Type*} [Field K] [Group W] {ν : W →* Kˣ} [AddCommGroup V] [Module K V]

/-- **Regime 1 (Good / Crystalline Reduction)**: trivial inertia and vanishing monodromy. -/
@[expose] def IsGoodReductionWDRep (R : WDRep K ν V) (I : Subgroup W) : Prop :=
  (∀ i ∈ I, R.rho i = 1) ∧ R.monodromy = 0

/-- **Regime 2 (Steinberg / Semistable Multiplicative Reduction)**: unramified inertia with
nonvanishing nilpotent monodromy ($N \ne 0$). -/
@[expose] def IsSteinbergWDRep (R : WDRep K ν V) (I : Subgroup W) : Prop :=
  (∀ i ∈ I, R.rho i = 1) ∧ R.monodromy ≠ 0

/-- **Regime 3 (Potentially Good Ramified Principal Series)**: isomorphic to $\chi_1 \oplus \chi_2$
with $N = 0$, at least one ramified character, and both characters trivial on a finite-index
inertia subgroup $I_0 \le I$. -/
@[expose] def IsPotentiallyGoodPrincipalSeriesWDRep (R : WDRep K ν V) (I : Subgroup W) : Prop :=
  ∃ (χ₁ χ₂ : W →* Kˣ),
    Nonempty (WDIso R (principalSeriesWDRep K ν χ₁ χ₂)) ∧
      (¬ I ≤ χ₁.ker ∨ ¬ I ≤ χ₂.ker) ∧
      ∃ I₀ : Subgroup W, I₀ ≤ I ∧ (I₀.subgroupOf I).FiniteIndex ∧ I₀ ≤ χ₁.ker ∧ I₀ ≤ χ₂.ker

/-- **Regime 4 (Potentially Good Supercuspidal)**: irreducible Weil–Deligne representation,
ramified on $I$, with inertia acting trivially on a finite-index subgroup $I_0 \le I$. -/
@[expose] def IsPotentiallyGoodSupercuspidalWDRep (R : WDRep K ν V) (I : Subgroup W) : Prop :=
  IsIrreducibleWDRep R ∧ (¬ ∀ i ∈ I, R.rho i = 1) ∧
    ∃ I₀ : Subgroup W, I₀ ≤ I ∧ (I₀.subgroupOf I).FiniteIndex ∧ ∀ i ∈ I₀, R.rho i = 1

private lemma isIrreducibleWDRep_of_iso {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {R₁ : WDRep K ν V₁} {R₂ : WDRep K ν V₂}
    (e : WDIso R₁ R₂) (hirr : IsIrreducibleWDRep R₁) : IsIrreducibleWDRep R₂ := by
  have _ : Nontrivial V₁ := hirr.1
  have _ : Nontrivial V₂ := e.toLinearEquiv.injective.nontrivial
  refine ⟨inferInstance, fun S ↦ ?_⟩
  let S₁ : WDSubrep R₁ :=
    ⟨S.toSubmodule.comap e.toLinearEquiv.toLinearMap,
      fun w v hv ↦ by
        change e.toLinearEquiv (R₁.rho w v) ∈ S.toSubmodule
        rw [e.map_rho]; exact S.rho_mem w hv,
      fun {v} hv ↦ by
        change e.toLinearEquiv (R₁.monodromy v) ∈ S.toSubmodule
        rw [e.map_monodromy]; exact S.monodromy_mem hv⟩
  rcases hirr.2 S₁ with hbot | htop
  · left
    rw [eq_bot_iff]; intro v hv
    have hpre : e.toLinearEquiv.symm v ∈ S₁.toSubmodule := by
      change e.toLinearEquiv (e.toLinearEquiv.symm v) ∈ S.toSubmodule
      rwa [e.toLinearEquiv.apply_symm_apply]
    rw [hbot, Submodule.mem_bot] at hpre
    rw [Submodule.mem_bot, ← e.toLinearEquiv.apply_symm_apply v, hpre, map_zero]
  · right
    rw [eq_top_iff]; intro v _
    have hpre : e.toLinearEquiv.symm v ∈ S₁.toSubmodule := htop ▸ Submodule.mem_top
    change e.toLinearEquiv (e.toLinearEquiv.symm v) ∈ S.toSubmodule at hpre
    rwa [e.toLinearEquiv.apply_symm_apply] at hpre

/-- **Pairwise Mutual Exclusivity of the Four Reduction Regimes**: no Weil–Deligne representation
can belong to two distinct Saito–Carayol reduction regimes simultaneously. -/
theorem saito_carayol_four_regime_exclusivity (R : WDRep K ν V) (I : Subgroup W) :
    ¬ (IsGoodReductionWDRep R I ∧ IsSteinbergWDRep R I) ∧
      ¬ (IsGoodReductionWDRep R I ∧ IsPotentiallyGoodPrincipalSeriesWDRep R I) ∧
      ¬ (IsGoodReductionWDRep R I ∧ IsPotentiallyGoodSupercuspidalWDRep R I) ∧
      ¬ (IsSteinbergWDRep R I ∧ IsPotentiallyGoodPrincipalSeriesWDRep R I) ∧
      ¬ (IsSteinbergWDRep R I ∧ IsPotentiallyGoodSupercuspidalWDRep R I) ∧
      ¬ (IsPotentiallyGoodPrincipalSeriesWDRep R I ∧ IsPotentiallyGoodSupercuspidalWDRep R I) := by
  have hps_ram : IsPotentiallyGoodPrincipalSeriesWDRep R I → ¬ ∀ i ∈ I, R.rho i = 1 := by
    rintro ⟨χ₁, χ₂, ⟨e⟩, hram, _⟩ htriv
    have htrivPS : ∀ i ∈ I, (principalSeriesWDRep K ν χ₁ χ₂).rho i = 1 := fun i hi ↦ by
      ext ⟨x, y⟩
      · have h1 := e.map_rho i (e.toLinearEquiv.symm (x, y))
        rw [htriv i hi, one_apply_eq_self, e.toLinearEquiv.apply_symm_apply] at h1
        exact (congrArg Prod.fst h1).symm
      · have h1 := e.map_rho i (e.toLinearEquiv.symm (x, y))
        rw [htriv i hi, one_apply_eq_self, e.toLinearEquiv.apply_symm_apply] at h1
        exact (congrArg Prod.snd h1).symm
    rcases hram with h1 | h2
    · apply h1; intro i hi
      have h := LinearEquiv.congr_fun (htrivPS i hi) (1, 0)
      have hf := congrArg Prod.fst h
      change (χ₁ i : K) * 1 = 1 at hf
      rw [mul_one] at hf
      exact Units.ext hf
    · apply h2; intro i hi
      have h := LinearEquiv.congr_fun (htrivPS i hi) (0, 1)
      have hs := congrArg Prod.snd h
      change (χ₂ i : K) * 1 = 1 at hs
      rw [mul_one] at hs
      exact Units.ext hs
  refine ⟨fun ⟨h1, h2⟩ ↦ h2.2 h1.2,
    fun ⟨h1, h2⟩ ↦ hps_ram h2 h1.1,
    fun ⟨h1, h2⟩ ↦ h2.2.1 h1.1,
    fun ⟨h1, h2⟩ ↦ hps_ram h2 h1.1,
    fun ⟨h1, h2⟩ ↦ h2.2.1 h1.1,
    fun ⟨⟨χ₁, χ₂, ⟨e⟩, _, _⟩, hsc⟩ ↦ ?_⟩
  have hirrPS : IsIrreducibleWDRep (principalSeriesWDRep K ν χ₁ χ₂) :=
    isIrreducibleWDRep_of_iso e hsc.1
  -- Irreducibility contradicts principalSeriesWDRep reducibility (using dummy normal subgroup ⊥)
  exact (principalSeriesWDRep_properties ν χ₁ χ₂ ⊥ (RamificationFiltration.tame ⊥) 1).2.1 hirrPS

/-- **Saito–Carayol Four-Regime Compatibility Theorem**:
complete quantitative characterization of all four local reduction regimes of a $2$-dimensional
Weil–Deligne representation $(V, \rho, N)$ ($\dim_K V = 2$, $I \trianglelefteq W$, $F$ a
ramification filtration on $I$, `frob : W`):
1. **Good Reduction (`IsGoodReductionWDRep`)**: $N = 0$, $V^I = \top$, $\dim V^{I, N=0} = 2$,
   $a(R, F) = 0$, $\deg P_R(X) = 2$.
2. **Steinberg / Multiplicative Reduction (`IsSteinbergWDRep`)**: $N^2 = 0$, $\mathrm{rank}(N) = 1$,
   $\dim \ker(N) = 1$, $\mathrm{im}(N) = \ker(N)$, $V^I = \top$, $\dim V^{I, N=0} = 1$,
   $a(R, F) = 1$ (for EVERY filtration $F$), $\deg P_R(X) = 1$.
3. **Potentially Good Ramified Principal Series (`IsPotentiallyGoodPrincipalSeriesWDRep`)**:
   $N = 0$, reducible ($\neg \mathrm{IsIrreducibleWDRep}\, R$), exact conductor
   $a(R, F) = c(\chi_1) + c(\chi_2) \ge 1$ matching $v_p(\mathrm{cond}\,\chi_1) +
   v_p(\mathrm{cond}\,\chi_2)$, and good reduction (`IsGoodReductionWDRep`) on a finite-index
   inertia subgroup $I_0 \le I$.
4. **Potentially Good Supercuspidal (`IsPotentiallyGoodSupercuspidalWDRep`)**:
   $N = 0$, irreducible, trivial inertia invariants $D_{\mathrm{pst}}(V)^{I_K} = V^I = 0$,
   trivial local Euler factor $P_R(X) = 1$, Artin conductor $a(R, F) = 2 + \mathrm{sw}(R, F) \ge 2$
   ($= 2$ in the tame case), and good reduction on a finite-index inertia subgroup $I_0 \le I$. -/
theorem saito_carayol_four_regime_characterization [FiniteDimensional K V]
    (hdim : Module.finrank K V = 2) (R : WDRep K ν V) (I : Subgroup W) [I.Normal]
    (F : RamificationFiltration I) (frob : W) :
    -- (1) Good reduction
    (IsGoodReductionWDRep R I →
        R.monodromy = 0 ∧ R.inertiaFixed I = ⊤ ∧
          Module.finrank K (R.inertiaMonodromyFixed I) = 2 ∧
          R.wdArtinConductor F = 0 ∧ (R.localEulerPoly I frob).natDegree = 2) ∧
    -- (2) Steinberg / multiplicative reduction
    (IsSteinbergWDRep R I →
        R.monodromy * R.monodromy = 0 ∧
          LinearMap.range R.monodromy = LinearMap.ker R.monodromy ∧
          Module.finrank K (LinearMap.range R.monodromy) = 1 ∧
          Module.finrank K (LinearMap.ker R.monodromy) = 1 ∧
          R.inertiaFixed I = ⊤ ∧
          Module.finrank K (R.inertiaMonodromyFixed I) = 1 ∧
          R.wdArtinConductor F = 1 ∧ (R.localEulerPoly I frob).natDegree = 1) ∧
    -- (3) Potentially good ramified principal series
    (IsPotentiallyGoodPrincipalSeriesWDRep R I →
        R.monodromy = 0 ∧ ¬ IsIrreducibleWDRep R ∧
          (∃ (χ₁ χ₂ : W →* Kˣ),
            R.wdArtinConductor F = charConductor ν χ₁ F + charConductor ν χ₂ F ∧
            1 ≤ R.wdArtinConductor F) ∧
          (∃ I₀ : Subgroup W, I₀ ≤ I ∧ (I₀.subgroupOf I).FiniteIndex ∧
            IsGoodReductionWDRep R I₀)) ∧
    -- (4) Potentially good supercuspidal
    (IsPotentiallyGoodSupercuspidalWDRep R I →
        R.monodromy = 0 ∧ IsIrreducibleWDRep R ∧
          R.inertiaFixed I = ⊥ ∧
          R.localEulerPoly I frob = 1 ∧
          R.wdArtinConductor F = 2 + R.swanConductor F ∧
          2 ≤ R.wdArtinConductor F ∧
          (∃ I₀ : Subgroup W, I₀ ≤ I ∧ (I₀.subgroupOf I).FiniteIndex ∧
            IsGoodReductionWDRep R I₀)) := by
  refine ⟨fun hgood ↦ ?_, fun hst ↦ ?_, fun hps ↦ ?_, fun hsc ↦ ?_⟩
  · -- Regime 1: Good reduction
    have htop : R.inertiaFixed I = ⊤ := (R.inertiaFixed_eq_top_iff I).mpr hgood.1
    have hmon_top : R.inertiaMonodromyFixed I = ⊤ :=
      Submodule.ext fun v ↦ by
        simp only [WDRep.mem_inertiaMonodromyFixed, Submodule.mem_top, iff_true, hgood.2,
          LinearMap.zero_apply, and_true]
        exact fun i hi ↦ by rw [hgood.1 i hi]; rfl
    have hdim2 : Module.finrank K (R.inertiaMonodromyFixed I) = 2 := by
      rw [hmon_top, finrank_top, hdim]
    have hcond0 : R.wdArtinConductor F = 0 :=
      (R.wdArtinConductor_eq_zero_iff F).mpr hgood
    have hdeg2 : (R.localEulerPoly I frob).natDegree = 2 := by
      rw [R.localEulerPoly_natDegree_eq I frob, hdim2]
    exact ⟨hgood.2, htop, hdim2, hcond0, hdeg2⟩
  · -- Regime 2: Steinberg / multiplicative reduction
    have hN2 : R.monodromy * R.monodromy = 0 := by
      let b : Module.Basis (Fin 2) K V := (Module.finBasis K V).reindex (finCongr hdim)
      have hnilM : IsNilpotent (LinearMap.toMatrixAlgEquiv b R.monodromy) := by
        obtain ⟨m, hm⟩ := R.nilpotent_monodromy
        refine ⟨m, ?_⟩
        rw [← map_pow, hm, map_zero]
      have hsqM : LinearMap.toMatrixAlgEquiv b R.monodromy *
          LinearMap.toMatrixAlgEquiv b R.monodromy = 0 :=
        (monodromy_sq_eq_zero_fin_two hnilM).1
      apply (LinearMap.toMatrixAlgEquiv b).injective
      rw [map_mul, map_zero]; exact hsqM
    have hdich := twoStepMonodromy_fin_two_dichotomy hdim hN2
    rcases hdich with ⟨h0, _, _⟩ | ⟨_, heq, hrank, hker⟩
    · exact absurd h0 hst.2
    · have htop : R.inertiaFixed I = ⊤ := (R.inertiaFixed_eq_top_iff I).mpr hst.1
      have hmon_eq : R.inertiaMonodromyFixed I = LinearMap.ker R.monodromy :=
        Submodule.ext fun v ↦ by
          simp only [WDRep.mem_inertiaMonodromyFixed, LinearMap.mem_ker]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i hi ↦ by rw [hst.1 i hi]; rfl, h⟩⟩
      have hdim1 : Module.finrank K (R.inertiaMonodromyFixed I) = 1 := by
        rw [hmon_eq, hker]
      have hcond1 : R.wdArtinConductor F = 1 := by
        have hmc : R.monodromyConductor I = 1 := by
          have hq := Submodule.finrank_quotient_add_finrank
            ((R.inertiaMonodromyFixed I).comap (R.inertiaFixed I).subtype)
          have heqS : ((R.inertiaMonodromyFixed I).comap (R.inertiaFixed I).subtype) ≃ₗ[K]
              R.inertiaMonodromyFixed I :=
            ⟨⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
              fun y ↦ ⟨⟨y.1, R.inertiaMonodromyFixed_le_inertiaFixed I y.2⟩, y.2⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
          have h2 : Module.finrank K (R.inertiaFixed I) = 2 := by rw [htop, finrank_top, hdim]
          rw [R.monodromyConductor_eq_finrank_quotient I]
          rw [heqS.finrank_eq, hdim1, h2] at hq
          omega
        change (R.inertiaCodim I : ℚ) + R.swanConductor F + (R.monodromyConductor I : ℚ) = 1
        rw [(R.inertiaCodim_eq_zero_iff I).mpr hst.1,
          R.swanConductor_eq_zero_of_trivial_inertia F hst.1, hmc]
        norm_num
      have hdeg1 : (R.localEulerPoly I frob).natDegree = 1 := by
        rw [R.localEulerPoly_natDegree_eq I frob, hdim1]
      exact ⟨hN2, heq, hrank, hker, htop, hdim1, hcond1, hdeg1⟩
  · -- Regime 3: Potentially good ramified principal series
    classical
    obtain ⟨χ₁, χ₂, ⟨e⟩, hram, ⟨I₀, hI₀I, hI₀fin, hI₀1, hI₀2⟩⟩ := hps
    have hprops := principalSeriesWDRep_properties ν χ₁ χ₂ I F frob
    have hN0 : R.monodromy = 0 := by
      ext v
      apply e.toLinearEquiv.injective
      rw [e.map_monodromy, hprops.1, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    have hnotirr : ¬ IsIrreducibleWDRep R := fun hirr ↦
      hprops.2.1 (isIrreducibleWDRep_of_iso e hirr)
    have hcond_eq : R.wdArtinConductor F = charConductor ν χ₁ F + charConductor ν χ₂ F := by
      rw [← hprops.2.2.1]
      exact e.wdArtinConductor_eq F
    have hcond_ge1 : 1 ≤ R.wdArtinConductor F := by
      rw [hcond_eq]
      have hnon1 : 0 ≤ charConductor ν χ₁ F := WDRep.wdArtinConductor_nonneg _ F
      have hnon2 : 0 ≤ charConductor ν χ₂ F := WDRep.wdArtinConductor_nonneg _ F
      have h1_of_ram : ∀ χ : W →* Kˣ, ¬ I ≤ χ.ker → 1 ≤ charConductor ν χ F := fun χ hχ ↦ by
        have hcod : (WDRep.ofChar K ν χ).inertiaCodim I = 1 := by
          have hbot := WDRep.inertiaFixed_ofChar_of_not_le (K := K) (ν := ν) χ hχ
          have h0 : Module.finrank K ((WDRep.ofChar K ν χ).inertiaFixed I) = 0 := by
            rw [hbot, finrank_bot]
          have hq := Submodule.finrank_quotient_add_finrank ((WDRep.ofChar K ν χ).inertiaFixed I)
          rw [(WDRep.ofChar K ν χ).inertiaCodim_eq_finrank_quotient I]
          rw [h0, add_zero, Module.finrank_self] at hq; exact hq
        change 1 ≤ ((WDRep.ofChar K ν χ).inertiaCodim I : ℚ) +
          (WDRep.ofChar K ν χ).swanConductor F + ((WDRep.ofChar K ν χ).monodromyConductor I : ℚ)
        rw [hcod, Nat.cast_one]
        have hs := (WDRep.ofChar K ν χ).swanConductor_nonneg F
        have hm : (0 : ℚ) ≤ ((WDRep.ofChar K ν χ).monodromyConductor I : ℚ) := Nat.cast_nonneg _
        linarith
      rcases hram with hr1 | hr2
      · linarith [h1_of_ram χ₁ hr1]
      · linarith [h1_of_ram χ₂ hr2]
    have hgoodI₀ : IsGoodReductionWDRep R I₀ := by
      refine ⟨fun i hi ↦ ?_, hN0⟩
      have hps1 := hprops.2.2.2.2.2 I₀ hI₀1 hI₀2 i hi
      ext v
      apply e.toLinearEquiv.injective
      rw [e.map_rho, hps1, one_apply_eq_self, one_apply_eq_self]
    exact ⟨hN0, hnotirr, ⟨χ₁, χ₂, hcond_eq, hcond_ge1⟩, ⟨I₀, hI₀I, hI₀fin, hgoodI₀⟩⟩
  · -- Regime 4: Potentially good supercuspidal
    obtain ⟨hirr, hram, ⟨I₀, hI₀I, hI₀fin, hI₀triv⟩⟩ := hsc
    have hres := inertiaFixed_eq_bot_of_isIrreducibleWDRep_ramified hirr I hram F frob
    have hcond_eq : R.wdArtinConductor F = 2 + R.swanConductor F := by
      rw [hres.2.2.2.2, hdim]; norm_num
    have hcond_ge2 : 2 ≤ R.wdArtinConductor F := by
      rw [hcond_eq]; linarith [R.swanConductor_nonneg F]
    exact ⟨hres.1, hirr, hres.2.1, hres.2.2.2.1, hcond_eq, hcond_ge2,
      ⟨I₀, hI₀I, hI₀fin, ⟨hI₀triv, hres.1⟩⟩⟩

end SaitoCarayolFourRegimes

/-- **Integration with `UnconditionalFontaineSaito` (Good & Steinberg Regimes)**:
connects `saito_carayol_four_regime_characterization` directly with the unconditional all-slopes
Fontaine–Saito theorem (`unconditional_fontaine_saito_all_slopes`) and Steinberg Bloch–Kato duality
(`unconditional_blochKato_comparison_all_slopes`):
1. For every prime $p$, weight $k \ge 2$, integral $a_p \in \mathbb{Z}_p$ (every slope
   $v_p(a_p) \ge 0$), and unit $\chi_p \in \mathbb{Z}_p^\times$, `crystallineWDRep` satisfies
   `IsGoodReductionWDRep`, Saito compatibility, and the full all-slopes ordinary / non-ordinary
   Fontaine–Saito theorem.
2. For every unramified character $\chi$ with $I \le \ker\nu$ and $I \le \ker\chi$,
   `twistedSpecialRep K ν χ 2` satisfies `IsSteinbergWDRep` with conductor $1$ and Euler factor
   $1 - \chi(\mathrm{frob})\nu(\mathrm{frob}) X$. -/
theorem saito_carayol_integration_with_unconditionalFontaineSaito
    {p : ℕ} [Fact p.Prime] {W : Type*} [Group W]
    (ν : W →* ℚ_[p]ˣ) (I : Subgroup W) [I.Normal] (F : RamificationFiltration I)
    (hνI : I ≤ ν.ker) (deg : W →* Multiplicative ℤ) (hdegI : ∀ σ ∈ I, deg σ = 1)
    {frob : W} (hfrob : deg frob = Multiplicative.ofAdd (1 : ℤ))
    {N k : ℕ} (hk : 2 ≤ k) (a_p : ℤ_[p]) {χ_p : ℤ_[p]} (hχ : IsUnit χ_p)
    (χ_unr : W →* ℚ_[p]ˣ) (hχ_unr : I ≤ χ_unr.ker) :
    have hpQ : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hχQ : (χ_p : ℚ_[p]) ≠ 0 :=
      PadicInt.coe_ne_zero.mpr fun h0 ↦ by
        have h1 := PadicInt.isUnit_iff.mp hχ; simp [h0] at h1
    let R_good := crystallineWDRep ν deg k (p_val := (p : ℚ_[p])) (a_p := (a_p : ℚ_[p]))
      (χ_p := (χ_p : ℚ_[p])) hpQ hχQ
    let R_st := twistedSpecialRep ℚ_[p] ν χ_unr (2 : ℕ+)
    (IsGoodReductionWDRep R_good I ∧ R_good.wdArtinConductor F = 0 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator p N k (a_p : ℚ_[p]) (χ_p : ℚ_[p]))) ∧
      (IsSteinbergWDRep R_st I ∧ R_st.wdArtinConductor F = 1 ∧
        R_st.localEulerPoly I frob = 1 - C ((χ_unr frob : ℚ_[p]) * (ν frob : ℚ_[p])) * X) := by
  intro hpQ hχQ R_good R_st
  have hall := unconditional_fontaine_saito_all_slopes ν I F deg hdegI hfrob (N := N) hk a_p hχ
  have hgood : IsGoodReductionWDRep R_good I :=
    (R_good.wdArtinConductor_eq_zero_iff F).mp hall.1.2.2.2.2.2.2.1
  have hst_triv : ∀ i ∈ I, R_st.rho i = 1 := fun i hi ↦ by
    apply LinearEquiv.ext; intro v; funext j
    have h1 : (χ_unr i : ℚ_[p]) = 1 := congrArg Units.val (hχ_unr hi)
    have h2 : (ν i : ℚ_[p]) = 1 := congrArg Units.val (hνI hi)
    rw [one_apply_eq_self]
    change (WDRep.twistByChar (specialRep ℚ_[p] ν (2 : ℕ+)) χ_unr).rho i v j = v j
    rw [WDRep.twistByChar_rho_apply]
    simp only [Pi.smul_apply, smul_eq_mul, specialRep_rho_apply, h1, h2, one_pow, one_mul]
  have hst_N : R_st.monodromy ≠ 0 := fun h0 ↦ by
    have hrank := finrank_range_specialMonodromy (K := ℚ_[p]) (2 : ℕ+)
    change Module.finrank ℚ_[p] (LinearMap.range R_st.monodromy) = 1 at hrank
    rw [h0, LinearMap.range_zero, finrank_bot] at hrank
    exact zero_ne_one hrank
  have hst : IsSteinbergWDRep R_st I := ⟨hst_triv, hst_N⟩
  have hst_char := (saito_carayol_four_regime_characterization
    (by rw [Module.finrank_fin_fun]; rfl) R_st I F frob).2.1 hst
  have hst_eul := localEulerPoly_twistedSpecialRep_of_le (K := ℚ_[p]) (ν := ν)
    χ_unr (2 : ℕ+) I hνI hχ_unr frob
  refine ⟨⟨hgood, hall.1.2.2.2.2.2.2.1, hall.1.2.2.2.2.2.2.2.1⟩,
    ⟨hst, hst_char.2.2.2.2.2.2.1, by simpa [R_st] using hst_eul⟩⟩

end PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction
