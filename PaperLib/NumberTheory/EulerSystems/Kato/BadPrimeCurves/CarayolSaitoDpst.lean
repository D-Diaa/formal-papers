/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.KodairaFiberType
public import PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.RamifiedPrincipalSeriesModel
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneModule
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility
public import TauCeti.NumberTheory.ClassFieldTheory.ClassField
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Correspondence
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Reciprocity
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.UnitsDecomposition
public import TauCeti.NumberTheory.Padics.RingHoms

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.AbelianLayer
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Abelianization

/-!
# Potentially Crystalline $D_{\mathrm{pst}}$, Carayol--Saito Compatibility, and Ground Realizations

Builds on `PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.RamifiedPrincipalSeriesModel` to
formalize:
1. Filtered $(\varphi, N, G)$-modules (`PotentiallySemistableModule`), potential crystallinity
   ($N = 0$), Fontaine's functor `PotentiallySemistableModule.toWDRep`, and the explicit
   2-dimensional Dieudonné module $D_{\mathrm{pst}}(V_{f,\mathfrak{p}}^*)$ (`principalSeriesDpst`)
   over the inertial trivialization extension $K_b / K$, together with its Frobenius characteristic
   polynomial, canonical Weil--Deligne isomorphism, Newton endpoint, weak admissibility over
   $\mathbb{Q}_p$, and Carayol--Saito inertial local--global compatibility.
2. Explicit $p$-adic Dirichlet characters (`padicUnitsToZModPow`, `padicDirichletChar`,
   `quadCharMod3`, `quadCharMod5`, `quarticCharMod5` via Hensel lift of $i_5 \in \mathbb{Q}_5$,
   `cubicCharMod9`), five closed `0`-binder ground realizations at $p = 3, 5$ and $k = 2, 3$
   (covering both tame and wild ramification), and two sharp counterexamples.

All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PotentiallySemistableModule`, `PotentiallySemistableModule.IsPotentiallyCrystalline`,
  `PotentiallySemistableModule.frobEquiv`, `PotentiallySemistableModule.toWDRep`.
* `inertialPartChar`, `galInertialChar`, `modularHodgeFiltration`, `diagFrobEquiv`,
  `principalSeriesDpst`, `IsCarayolSaitoCompatible`.
* `padicUnitsToZModPow`, `padicDirichletChar`, `cyclicUnitChar`, `quadCharMod3`, `quadCharMod5`,
  `padicFiveSqrtNegOne`, `quarticCharMod5`, `complexZetaThree`, `cubicCharMod9`.

## Main results

* `principalSeriesDpst_isPotentiallyCrystalline`, `principalSeriesDpst_frob_charpoly`,
  `principalSeriesDpstToWDRepIso`, `newtonEndpoint_principalSeriesDpst`,
  `isWeaklyAdmissible_principalSeriesDpst`, `isCarayolSaitoCompatible_principalSeriesDpst`.
* `ker_padicUnitsToZModPow`, `unitFiltration_le_ker_padicDirichletChar_iff`,
  `relIndex_inertialKernelUnits_padicDirichletChar`.
* `ramifiedPrincipalSeries_p3_k2`, `ramifiedPrincipalSeries_p3_k2_wild`,
  `ramifiedPrincipalSeries_p3_k3`, `ramifiedPrincipalSeries_p5_k2`,
  `ramifiedPrincipalSeries_p5_k3`, `steinberg_not_potentiallyCrystalline`,
  `properSubextension_fails_inertialTrivialization`.

## References

* H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de
  Hilbert*, Ann. Sci. Éc. Norm. Supér. (4) **19** (1986), 409--468.
* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*,
  Astérisque **223** (1994), 321--347.
* T. Saito, *Modular forms and $p$-adic Hodge theory*, Invent. Math. **129** (1997), 607--620.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*,
  Astérisque **295** (2004), 117--290.

## Tags

potentially crystalline, filtered phi-N module, weak admissibility, Carayol-Saito compatibility,
Weil-Deligne representation, ramified principal series, Kato Euler system
-/

public noncomputable section

open Polynomial ValuativeRel IsNonarchimedeanLocalField
open TauCeti TauCeti.ClassFieldTheory
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction
open scoped TensorProduct PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction

namespace PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves

/-! ### 1. Potentially Crystalline Dieudonné Module $D_{\mathrm{pst}}$ & Carayol--Saito Match -/

section PotentiallyCrystallineDieudonne

/-- A **filtered $(\varphi, N, G)$-module** (potentially semistable Dieudonné module) carrying a
`FilteredPhiNModule` and a commuting $K_0$-linear Galois action of $G$ on $D$. -/
structure PotentiallySemistableModule (p : ℕ) (K₀ : Type*) [Field K₀] (σ : K₀ ≃+* K₀)
    (K : Type*) [Field K] [Algebra K₀ K] (G : Type*) [Group G]
    (D : Type*) [AddCommGroup D] [Module K₀ D] where
  /-- Underlying filtered $(\varphi, N)$-module. -/
  phiN : FilteredPhiNModule p K₀ σ K D
  /-- Commuting $K_0$-linear Galois action on $D$. -/
  galoisAction : G →* (D ≃ₗ[K₀] D)
  /-- Commutation with $\varphi$. -/
  galois_comm_frobenius : ∀ (g : G) (x : D),
    galoisAction g (phiN.frobenius x) = phiN.frobenius (galoisAction g x)
  /-- Commutation with $N$. -/
  galois_comm_monodromy : ∀ (g : G) (x : D),
    galoisAction g (phiN.monodromy x) = phiN.monodromy (galoisAction g x)

namespace PotentiallySemistableModule

/-- Potential crystallinity: the monodromy operator $N$ vanishes identically. -/
@[expose] def IsPotentiallyCrystalline {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
    {K : Type*} [Field K] [Algebra K₀ K] {G : Type*} [Group G]
    {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : PotentiallySemistableModule p K₀ σ K G D) : Prop :=
  M.phiN.monodromy = 0

/-- When $\sigma = \mathrm{id}_E$, view $\varphi$ as an $E$-linear automorphism `D ≃ₗ[E] D`. -/
@[expose] def frobEquiv {p : ℕ} {E : Type*} [Field E] {G : Type*} [Group G]
    {D : Type*} [AddCommGroup D] [Module E D]
    (M : PotentiallySemistableModule p E (RingEquiv.refl E) E G D) : D ≃ₗ[E] D where
  toFun := M.phiN.frobenius
  invFun := M.phiN.frobenius.symm
  left_inv := M.phiN.frobenius.left_inv
  right_inv := M.phiN.frobenius.right_inv
  map_add' := M.phiN.frobenius.map_add'
  map_smul' := M.phiN.frobenius.map_smul'

/-- Evaluation of `frobEquiv` agrees with `phiN.frobenius`. -/
@[simp] theorem frobEquiv_apply {p : ℕ} {E : Type*} [Field E] {G : Type*} [Group G]
    {D : Type*} [AddCommGroup D] [Module E D]
    (M : PotentiallySemistableModule p E (RingEquiv.refl E) E G D) (x : D) :
    M.frobEquiv x = M.phiN.frobenius x := rfl

/-- **Fontaine's functor $\mathrm{WD}(D_{\mathrm{pst}})$**: sends a filtered
$(\varphi, N, \mathrm{Gal}(L/K))$-module with $\sigma = \mathrm{id}_E$ and $q_K = p$ to a
Weil--Deligne representation via $\rho_{\mathrm{WD}}(w) = \varphi^{-\deg_K(w)} \circ
\rho_{\mathrm{Gal}}(w|_L)$. -/
@[expose] def toWDRep {p : ℕ} {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (hpq : Nat.card 𝓀[K] = p)
    {E : Type*} [Field E] [CharZero E]
    (V : OpenNormalSubgroup (AbsoluteGaloisGroup K))
    {D : Type*} [AddCommGroup D] [Module E D]
    (M : PotentiallySemistableModule p E (RingEquiv.refl E) E Gal(classField K V/K) D) :
    WDRep E (residueWeilNormChar K E) D where
  rho :=
    { toFun w := M.frobEquiv ^ (-(weilDegree K w).toAdd) *
        M.galoisAction (weilRestrictToClassField V w)
      map_one' := by simp
      map_mul' w₁ w₂ := by
        have hcomm : ∀ (n : ℤ) (g : Gal(classField K V/K)),
            Commute (M.galoisAction g) (M.frobEquiv ^ n) := fun n g ↦
          Commute.zpow_right
            (show Commute (M.galoisAction g) M.frobEquiv from
              LinearEquiv.ext fun x ↦ M.galois_comm_frobenius g x) n
        simp only [map_mul, toAdd_mul, neg_add, zpow_add]
        rw [mul_assoc, ← mul_assoc (M.frobEquiv ^ (-(weilDegree K w₂).toAdd)),
          (hcomm (-(weilDegree K w₂).toAdd) (weilRestrictToClassField V w₁)).symm.eq,
          mul_assoc, ← mul_assoc] }
  monodromy := M.phiN.monodromy
  comm_monodromy w := by
    have hq0 : (p : E) ≠ 0 := by rw [← hpq]; exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hpow : ∀ (e : D ≃ₗ[E] D) (c : E),
        (∀ x, e (M.phiN.monodromy x) = c • M.phiN.monodromy (e x)) →
        ∀ (n : ℕ) (x : D),
          (e ^ n) (M.phiN.monodromy x) = (c ^ n) • M.phiN.monodromy ((e ^ n) x) :=
      fun e c h n ↦ by
        induction n with
        | zero => intro x; simp
        | succ n ih =>
          intro x
          rw [pow_succ', mul_apply_eq_comp, ih, map_smul, h, smul_smul, pow_succ,
            mul_apply_eq_comp]
    have hzpow : ∀ (m : ℤ) (x : D),
        (M.frobEquiv ^ (-m)) (M.phiN.monodromy x) =
          ((p : E) ^ m) • M.phiN.monodromy ((M.frobEquiv ^ (-m)) x) := fun m x ↦ by
      cases m with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, zpow_neg, zpow_natCast, ← inv_pow, zpow_natCast]
        exact hpow M.frobEquiv⁻¹ (p : E) (fun y ↦ by
          have h : M.phiN.monodromy y =
              (p : E) • M.frobEquiv (M.phiN.monodromy (M.frobEquiv.symm y)) := by
            have h0 := M.phiN.monodromy_frobenius (M.frobEquiv.symm y)
            have hap : M.phiN.frobenius (M.frobEquiv.symm y) = y := M.frobEquiv.apply_symm_apply y
            rwa [hap] at h0
          have h' := congrArg M.frobEquiv.symm h
          rw [map_smul, M.frobEquiv.symm_apply_apply] at h'
          exact h') n x
      | negSucc n =>
        rw [Int.negSucc_eq, neg_neg,
          show (↑n + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
          zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
        exact hpow M.frobEquiv (p : E)⁻¹ (fun y ↦ by
          have h := congrArg (fun v : D ↦ (p : E)⁻¹ • v) (M.phiN.monodromy_frobenius y)
          rw [smul_smul, inv_mul_cancel₀ hq0, one_smul] at h; exact h.symm) (n + 1) x
    ext x
    change (M.frobEquiv ^ (-(weilDegree K w).toAdd))
        (M.galoisAction (weilRestrictToClassField V w) (M.phiN.monodromy x)) =
      (residueWeilNormChar K E w : E) • M.phiN.monodromy
        ((M.frobEquiv ^ (-(weilDegree K w).toAdd))
          (M.galoisAction (weilRestrictToClassField V w) x))
    rw [M.galois_comm_monodromy, hzpow,
      show (residueWeilNormChar K E w : E) = (p : E) ^ (weilDegree K w).toAdd by
        rw [residueWeilNormChar_apply, hpq]]
  nilpotent_monodromy := M.phiN.monodromy_nilpotent

end PotentiallySemistableModule

section ModularHodgeFiltration

/-- Weight-$k$ Hodge filtration on $E \otimes_E (E \times E)$ with jumps at $\{0, k - 1\}$ and
holomorphic line $\mathrm{span}_E \{1 \otimes (1, 1)\}$. -/
@[expose] def modularHodgeFiltration (E : Type*) [Field E] (k : ℕ) :
    ℤ → Submodule E (E ⊗[E] (E × E)) := fun i ↦
  if i ≤ 0 then ⊤
  else if i ≤ (k - 1 : ℤ) then Submodule.span E {(1 : E) ⊗ₜ[E] ((1 : E), (1 : E))}
  else ⊥

private def modularHodgeBasis (E : Type*) [Field E] : Module.Basis (Fin 2) E (E ⊗[E] (E × E)) :=
  Module.Basis.ofEquivFun
    { toFun z := let p := TensorProduct.lid E (E × E) z; ![p.1 - p.2, p.2]
      invFun v := (1 : E) ⊗ₜ[E] (v 0 + v 1, v 1)
      left_inv z := by
        have hlin : (1 : E) ⊗ₜ[E] ((TensorProduct.lid E (E × E) z).1 -
            (TensorProduct.lid E (E × E) z).2 + (TensorProduct.lid E (E × E) z).2,
            (TensorProduct.lid E (E × E) z).2) =
            (TensorProduct.lid E (E × E)).symm (TensorProduct.lid E (E × E) z) := by
          rw [sub_add_cancel]; rfl
        exact hlin.trans (LinearEquiv.symm_apply_apply _ z)
      right_inv v := by ext i; fin_cases i <;> simp
      map_add' x y := by ext i; fin_cases i <;> simp [sub_add_sub_comm]
      map_smul' a x := by ext i; fin_cases i <;> simp [mul_sub] }

/-- `modularHodgeFiltration E k` ($k \ge 2$) is exhaustive, separated, and decreasing, with exact
Hodge endpoint $t_H = k - 1$. -/
theorem modularHodgeFiltration_esd_and_endpoint (E : Type*) [Field E] {k : ℕ} (hk : 2 ≤ k) :
    Submodule.IsExhaustiveSeparatedDecreasing (modularHodgeFiltration E k) ∧
    Submodule.hodgeEndpoint (modularHodgeFiltration E k) = (k : ℤ) - 1 := by
  have had : Submodule.IsAdaptedZBasis (modularHodgeFiltration E k) (modularHodgeBasis E)
      ![(0 : ℤ), (k : ℤ) - 1] := fun i ↦ by
    have hb1 : modularHodgeBasis E 1 = (1 : E) ⊗ₜ[E] ((1 : E), (1 : E)) := by
      apply (modularHodgeBasis E).repr.injective
      ext s
      rw [(modularHodgeBasis E).repr_self]
      fin_cases s
      · simp only [Fin.zero_eta, Fin.isValue, Finsupp.single_apply,
          show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        change (0 : E) = (TensorProduct.lid E (E × E) ((1 : E) ⊗ₜ[E] ((1 : E), (1 : E)))).1 -
          (TensorProduct.lid E (E × E) ((1 : E) ⊗ₜ[E] ((1 : E), (1 : E)))).2
        simp
      · simp only [Fin.mk_one, Fin.isValue, Finsupp.single_eq_same]
        change (1 : E) = (TensorProduct.lid E (E × E) ((1 : E) ⊗ₜ[E] ((1 : E), (1 : E)))).2
        simp
    rw [modularHodgeFiltration]
    by_cases hi0 : i ≤ 0
    · simp only [hi0, ↓reduceIte]
      rw [show {s : Fin 2 | i ≤ ![(0 : ℤ), (k : ℤ) - 1] s} = Set.univ by
            ext s; fin_cases s
            · simp [hi0]
            · simp; omega,
          Set.image_univ, (modularHodgeBasis E).span_eq]
    · simp only [hi0, ↓reduceIte]
      by_cases hik : i ≤ (k : ℤ) - 1
      · have hik' : i ≤ (k - 1 : ℤ) := by omega
        simp only [hik', ↓reduceIte]
        rw [show {s : Fin 2 | i ≤ ![(0 : ℤ), (k : ℤ) - 1] s} = {1} by
              ext s; fin_cases s <;> simp [hi0, hik],
            Set.image_singleton, hb1]
      · have hik' : ¬ i ≤ (k - 1 : ℤ) := by omega
        simp only [hik', ↓reduceIte]
        rw [show {s : Fin 2 | i ≤ ![(0 : ℤ), (k : ℤ) - 1] s} = ∅ by
              ext s; fin_cases s <;> simp [hi0, hik],
            Set.image_empty, Submodule.span_empty]
  refine ⟨had.isExhaustiveSeparatedDecreasing, ?_⟩
  rw [had.hodgeEndpoint_eq_sum, Fin.sum_univ_two]; simp

end ModularHodgeFiltration

section ExplicitPrincipalSeriesDpst

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {E : Type*} [Field E]

/-- Inertial factor $\chi_{\mathrm{inert}}(x) = \chi(x \varpi^{-v_K(x)})$ relative to $\varpi$. -/
@[expose] def inertialPartChar {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    (χ : Kˣ →* Eˣ) : Kˣ →* Eˣ :=
  (χ.comp (unitFiltration K 0).subtype).comp
    ((MonoidHom.snd (Multiplicative ℤ) (unitFiltration K 0)).comp
      (unitsEquivIntProd K ϖ hϖ).toMonoidHom)

/-- On units $u \in U(K, 0)$, `inertialPartChar hϖ χ u = χ u`. -/
theorem inertialPartChar_apply_of_mem_zero {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (χ : Kˣ →* Eˣ) {u : Kˣ}
    (hu : u ∈ unitFiltration K 0) : inertialPartChar hϖ χ u = χ u := by
  have h1 : unitsEquivIntProd K ϖ hϖ u = (1, ⟨u, hu⟩) := by
    rw [← ContinuousMulEquiv.eq_symm_apply]; simp [unitsEquivIntProd_symm_apply]
  change χ ((unitsEquivIntProd K ϖ hϖ u).2 : Kˣ) = χ u
  rw [h1]

/-- On the uniformizer $\varpi$, `inertialPartChar hϖ χ ϖ = 1`. -/
@[simp] theorem inertialPartChar_uniformizer {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    (χ : Kˣ →* Eˣ) : inertialPartChar hϖ χ ϖ = 1 := by
  have h1 : unitsEquivIntProd K ϖ hϖ ϖ = (Multiplicative.ofAdd 1, 1) := by
    rw [← ContinuousMulEquiv.eq_symm_apply]; simp [unitsEquivIntProd_symm_apply]
  change χ ((unitsEquivIntProd K ϖ hϖ ϖ).2 : Kˣ) = 1
  rw [h1]; simp

/-- Factorization $\chi(x) = \chi(\varpi^{-1})^{-v_K(x)} \cdot \chi_{\mathrm{inert}}(x)$. -/
theorem char_eq_frob_zpow_mul_inertialPartChar {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (χ : Kˣ →* Eˣ) (x : Kˣ) :
    χ x = (χ ϖ⁻¹) ^ (-(normalizedValuation K x).toAdd) * inertialPartChar hϖ χ x := by
  set pr := unitsEquivIntProd K ϖ hϖ x with hpr
  have hx : x = ϖ ^ pr.1.toAdd * (pr.2 : Kˣ) := by
    have hs := (unitsEquivIntProd K ϖ hϖ).symm_apply_apply x
    rw [← hpr, unitsEquivIntProd_symm_apply] at hs
    exact hs.symm
  have hval : normalizedValuation K x = pr.1 := by
    rw [hx, map_mul, map_zpow, hϖ, (ker_normalizedValuation K).ge pr.2.2, mul_one,
      ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
    exact ofAdd_toAdd pr.1
  have hpow : (χ ϖ⁻¹) ^ (-pr.1.toAdd) = χ (ϖ ^ pr.1.toAdd) := by
    rw [map_inv, map_zpow, inv_zpow, zpow_neg, inv_inv]
  rw [hval, hpow]
  change χ x = χ (ϖ ^ pr.1.toAdd) * χ (pr.2 : Kˣ)
  rw [← map_mul, ← hx]

variable [CharZero K]

/-- Descent of the inertial factor of $\chi$ (with $U_b \le \ker\chi$) to
$\mathrm{Gal}(K_b / K)$. -/
def galInertialChar {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂)
    (χ : Kˣ →* Eˣ) (hker : inertialKernelUnits χ₁ χ₂ ≤ χ.ker) :
    Gal(inertialTrivField hϖ h₁ h₂/K) →* Eˣ :=
  (QuotientGroup.lift (inertialTrivNormSubgroup hϖ h₁ h₂).1.toSubgroup
    (inertialPartChar hϖ χ) fun x hx ↦ by
      obtain ⟨u, hu, _, ⟨m, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
      rw [MonoidHom.mem_ker, map_mul, map_zpow,
        inertialPartChar_apply_of_mem_zero hϖ χ hu.2,
        inertialPartChar_uniformizer hϖ χ, one_zpow, mul_one]
      exact hker hu).comp (galoisEquivInertialTrivField hϖ h₁ h₂).symm.toMonoidHom

/-- Evaluation of `galInertialChar` on `weilRestrictToClassField` recovers `inertialPartChar`. -/
theorem galInertialChar_weilRestrict {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂)
    (χ : Kˣ →* Eˣ) (hker : inertialKernelUnits χ₁ χ₂ ≤ χ.ker)
    {w : WeilGroup K} {x : Kˣ}
    (hw : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K x) :
    galInertialChar hϖ h₁ h₂ χ hker
        (weilRestrictToClassField (inertialTrivLayer hϖ h₁ h₂).1 w) =
      inertialPartChar hϖ χ x := by
  have hres : weilRestrictToClassField (inertialTrivLayer hϖ h₁ h₂).1 w =
      galoisEquivInertialTrivField hϖ h₁ h₂ (QuotientGroup.mk x) :=
    weilRestrictToClassField_eq_galEquiv_artin (inertialTrivNormSubgroup hϖ h₁ h₂) hw
  rw [hres]
  unfold galInertialChar
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    QuotientGroup.lift_mk]

/-- Diagonal Frobenius automorphism $(x, y) \mapsto (\alpha_1 x, \alpha_2 y)$ on $E \times E$. -/
@[expose] def diagFrobEquiv (α₁ α₂ : Eˣ) :
    (E × E) ≃ₛₗ[(RingEquiv.refl E).toRingHom] (E × E) where
  toFun p := ((α₁ : E) * p.1, (α₂ : E) * p.2)
  invFun p := ((α₁⁻¹ : Eˣ) * p.1, (α₂⁻¹ : Eˣ) * p.2)
  left_inv _ := Prod.ext (by simp) (by simp)
  right_inv _ := Prod.ext (by simp) (by simp)
  map_add' _ _ := Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' _ _ := Prod.ext (by simp [mul_left_comm]) (by simp [mul_left_comm])

/-- **The potentially crystalline Dieudonné module $D_{\mathrm{pst}}(V_{f,\mathfrak{p}}^*)$**
over $K_b / K$: 2-dimensional over $E$ with $\varphi = \mathrm{diag}(\chi_1(\varpi^{-1}),
\chi_2(\varpi^{-1}))$, $N = 0$, Hodge--Tate weights $\{0, k - 1\}$, and $\mathrm{Gal}(K_b/K)$
acting by the inertial factors of $\chi_1 \oplus \chi_2$. -/
@[expose] def principalSeriesDpst (p k : ℕ) (hk : 2 ≤ k)
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    PotentiallySemistableModule p E (RingEquiv.refl E) E
      Gal(inertialTrivField hϖ h₁ h₂/K) (E × E) where
  phiN :=
    { frobenius := diagFrobEquiv (χ₁ ϖ⁻¹) (χ₂ ϖ⁻¹)
      monodromy := 0
      filtration := modularHodgeFiltration E k
      monodromy_nilpotent := IsNilpotent.zero
      monodromy_frobenius _ := by
        change (0 : E × E) = (p : E) • (diagFrobEquiv (χ₁ ϖ⁻¹) (χ₂ ϖ⁻¹) 0)
        rw [(diagFrobEquiv (χ₁ ϖ⁻¹) (χ₂ ϖ⁻¹)).map_zero, smul_zero]
      filtration_exhaustiveSeparatedDecreasing :=
        (modularHodgeFiltration_esd_and_endpoint E hk).1 }
  galoisAction :=
    { toFun g :=
        LinearEquiv.prodCongr
          (LinearEquiv.smulOfUnit
            (galInertialChar hϖ h₁ h₂ χ₁ (inf_le_left.trans inf_le_left) g))
          (LinearEquiv.smulOfUnit
            (galInertialChar hϖ h₁ h₂ χ₂ (inf_le_left.trans inf_le_right) g))
      map_one' := by ext ⟨_, _⟩ <;> simp [LinearEquiv.smulOfUnit]
      map_mul' _ _ := by
        ext ⟨_, _⟩ <;> simp [LinearEquiv.smulOfUnit, Units.smul_def, mul_assoc] }
  galois_comm_frobenius g x := by
    apply Prod.ext
    · change (galInertialChar hϖ h₁ h₂ χ₁ _ g : E) * ((χ₁ ϖ⁻¹ : E) * x.1) =
        (χ₁ ϖ⁻¹ : E) * ((galInertialChar hϖ h₁ h₂ χ₁ _ g : E) * x.1)
      ring
    · change (galInertialChar hϖ h₁ h₂ χ₂ _ g : E) * ((χ₂ ϖ⁻¹ : E) * x.2) =
        (χ₂ ϖ⁻¹ : E) * ((galInertialChar hϖ h₁ h₂ χ₂ _ g : E) * x.2)
      ring
  galois_comm_monodromy _ _ := by simp

/-- $D_{\mathrm{pst}}$ is potentially crystalline ($N = 0$). -/
theorem principalSeriesDpst_isPotentiallyCrystalline (p k : ℕ) (hk : 2 ≤ k)
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    (principalSeriesDpst p k hk hϖ h₁ h₂).IsPotentiallyCrystalline := rfl

/-- **Frobenius eigenvalues**: $\varphi$ on $D_{\mathrm{pst}}$ has characteristic polynomial
$(X - \chi_1(\varpi^{-1}))(X - \chi_2(\varpi^{-1}))$ and determinant $\chi_1(\varpi^{-1})
\chi_2(\varpi^{-1})$. -/
theorem principalSeriesDpst_frob_charpoly (p k : ℕ) (hk : 2 ≤ k)
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    ((principalSeriesDpst p k hk hϖ h₁ h₂).frobEquiv : Module.End E (E × E)).charpoly =
      (X - C (χ₁ ϖ⁻¹ : E)) * (X - C (χ₂ ϖ⁻¹ : E)) ∧
    LinearMap.det ((principalSeriesDpst p k hk hϖ h₁ h₂).frobEquiv : Module.End E (E × E)) =
      (χ₁ ϖ⁻¹ : E) * (χ₂ ϖ⁻¹ : E) :=
  let h := diag2_det_and_charpoly
    ((principalSeriesDpst p k hk hϖ h₁ h₂).frobEquiv : Module.End E (E × E))
    (χ₁ ϖ⁻¹ : E) (χ₂ ϖ⁻¹ : E) fun _ ↦ rfl
  ⟨h.2, h.1⟩

/-- **Fontaine Weil--Deligne recovery**: `toWDRep` on `principalSeriesDpst` recovers
`principalSeriesWD K E χ₁ χ₂` via a canonical `WDIso`. -/
def principalSeriesDpstToWDRepIso [CharZero E] (p k : ℕ) (hk : 2 ≤ k)
    (hpq : Nat.card 𝓀[K] = p) {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    WDIso
      ((principalSeriesDpst p k hk hϖ h₁ h₂).toWDRep hpq (inertialTrivLayer hϖ h₁ h₂).1)
      (principalSeriesWD K E χ₁ χ₂) where
  toLinearEquiv := LinearEquiv.refl E (E × E)
  map_rho w v := by
    let x : Kˣ := (localWeilArtinEquiv K).symm (QuotientGroup.mk w)
    have hwx : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
        localWeilArtinEquiv K x := ((localWeilArtinEquiv K).apply_symm_apply _).symm
    have hdeg : weilDegree K w = normalizedValuation K x := by
      rw [← weilDegreeAbelianization_mk K w, hwx, localWeilArtinEquiv_apply,
        weilDegreeAbelianization_weilArtinMap]
    let f : (E × E) ≃ₗ[E] (E × E) := (principalSeriesDpst p k hk hϖ h₁ h₂).frobEquiv
    have hpow_nat : ∀ (g : (E × E) ≃ₗ[E] (E × E)) (α₁ α₂ : Eˣ),
        (∀ a b, g (a, b) = ((α₁ : E) * a, (α₂ : E) * b)) → ∀ (m : ℕ) (a b : E),
          (g ^ m) (a, b) = (((α₁ ^ m : Eˣ) : E) * a, ((α₂ ^ m : Eˣ) : E) * b) :=
      fun g α₁ α₂ hg m ↦ by
        induction m with
        | zero => intro _ _; simp
        | succ m ih =>
          intro a b; rw [pow_succ', mul_apply_eq_comp, ih, hg]
          ext <;> simp [pow_succ', mul_assoc]
    have hpow : ∀ (n : ℤ) (a b : E), (f ^ n) (a, b) =
        (((χ₁ ϖ⁻¹ ^ n : Eˣ) : E) * a, ((χ₂ ϖ⁻¹ ^ n : Eˣ) : E) * b) :=
      fun n a b ↦ by
        cases n with
        | ofNat m =>
          rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
          exact hpow_nat f (χ₁ ϖ⁻¹) (χ₂ ϖ⁻¹) (fun _ _ ↦ rfl) m a b
        | negSucc m =>
          have hcast : (-(↑m + 1) : ℤ) = -((m + 1 : ℕ) : ℤ) := by push_cast; rfl
          rw [Int.negSucc_eq, hcast, zpow_neg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
            zpow_natCast, ← inv_pow, ← inv_pow, ← inv_pow]
          exact hpow_nat f⁻¹ (χ₁ ϖ⁻¹)⁻¹ (χ₂ ϖ⁻¹)⁻¹
            (fun _ _ ↦ rfl) (m + 1) a b
    have hgl :=
      galInertialChar_weilRestrict hϖ h₁ h₂ χ₁ (inf_le_left.trans inf_le_left) hwx
    have hgr :=
      galInertialChar_weilRestrict hϖ h₁ h₂ χ₂ (inf_le_left.trans inf_le_right) hwx
    change (f ^ (-(weilDegree K w).toAdd))
        ((galInertialChar hϖ h₁ h₂ χ₁ (inf_le_left.trans inf_le_left)
            (weilRestrictToClassField (inertialTrivLayer hϖ h₁ h₂).1 w) : E) * v.1,
         (galInertialChar hϖ h₁ h₂ χ₂ (inf_le_left.trans inf_le_right)
            (weilRestrictToClassField (inertialTrivLayer hϖ h₁ h₂).1 w) : E) * v.2) =
      ((weilCharOfUnitChar K χ₁ w : E) * v.1, (weilCharOfUnitChar K χ₂ w : E) * v.2)
    rw [hgl, hgr, hpow, hdeg, weilCharOfUnitChar_apply_of_mk_eq K χ₁ hwx,
      weilCharOfUnitChar_apply_of_mk_eq K χ₂ hwx]
    apply Prod.ext
    · dsimp only
      rw [← mul_assoc, ← Units.val_mul, ← char_eq_frob_zpow_mul_inertialPartChar hϖ χ₁ x]
    · dsimp only
      rw [← mul_assoc, ← Units.val_mul, ← char_eq_frob_zpow_mul_inertialPartChar hϖ χ₂ x]
  map_monodromy _ := rfl

/-- Newton endpoint of `principalSeriesDpst` over $\mathbb{Q}_p$:
$t_N = v_p(\chi_1(\varpi^{-1})) + v_p(\chi_2(\varpi^{-1}))$. -/
theorem newtonEndpoint_principalSeriesDpst (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* ℚ_[p]ˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    (principalSeriesDpst p k hk hϖ h₁ h₂).phiN.newtonEndpoint (Padic.addValuation (p := p)) =
      (Padic.addValuation (p := p)).intVal (χ₁ ϖ⁻¹ : ℚ_[p]) +
        (Padic.addValuation (p := p)).intVal (χ₂ ϖ⁻¹ : ℚ_[p]) := by
  rw [FilteredPhiNModule.newtonEndpoint_def,
    LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id _) (diag2Basis ℚ_[p]),
    Module.Basis.newtonEndpoint_def]
  have hmat : (diag2Basis ℚ_[p]).semilinearToMatrix
      (principalSeriesDpst p k hk hϖ h₁ h₂).phiN.frobenius.toLinearMap =
      Matrix.diagonal ![(χ₁ ϖ⁻¹ : ℚ_[p]), (χ₂ ϖ⁻¹ : ℚ_[p])] := by
    ext i j; rw [Module.Basis.semilinearToMatrix_apply]; fin_cases i <;> fin_cases j
    · change ((diagFrobEquiv (χ₁ ϖ⁻¹) (χ₂ ϖ⁻¹)) (diag2Basis ℚ_[p] 0)).1 = _
      rw [diag2Basis_zero]; change (χ₁ ϖ⁻¹ : ℚ_[p]) * 1 = _; simp
    · change ((diagFrobEquiv (χ₁ ϖ⁻¹) (χ₂ ϖ⁻¹)) (diag2Basis ℚ_[p] 1)).1 = 0
      rw [diag2Basis_one]; change (χ₁ ϖ⁻¹ : ℚ_[p]) * 0 = 0; simp
    · change ((diagFrobEquiv (χ₁ ϖ⁻¹) (χ₂ ϖ⁻¹)) (diag2Basis ℚ_[p] 0)).2 = 0
      rw [diag2Basis_zero]; change (χ₂ ϖ⁻¹ : ℚ_[p]) * 0 = 0; simp
    · change ((diagFrobEquiv (χ₁ ϖ⁻¹) (χ₂ ϖ⁻¹)) (diag2Basis ℚ_[p] 1)).2 = _
      rw [diag2Basis_one]; change (χ₂ ϖ⁻¹ : ℚ_[p]) * 1 = _; simp
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
  exact (Padic.addValuation (p := p)).intVal_mul_of_ne_zero
    (χ₁ ϖ⁻¹).ne_zero (χ₂ ϖ⁻¹).ne_zero

/-- **Weak admissibility theorem**: when the Frobenius eigenvalues are distinct with nonnegative
$p$-adic valuations summing to $k - 1$, `principalSeriesDpst` is weakly admissible over
$\mathbb{Q}_p$. -/
theorem isWeaklyAdmissible_principalSeriesDpst (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k)
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* ℚ_[p]ˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂)
    (hne : (χ₁ ϖ⁻¹ : ℚ_[p]) ≠ (χ₂ ϖ⁻¹ : ℚ_[p]))
    (hv₁ : 0 ≤ (Padic.addValuation (p := p)).intVal (χ₁ ϖ⁻¹ : ℚ_[p]))
    (hv₂ : 0 ≤ (Padic.addValuation (p := p)).intVal (χ₂ ϖ⁻¹ : ℚ_[p]))
    (hsum : (Padic.addValuation (p := p)).intVal (χ₁ ϖ⁻¹ : ℚ_[p]) +
      (Padic.addValuation (p := p)).intVal (χ₂ ϖ⁻¹ : ℚ_[p]) = (k : ℤ) - 1) :
    (principalSeriesDpst p k hk hϖ h₁ h₂).phiN.IsWeaklyAdmissible
      (Padic.addValuation (p := p)) := by
  let M := (principalSeriesDpst p k hk hϖ h₁ h₂).phiN
  let v := Padic.addValuation (p := p)
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff]
  have htop_eq : M.newtonEndpoint v = M.hodgeEndpoint := by
    rw [newtonEndpoint_principalSeriesDpst p k hk hϖ h₁ h₂, hsum,
      FilteredPhiNModule.hodgeEndpoint_def]
    exact (modularHodgeFiltration_esd_and_endpoint ℚ_[p] hk).2.symm
  refine ⟨htop_eq, fun D' hD' ↦ ?_⟩
  have hdim_le : Module.finrank ℚ_[p] D' ≤ 2 := by
    have h := Submodule.finrank_le D'; rwa [Module.finrank_prod, Module.finrank_self] at h
  rcases Nat.lt_or_eq_of_le hdim_le with hlt | heq2
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt1 | heq1
    · have : Subsingleton D' := Module.finrank_zero_iff.mp (Nat.lt_one_iff.mp hlt1)
      have : Subsingleton (ℚ_[p] ⊗[ℚ_[p]] D') :=
        (TensorProduct.lid ℚ_[p] D').toEquiv.subsingleton
      have hH0 : (M.subobject D' hD').hodgeEndpoint = 0 := by
        rw [FilteredPhiNModule.hodgeEndpoint_def,
          show (M.subobject D' hD').filtration =
            Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] D') 0 from
            funext fun _ ↦ Submodule.ext fun x ↦ by simp [Subsingleton.elim x 0],
          Submodule.hodgeEndpoint_stepZFiltration]
        simp [Module.finrank_zero_of_subsingleton]
      have hN0 : (M.subobject D' hD').newtonEndpoint v = 0 := by
        rw [FilteredPhiNModule.newtonEndpoint_def,
          LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id v)
            (Module.Basis.ofVectorSpace ℚ_[p] D'), Module.Basis.newtonEndpoint_def]
        have : IsEmpty (Module.Basis.ofVectorSpaceIndex ℚ_[p] D') := by
          by_contra hne_idx; rw [not_isEmpty_iff] at hne_idx; obtain ⟨i⟩ := hne_idx
          exact (Module.Basis.ofVectorSpace ℚ_[p] D').ne_zero i (Subsingleton.elim _ _)
        simp
      rw [hH0, hN0]
    · obtain ⟨w, hwD', hw0⟩ : ∃ w ∈ D', w ≠ 0 :=
        Submodule.exists_mem_ne_zero_of_ne_bot fun h ↦ by rw [h, finrank_bot] at heq1; omega
      have hspan : Submodule.span ℚ_[p] {w} = D' :=
        Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwD'))
          (by rw [finrank_span_singleton hw0, heq1])
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hD'.1 w hwD')
      have hc1 : c * w.1 = (χ₁ ϖ⁻¹ : ℚ_[p]) * w.1 := congrArg Prod.fst hc
      have hc2 : c * w.2 = (χ₂ ϖ⁻¹ : ℚ_[p]) * w.2 := congrArg Prod.snd hc
      have hcases : w.2 = 0 ∨ w.1 = 0 := by
        by_contra hboth; push Not at hboth
        exact hne ((mul_right_cancel₀ hboth.2 hc1).symm.trans (mul_right_cancel₀ hboth.1 hc2))
      have h11_not : ((1 : ℚ_[p]), (1 : ℚ_[p])) ∉ D' := fun hmem ↦ by
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hspan.symm ▸ hmem)
        rcases hcases with hw2 | hw1
        · exact (zero_ne_one (α := ℚ_[p])) (by simpa [hw2] using congrArg Prod.snd ha)
        · exact (zero_ne_one (α := ℚ_[p])) (by simpa [hw1] using congrArg Prod.fst ha)
      have hfil0 : (M.subobject D' hD').filtration =
          Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] D') 0 := by
        funext i
        rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
          Submodule.stepZFiltration_apply]
        change (modularHodgeFiltration ℚ_[p] k i).comap (D'.subtype.baseChange ℚ_[p]) = _
        rw [modularHodgeFiltration]
        by_cases hi0 : i ≤ 0
        · simp only [hi0, ↓reduceIte, Submodule.comap_top]
        · simp only [hi0, ↓reduceIte, eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
          obtain ⟨y, rfl⟩ : ∃ y : D', (1 : ℚ_[p]) ⊗ₜ[ℚ_[p]] y = z :=
            ⟨TensorProduct.lid ℚ_[p] D' z, (TensorProduct.lid ℚ_[p] D').symm_apply_apply z⟩
          rw [Submodule.mem_comap, LinearMap.baseChange_tmul] at hz
          by_cases hik : i ≤ (k - 1 : ℤ)
          · simp only [hik, ↓reduceIte] at hz
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
            have hly : r • ((1 : ℚ_[p]), (1 : ℚ_[p])) = (y : ℚ_[p] × ℚ_[p]) := by
              simpa [TensorProduct.lid_tmul] using
                congrArg (TensorProduct.lid ℚ_[p] (ℚ_[p] × ℚ_[p])) hr
            by_cases hr0 : r = 0
            · subst hr0; simp only [zero_smul] at hly
              rw [show y = 0 from Subtype.ext hly.symm, TensorProduct.tmul_zero]
            · have hmem11 :
                  ((1 : ℚ_[p]), (1 : ℚ_[p])) = r⁻¹ • (y : ℚ_[p] × ℚ_[p]) := by
                rw [← hly, smul_smul, inv_mul_cancel₀ hr0, one_smul]
              exact absurd (hmem11 ▸ D'.smul_mem r⁻¹ y.2) h11_not
          · simp only [hik, ↓reduceIte, Submodule.mem_bot] at hz
            have hly : (y : ℚ_[p] × ℚ_[p]) = 0 := by
              simpa [TensorProduct.lid_tmul] using
                congrArg (TensorProduct.lid ℚ_[p] (ℚ_[p] × ℚ_[p])) hz
            rw [show y = 0 from Subtype.ext hly, TensorProduct.tmul_zero]
      have hH : (M.subobject D' hD').hodgeEndpoint = 0 := by
        rw [FilteredPhiNModule.hodgeEndpoint_def, hfil0, Submodule.hodgeEndpoint_stepZFiltration,
          zero_mul]
      let e1 : ℚ_[p] ≃ₗ[ℚ_[p]] D' :=
        LinearEquiv.ofBijective
          { toFun a := a • (⟨w, hwD'⟩ : D')
            map_add' a b := add_smul a b _
            map_smul' a b := mul_smul a b _ }
          ⟨fun a b hab ↦ by
            have h0 : (a - b) • w = 0 := by
              rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val hab
            exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw0),
           fun x ↦ by
            have hx' : (x : ℚ_[p] × ℚ_[p]) ∈ Submodule.span ℚ_[p] {w} := by
              rw [hspan]; exact x.2
            obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx'
            exact ⟨r, Subtype.ext hr⟩⟩
      let b1 : Module.Basis (Fin 1) ℚ_[p] D' := (Module.Basis.singleton (Fin 1) ℚ_[p]).map e1
      have hN : (M.subobject D' hD').newtonEndpoint v = v.intVal c := by
        rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.subobject_frobenius,
          LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id v) b1,
          Module.Basis.newtonEndpoint_def]
        have hmat1 : b1.semilinearToMatrix (M.restrictFrobenius D' hD').toLinearMap =
            Matrix.of fun (_ _ : Fin 1) ↦ c := by
          ext i j; fin_cases i; fin_cases j
          have hb0 : b1 0 = ⟨w, hwD'⟩ := by simp [b1, e1]
          have hfeq : M.restrictFrobenius D' hD' ⟨w, hwD'⟩ = c • b1 0 :=
            Subtype.ext (by rw [FilteredPhiNModule.coe_restrictFrobenius, hb0]; exact hc.symm)
          rw [Module.Basis.semilinearToMatrix_apply, Matrix.of_apply, LinearEquiv.coe_coe]
          change (b1.repr ((M.restrictFrobenius D' hD') (b1 0))) 0 = c
          rw [hb0, hfeq, map_smul, b1.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
            smul_eq_mul, mul_one]
        rw [hmat1, Matrix.det_fin_one, Matrix.of_apply]
      rw [hH, hN]
      rcases hcases with hw2 | hw1
      · rwa [mul_right_cancel₀ (fun h ↦ hw0 (Prod.ext h hw2)) hc1]
      · rwa [mul_right_cancel₀ (fun h ↦ hw0 (Prod.ext hw1 h)) hc2]
  · have hD'top : D' = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by rw [Module.finrank_prod, Module.finrank_self]; exact heq2)
    subst hD'top
    let e0 := Submodule.topEquiv (R := ℚ_[p]) (M := ℚ_[p] × ℚ_[p])
    let eT := TensorProduct.congr (LinearEquiv.refl ℚ_[p] ℚ_[p]) e0
    have hHeq : (M.subobject ⊤ hD').hodgeEndpoint = M.hodgeEndpoint := by
      have hbc : (⊤ : Submodule ℚ_[p] (ℚ_[p] × ℚ_[p])).subtype.baseChange ℚ_[p] =
          eT.toLinearMap := TensorProduct.ext' fun _ _ ↦ rfl
      rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.subobject_filtration,
        FilteredPhiNModule.hodgeEndpoint_def, hbc]
      exact Submodule.hodgeEndpoint_pullback_linearEquiv eT M.filtration
    have hNeq : (M.subobject ⊤ hD').newtonEndpoint v = M.newtonEndpoint v := by
      let b := (Module.finBasis ℚ_[p] (ℚ_[p] × ℚ_[p])).map e0.symm
      rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.subobject_frobenius,
        FilteredPhiNModule.newtonEndpoint_def,
        LinearEquiv.newtonEndpoint_eq_basis (AddValuation.isSigmaInvariant_id v) b,
        LinearEquiv.newtonEndpoint_def, Module.Basis.newtonEndpoint_def,
        Module.Basis.newtonEndpoint_def]
      congr 2
    rw [hHeq, hNeq, htop_eq]

/-- **Carayol--Saito inertial local--global compatibility** for a weight-$k$ ramified principal
series newform at $p \mid N$ (Li Regime 2). -/
@[expose] def IsCarayolSaitoCompatible (p N k condChi : ℕ) [Fact p.Prime]
    (a_p eps_p : E) (χ₁ χ₂ : ℚ_[p]ˣ →* Eˣ) [CharZero E]
    (h₁ : IsSmoothUnitChar ℚ_[p] χ₁) (h₂ : IsSmoothUnitChar ℚ_[p] χ₂)
    (D_pst : PotentiallySemistableModule p E (RingEquiv.refl E) E
      Gal(inertialTrivField (normalizedValuation_padicPrimeUnit p) h₁ h₂/ℚ_[p])
      (E × E)) : Prop :=
  let hϖ := normalizedValuation_padicPrimeUnit p
  let ϖ := padicPrimeUnit p
  IsLiRegimeTwo N k p condChi ∧
  IsTwistMinimalPrincipalSeries ℚ_[p] χ₁ χ₂ ∧
  Module.finrank E (E × E) = 2 ∧
  D_pst.IsPotentiallyCrystalline ∧
  Nonempty (WDIso (D_pst.toWDRep (Padic.natCard_residueField p) (inertialTrivLayer hϖ h₁ h₂).1)
    (principalSeriesWD ℚ_[p] E χ₁ χ₂)) ∧
  (D_pst.frobEquiv : Module.End E (E × E)).charpoly =
    (X - C (χ₁ ϖ⁻¹ : E)) * (X - C (χ₂ ϖ⁻¹ : E)) ∧
  unitCharConductorExp ℚ_[p] χ₁ + unitCharConductorExp ℚ_[p] χ₂ = padicValNat p N ∧
  (χ₁ ϖ⁻¹ : E) * (χ₂ ϖ⁻¹ : E) = eps_p * (p : E) ^ (k - 1) ∧
  (∀ frob : WeilGroup ℚ_[p],
    (QuotientGroup.mk frob : TopologicalAbelianization (WeilGroup ℚ_[p])) =
      localWeilArtinEquiv ℚ_[p] ϖ⁻¹ →
    (unitFiltration ℚ_[p] 0 ≤ χ₁.ker →
      (principalSeriesWD ℚ_[p] E χ₁ χ₂).localEulerPoly (weilInertia ℚ_[p]) frob =
        1 - C a_p * X) ∧
    (¬ unitFiltration ℚ_[p] 0 ≤ χ₁.ker →
      (principalSeriesWD ℚ_[p] E χ₁ χ₂).localEulerPoly (weilInertia ℚ_[p]) frob = 1))

/-- **Carayol--Saito local--global compatibility theorem** for twist-minimal ramified principal
series newforms in Li Regime 2. -/
theorem isCarayolSaitoCompatible_principalSeriesDpst (p N k condChi : ℕ) [Fact p.Prime]
    (hk : 2 ≤ k) [CharZero E] {χ₁ χ₂ : ℚ_[p]ˣ →* Eˣ}
    (hreg : IsLiRegimeTwo N k p condChi)
    (h₁u : unitFiltration ℚ_[p] 0 ≤ χ₁.ker) (h₂s : IsSmoothUnitChar ℚ_[p] χ₂)
    (h₂r : ¬ unitFiltration ℚ_[p] 0 ≤ χ₂.ker)
    (hcond : unitCharConductorExp ℚ_[p] χ₂ = padicValNat p N)
    {eps_p : E}
    (hdet : (χ₁ (padicPrimeUnit p)⁻¹ : E) * (χ₂ (padicPrimeUnit p)⁻¹ : E) =
      eps_p * (p : E) ^ (k - 1)) :
    IsCarayolSaitoCompatible p N k condChi (χ₁ (padicPrimeUnit p)⁻¹ : E) eps_p χ₁ χ₂
      ⟨0, h₁u⟩ h₂s
      (principalSeriesDpst p k hk (normalizedValuation_padicPrimeUnit p) ⟨0, h₁u⟩ h₂s) := by
  let hϖ := normalizedValuation_padicPrimeUnit p
  have hc₁ : unitCharConductorExp ℚ_[p] χ₁ = 0 :=
    (unitCharConductorExp_eq_zero_iff ℚ_[p] ⟨0, h₁u⟩).mpr h₁u
  refine ⟨hreg, isTwistMinimalPrincipalSeries_of_unramified_left ℚ_[p] h₁u h₂s,
    by rw [Module.finrank_prod, Module.finrank_self],
    principalSeriesDpst_isPotentiallyCrystalline p k hk hϖ ⟨0, h₁u⟩ h₂s,
    ⟨principalSeriesDpstToWDRepIso p k hk (Padic.natCard_residueField p)
      hϖ ⟨0, h₁u⟩ h₂s⟩,
    (principalSeriesDpst_frob_charpoly p k hk hϖ ⟨0, h₁u⟩ h₂s).1,
    by rw [hc₁, zero_add, hcond], hdet, fun _ hfrob ↦
      ⟨fun _ ↦ principalSeriesWD_localEulerPoly_one_ramified ℚ_[p] E h₁u h₂r hfrob,
        fun h ↦ absurd h₁u h⟩⟩

end ExplicitPrincipalSeriesDpst
end PotentiallyCrystallineDieudonne

/-! ### 2. Explicit $p$-Adic Dirichlet Characters and Closed `0`-Binder Ground Realizations -/

section ConcretePadicCharacters

variable (p : ℕ) [Fact p.Prime]

/-- Canonical surjective reduction $U(\mathbb{Q}_p, 0) \twoheadrightarrow
(\mathbb{Z}/p^n\mathbb{Z})^\times$. -/
@[expose] def padicUnitsToZModPow (n : ℕ) : unitFiltration ℚ_[p] 0 →* (ZMod (p ^ n))ˣ :=
  (PadicInt.unitsToZModPow (p := p) n).toMonoidHom.comp
    ((Units.mapEquiv (Padic.integerRingEquiv p).toMulEquiv).toMonoidHom.comp
      (unitFiltrationZeroEquivIntegerUnits (K := ℚ_[p])).toMonoidHom)

/-- Surjectivity of `padicUnitsToZModPow p n`. -/
theorem padicUnitsToZModPow_surjective (n : ℕ) :
    Function.Surjective (padicUnitsToZModPow p n) :=
  (PadicInt.unitsToZModPow_surjective (p := p) n).comp
    ((Units.mapEquiv (Padic.integerRingEquiv p).toMulEquiv).surjective.comp
      (unitFiltrationZeroEquivIntegerUnits (K := ℚ_[p])).surjective)

/-- Exact kernel of `padicUnitsToZModPow p n` inside $U(\mathbb{Q}_p, 0)$ is
$U(\mathbb{Q}_p, n)$. -/
theorem ker_padicUnitsToZModPow (n : ℕ) :
    (padicUnitsToZModPow p n).ker =
      (unitFiltration ℚ_[p] n).subgroupOf (unitFiltration ℚ_[p] 0) := by
  ext u
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  let z : ℤ_[p]ˣ := (Units.mapEquiv (Padic.integerRingEquiv p).toMulEquiv)
    (unitFiltrationZeroEquivIntegerUnits u)
  change PadicInt.unitsToZModPow n z = 1 ↔ (u : ℚ_[p]ˣ) ∈ unitFiltration ℚ_[p] n
  rw [Units.ext_iff, PadicInt.coe_unitsToZModPow_apply, Units.val_one, ← sub_eq_zero,
    ← map_one (PadicInt.toZModPow n), ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow,
    mem_unitFiltration_iff_valuation_le (TauCeti.Padic.irreducible_natCast_self p),
    and_iff_right ((mem_unitFiltration_zero (u : ℚ_[p]ˣ)).mp u.2),
    Padic.valuation_le_valuation_natCast_pow_iff]
  have hzu : ((z : ℤ_[p]) : ℚ_[p]) = ((u : ℚ_[p]ˣ) : ℚ_[p]) := by
    simp [z, Padic.coe_integerRingEquiv_apply, coe_unitFiltrationZeroEquivIntegerUnits]
  rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one, hzu]

/-- Smooth local character on $\mathbb{Q}_p^\times$ sending $p^m u \mapsto \alpha^{-m}
\chi_0(u \bmod p^n)$. -/
@[expose] def padicDirichletChar {E : Type*} [Field E] (n : ℕ) (α : Eˣ)
    (χ₀ : (ZMod (p ^ n))ˣ →* Eˣ) : ℚ_[p]ˣ →* Eˣ where
  toFun x :=
    let pr := unitsEquivIntProd ℚ_[p] (padicPrimeUnit p) (normalizedValuation_padicPrimeUnit p) x
    α ^ (-pr.1.toAdd) * χ₀ (padicUnitsToZModPow p n pr.2)
  map_one' := by simp
  map_mul' _ _ := by
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, neg_add, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

/-- On geometric Frobenius $p^{-1}$, `padicDirichletChar p n α χ₀` evaluates to $\alpha$. -/
@[simp] theorem padicDirichletChar_inv_prime {E : Type*} [Field E] (n : ℕ) (α : Eˣ)
    (χ₀ : (ZMod (p ^ n))ˣ →* Eˣ) :
    padicDirichletChar p n α χ₀ (padicPrimeUnit p)⁻¹ = α := by
  have h1 : unitsEquivIntProd ℚ_[p] (padicPrimeUnit p) (normalizedValuation_padicPrimeUnit p)
      (padicPrimeUnit p)⁻¹ = (Multiplicative.ofAdd (-1), 1) := by
    rw [← ContinuousMulEquiv.eq_symm_apply]; simp [unitsEquivIntProd_symm_apply]
  change α ^ (-(unitsEquivIntProd ℚ_[p] _ _ _).1.toAdd) *
    χ₀ (padicUnitsToZModPow p n (unitsEquivIntProd ℚ_[p] _ _ _).2) = α
  rw [h1]; simp

/-- On any unit $u \in U(\mathbb{Q}_p, 0)$, `padicDirichletChar p n α χ₀` evaluates to
$\chi_0(u \bmod p^n)$. -/
@[simp] theorem padicDirichletChar_unit {E : Type*} [Field E] (n : ℕ) (α : Eˣ)
    (χ₀ : (ZMod (p ^ n))ˣ →* Eˣ) (u : unitFiltration ℚ_[p] 0) :
    padicDirichletChar p n α χ₀ u = χ₀ (padicUnitsToZModPow p n u) := by
  have h1 : unitsEquivIntProd ℚ_[p] (padicPrimeUnit p) (normalizedValuation_padicPrimeUnit p) u =
      (1, u) := by
    rw [← ContinuousMulEquiv.eq_symm_apply]; simp [unitsEquivIntProd_symm_apply]
  change α ^ (-(unitsEquivIntProd ℚ_[p] _ _ _).1.toAdd) *
    χ₀ (padicUnitsToZModPow p n (unitsEquivIntProd ℚ_[p] _ _ _).2) =
    χ₀ (padicUnitsToZModPow p n u)
  rw [h1]; simp

/-- Every `padicDirichletChar p n α χ₀` kills $U(\mathbb{Q}_p, n)$ and is smooth. -/
theorem unitFiltration_le_ker_padicDirichletChar {E : Type*} [Field E] (n : ℕ) (α : Eˣ)
    (χ₀ : (ZMod (p ^ n))ˣ →* Eˣ) :
    unitFiltration ℚ_[p] n ≤ (padicDirichletChar p n α χ₀).ker := fun u hu ↦ by
  have hu0 : u ∈ unitFiltration ℚ_[p] 0 := unitFiltration_antitone (Nat.zero_le n) hu
  rw [MonoidHom.mem_ker, padicDirichletChar_unit p n α χ₀ ⟨u, hu0⟩,
    show padicUnitsToZModPow p n ⟨u, hu0⟩ = 1 from (ker_padicUnitsToZModPow p n).ge hu, map_one]

/-- Smoothness of `padicDirichletChar p n α χ₀`. -/
theorem isSmoothUnitChar_padicDirichletChar {E : Type*} [Field E] (n : ℕ) (α : Eˣ)
    (χ₀ : (ZMod (p ^ n))ˣ →* Eˣ) :
    IsSmoothUnitChar ℚ_[p] (padicDirichletChar p n α χ₀) :=
  ⟨n, unitFiltration_le_ker_padicDirichletChar p n α χ₀⟩

/-- Exact criterion for
$U(\mathbb{Q}_p, m) \le \ker(\mathrm{padicDirichletChar}\,p\,n\,\alpha\,\chi_0)$ ($m \le n$). -/
theorem unitFiltration_le_ker_padicDirichletChar_iff {E : Type*} [Field E] {m n : ℕ}
    (hmn : m ≤ n) (α : Eˣ) (χ₀ : (ZMod (p ^ n))ˣ →* Eˣ) :
    unitFiltration ℚ_[p] m ≤ (padicDirichletChar p n α χ₀).ker ↔
      (ZMod.unitsMap (pow_dvd_pow p hmn)).ker ≤ χ₀.ker := by
  constructor
  · intro hle a ha
    obtain ⟨u, rfl⟩ := padicUnitsToZModPow_surjective p n a
    have hcomp : ZMod.unitsMap (pow_dvd_pow p hmn) (padicUnitsToZModPow p n u) =
        padicUnitsToZModPow p m u := PadicInt.unitsMap_unitsToZModPow (pow_dvd_pow p hmn) _
    have hum : (u : ℚ_[p]ˣ) ∈ unitFiltration ℚ_[p] m := by
      rw [← Subgroup.mem_subgroupOf, ← ker_padicUnitsToZModPow p m, MonoidHom.mem_ker,
        ← hcomp]
      exact ha
    simpa [MonoidHom.mem_ker, padicDirichletChar_unit p n α χ₀ u] using hle hum
  · intro hle x hx
    have hx0 : x ∈ unitFiltration ℚ_[p] 0 := unitFiltration_antitone (Nat.zero_le m) hx
    rw [MonoidHom.mem_ker, padicDirichletChar_unit p n α χ₀ ⟨x, hx0⟩]
    apply hle
    have hcomp : ZMod.unitsMap (pow_dvd_pow p hmn) (padicUnitsToZModPow p n ⟨x, hx0⟩) =
        padicUnitsToZModPow p m ⟨x, hx0⟩ :=
      PadicInt.unitsMap_unitsToZModPow (pow_dvd_pow p hmn) _
    rw [MonoidHom.mem_ker, hcomp]; exact (ker_padicUnitsToZModPow p m).ge hx

/-- Exact relative index $[U(\mathbb{Q}_p, 0) : U_b]$ equals
$[(\mathbb{Z}/p^n\mathbb{Z})^\times : \ker\chi_{1,0} \cap \ker\chi_{2,0}]$. -/
theorem relIndex_inertialKernelUnits_padicDirichletChar {E : Type*} [Field E] (n : ℕ)
    (α₁ α₂ : Eˣ) (χ₁₀ χ₂₀ : (ZMod (p ^ n))ˣ →* Eˣ) :
    (inertialKernelUnits (padicDirichletChar p n α₁ χ₁₀)
        (padicDirichletChar p n α₂ χ₂₀)).relIndex (unitFiltration ℚ_[p] 0) =
      (χ₁₀.ker ⊓ χ₂₀.ker).index := by
  have hsub : (inertialKernelUnits (padicDirichletChar p n α₁ χ₁₀)
      (padicDirichletChar p n α₂ χ₂₀)).subgroupOf (unitFiltration ℚ_[p] 0) =
      (χ₁₀.ker ⊓ χ₂₀.ker).comap (padicUnitsToZModPow p n) := by
    ext u
    simp only [Subgroup.mem_subgroupOf, mem_inertialKernelUnits, Subgroup.mem_inf,
      MonoidHom.mem_ker, Subgroup.mem_comap, u.2, and_true, padicDirichletChar_unit]
  rw [Subgroup.relIndex, hsub,
    Subgroup.index_comap_of_surjective _ (padicUnitsToZModPow_surjective p n)]

/-! #### Explicit Characters at $p = 3$ and $p = 5$ -/

/-- Character `(ZMod m)ˣ →* Eˣ` defined by raising a `d`-th root of unity `g` to an additive
exponent map `e : (ZMod m)ˣ → ZMod d`. -/
@[expose] def cyclicUnitChar {m d : ℕ} [NeZero d] {E : Type*} [Field E] (g : Eˣ)
    (hg : g ^ d = 1) (e : (ZMod m)ˣ → ZMod d) (he : ∀ a b, e (a * b) = e a + e b) :
    (ZMod m)ˣ →* Eˣ where
  toFun u := g ^ (e u).val
  map_one' := by
    have h1 : e 1 = 0 := (by simpa using congrArg (· - e 1) (he 1 1) : (0 : ZMod d) = e 1).symm
    rw [h1, ZMod.val_zero, pow_zero]
  map_mul' a b := by
    have hmod : ∀ n : ℕ, g ^ (n % d) = g ^ n := fun n ↦ by
      conv_rhs => rw [← Nat.div_add_mod n d]
      rw [pow_add, pow_mul, hg, one_pow, one_mul]
    rw [he, ZMod.val_add, hmod, pow_add]

private theorem mem_ker_cyclicUnitChar {m d : ℕ} [NeZero d] {E : Type*} [Field E]
    (g : Eˣ) (hg : g ^ d = 1) (hord : ∀ k : ZMod d, g ^ k.val = 1 → k = 0)
    (e : (ZMod m)ˣ → ZMod d) (he : ∀ a b, e (a * b) = e a + e b) (u : (ZMod m)ˣ) :
    u ∈ (cyclicUnitChar g hg e he).ker ↔ e u = 0 :=
  ⟨fun h ↦ hord (e u) h,
    fun h ↦ by change g ^ (e u).val = 1; rw [h, ZMod.val_zero, pow_zero]⟩

private theorem neg_one_ne_one_padic (q : ℕ) [Fact q.Prime] :
    (-1 : ℚ_[q]ˣ) ≠ 1 := fun h ↦ by
  have h' : (-1 : ℚ_[q]) = 1 := by simpa using congrArg Units.val h
  exact two_ne_zero (show (2 : ℚ_[q]) = 0 by linear_combination -h')

/-- Nontrivial odd quadratic character $\eta_3 : (\mathbb{Z}/3\mathbb{Z})^\times \to
\mathbb{Q}_3^\times$. -/
@[expose] def quadCharMod3 : (ZMod (3 ^ 1))ˣ →* ℚ_[3]ˣ :=
  cyclicUnitChar (-1 : ℚ_[3]ˣ) (by simp)
    (fun u ↦ if (u : ZMod 3) = 1 then (0 : ZMod 2) else 1) (by decide)

/-- Nontrivial even quadratic character $\eta_5 : (\mathbb{Z}/5\mathbb{Z})^\times \to
\mathbb{Q}_5^\times$. -/
@[expose] def quadCharMod5 : (ZMod (5 ^ 1))ˣ →* ℚ_[5]ˣ :=
  cyclicUnitChar (-1 : ℚ_[5]ˣ) (by simp)
    (fun u ↦ if (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4 then (0 : ZMod 2) else 1) (by decide)

/-- Hensel lift of a primitive $4$-th root of unity $i_5 \in \mathbb{Q}_5^\times$
($i_5^2 = -1$). -/
theorem exists_sqrt_neg_one_padicFive : ∃ i5 : ℚ_[5]ˣ, (i5 : ℚ_[5]) ^ 2 = -1 := by
  let F : Polynomial ℤ_[5] := Polynomial.X ^ 2 + 1
  have hnorm : ‖F.aeval (2 : ℤ_[5])‖ < ‖F.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    have h1 : F.aeval (2 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) := by simp [F]; norm_num
    have h2 : F.derivative.aeval (2 : ℤ_[5]) = 4 := by
      simp [F, Polynomial.derivative_add, Polynomial.derivative_pow]; norm_num
    have hn4 : ‖(4 : ℤ_[5])‖ = 1 :=
      le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun hlt ↦ by
        have hd := (PadicInt.norm_int_lt_one_iff_dvd (p := 5) 4).mp hlt; norm_num at hd)
    rw [h1, h2, PadicInt.norm_p, hn4]; norm_num
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hnorm
  have hzsq : (z : ℚ_[5]) ^ 2 = -1 := by
    have h0 : z ^ 2 + 1 = 0 := by simpa [F] using hz
    have hq : ((z ^ 2 + 1 : ℤ_[5]) : ℚ_[5]) = 0 := by rw [h0]; rfl
    push_cast at hq; linear_combination hq
  exact ⟨Units.mk0 (z : ℚ_[5]) fun h ↦ by
    rw [h, zero_pow two_ne_zero] at hzsq; norm_num at hzsq, hzsq⟩

/-- Primitive $4$-th root of unity $i_5 \in \mathbb{Q}_5^\times$ with $i_5^2 = -1$. -/
@[expose] def padicFiveSqrtNegOne : ℚ_[5]ˣ := exists_sqrt_neg_one_padicFive.choose

/-- $(i_5)^2 = -1$ in $\mathbb{Q}_5^\times$. -/
@[simp] theorem padicFiveSqrtNegOne_sq_units : padicFiveSqrtNegOne ^ 2 = -1 :=
  Units.ext (by simpa [padicFiveSqrtNegOne] using exists_sqrt_neg_one_padicFive.choose_spec)

/-- Faithful odd quartic character $\psi_4 : (\mathbb{Z}/5\mathbb{Z})^\times \to
\mathbb{Q}_5^\times$. -/
@[expose] def quarticCharMod5 : (ZMod (5 ^ 1))ˣ →* ℚ_[5]ˣ :=
  cyclicUnitChar padicFiveSqrtNegOne
    (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, padicFiveSqrtNegOne_sq_units]; simp)
    (fun u ↦ if (u : ZMod 5) = 1 then (0 : ZMod 4) else if (u : ZMod 5) = 2 then 1
      else if (u : ZMod 5) = 4 then 2 else 3) (by decide)

/-- Primitive cube root of unity $\zeta_3 = -\frac{1}{2} + \frac{\sqrt{3}}{2} i \in
\mathbb{C}^\times$. -/
@[expose] def complexZetaThree : ℂˣ :=
  Units.mk0 ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩ fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre

/-- Algebraic relations for `complexZetaThree`: $\zeta_3^3 = 1$, $\zeta_3 \ne 1$,
$\zeta_3^2 \ne 1$. -/
theorem complexZetaThree_props :
    complexZetaThree ^ 3 = 1 ∧ complexZetaThree ≠ 1 ∧ complexZetaThree ^ 2 ≠ 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq : (complexZetaThree : ℂ) ^ 2 + (complexZetaThree : ℂ) + 1 = 0 := by
    apply Complex.ext
    · simp only [complexZetaThree, Units.val_mk0, sq, Complex.add_re, Complex.mul_re,
        Complex.one_re, Complex.zero_re]; nlinarith
    · simp only [complexZetaThree, Units.val_mk0, sq, Complex.add_im, Complex.mul_im,
        Complex.one_im, Complex.zero_im]; ring
  have hcube : (complexZetaThree : ℂ) ^ 3 = 1 := by
    linear_combination ((complexZetaThree : ℂ) - 1) * hsq
  refine ⟨Units.ext (by simpa using hcube), fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre := congrArg (fun u : ℂˣ ↦ (u : ℂ).re) h; norm_num [complexZetaThree] at hre
  · have hre := congrArg (fun u : ℂˣ ↦ (u : ℂ).re) h
    simp only [complexZetaThree, sq, Units.val_mul, Units.val_mk0, Complex.mul_re, Units.val_one,
      Complex.one_re] at hre
    nlinarith

/-- Wild even cubic character $\theta_9 : (\mathbb{Z}/9\mathbb{Z})^\times \to \mathbb{C}^\times$
of conductor $3^2 = 9$. -/
@[expose] def cubicCharMod9 : (ZMod (3 ^ 2))ˣ →* ℂˣ :=
  cyclicUnitChar complexZetaThree complexZetaThree_props.1
    (fun u ↦ if (u : ZMod 9) = 1 ∨ (u : ZMod 9) = 8 then (0 : ZMod 3)
      else if (u : ZMod 9) = 2 ∨ (u : ZMod 9) = 7 then 1 else 2) (by decide)

/-! #### Closed `0`-Binder Ground Realizations at $p = 3, 5$ and $k = 2, 3$ -/

private theorem order_two_neg_one (q : ℕ) [Fact q.Prime] :
    ∀ k : ZMod 2, (-1 : ℚ_[q]ˣ) ^ k.val = 1 → k = 0 := by
  intro k hk; fin_cases k
  · rfl
  · change (-1 : ℚ_[q]ˣ) ^ 1 = 1 at hk
    rw [pow_one] at hk; exact absurd hk (neg_one_ne_one_padic q)

private theorem order_four_i5 :
    ∀ k : ZMod 4, padicFiveSqrtNegOne ^ k.val = 1 → k = 0 := by
  have h2 := padicFiveSqrtNegOne_sq_units
  intro k hk; fin_cases k
  · rfl
  · change padicFiveSqrtNegOne ^ 1 = 1 at hk
    rw [pow_one] at hk
    have hsq : padicFiveSqrtNegOne ^ 2 = 1 := by rw [hk, one_pow]
    exact absurd (h2.symm.trans hsq) (neg_one_ne_one_padic 5)
  · change padicFiveSqrtNegOne ^ 2 = 1 at hk
    exact absurd (h2.symm.trans hk) (neg_one_ne_one_padic 5)
  · change padicFiveSqrtNegOne ^ 3 = 1 at hk
    have h : (padicFiveSqrtNegOne ^ 3) ^ 2 = 1 := by rw [hk, one_pow]
    rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, h2, show (-1 : ℚ_[5]ˣ) ^ 3 = -1 by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ]; simp] at h
    exact absurd h (neg_one_ne_one_padic 5)

private theorem order_three_zeta3 :
    ∀ k : ZMod 3, complexZetaThree ^ k.val = 1 → k = 0 := by
  intro k hk; fin_cases k
  · rfl
  · change complexZetaThree ^ 1 = 1 at hk
    rw [pow_one] at hk; exact absurd hk complexZetaThree_props.2.1
  · change complexZetaThree ^ 2 = 1 at hk
    exact absurd hk complexZetaThree_props.2.2

private theorem ker_index_of_mem_iff {m d : ℕ} [NeZero m] (H : Subgroup (ZMod m)ˣ)
    (P : (ZMod m)ˣ → Prop) [DecidablePred P] (hP : ∀ u, u ∈ H ↔ P u)
    (hcard : Fintype.card {u : (ZMod m)ˣ // P u} * d = Fintype.card (ZMod m)ˣ) :
    H.index = d := by
  have hlag := Subgroup.index_mul_card H
  rw [Nat.card_congr (Equiv.subtypeEquivRight hP), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card] at hlag
  have hpos : 0 < Fintype.card {u : (ZMod m)ˣ // P u} :=
    Fintype.card_pos_iff.mpr ⟨⟨1, (hP 1).mp H.one_mem⟩⟩
  nlinarith

private theorem padic_tame_ground_realization (q N k condChi d : ℕ) [Fact q.Prime]
    (hk : 2 ≤ k) (hreg : IsLiRegimeTwo N k q condChi) (hvN : padicValNat q N = 1)
    (χ₀ : (ZMod (q ^ 1))ˣ →* ℚ_[q]ˣ)
    (hnot0 : ¬ (ZMod.unitsMap (pow_dvd_pow q (Nat.zero_le 1))).ker ≤ χ₀.ker)
    (hind : χ₀.ker.index = d) :
    let hϖ := normalizedValuation_padicPrimeUnit q
    let qPow : ℚ_[q]ˣ := Units.mk0 ((q : ℚ_[q]) ^ (k - 1))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero))
    let χ₁ := padicDirichletChar q 1 (1 : ℚ_[q]ˣ) (1 : (ZMod (q ^ 1))ˣ →* ℚ_[q]ˣ)
    let χ₂ := padicDirichletChar q 1 qPow χ₀
    let h₁ := isSmoothUnitChar_padicDirichletChar q 1 1 1
    let h₂ := isSmoothUnitChar_padicDirichletChar q 1 qPow χ₀
    let D := principalSeriesDpst q k hk hϖ h₁ h₂
    IsAbelianGalois ℚ_[q] (inertialTrivField hϖ h₁ h₂) ∧
    Module.finrank ℚ_[q] (inertialTrivField hϖ h₁ h₂) = d ∧
    conductorExponent ℚ_[q] (inertialTrivField hϖ h₁ h₂) = 1 ∧
    D.IsPotentiallyCrystalline ∧ D.phiN.hodgeEndpoint = (k : ℤ) - 1 ∧
    D.phiN.IsWeaklyAdmissible (Padic.addValuation (p := q)) ∧
    IsCarayolSaitoCompatible q N k condChi (1 : ℚ_[q]) (1 : ℚ_[q]) χ₁ χ₂ h₁ h₂ D := by
  intro hϖ qPow χ₁ χ₂ h₁ h₂ D
  have h₁u : unitFiltration ℚ_[q] 0 ≤ χ₁.ker := fun u hu ↦ by
    rw [MonoidHom.mem_ker, padicDirichletChar_unit q 1 1 1 ⟨u, hu⟩]; rfl
  have hc₁ : unitCharConductorExp ℚ_[q] χ₁ = 0 :=
    (unitCharConductorExp_eq_zero_iff ℚ_[q] h₁).mpr h₁u
  have h₂r : ¬ unitFiltration ℚ_[q] 0 ≤ χ₂.ker := by
    rwa [unitFiltration_le_ker_padicDirichletChar_iff q (Nat.zero_le 1) qPow χ₀]
  have hc₂ : unitCharConductorExp ℚ_[q] χ₂ = 1 := by
    have hle1 : unitCharConductorExp ℚ_[q] χ₂ ≤ 1 :=
      (unitCharConductorExp_le_iff ℚ_[q] h₂).mpr
        (unitFiltration_le_ker_padicDirichletChar q 1 _ _)
    have hne0 : unitCharConductorExp ℚ_[q] χ₂ ≠ 0 :=
      mt (unitCharConductorExp_eq_zero_iff ℚ_[q] h₂).mp h₂r
    omega
  have hdeg : Module.finrank ℚ_[q] (inertialTrivField hϖ h₁ h₂) = d := by
    rw [finrank_inertialTrivField, relIndex_inertialKernelUnits_padicDirichletChar]
    simpa [MonoidHom.ker_one] using hind
  have hcond : conductorExponent ℚ_[q] (inertialTrivField hϖ h₁ h₂) = 1 := by
    rw [conductorExponent_inertialTrivField_eq, hc₁, hc₂]; rfl
  have hα₁ : χ₁ (padicPrimeUnit q)⁻¹ = 1 := padicDirichletChar_inv_prime q 1 1 1
  have hα₂ : χ₂ (padicPrimeUnit q)⁻¹ = qPow := padicDirichletChar_inv_prime q 1 qPow χ₀
  have hq0 : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hvPow : (Padic.addValuation (p := q)).intVal (qPow : ℚ_[q]) = (k : ℤ) - 1 := by
    change (Padic.addValuation (p := q)).intVal ((q : ℚ_[q]) ^ (k - 1)) = (k : ℤ) - 1
    rw [(Padic.addValuation (p := q)).intVal_pow_of_ne_zero hq0,
      (AddValuation.isUnramifiedPadicValuation_padic q).intVal_natCast, mul_one]; omega
  have hne :
      (χ₁ (padicPrimeUnit q)⁻¹ : ℚ_[q]) ≠ (χ₂ (padicPrimeUnit q)⁻¹ : ℚ_[q]) := by
    rw [hα₁, hα₂]; intro h
    have hv := congrArg (Padic.addValuation (p := q)).intVal h
    rw [Units.val_one, AddValuation.intVal_one, hvPow] at hv; omega
  have hwa : D.phiN.IsWeaklyAdmissible (Padic.addValuation (p := q)) :=
    isWeaklyAdmissible_principalSeriesDpst q k hk hϖ h₁ h₂ hne
      (by rw [hα₁, Units.val_one, AddValuation.intVal_one])
      (by rw [hα₂, hvPow]; omega)
      (by rw [hα₁, hα₂, Units.val_one, AddValuation.intVal_one, hvPow, zero_add])
  have hcs : IsCarayolSaitoCompatible q N k condChi (1 : ℚ_[q]) (1 : ℚ_[q])
      χ₁ χ₂ h₁ h₂ D := by
    have hcs0 := isCarayolSaitoCompatible_principalSeriesDpst q N k condChi hk hreg h₁u h₂ h₂r
      (by rw [hc₂, hvN]) (eps_p := (1 : ℚ_[q])) (by rw [hα₁, hα₂]; simp [qPow])
    simpa [hα₁] using hcs0
  exact ⟨isAbelianGalois_inertialTrivField hϖ h₁ h₂, hdeg, hcond,
    principalSeriesDpst_isPotentiallyCrystalline q k hk hϖ h₁ h₂,
    by rw [FilteredPhiNModule.hodgeEndpoint_def]
       exact (modularHodgeFiltration_esd_and_endpoint ℚ_[q] hk).2,
    hwa, hcs⟩

private theorem quadCharMod3_nontriv_and_index :
    ¬ (ZMod.unitsMap (pow_dvd_pow 3 (Nat.zero_le 1))).ker ≤ quadCharMod3.ker ∧
    quadCharMod3.ker.index = 2 := by
  have hmem : ∀ u : (ZMod (3 ^ 1))ˣ,
      u ∈ quadCharMod3.ker ↔ (if (u : ZMod 3) = 1 then (0 : ZMod 2) else 1) = 0 :=
    mem_ker_cyclicUnitChar (-1 : ℚ_[3]ˣ) (by simp) (order_two_neg_one 3) _ (by decide)
  refine ⟨fun hle ↦ ?_, ker_index_of_mem_iff quadCharMod3.ker _ hmem (by decide)⟩
  have h := (hmem (-1)).mp
    (hle (by rw [MonoidHom.mem_ker]; exact Units.ext (Subsingleton.elim (α := ZMod 1) _ _)))
  revert h; decide

private theorem quadCharMod5_nontriv_and_index :
    ¬ (ZMod.unitsMap (pow_dvd_pow 5 (Nat.zero_le 1))).ker ≤ quadCharMod5.ker ∧
    quadCharMod5.ker.index = 2 := by
  have hmem : ∀ u : (ZMod (5 ^ 1))ˣ, u ∈ quadCharMod5.ker ↔
      (if (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4 then (0 : ZMod 2) else 1) = 0 :=
    mem_ker_cyclicUnitChar (-1 : ℚ_[5]ˣ) (by simp) (order_two_neg_one 5) _ (by decide)
  refine ⟨fun hle ↦ ?_, ker_index_of_mem_iff quadCharMod5.ker _ hmem (by decide)⟩
  have h := (hmem ⟨2, 3, by decide, by decide⟩).mp
    (hle (by rw [MonoidHom.mem_ker]; exact Units.ext (Subsingleton.elim (α := ZMod 1) _ _)))
  revert h; decide

private theorem quarticCharMod5_nontriv_and_index :
    ¬ (ZMod.unitsMap (pow_dvd_pow 5 (Nat.zero_le 1))).ker ≤ quarticCharMod5.ker ∧
    quarticCharMod5.ker.index = 4 := by
  have hmem : ∀ u : (ZMod (5 ^ 1))ˣ, u ∈ quarticCharMod5.ker ↔
      (if (u : ZMod 5) = 1 then (0 : ZMod 4) else if (u : ZMod 5) = 2 then 1
        else if (u : ZMod 5) = 4 then 2 else 3) = 0 :=
    mem_ker_cyclicUnitChar padicFiveSqrtNegOne
      (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, padicFiveSqrtNegOne_sq_units]; simp)
      order_four_i5 _ (by decide)
  refine ⟨fun hle ↦ ?_, ker_index_of_mem_iff quarticCharMod5.ker _ hmem (by decide)⟩
  have h := (hmem ⟨2, 3, by decide, by decide⟩).mp
    (hle (by rw [MonoidHom.mem_ker]; exact Units.ext (Subsingleton.elim (α := ZMod 1) _ _)))
  revert h; decide

/-- **Closed `0`-binder ground realization at $p = 3, k = 2$** ($N = 12$, tame quadratic):
$[K_b : \mathbb{Q}_3] = 2$, $c = 1$, $N = 0$, weakly admissible, Carayol--Saito compatible,
Kodaira `I₀*` $\mapsto$ `I₀`. -/
theorem ramifiedPrincipalSeries_p3_k2 :
    let hϖ := normalizedValuation_padicPrimeUnit 3
    let p3 : ℚ_[3]ˣ := Units.mk0 ((3 : ℚ_[3]) ^ (2 - 1)) (by norm_num)
    let χ₁ := padicDirichletChar 3 1 (1 : ℚ_[3]ˣ) (1 : (ZMod 3)ˣ →* ℚ_[3]ˣ)
    let χ₂ := padicDirichletChar 3 1 p3 quadCharMod3
    let h₁ := isSmoothUnitChar_padicDirichletChar 3 1 1 1
    let h₂ := isSmoothUnitChar_padicDirichletChar 3 1 p3 quadCharMod3
    let D := principalSeriesDpst 3 2 (le_refl 2) hϖ h₁ h₂
    IsAbelianGalois ℚ_[3] (inertialTrivField hϖ h₁ h₂) ∧
    Module.finrank ℚ_[3] (inertialTrivField hϖ h₁ h₂) = 2 ∧
    conductorExponent ℚ_[3] (inertialTrivField hϖ h₁ h₂) = 1 ∧
    D.IsPotentiallyCrystalline ∧ D.phiN.IsWeaklyAdmissible (Padic.addValuation (p := 3)) ∧
    IsCarayolSaitoCompatible 3 12 2 12 (1 : ℚ_[3]) (1 : ℚ_[3]) χ₁ χ₂ h₁ h₂ D ∧
    KodairaType.I0Star.baseChangeTame ⟨Module.finrank ℚ_[3] (inertialTrivField hϖ h₁ h₂),
      Module.finrank_pos⟩ = .I0 := by
  intro hϖ p3 χ₁ χ₂ h₁ h₂ D
  have hv12 : padicValNat 3 12 = 1 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rcases padic_tame_ground_realization 3 12 2 12 2 (le_refl 2)
      ⟨le_refl 2, Nat.prime_three, by decide, dvd_rfl, Or.inr (by decide)⟩ hv12
      quadCharMod3 quadCharMod3_nontriv_and_index.1 quadCharMod3_nontriv_and_index.2 with
    ⟨hab, hdeg, hcond, hpc, _, hwa, hcs⟩
  exact ⟨hab, hdeg, hcond, hpc, hwa, hcs,
    (tame_baseChange_kodaira_good 3 h₁ h₂
      (by rw [← conductorExponent_inertialTrivField_eq hϖ h₁ h₂, hcond]) .I0Star trivial
      (by rw [hdeg]; decide)).2⟩

/-- **Closed `0`-binder wild ground realization at $p = 3, k = 2$** ($N = 9$, wild cubic mod $9$
over $\mathbb{C}$): $[K_b : \mathbb{Q}_3] = 3 \mid 6 = [K_{\mathrm{LT}, 2} : \mathbb{Q}_3]$,
$c = 2$, $N = 0$, Carayol--Saito compatible. -/
theorem ramifiedPrincipalSeries_p3_k2_wild :
    let hϖ := normalizedValuation_padicPrimeUnit 3
    let c3 : ℂˣ := Units.mk0 (3 : ℂ) (by norm_num)
    let χ₁ := padicDirichletChar 3 2 (1 : ℂˣ) (1 : (ZMod 9)ˣ →* ℂˣ)
    let χ₂ := padicDirichletChar 3 2 c3 cubicCharMod9
    let h₁ := isSmoothUnitChar_padicDirichletChar 3 2 1 1
    let h₂ := isSmoothUnitChar_padicDirichletChar 3 2 c3 cubicCharMod9
    let D := principalSeriesDpst 3 2 (le_refl 2) hϖ h₁ h₂
    IsAbelianGalois ℚ_[3] (inertialTrivField hϖ h₁ h₂) ∧
    Module.finrank ℚ_[3] (inertialTrivField hϖ h₁ h₂) = 3 ∧
    Module.finrank ℚ_[3] (lubinTateLayer hϖ 2) = 6 ∧
    inertialTrivField hϖ h₁ h₂ ≤ lubinTateLayer hϖ 2 ∧
    conductorExponent ℚ_[3] (inertialTrivField hϖ h₁ h₂) = 2 ∧
    D.IsPotentiallyCrystalline ∧
    IsCarayolSaitoCompatible 3 9 2 9 (1 : ℂ) (1 : ℂ) χ₁ χ₂ h₁ h₂ D := by
  intro hϖ c3 χ₁ χ₂ h₁ h₂ D
  have hmem : ∀ u : (ZMod (3 ^ 2))ˣ, u ∈ cubicCharMod9.ker ↔
      (if (u : ZMod 9) = 1 ∨ (u : ZMod 9) = 8 then (0 : ZMod 3)
        else if (u : ZMod 9) = 2 ∨ (u : ZMod 9) = 7 then 1 else 2) = 0 :=
    mem_ker_cyclicUnitChar complexZetaThree complexZetaThree_props.1 order_three_zeta3 _
      (by decide)
  have h₁u : unitFiltration ℚ_[3] 0 ≤ χ₁.ker := fun u hu ↦ by
    rw [MonoidHom.mem_ker, padicDirichletChar_unit 3 2 1 1 ⟨u, hu⟩]; rfl
  have hc₁ : unitCharConductorExp ℚ_[3] χ₁ = 0 :=
    (unitCharConductorExp_eq_zero_iff ℚ_[3] h₁).mpr h₁u
  have hnot1 : ¬ unitFiltration ℚ_[3] 1 ≤ χ₂.ker := by
    rw [unitFiltration_le_ker_padicDirichletChar_iff 3 (by omega : 1 ≤ 2)]
    intro hle
    let u4 : (ZMod (3 ^ 2))ˣ := ⟨4, 7, by decide, by decide⟩
    have hu4 : u4 ∈ (ZMod.unitsMap (pow_dvd_pow 3 (by omega : 1 ≤ 2))).ker := by
      rw [MonoidHom.mem_ker]; apply Units.ext; decide
    have h := (hmem u4).mp (hle hu4)
    revert h; decide
  have h₂r : ¬ unitFiltration ℚ_[3] 0 ≤ χ₂.ker := fun h0 ↦
    hnot1 ((unitFiltration_antitone (Nat.zero_le 1)).trans h0)
  have hc₂ : unitCharConductorExp ℚ_[3] χ₂ = 2 := by
    have hle2 : unitCharConductorExp ℚ_[3] χ₂ ≤ 2 :=
      (unitCharConductorExp_le_iff ℚ_[3] h₂).mpr
        (unitFiltration_le_ker_padicDirichletChar 3 2 _ _)
    have hgt1 : ¬ unitCharConductorExp ℚ_[3] χ₂ ≤ 1 :=
      mt (unitCharConductorExp_le_iff ℚ_[3] h₂).mp hnot1
    omega
  have hind : cubicCharMod9.ker.index = 3 :=
    ker_index_of_mem_iff cubicCharMod9.ker _ hmem (by decide)
  have hdeg : Module.finrank ℚ_[3] (inertialTrivField hϖ h₁ h₂) = 3 := by
    rw [finrank_inertialTrivField, relIndex_inertialKernelUnits_padicDirichletChar]
    simpa [MonoidHom.ker_one] using hind
  have hv9 : padicValNat 3 9 = 2 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  have hα₁ : χ₁ (padicPrimeUnit 3)⁻¹ = 1 := padicDirichletChar_inv_prime 3 2 1 1
  have hα₂ : χ₂ (padicPrimeUnit 3)⁻¹ = c3 :=
    padicDirichletChar_inv_prime 3 2 c3 cubicCharMod9
  have hcs := isCarayolSaitoCompatible_principalSeriesDpst 3 9 2 9 (le_refl 2)
    ⟨le_refl 2, Nat.prime_three, by decide, dvd_rfl, Or.inl (by rw [hv9])⟩ h₁u h₂ h₂r
    (by rw [hc₂, hv9]) (eps_p := (1 : ℂ)) (by rw [hα₁, hα₂]; simp [c3])
  exact ⟨isAbelianGalois_inertialTrivField hϖ h₁ h₂, hdeg,
    by rw [finrank_lubinTateLayer_succ hϖ 1, Padic.natCard_residueField]; norm_num,
    by have h := inertialTrivField_le_lubinTateLayer hϖ h₁ h₂; rwa [hc₁, hc₂] at h,
    by rw [conductorExponent_inertialTrivField_eq, hc₁, hc₂]; rfl,
    principalSeriesDpst_isPotentiallyCrystalline 3 2 (le_refl 2) hϖ h₁ h₂,
    by simpa [hα₁] using hcs⟩

/-- **Closed `0`-binder ground realization at $p = 3, k = 3$** ($N = 3$, odd quadratic):
$[K_b : \mathbb{Q}_3] = 2$, $c = 1$, $N = 0$, $t_H = 2 = t_N$, weakly admissible, Carayol--Saito
compatible. -/
theorem ramifiedPrincipalSeries_p3_k3 :
    let hϖ := normalizedValuation_padicPrimeUnit 3
    let p3sq : ℚ_[3]ˣ := Units.mk0 ((3 : ℚ_[3]) ^ (3 - 1)) (by norm_num)
    let χ₁ := padicDirichletChar 3 1 (1 : ℚ_[3]ˣ) (1 : (ZMod 3)ˣ →* ℚ_[3]ˣ)
    let χ₂ := padicDirichletChar 3 1 p3sq quadCharMod3
    let h₁ := isSmoothUnitChar_padicDirichletChar 3 1 1 1
    let h₂ := isSmoothUnitChar_padicDirichletChar 3 1 p3sq quadCharMod3
    let D := principalSeriesDpst 3 3 (by decide) hϖ h₁ h₂
    IsAbelianGalois ℚ_[3] (inertialTrivField hϖ h₁ h₂) ∧
    Module.finrank ℚ_[3] (inertialTrivField hϖ h₁ h₂) = 2 ∧
    conductorExponent ℚ_[3] (inertialTrivField hϖ h₁ h₂) = 1 ∧
    D.IsPotentiallyCrystalline ∧ D.phiN.hodgeEndpoint = 2 ∧
    D.phiN.IsWeaklyAdmissible (Padic.addValuation (p := 3)) ∧
    IsCarayolSaitoCompatible 3 3 3 3 (1 : ℚ_[3]) (1 : ℚ_[3]) χ₁ χ₂ h₁ h₂ D :=
  padic_tame_ground_realization 3 3 3 3 2 (by decide)
    ⟨by decide, Nat.prime_three, dvd_rfl, dvd_rfl, Or.inr dvd_rfl⟩
    (by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide))
    quadCharMod3 quadCharMod3_nontriv_and_index.1 quadCharMod3_nontriv_and_index.2

/-- **Closed `0`-binder ground realization at $p = 5, k = 2$** ($N = 5$, even quadratic):
$[K_b : \mathbb{Q}_5] = 2$, $c = 1$, $N = 0$, weakly admissible, Carayol--Saito compatible,
Kodaira `I₀*` $\mapsto$ `I₀`. -/
theorem ramifiedPrincipalSeries_p5_k2 :
    let hϖ := normalizedValuation_padicPrimeUnit 5
    let p5 : ℚ_[5]ˣ := Units.mk0 ((5 : ℚ_[5]) ^ (2 - 1)) (by norm_num)
    let χ₁ := padicDirichletChar 5 1 (1 : ℚ_[5]ˣ) (1 : (ZMod 5)ˣ →* ℚ_[5]ˣ)
    let χ₂ := padicDirichletChar 5 1 p5 quadCharMod5
    let h₁ := isSmoothUnitChar_padicDirichletChar 5 1 1 1
    let h₂ := isSmoothUnitChar_padicDirichletChar 5 1 p5 quadCharMod5
    let D := principalSeriesDpst 5 2 (le_refl 2) hϖ h₁ h₂
    IsAbelianGalois ℚ_[5] (inertialTrivField hϖ h₁ h₂) ∧
    Module.finrank ℚ_[5] (inertialTrivField hϖ h₁ h₂) = 2 ∧
    conductorExponent ℚ_[5] (inertialTrivField hϖ h₁ h₂) = 1 ∧
    D.IsPotentiallyCrystalline ∧ D.phiN.IsWeaklyAdmissible (Padic.addValuation (p := 5)) ∧
    IsCarayolSaitoCompatible 5 5 2 5 (1 : ℚ_[5]) (1 : ℚ_[5]) χ₁ χ₂ h₁ h₂ D ∧
    KodairaType.I0Star.baseChangeTame ⟨Module.finrank ℚ_[5] (inertialTrivField hϖ h₁ h₂),
      Module.finrank_pos⟩ = .I0 := by
  intro hϖ p5 χ₁ χ₂ h₁ h₂ D
  have hv5 : padicValNat 5 5 = 1 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rcases padic_tame_ground_realization 5 5 2 5 2 (le_refl 2)
      ⟨le_refl 2, Nat.prime_five, dvd_rfl, dvd_rfl, Or.inr dvd_rfl⟩ hv5
      quadCharMod5 quadCharMod5_nontriv_and_index.1 quadCharMod5_nontriv_and_index.2 with
    ⟨hab, hdeg, hcond, hpc, _, hwa, hcs⟩
  exact ⟨hab, hdeg, hcond, hpc, hwa, hcs,
    (tame_baseChange_kodaira_good 5 h₁ h₂
      (by rw [← conductorExponent_inertialTrivField_eq hϖ h₁ h₂, hcond]) .I0Star trivial
      (by rw [hdeg]; decide)).2⟩

/-- **Closed `0`-binder ground realization at $p = 5, k = 3$** ($N = 5$, faithful quartic via
Hensel $i_5 \in \mathbb{Q}_5^\times$): $[K_b : \mathbb{Q}_5] = 4$, $c = 1$, $N = 0$,
$t_H = 2 = t_N$, weakly admissible, Carayol--Saito compatible, Kodaira `III` $\mapsto$ `I₀`. -/
theorem ramifiedPrincipalSeries_p5_k3 :
    let hϖ := normalizedValuation_padicPrimeUnit 5
    let p5sq : ℚ_[5]ˣ := Units.mk0 ((5 : ℚ_[5]) ^ (3 - 1)) (by norm_num)
    let χ₁ := padicDirichletChar 5 1 (1 : ℚ_[5]ˣ) (1 : (ZMod 5)ˣ →* ℚ_[5]ˣ)
    let χ₂ := padicDirichletChar 5 1 p5sq quarticCharMod5
    let h₁ := isSmoothUnitChar_padicDirichletChar 5 1 1 1
    let h₂ := isSmoothUnitChar_padicDirichletChar 5 1 p5sq quarticCharMod5
    let D := principalSeriesDpst 5 3 (by decide) hϖ h₁ h₂
    IsAbelianGalois ℚ_[5] (inertialTrivField hϖ h₁ h₂) ∧
    Module.finrank ℚ_[5] (inertialTrivField hϖ h₁ h₂) = 4 ∧
    conductorExponent ℚ_[5] (inertialTrivField hϖ h₁ h₂) = 1 ∧
    D.IsPotentiallyCrystalline ∧ D.phiN.hodgeEndpoint = 2 ∧
    D.phiN.IsWeaklyAdmissible (Padic.addValuation (p := 5)) ∧
    IsCarayolSaitoCompatible 5 5 3 5 (1 : ℚ_[5]) (1 : ℚ_[5]) χ₁ χ₂ h₁ h₂ D ∧
    KodairaType.III.baseChangeTame ⟨Module.finrank ℚ_[5] (inertialTrivField hϖ h₁ h₂),
      Module.finrank_pos⟩ = .I0 := by
  intro hϖ p5sq χ₁ χ₂ h₁ h₂ D
  have hv5 : padicValNat 5 5 = 1 := by
    rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)
  rcases padic_tame_ground_realization 5 5 3 5 4 (by decide)
      ⟨by decide, Nat.prime_five, dvd_rfl, dvd_rfl, Or.inr dvd_rfl⟩ hv5
      quarticCharMod5 quarticCharMod5_nontriv_and_index.1 quarticCharMod5_nontriv_and_index.2 with
    ⟨hab, hdeg, hcond, hpc, hH, hwa, hcs⟩
  exact ⟨hab, hdeg, hcond, hpc, hH, hwa, hcs,
    (tame_baseChange_kodaira_good 5 h₁ h₂
      (by rw [← conductorExponent_inertialTrivField_eq hϖ h₁ h₂, hcond]) .III trivial
      (by rw [hdeg]; decide)).2⟩

/-! #### Sharp Counterexamples -/

/-- **Sharpness counterexample 1**: Steinberg $\mathrm{Sp}(2)$ on $W_{\mathbb{Q}_3}$ has nonzero
monodromy $N \ne 0$ (not potentially crystalline), and unramified $(N = 3, \chi_f = 1)$ lies
outside Li Regime 2. -/
theorem steinberg_not_potentiallyCrystalline :
    (specialRep ℚ_[3] (residueWeilNormChar ℚ_[3] ℚ_[3]) (2 : ℕ+)).monodromy ≠ 0 ∧
    ¬ IsLiRegimeTwo 3 2 3 1 := by
  constructor
  · intro h0
    let v : Fin ((2 : ℕ+) : ℕ) → ℚ_[3] := fun i ↦ if i.val = 0 then 1 else 0
    have hev : specialMonodromy ℚ_[3] (2 : ℕ+) v ⟨1, by decide⟩ = 0 :=
      congrFun (LinearMap.congr_fun h0 v) ⟨1, by decide⟩
    rw [specialMonodromy_apply] at hev
    simp [v] at hev
  · exact not_isLiRegimeTwo_of_val_one_not_dvd
      (by rw [Nat.padicValNat_def]; exact multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide))
      (by decide)

/-- **Sharpness counterexample 2**: for `quarticCharMod5` at $p = 5$, the quadratic subextension
cut out by `quadCharMod5` (degree $2 < 4 = [K_b : \mathbb{Q}_5]$) strictly fails to trivialize
inertia of `principalSeriesWD`. -/
theorem properSubextension_fails_inertialTrivialization :
    let hϖ := normalizedValuation_padicPrimeUnit 5
    let p5sq : ℚ_[5]ˣ := Units.mk0 ((5 : ℚ_[5]) ^ (3 - 1)) (by norm_num)
    let χ₁ := padicDirichletChar 5 1 (1 : ℚ_[5]ˣ) (1 : (ZMod 5)ˣ →* ℚ_[5]ˣ)
    let χ₂ := padicDirichletChar 5 1 p5sq quarticCharMod5
    let h₁ := isSmoothUnitChar_padicDirichletChar 5 1 1 1
    let h₂ := isSmoothUnitChar_padicDirichletChar 5 1 p5sq quarticCharMod5
    let h₂q := isSmoothUnitChar_padicDirichletChar 5 1 p5sq quadCharMod5
    let M_quad := inertialTrivNormSubgroup hϖ h₁ h₂q
    Module.finrank ℚ_[5] (classField ℚ_[5] (localClassField M_quad).1) <
      Module.finrank ℚ_[5] (inertialTrivField hϖ h₁ h₂) ∧
    ¬ ∀ w ∈ weilInertiaOfLayer (localClassField M_quad).1,
        (principalSeriesWD ℚ_[5] ℚ_[5] χ₁ χ₂).rho w = 1 := by
  intro hϖ p5sq χ₁ χ₂ h₁ h₂ h₂q M_quad
  have hdeg_q : Module.finrank ℚ_[5] (classField ℚ_[5] (localClassField M_quad).1) = 2 := by
    change Module.finrank ℚ_[5] (inertialTrivField hϖ h₁ h₂q) = 2
    rw [finrank_inertialTrivField, relIndex_inertialKernelUnits_padicDirichletChar]
    simpa [MonoidHom.ker_one] using quadCharMod5_nontriv_and_index.2
  have hdeg_4 : Module.finrank ℚ_[5] (inertialTrivField hϖ h₁ h₂) = 4 := by
    rw [finrank_inertialTrivField, relIndex_inertialKernelUnits_padicDirichletChar]
    simpa [MonoidHom.ker_one] using quarticCharMod5_nontriv_and_index.2
  refine ⟨by omega, ?_⟩
  rw [inertialTrivField_minimal_abelian χ₁ χ₂ M_quad]
  intro hle
  have hm1_0 : (-1 : ℚ_[5]ˣ) ∈ unitFiltration ℚ_[5] 0 := by
    rw [mem_unitFiltration_zero]; simp
  have hm1_int : unitFiltrationZeroEquivIntegerUnits (K := ℚ_[5]) ⟨-1, hm1_0⟩ = -1 := by
    apply Units.ext; apply Subtype.ext
    simp [coe_unitFiltrationZeroEquivIntegerUnits]
  have hm1_mod : (padicUnitsToZModPow 5 1 ⟨-1, hm1_0⟩ : (ZMod 5)ˣ) = (-1 : (ZMod 5)ˣ) := by
    apply Units.ext
    change ((PadicInt.unitsToZModPow (p := 5) 1
      ((Units.mapEquiv (Padic.integerRingEquiv 5).toMulEquiv)
        (unitFiltrationZeroEquivIntegerUnits (K := ℚ_[5]) ⟨-1, hm1_0⟩)) :
        (ZMod 5)ˣ) : ZMod 5) = ((-1 : (ZMod 5)ˣ) : ZMod 5)
    rw [hm1_int, PadicInt.coe_unitsToZModPow_apply]
    simp
  have hm1_q : padicDirichletChar 5 1 p5sq quadCharMod5 (-1 : ℚ_[5]ˣ) = 1 := by
    rw [padicDirichletChar_unit 5 1 p5sq quadCharMod5 ⟨-1, hm1_0⟩, hm1_mod]
    have h4 : ((-1 : (ZMod 5)ˣ) : ZMod 5) = 4 := by decide
    change (-1 : ℚ_[5]ˣ) ^ (if ((-1 : (ZMod 5)ˣ) : ZMod 5) = 1 ∨
      ((-1 : (ZMod 5)ˣ) : ZMod 5) = 4 then (0 : ZMod 2) else 1).val = 1
    rw [h4]; simp
  have hm1_1 : χ₁ (-1 : ℚ_[5]ˣ) = 1 := by
    rw [padicDirichletChar_unit 5 1 1 1 ⟨-1, hm1_0⟩]; rfl
  have hm1_4 : χ₂ (-1 : ℚ_[5]ˣ) = 1 :=
    (hle ⟨Subgroup.mem_sup_left ⟨⟨hm1_1, hm1_q⟩, hm1_0⟩, hm1_0⟩).1.2
  rw [padicDirichletChar_unit 5 1 p5sq quarticCharMod5 ⟨-1, hm1_0⟩, hm1_mod] at hm1_4
  have hmem : ∀ u : (ZMod (5 ^ 1))ˣ, u ∈ quarticCharMod5.ker ↔
      (if (u : ZMod 5) = 1 then (0 : ZMod 4) else if (u : ZMod 5) = 2 then 1
        else if (u : ZMod 5) = 4 then 2 else 3) = 0 :=
    mem_ker_cyclicUnitChar padicFiveSqrtNegOne
      (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, padicFiveSqrtNegOne_sq_units]; simp)
      order_four_i5 _ (by decide)
  have h0 := (hmem (-1)).mp hm1_4
  revert h0; decide

end ConcretePadicCharacters

end PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves
