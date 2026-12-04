/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction.KodairaFiberType
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneModule
public import TauCeti.NumberTheory.ClassFieldTheory.ClassField
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Conductor.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Conductor
public import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Correspondence
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Reciprocity
public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.UnitsDecomposition

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Reciprocity
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.AbelianLayer
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.NormSubgroup
import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Abelianization

/-!
# Potentially Good Abelian Base Change for Ramified Principal Series Newforms

Formalizes the Deligne--Mumford / Katz--Mazur finite abelian inertial trivialization extension
$K_b / K$ for twist-minimal ramified principal series newforms
$f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ ($k \ge 2$, $p \mid N$, Li Regime 2: $v_p(N) \ge 2$ or
$p \mid \mathrm{cond}(\chi_f)$, reducible local Weil--Deligne parameter $\chi_1 \oplus \chi_2$),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The companion module
`PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves.CarayolSaitoDpst` builds on these
constructions to formalize $D_{\mathrm{pst}}(V_{f,\mathfrak{p}}^*)$, Fontaine's Weil--Deligne
functor, weak admissibility, Carayol--Saito compatibility, and closed `0`-binder ground realizations
at $p = 3, 5$ and $k = 2, 3$.

## Main definitions

* `padicPrimeUnit`, `IsLiRegimeTwo`, `weilInertia`, `residueWeilNormChar`, `IsSmoothUnitChar`,
  `unitCharConductorExp`, `IsTwistMinimalPrincipalSeries`, `weilCharOfUnitChar`,
  `principalSeriesWD`.
* `inertialKernelUnits`, `inertialTrivNormSubgroup`, `inertialTrivLayer`, `inertialTrivField`,
  `lubinTateLayer`, `galoisEquivInertialTrivField`, `weilRestrictToClassField`,
  `weilSubgroupOfLayer`, `weilInertiaOfLayer`.

## Main results

* `not_isLiRegimeTwo_of_val_one_not_dvd`, `isTwistMinimalPrincipalSeries_of_unramified_left`,
  `weilInertia_le_ker_weilCharOfUnitChar_iff`, `principalSeriesWD_det_and_charpoly`,
  `principalSeriesWD_localEulerPoly_unramified`, `principalSeriesWD_localEulerPoly_one_ramified`,
  `principalSeriesWD_localEulerPoly_both_ramified`.
* `finrank_inertialTrivField`, `finrank_lubinTateLayer_succ`,
  `finrank_inertialTrivField_dvd_lubinTateLayer`, `conductorExponent_inertialTrivField_eq`,
  `inertialTrivField_le_lubinTateLayer`, `weilRestrictToClassField_eq_galEquiv_artin`,
  `inertialTrivField_minimal_abelian`, `principalSeriesWD_trivial_on_inertialTrivField_inertia`,
  `principalSeriesWD_unramified_over_inertialTrivField`,
  `principalSeriesWD_baseChange_localEulerPoly`,
  `inertialTrivField_le_of_trivial_inertia_and_mem_uniformizer`, `tame_baseChange_kodaira_good`.

## References

* P. Deligne and D. Mumford, *The irreducibility of the space of curves of given genus*,
  Publ. Math. IHÉS **36** (1969), 75--109.
* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*,
  Lecture Notes in Math. **349**, Springer (1973), 501--597.
* W.-C. W. Li, *Newforms and functional equations*, Math. Ann. **212** (1975), 285--315.
* J.-P. Serre, *Local Fields*, GTM **67**, Springer (1979).
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Princeton Univ. Press (1985).

## Tags

ramified principal series, local class field theory, Lubin-Tate conductor, Weil-Deligne
representation, potentially good reduction, Kodaira-Neron reduction, Kato Euler system
-/

public noncomputable section

open Polynomial ValuativeRel IsNonarchimedeanLocalField
open TauCeti TauCeti.ClassFieldTheory
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction

namespace PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves

/-- Standard ordered basis `((1, 0), (0, 1))` of `E × E` indexed by `Fin 2`. -/
@[expose] def diag2Basis (E : Type*) [Field E] : Module.Basis (Fin 2) E (E × E) :=
  Module.Basis.ofEquivFun
    { toFun p := ![p.1, p.2]
      invFun v := (v 0, v 1)
      left_inv _ := rfl
      right_inv v := by ext i; fin_cases i <;> rfl
      map_add' _ _ := by ext i; fin_cases i <;> rfl
      map_smul' _ _ := by ext i; fin_cases i <;> rfl }

/-- Evaluation of `diag2Basis E` at index `0` is `(1, 0)`. -/
@[simp] theorem diag2Basis_zero (E : Type*) [Field E] : diag2Basis E 0 = (1, 0) := by
  apply (diag2Basis E).repr.injective
  ext i
  rw [(diag2Basis E).repr_self]
  fin_cases i <;> (simp [diag2Basis]; rfl)

/-- Evaluation of `diag2Basis E` at index `1` is `(0, 1)`. -/
@[simp] theorem diag2Basis_one (E : Type*) [Field E] : diag2Basis E 1 = (0, 1) := by
  apply (diag2Basis E).repr.injective
  ext i
  rw [(diag2Basis E).repr_self]
  fin_cases i <;> (simp [diag2Basis]; rfl)

/-- Determinant and characteristic polynomial of a diagonal endomorphism on `E × E`. -/
theorem diag2_det_and_charpoly {E : Type*} [Field E] (f : Module.End E (E × E))
    (a b : E) (hf : ∀ x : E × E, f x = (a * x.1, b * x.2)) :
    LinearMap.det f = a * b ∧ f.charpoly = (X - C a) * (X - C b) := by
  have hmat : LinearMap.toMatrix (diag2Basis E) (diag2Basis E) f = Matrix.diagonal ![a, b] := by
    ext i j; rw [LinearMap.toMatrix_apply]; fin_cases i <;> fin_cases j
    · change (f (diag2Basis E 0)).1 = a; simp [diag2Basis_zero, hf]
    · change (f (diag2Basis E 1)).1 = 0; simp [diag2Basis_one, hf]
    · change (f (diag2Basis E 0)).2 = 0; simp [diag2Basis_zero, hf]
    · change (f (diag2Basis E 1)).2 = b; simp [diag2Basis_one, hf]
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.det_toMatrix (diag2Basis E), hmat, Matrix.det_diagonal, Fin.prod_univ_two]
    rfl
  · rw [← LinearMap.charpoly_toMatrix _ (diag2Basis E), hmat, Matrix.charpoly_diagonal,
      Fin.prod_univ_two]
    simp

/-- The canonical prime uniformizer $p \in \mathbb{Q}_p^\times$. -/
@[expose] def padicPrimeUnit (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- `padicPrimeUnit p` has normalized valuation $1$ in $\mathbb{Q}_p$. -/
theorem normalizedValuation_padicPrimeUnit (p : ℕ) [Fact p.Prime] :
    normalizedValuation ℚ_[p] (padicPrimeUnit p) = .ofAdd 1 :=
  (isUniformizer_def _).mp (TauCeti.Padic.isUniformizer_natCast_self p)

/-! ### 1. Li Regime 2, Local Weil Characters, Conductors, and Principal Series Parameters -/

section LiRegimeAndWeilCharacters

/-- Li Regime 2 arithmetic condition for $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$ at $p \mid N$:
weight $k \ge 2$ and either $v_p(N) \ge 2$ or $p \mid \mathrm{cond}(\chi_f)$. -/
@[expose] def IsLiRegimeTwo (N k p condChi : ℕ) : Prop :=
  2 ≤ k ∧ p.Prime ∧ p ∣ N ∧ condChi ∣ N ∧ (2 ≤ padicValNat p N ∨ p ∣ condChi)

/-- Unramified Steinberg levels ($v_p(N) = 1$, $p \nmid \mathrm{cond}(\chi_f)$) lie outside
Li Regime 2. -/
theorem not_isLiRegimeTwo_of_val_one_not_dvd {N k p condChi : ℕ}
    (hv : padicValNat p N = 1) (hp_c : ¬ p ∣ condChi) : ¬ IsLiRegimeTwo N k p condChi := by
  rintro ⟨_, _, _, _, h2 | hdvd⟩
  · omega
  · exact hp_c hdvd

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The inertia subgroup $I_K = \ker(\deg_K) \trianglelefteq W_K$ inside the local Weil group. -/
@[expose] def weilInertia : Subgroup (WeilGroup K) := (weilDegree K).ker

instance weilInertia_normal : (weilInertia K).Normal := MonoidHom.normal_ker (weilDegree K)

/-- `weilInertia K` equals the preimage of `inertiaSubgroup K` under `weilToAbsolute K`. -/
theorem weilInertia_eq_comap_inertiaSubgroup :
    weilInertia K = (inertiaSubgroup K).comap (weilToAbsolute K) := ker_weilDegree K

/-- The local Weil norm character $\nu_K(w) = q_K^{\deg_K(w)} \in E^\times$. -/
@[expose] def residueWeilNormChar (E : Type*) [Field E] [CharZero E] : WeilGroup K →* Eˣ where
  toFun w :=
    (Units.mk0 (Nat.card 𝓀[K] : E) (Nat.cast_ne_zero.mpr Nat.card_pos.ne')) ^
      (weilDegree K w).toAdd
  map_one' := by simp
  map_mul' _ _ := by simp [zpow_add]

/-- Explicit value of `residueWeilNormChar K E` in `E`: $\nu_K(w) = q_K^{\deg_K(w)}$. -/
@[simp] theorem residueWeilNormChar_apply (E : Type*) [Field E] [CharZero E] (w : WeilGroup K) :
    (residueWeilNormChar K E w : E) = (Nat.card 𝓀[K] : E) ^ (weilDegree K w).toAdd := by
  simp [residueWeilNormChar]

/-- Inertia lies in the kernel of `residueWeilNormChar K E`. -/
theorem weilInertia_le_ker_residueWeilNormChar (E : Type*) [Field E] [CharZero E] :
    weilInertia K ≤ (residueWeilNormChar K E).ker := fun w hw ↦ by
  have hdeg : weilDegree K w = 1 := hw
  simp [MonoidHom.mem_ker, residueWeilNormChar, hdeg]

/-- On a geometric Frobenius lift ($\deg_K(\mathrm{Frob}) = -1$),
$\nu_K(\mathrm{Frob}) = q_K^{-1}$. -/
theorem residueWeilNormChar_geomFrob (E : Type*) [Field E] [CharZero E] {frob : WeilGroup K}
    (hfrob : weilDegree K frob = Multiplicative.ofAdd (-1)) :
    (residueWeilNormChar K E frob : E) = (Nat.card 𝓀[K] : E)⁻¹ := by
  simp [residueWeilNormChar, hfrob]

/-- Smoothness of a character $\chi : K^\times \to E^\times$: trivial on some $U(K, n)$. -/
@[expose] def IsSmoothUnitChar {E : Type*} [Field E] (χ : Kˣ →* Eˣ) : Prop :=
  ∃ n : ℕ, unitFiltration K n ≤ χ.ker

/-- Conductor exponent $c(\chi)$: least $n$ with $U(K, n) \le \ker\chi$. -/
def unitCharConductorExp {E : Type*} [Field E] (χ : Kˣ →* Eˣ) : ℕ :=
  sInf {n : ℕ | unitFiltration K n ≤ χ.ker}

/-- A smooth character is trivial on $U(K, c(\chi))$. -/
theorem unitFiltration_unitCharConductorExp_le_ker {E : Type*} [Field E] {χ : Kˣ →* Eˣ}
    (hχ : IsSmoothUnitChar K χ) : unitFiltration K (unitCharConductorExp K χ) ≤ χ.ker :=
  Nat.sInf_mem (s := {n : ℕ | unitFiltration K n ≤ χ.ker}) hχ

/-- Conductor characterization: $c(\chi) \le n \iff U(K, n) \le \ker\chi$. -/
theorem unitCharConductorExp_le_iff {E : Type*} [Field E] {χ : Kˣ →* Eˣ}
    (hχ : IsSmoothUnitChar K χ) {n : ℕ} :
    unitCharConductorExp K χ ≤ n ↔ unitFiltration K n ≤ χ.ker :=
  ⟨fun h ↦ (unitFiltration_antitone h).trans (unitFiltration_unitCharConductorExp_le_ker K hχ),
    fun h ↦ Nat.sInf_le h⟩

/-- A smooth character has conductor $0$ iff it is unramified ($U(K, 0) \le \ker\chi$). -/
theorem unitCharConductorExp_eq_zero_iff {E : Type*} [Field E] {χ : Kˣ →* Eˣ}
    (hχ : IsSmoothUnitChar K χ) :
    unitCharConductorExp K χ = 0 ↔ unitFiltration K 0 ≤ χ.ker := by
  rw [← Nat.le_zero, unitCharConductorExp_le_iff K hχ]

/-- The product of two smooth characters is smooth. -/
theorem isSmoothUnitChar_mul {E : Type*} [Field E] {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    IsSmoothUnitChar K (χ₁ * χ₂) := by
  refine ⟨max (unitCharConductorExp K χ₁) (unitCharConductorExp K χ₂), fun u hu ↦ ?_⟩
  have h1 : χ₁ u = 1 := ((unitCharConductorExp_le_iff K h₁).mp (le_max_left _ _)) hu
  have h2 : χ₂ u = 1 := ((unitCharConductorExp_le_iff K h₂).mp (le_max_right _ _)) hu
  rw [MonoidHom.mem_ker, MonoidHom.mul_apply, h1, h2, mul_one]

/-- Twist-minimality of a local principal series character pair $(\chi_1, \chi_2)$: no smooth
character twist strictly reduces $c(\chi_1) + c(\chi_2)$. -/
@[expose] def IsTwistMinimalPrincipalSeries {E : Type*} [Field E]
    (χ₁ χ₂ : Kˣ →* Eˣ) : Prop :=
  ∀ ψ : Kˣ →* Eˣ, IsSmoothUnitChar K ψ →
    unitCharConductorExp K χ₁ + unitCharConductorExp K χ₂ ≤
      unitCharConductorExp K (χ₁ * ψ) + unitCharConductorExp K (χ₂ * ψ)

/-- **Automatic twist-minimality**: whenever $\chi_1$ is unramified and $\chi_2$ is smooth,
$(\chi_1, \chi_2)$ is unconditionally twist-minimal. -/
theorem isTwistMinimalPrincipalSeries_of_unramified_left {E : Type*} [Field E]
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : unitFiltration K 0 ≤ χ₁.ker)
    (h₂ : IsSmoothUnitChar K χ₂) : IsTwistMinimalPrincipalSeries K χ₁ χ₂ := by
  have h₁s : IsSmoothUnitChar K χ₁ := ⟨0, h₁⟩
  have hc₁ : unitCharConductorExp K χ₁ = 0 :=
    (unitCharConductorExp_eq_zero_iff K h₁s).mpr h₁
  intro ψ hψ
  rw [hc₁, zero_add]
  let m := max (unitCharConductorExp K (χ₁ * ψ)) (unitCharConductorExp K (χ₂ * ψ))
  have hm₁ : unitFiltration K m ≤ (χ₁ * ψ).ker :=
    (unitCharConductorExp_le_iff K (isSmoothUnitChar_mul K h₁s hψ)).mp (le_max_left _ _)
  have hm₂ : unitFiltration K m ≤ (χ₂ * ψ).ker :=
    (unitCharConductorExp_le_iff K (isSmoothUnitChar_mul K h₂ hψ)).mp (le_max_right _ _)
  have hle : unitCharConductorExp K χ₂ ≤ m := by
    rw [unitCharConductorExp_le_iff K h₂]
    intro u hu
    have hχ₁u : χ₁ u = 1 := h₁ (unitFiltration_antitone (Nat.zero_le m) hu)
    have h1ψ : χ₁ u * ψ u = 1 := hm₁ hu
    have h2ψ : χ₂ u * ψ u = 1 := hm₂ hu
    rw [hχ₁u, one_mul] at h1ψ; rw [h1ψ, mul_one] at h2ψ; exact h2ψ
  exact hle.trans (max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _))

section CharZeroTransport
variable [CharZero K]

/-- Transport of $\chi : K^\times \to E^\times$ to $W_K$ via `localWeilArtinEquiv K`. -/
@[expose] def weilCharOfUnitChar {E : Type*} [Field E] (χ : Kˣ →* Eˣ) : WeilGroup K →* Eˣ :=
  χ.comp ((localWeilArtinEquiv K).symm.toMonoidHom.comp (QuotientGroup.mk' _))

/-- Evaluation of `weilCharOfUnitChar K χ` on a Weil lift of `localWeilArtinEquiv K x`. -/
theorem weilCharOfUnitChar_apply_of_mk_eq {E : Type*} [Field E] (χ : Kˣ →* Eˣ)
    {w : WeilGroup K} {x : Kˣ}
    (hw : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K x) :
    weilCharOfUnitChar K χ w = χ x := by
  change χ ((localWeilArtinEquiv K).symm (QuotientGroup.mk w)) = χ x
  rw [hw, ContinuousMulEquiv.symm_apply_apply]

/-- Reciprocity dictionary: $w \in I_K \iff x \in U(K, 0)$ when $[w] = \mathrm{Art}_K(x)$. -/
theorem mem_weilInertia_iff_mem_unitFiltration_zero {w : WeilGroup K} {x : Kˣ}
    (hw : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K x) :
    w ∈ weilInertia K ↔ x ∈ unitFiltration K 0 := by
  change weilDegree K w = 1 ↔ x ∈ unitFiltration K 0
  rw [← ker_normalizedValuation K, MonoidHom.mem_ker, ← weilDegreeAbelianization_mk K w, hw,
    localWeilArtinEquiv_apply, weilDegreeAbelianization_weilArtinMap]

/-- Every uniformizer $\varpi$ yields a geometric Frobenius lift representing $\varpi^{-1}$. -/
theorem exists_geomFrob_of_uniformizer {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) :
    ∃ frob : WeilGroup K,
      (QuotientGroup.mk frob : TopologicalAbelianization (WeilGroup K)) =
        localWeilArtinEquiv K ϖ⁻¹ ∧
      weilDegree K frob = Multiplicative.ofAdd (-1) := by
  obtain ⟨frob, hfrob⟩ := QuotientGroup.mk_surjective (localWeilArtinEquiv K ϖ⁻¹)
  refine ⟨frob, hfrob, ?_⟩
  rw [← weilDegreeAbelianization_mk K frob, hfrob, localWeilArtinEquiv_apply,
    weilDegreeAbelianization_weilArtinMap, map_inv, hϖ]
  rfl

/-- **Inertia-to-units dictionary**: `weilCharOfUnitChar K χ` kills $I_K$ iff $\chi$ kills
$U(K, 0) = \mathcal{O}_K^\times$. -/
theorem weilInertia_le_ker_weilCharOfUnitChar_iff {E : Type*} [Field E] (χ : Kˣ →* Eˣ) :
    weilInertia K ≤ (weilCharOfUnitChar K χ).ker ↔ unitFiltration K 0 ≤ χ.ker := by
  constructor
  · intro hI u hu
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (localWeilArtinEquiv K u)
    have h1 : weilCharOfUnitChar K χ w = 1 :=
      hI ((mem_weilInertia_iff_mem_unitFiltration_zero K hw).mpr hu)
    rwa [weilCharOfUnitChar_apply_of_mk_eq K χ hw] at h1
  · intro hU w hw
    let x : Kˣ := (localWeilArtinEquiv K).symm (QuotientGroup.mk w)
    have hwx : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
        localWeilArtinEquiv K x := ((localWeilArtinEquiv K).apply_symm_apply _).symm
    rw [MonoidHom.mem_ker, weilCharOfUnitChar_apply_of_mk_eq K χ hwx]
    exact hU ((mem_weilInertia_iff_mem_unitFiltration_zero K hwx).mp hw)

/-- The reducible 2-dimensional principal series Weil--Deligne representation
$\mathrm{WD}(\pi_p) = (\chi_1 \oplus \chi_2, N = 0)$ on $E \times E$. -/
@[expose] def principalSeriesWD (E : Type*) [Field E] [CharZero E] (χ₁ χ₂ : Kˣ →* Eˣ) :
    WDRep E (residueWeilNormChar K E) (E × E) :=
  (WDRep.ofChar E (residueWeilNormChar K E) (weilCharOfUnitChar K χ₁)).directSum
    (WDRep.ofChar E (residueWeilNormChar K E) (weilCharOfUnitChar K χ₂))

/-- Principal series Weil--Deligne representations have trivial monodromy ($N = 0$). -/
@[simp] theorem principalSeriesWD_monodromy_eq_zero (E : Type*) [Field E] [CharZero E]
    (χ₁ χ₂ : Kˣ →* Eˣ) : (principalSeriesWD K E χ₁ χ₂).monodromy = 0 :=
  LinearMap.ext fun _ ↦ rfl

/-- Determinant and characteristic polynomial of `principalSeriesWD K E χ₁ χ₂`. -/
theorem principalSeriesWD_det_and_charpoly (E : Type*) [Field E] [CharZero E]
    (χ₁ χ₂ : Kˣ →* Eˣ) {w : WeilGroup K} {x : Kˣ}
    (hw : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K x) :
    LinearMap.det ((principalSeriesWD K E χ₁ χ₂).rho w : Module.End E (E × E)) =
      (χ₁ x : E) * (χ₂ x : E) ∧
    ((principalSeriesWD K E χ₁ χ₂).rho w : Module.End E (E × E)).charpoly =
      (X - C (χ₁ x : E)) * (X - C (χ₂ x : E)) :=
  diag2_det_and_charpoly _ (χ₁ x : E) (χ₂ x : E) fun _ ↦ by
    ext <;> simp [principalSeriesWD, weilCharOfUnitChar_apply_of_mk_eq K _ hw]

/-- Local Euler polynomial (both unramified): $(1 - \chi_1(x) X)(1 - \chi_2(x) X)$. -/
theorem principalSeriesWD_localEulerPoly_unramified (E : Type*) [Field E] [CharZero E]
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : unitFiltration K 0 ≤ χ₁.ker)
    (h₂ : unitFiltration K 0 ≤ χ₂.ker) {frob : WeilGroup K} {x : Kˣ}
    (hfrob : (QuotientGroup.mk frob : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K x) :
    (principalSeriesWD K E χ₁ χ₂).localEulerPoly (weilInertia K) frob =
      (1 - C (χ₁ x : E) * X) * (1 - C (χ₂ x : E) * X) := by
  have hI₁ := (weilInertia_le_ker_weilCharOfUnitChar_iff K χ₁).mpr h₁
  have hI₂ := (weilInertia_le_ker_weilCharOfUnitChar_iff K χ₂).mpr h₂
  rw [principalSeriesWD, WDRep.localEulerPoly_directSum,
    WDRep.localEulerPoly_ofChar_of_le _ _ hI₁, WDRep.localEulerPoly_ofChar_of_le _ _ hI₂,
    weilCharOfUnitChar_apply_of_mk_eq K χ₁ hfrob,
    weilCharOfUnitChar_apply_of_mk_eq K χ₂ hfrob]

/-- Local Euler polynomial (Li Regime 2, $\chi_1$ unramified, $\chi_2$ ramified):
$P_{\chi_1 \oplus \chi_2}(X) = 1 - \chi_1(x) X$. -/
theorem principalSeriesWD_localEulerPoly_one_ramified (E : Type*) [Field E] [CharZero E]
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : unitFiltration K 0 ≤ χ₁.ker)
    (h₂ : ¬ unitFiltration K 0 ≤ χ₂.ker) {frob : WeilGroup K} {x : Kˣ}
    (hfrob : (QuotientGroup.mk frob : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K x) :
    (principalSeriesWD K E χ₁ χ₂).localEulerPoly (weilInertia K) frob =
      1 - C (χ₁ x : E) * X := by
  have hI₁ := (weilInertia_le_ker_weilCharOfUnitChar_iff K χ₁).mpr h₁
  have hI₂ : ¬ weilInertia K ≤ (weilCharOfUnitChar K χ₂).ker :=
    mt (weilInertia_le_ker_weilCharOfUnitChar_iff K χ₂).mp h₂
  rw [principalSeriesWD, WDRep.localEulerPoly_directSum,
    WDRep.localEulerPoly_ofChar_of_le _ _ hI₁, WDRep.localEulerPoly_ofChar_of_not_le _ _ hI₂,
    mul_one, weilCharOfUnitChar_apply_of_mk_eq K χ₁ hfrob]

/-- Local Euler polynomial (Li Regime 2, both ramified): $P_{\chi_1 \oplus \chi_2}(X) = 1$. -/
theorem principalSeriesWD_localEulerPoly_both_ramified (E : Type*) [Field E] [CharZero E]
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : ¬ unitFiltration K 0 ≤ χ₁.ker)
    (h₂ : ¬ unitFiltration K 0 ≤ χ₂.ker) (frob : WeilGroup K) :
    (principalSeriesWD K E χ₁ χ₂).localEulerPoly (weilInertia K) frob = 1 := by
  have hI₁ : ¬ weilInertia K ≤ (weilCharOfUnitChar K χ₁).ker :=
    mt (weilInertia_le_ker_weilCharOfUnitChar_iff K χ₁).mp h₁
  have hI₂ : ¬ weilInertia K ≤ (weilCharOfUnitChar K χ₂).ker :=
    mt (weilInertia_le_ker_weilCharOfUnitChar_iff K χ₂).mp h₂
  rw [principalSeriesWD, WDRep.localEulerPoly_directSum,
    WDRep.localEulerPoly_ofChar_of_not_le _ _ hI₁,
    WDRep.localEulerPoly_ofChar_of_not_le _ _ hI₂, mul_one]

end CharZeroTransport
end LiRegimeAndWeilCharacters

/-! ### 2. Explicit Finite Abelian Inertial Trivialization Extension $K_b / K$ via Local CFT -/

section InertialTrivializationExtension

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable {E : Type*} [Field E]

/-- Inertial kernel subgroup $U_b = \ker(\chi_1) \cap \ker(\chi_2) \cap U(K, 0) \le K^\times$. -/
@[expose] def inertialKernelUnits (χ₁ χ₂ : Kˣ →* Eˣ) : Subgroup Kˣ :=
  χ₁.ker ⊓ χ₂.ker ⊓ unitFiltration K 0

/-- Membership characterization for `inertialKernelUnits χ₁ χ₂`. -/
@[simp] theorem mem_inertialKernelUnits {χ₁ χ₂ : Kˣ →* Eˣ} {x : Kˣ} :
    x ∈ inertialKernelUnits χ₁ χ₂ ↔
      χ₁ x = 1 ∧ χ₂ x = 1 ∧ x ∈ unitFiltration K 0 := by
  simp [inertialKernelUnits, and_assoc]

/-- $U(K, \max(c(\chi_1), c(\chi_2))) \le U_b$ for smooth characters $\chi_1, \chi_2$. -/
theorem unitFiltration_max_le_inertialKernelUnits {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    unitFiltration K (max (unitCharConductorExp K χ₁) (unitCharConductorExp K χ₂)) ≤
      inertialKernelUnits χ₁ χ₂ :=
  le_inf (le_inf ((unitCharConductorExp_le_iff K h₁).mp (le_max_left _ _))
    ((unitCharConductorExp_le_iff K h₂).mp (le_max_right _ _)))
    (unitFiltration_antitone (Nat.zero_le _))

/-- $(U_b \cdot \varpi^{\mathbb{Z}}) \cap U(K, 0) = U_b$ for any uniformizer $\varpi$. -/
theorem inertialKernelUnits_sup_zpowers_inf_zero {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (χ₁ χ₂ : Kˣ →* Eˣ) :
    (inertialKernelUnits χ₁ χ₂ ⊔ Subgroup.zpowers ϖ) ⊓ unitFiltration K 0 =
      inertialKernelUnits χ₁ χ₂ := by
  refine le_antisymm (fun x ⟨hx, hx0⟩ ↦ ?_) (le_inf le_sup_left inf_le_right)
  obtain ⟨u, hu, _, ⟨m, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
  have hu0 : normalizedValuation K u = 1 := (ker_normalizedValuation K).ge hu.2
  have hx0' : normalizedValuation K (u * ϖ ^ m) = 1 := (ker_normalizedValuation K).ge hx0
  rw [map_mul, hu0, one_mul, map_zpow] at hx0'
  have hm : m = 0 := (IsMulTorsionFree.zpow_eq_one_iff_right (by simp [hϖ])).mp hx0'
  simpa [hm] using hu

/-- Index formula $[K^\times : U_b \cdot \varpi^{\mathbb{Z}}] = [U(K, 0) : U_b]$. -/
theorem index_inertialKernelUnits_sup_zpowers {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (χ₁ χ₂ : Kˣ →* Eˣ) :
    (inertialKernelUnits χ₁ χ₂ ⊔ Subgroup.zpowers ϖ).index =
      (inertialKernelUnits χ₁ χ₂).relIndex (unitFiltration K 0) := by
  have htop :
      (inertialKernelUnits χ₁ χ₂ ⊔ Subgroup.zpowers ϖ) ⊔ unitFiltration K 0 = ⊤ := by
    rw [eq_top_iff, ← unitFiltration_zero_sup_zpowers_eq_top hϖ]
    exact sup_le le_sup_right (le_sup_right.trans le_sup_left)
  rw [← Subgroup.relIndex_top_right, ← htop, Subgroup.relIndex_sup_left,
    ← Subgroup.inf_relIndex_right, inertialKernelUnits_sup_zpowers_inf_zero hϖ χ₁ χ₂]

variable [CharZero K]

/-- The open finite-index norm subgroup $N_b = U_b \cdot \varpi^{\mathbb{Z}}$ in
`LocalNormSubgroups K`. -/
@[expose] def inertialTrivNormSubgroup {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁)
    (h₂ : IsSmoothUnitChar K χ₂) : LocalNormSubgroups K :=
  let r := max (unitCharConductorExp K χ₁) (unitCharConductorExp K χ₂)
  have hle : (unitFiltrationSupZpowers hϖ r).1.toSubgroup ≤
      inertialKernelUnits χ₁ χ₂ ⊔ Subgroup.zpowers ϖ := by
    rw [unitFiltrationSupZpowers_toSubgroup]
    exact sup_le_sup_right (unitFiltration_max_le_inertialKernelUnits h₁ h₂) _
  ⟨⟨inertialKernelUnits χ₁ χ₂ ⊔ Subgroup.zpowers ϖ,
      Subgroup.isOpen_mono hle (unitFiltrationSupZpowers hϖ r).1.isOpen⟩,
    @Subgroup.finiteIndex_of_le _ _ _ _ (unitFiltrationSupZpowers hϖ r).2 hle⟩

/-- The finite abelian Galois layer in $G_K$ attached to $N_b$. -/
@[expose] def inertialTrivLayer {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁)
    (h₂ : IsSmoothUnitChar K χ₂) : AbelianLayer (AbsoluteGaloisGroup K) :=
  localClassField (inertialTrivNormSubgroup hϖ h₁ h₂)

/-- The explicit finite abelian inertial trivialization extension $K_b / K$ inside
`SeparableClosure K`. -/
@[expose] def inertialTrivField {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁)
    (h₂ : IsSmoothUnitChar K χ₂) : IntermediateField K (SeparableClosure K) :=
  classField K (inertialTrivLayer hϖ h₁ h₂).1

/-- The maximal Lubin--Tate conductor-$p^r$ class field $K_{\mathrm{LT}, r} / K$. -/
@[expose] def lubinTateLayer {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1) (r : ℕ) :
    IntermediateField K (SeparableClosure K) :=
  classField K (localClassField (unitFiltrationSupZpowers hϖ r)).1

instance finiteDimensional_inertialTrivField {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    FiniteDimensional K (inertialTrivField hϖ h₁ h₂) :=
  finiteDimensional_classField _

/-- $K_b / K$ is a finite abelian Galois extension. -/
theorem isAbelianGalois_inertialTrivField {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    IsAbelianGalois K (inertialTrivField hϖ h₁ h₂) :=
  isAbelianGalois_classField_iff.mpr (inertialTrivLayer hϖ h₁ h₂).2

/-- $K_b$ embeds inside the Lubin--Tate conductor-$p^r$ layer for
$r = \max(c(\chi_1), c(\chi_2))$. -/
theorem inertialTrivField_le_lubinTateLayer {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    inertialTrivField hϖ h₁ h₂ ≤
      lubinTateLayer hϖ (max (unitCharConductorExp K χ₁) (unitCharConductorExp K χ₂)) := by
  refine (localClassField_orderReversing _ _).mp ?_
  change (unitFiltrationSupZpowers hϖ _).1.toSubgroup ≤ _
  rw [unitFiltrationSupZpowers_toSubgroup]
  exact sup_le_sup_right (unitFiltration_max_le_inertialKernelUnits h₁ h₂) _

/-- Canonical Artin reciprocity isomorphism $K^\times / N_b \simeq \mathrm{Gal}(K_b / K)$. -/
@[expose] def galoisEquivInertialTrivField {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    Kˣ ⧸ (inertialTrivNormSubgroup hϖ h₁ h₂).1.toSubgroup ≃*
      Gal(inertialTrivField hϖ h₁ h₂/K) :=
  (localClassFieldGaloisEquiv (inertialTrivNormSubgroup hϖ h₁ h₂)).trans
    (galClassFieldEquiv (inertialTrivLayer hϖ h₁ h₂).1).symm

private theorem finrank_localClassField (N : LocalNormSubgroups K) :
    Module.finrank K (classField K (localClassField N).1) = N.1.toSubgroup.index := by
  rw [localClassField_index N, NormalLayer.degree_eq_natCard_gal,
    Nat.card_congr (galClassFieldEquiv (localClassField N).1).symm.toEquiv,
    IsGalois.card_aut_eq_finrank]

/-- Exact field degree: $[K_b : K] = [U(K, 0) : U_b]$. -/
theorem finrank_inertialTrivField {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    Module.finrank K (inertialTrivField hϖ h₁ h₂) =
      (inertialKernelUnits χ₁ χ₂).relIndex (unitFiltration K 0) := by
  rw [inertialTrivField, inertialTrivLayer, finrank_localClassField]
  exact index_inertialKernelUnits_sup_zpowers hϖ χ₁ χ₂

/-- Exact Lubin--Tate layer degree: $[K_{\mathrm{LT}, s + 1} : K] = (q_K - 1) q_K^s$. -/
theorem finrank_lubinTateLayer_succ {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) (s : ℕ) :
    Module.finrank K (lubinTateLayer hϖ (s + 1)) =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ s := by
  rw [lubinTateLayer, finrank_localClassField, unitFiltrationSupZpowers_toSubgroup,
    index_unitFiltration_sup_zpowers hϖ, relIndex_unitFiltration_succ_zero]

/-- Degree divisibility: $[K_b : K] \mid [K_{\mathrm{LT}, r} : K]$. -/
theorem finrank_inertialTrivField_dvd_lubinTateLayer {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    Module.finrank K (inertialTrivField hϖ h₁ h₂) ∣
      Module.finrank K
        (lubinTateLayer hϖ
          (max (unitCharConductorExp K χ₁) (unitCharConductorExp K χ₂))) := by
  rw [inertialTrivField, inertialTrivLayer, lubinTateLayer, finrank_localClassField,
    finrank_localClassField, unitFiltrationSupZpowers_toSubgroup]
  exact Subgroup.index_dvd_of_le
    (sup_le_sup_right (unitFiltration_max_le_inertialKernelUnits h₁ h₂) _)

/-- **Exact conductor exponent of $K_b / K$**: $c(K_b / K) = \max(c(\chi_1), c(\chi_2))$. -/
theorem conductorExponent_inertialTrivField_eq {ϖ : Kˣ}
    (hϖ : normalizedValuation K ϖ = .ofAdd 1) {χ₁ χ₂ : Kˣ →* Eˣ}
    (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂) :
    conductorExponent K (inertialTrivField hϖ h₁ h₂) =
      max (unitCharConductorExp K χ₁) (unitCharConductorExp K χ₂) := by
  refine eq_of_forall_ge_iff fun n ↦ ?_
  change conductorExponent K (classField K (localClassField _).1) ≤ n ↔ _
  rw [conductorExponent_localClassField_le_iff, max_le_iff,
    unitCharConductorExp_le_iff K h₁, unitCharConductorExp_le_iff K h₂]
  have hsub : unitFiltration K n ≤ unitFiltration K 0 := unitFiltration_antitone (Nat.zero_le n)
  constructor
  · intro hn
    have hinf : unitFiltration K n ≤ inertialKernelUnits χ₁ χ₂ := by
      rw [← inertialKernelUnits_sup_zpowers_inf_zero hϖ χ₁ χ₂]; exact le_inf hn hsub
    exact ⟨hinf.trans (inf_le_left.trans inf_le_left),
      hinf.trans (inf_le_left.trans inf_le_right)⟩
  · rintro ⟨hn₁, hn₂⟩
    exact (le_inf (le_inf hn₁ hn₂) hsub).trans le_sup_left

/-- Restriction $W_K \to \mathrm{Gal}(\mathrm{classField}\,K\,V / K)$. -/
@[expose] def weilRestrictToClassField (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    WeilGroup K →* Gal(classField K V/K) :=
  (AlgEquiv.restrictNormalHom (classField K V)).comp
    ((absoluteGaloisGroupRestrictEquiv K).toMonoidHom.comp (weilToAbsolute K))

/-- Open subgroup $W_L \le W_K$ fixing `classField K V` pointwise. -/
@[expose] def weilSubgroupOfLayer (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    Subgroup (WeilGroup K) := (weilRestrictToClassField V).ker

instance weilSubgroupOfLayer_normal (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    (weilSubgroupOfLayer V).Normal := MonoidHom.normal_ker _

/-- Inertia subgroup $I_L = W_L \cap I_K \trianglelefteq W_L$ of `classField K V`. -/
@[expose] def weilInertiaOfLayer (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    Subgroup (WeilGroup K) := weilSubgroupOfLayer V ⊓ weilInertia K

instance weilInertiaOfLayer_normal (V : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    (weilInertiaOfLayer V).Normal := Subgroup.normal_inf_normal _ _

/-- Reciprocity compatibility: a Weil lift of $\mathrm{Art}_K(x)$ restricts to the Artin symbol
of $x$ in $\mathrm{Gal}(\mathrm{classField}\,K\,V / K)$. -/
theorem weilRestrictToClassField_eq_galEquiv_artin (N : LocalNormSubgroups K)
    {w : WeilGroup K} {x : Kˣ}
    (hw : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K x) :
    weilRestrictToClassField (localClassField N).1 w =
      (galClassFieldEquiv (localClassField N).1).symm
        (localClassFieldGaloisEquiv N (QuotientGroup.mk x)) := by
  let V := (localClassField N).1
  let hV := (localClassField N).2
  have hσ : (weilToAbsolute K w : Field.absoluteGaloisGroupAbelianization K) =
      (localClassFormation K).fieldArtinMap x := by
    rw [(localClassFormation K).fieldArtinMap_apply, ← artinMap_apply]
    exact localWeilArtinEquiv_compat K x w hw
  have hart := artinMap_localGroundEquiv_of_mk_eq_fieldArtinMap K (localClassFormation K) V x
    (weilToAbsolute K w) hσ
  have hgal_eq : localAbelianArtinHom K hV x =
      (NormalLayer.galOfOpenNormalEquiv V).symm
        (absoluteGaloisGroupRestrictEquiv K (weilToAbsolute K w) :
          AbsoluteGaloisGroup K ⧸ V.toSubgroup) := by
    apply (abelianizationGalEquiv hV).symm.injective
    rw [abelianizationGalEquiv_symm_apply, abelianizationGalEquiv_symm_apply]
    exact Additive.ofMul.injective ((of_localAbelianArtinHom hV x).trans hart)
  rw [localClassFieldGaloisEquiv_mk]
  change AlgEquiv.restrictNormalHom (classField K V)
      (absoluteGaloisGroupRestrictEquiv K (weilToAbsolute K w)) =
    (galClassFieldEquiv V).symm (localAbelianArtinHom K hV x)
  rw [hgal_eq, MulEquiv.eq_symm_apply, MulEquiv.eq_symm_apply]
  exact galOfOpenNormalEquiv_galClassFieldEquiv_restrictNormalHom V
    (absoluteGaloisGroupRestrictEquiv K (weilToAbsolute K w))

/-- Membership in `weilSubgroupOfLayer` corresponds to membership in the local norm subgroup. -/
theorem mem_weilSubgroupOfLayer_iff_mem_norm (N : LocalNormSubgroups K)
    {w : WeilGroup K} {x : Kˣ}
    (hw : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K x) :
    w ∈ weilSubgroupOfLayer (localClassField N).1 ↔ x ∈ N.1.toSubgroup := by
  rw [weilSubgroupOfLayer, MonoidHom.mem_ker, weilRestrictToClassField_eq_galEquiv_artin N hw,
    EmbeddingLike.map_eq_one_iff, EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]

/-- **Minimality of $K_b$**: an abelian norm subgroup $M$ trivializes inertia of
$\chi_1 \oplus \chi_2$ iff $M \cap U(K, 0) \le U_b$. -/
theorem inertialTrivField_minimal_abelian [CharZero E]
    (χ₁ χ₂ : Kˣ →* Eˣ) (M : LocalNormSubgroups K) :
    (∀ w ∈ weilInertiaOfLayer (localClassField M).1,
        (principalSeriesWD K E χ₁ χ₂).rho w = 1) ↔
      M.1.toSubgroup ⊓ unitFiltration K 0 ≤ inertialKernelUnits χ₁ χ₂ := by
  constructor
  · intro htriv x ⟨hxM, hx0⟩
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (localWeilArtinEquiv K x)
    have hρ := htriv w ⟨(mem_weilSubgroupOfLayer_iff_mem_norm M hw).mpr hxM,
      (mem_weilInertia_iff_mem_unitFiltration_zero K hw).mpr hx0⟩
    refine ⟨⟨Units.ext ?_, Units.ext ?_⟩, hx0⟩
    · simpa [principalSeriesWD, weilCharOfUnitChar_apply_of_mk_eq K χ₁ hw] using
        congrArg (fun e : (E × E) ≃ₗ[E] (E × E) ↦ (e (1, 0)).1) hρ
    · simpa [principalSeriesWD, weilCharOfUnitChar_apply_of_mk_eq K χ₂ hw] using
        congrArg (fun e : (E × E) ≃ₗ[E] (E × E) ↦ (e (0, 1)).2) hρ
  · intro hle w ⟨hwM, hwI⟩
    let x : Kˣ := (localWeilArtinEquiv K).symm (QuotientGroup.mk w)
    have hwx : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) =
        localWeilArtinEquiv K x := ((localWeilArtinEquiv K).apply_symm_apply _).symm
    have hxU : x ∈ inertialKernelUnits χ₁ χ₂ :=
      hle ⟨(mem_weilSubgroupOfLayer_iff_mem_norm M hwx).mp hwM,
        (mem_weilInertia_iff_mem_unitFiltration_zero K hwx).mp hwI⟩
    have h1 : weilCharOfUnitChar K χ₁ w = 1 := by
      rw [weilCharOfUnitChar_apply_of_mk_eq K χ₁ hwx]; exact hxU.1.1
    have h2 : weilCharOfUnitChar K χ₂ w = 1 := by
      rw [weilCharOfUnitChar_apply_of_mk_eq K χ₂ hwx]; exact hxU.1.2
    ext ⟨a, b⟩
    · change (weilCharOfUnitChar K χ₁ w : E) * a = a; rw [h1, Units.val_one, one_mul]
    · change (weilCharOfUnitChar K χ₂ w : E) * b = b; rw [h2, Units.val_one, one_mul]

/-- **Inertial trivialization theorem**: $I_{K_b}$ acts strictly trivially on
$\chi_1 \oplus \chi_2$. -/
theorem principalSeriesWD_trivial_on_inertialTrivField_inertia [CharZero E]
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂)
    {w : WeilGroup K} (hw : w ∈ weilInertiaOfLayer (inertialTrivLayer hϖ h₁ h₂).1) :
    (principalSeriesWD K E χ₁ χ₂).rho w = 1 :=
  (inertialTrivField_minimal_abelian χ₁ χ₂ (inertialTrivNormSubgroup hϖ h₁ h₂)).mpr
    (inertialKernelUnits_sup_zpowers_inf_zero hϖ χ₁ χ₂).le w hw

/-- After base change to $K_b$, $V^{I_{K_b}, N=0} = \top$ and $a(V|_{W_{K_b}}) = 0$. -/
theorem principalSeriesWD_unramified_over_inertialTrivField [CharZero E]
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂)
    (F : RamificationFiltration (weilInertiaOfLayer (inertialTrivLayer hϖ h₁ h₂).1)) :
    (principalSeriesWD K E χ₁ χ₂).inertiaMonodromyFixed
        (weilInertiaOfLayer (inertialTrivLayer hϖ h₁ h₂).1) = ⊤ ∧
    (principalSeriesWD K E χ₁ χ₂).wdArtinConductor F = 0 := by
  have htriv : ∀ w ∈ weilInertiaOfLayer (inertialTrivLayer hϖ h₁ h₂).1,
      (principalSeriesWD K E χ₁ χ₂).rho w = 1 :=
    fun _ hw ↦ principalSeriesWD_trivial_on_inertialTrivField_inertia hϖ h₁ h₂ hw
  have hN0 := principalSeriesWD_monodromy_eq_zero K E χ₁ χ₂
  refine ⟨eq_top_iff.mpr fun v _ ↦ (WDRep.mem_inertiaMonodromyFixed _ _).mpr
      ⟨(WDRep.mem_inertiaFixed _ _).mpr fun w hw ↦ by rw [htriv w hw]; rfl,
        (WDRep.mem_monodromyFixed _).mpr (by rw [hN0]; rfl)⟩,
    ((principalSeriesWD K E χ₁ χ₂).wdArtinConductor_eq_zero_iff F).mpr ⟨htriv, hN0⟩⟩

/-- Over $K_b$, a geometric Frobenius lift $\mathrm{Frob}_\varpi \in W_{K_b}$ yields the full
degree-$2$ Euler polynomial $(1 - \chi_1(\varpi^{-1}) X)(1 - \chi_2(\varpi^{-1}) X)$. -/
theorem principalSeriesWD_baseChange_localEulerPoly [CharZero E]
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂)
    {frob : WeilGroup K}
    (hfrob : (QuotientGroup.mk frob : TopologicalAbelianization (WeilGroup K)) =
      localWeilArtinEquiv K ϖ⁻¹) :
    frob ∈ weilSubgroupOfLayer (inertialTrivLayer hϖ h₁ h₂).1 ∧
    (principalSeriesWD K E χ₁ χ₂).localEulerPoly
        (weilInertiaOfLayer (inertialTrivLayer hϖ h₁ h₂).1) frob =
      (1 - C (χ₁ ϖ⁻¹ : E) * X) * (1 - C (χ₂ ϖ⁻¹ : E) * X) := by
  have hmem : frob ∈ weilSubgroupOfLayer (inertialTrivLayer hϖ h₁ h₂).1 := by
    rw [inertialTrivLayer, mem_weilSubgroupOfLayer_iff_mem_norm _ hfrob]
    exact Subgroup.mem_sup_right (inv_mem (Subgroup.mem_zpowers ϖ))
  have hI₁ : weilInertiaOfLayer (inertialTrivLayer hϖ h₁ h₂).1 ≤
      (weilCharOfUnitChar K χ₁).ker := fun w hw ↦ Units.ext (by
    simpa [principalSeriesWD] using congrArg (fun e : (E × E) ≃ₗ[E] (E × E) ↦ (e (1, 0)).1)
      (principalSeriesWD_trivial_on_inertialTrivField_inertia hϖ h₁ h₂ hw))
  have hI₂ : weilInertiaOfLayer (inertialTrivLayer hϖ h₁ h₂).1 ≤
      (weilCharOfUnitChar K χ₂).ker := fun w hw ↦ Units.ext (by
    simpa [principalSeriesWD] using congrArg (fun e : (E × E) ≃ₗ[E] (E × E) ↦ (e (0, 1)).2)
      (principalSeriesWD_trivial_on_inertialTrivField_inertia hϖ h₁ h₂ hw))
  refine ⟨hmem, ?_⟩
  rw [principalSeriesWD, WDRep.localEulerPoly_directSum,
    WDRep.localEulerPoly_ofChar_of_le _ _ hI₁, WDRep.localEulerPoly_ofChar_of_le _ _ hI₂,
    weilCharOfUnitChar_apply_of_mk_eq K χ₁ hfrob,
    weilCharOfUnitChar_apply_of_mk_eq K χ₂ hfrob]

/-- If an abelian extension with norm subgroup $M$ trivializes inertia and contains $\varpi$,
then $K_b$ embeds inside its class field. -/
theorem inertialTrivField_le_of_trivial_inertia_and_mem_uniformizer [CharZero E]
    {ϖ : Kˣ} (hϖ : normalizedValuation K ϖ = .ofAdd 1)
    {χ₁ χ₂ : Kˣ →* Eˣ} (h₁ : IsSmoothUnitChar K χ₁) (h₂ : IsSmoothUnitChar K χ₂)
    (M : LocalNormSubgroups K)
    (htriv : ∀ w ∈ weilInertiaOfLayer (localClassField M).1,
      (principalSeriesWD K E χ₁ χ₂).rho w = 1)
    (hϖM : ϖ ∈ M.1.toSubgroup) :
    inertialTrivField hϖ h₁ h₂ ≤ classField K (localClassField M).1 := by
  rw [inertialTrivField, inertialTrivLayer, ← localClassField_orderReversing]
  intro x hxM
  let n := (normalizedValuation K x).toAdd
  have huU : x * ϖ ^ (-n) ∈ inertialKernelUnits χ₁ χ₂ :=
    (inertialTrivField_minimal_abelian χ₁ χ₂ M).mp htriv
      ⟨mul_mem hxM (zpow_mem hϖM (-n)), mul_zpow_neg_mem_unitFiltration_zero hϖ x⟩
  have hxu : x = (x * ϖ ^ (-n)) * ϖ ^ n := by
    rw [mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
  rw [hxu]
  exact Subgroup.mul_mem_sup huU (Subgroup.zpow_mem_zpowers ϖ n)

/-- **Deligne--Mumford / Katz--Mazur tame potentially good base-change link**: at $r = 1$ over
$\mathbb{Q}_p$, $[K_b : \mathbb{Q}_p] \mid (p - 1)$ and base change by $e = [K_b : \mathbb{Q}_p]$
resolves any potentially good Kodaira fiber type `T` with `T.minSemistableRamDeg ∣ e` to
`I₀`. -/
theorem tame_baseChange_kodaira_good (p : ℕ) [Fact p.Prime]
    {χ₁ χ₂ : ℚ_[p]ˣ →* Eˣ} (h₁ : IsSmoothUnitChar ℚ_[p] χ₁)
    (h₂ : IsSmoothUnitChar ℚ_[p] χ₂)
    (hr : max (unitCharConductorExp ℚ_[p] χ₁) (unitCharConductorExp ℚ_[p] χ₂) = 1)
    (T : KodairaType) (hpg : T.isPotentiallyGood)
    (hdvd : T.minSemistableRamDeg ∣
      Module.finrank ℚ_[p] (inertialTrivField (normalizedValuation_padicPrimeUnit p) h₁ h₂)) :
    let hϖ := normalizedValuation_padicPrimeUnit p
    let e : ℕ+ :=
      ⟨Module.finrank ℚ_[p] (inertialTrivField hϖ h₁ h₂), Module.finrank_pos⟩
    e.val ∣ p - 1 ∧ T.baseChangeTame e = .I0 := by
  let hϖ := normalizedValuation_padicPrimeUnit p
  let e : ℕ+ := ⟨Module.finrank ℚ_[p] (inertialTrivField hϖ h₁ h₂), Module.finrank_pos⟩
  have he_dvd : e.val ∣ p - 1 := by
    have hlt := finrank_inertialTrivField_dvd_lubinTateLayer hϖ h₁ h₂
    rw [hr] at hlt
    have hcard := finrank_lubinTateLayer_succ hϖ 0
    rw [zero_add, pow_zero, mul_one, Padic.natCard_residueField] at hcard
    rwa [hcard] at hlt
  refine ⟨he_dvd, ?_⟩
  cases T with
  | In _ | InStar _ => exact False.elim hpg
  | I0 => rfl
  | II | III | IV | I0Star | IVStar | IIIStar | IIStar =>
    have h0 := Nat.mod_eq_zero_of_dvd ((twelve_dvd_mul_tameDiscVal_iff hpg e.val).mpr hdvd)
    change potGoodOfModTwelve (e.val * tameDiscVal _ % 12) = .I0
    rw [h0]; rfl

end InertialTrivializationExtension

end PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves
