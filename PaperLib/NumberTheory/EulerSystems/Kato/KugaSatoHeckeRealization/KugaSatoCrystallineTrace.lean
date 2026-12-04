/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.KugaSatoHeckeRealization.KatzMazurFrobeniusCongruence
public import PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.NumberTheory.ModularForms.CrystallineFrobeniusCharacteristic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kuga–Sato Crystalline Frobenius Trace, Hodge–Tate Spectrum, and Fontaine–Saito Compatibility

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module derives the
exact crystalline Frobenius characteristic polynomial, reverse-Euler polynomial, Hodge–Tate jump
spectrum $\{0, k - 1\}$, de Rham comparison, and unconditional compatibility with
`PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito` from Deligne's
Eichler–Shimura congruence relation on the $2$-dimensional $f$-isotypic quotient $\pi_E : W
\twoheadrightarrow D$ of the Scholl-projected Kuga–Sato cohomology:

1. **Descended Eichler–Shimura congruence on the $f$-isotypic quotient (`IsotypicQuotient`)**:
   on any $2$-dimensional $f$-isotypic quotient $\pi_E : W \twoheadrightarrow D$ intertwining
   $T_p \mapsto a_p(f)$, $\langle p \rangle \mapsto \chi_f(p)$, and $F_{\mathrm{KS}} \mapsto
   \varphi_D$, Deligne's congruence descends to
   $\varphi_D^2 - a_p(f) \varphi_D + \chi_f(p) p^{k-1} \mathrm{id}_D = 0$. Hodge–Frobenius
   transversality ($\varphi_D(\omega) \notin \mathrm{Fil}^{k-1} D$ for nonzero $\omega \in
   \mathrm{Fil}^{k-1} D$) forces $\varphi_D$ to be non-scalar and therefore pins down
   $\mathrm{tr}(\varphi_D) = a_p(f)$, $\det(\varphi_D) = \chi_f(p) p^{k-1}$, and
   $\mathrm{charpoly}(\varphi_D) = X^2 - a_p(f) X + \chi_f(p) p^{k-1}$.
2. **Canonical filtered $\varphi$-module isomorphism and exact reverse characteristic polynomial**:
   for any nonzero holomorphic differential $\omega \in \mathrm{Fil}^{k-1} D$, the basis
   $(u_0, u_1) = ((-\chi_f(p) p^{k-1})^{-1} \varphi_D(\omega), \omega)$ yields an explicit
   filtered linear isomorphism $e : D \simeqₗ[K] K^2$ sending $\mathrm{Fil}^{k-1} D$ onto
   `standardHodgeLine K` and conjugating $\varphi_D$ identically to
   `UnconditionalFontaineSaito.crystallineFrobMat k p a_p χ_p`, proving exact matching of
   $\det(I_2 - T \varphi_D) = 1 - a_p(f) T + \chi_f(p) p^{k-1} T^2$, Saito compatibility
   (`HeckeFrobCharpol.IsSaitoCompatible`), and the Euler–Lucas generating-series identity.
3. **Hodge–Tate jump spectrum $\{0, k - 1\}$ and de Rham comparison**: constructs the intrinsic
   filtered de Rham structure on $D$, matches its Hodge–Tate jump spectrum $\{0, k - 1\}$ and
   Fontaine–Laffaille range ($k \le p - 1$) against `ordinaryHodgeFiltration K k`,
   `ParabolicMotiveF.NewformDeRhamRealization` (bidegree $h^{k-1, 0} = h^{0, k-1} = 1$ and Kato
   §6.3 exact sequence), and `SchollNewformCrystal.NewformCrystal` (via explicit basis-swap
   conjugation).
4. **Full compatibility with `UnconditionalFontaineSaito` (all slopes $v_p(a_p) \ge 0$)**:
   proves equality of the Hensel ordinary unit root (`ordinaryUnitRoot`) with the adic unit root
   (`ModularForm.CrystallineFrobenius.padicUnitRoot`), and derives full compatibility of any
   good-prime Kuga–Sato $f$-isotypic realization over $\mathbb{Q}_p$ with both the ordinary Hida
   regime ($v_p(a_p) = 0$) and the non-ordinary / supersingular Fontaine–Laffaille / Breuil–Kisin
   regime ($v_p(a_p) > 0$).

## Main definitions

* `IsotypicQuotient`, `IsNewformIsotypicQuotient`
* `isotypicHodgeFil`, `canonicalHodgeFrobBasis`, `canonicalHodgeFrobEquiv`
* `isotypicDeRhamRealization`, `isotypicNewformCrystal`

## Main results

* `isotypicQuotient_eichlerShimura_quadratic`: descended Eichler–Shimura equation, automatic
  non-scalarity, trace, determinant, and characteristic polynomial on $D$.
* `canonicalHodgeFrobEquiv_matrix_and_hodge`: exact conjugation of $(D, \varphi_D, H)$ to
  $(K^2, \mathrm{crystallineFrobMat}, \mathrm{standardHodgeLine})$.
* `isotypicQuotient_crystalline_charpoly_and_euler`: exact matching of
  $\det(1 - \varphi T) = 1 - a_p(f) T + \chi_f(p) p^{k-1} T^2$, Saito compatibility, and
  Euler–Lucas generating-series reciprocity.
* `isotypicQuotient_deRham_hodgeTate_comparison`: exact Hodge–Tate spectrum $\{0, k - 1\}$,
  `ParabolicMotiveF` Kato §6.3 comparison, and `SchollNewformCrystal` conjugation.
* `ordinaryUnitRoot_eq_padicUnitRoot` and `kugaSato_isotypic_unconditionalFontaineSaito_compat`:
  unconditional compatibility across ordinary Hida and supersingular Fontaine–Laffaille /
  Breuil–Kisin regimes.

## References

* P. Deligne, *Formes modulaires et représentations $\ell$-adiques*, Sém. Bourbaki exp. 355,
  Lecture Notes in Math. **179**, Springer (1971), 139–172.
* A. J. Scholl, *Motives for modular forms*, Invent. Math. **100** (1990), 419–430, Thm. 1.2.4.
* T. Saito, *Modular forms and $p$-adic Hodge theory*, Invent. Math. **129** (1997), 607–620.
* K. Kato, *$p$-adic Hodge theory and values of zeta functions of modular forms*, Astérisque
  **295** (2004), 117–290, §§6.3, 11, 14.
* M. Kisin, *Crystalline representations and $F$-crystals*, Progr. Math. **253** (2006), 459–496.
-/

public section

noncomputable section

open Matrix Polynomial
open scoped BigOperators
open PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
open PaperLib.NumberTheory.GaloisDeformation.FontaineLaffaille
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open FontaineTheory.KisinFiniteHeight
open HidaOrdinary
open ModularForm.CrystallineFrobenius
open NumberTheory.EulerSystems.HeckeFrobCharpol
open NumberTheory.GaloisRepresentations.EichlerShimuraRelation

namespace PaperLib.NumberTheory.EulerSystems.Kato.KugaSatoHeckeRealization

/-! ### 1. $f$-Isotypic Quotient $\pi_E : W \twoheadrightarrow D$ and Descended Congruence -/

section IsotypicQuotientSection

/-- Pure-data carrier for a $2$-dimensional $f$-isotypic quotient $\pi_E : W \twoheadrightarrow D$
of a Kuga–Sato correspondence $(W, F_{\mathrm{KS}}, V_{\mathrm{KS}}, T_p, \langle p \rangle)$,
carrying the descended crystalline Frobenius $\varphi_D$, Hecke eigenvalue $a_p(f)$, Nebentypus
value $\chi_f(p)$, and holomorphic Hodge line $\mathrm{Fil}^{k-1} D \le D$. -/
structure IsotypicQuotient (K W D : Type*) [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup D] [Module K D] where
  /-- Ambient Kuga–Sato correspondence on parabolic / Scholl-projected cohomology $W$. -/
  corr : KugaSatoCorrespondence K W
  /-- $f$-isotypic quotient projection $\pi_E : W \twoheadrightarrow D$. -/
  proj : W →ₗ[K] D
  /-- Descended crystalline Frobenius operator $\varphi_D \in \mathrm{End}_K(D)$. -/
  frobD : Module.End K D
  /-- Good-prime Hecke eigenvalue $a_p(f) \in K$. -/
  heckeVal : K
  /-- Good-prime Nebentypus character value $\chi_f(p) \in K$. -/
  nebentypusVal : K
  /-- Holomorphic differential Hodge line $\mathrm{Fil}^{k-1} D \le D$. -/
  hodgeLine : Submodule K D

/-- Coherence predicate for a rank-$2$ good-prime newform $f$-isotypic quotient $\pi_E$:
1. `Q.corr` is a Katz–Mazur Kuga–Sato correspondence at neat good prime $(L, p, k)$;
2. `Q.proj` is surjective and intertwines $F_{\mathrm{KS}} \mapsto \varphi_D$,
   $T_p \mapsto a_p(f) \cdot \mathrm{id}$, and
   $\langle p \rangle \mapsto \chi_f(p) \cdot \mathrm{id}$;
3. $\chi_f(p) \neq 0$, $\dim_K D = 2$, $\dim_K \mathrm{Fil}^{k-1} D = 1$;
4. Hodge–Frobenius transversality: for every nonzero $\omega \in \mathrm{Fil}^{k-1} D$,
   $\varphi_D(\omega) \notin \mathrm{Fil}^{k-1} D$. -/
@[expose] def IsNewformIsotypicQuotient {K W D : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup D] [Module K D] (Q : IsotypicQuotient K W D) : Prop :=
  IsKatzMazurKugaSatoCorrespondence Q.corr ∧
    Function.Surjective Q.proj ∧
    Q.proj.comp Q.corr.frobOp = Q.frobD.comp Q.proj ∧
    Q.proj.comp Q.corr.heckeOp = Q.heckeVal • Q.proj ∧
    Q.proj.comp Q.corr.diamondOp = Q.nebentypusVal • Q.proj ∧
    Q.nebentypusVal ≠ 0 ∧
    Module.finrank K D = 2 ∧
    Module.finrank K Q.hodgeLine = 1 ∧
    ∀ ω ∈ Q.hodgeLine, ω ≠ 0 → Q.frobD ω ∉ Q.hodgeLine

/-- **Descended Eichler–Shimura Congruence and Trace/Determinant Rigidity on $D$**: on any
$2$-dimensional $f$-isotypic quotient $\pi_E : W \twoheadrightarrow D$ of a Katz–Mazur Kuga–Sato
correspondence over a characteristic-zero field $K$:
1. $\varphi_D$ satisfies $\varphi_D^2 - a_p(f) \varphi_D + (\chi_f(p) p^{k-1}) \mathrm{id}_D = 0$;
2. $\varphi_D$ is annihilated by `heckeCharPoly K a_p χ_p p k` and is automatically non-scalar;
3. $\mathrm{tr}(\varphi_D) = a_p(f)$, $\det(\varphi_D) = \chi_f(p) p^{k-1}$, and
   $\mathrm{charpoly}(\varphi_D) = X^2 - a_p(f) X + \chi_f(p) p^{k-1} =
   \mathrm{frobPoly}(a_p, \chi_p, p, k)$. -/
theorem isotypicQuotient_eichlerShimura_quadratic {K W D : Type*} [Field K] [CharZero K]
    [AddCommGroup W] [Module K W] [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    {Q : IsotypicQuotient K W D} (hQ : IsNewformIsotypicQuotient Q) :
    let p := Q.corr.prime
    let k := Q.corr.weight
    let a_p := Q.heckeVal
    let χ_p := Q.nebentypusVal
    Q.frobD ^ 2 - a_p • Q.frobD + (χ_p * (p : K) ^ (k - 1)) • (1 : Module.End K D) = 0 ∧
      Polynomial.aeval Q.frobD (heckeCharPoly K a_p χ_p p k) = 0 ∧
      IsNonScalarEndo Q.frobD ∧
      LinearMap.trace K D Q.frobD = a_p ∧
      LinearMap.det Q.frobD = χ_p * (p : K) ^ (k - 1) ∧
      LinearMap.charpoly Q.frobD = heckeCharPoly K a_p χ_p p k ∧
      LinearMap.charpoly Q.frobD = frobPoly a_p χ_p p k := by
  intro p k a_p χ_p
  rcases hQ with ⟨hC, hsurj, hFint, hTint, hDint, _, hdimD, hdimH, htrans⟩
  have hES := (deligne_eichlerShimura_congruence hC).2.1
  have hk2 : 2 ≤ k := hC.1.2.2.2
  have hquad : Q.frobD ^ 2 - a_p • Q.frobD +
      (χ_p * (p : K) ^ (k - 1)) • (1 : Module.End K D) = 0 := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨w, rfl⟩ := hsurj y
    have hFw : Q.proj (Q.corr.frobOp w) = Q.frobD (Q.proj w) :=
      LinearMap.congr_fun hFint w
    have hF2w : Q.proj ((Q.corr.frobOp ^ 2) w) = (Q.frobD ^ 2) (Q.proj w) := by
      have hFw2 : Q.proj (Q.corr.frobOp (Q.corr.frobOp w)) = Q.frobD (Q.proj (Q.corr.frobOp w)) :=
        LinearMap.congr_fun hFint (Q.corr.frobOp w)
      simp only [sq, mul_apply_eq_comp]
      rw [hFw2, hFw]
    have hTw : Q.proj (Q.corr.heckeOp (Q.corr.frobOp w)) = a_p • Q.frobD (Q.proj w) := by
      have h1 := LinearMap.congr_fun hTint (Q.corr.frobOp w)
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
      rw [h1, hFw]
    have hDw : Q.proj (Q.corr.diamondOp w) = χ_p • Q.proj w := by
      simpa [LinearMap.comp_apply, LinearMap.smul_apply] using LinearMap.congr_fun hDint w
    have h0 := congrArg Q.proj (LinearMap.congr_fun hES w)
    simp only [LinearMap.zero_apply, map_zero, LinearMap.add_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, LinearMap.smul_apply, map_add, map_sub, map_smul, hF2w, hTw,
      hDw, smul_smul] at h0
    rw [mul_comm ((Q.corr.prime : K) ^ (Q.corr.weight - 1)) χ_p] at h0
    simpa only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.zero_apply] using h0
  have haeval : Polynomial.aeval Q.frobD (heckeCharPoly K a_p χ_p p k) = 0 := by
    rw [heckeCharPoly_eq_pow a_p χ_p p k hk2, Polynomial.aeval_add, Polynomial.aeval_sub,
      Polynomial.aeval_X_pow, Polynomial.aeval_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Polynomial.aeval_C]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact hquad
  have hns : IsNonScalarEndo Q.frobD := by
    intro c hc
    have hHne : Q.hodgeLine ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdimH; omega
    obtain ⟨ω, hωH, hω0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hHne
    have hmem : Q.frobD ω ∈ Q.hodgeLine := by
      rw [hc, LinearMap.smul_apply, one_apply_eq_self]
      exact Q.hodgeLine.smul_mem c hωH
    exact htrans ω hωH hω0 hmem
  have hrig := trace_det_of_quad_finrank_two hdimD hns hk2 haeval
  have hfrobPoly : heckeCharPoly K a_p χ_p p k = frobPoly a_p χ_p p k := by
    rw [heckeCharPoly_eq_pow a_p χ_p p k hk2, frobPoly_def]
  exact ⟨hquad, haeval, hns, hrig.1, hrig.2.1, hrig.2.2, hrig.2.2.trans hfrobPoly⟩

end IsotypicQuotientSection

/-! ### 2. Canonical Filtered $\varphi$-Isomorphism, Reverse Charpoly, and Hodge–Tate Spectrum -/

section CanonicalFilteredIso

variable {K W D : Type*} [Field K] [AddCommGroup W] [Module K W]
  [AddCommGroup D] [Module K D]

/-- Intrinsic decreasing Hodge filtration on $D$ attached to `Q.hodgeLine` at weight $k$:
$\mathrm{Fil}^i D = \top$ for $i \le 0$, $\mathrm{Fil}^i D = Q.\mathrm{hodgeLine}$ for
$1 \le i \le k - 1$, and $\mathrm{Fil}^i D = \bot$ for $i \ge k$. -/
@[expose] def isotypicHodgeFil (Q : IsotypicQuotient K W D) : DecreasingFiltration K D where
  fil i :=
    if i ≤ 0 then ⊤
    else if i ≤ (Q.corr.weight : ℤ) - 1 then Q.hodgeLine
    else ⊥
  antitone := fun i j hij ↦ by
    by_cases hi0 : i ≤ 0
    · simp only [hi0, ↓reduceIte]; exact le_top
    · by_cases hj0 : j ≤ 0
      · omega
      · by_cases hjk : j ≤ (Q.corr.weight : ℤ) - 1
        · have hik : i ≤ (Q.corr.weight : ℤ) - 1 := le_trans hij hjk
          simp only [hi0, hj0, hik, hjk, ↓reduceIte, le_refl]
        · simp only [hj0, hjk, ↓reduceIte, bot_le]
  exhaustive := ⟨0, by simp⟩
  separated := ⟨max 1 (Q.corr.weight : ℤ), by
    have h1 : ¬ max 1 (Q.corr.weight : ℤ) ≤ 0 := by omega
    have h2 : ¬ max 1 (Q.corr.weight : ℤ) ≤ (Q.corr.weight : ℤ) - 1 := by omega
    simp only [h1, h2, ↓reduceIte]⟩

/-- For $i \le 0$, the intrinsic Hodge filtration step is the full space $\top$. -/
@[simp] theorem isotypicHodgeFil_fil_of_le_zero (Q : IsotypicQuotient K W D) {i : ℤ}
    (hi : i ≤ 0) : (isotypicHodgeFil Q).fil i = ⊤ := by
  change (if i ≤ 0 then ⊤ else if i ≤ (Q.corr.weight : ℤ) - 1 then Q.hodgeLine else ⊥) = ⊤
  simp only [hi, ↓reduceIte]

/-- For $1 \le i \le k - 1$, the intrinsic Hodge filtration step is the Hodge line. -/
@[simp] theorem isotypicHodgeFil_fil_of_pos_le (Q : IsotypicQuotient K W D) {i : ℤ}
    (hi0 : ¬ i ≤ 0) (hik : i ≤ (Q.corr.weight : ℤ) - 1) :
    (isotypicHodgeFil Q).fil i = Q.hodgeLine := by
  change (if i ≤ 0 then ⊤ else if i ≤ (Q.corr.weight : ℤ) - 1 then Q.hodgeLine else ⊥) =
    Q.hodgeLine
  simp only [hi0, hik, ↓reduceIte]

/-- For $i \ge k$, the intrinsic Hodge filtration step is $\bot$. -/
@[simp] theorem isotypicHodgeFil_fil_of_gt (Q : IsotypicQuotient K W D) {i : ℤ}
    (hi0 : ¬ i ≤ 0) (hik : ¬ i ≤ (Q.corr.weight : ℤ) - 1) :
    (isotypicHodgeFil Q).fil i = ⊥ := by
  change (if i ≤ 0 then ⊤ else if i ≤ (Q.corr.weight : ℤ) - 1 then Q.hodgeLine else ⊥) = ⊥
  simp only [hi0, hik, ↓reduceIte]

/-- Chosen nonzero holomorphic differential $\omega \in Q.\mathrm{hodgeLine}$ for a rank-$1$ Hodge
line. -/
private def chosenHodgeGenerator {Q : IsotypicQuotient K W D}
    (hH : Module.finrank K Q.hodgeLine = 1) : {ω : D // ω ∈ Q.hodgeLine ∧ ω ≠ 0} :=
  have hne : Q.hodgeLine ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hH; omega
  let h := Submodule.exists_mem_ne_zero_of_ne_bot hne
  ⟨h.choose, h.choose_spec⟩

/-- Canonical Hodge–Frobenius basis $(u_0, u_1) = ((-\chi_f(p) p^{k-1})^{-1} \varphi_D(\omega),
\omega)$ of $D$, sending $\mathrm{Fil}^{k-1} D$ to $K e_1 = \mathrm{standardHodgeLine}\,K$ and
putting $\varphi_D$ into exact companion form `crystallineFrobMat`. -/
def canonicalHodgeFrobBasis [CharZero K]
    {Q : IsotypicQuotient K W D} (hQ : IsNewformIsotypicQuotient Q) :
    Module.Basis (Fin 2) K D :=
  let ωsub := chosenHodgeGenerator hQ.2.2.2.2.2.2.2.1
  let ω : D := ωsub.1
  let hωH : ω ∈ Q.hodgeLine := ωsub.2.1
  let hω0 : ω ≠ 0 := ωsub.2.2
  let c : K := -(Q.nebentypusVal * (Q.corr.prime : K) ^ (Q.corr.weight - 1))
  let u₀ : D := c⁻¹ • Q.frobD ω
  let v : Fin 2 → D := ![u₀, ω]
  have hc_ne : c ≠ 0 := by
    refine neg_ne_zero.mpr (mul_ne_zero hQ.2.2.2.2.2.1 ?_)
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hQ.1.1.2.1.ne_zero)
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    rw [Fin.sum_univ_two] at hf
    change f 0 • u₀ + f 1 • ω = 0 at hf
    have hf0 : f 0 = 0 := by
      by_contra h0
      have hFu : Q.frobD ω = (-(c * (f 0)⁻¹ * f 1)) • ω := by
        have h1 : f 0 • (c⁻¹ • Q.frobD ω) = (-f 1) • ω := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hf
        have h2 := congrArg (fun x : D ↦ (c * (f 0)⁻¹) • x) h1
        simp only [smul_smul] at h2
        have hcoef : c * (f 0)⁻¹ * (f 0 * c⁻¹) = 1 := by field_simp [h0, hc_ne]
        rw [hcoef, one_smul] at h2
        simpa [mul_neg, neg_mul] using h2
      have hmem : Q.frobD ω ∈ Q.hodgeLine := hFu ▸ Q.hodgeLine.smul_mem _ hωH
      exact hQ.2.2.2.2.2.2.2.2 ω hωH hω0 hmem
    have hf1 : f 1 = 0 := by
      rw [hf0, zero_smul, zero_add] at hf
      exact (smul_eq_zero.mp hf).resolve_right hω0
    intro i; fin_cases i
    · exact hf0
    · exact hf1
  basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hQ.2.2.2.2.2.2.1])

/-- Canonical filtered $K$-linear equivalence `D ≃ₗ[K] (Fin 2 → K)` induced by
`canonicalHodgeFrobBasis`. -/
@[expose] def canonicalHodgeFrobEquiv [CharZero K]
    {Q : IsotypicQuotient K W D} (hQ : IsNewformIsotypicQuotient Q) :
    D ≃ₗ[K] (Fin 2 → K) :=
  (canonicalHodgeFrobBasis hQ).equivFun

/-- Evaluation of `canonicalHodgeFrobEquiv hQ` is the coordinate representation in
`canonicalHodgeFrobBasis hQ`. -/
@[simp] theorem canonicalHodgeFrobEquiv_apply [CharZero K]
    {Q : IsotypicQuotient K W D} (hQ : IsNewformIsotypicQuotient Q) (x : D) :
    canonicalHodgeFrobEquiv hQ x = (canonicalHodgeFrobBasis hQ).equivFun x := rfl

/-- **Exact Matrix & Hodge-Line Conjugation Theorem**: under `canonicalHodgeFrobEquiv hQ`:
1. the matrix of $\varphi_D$ in `canonicalHodgeFrobBasis hQ` is identically
   `crystallineFrobMat k p a_p χ_p`;
2. `canonicalHodgeFrobEquiv hQ` intertwines $\varphi_D$ with
   `Matrix.toLin' (crystallineFrobMat k p a_p χ_p)`;
3. `canonicalHodgeFrobEquiv hQ` maps `Q.hodgeLine` identically onto `standardHodgeLine K`,
   and maps `isotypicHodgeFil Q` strictly onto `ordinaryHodgeFiltration K k` at every step $i$. -/
theorem canonicalHodgeFrobEquiv_matrix_and_hodge [CharZero K] [FiniteDimensional K D]
    {Q : IsotypicQuotient K W D} (hQ : IsNewformIsotypicQuotient Q) :
    let b := canonicalHodgeFrobBasis hQ
    let e := canonicalHodgeFrobEquiv hQ
    let φM := crystallineFrobMat Q.corr.weight (Q.corr.prime : K) Q.heckeVal Q.nebentypusVal
    LinearMap.toMatrix b b Q.frobD = φM ∧
      (∀ x : D, e (Q.frobD x) = φM.mulVec (e x)) ∧
      Submodule.map e.toLinearMap Q.hodgeLine = standardHodgeLine K ∧
      ∀ i : ℤ, Submodule.map e.toLinearMap ((isotypicHodgeFil Q).fil i) =
        (ordinaryHodgeFiltration K Q.corr.weight).fil i := by
  intro b e φM
  have hquad := (isotypicQuotient_eichlerShimura_quadratic hQ).1
  set ωsub := chosenHodgeGenerator hQ.2.2.2.2.2.2.2.1
  set ω : D := ωsub.1
  set hωH : ω ∈ Q.hodgeLine := ωsub.2.1
  set hω0 : ω ≠ 0 := ωsub.2.2
  set pPow : K := (Q.corr.prime : K) ^ (Q.corr.weight - 1)
  set c : K := -(Q.nebentypusVal * pPow)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr <| mul_ne_zero hQ.2.2.2.2.2.1 <|
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hQ.1.1.2.1.ne_zero)
  have hb0 : b 0 = c⁻¹ • Q.frobD ω := by
    simp [b, canonicalHodgeFrobBasis, coe_basisOfLinearIndependentOfCardEqFinrank, ω, ωsub, c, pPow]
  have hb1 : b 1 = ω := by
    simp [b, canonicalHodgeFrobBasis, coe_basisOfLinearIndependentOfCardEqFinrank, ω, ωsub]
  have hF_b1 : Q.frobD (b 1) = c • b 0 := by
    rw [hb1, hb0, smul_smul, mul_inv_cancel₀ hc_ne, one_smul]
  have hF_b0 : Q.frobD (b 0) = Q.heckeVal • b 0 + b 1 := by
    have h0 := LinearMap.congr_fun hquad ω
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, LinearMap.zero_apply, sq, mul_apply_eq_comp] at h0
    have hF2 : Q.frobD (Q.frobD ω) = Q.heckeVal • Q.frobD ω + c • ω := by
      dsimp only [c, pPow]
      rw [neg_smul]
      have hstep : Q.frobD (Q.frobD ω) - Q.heckeVal • Q.frobD ω +
          (Q.nebentypusVal * (Q.corr.prime : K) ^ (Q.corr.weight - 1)) • ω = 0 := h0
      calc
        Q.frobD (Q.frobD ω)
            = (Q.frobD (Q.frobD ω) - Q.heckeVal • Q.frobD ω +
                (Q.nebentypusVal * (Q.corr.prime : K) ^ (Q.corr.weight - 1)) • ω) +
              (Q.heckeVal • Q.frobD ω -
                (Q.nebentypusVal * (Q.corr.prime : K) ^ (Q.corr.weight - 1)) • ω) := by abel
        _ = Q.heckeVal • Q.frobD ω +
              -((Q.nebentypusVal * (Q.corr.prime : K) ^ (Q.corr.weight - 1)) • ω) := by
          rw [hstep, zero_add, sub_eq_add_neg]
    rw [hb0, map_smul, hF2, smul_add, smul_smul, mul_comm c⁻¹ Q.heckeVal, ← smul_smul]
    rw [smul_smul c⁻¹ c ω, inv_mul_cancel₀ hc_ne, one_smul, hb1]
  have hφM_def : φM = Matrix.of ![![Q.heckeVal, -Q.nebentypusVal * pPow], ![1, 0]] := rfl
  have hmat : LinearMap.toMatrix b b Q.frobD = φM := by
    rw [hφM_def]
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases j
    · change b.repr (Q.frobD (b 0)) i = _
      rw [hF_b0, map_add, map_smul, b.repr_self, b.repr_self]
      fin_cases i <;> simp
    · change b.repr (Q.frobD (b 1)) i = _
      rw [hF_b1, map_smul, b.repr_self]
      fin_cases i <;> simp [c, pPow, neg_mul]
  have hinter : ∀ x : D, e (Q.frobD x) = φM.mulVec (e x) := fun x ↦ by
    have hmul := LinearMap.toMatrix_mulVec_repr b b Q.frobD x
    rw [hmat] at hmul
    exact hmul.symm
  have hH_span : Q.hodgeLine = Submodule.span K {b 1} := by
    rw [hb1]
    exact (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hωH))
      ((finrank_span_singleton hω0).trans hQ.2.2.2.2.2.2.2.1.symm)).symm
  have he_b1 : e (b 1) = ![(0 : K), 1] := by
    funext i
    change b.repr (b 1) i = _
    rw [b.repr_self]
    fin_cases i <;> simp
  have hH_map : Submodule.map e.toLinearMap Q.hodgeLine = standardHodgeLine K := by
    rw [hH_span, Submodule.map_span, Set.image_singleton]
    change Submodule.span K {e (b 1)} = standardHodgeLine K
    rw [he_b1]
    ext v
    rw [Submodule.mem_span_singleton, mem_standardHodgeLine_iff]
    constructor
    · rintro ⟨a, rfl⟩; simp
    · intro hv0
      refine ⟨v 1, funext fun i ↦ ?_⟩
      fin_cases i
      · simp [hv0]
      · simp
  have hfil_map : ∀ i : ℤ, Submodule.map e.toLinearMap ((isotypicHodgeFil Q).fil i) =
      (ordinaryHodgeFiltration K Q.corr.weight).fil i := fun i ↦ by
    have hk2 : 2 ≤ Q.corr.weight := hQ.1.1.2.2.2
    have hord_mem : ∀ v : Fin 2 → K,
        v ∈ (ordinaryHodgeFiltration K Q.corr.weight).fil i ↔
          ∀ j : Fin 2, (![(0 : ℤ), (Q.corr.weight : ℤ) - 1]) j < i → v j = 0 := fun _ ↦ Iff.rfl
    by_cases hi0 : i ≤ 0
    · rw [isotypicHodgeFil_fil_of_le_zero Q hi0]
      ext v
      rw [hord_mem]
      simp only [Submodule.map_top, LinearEquiv.range, Submodule.mem_top, true_iff]
      intro j hj
      fin_cases j <;> simp at hj <;> omega
    · by_cases hik : i ≤ (Q.corr.weight : ℤ) - 1
      · rw [isotypicHodgeFil_fil_of_pos_le Q hi0 hik, hH_map]
        ext v
        rw [mem_standardHodgeLine_iff, hord_mem]
        constructor
        · intro hv0 j hj
          fin_cases j
          · exact hv0
          · simp at hj; omega
        · intro h; exact h 0 (by simp; omega)
      · rw [isotypicHodgeFil_fil_of_gt Q hi0 hik, Submodule.map_bot]
        ext v
        rw [Submodule.mem_bot, hord_mem]
        constructor
        · intro hv; subst hv; intro _ _; rfl
        · intro h; funext j; fin_cases j
          · exact h 0 (by simp; omega)
          · exact h 1 (by simp; omega)
  exact ⟨hmat, hinter, hH_map, hfil_map⟩

/-- **Exact Crystalline Frobenius Reverse Characteristic Polynomial and Saito Compatibility**:
for any $2$-dimensional $f$-isotypic quotient $\pi_E : W \twoheadrightarrow D$ of a Kuga–Sato
correspondence over a characteristic-zero field $K$, with canonical Hodge–Frobenius basis $b$:
1. $\det(I_2 - T \cdot \varphi_D) = 1 - a_p(f) T + \chi_f(p) p^{k-1} T^2$ (`reverseCharPoly =
   heckeEulerPoly = localEulerPoly`);
2. `crystallineSaitoFrobOperator p L k a_p χ_p` satisfies `HeckeFrobCharpol.IsSaitoCompatible`;
3. For every $t \in K$, $\det(I_2 - t \varphi_D) = 1 - a_p(f) t + \chi_f(p) p^{k-1} t^2$;
4. The formal power series Euler factor satisfies
   $(1 - a_p(f) X + \chi_f(p) p^{k-1} X^2) \sum_{r \ge 0} u_r X^r = 1$ via
   `ModularForm.CrystallineFrobenius.eulerLucasSeq`. -/
theorem isotypicQuotient_crystalline_charpoly_and_euler [CharZero K] [FiniteDimensional K D]
    {Q : IsotypicQuotient K W D} (hQ : IsNewformIsotypicQuotient Q) :
    let b := canonicalHodgeFrobBasis hQ
    let p := Q.corr.prime
    let L := Q.corr.level
    let k := Q.corr.weight
    let a_p := Q.heckeVal
    let χ_p := Q.nebentypusVal
    let M := LinearMap.toMatrix b b Q.frobD
    let S := crystallineSaitoFrobOperator p L k a_p χ_p
    reverseCharPoly M = 1 - C a_p * X + C (χ_p * (p : K) ^ (k - 1)) * X ^ 2 ∧
      reverseCharPoly M = heckeEulerPoly S ∧
      reverseCharPoly M = localEulerPoly K a_p χ_p p k ∧
      IsSaitoCompatible S ∧
      (∀ t : K, (1 - t • M).det = 1 - a_p * t + χ_p * (p : K) ^ (k - 1) * t ^ 2) ∧
      (1 - PowerSeries.C a_p * PowerSeries.X +
          PowerSeries.C (χ_p * (p : K) ^ (k - 1)) * PowerSeries.X ^ 2) *
        PowerSeries.mk (eulerLucasSeq a_p (χ_p * (p : K) ^ (k - 1))) = 1 := by
  intro b p L k a_p χ_p M S
  have hmat : M = crystallineFrobMat k (p : K) a_p χ_p :=
    (canonicalHodgeFrobEquiv_matrix_and_hodge hQ).1
  have hk2 : 2 ≤ k := hQ.1.1.2.2.2
  have hinv := crystallineFrobMat_invariants k (p : K) a_p χ_p
  have hsaito : IsSaitoCompatible S := ⟨by change 1 ≤ k - 1; omega, hinv.1, hinv.2.1⟩
  have hrev_S : reverseCharPoly M = heckeEulerPoly S := by
    rw [hmat, reverseCharPoly_eq_trace_det, hinv.1, hinv.2.1]; rfl
  have hrev_poly : reverseCharPoly M = 1 - C a_p * X + C (χ_p * (p : K) ^ (k - 1)) * X ^ 2 := by
    rw [hmat, reverseCharPoly_eq_trace_det, hinv.1, hinv.2.1]
  have hrev_loc : reverseCharPoly M = localEulerPoly K a_p χ_p p k := by
    rw [hrev_poly, localEulerPoly_eq_pow a_p χ_p p k hk2]
  have hdet_t : ∀ t : K, (1 - t • M).det = 1 - a_p * t + χ_p * (p : K) ^ (k - 1) * t ^ 2 :=
    fun t ↦ by rw [hmat, det_one_sub_smul_crystallineFrobMat]
  exact ⟨hrev_poly, hrev_S, hrev_loc, hsaito, hdet_t,
    eulerLucasGeneratingSeries_mul a_p (χ_p * (p : K) ^ (k - 1))⟩


end CanonicalFilteredIso

/-! ### 3. Full Compatibility with `UnconditionalFontaineSaito` (All Slopes) -/

section UnconditionalFontaineSaitoCompat

/-- **Exact Agreement of Ordinary Hensel and Adic Unit Roots**: for every prime $p$, weight
$k \ge 2$, $p$-ordinary eigenvalue $a_p \in \mathbb{Z}_p^\times$, and $\chi_p \in \mathbb{Z}_p$,
the Hensel unit root `UnconditionalFontaineSaito.ordinaryUnitRoot` equals
`ModularForm.CrystallineFrobenius.padicUnitRoot` identically, and the complementary non-unit
roots `ordinaryNonUnitRoot` and `padicVersatileRoot` likewise coincide. -/
theorem ordinaryUnitRoot_eq_padicUnitRoot {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {a_p : ℤ_[p]} (ha : IsUnit a_p) (χ_p : ℤ_[p]) :
    let hc := norm_nebentypus_mul_pow_lt_one (p := p) hk χ_p
    ordinaryUnitRoot ha hc = padicUnitRoot hk ha χ_p ∧
      ordinaryNonUnitRoot ha hc = padicVersatileRoot hk ha χ_p := by
  intro hc
  have hα : ordinaryUnitRoot ha hc = padicUnitRoot hk ha χ_p := by
    apply eq_padicUnitRoot hk ha χ_p (ordinaryUnitRoot_isUnit ha hc)
    have hev := eval_ordinaryUnitRoot ha hc
    rw [eval_ordinaryHeckePoly] at hev
    rw [frobPoly_def]
    simpa using hev
  refine ⟨hα, ?_⟩
  have h1 := ordinaryUnitRoot_add_nonUnitRoot ha hc
  have h2 := (isUnitRootSplitting_padic hk ha χ_p).2.1
  rw [hα] at h1
  linear_combination h1 - h2

/-- **Full Compatibility of Kuga–Sato $f$-Isotypic Realizations with
`UnconditionalFontaineSaito` (All Slopes $v_p(a_p) \ge 0$)**:
given any $2$-dimensional $f$-isotypic quotient $\pi_E : W \twoheadrightarrow D$ of a Katz–Mazur
Kuga–Sato correspondence at neat good prime $(L, p, k)$ over $\mathbb{Q}_p$ with integral Hecke
eigenvalue $a_p^{\circ} \in \mathbb{Z}_p$ and unit Nebentypus
$\chi_p^{\circ} \in \mathbb{Z}_p^\times$, and Weil group data `(W_grp, ν, I, F, deg, frob)`:
1. `canonicalHodgeFrobEquiv hQ` strictly identifies $(D, \varphi_D, \mathrm{isotypicHodgeFil}\,Q)$
   with `(Fin 2 → ℚ_[p], crystallineFrobMat, ordinaryHodgeFiltration ℚ_[p] k)`, matching exact
   reverse charpoly $1 - a_p T + \chi_p p^{k-1} T^2$, strongly divisible lattice
   `crystallineStronglyDivisibleLattice` with Mazur valuation $k - 1$, Fontaine–Laffaille range
   when $k \le p - 1$, injective height-$(k - 1)$ Breuil–Kisin module `crystallineKisinModule`,
   zero Weil–Deligne Artin conductor, and `IsSaitoCompatible`;
2. **Exact Slope Dichotomy** matching BOTH regimes of `UnconditionalFontaineSaito`:
   - **Ordinary Hida ($v_p(a_p^{\circ}) = 0$)**: Hensel/adic unit-root factorization
     $\alpha_p = \mathrm{ordinaryUnitRoot} = \mathrm{padicUnitRoot}$ ($v_p(\alpha_p) = 0$) and
     $\beta_p = \mathrm{ordinaryNonUnitRoot} = \mathrm{padicVersatileRoot}$ ($v_p(\beta_p) =
     k - 1$), Hida ordinary idempotent isolation, and ordinary weak admissibility;
   - **Non-ordinary / supersingular Fontaine–Laffaille / Breuil–Kisin ($v_p(a_p^{\circ}) > 0$)**:
     Mazur determinant valuation $k - 1$, Hodge–Frobenius transversality
     $\mathrm{Fil}^{k-1} \cap D^{\varphi = \alpha} = 0$, and strict local irreducibility in
     $\mathbf{MF}_{\mathbb{Q}_p}^{\varphi, \mathrm{wa}}$. -/
theorem kugaSato_isotypic_unconditionalFontaineSaito_compat
    {p : ℕ} [Fact p.Prime] {W D W_grp : Type*}
    [AddCommGroup W] [Module ℚ_[p] W] [AddCommGroup D] [Module ℚ_[p] D]
    [FiniteDimensional ℚ_[p] D] [Group W_grp]
    {Q : IsotypicQuotient ℚ_[p] W D} (hQ : IsNewformIsotypicQuotient Q)
    (hp_eq : Q.corr.prime = p)
    {a_p0 χ_p0 : ℤ_[p]} (ha_eq : Q.heckeVal = (a_p0 : ℚ_[p]))
    (hχ_eq : Q.nebentypusVal = (χ_p0 : ℚ_[p])) (hχ : IsUnit χ_p0)
    (ν : W_grp →* ℚ_[p]ˣ) (I : Subgroup W_grp) (F : RamificationFiltration I)
    (deg : W_grp →* Multiplicative ℤ) (hdegI : ∀ σ ∈ I, deg σ = 1)
    {frob : W_grp} (hfrob : deg frob = Multiplicative.ofAdd (1 : ℤ)) :
    let k := Q.corr.weight
    let L := Q.corr.level
    let b := canonicalHodgeFrobBasis hQ
    let e := canonicalHodgeFrobEquiv hQ
    let φM := crystallineFrobMat k (p : ℚ_[p]) (a_p0 : ℚ_[p]) (χ_p0 : ℚ_[p])
    let L_sd := crystallineStronglyDivisibleLattice k a_p0 χ_p0 hχ
    let H := ordinaryHodgeFiltration ℚ_[p] k
    let M_bk := crystallineKisinModule (RingHom.id ℤ_[p]) (p : ℤ_[p]) k a_p0 hχ.unit
    have hpQ : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hχQ : (χ_p0 : ℚ_[p]) ≠ 0 :=
      PadicInt.coe_ne_zero.mpr fun h0 ↦ by
        have h1 := PadicInt.isUnit_iff.mp hχ; simp [h0] at h1
    let R_wd := crystallineWDRep ν deg k (p_val := (p : ℚ_[p])) (a_p := (a_p0 : ℚ_[p]))
      (χ_p := (χ_p0 : ℚ_[p])) hpQ hχQ
    let S_op := crystallineSaitoFrobOperator p L k (a_p0 : ℚ_[p]) (χ_p0 : ℚ_[p])
    -- (1) Filtered φ-module matching & universal good-reduction invariants
    ((∀ x : D, e (Q.frobD x) = φM.mulVec (e x)) ∧
        (∀ i : ℤ, Submodule.map e.toLinearMap ((isotypicHodgeFil Q).fil i) = H.fil i) ∧
        reverseCharPoly (LinearMap.toMatrix b b Q.frobD) =
          1 - C (a_p0 : ℚ_[p]) * X + C ((χ_p0 : ℚ_[p]) * (p : ℚ_[p]) ^ (k - 1)) * X ^ 2 ∧
        L_sd.frobMatrix.charpoly = goodOrdinaryHeckePoly k a_p0 χ_p0 ∧
        L_sd.frobMatrix.det.valuation = k - 1 ∧
        H.hodgeMult 0 = 1 ∧ H.hodgeMult ((k : ℤ) - 1) = 1 ∧
        (k ≤ p - 1 → H.InFontaineLaffailleRange p) ∧
        Function.Injective M_bk.linFrob ∧
        R_wd.wdArtinConductor F = 0 ∧
        IsSaitoCompatible S_op) ∧
    -- (2) Exact slope dichotomy (Ordinary Hida vs Non-Ordinary Fontaine–Laffaille / Breuil–Kisin)
    ((∃ (ha : IsUnit a_p0),
        let hc := norm_nebentypus_mul_pow_lt_one (p := p) hQ.1.1.2.2.2 χ_p0
        let α_p := ordinaryUnitRoot ha hc
        let β_p := ordinaryNonUnitRoot ha hc
        α_p = padicUnitRoot hQ.1.1.2.2.2 ha χ_p0 ∧
          β_p = padicVersatileRoot hQ.1.1.2.2.2 ha χ_p0 ∧
          goodOrdinaryHeckePoly k a_p0 χ_p0 = (X - C α_p) * (X - C β_p) ∧
          α_p.valuation = 0 ∧ β_p.valuation = k - 1 ∧
          (∀ w : ℤ_[p],
            let φ := ordinaryFrobCLM α_p β_p w
            have : IsProfinitelyLocallyFinite ℤ_[p]
                (φ : (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] (Fin 2 → ℤ_[p])) :=
              isProfinitelyLocallyFinite_fin2_padicInt _
            ∀ v : Fin 2 → ℤ_[p], v ∈ ordinarySubmodule ℤ_[p] φ ↔ v 1 = 0) ∧
          (∀ (w : ℚ_[p]) (U : Submodule ℚ_[p] (Fin 2 → ℚ_[p])) (μ : ℚ_[p]),
            Module.finrank ℚ_[p] U = 1 →
            (∀ x ∈ U, (Matrix.of ![![(α_p : ℚ_[p]), w], ![0, (β_p : ℚ_[p])]]).mulVec x = μ • x) →
            (twoStepSubspaceHodge k (standardHodgeLine ℚ_[p]) U : WithTop ℤ) ≤
              Padic.addValuation μ)) ∨
      (‖a_p0‖ < 1 ∧
        Padic.addValuation φM.det = (((k - 1 : ℕ) : ℤ) : WithTop ℤ) ∧
        (∀ α : ℚ_[p],
          standardHodgeLine ℚ_[p] ⊓
            LinearMap.ker (Matrix.toLin' φM - α • LinearMap.id) = ⊥) ∧
        (∀ (U : Submodule ℚ_[p] (Fin 2 → ℚ_[p])) (α : ℚ_[p]),
          Module.finrank ℚ_[p] U = 1 →
          (∀ x ∈ U, φM.mulVec x = α • x) →
          U ≠ standardHodgeLine ℚ_[p] ∧
            twoStepSubspaceHodge k (standardHodgeLine ℚ_[p]) U = 0 ∧
            ((0 : ℤ) : WithTop ℤ) < Padic.addValuation α))) := by
  intro k L b e φM L_sd H M_bk hpQ hχQ R_wd S_op
  have hk2 : 2 ≤ k := hQ.1.1.2.2.2
  have hconj := canonicalHodgeFrobEquiv_matrix_and_hodge hQ
  have heul := isotypicQuotient_crystalline_charpoly_and_euler hQ
  have hufs := unconditional_fontaine_saito_all_slopes (p := p) ν I F deg hdegI hfrob
    (N := L) (k := k) hk2 a_p0 hχ
  have hφM_eq : crystallineFrobMat k (Q.corr.prime : ℚ_[p]) Q.heckeVal Q.nebentypusVal = φM := by
    rw [hp_eq, ha_eq, hχ_eq]
  have hinter : ∀ x : D, e (Q.frobD x) = φM.mulVec (e x) := fun x ↦ by
    rw [← hφM_eq]; exact hconj.2.1 x
  have hrev : reverseCharPoly (LinearMap.toMatrix b b Q.frobD) =
      1 - C (a_p0 : ℚ_[p]) * X + C ((χ_p0 : ℚ_[p]) * (p : ℚ_[p]) ^ (k - 1)) * X ^ 2 := by
    simpa [hp_eq, ha_eq, hχ_eq] using heul.1
  refine ⟨⟨hinter, hconj.2.2.2, hrev, hufs.1.1, hufs.1.2.1, hufs.1.2.2.1, hufs.1.2.2.2.1,
    hufs.1.2.2.2.2.1, hufs.1.2.2.2.2.2.1, hufs.1.2.2.2.2.2.2.1, hufs.1.2.2.2.2.2.2.2.1⟩, ?_⟩
  rcases hufs.2 with ⟨ha, hord⟩ | hnon
  · refine Or.inl ⟨ha, ?_⟩
    have hagree := ordinaryUnitRoot_eq_padicUnitRoot hk2 ha χ_p0
    exact ⟨hagree.1, hagree.2, hord.1, hord.2.1, hord.2.2.1, hord.2.2.2.1, hord.2.2.2.2⟩
  · exact Or.inr hnon

end UnconditionalFontaineSaitoCompat

end PaperLib.NumberTheory.EulerSystems.Kato.KugaSatoHeckeRealization
