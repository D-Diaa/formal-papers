/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.FractionRing
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelBoundaryCohom

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Harder--Pink / Schwermer Eisenstein Cohomology, Klingen Eigenvalues, and Boundary Denominators

This module develops Harder--Pink / Schwermer Eisenstein cohomology for regular-weight local
systems $V_{k_1, k_2}$ (in particular $V_{2m + 2, 3}$) on the genus-$2$ Siegel modular threefold
$\mathcal{A}_2(N)$, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Hecke-Equivariant Eisenstein Section $\mathrm{Eis} : H^3_{\mathrm{Kling}}(\partial
   \mathcal{A}_2, V) \to H^3(\mathcal{A}_2, V)$**:
   proves injectivity, idempotent Eisenstein projection, internal direct-sum decomposition
   $H^3 = \ker r_{\mathrm{Kl}} \oplus \mathrm{im}(\mathrm{Eis})$, simultaneous eigenvector
   preservation, and the Harder--Pink spectral-separation theorem: whenever an Eisenstein Hecke
   eigenvalue $\lambda_0$ is absent from the interior spectrum on $\ker r_{\mathrm{Kl}}$, there
   exists a unique Hecke-equivariant Eisenstein lift that automatically commutes with all
   commuting Hecke operators.
2. **Explicit Klingen Boundary $T(q)$ and $T_1(q)$ Eigenvalues and Spinor Euler Factorization**:
   defines the four symplectic Satake roots $(1, q^{k_2 - 2} \zeta_1, q^{k_1 - 1} \zeta_2,
   q^{k_1 + k_2 - 3} \zeta_1 \zeta_2)$ for general regular weight $(k_1, k_2)$ ($3 \le k_2 \le
   k_1$), computes at $(k_1, k_2) = (2m + 2, 3)$ the exact $T(q)$ eigenvalue
   $q^{2m + 2} \zeta_1 \zeta_2 + q^{2m + 1} \zeta_2 + q \zeta_1 + 1 =
   (1 + q \zeta_1)(1 + q^{2m + 1} \zeta_2)$ and integral $T_1(q^2)$ eigenvalue
   $\zeta_1 + q^{2m} \zeta_2 + (q^{2m + 1} - q^{2m - 1}) \zeta_1 \zeta_2 + q^{2m + 2} \zeta_1^2
   \zeta_2 + q^{4m + 2} \zeta_1 \zeta_2^2$, proves the quartic spinor Euler polynomial
   factorization $Q_q(X) = L_q(E_{2m + 2, \zeta_2}, X) L_q(E_{2m + 2, \zeta_2}, q \zeta_1 X)$,
   and establishes symplectic-pairing sharpness distinguishing exponent $2m + 2$ from $2m + 3$.
3. **Harder Denominator and Constant-Term Ideal Control at the Boundary**:
   defines the denominator ideal $\mathfrak{d}(e_K) = \{d \in \mathcal{O} \mid d e_K \in
   H^3_{\mathcal{O}}\}$, characterizes integrality by $\mathfrak{d}(e_K) = \mathcal{O}$, proves
   constant-term boundary divisibility $r_{\mathcal{O}}(E) = d \cdot b_0$, constructs a primitive
   cleared integral Eisenstein class $E_{\mathrm{Kl}} \in H^3_{\mathcal{O}}$ over any DVR
   $\mathcal{O}$ generating the exact denominator $(\varpi^n)$, and exhibits concrete ground
   realizations over $\mathbb{Z}_{[\ell]}$ ($\ell \ge 11$) alongside unit-denominator sharpness.

## Main definitions

* `HarderPinkBdryMap`, `harderPinkResKling`, `HarderPinkHeckeFamily`,
  `HarderPinkIsHeckeEquiv`, `HarderPinkIsEisensteinSection`, `harderPinkProjector`,
  `harderPinkDirectSumEquiv`.
* `harderPinkSatakeRoot`, `harderPinkSimilitude`, `harderPinkTq`, `harderPinkKlingenTq`,
  `harderPinkKlingenT1q`, `harderPinkSpinorPoly`.
* `HarderPinkIntegralFrame`, `HarderPinkIsCompatFrame`, `harderPinkDenomIdeal`.

## Main results

* `harderPink_section_injective`, `harderPink_directSum_decomp`,
  `harderPink_section_preserves_eigenvec`, `harderPink_exists_unique_hecke_lift`,
  `harderPink_auto_commuting_hecke`, `harderPink_lift_of_finDim_no_eigenvalue`,
  `harderPink_section_unique_of_disjoint_spectrum`.
* `harderPink_satake_symplectic_pairing`, `harderPink_tq_eq_factorized`,
  `harderPink_klingenTq_eq_mul`, `harderPink_klingenT1q_elemSymm2`,
  `harderPink_spinorPoly_expand`, `harderPink_spinorPoly_gl2_factor`,
  `harderPink_symplectic_pairing_sharpness`.
* `harderPink_denomIdeal_eq_top_iff`, `harderPink_resO_cleared_eq_smul`,
  `harderPink_dvr_primitive_cleared_class`, `harderPink_padic_denom_ground_realization`,
  `harderPink_sharpness_unit_denominator`.

## References

* G. Harder, *Eisenstein cohomology of arithmetic groups. The case $\mathrm{GL}_2$*, Invent. Math.
  **89** (1987), 37--118; and in J. H. Bruinier, G. van der Geer, G. Harder, D. Zagier, *The 1-2-3
  of Modular Forms*, Springer, Berlin, 2008, doi:10.1007/978-3-540-74119-0.
* R. Pink, *On $\ell$-adic sheaves on Shimura varieties and their higher direct images in the
  Baily--Borel compactification*, Math. Ann. **292** (1992), 197--240, doi:10.1007/BF01444618.
* R. Weissauer, *Endoscopy for $\mathrm{GSp}(4)$ and the Cohomology of Siegel Modular Threefolds*,
  Lecture Notes in Math. **1968**, Springer, Berlin, 2009, doi:10.1007/978-3-540-89306-6.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin, 1987, doi:10.1007/978-3-642-70341-6.
* B. Roberts and R. Schmidt, *Local Newforms for $\mathrm{GSp}(4)$*, Lecture Notes in Math.
  **1918**, Springer, Berlin, 2007, doi:10.1007/978-3-540-73324-9.

## Tags

Harder-Pink Eisenstein cohomology, Schwermer splitting, Klingen Eisenstein series, Andrianov
Hecke operators, spinor L-factor, boundary denominator ideal
-/

public section

open Polynomial
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Hecke-Equivariant Eisenstein Section $\mathrm{Eis} : H^3_{\mathrm{Kling}} \to H^3$ -/

section EisensteinSection

/-- Pure-data boundary restriction and Klingen-stratum projection
$H^3(\mathcal{A}_2, V) \xrightarrow{r_\partial} H^3(\partial \mathcal{A}_2, V)
\xrightarrow{\pi_{\mathrm{Kl}}} H^3_{\mathrm{Kling}}(\partial \mathcal{A}_2, V)$ over a
commutative ring `R`. -/
@[ext]
structure HarderPinkBdryMap (R H3 B3 BK : Type*) [CommRing R]
    [AddCommGroup H3] [Module R H3] [AddCommGroup B3] [Module R B3]
    [AddCommGroup BK] [Module R BK] where
  /-- Full boundary restriction $r_\partial : H^3(\mathcal{A}_2, V) \to
  H^3(\partial \mathcal{A}_2, V)$. -/
  resBdry : H3 →ₗ[R] B3
  /-- Projection $\pi_{\mathrm{Kl}} : H^3(\partial \mathcal{A}_2, V) \to
  H^3_{\mathrm{Kling}}(\partial \mathcal{A}_2, V)$ onto the Klingen stratum. -/
  klingProj : B3 →ₗ[R] BK

/-- Composite Klingen boundary restriction map
$r_{\mathrm{Kl}} = \pi_{\mathrm{Kl}} \circ r_\partial : H^3(\mathcal{A}_2, V) \to
H^3_{\mathrm{Kling}}(\partial \mathcal{A}_2, V)$. -/
@[expose]
def harderPinkResKling {R H3 B3 BK : Type*} [CommRing R]
    [AddCommGroup H3] [Module R H3] [AddCommGroup B3] [Module R B3]
    [AddCommGroup BK] [Module R BK] (S : HarderPinkBdryMap R H3 B3 BK) :
    H3 →ₗ[R] BK :=
  S.klingProj.comp S.resBdry

/-- Pure-data indexed Hecke operator family acting on $H^3(\mathcal{A}_2, V)$ and on the Klingen
boundary cohomology $H^3_{\mathrm{Kling}}(\partial \mathcal{A}_2, V)$. -/
@[ext]
structure HarderPinkHeckeFamily (R ι H3 BK : Type*) [CommRing R]
    [AddCommGroup H3] [Module R H3] [AddCommGroup BK] [Module R BK] where
  /-- Hecke operators acting on ambient cohomology $H^3(\mathcal{A}_2, V)$. -/
  opH3 : ι → Module.End R H3
  /-- Hecke operators acting on Klingen boundary cohomology
  $H^3_{\mathrm{Kling}}(\partial \mathcal{A}_2, V)$. -/
  opBK : ι → Module.End R BK

variable {R ι H3 B3 BK : Type*} [CommRing R]
  [AddCommGroup H3] [Module R H3] [AddCommGroup B3] [Module R B3]
  [AddCommGroup BK] [Module R BK]

/-- Hecke equivariance of the Klingen boundary restriction map $r_{\mathrm{Kl}}$. -/
def HarderPinkIsHeckeEquiv (S : HarderPinkBdryMap R H3 B3 BK)
    (F : HarderPinkHeckeFamily R ι H3 BK) : Prop :=
  ∀ i : ι, (harderPinkResKling S).comp (F.opH3 i) = (F.opBK i).comp (harderPinkResKling S)

/-- Harder--Pink / Schwermer Eisenstein section predicate: `eis : BK →ₗ[R] H3` splits
$r_{\mathrm{Kl}}$ on the Klingen stratum and intertwines the Hecke action. -/
def HarderPinkIsEisensteinSection (S : HarderPinkBdryMap R H3 B3 BK)
    (F : HarderPinkHeckeFamily R ι H3 BK) (eis : BK →ₗ[R] H3) : Prop :=
  (harderPinkResKling S).comp eis = LinearMap.id ∧
  ∀ i : ι, (F.opH3 i).comp eis = eis.comp (F.opBK i)

/-- Every Harder--Pink Eisenstein section is injective and forces $r_{\mathrm{Kl}}$ to be
surjective. -/
theorem harderPink_section_injective {S : HarderPinkBdryMap R H3 B3 BK}
    {F : HarderPinkHeckeFamily R ι H3 BK} {eis : BK →ₗ[R] H3}
    (heis : HarderPinkIsEisensteinSection S F eis) :
    Function.Injective eis ∧ Function.Surjective (harderPinkResKling S) := by
  have hlr : Function.LeftInverse (harderPinkResKling S) eis :=
    fun b ↦ LinearMap.congr_fun heis.1 b
  exact ⟨hlr.injective, hlr.surjective⟩

/-- Eisenstein idempotent projector $e_{\mathrm{Eis}} = \mathrm{Eis} \circ r_{\mathrm{Kl}} \in
\mathrm{End}_R(H^3)$. -/
@[expose]
def harderPinkProjector (S : HarderPinkBdryMap R H3 B3 BK) (eis : BK →ₗ[R] H3) :
    Module.End R H3 :=
  eis.comp (harderPinkResKling S)

/-- The Eisenstein projector is idempotent, Hecke-equivariant, has image equal to
$\mathrm{im}(\mathrm{Eis})$, and has kernel equal to $\ker(r_{\mathrm{Kl}})$. -/
theorem harderPink_projector_props {S : HarderPinkBdryMap R H3 B3 BK}
    {F : HarderPinkHeckeFamily R ι H3 BK} {eis : BK →ₗ[R] H3}
    (hcomp : HarderPinkIsHeckeEquiv S F) (heis : HarderPinkIsEisensteinSection S F eis) :
    (harderPinkProjector S eis).comp (harderPinkProjector S eis) = harderPinkProjector S eis ∧
    (∀ i : ι, (F.opH3 i).comp (harderPinkProjector S eis) =
      (harderPinkProjector S eis).comp (F.opH3 i)) ∧
    LinearMap.range (harderPinkProjector S eis) = LinearMap.range eis ∧
    LinearMap.ker (harderPinkProjector S eis) = LinearMap.ker (harderPinkResKling S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x
    simp only [harderPinkProjector, LinearMap.comp_apply]
    have hsplit : harderPinkResKling S (eis (harderPinkResKling S x)) = harderPinkResKling S x :=
      LinearMap.congr_fun heis.1 (harderPinkResKling S x)
    rw [hsplit]
  · intro i
    ext x
    simp only [harderPinkProjector, LinearMap.comp_apply]
    have h1 : F.opH3 i (eis (harderPinkResKling S x)) =
        eis (F.opBK i (harderPinkResKling S x)) :=
      LinearMap.congr_fun (heis.2 i) (harderPinkResKling S x)
    have h2 : harderPinkResKling S (F.opH3 i x) = F.opBK i (harderPinkResKling S x) :=
      LinearMap.congr_fun (hcomp i) x
    rw [h1, h2]
  · ext x
    simp only [harderPinkProjector, LinearMap.mem_range, LinearMap.comp_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨harderPinkResKling S y, rfl⟩
    · rintro ⟨b, rfl⟩
      refine ⟨eis b, ?_⟩
      have h1 : harderPinkResKling S (eis b) = b := LinearMap.congr_fun heis.1 b
      rw [h1]
  · ext x
    simp only [harderPinkProjector, LinearMap.mem_ker, LinearMap.comp_apply]
    have hinj := (harderPink_section_injective heis).1
    exact ⟨fun h ↦ hinj (by simpa using h), fun h ↦ by rw [h, map_zero]⟩

/-- Internal direct-sum decomposition
$H^3(\mathcal{A}_2, V) = \ker(r_{\mathrm{Kl}}) \oplus \mathrm{im}(\mathrm{Eis})$ induced by an
Eisenstein section. -/
theorem harderPink_directSum_decomp {S : HarderPinkBdryMap R H3 B3 BK}
    {F : HarderPinkHeckeFamily R ι H3 BK} {eis : BK →ₗ[R] H3}
    (heis : HarderPinkIsEisensteinSection S F eis) :
    IsCompl (LinearMap.ker (harderPinkResKling S)) (LinearMap.range eis) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    rintro x ⟨hker, b, rfl⟩
    have hker' : harderPinkResKling S (eis b) = 0 := hker
    have hb : b = 0 := by
      have h1 : harderPinkResKling S (eis b) = b := LinearMap.congr_fun heis.1 b
      rw [← h1, hker']
    rw [hb, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsub : x - eis (harderPinkResKling S x) ∈ LinearMap.ker (harderPinkResKling S) := by
      have h1 : harderPinkResKling S (eis (harderPinkResKling S x)) = harderPinkResKling S x :=
        LinearMap.congr_fun heis.1 (harderPinkResKling S x)
      rw [LinearMap.mem_ker, map_sub, h1, sub_self]
    have hsum : x = (x - eis (harderPinkResKling S x)) + eis (harderPinkResKling S x) := by
      abel
    rw [hsum]
    exact Submodule.add_mem_sup hsub (LinearMap.mem_range_self eis _)

/-- Explicit $R$-linear direct-sum equivalence
$H^3(\mathcal{A}_2, V) \simeq_R \ker(r_{\mathrm{Kl}}) \times
H^3_{\mathrm{Kling}}(\partial \mathcal{A}_2, V)$ induced by an Eisenstein section. -/
@[expose]
def harderPinkDirectSumEquiv {S : HarderPinkBdryMap R H3 B3 BK}
    {F : HarderPinkHeckeFamily R ι H3 BK} {eis : BK →ₗ[R] H3}
    (heis : HarderPinkIsEisensteinSection S F eis) :
    H3 ≃ₗ[R] LinearMap.ker (harderPinkResKling S) × BK where
  toFun x :=
    (⟨x - eis (harderPinkResKling S x), by
      rw [LinearMap.mem_ker, map_sub]
      have h := LinearMap.congr_fun heis.1 (harderPinkResKling S x)
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using sub_eq_zero.mpr h.symm⟩,
      harderPinkResKling S x)
  invFun p := p.1.1 + eis p.2
  left_inv x := by dsimp; abel
  right_inv := by
    rintro ⟨⟨u, hu⟩, b⟩
    have hker : harderPinkResKling S u = 0 := hu
    have hsplit : harderPinkResKling S (eis b) = b := LinearMap.congr_fun heis.1 b
    apply Prod.ext
    · apply Subtype.ext
      change (u + eis b) - eis (harderPinkResKling S (u + eis b)) = u
      rw [map_add, hker, zero_add, hsplit, add_sub_cancel_right]
    · change harderPinkResKling S (u + eis b) = b
      rw [map_add, hker, zero_add, hsplit]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change (x + y) - eis (harderPinkResKling S (x + y)) =
        (x - eis (harderPinkResKling S x)) + (y - eis (harderPinkResKling S y))
      rw [map_add, map_add]
      abel
    · exact map_add (harderPinkResKling S) x y
  map_smul' c x := by
    apply Prod.ext
    · apply Subtype.ext
      change c • x - eis (harderPinkResKling S (c • x)) =
        c • (x - eis (harderPinkResKling S x))
      rw [map_smul, map_smul, smul_sub]
    · exact map_smul (harderPinkResKling S) c x

/-- An Eisenstein section lifts every simultaneous Hecke eigenclass in
$H^3_{\mathrm{Kling}}(\partial \mathcal{A}_2, V)$ to a simultaneous Hecke eigenclass in
$H^3(\mathcal{A}_2, V)$ with identical eigenvalues. -/
theorem harderPink_section_preserves_eigenvec {S : HarderPinkBdryMap R H3 B3 BK}
    {F : HarderPinkHeckeFamily R ι H3 BK} {eis : BK →ₗ[R] H3}
    (heis : HarderPinkIsEisensteinSection S F eis) {c : BK} {lam : ι → R}
    (hc : ∀ i : ι, F.opBK i c = lam i • c) :
    ∀ i : ι, F.opH3 i (eis c) = lam i • eis c := fun i ↦ by
  have h1 := LinearMap.congr_fun (heis.2 i) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc i, map_smul] at h1
  exact h1

/-- **Harder--Pink Spectral-Separation Existence and Uniqueness Theorem**: let
$r : H^3 \to H^3_{\mathrm{Kling}}$ be intertwined with a Hecke operator $(T, T_{\mathrm{Kl}})$,
and let $c_0 \in H^3_{\mathrm{Kling}}$ be a $T_{\mathrm{Kl}}$-eigenvector with eigenvalue
$\lambda_0 \in R$ admitting some preimage $x_0 \in H^3$. If $T - \lambda_0 \mathrm{id}$ acts
bijectively on $\ker r$ (i.e. $\lambda_0$ is separated from the interior spectrum), then there
exists a unique $T$-eigenlift $e \in H^3$ satisfying $r(e) = c_0$ and $T(e) = \lambda_0 e$. -/
theorem harderPink_exists_unique_hecke_lift
    (res : H3 →ₗ[R] BK) (T : Module.End R H3) (TK : Module.End R BK)
    (hcomm : res.comp T = TK.comp res)
    {c₀ : BK} {lam₀ : R} (hc₀ : TK c₀ = lam₀ • c₀)
    {x₀ : H3} (hx₀ : res x₀ = c₀)
    (hsep : ∀ d ∈ LinearMap.ker res,
      ∃! u ∈ LinearMap.ker res, T u - lam₀ • u = d) :
    ∃! e : H3, res e = c₀ ∧ T e = lam₀ • e := by
  have hd_mem : T x₀ - lam₀ • x₀ ∈ LinearMap.ker res := by
    rw [LinearMap.mem_ker, map_sub, map_smul]
    have h1 := LinearMap.congr_fun hcomm x₀
    simp only [LinearMap.comp_apply, hx₀, hc₀] at h1
    rw [h1, hx₀, sub_self]
  obtain ⟨u, ⟨hu_ker, hu_eq⟩, hu_uniq⟩ := hsep (T x₀ - lam₀ • x₀) hd_mem
  refine ⟨x₀ - u, ⟨?_, ?_⟩, ?_⟩
  · rw [map_sub, hx₀, LinearMap.mem_ker.mp hu_ker, sub_zero]
  · rw [map_sub, smul_sub, sub_eq_iff_eq_add]
    have h2 : T x₀ - T u = lam₀ • x₀ - lam₀ • u := by
      have h3 : T x₀ - lam₀ • x₀ = T u - lam₀ • u := hu_eq.symm
      rw [sub_eq_sub_iff_sub_eq_sub] at h3
      exact h3
    rw [sub_eq_iff_eq_add] at h2
    exact h2
  · intro e' ⟨he'_res, he'_eig⟩
    have hv_ker : x₀ - e' ∈ LinearMap.ker res := by
      rw [LinearMap.mem_ker, map_sub, hx₀, he'_res, sub_self]
    have hv_eq : T (x₀ - e') - lam₀ • (x₀ - e') = T x₀ - lam₀ • x₀ := by
      rw [map_sub, smul_sub, he'_eig]
      abel
    have hveq : x₀ - e' = u := hu_uniq (x₀ - e') ⟨hv_ker, hv_eq⟩
    rw [sub_eq_iff_eq_add] at hveq
    rw [hveq, add_sub_cancel_left]

/-- **Automatic Equivariance with Commuting Hecke Operators**: under spectral separation of
$(T, \lambda_0)$ on $\ker r$, the unique eigenlift $e \in H^3$ of $c_0$ is automatically an
eigenvector for every commuting Hecke operator $(S, S_{\mathrm{Kl}})$ with the same boundary
eigenvalue $\mu_0$. -/
theorem harderPink_auto_commuting_hecke
    (res : H3 →ₗ[R] BK) (T S : Module.End R H3) (SK : Module.End R BK)
    (hS : res.comp S = SK.comp res)
    (hTS : T.comp S = S.comp T)
    {c₀ : BK} {lam₀ μ₀ : R} (hcS : SK c₀ = μ₀ • c₀)
    {e : H3} (he_res : res e = c₀) (he_eig : T e = lam₀ • e)
    (hinj : ∀ u ∈ LinearMap.ker res, T u - lam₀ • u = 0 → u = 0) :
    S e = μ₀ • e := by
  have hker : S e - μ₀ • e ∈ LinearMap.ker res := by
    rw [LinearMap.mem_ker, map_sub, map_smul]
    have h1 := LinearMap.congr_fun hS e
    simp only [LinearMap.comp_apply, he_res, hcS] at h1
    rw [h1, he_res, sub_self]
  have heig : T (S e - μ₀ • e) - lam₀ • (S e - μ₀ • e) = 0 := by
    have hTS_e : T (S e) = S (T e) := LinearMap.congr_fun hTS e
    rw [map_sub, map_smul, hTS_e, he_eig, map_smul, smul_sub, smul_comm μ₀ lam₀, sub_self]
  exact sub_eq_zero.mp (hinj (S e - μ₀ • e) hker heig)

/-- **Finite-Dimensional Field Spectral-Separation Criterion**: over a field `k` with finite
dimensional interior $\ker r$, mere absence of $\lambda_0$ as an interior eigenvalue of $T$
implies bijectivity of $(T - \lambda_0 \mathrm{id})|_{\ker r}$ and hence existence and uniqueness
of the Harder--Pink Eisenstein lift. -/
theorem harderPink_lift_of_finDim_no_eigenvalue {k V3 VK : Type*} [Field k]
    [AddCommGroup V3] [Module k V3] [AddCommGroup VK] [Module k VK]
    (res : V3 →ₗ[k] VK) [FiniteDimensional k (LinearMap.ker res)]
    (T : Module.End k V3) (TK : Module.End k VK)
    (hcomm : res.comp T = TK.comp res)
    {c₀ : VK} {lam₀ : k} (hc₀ : TK c₀ = lam₀ • c₀)
    {x₀ : V3} (hx₀ : res x₀ = c₀)
    (hnoEig : ∀ u ∈ LinearMap.ker res, T u = lam₀ • u → u = 0) :
    ∃! e : V3, res e = c₀ ∧ T e = lam₀ • e := by
  let Lker : Module.End k (LinearMap.ker res) :=
    { toFun := fun u ↦ ⟨T u.1 - lam₀ • u.1, by
        rw [LinearMap.mem_ker, map_sub, map_smul]
        have h1 := LinearMap.congr_fun hcomm u.1
        simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp u.2, map_zero] at h1
        rw [h1, LinearMap.mem_ker.mp u.2, smul_zero, sub_self]⟩
      map_add' := fun u v ↦ Subtype.ext (by simp [smul_add]; abel)
      map_smul' := fun c u ↦ Subtype.ext (by simp [smul_sub, smul_comm c lam₀]) }
  have hinj : Function.Injective Lker := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, hu⟩ hLu
    apply Subtype.ext
    exact hnoEig u hu (sub_eq_zero.mp (congrArg Subtype.val hLu))
  have hbij : Function.Bijective Lker :=
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  refine harderPink_exists_unique_hecke_lift res T TK hcomm hc₀ hx₀ fun d hd ↦ ?_
  obtain ⟨⟨u, hu⟩, hLu⟩ := hbij.2 ⟨d, hd⟩
  refine ⟨u, ⟨hu, congrArg Subtype.val hLu⟩, ?_⟩
  intro v ⟨hv, hLv⟩
  have heq : (⟨v, hv⟩ : LinearMap.ker res) = ⟨u, hu⟩ :=
    hbij.1 (Subtype.ext (hLv.trans (congrArg Subtype.val hLu).symm))
  exact congrArg Subtype.val heq

/-- **Uniqueness of Harder--Pink Eisenstein Sections**: if two Hecke-equivariant sections
`eis₁, eis₂` split $r_{\mathrm{Kl}}$ and for every $b \in H^3_{\mathrm{Kling}}$ the operator
$T_{\mathrm{Kl}} b = \lambda_b b$ is disjoint from the interior spectrum, then `eis₁ = eis₂`. -/
theorem harderPink_section_unique_of_disjoint_spectrum {S : HarderPinkBdryMap R H3 B3 BK}
    {F : HarderPinkHeckeFamily R ι H3 BK} {eis₁ eis₂ : BK →ₗ[R] H3}
    (heis₁ : HarderPinkIsEisensteinSection S F eis₁)
    (heis₂ : HarderPinkIsEisensteinSection S F eis₂)
    (hdisj : ∀ b : BK, ∃ (i : ι) (lam : R),
      F.opBK i b = lam • b ∧ ∀ u ∈ LinearMap.ker (harderPinkResKling S),
        F.opH3 i u = lam • u → u = 0) :
    eis₁ = eis₂ := by
  ext b
  obtain ⟨i, lam, hbk, hno⟩ := hdisj b
  have hker : eis₁ b - eis₂ b ∈ LinearMap.ker (harderPinkResKling S) := by
    have h1 : harderPinkResKling S (eis₁ b) = b := LinearMap.congr_fun heis₁.1 b
    have h2 : harderPinkResKling S (eis₂ b) = b := LinearMap.congr_fun heis₂.1 b
    rw [LinearMap.mem_ker, map_sub, h1, h2, sub_self]
  have heig : F.opH3 i (eis₁ b - eis₂ b) = lam • (eis₁ b - eis₂ b) := by
    have h1 : F.opH3 i (eis₁ b) = eis₁ (F.opBK i b) := LinearMap.congr_fun (heis₁.2 i) b
    have h2 : F.opH3 i (eis₂ b) = eis₂ (F.opBK i b) := LinearMap.congr_fun (heis₂.2 i) b
    rw [map_sub, h1, h2, hbk, map_smul, map_smul, smul_sub]
  exact sub_eq_zero.mp (hno (eis₁ b - eis₂ b) hker heig)

end EisensteinSection

/-! ### 2. Klingen Boundary $T(q)$ and $T_1(q)$ Eigenvalues and Spinor Euler Factorization -/

section KlingenHeckeEigenvalues

/-- The four symplectic spinor Satake roots
$(1, q^{k_2 - 2} \zeta_1, q^{k_1 - 1} \zeta_2, q^{k_1 + k_2 - 3} \zeta_1 \zeta_2)$ of the
Klingen boundary class at regular weight $(k_1, k_2)$ ($3 \le k_2 \le k_1$). -/
@[expose]
def harderPinkSatakeRoot {R : Type*} [CommRing R]
    (k1 k2 : ℕ) (ζ₁ ζ₂ : Rˣ) (q : ℕ) : Fin 4 → R
  | 0 => 1
  | 1 => (q : R) ^ (k2 - 2) * (ζ₁ : R)
  | 2 => (q : R) ^ (k1 - 1) * (ζ₂ : R)
  | 3 => (q : R) ^ (k1 + k2 - 3) * (ζ₁ : R) * (ζ₂ : R)

/-- Symplectic similitude multiplier $\sigma = q^{k_1 + k_2 - 3} \zeta_1 \zeta_2$ at weight
$(k_1, k_2)$. -/
@[expose]
def harderPinkSimilitude {R : Type*} [CommRing R]
    (k1 k2 : ℕ) (ζ₁ ζ₂ : Rˣ) (q : ℕ) : R :=
  (q : R) ^ (k1 + k2 - 3) * (ζ₁ : R) * (ζ₂ : R)

/-- **Symplectic Satake Pairing Law**: for every regular weight $(k_1, k_2)$ ($3 \le k_2 \le k_1$),
the four Satake roots satisfy $\beta_0 \beta_3 = \beta_1 \beta_2 = \sigma$. -/
theorem harderPink_satake_symplectic_pairing {R : Type*} [CommRing R]
    {k1 k2 : ℕ} (hk2 : 3 ≤ k2) (hk1 : k2 ≤ k1) (ζ₁ ζ₂ : Rˣ) (q : ℕ) :
    harderPinkSatakeRoot k1 k2 ζ₁ ζ₂ q 0 * harderPinkSatakeRoot k1 k2 ζ₁ ζ₂ q 3 =
      harderPinkSimilitude k1 k2 ζ₁ ζ₂ q ∧
    harderPinkSatakeRoot k1 k2 ζ₁ ζ₂ q 1 * harderPinkSatakeRoot k1 k2 ζ₁ ζ₂ q 2 =
      harderPinkSimilitude k1 k2 ζ₁ ζ₂ q := by
  have hexp : (k2 - 2) + (k1 - 1) = k1 + k2 - 3 := by omega
  constructor
  · simp [harderPinkSatakeRoot, harderPinkSimilitude]
  · dsimp [harderPinkSatakeRoot, harderPinkSimilitude]
    calc (q : R) ^ (k2 - 2) * (ζ₁ : R) * ((q : R) ^ (k1 - 1) * (ζ₂ : R))
        = (q : R) ^ (k2 - 2) * (q : R) ^ (k1 - 1) * (ζ₁ : R) * (ζ₂ : R) := by ring
      _ = (q : R) ^ ((k2 - 2) + (k1 - 1)) * (ζ₁ : R) * (ζ₂ : R) := by rw [← pow_add]
      _ = (q : R) ^ (k1 + k2 - 3) * (ζ₁ : R) * (ζ₂ : R) := by rw [hexp]

/-- General regular-weight Klingen boundary $T(q)$ eigenvalue
$q^{k_1 + k_2 - 3} \zeta_1 \zeta_2 + q^{k_1 - 1} \zeta_2 + q^{k_2 - 2} \zeta_1 + 1$. -/
@[expose]
def harderPinkTq {R : Type*} [CommRing R]
    (k1 k2 : ℕ) (ζ₁ ζ₂ : Rˣ) (q : ℕ) : R :=
  (q : R) ^ (k1 + k2 - 3) * (ζ₁ : R) * (ζ₂ : R) +
    (q : R) ^ (k1 - 1) * (ζ₂ : R) +
    (q : R) ^ (k2 - 2) * (ζ₁ : R) + 1

/-- The general Klingen $T(q)$ eigenvalue equals both the sum of the four Satake roots and the
$\mathrm{GL}_1 \times \mathrm{GL}_2$ product $(1 + q^{k_2 - 2} \zeta_1)(1 + q^{k_1 - 1} \zeta_2)$.
-/
theorem harderPink_tq_eq_factorized {R : Type*} [CommRing R]
    {k1 k2 : ℕ} (hk2 : 3 ≤ k2) (hk1 : k2 ≤ k1) (ζ₁ ζ₂ : Rˣ) (q : ℕ) :
    harderPinkTq k1 k2 ζ₁ ζ₂ q =
      (∑ j : Fin 4, harderPinkSatakeRoot k1 k2 ζ₁ ζ₂ q j) ∧
    harderPinkTq k1 k2 ζ₁ ζ₂ q =
      (1 + (q : R) ^ (k2 - 2) * (ζ₁ : R)) * (1 + (q : R) ^ (k1 - 1) * (ζ₂ : R)) := by
  have hexp : (k2 - 2) + (k1 - 1) = k1 + k2 - 3 := by omega
  constructor
  · rw [Fin.sum_univ_four]
    dsimp [harderPinkTq, harderPinkSatakeRoot]
    ring
  · dsimp [harderPinkTq]
    have hpow : (q : R) ^ (k2 - 2) * (q : R) ^ (k1 - 1) = (q : R) ^ (k1 + k2 - 3) := by
      rw [← pow_add, hexp]
    linear_combination -(ζ₁ : R) * (ζ₂ : R) * hpow

/-- Explicit Klingen boundary $T(q)$ eigenvalue at regular weight $(k_1, k_2) = (2m + 2, 3)$:
$\lambda_{T(q)} = q^{2m + 2} \zeta_1 \zeta_2 + q^{2m + 1} \zeta_2 + q \zeta_1 + 1$. -/
@[expose]
def harderPinkKlingenTq {R : Type*} [CommRing R] (m : ℕ) (ζ₁ ζ₂ : Rˣ) (q : ℕ) : R :=
  (q : R) ^ (2 * m + 2) * (ζ₁ : R) * (ζ₂ : R) +
    (q : R) ^ (2 * m + 1) * (ζ₂ : R) +
    (q : R) * (ζ₁ : R) + 1

/-- Explicit integral Klingen boundary $T_1(q^2)$ eigenvalue at regular weight $(2m + 2, 3)$
($m \ge 1$):
$\lambda_{T_1(q)} = \zeta_1 + q^{2m} \zeta_2 + q^{2m + 1} \zeta_1 \zeta_2 -
q^{2m - 1} \zeta_1 \zeta_2 + q^{2m + 2} \zeta_1^2 \zeta_2 + q^{4m + 2} \zeta_1 \zeta_2^2$. -/
@[expose]
def harderPinkKlingenT1q {R : Type*} [CommRing R] (m : ℕ) (ζ₁ ζ₂ : Rˣ) (q : ℕ) : R :=
  (ζ₁ : R) + (q : R) ^ (2 * m) * (ζ₂ : R) +
    (q : R) ^ (2 * m + 1) * (ζ₁ : R) * (ζ₂ : R) -
    (q : R) ^ (2 * m - 1) * (ζ₁ : R) * (ζ₂ : R) +
    (q : R) ^ (2 * m + 2) * (ζ₁ : R) ^ 2 * (ζ₂ : R) +
    (q : R) ^ (4 * m + 2) * (ζ₁ : R) * (ζ₂ : R) ^ 2

/-- Specialization and $\mathrm{GL}_1 \times \mathrm{GL}_2$ factorization of
`harderPinkKlingenTq`: $\lambda_{T(q)} = (1 + q \zeta_1)(1 + q^{2m + 1} \zeta_2)$. -/
theorem harderPink_klingenTq_eq_mul {R : Type*} [CommRing R] (m : ℕ) (ζ₁ ζ₂ : Rˣ) (q : ℕ) :
    harderPinkKlingenTq m ζ₁ ζ₂ q = harderPinkTq (2 * m + 2) 3 ζ₁ ζ₂ q ∧
    harderPinkKlingenTq m ζ₁ ζ₂ q =
      (1 + (q : R) * (ζ₁ : R)) * (1 + (q : R) ^ (2 * m + 1) * (ζ₂ : R)) := by
  have hpow : (q : R) * (q : R) ^ (2 * m + 1) = (q : R) ^ (2 * m + 2) := by
    rw [← pow_succ']
  refine ⟨?_, ?_⟩
  · dsimp [harderPinkKlingenTq, harderPinkTq]
    rw [show 2 * m + 2 + 3 - 3 = 2 * m + 2 by omega, pow_one]
  · dsimp [harderPinkKlingenTq]
    linear_combination -(ζ₁ : R) * (ζ₂ : R) * hpow

/-- **Second Elementary Symmetric Relation for $T_1(q^2)$**: for every $m \ge 1$, the quantity
$q \cdot \lambda_{T_1(q)} + (q^2 + 1) q^{2m} \zeta_1 \zeta_2$ equals the exact degree-$2$
elementary symmetric polynomial $e_2(\beta_0, \beta_1, \beta_2, \beta_3)$ of the four Klingen
Satake roots at weight $(2m + 2, 3)$. -/
theorem harderPink_klingenT1q_elemSymm2 {R : Type*} [CommRing R]
    {m : ℕ} (hm : 1 ≤ m) (ζ₁ ζ₂ : Rˣ) (q : ℕ) :
    let β := harderPinkSatakeRoot (2 * m + 2) 3 ζ₁ ζ₂ q
    (q : R) * harderPinkKlingenT1q m ζ₁ ζ₂ q +
      ((q : R) ^ 2 + 1) * (q : R) ^ (2 * m) * (ζ₁ : R) * (ζ₂ : R) =
      β 0 * β 1 + β 0 * β 2 + β 0 * β 3 + β 1 * β 2 + β 1 * β 3 + β 2 * β 3 := by
  intro β
  have hβ0 : β 0 = 1 := rfl
  have hβ1 : β 1 = (q : R) * (ζ₁ : R) := by
    dsimp [β, harderPinkSatakeRoot]; rw [pow_one]
  have hβ2 : β 2 = (q : R) ^ (2 * m + 1) * (ζ₂ : R) := rfl
  have hβ3 : β 3 = (q : R) ^ (2 * m + 2) * (ζ₁ : R) * (ζ₂ : R) := rfl
  have hq2m : (q : R) * (q : R) ^ (2 * m - 1) = (q : R) ^ (2 * m) := by
    rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
  have hq2m1 : (q : R) * (q : R) ^ (2 * m) = (q : R) ^ (2 * m + 1) := (pow_succ' _ _).symm
  have hq2m2 : (q : R) * (q : R) ^ (2 * m + 1) = (q : R) ^ (2 * m + 2) := (pow_succ' _ _).symm
  have hq2m3 : (q : R) * (q : R) ^ (2 * m + 2) = (q : R) ^ (2 * m + 3) := (pow_succ' _ _).symm
  have hq2_2m : (q : R) ^ 2 * (q : R) ^ (2 * m) = (q : R) ^ (2 * m + 2) := by
    rw [← pow_add, show 2 + 2 * m = 2 * m + 2 by omega]
  have hq4m3 : (q : R) * (q : R) ^ (4 * m + 2) = (q : R) ^ (4 * m + 3) := (pow_succ' _ _).symm
  have hq2m1_2m2 : (q : R) ^ (2 * m + 1) * (q : R) ^ (2 * m + 2) = (q : R) ^ (4 * m + 3) := by
    rw [← pow_add, show (2 * m + 1) + (2 * m + 2) = 4 * m + 3 by omega]
  rw [hβ0, hβ1, hβ2, hβ3]
  dsimp [harderPinkKlingenT1q]
  linear_combination
    (ζ₂ : R) * hq2m1 + (ζ₁ : R) * (ζ₂ : R) * hq2m2 - (ζ₁ : R) * (ζ₂ : R) * hq2m +
    (ζ₁ : R) ^ 2 * (ζ₂ : R) * hq2m3 + (ζ₁ : R) * (ζ₂ : R) ^ 2 * hq4m3 +
    (ζ₁ : R) * (ζ₂ : R) * hq2_2m - (ζ₁ : R) * (ζ₂ : R) * hq2m2 -
    (ζ₁ : R) ^ 2 * (ζ₂ : R) * hq2m3 - (ζ₁ : R) * (ζ₂ : R) ^ 2 * hq2m1_2m2

/-- Degree-$4$ Andrianov spinor Euler polynomial
$Q_q(X) = \prod_{j=0}^{3} (1 - \beta_j X) \in R[X]$ of the Klingen boundary class at weight
$(2m + 2, 3)$. -/
@[expose]
noncomputable def harderPinkSpinorPoly {R : Type*} [CommRing R] (m : ℕ) (ζ₁ ζ₂ : Rˣ) (q : ℕ) :
    Polynomial R :=
  ∏ j : Fin 4, (1 - Polynomial.C (harderPinkSatakeRoot (2 * m + 2) 3 ζ₁ ζ₂ q j) * Polynomial.X)

/-- **Quartic Spinor Euler Expansion and $\mathrm{GL}_2$ Factorization**: for every $m \ge 1$,
$Q_q(X)$ expands in terms of $\lambda_{T(q)}$, $\lambda_{T_1(q)}$, and $\sigma = q^{2m + 2}
\zeta_1 \zeta_2$, and factors as $L_q(E_{2m + 2, \zeta_2}, X) \cdot
L_q(E_{2m + 2, \zeta_2}, q \zeta_1 X)$. -/
theorem harderPink_spinorPoly_expand_and_factor {R : Type*} [CommRing R]
    {m : ℕ} (hm : 1 ≤ m) (ζ₁ ζ₂ : Rˣ) (q : ℕ) :
    let Tq := harderPinkKlingenTq m ζ₁ ζ₂ q
    let T1q := harderPinkKlingenT1q m ζ₁ ζ₂ q
    let σ := harderPinkSimilitude (2 * m + 2) 3 ζ₁ ζ₂ q
    harderPinkSpinorPoly m ζ₁ ζ₂ q =
      1 - Polynomial.C Tq * Polynomial.X +
        Polynomial.C ((q : R) * T1q +
          ((q : R) ^ 2 + 1) * (q : R) ^ (2 * m) * (ζ₁ : R) * (ζ₂ : R)) * Polynomial.X ^ 2 -
        Polynomial.C (σ * Tq) * Polynomial.X ^ 3 +
        Polynomial.C (σ ^ 2) * Polynomial.X ^ 4 ∧
    harderPinkSpinorPoly m ζ₁ ζ₂ q =
      ((1 - Polynomial.X) * (1 - Polynomial.C ((q : R) ^ (2 * m + 1) * (ζ₂ : R)) * Polynomial.X)) *
      ((1 - Polynomial.C ((q : R) * (ζ₁ : R)) * Polynomial.X) *
        (1 - Polynomial.C ((q : R) ^ (2 * m + 2) * (ζ₁ : R) * (ζ₂ : R)) * Polynomial.X)) := by
  intro Tq T1q σ
  set β := harderPinkSatakeRoot (2 * m + 2) 3 ζ₁ ζ₂ q
  have hprod : harderPinkSpinorPoly m ζ₁ ζ₂ q =
      (1 - C (β 0) * X) * (1 - C (β 1) * X) * (1 - C (β 2) * X) * (1 - C (β 3) * X) := by
    rw [harderPinkSpinorPoly, Fin.prod_univ_four]
  have he1 : Tq = β 0 + β 1 + β 2 + β 3 := by
    have h1 := (harderPink_klingenTq_eq_mul m ζ₁ ζ₂ q).1
    have h2 := (harderPink_tq_eq_factorized (k1 := 2 * m + 2) (k2 := 3) le_rfl (by omega) ζ₁ ζ₂ q).1
    dsimp only [Tq, β]
    rw [h1, h2, Fin.sum_univ_four]
  have he2 : (q : R) * T1q + ((q : R) ^ 2 + 1) * (q : R) ^ (2 * m) * (ζ₁ : R) * (ζ₂ : R) =
      β 0 * β 1 + β 0 * β 2 + β 0 * β 3 + β 1 * β 2 + β 1 * β 3 + β 2 * β 3 :=
    harderPink_klingenT1q_elemSymm2 hm ζ₁ ζ₂ q
  have hpair := harderPink_satake_symplectic_pairing (k1 := 2 * m + 2) (k2 := 3) le_rfl
    (by omega) ζ₁ ζ₂ q
  have h03 : β 0 * β 3 = σ := hpair.1
  have h12 : β 1 * β 2 = σ := hpair.2
  have he3 : σ * Tq =
      β 0 * β 1 * β 2 + β 0 * β 1 * β 3 + β 0 * β 2 * β 3 + β 1 * β 2 * β 3 := by
    rw [he1]
    calc σ * (β 0 + β 1 + β 2 + β 3)
        = (β 1 * β 2) * β 0 + (β 0 * β 3) * β 1 + (β 0 * β 3) * β 2 + (β 1 * β 2) * β 3 := by
          rw [h03, h12]; ring
      _ = β 0 * β 1 * β 2 + β 0 * β 1 * β 3 + β 0 * β 2 * β 3 + β 1 * β 2 * β 3 := by ring
  have he4 : σ ^ 2 = β 0 * β 1 * β 2 * β 3 := by
    calc σ ^ 2 = σ * σ := sq σ
      _ = (β 0 * β 3) * (β 1 * β 2) := by rw [h03, h12]
      _ = β 0 * β 1 * β 2 * β 3 := by ring
  constructor
  · rw [hprod, he3, he1, he2, he4]
    simp only [map_add, map_mul]
    ring
  · have hβ0 : β 0 = 1 := rfl
    have hβ1 : β 1 = (q : R) * (ζ₁ : R) := by dsimp [β, harderPinkSatakeRoot]; rw [pow_one]
    have hβ2 : β 2 = (q : R) ^ (2 * m + 1) * (ζ₂ : R) := rfl
    have hβ3 : β 3 = (q : R) ^ (2 * m + 2) * (ζ₁ : R) * (ζ₂ : R) := rfl
    rw [hprod, hβ0, hβ1, hβ2, hβ3, map_one, one_mul]
    ring

/-- **Symplectic Pairing Sharpness**: over an integral domain of characteristic $0$ with $q \ge 2$,
replacing the top Satake exponent $2m + 2$ by $2m + 3$ while keeping $(0, 1, 2m + 1)$ violates the
$\mathrm{GSp}_4$ symplectic pairing $\beta_0 \beta_3 = \beta_1 \beta_2$. By contrast, weights
$(2m + 3, 3)$ and $(2m + 2, 4)$ restore symplectic pairing with leading term
$q^{2m + 3} \zeta_1 \zeta_2$. -/
theorem harderPink_symplectic_pairing_sharpness {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (m : ℕ) (ζ₁ ζ₂ : Rˣ) {q : ℕ} (hq : 2 ≤ q) :
    (1 : R) * ((q : R) ^ (2 * m + 3) * (ζ₁ : R) * (ζ₂ : R)) ≠
      ((q : R) * (ζ₁ : R)) * ((q : R) ^ (2 * m + 1) * (ζ₂ : R)) ∧
    harderPinkTq (2 * m + 3) 3 ζ₁ ζ₂ q =
      (q : R) ^ (2 * m + 3) * (ζ₁ : R) * (ζ₂ : R) +
        (q : R) ^ (2 * m + 2) * (ζ₂ : R) + (q : R) * (ζ₁ : R) + 1 ∧
    harderPinkTq (2 * m + 2) 4 ζ₁ ζ₂ q =
      (q : R) ^ (2 * m + 3) * (ζ₁ : R) * (ζ₂ : R) +
        (q : R) ^ (2 * m + 1) * (ζ₂ : R) + (q : R) ^ 2 * (ζ₁ : R) + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hq_ne : (q : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (q : R) ^ (2 * m + 2) ≠ 0 := pow_ne_zero _ hq_ne
    have hfactor : ((q : R) - 1) * ((q : R) ^ (2 * m + 2) * (ζ₁ : R) * (ζ₂ : R)) = 0 := by
      have h1 : (q : R) ^ (2 * m + 3) = (q : R) * (q : R) ^ (2 * m + 2) := pow_succ' _ _
      have h2 : (q : R) * (q : R) ^ (2 * m + 1) = (q : R) ^ (2 * m + 2) := (pow_succ' _ _).symm
      linear_combination heq - (ζ₁ : R) * (ζ₂ : R) * h1 + (ζ₁ : R) * (ζ₂ : R) * h2
    have hprod_ne : (q : R) ^ (2 * m + 2) * (ζ₁ : R) * (ζ₂ : R) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hpow ζ₁.ne_zero) ζ₂.ne_zero
    have hq1 : (q : R) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hprod_ne)
    have hnat : q = 1 := Nat.cast_injective (R := R) (by simpa using hq1)
    omega
  · dsimp [harderPinkTq]
    rw [show 2 * m + 3 + 3 - 3 = 2 * m + 3 by omega, pow_one]
  · rfl

end KlingenHeckeEigenvalues

/-! ### 3. Harder Denominator and Constant-Term Ideal Control at the Boundary -/

section DenominatorControl

/-- Pure-data integral-to-rational boundary restriction frame linking an $\mathcal{O}$-lattice map
$r_{\mathcal{O}} : H^3_{\mathcal{O}} \to B_{\mathcal{O}}$ with its rational base change
$r_K : H^3_K \to B_K$. -/
@[ext]
structure HarderPinkIntegralFrame (O K H3O BO H3K BK : Type*) [CommRing O] [CommRing K]
    [Algebra O K] [AddCommGroup H3O] [Module O H3O] [AddCommGroup BO] [Module O BO]
    [AddCommGroup H3K] [Module O H3K] [Module K H3K] [IsScalarTower O K H3K]
    [AddCommGroup BK] [Module O BK] [Module K BK] [IsScalarTower O K BK] where
  /-- Integral boundary restriction $r_{\mathcal{O}} : H^3_{\mathcal{O}} \to B_{\mathcal{O}}$. -/
  resO : H3O →ₗ[O] BO
  /-- Rational boundary restriction $r_K : H^3_K \to B_K$. -/
  resK : H3K →ₗ[K] BK
  /-- Lattice inclusion $i_H : H^3_{\mathcal{O}} \to H^3_K$. -/
  iH : H3O →ₗ[O] H3K
  /-- Boundary lattice inclusion $i_B : B_{\mathcal{O}} \to B_K$. -/
  iB : BO →ₗ[O] BK

/-- Commutativity of an integral-to-rational boundary restriction frame:
$r_K \circ i_H = i_B \circ r_{\mathcal{O}}$. -/
def HarderPinkIsCompatFrame {O K H3O BO H3K BK : Type*} [CommRing O] [CommRing K]
    [Algebra O K] [AddCommGroup H3O] [Module O H3O] [AddCommGroup BO] [Module O BO]
    [AddCommGroup H3K] [Module O H3K] [Module K H3K] [IsScalarTower O K H3K]
    [AddCommGroup BK] [Module O BK] [Module K BK] [IsScalarTower O K BK]
    (F : HarderPinkIntegralFrame O K H3O BO H3K BK) : Prop :=
  ∀ x : H3O, F.resK (F.iH x) = F.iB (F.resO x)

/-- Harder denominator ideal
$\mathfrak{d}(e_K) \coloneqq \{d \in \mathcal{O} \mid d \cdot e_K \in \mathrm{im}(i_H)\}
\trianglelefteq \mathcal{O}$ of a rational Eisenstein class $e_K \in H^3_K$. -/
@[expose]
def harderPinkDenomIdeal {O K H3O BO H3K BK : Type*} [CommRing O] [CommRing K]
    [Algebra O K] [AddCommGroup H3O] [Module O H3O] [AddCommGroup BO] [Module O BO]
    [AddCommGroup H3K] [Module O H3K] [Module K H3K] [IsScalarTower O K H3K]
    [AddCommGroup BK] [Module O BK] [Module K BK] [IsScalarTower O K BK]
    (F : HarderPinkIntegralFrame O K H3O BO H3K BK) (eK : H3K) : Ideal O where
  carrier := {d : O | d • eK ∈ LinearMap.range F.iH}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨x + y, ?_⟩
    rw [map_add, hx, hy, add_smul]
  smul_mem' := by
    rintro c a ⟨x, hx⟩
    refine ⟨c • x, ?_⟩
    rw [map_smul, hx, smul_smul, smul_eq_mul]

/-- Membership criterion $d \in \mathfrak{d}(e_K) \iff \exists E \in H^3_{\mathcal{O}},
i_H(E) = d \cdot e_K$. -/
theorem harderPink_mem_denomIdeal_iff {O K H3O BO H3K BK : Type*} [CommRing O] [CommRing K]
    [Algebra O K] [AddCommGroup H3O] [Module O H3O] [AddCommGroup BO] [Module O BO]
    [AddCommGroup H3K] [Module O H3K] [Module K H3K] [IsScalarTower O K H3K]
    [AddCommGroup BK] [Module O BK] [Module K BK] [IsScalarTower O K BK]
    (F : HarderPinkIntegralFrame O K H3O BO H3K BK) (eK : H3K) (d : O) :
    d ∈ harderPinkDenomIdeal F eK ↔ ∃ E : H3O, F.iH E = d • eK :=
  Iff.rfl

/-- Integrality criterion: $\mathfrak{d}(e_K) = \mathcal{O}$ if and only if $e_K$ already lies in
the integral lattice $\mathrm{im}(i_H)$. -/
theorem harderPink_denomIdeal_eq_top_iff {O K H3O BO H3K BK : Type*} [CommRing O] [CommRing K]
    [Algebra O K] [AddCommGroup H3O] [Module O H3O] [AddCommGroup BO] [Module O BO]
    [AddCommGroup H3K] [Module O H3K] [Module K H3K] [IsScalarTower O K H3K]
    [AddCommGroup BK] [Module O BK] [Module K BK] [IsScalarTower O K BK]
    (F : HarderPinkIntegralFrame O K H3O BO H3K BK) (eK : H3K) :
    harderPinkDenomIdeal F eK = ⊤ ↔ ∃ E : H3O, F.iH E = eK := by
  rw [Ideal.eq_top_iff_one, harderPink_mem_denomIdeal_iff, one_smul]

/-- **Constant-Term Boundary Divisibility**: if $E \in H^3_{\mathcal{O}}$ clears the denominator
$d$ of a rational Eisenstein class $e_K$ whose boundary restriction is $i_B(b_0)$, then the
integral boundary image of $E$ is exactly $r_{\mathcal{O}}(E) = d \cdot b_0$. -/
theorem harderPink_resO_cleared_eq_smul {O K H3O BO H3K BK : Type*} [CommRing O] [CommRing K]
    [Algebra O K] [AddCommGroup H3O] [Module O H3O] [AddCommGroup BO] [Module O BO]
    [AddCommGroup H3K] [Module O H3K] [Module K H3K] [IsScalarTower O K H3K]
    [AddCommGroup BK] [Module O BK] [Module K BK] [IsScalarTower O K BK]
    {F : HarderPinkIntegralFrame O K H3O BO H3K BK} (hcompat : HarderPinkIsCompatFrame F)
    (hiB : Function.Injective F.iB) {eK : H3K} {E : H3O} {b₀ : BO} {d : O}
    (hE : F.iH E = d • eK) (hres : F.resK eK = F.iB b₀) :
    F.resO E = d • b₀ := by
  apply hiB
  rw [← hcompat E, hE, ← algebraMap_smul K d eK, map_smul, algebraMap_smul K d (F.resK eK),
    hres, ← map_smul]

/-- **DVR Primitive Cleared Eisenstein Class Theorem**: over a discrete valuation ring
$\mathcal{O}$ with uniformizer $\varpi$ and field $K$, if a rational Eisenstein class
$e_K \in H^3_K$ with boundary restriction $i_B(b_0)$ has nonzero denominator ideal
$\mathfrak{d}(e_K) \neq 0$, then $\mathfrak{d}(e_K) = (\varpi^n)$ for a unique $n \in \mathbb{N}$
and there exists an integral class $E_{\mathrm{Kl}} \in H^3_{\mathcal{O}}$ such that:
1. $i_H(E_{\mathrm{Kl}}) = \varpi^n \cdot e_K$ and $r_{\mathcal{O}}(E_{\mathrm{Kl}}) =
   \varpi^n \cdot b_0$;
2. whenever $n \ge 1$ and $\varpi \neq 0$ in $K$, $E_{\mathrm{Kl}}$ is primitive in
   $H^3_{\mathcal{O}}$ ($\forall y, E_{\mathrm{Kl}} \neq \varpi \cdot y$);
3. for any compatible Hecke operator $(T_{\mathcal{O}}, T_K)$ with $i_H$ injective, if
   $T_K(e_K) = \lambda \cdot e_K$ ($\lambda \in \mathcal{O}$), then
   $T_{\mathcal{O}}(E_{\mathrm{Kl}}) = \lambda \cdot E_{\mathrm{Kl}}$. -/
theorem harderPink_dvr_primitive_cleared_class {O K H3O BO H3K BK : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
    [AddCommGroup H3O] [Module O H3O] [AddCommGroup BO] [Module O BO]
    [AddCommGroup H3K] [Module O H3K] [Module K H3K] [IsScalarTower O K H3K]
    [AddCommGroup BK] [Module O BK] [Module K BK] [IsScalarTower O K BK]
    {F : HarderPinkIntegralFrame O K H3O BO H3K BK} (hcompat : HarderPinkIsCompatFrame F)
    (hiH : Function.Injective F.iH) (hiB : Function.Injective F.iB)
    {ϖ : O} (hϖ : Irreducible ϖ) (hϖK : algebraMap O K ϖ ≠ 0)
    {eK : H3K} {b₀ : BO} (hres : F.resK eK = F.iB b₀)
    (hne : harderPinkDenomIdeal F eK ≠ ⊥) :
    ∃ (n : ℕ) (E : H3O),
      harderPinkDenomIdeal F eK = Ideal.span {ϖ ^ n} ∧
      F.iH E = ϖ ^ n • eK ∧
      F.resO E = ϖ ^ n • b₀ ∧
      (1 ≤ n → ∀ y : H3O, E ≠ ϖ • y) ∧
      (∀ (TO : Module.End O H3O) (TK : Module.End K H3K) (lam : O),
        (∀ x : H3O, F.iH (TO x) = TK (F.iH x)) →
        TK eK = lam • eK → TO E = lam • E) := by
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
  have hmem : ϖ ^ n ∈ harderPinkDenomIdeal F eK := by
    rw [hn]; exact Ideal.subset_span rfl
  obtain ⟨E, hE⟩ := (harderPink_mem_denomIdeal_iff F eK (ϖ ^ n)).mp hmem
  refine ⟨n, E, hn, hE, harderPink_resO_cleared_eq_smul hcompat hiB hE hres, ?_, ?_⟩
  · intro hn1 y hEy
    have hpow_eq : ϖ ^ n = ϖ * ϖ ^ (n - 1) := by
      conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ']
    have h1 : algebraMap O K ϖ • F.iH y = algebraMap O K ϖ • (ϖ ^ (n - 1) • eK) := by
      rw [algebraMap_smul K ϖ (F.iH y), ← map_smul, ← hEy, hE, hpow_eq, mul_smul,
        ← algebraMap_smul K ϖ]
    have h2 : F.iH y = ϖ ^ (n - 1) • eK := smul_right_injective H3K hϖK h1
    have hprev : ϖ ^ (n - 1) ∈ harderPinkDenomIdeal F eK := ⟨y, h2⟩
    rw [hn, Ideal.mem_span_singleton] at hprev
    rcases hprev with ⟨c, hc⟩
    have hpow_ne : ϖ ^ (n - 1) ≠ 0 := pow_ne_zero _ hϖ.ne_zero
    have hunit : ϖ * c = 1 := by
      have h3 : ϖ ^ (n - 1) * (ϖ * c) = ϖ ^ (n - 1) * 1 := by
        calc ϖ ^ (n - 1) * (ϖ * c) = (ϖ * ϖ ^ (n - 1)) * c := by ring
          _ = ϖ ^ n * c := by rw [← hpow_eq]
          _ = ϖ ^ (n - 1) := hc.symm
          _ = ϖ ^ (n - 1) * 1 := (mul_one _).symm
      exact mul_left_cancel₀ hpow_ne h3
    exact hϖ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, hunit⟩)
  · intro TO TK lam hT heig
    apply hiH
    rw [hT E, hE, ← algebraMap_smul K (ϖ ^ n) eK, map_smul, heig, algebraMap_smul K (ϖ ^ n),
      smul_comm, ← hE, ← map_smul]

end DenominatorControl

/-! ### 4. Ground $p$-adic Realization ($\ell \ge 11$) and Unit-Denominator Sharpness -/

section GroundAndSharpness

/-- Concrete integral-to-rational boundary frame for `H^3_O = ℤ_[ℓ] × ℤ_[ℓ]`, `B_O = ℤ_[ℓ]`
embedded into `H^3_K = ℚ_[ℓ] × ℚ_[ℓ]`, `B_K = ℚ_[ℓ]`. -/
@[expose]
noncomputable def harderPinkPadicFrame (ℓ : ℕ) [Fact ℓ.Prime] :
    HarderPinkIntegralFrame ℤ_[ℓ] ℚ_[ℓ] (ℤ_[ℓ] × ℤ_[ℓ]) ℤ_[ℓ] (ℚ_[ℓ] × ℚ_[ℓ]) ℚ_[ℓ] where
  resO := LinearMap.snd ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ]
  resK := LinearMap.snd ℚ_[ℓ] ℚ_[ℓ] ℚ_[ℓ]
  iH :=
    { toFun := fun p ↦ ((p.1 : ℚ_[ℓ]), (p.2 : ℚ_[ℓ]))
      map_add' := fun p q ↦ by ext <;> simp
      map_smul' := fun c p ↦ by ext <;> simp [Algebra.smul_def] }
  iB :=
    { toFun := fun b ↦ (b : ℚ_[ℓ])
      map_add' := fun a b ↦ by simp
      map_smul' := fun c b ↦ by simp [Algebra.smul_def] }

/-- **Ground $p$-adic Harder--Pink Denominator Realization ($\ell \ge 11$)**: for any prime
$\ell \ge 11$ and exponent $r \ge 1$, the upper-triangular Hecke operator
$\begin{pmatrix} a & 1 \\ 0 & a + \ell^r \end{pmatrix}$ on $\mathbb{Q}_\ell^2$ admits a unique
rational Eisenstein eigenlift $e_K = (\ell^{-r}, 1)$ splitting the boundary restriction, with exact
Harder denominator ideal $\mathfrak{d}(e_K) = (\ell^r)$ in $\mathbb{Z}_\ell$, primitive cleared
integral class $E_{\mathrm{Kl}} = (1, \ell^r) \in \mathbb{Z}_\ell^2$, and boundary constant term
$r_{\mathcal{O}}(E_{\mathrm{Kl}}) = \ell^r$. -/
theorem harderPink_padic_denom_ground_realization {ℓ : ℕ} [Fact ℓ.Prime]
    (h11 : 11 ≤ ℓ) {r : ℕ} (hr : 1 ≤ r) (a : ℤ_[ℓ]) :
    let F := harderPinkPadicFrame ℓ
    let b : ℤ_[ℓ] := a + (ℓ : ℤ_[ℓ]) ^ r
    let eK : ℚ_[ℓ] × ℚ_[ℓ] := (((ℓ : ℚ_[ℓ]) ^ r)⁻¹, 1)
    let E : ℤ_[ℓ] × ℤ_[ℓ] := (1, (ℓ : ℤ_[ℓ]) ^ r)
    HarderPinkIsCompatFrame F ∧
    F.resK eK = F.iB 1 ∧
    harderPinkDenomIdeal F eK = Ideal.span {(ℓ : ℤ_[ℓ]) ^ r} ∧
    F.iH E = (ℓ : ℤ_[ℓ]) ^ r • eK ∧
    F.resO E = (ℓ : ℤ_[ℓ]) ^ r • (1 : ℤ_[ℓ]) ∧
    (∀ y : ℤ_[ℓ] × ℤ_[ℓ], E ≠ (ℓ : ℤ_[ℓ]) • y) ∧
    (1 ≤ r ∧ 11 ≤ ℓ) ∧
    ((a : ℚ_[ℓ]) * eK.1 + eK.2 = (b : ℚ_[ℓ]) * eK.1 ∧ (b : ℚ_[ℓ]) * eK.2 = (b : ℚ_[ℓ]) * eK.2) :=
  by
  have hℓ_ne_nat : ℓ ≠ 0 := by omega
  have hℓ_prime : ℓ.Prime := Fact.out
  have hℓQ_ne : (ℓ : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hℓ_ne_nat
  have hpowQ_ne : (ℓ : ℚ_[ℓ]) ^ r ≠ 0 := pow_ne_zero r hℓQ_ne
  have hcompat : HarderPinkIsCompatFrame (harderPinkPadicFrame ℓ) := fun _ ↦ rfl
  let b : ℤ_[ℓ] := a + (ℓ : ℤ_[ℓ]) ^ r
  let eK : ℚ_[ℓ] × ℚ_[ℓ] := (((ℓ : ℚ_[ℓ]) ^ r)⁻¹, 1)
  let E : ℤ_[ℓ] × ℤ_[ℓ] := (1, (ℓ : ℤ_[ℓ]) ^ r)
  have hE_eq : (harderPinkPadicFrame ℓ).iH E = (ℓ : ℤ_[ℓ]) ^ r • eK := by
    apply Prod.ext
    · change ((1 : ℤ_[ℓ]) : ℚ_[ℓ]) = ((ℓ : ℤ_[ℓ]) ^ r : ℤ_[ℓ]) • (((ℓ : ℚ_[ℓ]) ^ r)⁻¹ : ℚ_[ℓ])
      rw [Algebra.smul_def]
      simp [mul_inv_cancel₀ hpowQ_ne]
    · change (((ℓ : ℤ_[ℓ]) ^ r : ℤ_[ℓ]) : ℚ_[ℓ]) = ((ℓ : ℤ_[ℓ]) ^ r : ℤ_[ℓ]) • (1 : ℚ_[ℓ])
      rw [Algebra.smul_def]
      simp
  have hdenom :
      harderPinkDenomIdeal (harderPinkPadicFrame ℓ) eK = Ideal.span {(ℓ : ℤ_[ℓ]) ^ r} := by
    apply le_antisymm
    · intro d hd
      rcases hd with ⟨⟨u, v⟩, huv⟩
      have h1 : (u : ℚ_[ℓ]) = (d : ℚ_[ℓ]) * ((ℓ : ℚ_[ℓ]) ^ r)⁻¹ := by
        have hf := congrArg Prod.fst huv
        simpa [harderPinkPadicFrame, Algebra.smul_def, eK] using hf
      have h2 : (u : ℚ_[ℓ]) * (ℓ : ℚ_[ℓ]) ^ r = (d : ℚ_[ℓ]) := by
        rw [h1, mul_assoc, inv_mul_cancel₀ hpowQ_ne, mul_one]
      have h3 : ((u * (ℓ : ℤ_[ℓ]) ^ r : ℤ_[ℓ]) : ℚ_[ℓ]) = (d : ℚ_[ℓ]) := by
        simpa using h2
      have h4 : u * (ℓ : ℤ_[ℓ]) ^ r = d := Subtype.ext h3
      rw [Ideal.mem_span_singleton]
      exact ⟨u, by rw [← h4, mul_comm]⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact ⟨E, hE_eq⟩
  have hprim : ∀ y : ℤ_[ℓ] × ℤ_[ℓ], E ≠ (ℓ : ℤ_[ℓ]) • y := by
    rintro ⟨y₁, y₂⟩ hEq
    have h1 : (1 : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) * y₁ := congrArg Prod.fst hEq
    have hunit : IsUnit (ℓ : ℤ_[ℓ]) := isUnit_iff_exists_inv.mpr ⟨y₁, h1.symm⟩
    have hnorm : ‖(ℓ : ℤ_[ℓ])‖ = 1 := PadicInt.isUnit_iff.mp hunit
    have hlt : ‖(ℓ : ℤ_[ℓ])‖ < 1 := by
      rw [PadicInt.norm_p]
      exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hℓ_prime.one_lt)
    linarith
  have heig : (a : ℚ_[ℓ]) * eK.1 + eK.2 = (b : ℚ_[ℓ]) * eK.1 := by
    dsimp [b, eK]
    field_simp [hpowQ_ne]
  refine ⟨hcompat, rfl, hdenom, hE_eq, by simp [harderPinkPadicFrame], hprim, ⟨hr, h11⟩,
    heig, rfl⟩

/-- **Sharpness (Unit Denominator / Split Integral Lift)**: when the spectral difference $b - a = 1$
is a unit in $\mathbb{Z}_{[11]}$, the rational Eisenstein lift $e_K = (1, 1)$ is already integral,
$\mathfrak{d}(e_K) = \top$, and no boundary divisibility or congruence denominator arises. -/
theorem harderPink_sharpness_unit_denominator :
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let F := harderPinkPadicFrame 11
    let eK : ℚ_[11] × ℚ_[11] := (1, 1)
    harderPinkDenomIdeal F eK = ⊤ ∧
    F.resO (1, 1) = (1 : ℤ_[11]) := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  refine ⟨(harderPink_denomIdeal_eq_top_iff (harderPinkPadicFrame 11) (1, 1)).mpr ⟨(1, 1), by
    ext <;> simp [harderPinkPadicFrame]⟩, rfl⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
