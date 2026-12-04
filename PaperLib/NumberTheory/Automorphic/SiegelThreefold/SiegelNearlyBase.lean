/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Nat.Prime.Defs
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelIgusaRing
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelMaassBase
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelMaassShimura
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nearly Holomorphic Siegel Spaces and Fraction-Free Sturm--Shimura Mode Polynomials

Constructs the foundational spaces and algebraic polynomial calculus for nearly holomorphic
Siegel modular forms of degree $2$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Formal and analytic nearly holomorphic spaces $N_k^r(\Gamma_2(N))$**: defines the formal
   depth-$\le r$ filtration `nearlyHolDepthSubmodule` inside `MaassShimPoly R` and the analytic
   vector space `nearlyHolAnalyticSpace Γ k r` (specializing to principal congruence subgroups
   $\Gamma_2(N)$ via `nearlyHolGamma2Space N k r`), proving depth-$0$ holomorphicity,
   depth-additivity under multiplication, Maass--Shimura depth-raising bounds, and the level
   inclusion $N_k^r(\Gamma_0^{(2)}(N)) \le N_k^r(\Gamma_2(N))$.
2. **Fraction-free Sturm--Shimura raising operators and mode polynomials**: defines the
   discriminant quadratic $Q_4(n, r, m) = 4nm - r^2$, the raising operators $M_0, M_1, M_2$ and
   their iterates `nearlyHolLiftIter`, the fraction-free mode polynomials `nearlyHolSturmPoly R`,
   and the Sturm denominator `nearlyHolSturmDenom R` over arbitrary commutative rings $R$; proves
   commutativity, $Q_4$-equivariance, the exact genus-$2$ Laplacian identity, $X$-commutators,
   the three exact genus-$2$ integration-by-parts polynomial identities
   (`nearlyHol_sturmPoly_ibp0`/`1`/`2`), base-change functoriality, and prime-avoidance
   non-divisibility for odd primes $\ell \ne 2$.

## References

* G. Shimura, *On a class of nearly holomorphic automorphic forms*, Ann. of Math. (2) **123**
  (1986), 347--406.
* G. Shimura, *Arithmeticity in the Theory of Automorphic Forms*, Mathematical Surveys and
  Monographs **82**, American Mathematical Society, Providence, RI, 2000, Chapters III--V.
* J. Sturm, *Projections of $C^\infty$ automorphic forms*, Bull. Amer. Math. Soc. (N.S.) **2**
  (1980), 435--439.
-/

public section

noncomputable section

open Complex Finset Matrix MvPolynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonBase
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelPeterssonSpace
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

private lemma nearlyHol_fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2)
    (i : Fin 3) : P i := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-! ### 1. Nearly Holomorphic Siegel Modular Forms $N_k^r(\Gamma_2(N))$ -/

section NearlyHolomorphicSpaces

private lemma nearlyHol_eq_C_of_totalDegree_le_zero {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 3) R} (hdeg : P.totalDegree ≤ 0) :
    P = MvPolynomial.C (P.coeff 0) := by
  refine MvPolynomial.ext _ _ fun d ↦ ?_
  rw [MvPolynomial.coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · have hne : (0 : Fin 3 →₀ ℕ) ≠ d := Ne.symm hd
    simp only [hne, ↓reduceIte]
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
    have hpos : 0 < d.sum (fun _ e ↦ e) :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    exact MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hdeg hpos)

/-- Formal nearly holomorphic depth-$\le r$ submodule inside `MaassShimPoly R`, consisting of
polynomials of total degree $\le r$ in the entries $u_0, u_1, u_2$ of $U = (4\pi \mathrm{Im}\,
Z)^{-1}$. -/
@[expose]
def nearlyHolDepthSubmodule (R : Type*) [CommRing R] (r : ℕ) : Submodule R (MaassShimPoly R) where
  carrier := {F | maassShimDepth F ≤ r}
  add_mem' {F G} hF hG := le_trans (MvPolynomial.totalDegree_add F G) (max_le hF hG)
  zero_mem' := by simp [maassShim_depth_zero]
  smul_mem' c {F} hF := le_trans (MvPolynomial.totalDegree_smul_le c F) hF

/-- Membership characterization for `nearlyHolDepthSubmodule`. -/
@[simp]
theorem nearlyHol_mem_depthSubmodule_iff {R : Type*} [CommRing R] {r : ℕ} {F : MaassShimPoly R} :
    F ∈ nearlyHolDepthSubmodule R r ↔ maassShimDepth F ≤ r := Iff.rfl

/-- Depth filtration monotonicity: $r_1 \le r_2 \implies N^{r_1} \le N^{r_2}$. -/
theorem nearlyHol_depthSubmodule_mono {R : Type*} [CommRing R] {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    nearlyHolDepthSubmodule R r₁ ≤ nearlyHolDepthSubmodule R r₂ :=
  fun _ hF ↦ le_trans hF h

/-- Depth-$0$ formal nearly holomorphic expansions are precisely the holomorphic expansions
$\mathrm{range}(\mathrm{maassShimHolEmbed})$. -/
theorem nearlyHol_depthSubmodule_zero_eq_range_holEmbed {R : Type*} [CommRing R] :
    nearlyHolDepthSubmodule R 0 = (maassShimHolEmbed R).toLinearMap.range := by
  ext F
  simp only [nearlyHol_mem_depthSubmodule_iff, LinearMap.mem_range, AlgHom.toLinearMap_apply]
  refine ⟨fun h0 ↦ ⟨F.coeff 0, ?_⟩, ?_⟩
  · rw [maassShim_holEmbed_apply]; exact (nearlyHol_eq_C_of_totalDegree_le_zero h0).symm
  · rintro ⟨f, rfl⟩; exact le_of_eq (maassShim_depth_holEmbed f)

/-- Multiplication of formal nearly holomorphic expansions adds depths:
$N^{r_1} \cdot N^{r_2} \subseteq N^{r_1 + r_2}$. -/
theorem nearlyHol_depthSubmodule_mul {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    {F G : MaassShimPoly R} (hF : F ∈ nearlyHolDepthSubmodule R r₁)
    (hG : G ∈ nearlyHolDepthSubmodule R r₂) :
    F * G ∈ nearlyHolDepthSubmodule R (r₁ + r₂) :=
  le_trans (MvPolynomial.totalDegree_mul F G) (Nat.add_le_add hF hG)

/-- Scalar Maass--Shimura operator $\delta_k$ maps depth $\le r$ into depth $\le r + 2$. -/
theorem nearlyHol_delta_mapsTo_depthSubmodule {K : Type*} [CommRing K] [Invertible (2 : K)]
    (k : K) (r : ℕ) {F : MaassShimPoly K} (hF : F ∈ nearlyHolDepthSubmodule K r) :
    maassShimDelta K k F ∈ nearlyHolDepthSubmodule K (r + 2) :=
  le_trans (maassShim_depth_delta_le k F) (Nat.add_le_add_right hF 2)

/-- Iterated Maass--Shimura operator $\delta_k^{(j)}$ maps depth $\le r$ into depth $\le r + 2j$. -/
theorem nearlyHol_deltaIter_mapsTo_depthSubmodule {K : Type*} [CommRing K] [Invertible (2 : K)]
    (k : K) (r j : ℕ) {F : MaassShimPoly K} (hF : F ∈ nearlyHolDepthSubmodule K r) :
    maassShimDeltaIter K k j F ∈ nearlyHolDepthSubmodule K (r + 2 * j) :=
  le_trans (maassShim_depth_deltaIter_le k j F) (Nat.add_le_add_right hF (2 * j))

/-- Principal congruence subgroup $\Gamma_2(N)$ embedded in $\mathrm{GSp}_4^+(\mathbb{R})$. -/
@[expose]
def nearlyHolPrincipalCongruenceGSp4 (N : ℕ) : Subgroup (GSp4Pos ℝ) :=
  (igusaRingPrincipalCongruence N).map (sp4IntToGSp4Pos ℝ)

/-- Every matrix in $\Gamma_2(N) \le \mathrm{GSp}_4^+(\mathbb{R})$ has similitude $1$. -/
theorem nearlyHol_similitude_eq_one_of_mem_principalCongruence (N : ℕ) {γ : GSp4Pos ℝ}
    (hγ : γ ∈ nearlyHolPrincipalCongruenceGSp4 N) :
    gspSimilitude γ.1 = 1 := by
  obtain ⟨g, _, rfl⟩ := hγ
  exact gamma0SiegelSubgroup_similitude_one 1 ⟨g, fun _ _ ↦ one_dvd _, rfl⟩

/-- Analytic evaluation of a polynomial $P \in (\mathbb{H}_2 \to \mathbb{C})[u_0, u_1, u_2]$ at
$U(Z) = (4\pi \mathrm{Im}\, Z)^{-1}$. -/
@[expose]
def nearlyHolEvalPoly (P : MvPolynomial (Fin 3) (SiegelUpperHalf → ℂ)) (Z : SiegelUpperHalf) : ℂ :=
  MvPolynomial.aeval (vecOfSym2 (maassShimInvFourPiIm Z))
    (MvPolynomial.map (Pi.evalRingHom (fun _ : SiegelUpperHalf ↦ ℂ) Z) P)

/-- Pointwise evaluation of a holomorphic constant polynomial recovers its value. -/
@[simp]
theorem nearlyHol_evalPoly_C (f : SiegelUpperHalf → ℂ) (Z : SiegelUpperHalf) :
    nearlyHolEvalPoly (MvPolynomial.C f) Z = f Z := by
  simp [nearlyHolEvalPoly]

/-- Analytic nearly holomorphic Siegel modular form predicate $F \in N_k^r(\Gamma)$: $F$ is
represented by a polynomial of total degree $\le r$ in the entries of $U(Z) = (4\pi \mathrm{Im}\,
Z)^{-1}$ whose coefficients are holomorphic on $\mathbb{H}_2$, and $F$ transforms with scalar
weight $k$ under $\Gamma$. -/
@[expose]
def NearlyHolIsForm (Γ : Subgroup (GSp4Pos ℝ)) (k r : ℕ) (F : SiegelUpperHalf → ℂ) : Prop :=
  (∃ P : MvPolynomial (Fin 3) (SiegelUpperHalf → ℂ),
      P.totalDegree ≤ r ∧
      (∀ d : Fin 3 →₀ ℕ,
        DifferentiableOn ℂ (maassShimScalarExt (P.coeff d)) siegelDomain) ∧
      (∀ Z : SiegelUpperHalf, F Z = nearlyHolEvalPoly P Z)) ∧
    (∀ γ ∈ Γ, siegelSlashScalar k F γ = F)

private lemma nearlyHol_siegelSlashScalar_linear (k : ℕ) (γ : GSp4Pos ℝ) :
    siegelSlashScalar k 0 γ = 0 ∧
      (∀ F G, siegelSlashScalar k (F + G) γ =
        siegelSlashScalar k F γ + siegelSlashScalar k G γ) ∧
      (∀ (c : ℂ) F, siegelSlashScalar k (c • F) γ = c • siegelSlashScalar k F γ) := by
  refine ⟨funext fun Z ↦ ?_, fun F G ↦ funext fun Z ↦ ?_, fun c F ↦ funext fun Z ↦ ?_⟩
  · change (((gspSimilitude γ.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
      (petAutoFactor γ Z).det⁻¹ ^ k * 0 = 0; ring
  · change (((gspSimilitude γ.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
        (petAutoFactor γ Z).det⁻¹ ^ k * (F (γ • Z) + G (γ • Z)) =
      (((gspSimilitude γ.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
        (petAutoFactor γ Z).det⁻¹ ^ k * F (γ • Z) +
      (((gspSimilitude γ.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
        (petAutoFactor γ Z).det⁻¹ ^ k * G (γ • Z); ring
  · change (((gspSimilitude γ.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
        (petAutoFactor γ Z).det⁻¹ ^ k * (c * F (γ • Z)) =
      c * ((((gspSimilitude γ.1 : ℝ) ^ (2 * (k : ℤ) - 3) : ℝ) : ℂ) *
        (petAutoFactor γ Z).det⁻¹ ^ k * F (γ • Z)); ring

private lemma nearlyHol_scalarExt_linear :
    maassShimScalarExt 0 = 0 ∧
      (∀ f g, maassShimScalarExt (f + g) = maassShimScalarExt f + maassShimScalarExt g) ∧
      (∀ (c : ℂ) f, maassShimScalarExt (c • f) = c • maassShimScalarExt f) := by
  refine ⟨funext fun z ↦ ?_, fun f g ↦ funext fun z ↦ ?_, fun c f ↦ funext fun z ↦ ?_⟩ <;>
    by_cases hz : z ∈ siegelDomain <;>
    simp [maassShim_scalarExt_of_mem, maassShim_scalarExt_of_not_mem, hz]

/-- Complex vector space $N_k^r(\Gamma)$ of analytic nearly holomorphic Siegel modular forms of
degree $2$, weight $k$, depth $\le r$, and level $\Gamma$. -/
@[expose]
def nearlyHolAnalyticSpace (Γ : Subgroup (GSp4Pos ℝ)) (k r : ℕ) :
    Submodule ℂ (SiegelUpperHalf → ℂ) where
  carrier := {F | NearlyHolIsForm Γ k r F}
  zero_mem' := by
    refine ⟨⟨0, by simp, fun d ↦ ?_, fun Z ↦ by simp [nearlyHolEvalPoly]⟩,
      fun γ _ ↦ (nearlyHol_siegelSlashScalar_linear k γ).1⟩
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, nearlyHol_scalarExt_linear.1]
    exact differentiableOn_const 0
  add_mem' {F G} hF hG := by
    obtain ⟨⟨P, hPdeg, hPhol, hPeq⟩, hFmod⟩ := hF
    obtain ⟨⟨Q, hQdeg, hQhol, hQeq⟩, hGmod⟩ := hG
    refine ⟨⟨P + Q, le_trans (MvPolynomial.totalDegree_add P Q) (max_le hPdeg hQdeg),
      fun d ↦ ?_, fun Z ↦ ?_⟩, fun γ hγ ↦ by
        rw [(nearlyHol_siegelSlashScalar_linear k γ).2.1, hFmod γ hγ, hGmod γ hγ]⟩
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, nearlyHol_scalarExt_linear.2.1]
      exact (hPhol d).add (hQhol d)
    · simp only [Pi.add_apply, hPeq Z, hQeq Z, nearlyHolEvalPoly, map_add]
  smul_mem' c {F} hF := by
    obtain ⟨⟨P, hPdeg, hPhol, hPeq⟩, hFmod⟩ := hF
    let cF : SiegelUpperHalf → ℂ := fun _ ↦ c
    refine ⟨⟨MvPolynomial.C cF * P, ?_, fun d ↦ ?_, fun Z ↦ ?_⟩,
      fun γ hγ ↦ by rw [(nearlyHol_siegelSlashScalar_linear k γ).2.2, hFmod γ hγ]⟩
    · have hm := MvPolynomial.totalDegree_mul (MvPolynomial.C cF) P
      rw [MvPolynomial.totalDegree_C, zero_add] at hm; exact le_trans hm hPdeg
    · rw [MvPolynomial.coeff_C_mul]
      have hsm : cF * P.coeff d = c • P.coeff d := rfl
      rw [hsm, nearlyHol_scalarExt_linear.2.2]
      exact (hPhol d).const_smul c
    · simp only [Pi.smul_apply, smul_eq_mul, hPeq Z, nearlyHolEvalPoly, map_mul,
        MvPolynomial.map_C, aeval_C, Pi.evalRingHom_apply, cF, Algebra.algebraMap_self,
        RingHom.id_apply]

/-- Principal-congruence analytic nearly holomorphic space $N_k^r(\Gamma_2(N))$. -/
abbrev nearlyHolGamma2Space (N k r : ℕ) : Submodule ℂ (SiegelUpperHalf → ℂ) :=
  nearlyHolAnalyticSpace (nearlyHolPrincipalCongruenceGSp4 N) k r

/-- Monotonicity of $N_k^r(\Gamma)$ in the depth $r$. -/
theorem nearlyHol_analyticSpace_mono (Γ : Subgroup (GSp4Pos ℝ)) (k : ℕ) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) :
    nearlyHolAnalyticSpace Γ k r₁ ≤ nearlyHolAnalyticSpace Γ k r₂ :=
  fun _ ⟨⟨P, hdeg, hhol, heq⟩, hmod⟩ ↦ ⟨⟨P, le_trans hdeg h, hhol, heq⟩, hmod⟩

/-- Depth-$0$ analytic nearly holomorphic forms $F \in N_k^0(\Gamma)$ are genuinely holomorphic on
`siegelDomain`. -/
theorem nearlyHol_analyticSpace_zero_holomorphic (Γ : Subgroup (GSp4Pos ℝ)) (k : ℕ)
    {F : SiegelUpperHalf → ℂ} (hF : F ∈ nearlyHolAnalyticSpace Γ k 0) :
    DifferentiableOn ℂ (maassShimScalarExt F) siegelDomain := by
  obtain ⟨⟨P, hdeg, hhol, heq⟩, _⟩ := hF
  have hFeq : F = P.coeff 0 := funext fun Z ↦ by
    conv_lhs => rw [heq Z, nearlyHol_eq_C_of_totalDegree_le_zero hdeg, nearlyHol_evalPoly_C]
  rw [hFeq]; exact hhol 0

/-- Inclusion $N_k^r(\Gamma_0^{(2)}(N)) \le N_k^r(\Gamma_2(N))$ induced by
$\Gamma_2(N) \le \Gamma_0^{(2)}(N)$. -/
theorem nearlyHol_gamma0_le_gamma2 (N k r : ℕ) :
    nearlyHolAnalyticSpace (gamma0SiegelSubgroup N) k r ≤ nearlyHolGamma2Space N k r := by
  rintro F ⟨hpoly, hmod⟩
  refine ⟨hpoly, fun γ hγ ↦ hmod γ ?_⟩
  obtain ⟨g, hg, rfl⟩ := hγ
  exact Subgroup.mem_map_of_mem _ (igusaRing_principalCongruence_le_siegelGamma0 N hg)

/-- Legacy alias for `nearlyHol_gamma0_le_gamma2`. -/
theorem nearlyHol_gamma2_le_gamma0 (N k r : ℕ) :
    nearlyHolAnalyticSpace (gamma0SiegelSubgroup N) k r ≤ nearlyHolGamma2Space N k r :=
  nearlyHol_gamma0_le_gamma2 N k r

end NearlyHolomorphicSpaces

/-! ### 2. Fraction-Free Sturm--Shimura Mode Polynomials and Denominators -/

section SturmModePolynomials

/-- Three-variable polynomial ring $R[n, r, m]$ representing polynomial multipliers in Fourier
indices $T = (n, r, m) \in \Lambda_2^+$. -/
abbrev NearlyHolModePoly (R : Type*) [CommRing R] : Type _ :=
  MvPolynomial (Fin 3) R

/-- Fraction-free discriminant quadratic $Q_4(n, r, m) = 4nm - r^2 \in R[n, r, m]$. -/
@[expose]
def nearlyHolModeQuad4 (R : Type*) [CommRing R] : NearlyHolModePoly R :=
  4 * MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

private lemma nearlyHol_pderiv_comm {R : Type*} [CommRing R] (i j : Fin 3)
    (P : NearlyHolModePoly R) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j P) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X P₁ k h₁ =>
    simp only [MvPolynomial.pderiv_mul, map_add, h₁]
    have hX : ∀ a b : Fin 3,
        MvPolynomial.pderiv a (MvPolynomial.pderiv b (MvPolynomial.X k : NearlyHolModePoly R)) =
          0 := fun a b ↦ by
      by_cases hbk : k = b
      · subst hbk; rw [MvPolynomial.pderiv_X_self]; exact (MvPolynomial.pderiv a).map_one_eq_zero
      · rw [MvPolynomial.pderiv_X_of_ne hbk, map_zero]
    rw [hX i j, hX j i]; ring

private lemma nearlyHol_pderiv_two {R : Type*} [CommRing R] (j : Fin 3) :
    MvPolynomial.pderiv j (2 : NearlyHolModePoly R) = 0 := by
  rw [← map_ofNat (MvPolynomial.C (R := R) (σ := Fin 3)) 2]; exact MvPolynomial.pderiv_C

private lemma nearlyHol_pderiv_four {R : Type*} [CommRing R] (j : Fin 3) :
    MvPolynomial.pderiv j (4 : NearlyHolModePoly R) = 0 := by
  rw [← map_ofNat (MvPolynomial.C (R := R) (σ := Fin 3)) 4]; exact MvPolynomial.pderiv_C

private lemma nearlyHol_pderiv_algMap {R : Type*} [CommRing R] (j : Fin 3) (c : R) :
    MvPolynomial.pderiv j (algebraMap R (NearlyHolModePoly R) c) = 0 :=
  (MvPolynomial.pderiv j).map_algebraMap c

private lemma nearlyHol_pderiv_modeQuad4 {R : Type*} [CommRing R] :
    MvPolynomial.pderiv 0 (nearlyHolModeQuad4 R) = 4 * MvPolynomial.X 2 ∧
      MvPolynomial.pderiv 1 (nearlyHolModeQuad4 R) = -(2 * MvPolynomial.X 1) ∧
      MvPolynomial.pderiv 2 (nearlyHolModeQuad4 R) = 4 * MvPolynomial.X 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (simp only [nearlyHolModeQuad4, map_sub, MvPolynomial.pderiv_mul, nearlyHol_pderiv_four,
      pow_two, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]; ring)

/-- Fraction-free Sturm raising operator $M_i(\mu)$ on $R[n, r, m]$ over any commutative ring $R$,
encoding $Q_4^{\mu/2 + 1} D_i(P Q_4^{-\mu/2})$ (equivalently $4 (\det T)^{\mu/2 + 1}
D_i(P (\det T)^{-\mu/2})$ with $\det T = Q_4 / 4$) where $(D_0, D_1, D_2) = (-\partial_m,
\partial_r, -\partial_n)$. -/
@[expose]
def nearlyHolLiftOp {R : Type*} [CommRing R] (i : Fin 3) (μ : R) :
    NearlyHolModePoly R →ₗ[R] NearlyHolModePoly R :=
  match i with
  | 0 =>
    { toFun := fun P ↦ nearlyHolModeQuad4 R * (-(MvPolynomial.pderiv 2 P)) +
        (2 * μ) • (MvPolynomial.X 0 * P)
      map_add' := fun _ _ ↦ by simp only [map_add, neg_add, mul_add, smul_add]; abel
      map_smul' := fun c _ ↦ by
        simp only [Derivation.map_smul, ← smul_neg, mul_smul_comm, smul_add, RingHom.id_apply,
          smul_comm (2 * μ) c] }
  | 1 =>
    { toFun := fun P ↦ nearlyHolModeQuad4 R * MvPolynomial.pderiv 1 P + μ • (MvPolynomial.X 1 * P)
      map_add' := fun _ _ ↦ by simp only [map_add, mul_add, smul_add]; abel
      map_smul' := fun c _ ↦ by
        simp only [Derivation.map_smul, mul_smul_comm, smul_add, RingHom.id_apply, smul_comm μ c] }
  | 2 =>
    { toFun := fun P ↦ nearlyHolModeQuad4 R * (-(MvPolynomial.pderiv 0 P)) +
        (2 * μ) • (MvPolynomial.X 2 * P)
      map_add' := fun _ _ ↦ by simp only [map_add, neg_add, mul_add, smul_add]; abel
      map_smul' := fun c _ ↦ by
        simp only [Derivation.map_smul, ← smul_neg, mul_smul_comm, smul_add, RingHom.id_apply,
          smul_comm (2 * μ) c] }

private lemma nearlyHol_liftOp_apply {R : Type*} [CommRing R] (μ : R) (P : NearlyHolModePoly R) :
    nearlyHolLiftOp 0 μ P =
        nearlyHolModeQuad4 R * (-(MvPolynomial.pderiv 2 P)) + (2 * μ) • (MvPolynomial.X 0 * P) ∧
      nearlyHolLiftOp 1 μ P =
        nearlyHolModeQuad4 R * MvPolynomial.pderiv 1 P + μ • (MvPolynomial.X 1 * P) ∧
      nearlyHolLiftOp 2 μ P =
        nearlyHolModeQuad4 R * (-(MvPolynomial.pderiv 0 P)) + (2 * μ) • (MvPolynomial.X 2 * P) :=
  ⟨rfl, rfl, rfl⟩

private lemma nearlyHol_liftOp_comm {R : Type*} [CommRing R]
    (i j : Fin 3) (μ : R) (P : NearlyHolModePoly R) :
    nearlyHolLiftOp i (μ + 2) (nearlyHolLiftOp j μ P) =
      nearlyHolLiftOp j (μ + 2) (nearlyHolLiftOp i μ P) := by
  obtain ⟨hQ0, hQ1, hQ2⟩ := nearlyHol_pderiv_modeQuad4 (R := R)
  have h01 : nearlyHolLiftOp 0 (μ + 2) (nearlyHolLiftOp 1 μ P) =
      nearlyHolLiftOp 1 (μ + 2) (nearlyHolLiftOp 0 μ P) := by
    simp only [(nearlyHol_liftOp_apply _ _).1, (nearlyHol_liftOp_apply _ _).2.1, map_add, map_neg,
      MvPolynomial.pderiv_mul, hQ1, hQ2, nearlyHol_pderiv_comm 2 1 P,
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), Algebra.smul_def,
      nearlyHol_pderiv_algMap, nearlyHol_pderiv_two, map_mul, map_add, map_ofNat]; ring
  have h02 : nearlyHolLiftOp 0 (μ + 2) (nearlyHolLiftOp 2 μ P) =
      nearlyHolLiftOp 2 (μ + 2) (nearlyHolLiftOp 0 μ P) := by
    simp only [(nearlyHol_liftOp_apply _ _).1, (nearlyHol_liftOp_apply _ _).2.2, map_add, map_neg,
      MvPolynomial.pderiv_mul, hQ0, hQ2, nearlyHol_pderiv_comm 2 0 P, MvPolynomial.pderiv_X_self,
      Algebra.smul_def, nearlyHol_pderiv_algMap, nearlyHol_pderiv_two, map_mul, map_add,
      map_ofNat]; ring
  have h12 : nearlyHolLiftOp 1 (μ + 2) (nearlyHolLiftOp 2 μ P) =
      nearlyHolLiftOp 2 (μ + 2) (nearlyHolLiftOp 1 μ P) := by
    simp only [(nearlyHol_liftOp_apply _ _).2.1, (nearlyHol_liftOp_apply _ _).2.2, map_add, map_neg,
      MvPolynomial.pderiv_mul, hQ0, hQ1, nearlyHol_pderiv_comm 1 0 P,
      MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), Algebra.smul_def,
      nearlyHol_pderiv_algMap, nearlyHol_pderiv_two, map_mul, map_add, map_ofNat]; ring
  revert i j
  exact nearlyHol_fin3_cases
    (nearlyHol_fin3_cases rfl h01 h02)
    (nearlyHol_fin3_cases h01.symm rfl h12)
    (nearlyHol_fin3_cases h02.symm h12.symm rfl)

private lemma nearlyHol_liftOp_mul_quad4 {R : Type*} [CommRing R]
    (i : Fin 3) (μ : R) (P : NearlyHolModePoly R) :
    nearlyHolLiftOp i (μ + 2) (nearlyHolModeQuad4 R * P) =
      nearlyHolModeQuad4 R * nearlyHolLiftOp i μ P := by
  obtain ⟨hQ0, hQ1, hQ2⟩ := nearlyHol_pderiv_modeQuad4 (R := R)
  revert i
  exact nearlyHol_fin3_cases
    (by simp only [(nearlyHol_liftOp_apply _ _).1, MvPolynomial.pderiv_mul, hQ2, Algebra.smul_def,
          map_mul, map_add, map_ofNat]; ring)
    (by simp only [(nearlyHol_liftOp_apply _ _).2.1, MvPolynomial.pderiv_mul, hQ1, Algebra.smul_def,
          map_add, map_ofNat]; ring)
    (by simp only [(nearlyHol_liftOp_apply _ _).2.2, MvPolynomial.pderiv_mul, hQ0, Algebra.smul_def,
          map_mul, map_add, map_ofNat]; ring)

private lemma nearlyHol_liftOp_laplacian {R : Type*} [CommRing R] (μ : R) :
    nearlyHolLiftOp 0 (μ + 2) (nearlyHolLiftOp 2 μ 1) -
      nearlyHolLiftOp 1 (μ + 2) (nearlyHolLiftOp 1 μ 1) =
    (μ * (μ - 1)) • nearlyHolModeQuad4 R := by
  have h1 : ∀ j : Fin 3, MvPolynomial.pderiv j (1 : NearlyHolModePoly R) = 0 :=
    fun j ↦ (MvPolynomial.pderiv j).map_one_eq_zero
  simp only [(nearlyHol_liftOp_apply _ _).1, (nearlyHol_liftOp_apply _ _).2.1,
    (nearlyHol_liftOp_apply _ _).2.2, h1, neg_zero, mul_zero, zero_add, mul_one,
    Algebra.smul_def, MvPolynomial.pderiv_mul, nearlyHol_pderiv_algMap, nearlyHol_pderiv_two,
    MvPolynomial.pderiv_X_self, nearlyHolModeQuad4, map_mul, map_add, map_sub, map_one,
    map_ofNat]; ring

/-- Iterated fraction-free Sturm raising operator
$M_i^{[s]}(\mu) = M_i(\mu + 2s - 2) \circ \cdots \circ M_i(\mu)$. -/
@[expose]
def nearlyHolLiftIter {R : Type*} [CommRing R] (i : Fin 3) (μ : R) :
    ℕ → (NearlyHolModePoly R →ₗ[R] NearlyHolModePoly R)
  | 0 => LinearMap.id
  | s + 1 => (nearlyHolLiftOp i (μ + 2 * (s : R))).comp (nearlyHolLiftIter i μ s)

private lemma nearlyHol_liftIter_comm_op {R : Type*} [CommRing R]
    (i j : Fin 3) (μ : R) (s : ℕ) (P : NearlyHolModePoly R) :
    nearlyHolLiftOp i (μ + 2 * (s : R)) (nearlyHolLiftIter j μ s P) =
      nearlyHolLiftIter j (μ + 2) s (nearlyHolLiftOp i μ P) := by
  induction s with
  | zero => simp [nearlyHolLiftIter]
  | succ m ih =>
    simp only [nearlyHolLiftIter, LinearMap.comp_apply, Nat.cast_add, Nat.cast_one]
    rw [show μ + 2 * ((m : R) + 1) = (μ + 2 * (m : R)) + 2 by ring, nearlyHol_liftOp_comm, ih,
      show μ + 2 + 2 * (m : R) = (μ + 2 * (m : R)) + 2 by ring]

private lemma nearlyHol_liftIter_mul_quad4 {R : Type*} [CommRing R]
    (i : Fin 3) (μ : R) (s : ℕ) (P : NearlyHolModePoly R) :
    nearlyHolLiftIter i (μ + 2) s (nearlyHolModeQuad4 R * P) =
      nearlyHolModeQuad4 R * nearlyHolLiftIter i μ s P := by
  induction s with
  | zero => simp [nearlyHolLiftIter]
  | succ m ih =>
    simp only [nearlyHolLiftIter, LinearMap.comp_apply]
    rw [ih, show μ + 2 + 2 * (m : R) = (μ + 2 * (m : R)) + 2 by ring, nearlyHol_liftOp_mul_quad4]

/-- Fraction-free mode-polynomial numerator $\Psi(\mu; a, b, c) \in R[n, r, m]$ of the Sturm
holomorphic projection of $u_0^a u_1^b u_2^c q^T$. -/
@[expose]
def nearlyHolSturmPoly (R : Type*) [CommRing R] (μ : R) (a b c : ℕ) :
    NearlyHolModePoly R :=
  nearlyHolLiftIter 0 (μ + 2 * ((b + c : ℕ) : R)) a
    (nearlyHolLiftIter 1 (μ + 2 * (c : R)) b (nearlyHolLiftIter 2 μ c 1))

/-- Degree-$0$ mode polynomial equals $1$. -/
@[simp]
theorem nearlyHol_sturmPoly_zero {R : Type*} [CommRing R] (μ : R) :
    nearlyHolSturmPoly R μ 0 0 0 = 1 := by
  simp [nearlyHolSturmPoly, nearlyHolLiftIter]

/-- Explicit degree-$1$ mode polynomials $\Psi(\mu; 1, 0, 0) = 2\mu n$,
$\Psi(\mu; 0, 1, 0) = \mu r$, and $\Psi(\mu; 0, 0, 1) = 2\mu m$. -/
theorem nearlyHol_sturmPoly_deg1 {R : Type*} [CommRing R] (μ : R) :
    nearlyHolSturmPoly R μ 1 0 0 = (2 * μ) • MvPolynomial.X 0 ∧
      nearlyHolSturmPoly R μ 0 1 0 = μ • MvPolynomial.X 1 ∧
      nearlyHolSturmPoly R μ 0 0 1 = (2 * μ) • MvPolynomial.X 2 := by
  have h1 : ∀ j : Fin 3, MvPolynomial.pderiv j (1 : NearlyHolModePoly R) = 0 :=
    fun j ↦ (MvPolynomial.pderiv j).map_one_eq_zero
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [nearlyHolSturmPoly, nearlyHolLiftIter, (nearlyHol_liftOp_apply _ _).1,
      (nearlyHol_liftOp_apply _ _).2.1, (nearlyHol_liftOp_apply _ _).2.2, h1]

private def nearlyHolApplyABC {R : Type*} [CommRing R]
    (μ : R) (a b c : ℕ) : NearlyHolModePoly R →ₗ[R] NearlyHolModePoly R :=
  (nearlyHolLiftIter 0 (μ + 2 * ((b + c : ℕ) : R)) a).comp
    ((nearlyHolLiftIter 1 (μ + 2 * (c : R)) b).comp (nearlyHolLiftIter 2 μ c))

private lemma nearlyHol_applyABC_one {R : Type*} [CommRing R] (μ : R) (a b c : ℕ) :
    nearlyHolApplyABC μ a b c 1 = nearlyHolSturmPoly R μ a b c := rfl

private lemma nearlyHol_applyABC_mul_quad4 {R : Type*} [CommRing R]
    (μ : R) (a b c : ℕ) (P : NearlyHolModePoly R) :
    nearlyHolApplyABC (μ + 2) a b c (nearlyHolModeQuad4 R * P) =
      nearlyHolModeQuad4 R * nearlyHolApplyABC μ a b c P := by
  simp only [nearlyHolApplyABC, LinearMap.comp_apply]
  rw [nearlyHol_liftIter_mul_quad4, show μ + 2 + 2 * (c : R) = (μ + 2 * (c : R)) + 2 by ring,
    nearlyHol_liftIter_mul_quad4,
    show μ + 2 + 2 * ((b + c : ℕ) : R) = (μ + 2 * ((b + c : ℕ) : R)) + 2 by ring,
    nearlyHol_liftIter_mul_quad4]

private lemma nearlyHol_applyABC_liftOp {R : Type*} [CommRing R]
    (μ : R) (a b c : ℕ) (P : NearlyHolModePoly R) :
    nearlyHolApplyABC (μ + 2) a b c (nearlyHolLiftOp 0 μ P) =
        nearlyHolApplyABC μ (a + 1) b c P ∧
      nearlyHolApplyABC (μ + 2) a b c (nearlyHolLiftOp 1 μ P) =
        nearlyHolApplyABC μ a (b + 1) c P ∧
      nearlyHolApplyABC (μ + 2) a b c (nearlyHolLiftOp 2 μ P) =
        nearlyHolApplyABC μ a b (c + 1) P := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [nearlyHolApplyABC, LinearMap.comp_apply]
    rw [← nearlyHol_liftIter_comm_op, show μ + 2 + 2 * (c : R) = (μ + 2 * (c : R)) + 2 by ring,
      ← nearlyHol_liftIter_comm_op,
      show μ + 2 * (c : R) + 2 * (b : R) = μ + 2 * ((b + c : ℕ) : R) by push_cast; ring,
      show μ + 2 + 2 * ((b + c : ℕ) : R) = (μ + 2 * ((b + c : ℕ) : R)) + 2 by ring,
      ← nearlyHol_liftIter_comm_op]; rfl
  · simp only [nearlyHolApplyABC, LinearMap.comp_apply]
    rw [← nearlyHol_liftIter_comm_op, show μ + 2 + 2 * (c : R) = (μ + 2 * (c : R)) + 2 by ring,
      ← nearlyHol_liftIter_comm_op,
      show μ + 2 + 2 * ((b + c : ℕ) : R) = μ + 2 * (((b + 1) + c : ℕ) : R) by push_cast; ring]
    rfl
  · simp only [nearlyHolApplyABC, LinearMap.comp_apply]
    rw [← nearlyHol_liftIter_comm_op,
      show μ + 2 + 2 * ((b + c : ℕ) : R) = μ + 2 * ((b + (c + 1) : ℕ) : R) by push_cast; ring,
      show μ + 2 + 2 * (c : R) = μ + 2 * ((c + 1 : ℕ) : R) by push_cast; ring]; rfl

/-- Exact genus-$2$ Laplacian identity for `nearlyHolSturmPoly`:
$\Psi(\mu; a+1, b, c+1) - \Psi(\mu; a, b+2, c) = \mu(\mu - 1) Q_4 \Psi(\mu + 2; a, b, c)$. -/
theorem nearlyHol_sturmPoly_laplacian {R : Type*} [CommRing R] (μ : R) (a b c : ℕ) :
    nearlyHolSturmPoly R μ (a + 1) b (c + 1) - nearlyHolSturmPoly R μ a (b + 2) c =
      (μ * (μ - 1)) • (nearlyHolModeQuad4 R * nearlyHolSturmPoly R (μ + 2) a b c) := by
  have h02 : nearlyHolApplyABC (μ + 4) a b c
      (nearlyHolLiftOp 0 (μ + 2) (nearlyHolLiftOp 2 μ 1)) =
      nearlyHolSturmPoly R μ (a + 1) b (c + 1) := by
    rw [show μ + 4 = (μ + 2) + 2 by ring, (nearlyHol_applyABC_liftOp (μ + 2) a b c _).1,
      (nearlyHol_applyABC_liftOp μ (a + 1) b c 1).2.2, nearlyHol_applyABC_one]
  have h11 : nearlyHolApplyABC (μ + 4) a b c
      (nearlyHolLiftOp 1 (μ + 2) (nearlyHolLiftOp 1 μ 1)) =
      nearlyHolSturmPoly R μ a (b + 2) c := by
    rw [show μ + 4 = (μ + 2) + 2 by ring, (nearlyHol_applyABC_liftOp (μ + 2) a b c _).2.1,
      (nearlyHol_applyABC_liftOp μ a (b + 1) c 1).2.1, nearlyHol_applyABC_one]
  rw [← h02, ← h11, ← map_sub, nearlyHol_liftOp_laplacian, map_smul,
    show μ + 4 = (μ + 2) + 2 by ring]
  conv_lhs => rw [← mul_one (nearlyHolModeQuad4 R)]
  rw [nearlyHol_applyABC_mul_quad4, nearlyHol_applyABC_one]

private lemma nearlyHol_liftIter_mul_X {R : Type*} [CommRing R]
    (i j : Fin 3) (μ : R) (s : ℕ) (P : NearlyHolModePoly R) :
    (i = 0 → j ≠ 2 → nearlyHolLiftIter i μ s (MvPolynomial.X j * P) =
        MvPolynomial.X j * nearlyHolLiftIter i μ s P) ∧
      (i = 1 → j ≠ 1 → nearlyHolLiftIter i μ s (MvPolynomial.X j * P) =
        MvPolynomial.X j * nearlyHolLiftIter i μ s P) ∧
      (i = 2 → j ≠ 0 → nearlyHolLiftIter i μ s (MvPolynomial.X j * P) =
        MvPolynomial.X j * nearlyHolLiftIter i μ s P) := by
  have hstep : ∀ (ν : R) (Q : NearlyHolModePoly R),
      (i = 0 → j ≠ 2 → nearlyHolLiftOp i ν (MvPolynomial.X j * Q) =
          MvPolynomial.X j * nearlyHolLiftOp i ν Q) ∧
        (i = 1 → j ≠ 1 → nearlyHolLiftOp i ν (MvPolynomial.X j * Q) =
          MvPolynomial.X j * nearlyHolLiftOp i ν Q) ∧
        (i = 2 → j ≠ 0 → nearlyHolLiftOp i ν (MvPolynomial.X j * Q) =
          MvPolynomial.X j * nearlyHolLiftOp i ν Q) := fun ν Q ↦
    ⟨by rintro rfl hb; simp only [(nearlyHol_liftOp_apply _ _).1, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne hb, zero_mul, zero_add, Algebra.smul_def]; ring,
     by rintro rfl hb; simp only [(nearlyHol_liftOp_apply _ _).2.1, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne hb, zero_mul, zero_add, Algebra.smul_def]; ring,
     by rintro rfl hb; simp only [(nearlyHol_liftOp_apply _ _).2.2, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne hb, zero_mul, zero_add, Algebra.smul_def]; ring⟩
  induction s with
  | zero => exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  | succ m ih =>
    exact ⟨fun hi hj ↦ by simp only [nearlyHolLiftIter, LinearMap.comp_apply]; rw [ih.1 hi hj,
        (hstep _ _).1 hi hj],
      fun hi hj ↦ by simp only [nearlyHolLiftIter, LinearMap.comp_apply]; rw [ih.2.1 hi hj,
        (hstep _ _).2.1 hi hj],
      fun hi hj ↦ by simp only [nearlyHolLiftIter, LinearMap.comp_apply]; rw [ih.2.2 hi hj,
        (hstep _ _).2.2 hi hj]⟩

private lemma nearlyHol_liftIter_commutator_X {R : Type*} [CommRing R]
    (μ : R) (s : ℕ) (P : NearlyHolModePoly R) :
    (nearlyHolLiftIter 2 μ (s + 1) (MvPolynomial.X 0 * P) =
        MvPolynomial.X 0 * nearlyHolLiftIter 2 μ (s + 1) P -
          ((s + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 2 μ s P)) ∧
      (nearlyHolLiftIter 1 μ (s + 1) (MvPolynomial.X 1 * P) =
        MvPolynomial.X 1 * nearlyHolLiftIter 1 μ (s + 1) P +
          ((s + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 1 μ s P)) ∧
      (nearlyHolLiftIter 0 μ (s + 1) (MvPolynomial.X 2 * P) =
        MvPolynomial.X 2 * nearlyHolLiftIter 0 μ (s + 1) P -
          ((s + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 0 μ s P)) := by
  have h1 : ∀ (ν : R) (Q : NearlyHolModePoly R),
      nearlyHolLiftOp 2 ν (MvPolynomial.X 0 * Q) =
          MvPolynomial.X 0 * nearlyHolLiftOp 2 ν Q - nearlyHolModeQuad4 R * Q ∧
        nearlyHolLiftOp 1 ν (MvPolynomial.X 1 * Q) =
          MvPolynomial.X 1 * nearlyHolLiftOp 1 ν Q + nearlyHolModeQuad4 R * Q ∧
        nearlyHolLiftOp 0 ν (MvPolynomial.X 2 * Q) =
          MvPolynomial.X 2 * nearlyHolLiftOp 0 ν Q - nearlyHolModeQuad4 R * Q := fun ν Q ↦
    ⟨by simp only [(nearlyHol_liftOp_apply _ _).2.2, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_self, one_mul, Algebra.smul_def]; ring,
     by simp only [(nearlyHol_liftOp_apply _ _).2.1, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_self, one_mul, Algebra.smul_def]; ring,
     by simp only [(nearlyHol_liftOp_apply _ _).1, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_self, one_mul, Algebra.smul_def]; ring⟩
  induction s with
  | zero =>
    simp only [nearlyHolLiftIter, LinearMap.comp_apply, LinearMap.id_apply, Nat.cast_zero,
      mul_zero, add_zero, zero_add, Nat.cast_one, one_smul]; exact h1 μ P
  | succ m ih =>
    have hstep : μ + 2 * ((m + 1 : ℕ) : R) = (μ + 2 * (m : R)) + 2 := by push_cast; ring
    have hcast : ((m + 1 + 1 : ℕ) : R) = ((m + 1 : ℕ) : R) + 1 := by push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · change nearlyHolLiftOp 2 (μ + 2 * ((m + 1 : ℕ) : R))
          (nearlyHolLiftIter 2 μ (m + 1) (MvPolynomial.X 0 * P)) =
        MvPolynomial.X 0 * nearlyHolLiftOp 2 (μ + 2 * ((m + 1 : ℕ) : R))
          (nearlyHolLiftIter 2 μ (m + 1) P) -
        ((m + 1 + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 2 μ (m + 1) P)
      rw [ih.1, map_sub, map_smul, (h1 _ _).1, hstep, nearlyHol_liftOp_mul_quad4, hcast]
      change _ - _ - ((m + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 2 μ (m + 1) P) =
        _
      simp only [Algebra.smul_def, map_add, map_one]; ring
    · change nearlyHolLiftOp 1 (μ + 2 * ((m + 1 : ℕ) : R))
          (nearlyHolLiftIter 1 μ (m + 1) (MvPolynomial.X 1 * P)) =
        MvPolynomial.X 1 * nearlyHolLiftOp 1 (μ + 2 * ((m + 1 : ℕ) : R))
          (nearlyHolLiftIter 1 μ (m + 1) P) +
        ((m + 1 + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 1 μ (m + 1) P)
      rw [ih.2.1, map_add, map_smul, (h1 _ _).2.1, hstep, nearlyHol_liftOp_mul_quad4, hcast]
      change _ + _ + ((m + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 1 μ (m + 1) P) =
        _
      simp only [Algebra.smul_def, map_add, map_one]; ring
    · change nearlyHolLiftOp 0 (μ + 2 * ((m + 1 : ℕ) : R))
          (nearlyHolLiftIter 0 μ (m + 1) (MvPolynomial.X 2 * P)) =
        MvPolynomial.X 2 * nearlyHolLiftOp 0 (μ + 2 * ((m + 1 : ℕ) : R))
          (nearlyHolLiftIter 0 μ (m + 1) P) -
        ((m + 1 + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 0 μ (m + 1) P)
      rw [ih.2.2, map_sub, map_smul, (h1 _ _).2.2, hstep, nearlyHol_liftOp_mul_quad4, hcast]
      change _ - _ - ((m + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolLiftIter 0 μ (m + 1) P) =
        _
      simp only [Algebra.smul_def, map_add, map_one]; ring

/-- First genus-$2$ Sturm integration-by-parts mode-polynomial identity (corresponding to
$\theta_0$). -/
theorem nearlyHol_sturmPoly_ibp0 {R : Type*} [CommRing R] (μ : R) (a b c : ℕ) :
    (2 * (μ * (μ - 1))) • (MvPolynomial.X 0 * nearlyHolSturmPoly R (μ + 2) a b c) +
      (2 * ((a + b : ℕ) : R)) • nearlyHolSturmPoly R μ (a + 1) b c +
      (match c with
        | 0 => 0
        | c' + 1 => (2 * ((c' + 1 : ℕ) : R)) • nearlyHolSturmPoly R μ a (b + 2) c') =
    (μ - 1 + 2 * ((a + b + c : ℕ) : R)) • nearlyHolSturmPoly R μ (a + 1) b c := by
  have hL0 : nearlyHolLiftOp 0 μ 1 = (2 * μ) • MvPolynomial.X 0 := by
    rw [(nearlyHol_liftOp_apply μ 1).1, (MvPolynomial.pderiv 2).map_one_eq_zero,
      neg_zero, mul_zero, zero_add, mul_one]
  have hLHS : (μ - 1) • nearlyHolSturmPoly R μ (a + 1) b c =
      (2 * (μ * (μ - 1))) • nearlyHolApplyABC (μ + 2) a b c (MvPolynomial.X 0) := by
    rw [← nearlyHol_applyABC_one, ← (nearlyHol_applyABC_liftOp μ a b c 1).1, hL0, map_smul,
      smul_smul]; congr 1; ring
  cases c with
  | zero =>
    have hX : nearlyHolApplyABC (μ + 2) a b 0 (MvPolynomial.X 0) =
        MvPolynomial.X 0 * nearlyHolSturmPoly R (μ + 2) a b 0 := by
      simp only [nearlyHolApplyABC, nearlyHolSturmPoly, LinearMap.comp_apply, nearlyHolLiftIter,
        LinearMap.id_apply]
      conv_lhs => rw [← mul_one (MvPolynomial.X 0 : NearlyHolModePoly R)]
      rw [(nearlyHol_liftIter_mul_X 1 0 _ b 1).2.1 rfl (by decide),
        (nearlyHol_liftIter_mul_X 0 0 _ a _).1 rfl (by decide)]
    rw [hX] at hLHS; rw [← hLHS]
    simp only [add_zero, Algebra.smul_def, map_sub, map_add, map_mul, map_ofNat]; ring
  | succ c' =>
    have hX : nearlyHolApplyABC (μ + 2) a b (c' + 1) (MvPolynomial.X 0) =
        MvPolynomial.X 0 * nearlyHolSturmPoly R (μ + 2) a b (c' + 1) -
          ((c' + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolSturmPoly R (μ + 2) a b c') := by
      simp only [nearlyHolApplyABC, nearlyHolSturmPoly, LinearMap.comp_apply]
      conv_lhs => rw [← mul_one (MvPolynomial.X 0 : NearlyHolModePoly R)]
      rw [(nearlyHol_liftIter_commutator_X (μ + 2) c' 1).1, map_sub, map_sub, map_smul, map_smul,
        (nearlyHol_liftIter_mul_X 1 0 _ b _).2.1 rfl (by decide),
        (nearlyHol_liftIter_mul_X 0 0 _ a _).1 rfl (by decide),
        show μ + 2 + 2 * ((c' + 1 : ℕ) : R) = (μ + 2 + 2 * (c' : R)) + 2 by push_cast; ring,
        nearlyHol_liftIter_mul_quad4,
        show μ + 2 + 2 * ((b + (c' + 1) : ℕ) : R) = (μ + 2 + 2 * ((b + c' : ℕ) : R)) + 2
          by push_cast; ring, nearlyHol_liftIter_mul_quad4]
    rw [hX, smul_sub, show (2 * (μ * (μ - 1))) • (((c' + 1 : ℕ) : R) •
        (nearlyHolModeQuad4 R * nearlyHolSturmPoly R (μ + 2) a b c')) =
        (2 * ((c' + 1 : ℕ) : R)) • ((μ * (μ - 1)) •
          (nearlyHolModeQuad4 R * nearlyHolSturmPoly R (μ + 2) a b c')) by
          rw [smul_smul, smul_smul]; congr 1; ring,
      ← nearlyHol_sturmPoly_laplacian μ a b c', smul_sub] at hLHS
    have hgoal : (2 * (μ * (μ - 1))) •
        (MvPolynomial.X 0 * nearlyHolSturmPoly R (μ + 2) a b (c' + 1)) =
        (μ - 1) • nearlyHolSturmPoly R μ (a + 1) b (c' + 1) +
          (2 * ((c' + 1 : ℕ) : R)) • nearlyHolSturmPoly R μ (a + 1) b (c' + 1) -
          (2 * ((c' + 1 : ℕ) : R)) • nearlyHolSturmPoly R μ a (b + 2) c' := by rw [hLHS]; abel
    rw [hgoal]
    simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_one,
      map_ofNat]; ring

/-- Third genus-$2$ Sturm integration-by-parts mode-polynomial identity (corresponding to
$\theta_2$). -/
theorem nearlyHol_sturmPoly_ibp2 {R : Type*} [CommRing R] (μ : R) (a b c : ℕ) :
    (2 * (μ * (μ - 1))) • (MvPolynomial.X 2 * nearlyHolSturmPoly R (μ + 2) a b c) +
      (2 * ((b + c : ℕ) : R)) • nearlyHolSturmPoly R μ a b (c + 1) +
      (match a with
        | 0 => 0
        | a' + 1 => (2 * ((a' + 1 : ℕ) : R)) • nearlyHolSturmPoly R μ a' (b + 2) c) =
    (μ - 1 + 2 * ((a + b + c : ℕ) : R)) • nearlyHolSturmPoly R μ a b (c + 1) := by
  have hL2 : nearlyHolLiftOp 2 μ 1 = (2 * μ) • MvPolynomial.X 2 := by
    rw [(nearlyHol_liftOp_apply μ 1).2.2, (MvPolynomial.pderiv 0).map_one_eq_zero,
      neg_zero, mul_zero, zero_add, mul_one]
  have hLHS : (μ - 1) • nearlyHolSturmPoly R μ a b (c + 1) =
      (2 * (μ * (μ - 1))) • nearlyHolApplyABC (μ + 2) a b c (MvPolynomial.X 2) := by
    rw [← nearlyHol_applyABC_one, ← (nearlyHol_applyABC_liftOp μ a b c 1).2.2, hL2, map_smul,
      smul_smul]; congr 1; ring
  cases a with
  | zero =>
    have hX : nearlyHolApplyABC (μ + 2) 0 b c (MvPolynomial.X 2) =
        MvPolynomial.X 2 * nearlyHolSturmPoly R (μ + 2) 0 b c := by
      simp only [nearlyHolApplyABC, nearlyHolSturmPoly, LinearMap.comp_apply, nearlyHolLiftIter,
        LinearMap.id_apply]
      conv_lhs => rw [← mul_one (MvPolynomial.X 2 : NearlyHolModePoly R)]
      rw [(nearlyHol_liftIter_mul_X 2 2 _ c 1).2.2 rfl (by decide),
        (nearlyHol_liftIter_mul_X 1 2 _ b _).2.1 rfl (by decide)]
    rw [hX] at hLHS; rw [← hLHS]
    simp only [zero_add, add_zero, Algebra.smul_def, map_sub, map_add, map_mul, map_ofNat]; ring
  | succ a' =>
    have hX : nearlyHolApplyABC (μ + 2) (a' + 1) b c (MvPolynomial.X 2) =
        MvPolynomial.X 2 * nearlyHolSturmPoly R (μ + 2) (a' + 1) b c -
          ((a' + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolSturmPoly R (μ + 2) a' b c) := by
      simp only [nearlyHolApplyABC, nearlyHolSturmPoly, LinearMap.comp_apply]
      conv_lhs => rw [← mul_one (MvPolynomial.X 2 : NearlyHolModePoly R)]
      rw [(nearlyHol_liftIter_mul_X 2 2 _ c 1).2.2 rfl (by decide),
        (nearlyHol_liftIter_mul_X 1 2 _ b _).2.1 rfl (by decide),
        (nearlyHol_liftIter_commutator_X (μ + 2 + 2 * ((b + c : ℕ) : R)) a' _).2.2]
    rw [hX, smul_sub, show (2 * (μ * (μ - 1))) • (((a' + 1 : ℕ) : R) •
        (nearlyHolModeQuad4 R * nearlyHolSturmPoly R (μ + 2) a' b c)) =
        (2 * ((a' + 1 : ℕ) : R)) • ((μ * (μ - 1)) •
          (nearlyHolModeQuad4 R * nearlyHolSturmPoly R (μ + 2) a' b c)) by
          rw [smul_smul, smul_smul]; congr 1; ring,
      ← nearlyHol_sturmPoly_laplacian μ a' b c, smul_sub] at hLHS
    have hgoal : (2 * (μ * (μ - 1))) •
        (MvPolynomial.X 2 * nearlyHolSturmPoly R (μ + 2) (a' + 1) b c) =
        (μ - 1) • nearlyHolSturmPoly R μ (a' + 1) b (c + 1) +
          (2 * ((a' + 1 : ℕ) : R)) • nearlyHolSturmPoly R μ (a' + 1) b (c + 1) -
          (2 * ((a' + 1 : ℕ) : R)) • nearlyHolSturmPoly R μ a' (b + 2) c := by rw [hLHS]; abel
    rw [hgoal]
    simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_one,
      map_ofNat]; ring

/-- Second genus-$2$ Sturm integration-by-parts mode-polynomial identity (corresponding to
$\theta_1$). -/
theorem nearlyHol_sturmPoly_ibp1 {R : Type*} [CommRing R] (μ : R) (a b c : ℕ) :
    (μ * (μ - 1)) • (MvPolynomial.X 1 * nearlyHolSturmPoly R (μ + 2) a b c) +
      ((2 * a + b + 2 * c : ℕ) : R) • nearlyHolSturmPoly R μ a (b + 1) c +
      (match b with
        | 0 => 0
        | b' + 1 => ((b' + 1 : ℕ) : R) • nearlyHolSturmPoly R μ (a + 1) b' (c + 1)) =
    (μ - 1 + 2 * ((a + b + c : ℕ) : R)) • nearlyHolSturmPoly R μ a (b + 1) c := by
  have hL1 : nearlyHolLiftOp 1 μ 1 = μ • MvPolynomial.X 1 := by
    rw [(nearlyHol_liftOp_apply μ 1).2.1, (MvPolynomial.pderiv 1).map_one_eq_zero,
      mul_zero, zero_add, mul_one]
  have hLHS : (μ - 1) • nearlyHolSturmPoly R μ a (b + 1) c =
      (μ * (μ - 1)) • nearlyHolApplyABC (μ + 2) a b c (MvPolynomial.X 1) := by
    rw [← nearlyHol_applyABC_one, ← (nearlyHol_applyABC_liftOp μ a b c 1).2.1, hL1, map_smul,
      smul_smul]; congr 1; ring
  cases b with
  | zero =>
    have hX : nearlyHolApplyABC (μ + 2) a 0 c (MvPolynomial.X 1) =
        MvPolynomial.X 1 * nearlyHolSturmPoly R (μ + 2) a 0 c := by
      simp only [nearlyHolApplyABC, nearlyHolSturmPoly, LinearMap.comp_apply, nearlyHolLiftIter,
        LinearMap.id_apply]
      conv_lhs => rw [← mul_one (MvPolynomial.X 1 : NearlyHolModePoly R)]
      rw [(nearlyHol_liftIter_mul_X 2 1 _ c 1).2.2 rfl (by decide),
        (nearlyHol_liftIter_mul_X 0 1 _ a _).1 rfl (by decide)]
    rw [hX] at hLHS; rw [← hLHS]
    simp only [add_zero, Algebra.smul_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      map_add, map_sub, map_mul, map_ofNat]; ring
  | succ b' =>
    have hX : nearlyHolApplyABC (μ + 2) a (b' + 1) c (MvPolynomial.X 1) =
        MvPolynomial.X 1 * nearlyHolSturmPoly R (μ + 2) a (b' + 1) c +
          ((b' + 1 : ℕ) : R) • (nearlyHolModeQuad4 R * nearlyHolSturmPoly R (μ + 2) a b' c) := by
      simp only [nearlyHolApplyABC, nearlyHolSturmPoly, LinearMap.comp_apply]
      conv_lhs => rw [← mul_one (MvPolynomial.X 1 : NearlyHolModePoly R)]
      rw [(nearlyHol_liftIter_mul_X 2 1 _ c 1).2.2 rfl (by decide),
        (nearlyHol_liftIter_commutator_X (μ + 2 + 2 * (c : R)) b' _).2.1, map_add, map_smul,
        (nearlyHol_liftIter_mul_X 0 1 _ a _).1 rfl (by decide),
        show μ + 2 + 2 * (((b' + 1) + c : ℕ) : R) = (μ + 2 + 2 * ((b' + c : ℕ) : R)) + 2
          by push_cast; ring, nearlyHol_liftIter_mul_quad4]
    rw [hX, smul_add, smul_comm (μ * (μ - 1)) (((b' + 1 : ℕ) : R)),
      ← nearlyHol_sturmPoly_laplacian μ a b' c, smul_sub] at hLHS
    have hgoal : (μ * (μ - 1)) • (MvPolynomial.X 1 * nearlyHolSturmPoly R (μ + 2) a (b' + 1) c) =
        (μ - 1) • nearlyHolSturmPoly R μ a (b' + 2) c -
          ((b' + 1 : ℕ) : R) • nearlyHolSturmPoly R μ (a + 1) b' (c + 1) +
          ((b' + 1 : ℕ) : R) • nearlyHolSturmPoly R μ a (b' + 2) c := by rw [hLHS]; abel
    rw [hgoal]
    simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      map_add, map_sub, map_mul, map_ofNat, map_one]; ring

/-- Fraction-free Sturm denominator
$D_{\mathrm{proj}}(k, d) = \prod_{j=1}^d (2k - 2j - 3)(2k - 2j - 4) \in R$. -/
@[expose]
def nearlyHolSturmDenom (R : Type*) [CommRing R] (k : R) (d : ℕ) : R :=
  ∏ j ∈ Finset.range d, (2 * k - 2 * ((j + 1 : ℕ) : R) - 3) * (2 * k - 2 * ((j + 1 : ℕ) : R) - 4)

/-- Zero-th Sturm denominator equals $1$. -/
@[simp]
theorem nearlyHol_sturmDenom_zero {R : Type*} [CommRing R] (k : R) :
    nearlyHolSturmDenom R k 0 = 1 := Finset.prod_range_zero _

/-- Step formula for `nearlyHolSturmDenom`. -/
@[simp]
theorem nearlyHol_sturmDenom_succ {R : Type*} [CommRing R] (k : R) (d : ℕ) :
    nearlyHolSturmDenom R k (d + 1) =
      nearlyHolSturmDenom R k d *
        ((2 * k - 2 * ((d + 1 : ℕ) : R) - 3) * (2 * k - 2 * ((d + 1 : ℕ) : R) - 4)) :=
  Finset.prod_range_succ _ d

/-- Factorization of `nearlyHolSturmDenom` across any prefix $r_1 \le r_2$. -/
theorem nearlyHol_sturmDenom_split {R : Type*} [CommRing R] (k : R) {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) :
    nearlyHolSturmDenom R k r₂ =
      nearlyHolSturmDenom R k r₁ *
        ∏ j ∈ Finset.Ico r₁ r₂,
          (2 * k - 2 * ((j + 1 : ℕ) : R) - 3) * (2 * k - 2 * ((j + 1 : ℕ) : R) - 4) := by
  unfold nearlyHolSturmDenom; exact (Finset.prod_range_mul_prod_Ico _ hle).symm

/-- Nonvanishing of `nearlyHolSturmDenom` is inherited by smaller depths $r_1 \le r_2$. -/
theorem nearlyHol_sturmDenom_ne_zero_of_le {R : Type*} [CommRing R] {k : R}
    {r₁ r₂ : ℕ} (hle : r₁ ≤ r₂) (h : nearlyHolSturmDenom R k r₂ ≠ 0) :
    nearlyHolSturmDenom R k r₁ ≠ 0 := fun h0 ↦
  h (by rw [nearlyHol_sturmDenom_split k hle, h0, zero_mul])

private lemma nearlyHol_map_pderiv {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : Fin 3) (P : NearlyHolModePoly R) :
    MvPolynomial.map φ (MvPolynomial.pderiv i P) =
      MvPolynomial.pderiv i (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P₁ P₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | mul_X P₁ j h₁ =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.map_X, h₁]
    by_cases hji : j = i
    · subst hji; simp
    · simp [MvPolynomial.pderiv_X_of_ne hji]

private lemma nearlyHol_map_liftOp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : Fin 3) (μ : R) (P : NearlyHolModePoly R) :
    MvPolynomial.map φ (nearlyHolLiftOp i μ P) =
      nearlyHolLiftOp i (φ μ) (MvPolynomial.map φ P) := by
  have hQ : MvPolynomial.map φ (nearlyHolModeQuad4 R) = nearlyHolModeQuad4 S := by
    simp [nearlyHolModeQuad4]
  revert i
  exact nearlyHol_fin3_cases
    (by simp only [(nearlyHol_liftOp_apply _ _).1, Algebra.smul_def, map_add, map_mul, map_neg,
          map_ofNat, MvPolynomial.map_X, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
          nearlyHol_map_pderiv, hQ])
    (by simp only [(nearlyHol_liftOp_apply _ _).2.1, Algebra.smul_def, map_add, map_mul,
          MvPolynomial.map_X, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
          nearlyHol_map_pderiv, hQ])
    (by simp only [(nearlyHol_liftOp_apply _ _).2.2, Algebra.smul_def, map_add, map_mul, map_neg,
          map_ofNat, MvPolynomial.map_X, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
          nearlyHol_map_pderiv, hQ])

private lemma nearlyHol_map_liftIter {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (i : Fin 3) (μ : R) (s : ℕ) (P : NearlyHolModePoly R) :
    MvPolynomial.map φ (nearlyHolLiftIter i μ s P) =
      nearlyHolLiftIter i (φ μ) s (MvPolynomial.map φ P) := by
  induction s with
  | zero => simp [nearlyHolLiftIter]
  | succ m ih =>
    simp only [nearlyHolLiftIter, LinearMap.comp_apply, nearlyHol_map_liftOp, ih, map_add,
      map_mul, map_ofNat, map_natCast]

/-- Base-change functoriality of `nearlyHolSturmPoly` under any commutative ring homomorphism. -/
theorem nearlyHol_map_sturmPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (μ : R) (a b c : ℕ) :
    MvPolynomial.map φ (nearlyHolSturmPoly R μ a b c) =
      nearlyHolSturmPoly S (φ μ) a b c := by
  unfold nearlyHolSturmPoly
  simp only [nearlyHol_map_liftIter, map_one, map_add, map_mul, map_ofNat, map_natCast]

/-- Base-change functoriality of `nearlyHolSturmDenom` under any commutative ring homomorphism. -/
theorem nearlyHol_map_sturmDenom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : R) (d : ℕ) :
    φ (nearlyHolSturmDenom R k d) = nearlyHolSturmDenom S (φ k) d := by
  simp [nearlyHolSturmDenom, map_ofNat]

/-- Odd-prime non-divisibility criterion for `nearlyHolSturmDenom ℤ k r`: any odd prime
$\ell \ne 2$ avoiding $k - j - 2$ and $2k - 2j - 3$ for $1 \le j \le r$ does not divide
$D_{\mathrm{proj}}(k, r)$. -/
theorem nearlyHol_sturmDenom_not_dvd_of_odd_prime {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (h2 : ℓ ≠ 2)
    {k : ℤ} {r : ℕ}
    (havoid : ∀ j < r, ¬ ((ℓ : ℤ) ∣ k - ((j + 1 : ℕ) : ℤ) - 2) ∧
      ¬ ((ℓ : ℤ) ∣ 2 * k - 2 * ((j + 1 : ℕ) : ℤ) - 3)) :
    ¬ ((ℓ : ℤ) ∣ nearlyHolSturmDenom ℤ k r) := by
  have h2le : 2 ≤ ℓ := hℓ.two_le
  have hdvd_mul : ∀ a b : ℤ, (ℓ : ℤ) ∣ a * b → (ℓ : ℤ) ∣ a ∨ (ℓ : ℤ) ∣ b := fun a b h ↦ by
    have hnat : ℓ ∣ a.natAbs * b.natAbs := by
      simpa only [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h
    rcases hℓ.dvd_mul.mp hnat with ha | hb
    · exact Or.inl (Int.ofNat_dvd_left.mpr ha)
    · exact Or.inr (Int.ofNat_dvd_left.mpr hb)
  have hnot2 : ¬ ((ℓ : ℤ) ∣ 2) := fun hd2 ↦ by
    have hle : ℓ ≤ 2 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) hd2); omega
  induction r with
  | zero =>
    rw [nearlyHol_sturmDenom_zero]; intro h1
    have hle : ℓ ≤ 1 := Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h1); omega
  | succ m ih =>
    rw [nearlyHol_sturmDenom_succ]; intro h
    rcases hdvd_mul _ _ h with hm | hstep
    · exact ih (fun j hj ↦ havoid j (Nat.lt_succ_of_lt hj)) hm
    · rcases hdvd_mul _ _ hstep with h1 | h2'
      · exact (havoid m (Nat.lt_succ_self m)).2 h1
      · rw [show 2 * k - 2 * ((m + 1 : ℕ) : ℤ) - 4 = 2 * (k - ((m + 1 : ℕ) : ℤ) - 2) by ring]
          at h2'
        rcases hdvd_mul _ _ h2' with h2a | h2b
        · exact hnot2 h2a
        · exact (havoid m (Nat.lt_succ_self m)).1 h2b

/-- Specialization of `nearlyHol_sturmDenom_not_dvd_of_odd_prime` to primes $\ell \ge 11$. -/
theorem nearlyHol_sturmDenom_not_dvd_of_prime {ℓ : ℕ} (hℓ : Nat.Prime ℓ) (h11 : 11 ≤ ℓ)
    {k : ℤ} {r : ℕ}
    (havoid : ∀ j < r, ¬ ((ℓ : ℤ) ∣ k - ((j + 1 : ℕ) : ℤ) - 2) ∧
      ¬ ((ℓ : ℤ) ∣ 2 * k - 2 * ((j + 1 : ℕ) : ℤ) - 3)) :
    ¬ ((ℓ : ℤ) ∣ nearlyHolSturmDenom ℤ k r) :=
  nearlyHol_sturmDenom_not_dvd_of_odd_prime hℓ (by omega) havoid

end SturmModePolynomials

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
