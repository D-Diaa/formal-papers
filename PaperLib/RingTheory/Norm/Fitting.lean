/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.FittingIdeal.Basic
public import TauCeti.RingTheory.Norm.Projective

import PaperLib.RingTheory.FittingIdeal.Exact
import PaperLib.RingTheory.FittingIdeal.Projective
import Mathlib.RingTheory.DedekindDomain.Instances
import TauCeti.RingTheory.FittingIdeal.BaseChange
import TauCeti.RingTheory.FittingIdeal.Prod

/-!
# Fitting Ideal Norms, Projective Cokernel Multiplicativity, and Singular Orders

This module connects projective endomorphism determinants (`LinearMap.projectiveDet`) and
projective algebra norms (`Algebra.projectiveNorm`) to zeroth Fitting ideals
(`TauCeti.fittingIdeal · · 0`) over arbitrary commutative rings, develops the Dedekind-free Fitting
ideal norm `PaperLib.Ideal.fittingNorm`, proves its calculus and agreement with the classical
Dedekind relative ideal norm `Ideal.relNorm`, and exhibits its failure of multiplicativity on
non-principal ideals of singular quadratic orders:

1. **Projective endomorphism cokernels and exact extensions**:
   For a finitely generated projective $R$-module $P$ and $\varphi \in \mathrm{End}_R(P)$, any
   surjection $\pi : P \twoheadrightarrow M''$ with $\ker(\pi) = \mathrm{im}(\varphi)$ presents a
   finitely generated $R$-module with $\mathrm{Fitt}_0(M'') = (\det^{\mathrm{proj}}_{P/R}(\varphi))$
   (`PaperLib.LinearMap.fittingIdeal_zero_eq_span_projectiveDet_of_ker_eq_range`,
   `PaperLib.LinearMap.fittingIdeal_coker_zero_eq_span_projectiveDet`). Along any short exact
   sequence $0 \to M' \to M \to M'' \to 0$ with $M'$ finite over $R$ and $M''$ presented as such a
   projective cokernel, $M$ is automatically finite over $R$ and
   $\mathrm{Fitt}_0(M) = \mathrm{Fitt}_0(M') \cdot (\det^{\mathrm{proj}}_{P/R}(\varphi)) =
   \mathrm{Fitt}_0(M') \cdot \mathrm{Fitt}_0(M'')$
   (`PaperLib.Norm.exists_finite_fittingIdeal_zero_eq_mul_of_exact`,
   `PaperLib.Norm.fittingIdeal_zero_eq_mul_span_projectiveDet_of_exact`,
   `PaperLib.Norm.fittingIdeal_zero_eq_mul_of_exact_of_projective_ker_eq_range`).
2. **Fitting ideal norm and its calculus**:
   For a finite commutative $R$-algebra $S$ and $I \subseteq S$, `PaperLib.Ideal.fittingNorm R I`
   sets $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) := \mathrm{Fitt}_0(S / I)$, satisfying self-evaluation
   (`PaperLib.Ideal.fittingNorm_self`), unit-ideal detection (`PaperLib.Ideal.fittingNorm_top`,
   `PaperLib.Ideal.fittingNorm_eq_top_iff`), monotonicity (`PaperLib.Ideal.fittingNorm_mono`),
   contraction containment (`PaperLib.Ideal.fittingNorm_le_comap`), comaximal multiplicativity
   (`PaperLib.Ideal.fittingNorm_mul_of_isCoprime`,
   `PaperLib.Ideal.fittingNorm_inf_of_isCoprime`), isomorphism invariance
   (`PaperLib.Ideal.fittingNorm_map_algEquiv`, `PaperLib.Ideal.fittingNorm_comap_algEquiv`), and
   base-change / pushout / localization naturality (`PaperLib.Ideal.fittingNorm_baseChange`,
   `PaperLib.Ideal.fittingNorm_isPushout`, `PaperLib.Ideal.fittingNorm_localization`). When $S$ is
   projective over $R$, principal ideals evaluate to $(\mathrm{Nm}_{S/R}(x))$
   (`PaperLib.Ideal.fittingNorm_span_singleton`), vanishing at $\bot$ detects everywhere-positive
   stalk rank (`PaperLib.Ideal.fittingNorm_bot_eq_bot_iff`), and regular elements factor
   multiplicatively (`PaperLib.Ideal.fittingNorm_span_singleton_mul_eq_mul_span`,
   `PaperLib.Ideal.fittingNorm_span_singleton_mul`). When $R$ and $S$ are Dedekind domains with $S$
   finite and torsion-free over $R$, `PaperLib.Ideal.fittingNorm_eq_relNorm` identifies
   `PaperLib.Ideal.fittingNorm R I` with `Ideal.relNorm R I`.
3. **Failure of multiplicativity on singular quadratic orders**:
   Over $S = \mathbb{Z}[X] / (X^2 + 3)$ and $\mathfrak{m} = (2, 1 + \omega)$, $\mathfrak{m}^2 =
   2 \mathfrak{m}$ has Fitting norm $8\mathbb{Z}$ while
   $\mathrm{N}^{\mathrm{Fitt}}(\mathfrak{m})^2 = 4\mathbb{Z}$
   (`PaperLib.Ideal.fittingNorm_adjoinRoot_X_sq_add_three_counterexample`,
   `PaperLib.Ideal.exists_fittingNorm_mul_ne_mul`).

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Ideal.fittingNorm`: the Fitting ideal norm $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) :=
  \mathrm{Fitt}_0^R(S / I)$ of an ideal $I \subseteq S$ in a finite commutative $R$-algebra $S$.

## Main results

- `PaperLib.LinearMap.fittingIdeal_zero_eq_span_projectiveDet_of_ker_eq_range`,
  `PaperLib.LinearMap.fittingIdeal_coker_zero_eq_span_projectiveDet`: zeroth Fitting ideals of
  cokernels of endomorphisms of finite projective modules.
- `PaperLib.Norm.exists_finite_fittingIdeal_zero_eq_mul_of_exact`,
  `PaperLib.Norm.fittingIdeal_zero_eq_mul_span_projectiveDet_of_exact`,
  `PaperLib.Norm.fittingIdeal_zero_eq_mul_of_exact_of_projective_ker_eq_range`: exact
  multiplicativity of $\mathrm{Fitt}_0$ against projective cokernels.
- `PaperLib.Ideal.fittingNorm_def`, `PaperLib.Ideal.fittingNorm_self`,
  `PaperLib.Ideal.fittingNorm_top`, `PaperLib.Ideal.fittingNorm_eq_top_iff`,
  `PaperLib.Ideal.fittingNorm_mono`, `PaperLib.Ideal.fittingNorm_le_comap`,
  `PaperLib.Ideal.fittingNorm_inf_of_isCoprime`, `PaperLib.Ideal.fittingNorm_mul_of_isCoprime`,
  `PaperLib.Ideal.fittingNorm_inf_of_sup_eq_top`, `PaperLib.Ideal.fittingNorm_mul_of_sup_eq_top`,
  `PaperLib.Ideal.fittingNorm_map_algEquiv`, `PaperLib.Ideal.fittingNorm_comap_algEquiv`,
  `PaperLib.Ideal.fittingNorm_baseChange`, `PaperLib.Ideal.fittingNorm_isPushout`,
  `PaperLib.Ideal.fittingNorm_localization`: general calculus and functoriality of
  `PaperLib.Ideal.fittingNorm`.
- `PaperLib.Ideal.fittingNorm_span_singleton`, `PaperLib.Ideal.fittingNorm_bot`,
  `PaperLib.Ideal.fittingNorm_bot_eq_bot_iff`,
  `PaperLib.Ideal.fittingNorm_span_singleton_mul_eq_mul_span`,
  `PaperLib.Ideal.fittingNorm_span_singleton_mul`, `PaperLib.Ideal.fittingNorm_mul_span_singleton`,
  `PaperLib.Ideal.fittingNorm_eq_relNorm`: projective principal evaluation, regular-element
  multiplicativity, and agreement with `Ideal.relNorm` on Dedekind domains.
- `PaperLib.Ideal.fittingNorm_adjoinRoot_X_sq_add_three_counterexample`,
  `PaperLib.Ideal.exists_fittingNorm_mul_ne_mul`: counterexample to multiplicativity on singular
  quadratic orders.

## References

* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press, Ch.
  2--3, Sections 4, 7--8, doi:10.1017/cbo9781139171762, ISBN 978-1-139-17176-2.
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Graduate Texts in Mathematics 150, Ch. 20, Section 20.2, doi:10.1007/978-1-4612-5350-1, ISBN
  978-0-387-94268-1.
* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992] (1999), Grundlehren der mathematischen
  Wissenschaften 322, Ch. I, Sections 8, 12, doi:10.1007/978-3-662-03983-0, ISBN 3-540-65399-6.

## Tags

fitting ideal, fitting ideal norm, projective determinant, projective norm, relative ideal norm,
dedekind domain, singular quadratic order
-/

public section

noncomputable section

open Function LinearMap Module TensorProduct
open scoped Polynomial nonZeroDivisors

namespace PaperLib

/-! ### Projective endomorphism cokernels and exact extensions -/

private lemma exists_free_presentation_of_projective_ker_eq_range
    {R P M'' : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Module.Finite R P] [Module.Projective R P] [AddCommGroup M''] [Module R M'']
    (φ : Module.End R P) {π : P →ₗ[R] M''} (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = LinearMap.range φ) :
    ∃ (n : ℕ) (ψ : Module.End R (Fin n → R)) (πG : (Fin n → R) →ₗ[R] M''),
      Function.Surjective πG ∧ LinearMap.ker πG = LinearMap.range ψ ∧
      ψ.det = LinearMap.projectiveDet φ := by
  obtain ⟨n, pG, sG, -, -, hpGsG⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  have hpGsG_apply (x : P) : pG (sG x) = x := congr($hpGsG x)
  have hpG : Function.Surjective pG := fun x ↦ ⟨sG x, hpGsG_apply x⟩
  let ψ : Module.End R (Fin n → R) := LinearMap.splitEnd pG sG hpGsG φ
  let πG : (Fin n → R) →ₗ[R] M'' := π ∘ₗ pG
  refine ⟨n, ψ, πG, hπ.comp hpG, ?_, ?_⟩
  · refine le_antisymm (fun x hx ↦ ?_) ?_
    · have hpGx : pG x ∈ LinearMap.range φ := hker ▸ LinearMap.mem_ker.mpr hx
      obtain ⟨w, hw⟩ := hpGx
      let y : Fin n → R := sG w + (x - sG (pG x))
      have hpGy : pG y = w := by
        simp [y, map_add, map_sub, hpGsG_apply]
      refine ⟨y, ?_⟩
      change LinearMap.splitEnd pG sG hpGsG φ y = x
      rw [LinearMap.splitEnd_apply]
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        Module.End.one_eq_id, LinearMap.id_apply, hpGy, hw]
      dsimp only [y]
      abel
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      have hcomm : pG (ψ y) = φ (pG y) := congr($(LinearMap.comp_splitEnd pG sG hpGsG φ) y)
      change π (pG (ψ y)) = 0
      rw [hcomm]
      exact LinearMap.mem_ker.mp (hker.symm ▸ LinearMap.mem_range_self φ (pG y))
  · rw [LinearMap.projectiveDet_eq_det_of_comp_eq_id pG sG hpGsG φ,
      ← LinearMap.splitEnd_apply pG sG hpGsG φ]

section ProjectiveCoker

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]

/-- Let $P$ be a finitely generated projective $R$-module and $\varphi \in \mathrm{End}_R(P)$. For
any surjective $R$-linear map $\pi : P \twoheadrightarrow M''$ with $\ker(\pi) =
\mathrm{im}(\varphi)$, the quotient $M''$ is finitely generated over $R$ and its zeroth Fitting
ideal is generated by $\det^{\mathrm{proj}}_{P/R}(\varphi)$. -/
theorem LinearMap.fittingIdeal_zero_eq_span_projectiveDet_of_ker_eq_range
    (φ : Module.End R P) {M'' : Type*} [AddCommGroup M''] [Module R M'']
    {π : P →ₗ[R] M''} (hπ : Function.Surjective π)
    (hker : LinearMap.ker π = LinearMap.range φ) :
    @TauCeti.fittingIdeal R M'' _ _ _ (Module.Finite.of_surjective π hπ) 0 =
      Ideal.span {LinearMap.projectiveDet φ} := by
  have : Module.Finite R M'' := Module.Finite.of_surjective π hπ
  obtain ⟨n, ψ, πG, hπG, hkerG, hdet⟩ :=
    exists_free_presentation_of_projective_ker_eq_range φ hπ hker
  rw [ψ.fittingIdeal_zero_eq_span_det_of_ker_eq_range hπG hkerG, hdet]

/-- The zeroth Fitting ideal of the cokernel $P / \mathrm{im}(\varphi)$ of an endomorphism
$\varphi$ of a finitely generated projective $R$-module $P$ is generated by
$\det^{\mathrm{proj}}_{P/R}(\varphi)$. -/
theorem LinearMap.fittingIdeal_coker_zero_eq_span_projectiveDet (φ : Module.End R P) :
    TauCeti.fittingIdeal R (P ⧸ LinearMap.range φ) 0 =
      Ideal.span {LinearMap.projectiveDet φ} :=
  LinearMap.fittingIdeal_zero_eq_span_projectiveDet_of_ker_eq_range φ
    (Submodule.mkQ_surjective (LinearMap.range φ)) (Submodule.ker_mkQ _)

scoped[PaperLib] attribute [simp] PaperLib.LinearMap.fittingIdeal_coker_zero_eq_span_projectiveDet

end ProjectiveCoker

section ExactProjectiveCoker

variable {R M' M M'' P : Type*} [CommRing R]
  [AddCommGroup M'] [Module R M'] [Module.Finite R M']
  [AddCommGroup M] [Module R M]
  [AddCommGroup M''] [Module R M'']
  [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]

/-- **Exact multiplicativity of $\mathrm{Fitt}_0$ against projective cokernels** (finiteness and
product formula): given an exact sequence $0 \to M' \xrightarrow{i} M \xrightarrow{q} M'' \to 0$
with $M'$ finitely generated over $R$, a finitely generated projective $R$-module $P$, an
endomorphism $\varphi \in \mathrm{End}_R(P)$, and a surjection $\pi'' : P \twoheadrightarrow M''$
with $\ker(\pi'') = \mathrm{im}(\varphi)$, both $M''$ and $M$ are finitely generated over $R$ and
$\mathrm{Fitt}_0(M) = \mathrm{Fitt}_0(M') \cdot (\det^{\mathrm{proj}}_{P/R}(\varphi)) =
\mathrm{Fitt}_0(M') \cdot \mathrm{Fitt}_0(M'')$. -/
theorem Norm.exists_finite_fittingIdeal_zero_eq_mul_of_exact
    {i : M' →ₗ[R] M} {q : M →ₗ[R] M''}
    (hi : Function.Injective i) (hiq : Function.Exact i q) (hq : Function.Surjective q)
    (φ : Module.End R P) {π'' : P →ₗ[R] M''} (hπ'' : Function.Surjective π'')
    (hker : LinearMap.ker π'' = LinearMap.range φ) :
    ∃ (hM : Module.Finite R M) (hM'' : Module.Finite R M''),
      @TauCeti.fittingIdeal R M _ _ _ hM 0 =
        TauCeti.fittingIdeal R M' 0 * Ideal.span {LinearMap.projectiveDet φ} ∧
      @TauCeti.fittingIdeal R M _ _ _ hM 0 =
        TauCeti.fittingIdeal R M' 0 * @TauCeti.fittingIdeal R M'' _ _ _ hM'' 0 := by
  have hM'' : Module.Finite R M'' := Module.Finite.of_surjective π'' hπ''
  have hM : Module.Finite R M := Module.Finite.of_exact hiq hq
  obtain ⟨n, ψ, πG, hπG, hkerG, _⟩ :=
    exists_free_presentation_of_projective_ker_eq_range φ hπ'' hker
  have hmul : TauCeti.fittingIdeal R M 0 =
      TauCeti.fittingIdeal R M' 0 * TauCeti.fittingIdeal R M'' 0 :=
    TauCeti.fittingIdeal_zero_eq_mul_of_exact_of_ker_eq_range hi hiq hq ψ hπG hkerG
  have hcoker : TauCeti.fittingIdeal R M'' 0 = Ideal.span {LinearMap.projectiveDet φ} :=
    LinearMap.fittingIdeal_zero_eq_span_projectiveDet_of_ker_eq_range φ hπ'' hker
  exact ⟨hM, hM'', hmul.trans (congrArg (TauCeti.fittingIdeal R M' 0 * ·) hcoker), hmul⟩

/-- Along a short exact sequence $0 \to M' \xrightarrow{i} M \xrightarrow{q} M'' \to 0$ of
$R$-modules with $M'$ and $M$ finitely generated and $M''$ presented as the cokernel of an
endomorphism $\varphi$ of a finitely generated projective $R$-module $P$,
$\mathrm{Fitt}_0(M) = \mathrm{Fitt}_0(M') \cdot (\det^{\mathrm{proj}}_{P/R}(\varphi))$. -/
theorem Norm.fittingIdeal_zero_eq_mul_span_projectiveDet_of_exact [Module.Finite R M]
    {i : M' →ₗ[R] M} {q : M →ₗ[R] M''}
    (hi : Function.Injective i) (hiq : Function.Exact i q) (hq : Function.Surjective q)
    (φ : Module.End R P) {π'' : P →ₗ[R] M''} (hπ'' : Function.Surjective π'')
    (hker : LinearMap.ker π'' = LinearMap.range φ) :
    TauCeti.fittingIdeal R M 0 =
      TauCeti.fittingIdeal R M' 0 * Ideal.span {LinearMap.projectiveDet φ} := by
  obtain ⟨_, _, h1, _⟩ :=
    Norm.exists_finite_fittingIdeal_zero_eq_mul_of_exact hi hiq hq φ hπ'' hker
  exact h1

/-- Along a short exact sequence $0 \to M' \xrightarrow{i} M \xrightarrow{q} M'' \to 0$ of
finitely generated $R$-modules in which $M''$ admits a presentation $P \xrightarrow{\varphi} P
\xrightarrow{\pi''} M'' \to 0$ by a finitely generated projective $R$-module $P$,
$\mathrm{Fitt}_0(M) = \mathrm{Fitt}_0(M') \cdot \mathrm{Fitt}_0(M'')$. -/
theorem Norm.fittingIdeal_zero_eq_mul_of_exact_of_projective_ker_eq_range
    [Module.Finite R M] [Module.Finite R M'']
    {i : M' →ₗ[R] M} {q : M →ₗ[R] M''}
    (hi : Function.Injective i) (hiq : Function.Exact i q) (hq : Function.Surjective q)
    (φ : Module.End R P) {π'' : P →ₗ[R] M''} (hπ'' : Function.Surjective π'')
    (hker : LinearMap.ker π'' = LinearMap.range φ) :
    TauCeti.fittingIdeal R M 0 =
      TauCeti.fittingIdeal R M' 0 * TauCeti.fittingIdeal R M'' 0 := by
  obtain ⟨_, _, _, h2⟩ :=
    Norm.exists_finite_fittingIdeal_zero_eq_mul_of_exact hi hiq hq φ hπ'' hker
  exact h2

end ExactProjectiveCoker

/-! ### Fitting ideal norm and general calculus -/

section General

variable (R : Type*) [CommRing R] {S : Type*} [CommRing S] [Algebra R S] [Module.Finite R S]

/-- Let $R$ be a commutative ring and $S$ be a commutative $R$-algebra whose underlying $R$-module
is finitely generated. The **Fitting ideal norm** $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I)$ of an
ideal $I \subseteq S$ is the zeroth Fitting ideal $\mathrm{Fitt}_0(S / I) \subseteq R$ of $S / I$
viewed as a finitely generated $R$-module by restriction of scalars. -/
noncomputable def Ideal.fittingNorm (I : Ideal S) : Ideal R :=
  TauCeti.fittingIdeal R (S ⧸ I) 0

/-- Definitional unfolding of `PaperLib.Ideal.fittingNorm` as $\mathrm{Fitt}_0^R(S / I)$. -/
theorem Ideal.fittingNorm_def (I : Ideal S) :
    Ideal.fittingNorm R I = TauCeti.fittingIdeal R (S ⧸ I) 0 := by
  rfl

/-- Over the trivial scalar extension $S = R$, the Fitting ideal norm of any ideal $I \subseteq R$
is $I$ itself. -/
theorem Ideal.fittingNorm_self (I : Ideal R) : Ideal.fittingNorm R I = I := by
  rw [Ideal.fittingNorm_def, TauCeti.fittingIdeal_quotient_zero]

/-- The Fitting ideal norm of the unit ideal $S$ is the unit ideal $R$. -/
@[simp, grind =]
theorem Ideal.fittingNorm_top : Ideal.fittingNorm R (⊤ : Ideal S) = ⊤ := by
  rw [Ideal.fittingNorm_def, TauCeti.fittingIdeal_zero_eq_top_iff]
  infer_instance

variable {R} in
/-- The Fitting ideal norm $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I)$ equals the unit ideal $R$ if and
only if $I = S$. -/
@[simp, grind =]
theorem Ideal.fittingNorm_eq_top_iff {I : Ideal S} : Ideal.fittingNorm R I = ⊤ ↔ I = ⊤ := by
  rw [Ideal.fittingNorm_def, TauCeti.fittingIdeal_zero_eq_top_iff,
    Submodule.Quotient.subsingleton_iff]

/-- The Fitting ideal norm is monotone with respect to ideal inclusion: if $I \le J$ in $S$, then
$\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) \le \mathrm{N}^{\mathrm{Fitt}}_{S/R}(J)$ in $R$. -/
@[gcongr, mono]
theorem Ideal.fittingNorm_mono {I J : Ideal S} (h : I ≤ J) :
    Ideal.fittingNorm R I ≤ Ideal.fittingNorm R J :=
  TauCeti.fittingIdeal_le_of_surjective (q := (Submodule.factor h).restrictScalars R)
    (Submodule.factor_surjective h) 0

/-- For every ideal $I \subseteq S$, the Fitting ideal norm $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I)$
is contained in the contraction $I \cap R = \iota_{R, S}^{-1}(I)$. -/
theorem Ideal.fittingNorm_le_comap (I : Ideal S) :
    Ideal.fittingNorm R I ≤ I.comap (algebraMap R S) := by
  intro r hr
  have hann : r ∈ Module.annihilator R (S ⧸ I) :=
    TauCeti.fittingIdeal_zero_le_annihilator hr
  have hzero : Ideal.Quotient.mk I (algebraMap R S r) = 0 := by
    have hsmul : r • Ideal.Quotient.mk I (1 : S) = Ideal.Quotient.mk I (r • (1 : S)) := rfl
    have h1 := Module.mem_annihilator.mp hann (Ideal.Quotient.mk I 1)
    rwa [hsmul, Algebra.smul_def, mul_one] at h1
  exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hzero)

/-- For coprime (comaximal) ideals $I, J \subseteq S$, the Fitting ideal norm of $I \cap J$ splits
as $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) \cdot \mathrm{N}^{\mathrm{Fitt}}_{S/R}(J)$. -/
theorem Ideal.fittingNorm_inf_of_isCoprime {I J : Ideal S} (h : IsCoprime I J) :
    Ideal.fittingNorm R (I ⊓ J) = Ideal.fittingNorm R I * Ideal.fittingNorm R J := by
  let eRing : (S ⧸ (I ⊓ J)) ≃+* (S ⧸ I) × (S ⧸ J) := Ideal.quotientInfEquivQuotientProd I J h
  let eLin : (S ⧸ (I ⊓ J)) ≃ₗ[R] (S ⧸ I) × (S ⧸ J) :=
    { eRing with
      map_smul' := fun r x ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        ext
        · exact Ideal.quotientInfEquivQuotientProd_fst I J h (r • s)
        · exact Ideal.quotientInfEquivQuotientProd_snd I J h (r • s) }
  rw [Ideal.fittingNorm_def, Ideal.fittingNorm_def, Ideal.fittingNorm_def,
    TauCeti.fittingIdeal_congr eLin 0, TauCeti.fittingIdeal_prod_zero]

/-- For coprime (comaximal) ideals $I, J \subseteq S$, the Fitting ideal norm is multiplicative:
$\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I J) =
\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) \cdot \mathrm{N}^{\mathrm{Fitt}}_{S/R}(J)$. -/
theorem Ideal.fittingNorm_mul_of_isCoprime {I J : Ideal S} (h : IsCoprime I J) :
    Ideal.fittingNorm R (I * J) = Ideal.fittingNorm R I * Ideal.fittingNorm R J := by
  rw [Ideal.mul_eq_inf_of_isCoprime h, Ideal.fittingNorm_inf_of_isCoprime R h]

/-- Comaximal supremum form ($I \sqcup J = \top$) of
`PaperLib.Ideal.fittingNorm_inf_of_isCoprime`. -/
theorem Ideal.fittingNorm_inf_of_sup_eq_top {I J : Ideal S} (h : I ⊔ J = ⊤) :
    Ideal.fittingNorm R (I ⊓ J) = Ideal.fittingNorm R I * Ideal.fittingNorm R J :=
  Ideal.fittingNorm_inf_of_isCoprime R (Ideal.isCoprime_iff_sup_eq.mpr h)

/-- Comaximal supremum form ($I \sqcup J = \top$) of
`PaperLib.Ideal.fittingNorm_mul_of_isCoprime`. -/
theorem Ideal.fittingNorm_mul_of_sup_eq_top {I J : Ideal S} (h : I ⊔ J = ⊤) :
    Ideal.fittingNorm R (I * J) = Ideal.fittingNorm R I * Ideal.fittingNorm R J :=
  Ideal.fittingNorm_mul_of_isCoprime R (Ideal.isCoprime_iff_sup_eq.mpr h)

variable {R} in
/-- **Isomorphism invariance of the Fitting ideal norm**: for any $R$-algebra isomorphism
$e : S \simeq_R T$ between finite commutative $R$-algebras and any ideal $I \subseteq S$,
$\mathrm{N}^{\mathrm{Fitt}}_{T/R}(e(I)) = \mathrm{N}^{\mathrm{Fitt}}_{S/R}(I)$. -/
@[simp, grind =]
theorem Ideal.fittingNorm_map_algEquiv {T : Type*} [CommRing T] [Algebra R T] [Module.Finite R T]
    (e : S ≃ₐ[R] T) (I : Ideal S) :
    Ideal.fittingNorm R (I.map e) = Ideal.fittingNorm R I := by
  let qRing : (S ⧸ I) ≃+* (T ⧸ I.map e) := Ideal.quotientEquiv I (I.map e) e.toRingEquiv rfl
  let qLin : (S ⧸ I) ≃ₗ[R] (T ⧸ I.map e) :=
    { qRing with
      map_smul' := fun r x ↦ by
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        change Ideal.Quotient.mk (I.map e) (e (r • s)) = Ideal.Quotient.mk (I.map e) (r • e s)
        rw [map_smul] }
  exact (TauCeti.fittingIdeal_congr qLin 0).symm

variable {R} in
/-- Pullback form of `PaperLib.Ideal.fittingNorm_map_algEquiv` along an $R$-algebra isomorphism
$e : S \simeq_R T$. -/
@[simp, grind =]
theorem Ideal.fittingNorm_comap_algEquiv {T : Type*} [CommRing T] [Algebra R T] [Module.Finite R T]
    (e : S ≃ₐ[R] T) (J : Ideal T) :
    Ideal.fittingNorm R (J.comap e) = Ideal.fittingNorm R J := by
  have hmap : J.comap e = J.map e.symm := (Ideal.map_symm e.toRingEquiv).symm
  rw [hmap, Ideal.fittingNorm_map_algEquiv]

/-- **Base-change naturality of the Fitting ideal norm**: for every commutative $R$-algebra $A$
and ideal $I \subseteq S$, the Fitting ideal norm over $A$ of the extended ideal
$I \cdot (A \otimes_R S)$ equals the extension $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) \cdot A$. -/
theorem Ideal.fittingNorm_baseChange (A : Type*) [CommRing A] [Algebra R A] (I : Ideal S) :
    Ideal.fittingNorm A (I.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S)) =
      (Ideal.fittingNorm R I).map (algebraMap R A) := by
  rw [Ideal.fittingNorm_def, Ideal.fittingNorm_def,
    ← TauCeti.fittingIdeal_congr
      (Algebra.TensorProduct.tensorQuotientEquiv (R := R) A S A I).toLinearEquiv 0,
    TauCeti.fittingIdeal_baseChange]

/-- **Pushout naturality of the Fitting ideal norm**: in any commutative pushout square of algebras
`Algebra.IsPushout R A S B` (`B ≃ₐ[A] A ⊗[R] S`), the Fitting ideal norm over $A$ of the extended
ideal $I \cdot B$ equals $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) \cdot A$. -/
theorem Ideal.fittingNorm_isPushout (A B : Type*) [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [Algebra S B] [IsScalarTower R A B] [IsScalarTower R S B]
    [Algebra.IsPushout R A S B] (I : Ideal S) :
    (@Ideal.fittingNorm A _ B _ _
      (Module.Finite.equiv (Algebra.IsPushout.equiv R A S B).toLinearEquiv)
      (I.map (algebraMap S B))) =
      (Ideal.fittingNorm R I).map (algebraMap R A) := by
  let e : A ⊗[R] S ≃ₐ[A] B := Algebra.IsPushout.equiv R A S B
  have : Module.Finite A B := Module.Finite.equiv e.toLinearEquiv
  have hmap : (I.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S)).map e =
      I.map (algebraMap S B) := by
    change Ideal.map e.toRingHom
        (Ideal.map (Algebra.TensorProduct.includeRight : S →ₐ[R] A ⊗[R] S).toRingHom I) =
      Ideal.map (algebraMap S B) I
    rw [Ideal.map_map]
    congr 1
    ext s
    change e ((1 : A) ⊗ₜ[R] s) = algebraMap S B s
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
  rw [← hmap, Ideal.fittingNorm_map_algEquiv, Ideal.fittingNorm_baseChange]

/-- **Localization naturality of the Fitting ideal norm**: for any multiplicative submonoid
$M \le R$ with localizations $R_M$ and $S_M$, the Fitting ideal norm over $R_M$ of $I \cdot S_M$
equals $\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) \cdot R_M$. -/
theorem Ideal.fittingNorm_localization (M : Submonoid R) (Rₘ Sₘ : Type*) [CommRing Rₘ] [CommRing Sₘ]
    [Algebra R Rₘ] [Algebra R Sₘ] [Algebra S Sₘ] [Algebra Rₘ Sₘ]
    [IsScalarTower R Rₘ Sₘ] [IsScalarTower R S Sₘ]
    [IsLocalization M Rₘ] [IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ]
    [Module.Finite Rₘ Sₘ] (I : Ideal S) :
    Ideal.fittingNorm Rₘ (I.map (algebraMap S Sₘ)) =
      (Ideal.fittingNorm R I).map (algebraMap R Rₘ) := by
  have : Algebra.IsPushout R S Rₘ Sₘ := Algebra.isPushout_of_isLocalization M Rₘ S Sₘ
  have : Algebra.IsPushout R Rₘ S Sₘ := Algebra.IsPushout.symm inferInstance
  exact Ideal.fittingNorm_isPushout R Rₘ Sₘ I

end General

/-! ### Projective principal evaluation and regular-element multiplicativity -/

section Projective

variable (R : Type*) [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

omit [Module.Finite R S] [Module.Projective R S] in
private lemma ker_mkQ_span_singleton_eq_range_lmul (x : S) :
    LinearMap.ker (((Ideal.span {x}).mkQ).restrictScalars R) =
      LinearMap.range (Algebra.lmul R S x) := by
  ext y
  simp [Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]

/-- When $S$ is finitely generated and projective over $R$, the Fitting ideal norm of any
principal ideal $(x) \subseteq S$ is the principal ideal $(\mathrm{Nm}_{S/R}(x)) \subseteq R$. -/
@[simp, grind =]
theorem Ideal.fittingNorm_span_singleton (x : S) :
    Ideal.fittingNorm R (Ideal.span {x}) = Ideal.span {Algebra.projectiveNorm R x} := by
  let π : S →ₗ[R] S ⧸ Ideal.span {x} := ((Ideal.span {x}).mkQ).restrictScalars R
  have hπ : Function.Surjective π := Submodule.mkQ_surjective (Ideal.span {x})
  have hker := ker_mkQ_span_singleton_eq_range_lmul R x
  rw [Ideal.fittingNorm_def,
    LinearMap.fittingIdeal_zero_eq_span_projectiveDet_of_ker_eq_range (Algebra.lmul R S x) hπ hker,
    ← Algebra.projectiveNorm_apply]

/-- When $S$ is finitely generated and projective over $R$, the Fitting ideal norm of the zero
ideal is $(\mathrm{Nm}_{S/R}(0))$. -/
@[simp, grind =]
theorem Ideal.fittingNorm_bot :
    Ideal.fittingNorm R (⊥ : Ideal S) = Ideal.span {Algebra.projectiveNorm R (0 : S)} := by
  have hbot : (⊥ : Ideal S) = Ideal.span {(0 : S)} := (Ideal.span_singleton_eq_bot.mpr rfl).symm
  rw [hbot, Ideal.fittingNorm_span_singleton]

variable {R} in
/-- When $S$ is finitely generated and projective over $R$, the Fitting ideal norm of the zero
ideal vanishes ($\mathrm{N}^{\mathrm{Fitt}}_{S/R}(0) = 0$) if and only if $S$ has positive stalk
rank at every prime ideal $\mathfrak{p} \in \mathrm{Spec}(R)$. -/
theorem Ideal.fittingNorm_bot_eq_bot_iff :
    Ideal.fittingNorm R (⊥ : Ideal S) = ⊥ ↔
      ∀ p : PrimeSpectrum R, 0 < Module.rankAtStalk (R := R) S p := by
  have : Module.Flat R S := Module.Flat.of_projective
  let e : (S ⧸ (⊥ : Ideal S)) ≃ₗ[R] S := (Submodule.quotEquivOfEqBot ⊥ rfl).restrictScalars R
  rw [Ideal.fittingNorm_def, TauCeti.fittingIdeal_congr e 0]
  refine ⟨fun h p ↦ ?_, TauCeti.fittingIdeal_eq_bot_of_forall_lt_rankAtStalk⟩
  have hmem : p ∈ PrimeSpectrum.zeroLocus (TauCeti.fittingIdeal R S 0 : Set R) := by
    rw [h]
    simp
  rwa [TauCeti.zeroLocus_fittingIdeal_eq_lt_rankAtStalk 0, Set.mem_ofPred_eq] at hmem

/-- **Regular-element multiplicativity of the Fitting ideal norm** (norm-span form): when $S$ is
finitely generated and projective over $R$, for every regular element $x \in S^0$ and every ideal
$I \subseteq S$,
$\mathrm{N}^{\mathrm{Fitt}}_{S/R}(x I) =
\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) \cdot (\mathrm{Nm}_{S/R}(x))$. -/
theorem Ideal.fittingNorm_span_singleton_mul_eq_mul_span {x : S} (hx : x ∈ S⁰) (I : Ideal S) :
    Ideal.fittingNorm R (Ideal.span {x} * I) =
      Ideal.fittingNorm R I * Ideal.span {Algebra.projectiveNorm R x} := by
  -- Step 1: Characterize `Ideal.span {x} * I` and build the short exact sequence
  -- `0 → S / I → S / x I → S / x S → 0`.
  have hxI_mem (t : S) : t ∈ Ideal.span {x} * I ↔ ∃ b ∈ I, x * b = t := by
    refine ⟨fun ht ↦ ?_, ?_⟩
    · have hle : Ideal.span {x} * I ≤ Submodule.map (LinearMap.mulLeft S x) I := by
        refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
        exact ⟨c * b, I.mul_mem_left c hb, (mul_assoc x c b).symm⟩
      exact hle ht
    · rintro ⟨b, hb, rfl⟩
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hb
  have hcomap : I ≤ Submodule.comap (LinearMap.mulLeft S x) (Ideal.span {x} * I) := fun b hb ↦
    Ideal.mul_mem_mul (Ideal.mem_span_singleton_self x) hb
  have hsub : Ideal.span {x} * I ≤ Ideal.span {x} :=
    Submodule.mul_le.mpr fun a ha b _ ↦ Ideal.mul_mem_right b _ ha
  let i : (S ⧸ I) →ₗ[R] (S ⧸ (Ideal.span {x} * I)) :=
    (Submodule.mapQ I (Ideal.span {x} * I) (LinearMap.mulLeft S x) hcomap).restrictScalars R
  let q : (S ⧸ (Ideal.span {x} * I)) →ₗ[R] (S ⧸ Ideal.span {x}) :=
    (Submodule.factor hsub).restrictScalars R
  -- Step 2: Verify injectivity of `i`, surjectivity of `q`, and exactness at `S / x I`.
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective I z
    rw [LinearMap.mem_ker] at hz
    have hxs : x * s ∈ Ideal.span {x} * I :=
      (Submodule.Quotient.mk_eq_zero (Ideal.span {x} * I)).mp hz
    obtain ⟨b, hb, hxb⟩ := (hxI_mem (x * s)).mp hxs
    have hdiff : (s - b) * x = 0 := by linear_combination -hxb
    have hsb : s = b := sub_eq_zero.mp (mem_nonZeroDivisors_iff_right.mp hx (s - b) hdiff)
    exact (Submodule.Quotient.mk_eq_zero I).mpr (hsb ▸ hb)
  have hq : Function.Surjective q := Submodule.factor_surjective hsub
  have hiq : Function.Exact i q := fun y ↦ by
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective (Ideal.span {x} * I) y
    refine ⟨fun hqy ↦ ?_, ?_⟩
    · have ht : t ∈ Ideal.span {x} := (Submodule.Quotient.mk_eq_zero (Ideal.span {x})).mp hqy
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp ht
      exact ⟨I.mkQ s, rfl⟩
    · rintro ⟨z, hiz⟩
      rw [← hiz]
      obtain ⟨s, rfl⟩ := Submodule.mkQ_surjective I z
      exact (Submodule.Quotient.mk_eq_zero (Ideal.span {x})).mpr
        (Ideal.mem_span_singleton.mpr ⟨s, rfl⟩)
  -- Step 3: Present `S / x S` via left multiplication by `x` and apply exact multiplicativity.
  let π'' : S →ₗ[R] S ⧸ Ideal.span {x} := ((Ideal.span {x}).mkQ).restrictScalars R
  have hπ'' : Function.Surjective π'' := Submodule.mkQ_surjective (Ideal.span {x})
  have hker := ker_mkQ_span_singleton_eq_range_lmul R x
  rw [Ideal.fittingNorm_def, Ideal.fittingNorm_def,
    Norm.fittingIdeal_zero_eq_mul_span_projectiveDet_of_exact hi hiq hq
      (Algebra.lmul R S x) hπ'' hker,
    ← Algebra.projectiveNorm_apply]

/-- **Regular-element multiplicativity of the Fitting ideal norm**: when $S$ is finitely generated
and projective over $R$, for every regular element $x \in S^0$ and every ideal $I \subseteq S$,
$\mathrm{N}^{\mathrm{Fitt}}_{S/R}(x I) =
\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) \cdot \mathrm{N}^{\mathrm{Fitt}}_{S/R}(x S)$. -/
theorem Ideal.fittingNorm_span_singleton_mul {x : S} (hx : x ∈ S⁰) (I : Ideal S) :
    Ideal.fittingNorm R (Ideal.span {x} * I) =
      Ideal.fittingNorm R I * Ideal.fittingNorm R (Ideal.span {x}) := by
  rw [Ideal.fittingNorm_span_singleton_mul_eq_mul_span R hx I, Ideal.fittingNorm_span_singleton]

/-- Right-factor form of `PaperLib.Ideal.fittingNorm_span_singleton_mul` for $x \in S^0$. -/
theorem Ideal.fittingNorm_mul_span_singleton {x : S} (hx : x ∈ S⁰) (I : Ideal S) :
    Ideal.fittingNorm R (I * Ideal.span {x}) =
      Ideal.fittingNorm R I * Ideal.fittingNorm R (Ideal.span {x}) := by
  rw [mul_comm I, Ideal.fittingNorm_span_singleton_mul R hx I]

end Projective

/-! ### Comparison with the Dedekind relative ideal norm -/

section Dedekind

variable (R : Type*) [CommRing R] [IsDedekindDomain R] {S : Type*} [CommRing S]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

/-- **Agreement of the Fitting ideal norm with the Dedekind relative ideal norm**: when $R$ and
$S$ are Dedekind domains and $S$ is finitely generated and torsion-free as an $R$-module,
$\mathrm{N}^{\mathrm{Fitt}}_{S/R}(I) = \mathrm{N}_{S/R}(I)$ for every ideal $I \subseteq S$. -/
theorem Ideal.fittingNorm_eq_relNorm (I : Ideal S) :
    Ideal.fittingNorm R I = I.relNorm R := by
  rw [← Ideal.spanNorm_eq]
  refine Ideal.eq_of_localization_maximal fun P hP ↦ ?_
  by_cases hP0 : P = ⊥
  · -- Step 1: Field case (`P = ⊥`), where the only ideals of `S` are `⊥` and `⊤`.
    subst hP0
    by_cases hI0 : I = ⊥
    · subst hI0
      have hcomap : (⊥ : Ideal S).comap (algebraMap R S) = ⊥ := by
        ext r
        simp
      have hfitt0 : Ideal.fittingNorm R (⊥ : Ideal S) = ⊥ :=
        le_bot_iff.mp ((Ideal.fittingNorm_le_comap R ⊥).trans_eq hcomap)
      rw [hfitt0, Ideal.spanNorm_bot]
    · have hItop : I = ⊤ := by
        by_contra hIne
        obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hIne
        have : M.IsPrime := hM.isPrime
        have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
        have hcomap_ne_top : M.comap (algebraMap R S) ≠ ⊤ :=
          (Ideal.comap_isPrime (algebraMap R S) M).ne_top
        have hcomap_bot : M.comap (algebraMap R S) = ⊥ :=
          (hP.eq_of_le hcomap_ne_top bot_le).symm
        have hlies : M.LiesOver (⊥ : Ideal R) := ⟨hcomap_bot.symm⟩
        have hMbot : M = ⊥ := Ideal.eq_bot_of_liesOver_bot R M
        exact hI0 (le_bot_iff.mp (hIM.trans_eq hMbot))
      subst hItop
      rw [Ideal.fittingNorm_top, Ideal.spanNorm_top]
  · -- Step 2: Nonzero maximal ideal case, localizing at `P` to reduce to a principal ideal in `Sₚ`.
    have : NeZero P := ⟨hP0⟩
    let P' := Algebra.algebraMapSubmonoid S P.primeCompl
    let Rₚ := Localization.AtPrime P
    let Sₚ := Localization P'
    have hDVR : IsDiscreteValuationRing Rₚ :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hP0 Rₚ
    have : IsPrincipalIdealRing Rₚ := inferInstance
    have : Module.Free Rₚ Sₚ := Module.free_of_finite_type_torsion_free'
    have : Module.Projective Rₚ Sₚ := Module.Projective.of_free
    rw [← Ideal.fittingNorm_localization R P.primeCompl Rₚ Sₚ I,
      ← Ideal.spanIntNorm_localization R I P.primeCompl P.primeCompl_le_nonZeroDivisors Sₚ,
      ← (I.map (algebraMap S Sₚ)).span_singleton_generator,
      Ideal.fittingNorm_span_singleton, Ideal.spanNorm_singleton, Algebra.projectiveNorm_eq_norm,
      Algebra.intNorm_eq_norm]

end Dedekind

/-! ### Failure of multiplicativity on singular quadratic orders -/

section SingularCounterexample

/-- Finite `ℤ`-module structure on the quadratic order `ℤ[X] / (X^2 + 3)`. -/
local instance instModuleFiniteAdjoinRootXSqAddThree :
    Module.Finite ℤ (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) :=
  (Polynomial.monic_X_pow_add_C (3 : ℤ) two_ne_zero :
    (Polynomial.X ^ 2 + 3 : ℤ[X]).Monic).finite_adjoinRoot

/-- Free `ℤ`-module structure on the quadratic order `ℤ[X] / (X^2 + 3)`. -/
local instance instModuleFreeAdjoinRootXSqAddThree :
    Module.Free ℤ (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) :=
  (Polynomial.monic_X_pow_add_C (3 : ℤ) two_ne_zero :
    (Polynomial.X ^ 2 + 3 : ℤ[X]).Monic).free_adjoinRoot

private lemma root_X_sq_add_three_sq :
    (AdjoinRoot.root (Polynomial.X ^ 2 + 3 : ℤ[X])) ^ 2 = -3 := by
  have hroot := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 3 : ℤ[X])
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_ofNat] at hroot
  linear_combination hroot

private lemma adjoinRoot_X_sq_add_three_decomp
    (s : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) :
    ∃ a b : ℤ, s = (a : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) +
      (b : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) *
        AdjoinRoot.root (Polynomial.X ^ 2 + 3 : ℤ[X]) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective s
  induction p using Polynomial.induction_on with
  | C a =>
    exact ⟨a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a₁, b₁, h₁⟩ := hp
    obtain ⟨a₂, b₂, h₂⟩ := hq
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    rw [map_add, h₁, h₂]
    push_cast
    ring
  | monomial n c ih =>
    have hstep : AdjoinRoot.mk (Polynomial.X ^ 2 + 3 : ℤ[X])
        (Polynomial.C c * Polynomial.X ^ (n + 1)) =
        AdjoinRoot.mk (Polynomial.X ^ 2 + 3 : ℤ[X]) (Polynomial.C c * Polynomial.X ^ n) *
          AdjoinRoot.root (Polynomial.X ^ 2 + 3 : ℤ[X]) := by
      rw [pow_succ Polynomial.X n, ← mul_assoc, map_mul, AdjoinRoot.mk_X]
    obtain ⟨a, b, hab⟩ := ih
    refine ⟨-3 * b, a, ?_⟩
    rw [hstep, hab]
    push_cast
    linear_combination (b : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) * root_X_sq_add_three_sq

private lemma fittingNorm_adjoinRoot_X_sq_add_three_singular_maximal :
    let ω : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]) :=
      AdjoinRoot.root (Polynomial.X ^ 2 + 3 : ℤ[X])
    Ideal.fittingNorm ℤ
        (Ideal.span {(2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])), 1 + ω}) =
      Ideal.span {(2 : ℤ)} := by
  dsimp only
  let ω : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]) :=
    AdjoinRoot.root (Polynomial.X ^ 2 + 3 : ℤ[X])
  let 𝔪 : Ideal (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) :=
    Ideal.span {(2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])), 1 + ω}
  let Q := ℤ ⧸ Ideal.span {(2 : ℤ)}
  let q : ℤ →+* Q := Ideal.Quotient.mk (Ideal.span {(2 : ℤ)})
  -- Step 1: Build the surjective evaluation homomorphism `φ : ℤ[X]/(X^2 + 3) →ₐ[ℤ] ℤ/2ℤ`
  -- sending `ω ↦ 1 mod 2`.
  have hq_root : Polynomial.eval₂ q (q 1) (Polynomial.X ^ 2 + 3 : ℤ[X]) = 0 := by
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_ofNat]
    change q 1 ^ 2 + q 3 = 0
    rw [← map_pow, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩)
  let φ : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]) →ₐ[ℤ] Q :=
    { AdjoinRoot.lift q (q 1) hq_root with
      commutes' := fun r ↦ AdjoinRoot.lift_of hq_root }
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    obtain ⟨n, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨algebraMap ℤ _ n, AdjoinRoot.lift_of hq_root⟩
  -- Step 2: Identify `ker φ = 𝔪` and conclude `N^{Fitt}(𝔪) = Fitt₀(ℤ/2ℤ) = 2ℤ`.
  have hker : RingHom.ker φ.toRingHom = 𝔪 := by
    refine le_antisymm (fun s hs ↦ ?_) (Ideal.span_le.mpr ?_)
    · obtain ⟨a, b, rfl⟩ := adjoinRoot_X_sq_add_three_decomp s
      have hφs : φ ((a : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) + (b : _) * ω) =
          q (a - b) := by
        have ha : φ (a : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) = q a := by simp
        have hb : φ (b : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) = q b := by simp
        have hω_im : φ ω = q 1 := AdjoinRoot.lift_root hq_root
        rw [map_add, map_mul, ha, hb, hω_im, map_one, mul_one, ← map_add]
        have h2q : q (2 * b) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b, rfl⟩)
        have hadd : q (a - b) + q (2 * b) = q (a + b) := by
          rw [← map_add]
          congr 1
          ring
        rw [h2q, add_zero] at hadd
        exact hadd.symm
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφs,
        Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hs
      obtain ⟨k, hk⟩ := hs
      have hdecomp :
          (a : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) + (b : _) * ω =
            (k : _) * 2 + (b : _) * (1 + ω) := by
        have ha_eq : a = 2 * k + b := by omega
        subst ha_eq
        push_cast
        ring
      rw [hdecomp]
      exact add_mem (𝔪.mul_mem_left _ (Ideal.subset_span (by simp)))
        (𝔪.mul_mem_left _ (Ideal.subset_span (by simp)))
    · rintro x hx
      have hx' : x = 2 ∨ x = 1 + ω := by simpa using hx
      rcases hx' with rfl | rfl
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have h2 : φ (2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) = q 2 := by
          rw [map_ofNat, map_ofNat]
        rw [h2]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self 2)
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_add, map_one]
        have hω_im : φ ω = q 1 := AdjoinRoot.lift_root hq_root
        rw [hω_im]
        change q 1 + q 1 = 0
        rw [← map_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr ⟨1, by norm_num⟩)
  let eAlg : (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]) ⧸ 𝔪) ≃ₐ[ℤ] Q :=
    (Ideal.quotientEquivAlgOfEq ℤ hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hφ_surj)
  rw [Ideal.fittingNorm_def, TauCeti.fittingIdeal_congr eAlg.toLinearEquiv 0,
    TauCeti.fittingIdeal_quotient_zero]

/-- **Failure of multiplicativity of the Fitting ideal norm on singular quadratic orders**: over
$S = \mathbb{Z}[X] / (X^2 + 3)$ with $\omega = \overline{X}$ and singular maximal ideal
$\mathfrak{m} = (2, 1 + \omega)$, $S$ is free of rank $2$ over $\mathbb{Z}$,
$\mathfrak{m}^2 = 2 \mathfrak{m}$, $\mathrm{Nm}_{S/\mathbb{Z}}(2) = 4$, and
$\mathrm{N}^{\mathrm{Fitt}}_{S/\mathbb{Z}}(\mathfrak{m}) = 2\mathbb{Z}$, while
$\mathrm{N}^{\mathrm{Fitt}}_{S/\mathbb{Z}}(\mathfrak{m}^2) = 8\mathbb{Z} \ne 4\mathbb{Z} =
\mathrm{N}^{\mathrm{Fitt}}_{S/\mathbb{Z}}(\mathfrak{m})^2$ and $\mathfrak{m}$ is non-principal. -/
theorem Ideal.fittingNorm_adjoinRoot_X_sq_add_three_counterexample :
    let ω : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]) :=
      AdjoinRoot.root (Polynomial.X ^ 2 + 3 : ℤ[X])
    let 𝔪 : Ideal (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) :=
      Ideal.span {(2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])), 1 + ω}
    Module.Free ℤ (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) ∧
      Module.finrank ℤ (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) = 2 ∧
      𝔪 ^ 2 = Ideal.span {(2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]))} * 𝔪 ∧
      Algebra.projectiveNorm ℤ (2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) = 4 ∧
      Ideal.fittingNorm ℤ 𝔪 = Ideal.span {(2 : ℤ)} ∧
      Ideal.fittingNorm ℤ (𝔪 ^ 2) = Ideal.span {(8 : ℤ)} ∧
      Ideal.fittingNorm ℤ 𝔪 ^ 2 = Ideal.span {(4 : ℤ)} ∧
      Ideal.fittingNorm ℤ (𝔪 ^ 2) ≠ Ideal.fittingNorm ℤ 𝔪 ^ 2 ∧
      ¬ 𝔪.IsPrincipal := by
  dsimp only
  let ω : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]) :=
    AdjoinRoot.root (Polynomial.X ^ 2 + 3 : ℤ[X])
  let 𝔪 : Ideal (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) :=
    Ideal.span {(2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])), 1 + ω}
  -- Step 1: Compute the `ℤ`-rank of `S`, establish `𝔪 ^ 2 = 2 * 𝔪`, and evaluate `Nm(2) = 4`.
  have hdeg : (Polynomial.X ^ 2 + 3 : ℤ[X]).natDegree = 2 := by
    change (Polynomial.X ^ 2 + Polynomial.C (3 : ℤ)).natDegree = 2
    exact Polynomial.natDegree_X_pow_add_C
  have hfinrank : Module.finrank ℤ (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) = 2 := by
    have hf : (Polynomial.X ^ 2 + 3 : ℤ[X]).Monic :=
      Polynomial.monic_X_pow_add_C (3 : ℤ) two_ne_zero
    let pb := AdjoinRoot.powerBasis' hf
    rw [pb.finrank]
    exact hdeg
  have hmsq : 𝔪 ^ 2 = Ideal.span {(2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]))} * 𝔪 := by
    refine le_antisymm ?_ ?_
    · rw [sq 𝔪, Ideal.span_mul_span]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [SetLike.mem_coe]
      change a * b ∈ Ideal.span {(2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]))} * 𝔪
      have ha' : a = 2 ∨ a = 1 + ω := by simpa using ha
      have hb' : b = 2 ∨ b = 1 + ω := by simpa using hb
      rcases ha' with rfl | rfl
      · exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self 2) (Ideal.subset_span hb)
      · rcases hb' with rfl | rfl
        · rw [mul_comm (1 + ω) 2]
          exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self 2) (Ideal.subset_span ha)
        · have h1w : (1 + ω) * (1 + ω) =
              (2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) * (1 + ω) - 2 * 2 := by
            dsimp only [ω]
            linear_combination root_X_sq_add_three_sq
          rw [h1w]
          exact sub_mem
            (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self 2) (Ideal.subset_span ha))
            (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self 2)
              (Ideal.subset_span (by simp)))
    · rw [sq 𝔪]
      exact Ideal.mul_mono_left (Ideal.span_mono (by simp))
  have hnorm2 : Algebra.projectiveNorm ℤ (2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) = 4 := by
    have h2 : (2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) =
        algebraMap ℤ (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) 2 :=
      (map_ofNat (algebraMap ℤ (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]))) 2).symm
    rw [Algebra.projectiveNorm_eq_norm, h2, Algebra.norm_algebraMap, hfinrank]
    norm_num
  have h2reg : (2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) ∈
      (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]))⁰ := by
    rw [mem_nonZeroDivisors_iff_right]
    intro y hy
    have hsmul : (2 : ℤ) • y = 0 := by
      rw [Algebra.smul_def, map_ofNat, mul_comm]
      exact hy
    exact (smul_eq_zero.mp hsmul).resolve_left (by omega)
  -- Step 2: Evaluate `N^{Fitt}(𝔪) = 2ℤ` and `N^{Fitt}(𝔪 ^ 2) = 8ℤ ≠ 4ℤ = N^{Fitt}(𝔪) ^ 2`.
  have hfitt_m : Ideal.fittingNorm ℤ 𝔪 = Ideal.span {(2 : ℤ)} :=
    fittingNorm_adjoinRoot_X_sq_add_three_singular_maximal
  have hfitt_msq : Ideal.fittingNorm ℤ (𝔪 ^ 2) = Ideal.span {(8 : ℤ)} := by
    rw [hmsq, Ideal.fittingNorm_span_singleton_mul_eq_mul_span ℤ h2reg 𝔪, hfitt_m, hnorm2,
      Ideal.span_singleton_mul_span_singleton]
    norm_num
  have hfitt_sq : Ideal.fittingNorm ℤ 𝔪 ^ 2 = Ideal.span {(4 : ℤ)} := by
    rw [hfitt_m, Ideal.span_singleton_pow]
    norm_num
  have hne : Ideal.fittingNorm ℤ (𝔪 ^ 2) ≠ Ideal.fittingNorm ℤ 𝔪 ^ 2 := by
    rw [hfitt_msq, hfitt_sq]
    intro heq
    have h4 : (4 : ℤ) ∈ Ideal.span {(8 : ℤ)} := heq ▸ Ideal.mem_span_singleton_self 4
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h4
    omega
  -- Step 3: Deduce non-principality of `𝔪` from failure of norm multiplicativity.
  have hnot_princ : ¬ 𝔪.IsPrincipal := by
    rintro ⟨⟨g, hg⟩⟩
    have hpeq : Ideal.fittingNorm ℤ (𝔪 ^ 2) = Ideal.fittingNorm ℤ 𝔪 ^ 2 := by
      have h𝔪 : 𝔪 = Ideal.span {g} := hg
      rw [h𝔪, Ideal.span_singleton_pow, Ideal.fittingNorm_span_singleton,
        Ideal.fittingNorm_span_singleton, Ideal.span_singleton_pow, map_pow]
    exact hne hpeq
  exact ⟨inferInstance, hfinrank, hmsq, hnorm2, hfitt_m, hfitt_msq, hfitt_sq, hne, hnot_princ⟩

/-- Non-principal ideals of finite free commutative algebras over principal ideal domains need not
satisfy multiplicativity of `PaperLib.Ideal.fittingNorm`: over $S = \mathbb{Z}[X] / (X^2 + 3)$,
there exist non-principal ideals $I, J \subseteq S$ with
$\mathrm{N}^{\mathrm{Fitt}}_{S/\mathbb{Z}}(I J) \ne
\mathrm{N}^{\mathrm{Fitt}}_{S/\mathbb{Z}}(I) \cdot
\mathrm{N}^{\mathrm{Fitt}}_{S/\mathbb{Z}}(J)$. -/
theorem Ideal.exists_fittingNorm_mul_ne_mul :
    ∃ I J : Ideal (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])),
      ¬ I.IsPrincipal ∧ ¬ J.IsPrincipal ∧
        Ideal.fittingNorm ℤ (I * J) ≠ Ideal.fittingNorm ℤ I * Ideal.fittingNorm ℤ J := by
  obtain ⟨_, _, _, _, _, _, _, hne, hnot_princ⟩ :=
    Ideal.fittingNorm_adjoinRoot_X_sq_add_three_counterexample
  let ω : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X]) :=
    AdjoinRoot.root (Polynomial.X ^ 2 + 3 : ℤ[X])
  let 𝔪 : Ideal (AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])) :=
    Ideal.span {(2 : AdjoinRoot (Polynomial.X ^ 2 + 3 : ℤ[X])), 1 + ω}
  refine ⟨𝔪, 𝔪, hnot_princ, hnot_princ, ?_⟩
  rwa [← sq 𝔪, ← sq (Ideal.fittingNorm ℤ 𝔪)]

end SingularCounterexample

end PaperLib

end
