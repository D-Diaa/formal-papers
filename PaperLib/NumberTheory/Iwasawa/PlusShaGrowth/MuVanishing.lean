/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.Iwasawa.PlusShaGrowth.MuBase
public import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
public import TauCeti.RingTheory.Iwasawa.VerticalBlock

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.NumberTheory.Multiplicity
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Weierstrass.Charpoly
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Bounded Mod-$\varpi$ Coinvariant Rank, Linear Tower Growth, and Sharpness for $\mu = 0$

Building atop `PaperLib.NumberTheory.Iwasawa.PlusShaGrowth.MuBase` and
`PaperLib.NumberTheory.Iwasawa.GrowthFormula`, this module develops the quantitative
$\mathbb{Z}_p$-tower consequences, converse growth criteria, concrete
$\mathbb{Z}_p\llbracket X \rrbracket$ realizations, and $\mu > 0$ sharpness counterexamples for
vanishing Iwasawa $\mu$-invariants over a complete mixed-characteristic $(0, p)$ discrete valuation
ring $\mathcal{O}$ with uniformizer $\varpi$ and finite residue field $k = \mathcal{O} / (\varpi)$
of cardinality $q = \lvert k \rvert$:

1. **Uniformly bounded mod-$\varpi$ coinvariant rank and stabilization**:
   defining `modUniformizerRank O M = finrank (O ⧸ maximalIdeal O) (M ⧸ maximalIdeal O • ⊤)` and
   `ModCoinvariant p O ϖ n M = QuotSMulTop (C ϖ) (QuotSMulTop (omegaSeries p O n) M)`, we prove that
   when $\mu_{\mathcal{O}}(M) = 0$ on a finitely generated torsion
   $\mathcal{O}\llbracket X \rrbracket$-module $M$,
   $\lambda_{\mathcal{O}}(M) \le r_{\mathfrak{m}}(M)$, every level-$n$ quotient
   `ModCoinvariant p O ϖ n M` is finite of cardinality dividing $q^{r_{\mathfrak{m}}(M)}$ (hence
   $\le q^{r_{\mathfrak{m}}(M)}$ uniformly in $n$), is monotone in $n$, and stabilizes to
   $q^{r_{\mathfrak{m}}(M)}$ for all $n$ with $p^n \ge r_{\mathfrak{m}}(M)$. Conversely, uniform
   boundedness of `ModCoinvariant p O ϖ n M` forces $\mu_{\mathcal{O}}(M) = 0$.
2. **Pure linear growth in relative-norm and coinvariant towers**:
   defining `linearGrowthSlope p O M = ramificationIndex p O * lambdaInvariant O M`, we establish
   the general $p$-adic valuation formula for relative norm quotients $M / \nu_{p, n_0, n} M$, prove
   that $\mu_{\mathcal{O}}(M) = 0$ eliminates the exponential $p^n$ term identically in both
   $M / \nu_{p, n_0, n} M$ and $M / \omega_{p, n} M$, and prove that linear $O(n)$ growth of
   $v_p(\lvert M / \omega_{p, n} M \rvert)$ is equivalent to $\mu_{\mathcal{O}}(M) = 0$.
3. **Concrete $\mathbb{Z}_p\llbracket X \rrbracket$ witnesses and $\mu > 0$ sharpness**:
   explicit standard-Lean-axioms realizations on the irreducible cubic Eisenstein module
   $\mathbb{Z}_p\llbracket X \rrbracket / (X^3 - p)$, the split horizontal module
   $(\mathbb{Z}_p\llbracket X \rrbracket / (X - p))^3$, and its pseudo-null perturbation by
   $\mathbb{Z}_p\llbracket X \rrbracket / (p, X)$, paired with the vertical counterexample
   $V = \mathbb{Z}_p\llbracket X \rrbracket / (p)$ having $\mu_{\mathbb{Z}_p}(V) = 1 > 0$,
   $V / p V \simeq \mathbb{F}_p\llbracket X \rrbracket$ infinite, and
   $\lvert V / \omega_{p, n} V \rvert = p^{p^n}$.

## References

* B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number
  fields*, Ann. of Math. (2) **109** (1979), 377–395.
* A. Wiles, *The Iwasawa conjecture for totally real fields*, Ann. of Math. (2) **131** (1990),
  493–540.
* R. Greenberg, *Iwasawa theory for elliptic curves*, Arithmetic Theory of Elliptic Curves,
  Lecture Notes in Mathematics, vol. 1716, Springer, 1999, §§3–4.
* L. C. Washington, *Introduction to Cyclotomic Fields*, second edition, Graduate Texts in
  Mathematics, vol. 83, Springer, 1997, Chapter 13.
-/

public section
open scoped PaperLib.Iwasawa.PlusShaGrowth.MuBase

open IsLocalRing Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries TensorProduct

namespace PaperLib.Iwasawa.PlusShaGrowth.MuVanishing

/-! ### 1. Uniformly Bounded Mod-$\varpi$ Coinvariant Rank Along the $\mathbb{Z}_p$-Tower -/

section BoundedModUniformizerRank

/-- The mod-$\mathfrak{m}$ rank $\dim_k(M / \mathfrak{m} M) \in \mathbb{N}$ of an
$\mathcal{O}$-module $M$ over a local commutative ring $(\mathcal{O}, \mathfrak{m})$ with residue
field $k = \mathcal{O} / \mathfrak{m}$. -/
@[expose]
noncomputable def modUniformizerRank (O : Type*) [CommRing O] [IsLocalRing O] (M : Type*)
    [AddCommGroup M] [Module O M] : ℕ :=
  Module.finrank (O ⧸ maximalIdeal O) (M ⧸ (maximalIdeal O) • (⊤ : Submodule O M))

/-- Definitional expansion of `modUniformizerRank`. -/
theorem modUniformizerRank_def (O : Type*) [CommRing O] [IsLocalRing O] (M : Type*)
    [AddCommGroup M] [Module O M] :
    modUniformizerRank O M =
      Module.finrank (O ⧸ maximalIdeal O) (M ⧸ (maximalIdeal O) • (⊤ : Submodule O M)) :=
  (rfl)

/-- On a trivial $\mathcal{O}$-module, `modUniformizerRank O M` evaluates to `0`. -/
@[scoped simp]
theorem modUniformizerRank_of_subsingleton (O : Type*) [CommRing O] [IsLocalRing O] (M : Type*)
    [AddCommGroup M] [Module O M] [Subsingleton M] : modUniformizerRank O M = 0 := by
  rw [modUniformizerRank_def]
  exact Module.finrank_zero_of_subsingleton (R := O ⧸ maximalIdeal O)
    (M := M ⧸ (maximalIdeal O) • (⊤ : Submodule O M))

/-- The level-$n$ mod-$\varpi$ coinvariant quotient
$(M / \omega_{p, n} M) / \varpi(M / \omega_{p, n} M)$ of an
$\mathcal{O}\llbracket X \rrbracket$-module $M$. -/
abbrev ModCoinvariant (p : ℕ) (O : Type*) [CommRing O] (ϖ : O) (n : ℕ) (M : Type*)
    [AddCommGroup M] [Module O⟦X⟧ M] : Type _ :=
  QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) (QuotSMulTop (Iwasawa.omegaSeries p O n) M)

private lemma natCard_dvd_of_surjective_linearMap {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] {f : V →ₗ[R] W}
    (hf : Function.Surjective f) : Nat.card W ∣ Nat.card V := by
  have hcard := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker f)
  rw [Nat.card_congr (f.quotKerEquivOfSurjective hf).toEquiv] at hcard
  exact ⟨Nat.card (LinearMap.ker f), by rw [hcard, mul_comm]⟩

private noncomputable def modMaximalEquivQuotSMulTop {O P : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup P] [Module O P] {ϖ : O} (hϖ : Irreducible ϖ) :
    (P ⧸ (maximalIdeal O) • (⊤ : Submodule O P)) ≃ₗ[O] QuotSMulTop ϖ P :=
  Submodule.quotEquivOfEq _ _ (by rw [hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul])

private noncomputable def modMaximalEquivQuotSMulTopC {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M] [Module O⟦X⟧ M]
    [IsScalarTower O O⟦X⟧ M] {ϖ : O} (hϖ : Irreducible ϖ) :
    (M ⧸ (maximalIdeal O) • (⊤ : Submodule O M)) ≃ₗ[O]
      QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M :=
  modMaximalEquivQuotSMulTop hϖ ≪≫ₗ (QuotSMulTop.restrictScalarsEquiv (A := O⟦X⟧) ϖ).symm

private lemma natCard_modMaximal_eq_pow {O P : Type*} [CommRing O] [IsLocalRing O]
    [Finite (ResidueField O)] [AddCommGroup P] [Module O P]
    [Finite (P ⧸ (maximalIdeal O) • (⊤ : Submodule O P))] :
    Nat.card (P ⧸ (maximalIdeal O) • (⊤ : Submodule O P)) =
      Nat.card (ResidueField O) ^ modUniformizerRank O P := by
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field (maximalIdeal O)
  have : Finite (O ⧸ maximalIdeal O) := by
    change Finite (ResidueField O)
    infer_instance
  have : Module.Finite (O ⧸ maximalIdeal O) (P ⧸ (maximalIdeal O) • (⊤ : Submodule O P)) :=
    Module.Finite.of_finite
  let b := Module.finBasis (O ⧸ maximalIdeal O) (P ⧸ (maximalIdeal O) • (⊤ : Submodule O P))
  rw [modUniformizerRank_def, Nat.card_congr b.equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin]
  rfl

private lemma finite_modMaximal_of_module_finite {O P : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] [AddCommGroup P] [Module O P]
    [Module.Finite O P] : Finite (P ⧸ (maximalIdeal O) • (⊤ : Submodule O P)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : Module.Finite (O ⧸ Ideal.span {ϖ}) (QuotSMulTop ϖ P) :=
    Module.Finite.of_restrictScalars_finite O _ _
  have : Finite (O ⧸ Ideal.span {ϖ}) := by
    rw [← hϖ.maximalIdeal_eq]
    change Finite (ResidueField O)
    infer_instance
  have : Finite (QuotSMulTop ϖ P) := Module.finite_of_finite (O ⧸ Ideal.span {ϖ})
  exact Finite.of_equiv _ (modMaximalEquivQuotSMulTop (P := P) hϖ).symm.toEquiv

/-- Over a discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$ and finite residue field
$k$ of cardinality $q$, if $M / \varpi M$ is finite then
$\lvert M / \varpi M \rvert = q^{r_{\mathfrak{m}}(M)}$. -/
theorem natCard_quotSMulTop_C_eq_pow_modUniformizerRank {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] [AddCommGroup M] [Module O M]
    [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] {ϖ : O} (hϖ : Irreducible ϖ)
    [Finite (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M)] :
    Nat.card (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M) =
      Nat.card (ResidueField O) ^ modUniformizerRank O M := by
  let e := modMaximalEquivQuotSMulTopC (M := M) hϖ
  have : Finite (M ⧸ (maximalIdeal O) • (⊤ : Submodule O M)) := Finite.of_equiv _ e.symm.toEquiv
  rw [← Nat.card_congr e.toEquiv, natCard_modMaximal_eq_pow]

/-- For a finite free $\mathcal{O}$-module $M$ over a discrete valuation ring $\mathcal{O}$ with
finite residue field, `modUniformizerRank O M` equals `Module.finrank O M`. -/
theorem modUniformizerRank_eq_finrank_of_free {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] [AddCommGroup M] [Module O M]
    [Module.Free O M] [Module.Finite O M] :
    modUniformizerRank O M = Module.finrank O M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : Finite (M ⧸ (maximalIdeal O) • (⊤ : Submodule O M)) := finite_modMaximal_of_module_finite
  have hcard1 : Nat.card (QuotSMulTop ϖ M) =
      Nat.card (ResidueField O) ^ modUniformizerRank O M := by
    rw [← Nat.card_congr (modMaximalEquivQuotSMulTop (P := M) hϖ).toEquiv,
      natCard_modMaximal_eq_pow]
  have hcard2 : Nat.card (QuotSMulTop ϖ M) = Nat.card (ResidueField O) ^ Module.finrank O M := by
    rw [QuotSMulTop.natCard_eq_pow_finrank ϖ M, ← hϖ.maximalIdeal_eq]
    rfl
  exact Nat.pow_right_injective (Finite.one_lt_card (α := ResidueField O))
    (hcard1.symm.trans hcard2)

/-- For a product $M \times N$ of finitely generated $\mathcal{O}$-modules over a discrete
valuation ring $\mathcal{O}$ with finite residue field, `modUniformizerRank` is additive. -/
@[scoped simp]
theorem modUniformizerRank_prod {O M N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] [AddCommGroup M] [Module O M]
    [Module.Finite O M] [AddCommGroup N] [Module O N] [Module.Finite O N] :
    modUniformizerRank O (M × N) = modUniformizerRank O M + modUniformizerRank O N := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : Finite (M ⧸ (maximalIdeal O) • (⊤ : Submodule O M)) := finite_modMaximal_of_module_finite
  have : Finite (N ⧸ (maximalIdeal O) • (⊤ : Submodule O N)) := finite_modMaximal_of_module_finite
  have : Finite ((M × N) ⧸ (maximalIdeal O) • (⊤ : Submodule O (M × N))) :=
    finite_modMaximal_of_module_finite
  let eProd : QuotSMulTop ϖ (M × N) ≃ₗ[O] QuotSMulTop ϖ M × QuotSMulTop ϖ N :=
    QuotSMulTop.equivQuotTensor ϖ (M × N) ≪≫ₗ
      TensorProduct.prodRight O O (O ⧸ Ideal.span {ϖ}) M N ≪≫ₗ
      (QuotSMulTop.equivQuotTensor ϖ M).symm.prodCongr (QuotSMulTop.equivQuotTensor ϖ N).symm
  let eTot := modMaximalEquivQuotSMulTop (P := M × N) hϖ ≪≫ₗ eProd ≪≫ₗ
    (modMaximalEquivQuotSMulTop (P := M) hϖ).symm.prodCongr
      (modMaximalEquivQuotSMulTop (P := N) hϖ).symm
  have hMN := natCard_modMaximal_eq_pow (O := O) (P := M × N)
  rw [Nat.card_congr eTot.toEquiv, Nat.card_prod, natCard_modMaximal_eq_pow,
    natCard_modMaximal_eq_pow, ← pow_add] at hMN
  exact Nat.pow_right_injective (Finite.one_lt_card (α := ResidueField O)) hMN.symm

/-- **Lower bound $\lambda_{\mathcal{O}}(M) \le r_{\mathfrak{m}}(M)$ under
$\mu_{\mathcal{O}}(M) = 0$.** Over a complete discrete valuation ring $\mathcal{O}$ with finite
residue field, any finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$ with
$\mu_{\mathcal{O}}(M) = 0$ satisfies
$\lambda_{\mathcal{O}}(M) \le \mathrm{modUniformizerRank}(\mathcal{O}, M)$. -/
theorem lambdaInvariant_le_modUniformizerRank {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    TauCeti.Iwasawa.lambdaInvariant O M ≤ modUniformizerRank O M := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : Module.Finite O M := (MuBase.muInvariant_eq_zero_iff_module_finite (M := M) hM).mp hμ
  have : Finite (M ⧸ (maximalIdeal O) • (⊤ : Submodule O M)) := finite_modMaximal_of_module_finite
  obtain ⟨_, ⟨eSplit⟩⟩ := MuBase.exists_linearEquiv_torsion_prod_fin_of_muInvariant_eq_zero hM hμ
  set l := TauCeti.Iwasawa.lambdaInvariant O M
  let proj : M →ₗ[O] (Fin l → O) :=
    LinearMap.snd O (Submodule.torsion O M) (Fin l → O) ∘ₗ eSplit.toLinearMap
  have hproj_surj : Function.Surjective proj := Prod.snd_surjective.comp eSplit.surjective
  have hmap_surj := Ideal.mapQSMulTop_surjective (maximalIdeal O) hproj_surj
  have hle := Nat.card_le_card_of_surjective _ hmap_surj
  have hcardF : Nat.card ((Fin l → O) ⧸ (maximalIdeal O) • (⊤ : Submodule O (Fin l → O))) =
      Nat.card (ResidueField O) ^ l := by
    rw [Nat.card_congr (modMaximalEquivQuotSMulTop (P := Fin l → O) hϖ).toEquiv,
      QuotSMulTop.natCard_eq_pow_finrank ϖ (Fin l → O), Module.finrank_fin_fun,
      ← hϖ.maximalIdeal_eq]
    rfl
  rw [hcardF, natCard_modMaximal_eq_pow] at hle
  exact (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := ResidueField O))).mp hle

private lemma X_pow_smul_quotSMulTop_C_eq_zero {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [AddCommGroup M] [Module O M]
    [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] {ϖ : O} (hϖ : Irreducible ϖ)
    [Finite (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M)]
    (v : QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M) :
    ((PowerSeries.X : O⟦X⟧) ^ modUniformizerRank O M) • v = 0 := by
  let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field (maximalIdeal O)
  let V := QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M
  let W := M ⧸ (maximalIdeal O) • (⊤ : Submodule O M)
  let e := modMaximalEquivQuotSMulTopC (M := M) hϖ
  have : Finite W := Finite.of_equiv _ e.symm.toEquiv
  have : FiniteDimensional (O ⧸ maximalIdeal O) W := Module.Finite.of_finite
  set d := modUniformizerRank O M
  let xEndO : W →ₗ[O] W :=
    e.symm.toLinearMap ∘ₗ
      (LinearMap.lsmul O⟦X⟧ V (PowerSeries.X : O⟦X⟧)).restrictScalars O ∘ₗ e.toLinearMap
  let xEnd : W →ₗ[O ⧸ maximalIdeal O] W :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective xEndO
  let G : ℕ → Submodule (O ⧸ maximalIdeal O) W := fun j ↦ LinearMap.range (xEnd ^ j)
  have hG_anti : ∀ j, G (j + 1) ≤ G j := by
    rintro j _ ⟨z, rfl⟩
    exact ⟨xEnd z, by rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]⟩
  have hexists_eq : ∃ j ≤ d, G (j + 1) = G j := by
    by_contra! hne
    have hlt_rk : ∀ j ≤ d,
        Module.finrank (O ⧸ maximalIdeal O) (G (j + 1)) <
          Module.finrank (O ⧸ maximalIdeal O) (G j) :=
      fun j hj ↦ Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hG_anti j) (hne j hj))
    have hsum_le : ∀ j ≤ d + 1,
        Module.finrank (O ⧸ maximalIdeal O) (G j) + j ≤
          Module.finrank (O ⧸ maximalIdeal O) W := by
      intro j hj
      induction j with
      | zero =>
        rw [add_zero]
        exact Submodule.finrank_le (G 0)
      | succ j ih =>
        have hstep := hlt_rk j (by omega)
        have hprev := ih (by omega)
        omega
    have hbad := hsum_le (d + 1) le_rfl
    change Module.finrank (O ⧸ maximalIdeal O) (G (d + 1)) + (d + 1) ≤ d at hbad
    omega
  obtain ⟨j, hj, hGj⟩ := hexists_eq
  have hxEnd1 : ∀ w : W, e (xEnd w) = (PowerSeries.X : O⟦X⟧) • e w :=
    fun _ ↦ e.apply_symm_apply _
  have hxEnd_pow : ∀ (k : ℕ) (w : W), e ((xEnd ^ k) w) = ((PowerSeries.X : O⟦X⟧) ^ k) • e w := by
    intro k
    induction k with
    | zero =>
      intro w
      simp
    | succ k ih =>
      intro w
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, hxEnd1, ih, pow_succ', mul_smul]
  let F : ℕ → Submodule O⟦X⟧ V := fun k ↦ ((PowerSeries.X : O⟦X⟧) ^ k) • (⊤ : Submodule O⟦X⟧ V)
  have hFG : ∀ k (y : V), y ∈ F k ↔ e.symm y ∈ G k := by
    intro k y
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun ⟨z, _, hz⟩ ↦ ⟨e.symm z, ?_⟩, fun ⟨w, hw⟩ ↦ ⟨e w, trivial, ?_⟩⟩
    · apply e.injective
      rw [e.apply_symm_apply, hxEnd_pow, e.apply_symm_apply, hz]
    · have h1 := congrArg e hw
      rw [hxEnd_pow, e.apply_symm_apply] at h1
      exact h1
  have hFj : F (j + 1) = F j := by
    ext y
    rw [hFG, hFG, hGj]
  have hXtop : (PowerSeries.X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (F j)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ -
    have hy' : y ∈ F (j + 1) := hFj.symm ▸ hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy'
    obtain ⟨z, -, rfl⟩ := hy'
    have hzj : ((PowerSeries.X : O⟦X⟧) ^ j) • z ∈ F j :=
      Submodule.smul_mem_pointwise_smul z _ ⊤ trivial
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨⟨((PowerSeries.X : O⟦X⟧) ^ j) • z, hzj⟩, trivial, Subtype.ext ?_⟩
    change (PowerSeries.X : O⟦X⟧) • (((PowerSeries.X : O⟦X⟧) ^ j) • z) =
      ((PowerSeries.X : O⟦X⟧) ^ (j + 1)) • z
    rw [← mul_smul, ← pow_succ']
  have : Subsingleton (QuotSMulTop (PowerSeries.X : O⟦X⟧) (F j)) :=
    Submodule.Quotient.subsingleton_iff.mpr hXtop
  have : Module.Finite O⟦X⟧ V := Module.Finite.of_finite
  have : Module.Finite O⟦X⟧ (F j) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian (F j))
  have hsubF : Subsingleton (F j) :=
    Iwasawa.subsingleton_of_subsingleton_quotSMulTop_X (O := O) (M := F j)
  have hFj_bot : F j = ⊥ :=
    eq_bot_iff.mpr fun y hy ↦
      (Submodule.mem_bot O⟦X⟧).mpr congr(($(Subsingleton.elim (⟨y, hy⟩ : F j) 0) : V))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
  have hxj : ((PowerSeries.X : O⟦X⟧) ^ j) • (((PowerSeries.X : O⟦X⟧) ^ k) • v) ∈ F j :=
    Submodule.smul_mem_pointwise_smul _ _ ⊤ trivial
  rw [hk, pow_add, mul_smul]
  exact (Submodule.mem_bot O⟦X⟧).mp (hFj_bot ▸ hxj)

private lemma omegaSeries_sub_X_pow_mem_span_C {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [CharP (ResidueField O) p] {ϖ : O}
    (hϖ : Irreducible ϖ) (n : ℕ) :
    Iwasawa.omegaSeries p O n - (PowerSeries.X : O⟦X⟧) ^ p ^ n ∈
      Ideal.span {(PowerSeries.C ϖ : O⟦X⟧)} := by
  rw [← TauCeti.Iwasawa.verticalPrime_asIdeal_eq_span hϖ, TauCeti.Iwasawa.mem_verticalPrime_iff]
  intro k
  rw [Iwasawa.omegaSeries_def, ← Polynomial.coe_X, ← Polynomial.coe_pow, ← Polynomial.coe_sub,
    Polynomial.coeff_coe, ← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map]
  have hmap : (Iwasawa.omegaPoly p O n - Polynomial.X ^ p ^ n).map (IsLocalRing.residue O) = 0 := by
    rw [Polynomial.map_sub, Iwasawa.map_omegaPoly, Iwasawa.omegaPoly_def, Polynomial.map_pow,
      Polynomial.map_X, add_pow_char_pow, one_pow, add_sub_cancel_left, sub_self]
  rw [hmap, Polynomial.coeff_zero]

/-- **Uniform mod-$\varpi$ coinvariant rank bound along the $\mathbb{Z}_p$-tower.** Over a complete
discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$ and finite residue field $k$ of
cardinality $q$, if $M$ is a finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module
with $\mu_{\mathcal{O}}(M) = 0$, then for *every* $n \in \mathbb{N}$ the mod-$\varpi$ coinvariant
quotient `QuotSMulTop (C ϖ : O⟦X⟧) (QuotSMulTop (Iwasawa.omegaSeries p O n) M)` is finite, its
cardinality divides $q^{r_{\mathfrak{m}}(M)}$, and its cardinality is
$\le q^{r_{\mathfrak{m}}(M)}$. -/
theorem natCard_modCoinvariant_le_of_muInvariant_eq_zero (p : ℕ) {O M : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [AddCommGroup M] [Module O M] [Module O⟦X⟧ M]
    [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] {ϖ : O} (hϖ : Irreducible ϖ)
    (hM : Module.IsTorsion O⟦X⟧ M) (hμ : TauCeti.Iwasawa.muInvariant O M = 0) (n : ℕ) :
    Finite (ModCoinvariant p O ϖ n M) ∧
      Nat.card (ModCoinvariant p O ϖ n M) ∣
        Nat.card (ResidueField O) ^ modUniformizerRank O M ∧
      Nat.card (ModCoinvariant p O ϖ n M) ≤
        Nat.card (ResidueField O) ^ modUniformizerRank O M := by
  have : Finite (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M) :=
    (MuBase.muInvariant_eq_zero_iff_finite_quotSMulTop_C hϖ hM).mp hμ
  have hsurj := MuBase.quotSMulTopIteratedProj_surjective (M := M)
    (PowerSeries.C ϖ : O⟦X⟧) (Iwasawa.omegaSeries p O n)
  have hfin : Finite (ModCoinvariant p O ϖ n M) := Finite.of_surjective _ hsurj
  have hdvd : Nat.card (ModCoinvariant p O ϖ n M) ∣
      Nat.card (ResidueField O) ^ modUniformizerRank O M := by
    rw [← natCard_quotSMulTop_C_eq_pow_modUniformizerRank (M := M) hϖ]
    exact natCard_dvd_of_surjective_linearMap hsurj
  exact ⟨hfin, hdvd, Nat.le_of_dvd (pow_pos Nat.card_pos _) hdvd⟩

/-- Existential constant formulation of `natCard_modCoinvariant_le_of_muInvariant_eq_zero` with
explicit rank bound `C_rank = modUniformizerRank O M`. -/
theorem exists_uniform_bound_quotSMulTop_C_omegaSeries (p : ℕ) {O M : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [AddCommGroup M] [Module O M] [Module O⟦X⟧ M]
    [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] {ϖ : O} (hϖ : Irreducible ϖ)
    (hM : Module.IsTorsion O⟦X⟧ M) (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ C_rank : ℕ, C_rank = modUniformizerRank O M ∧
      ∀ n : ℕ,
        Finite (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧)
          (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) ∧
        Nat.card (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧)
          (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) ≤
          Nat.card (ResidueField O) ^ C_rank := by
  refine ⟨modUniformizerRank O M, rfl, fun n ↦ ?_⟩
  obtain ⟨hfin, _, hle⟩ := natCard_modCoinvariant_le_of_muInvariant_eq_zero p hϖ hM hμ n
  exact ⟨hfin, hle⟩

/-- **Monotonicity of mod-$\varpi$ coinvariant cardinalities along the tower.** When
$\mu_{\mathcal{O}}(M) = 0$ on a finitely generated torsion
$\mathcal{O}\llbracket X \rrbracket$-module $M$,
$\lvert \overline{M}_m(\varpi) \rvert \le \lvert \overline{M}_n(\varpi) \rvert$ for $m \le n$. -/
theorem natCard_modCoinvariant_mono {p : ℕ} [Fact p.Prime] {O M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    {ϖ : O} (hϖ : Irreducible ϖ) (hM : Module.IsTorsion O⟦X⟧ M)
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) {m n : ℕ} (hmn : m ≤ n) :
    Nat.card (ModCoinvariant p O ϖ m M) ≤ Nat.card (ModCoinvariant p O ϖ n M) := by
  obtain ⟨hfin_n, _, _⟩ := natCard_modCoinvariant_le_of_muInvariant_eq_zero p hϖ hM hμ n
  obtain ⟨q_div, hq_div⟩ := Iwasawa.omegaSeries_dvd_omegaSeries p O hmn
  have hle_sub : Iwasawa.omegaSeries p O n • (⊤ : Submodule O⟦X⟧ M) ≤
      Iwasawa.omegaSeries p O m • (⊤ : Submodule O⟦X⟧ M) := by
    intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨x, -, rfl⟩ := hy
    rw [hq_div, mul_smul]
    exact Submodule.smul_mem_pointwise_smul (q_div • x) _ ⊤ trivial
  exact Nat.card_le_card_of_surjective _
    (QuotSMulTop.map_surjective (PowerSeries.C ϖ : O⟦X⟧) (Submodule.factor_surjective hle_sub))

/-- **Exact stabilization of mod-$\varpi$ coinvariant cardinality.** Under
$\mu_{\mathcal{O}}(M) = 0$, for every level $n \in \mathbb{N}$ with $p^n \ge r_{\mathfrak{m}}(M)$
one has $\lvert \overline{M}_n(\varpi) \rvert = q^{r_{\mathfrak{m}}(M)}$. -/
theorem natCard_modCoinvariant_eq_of_le_pow {p : ℕ} [Fact p.Prime] {O M : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CharP (ResidueField O) p] [AddCommGroup M] [Module O M]
    [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M] [Module.Finite O⟦X⟧ M] {ϖ : O}
    (hϖ : Irreducible ϖ) (hM : Module.IsTorsion O⟦X⟧ M)
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) {n : ℕ}
    (hn : modUniformizerRank O M ≤ p ^ n) :
    Nat.card (ModCoinvariant p O ϖ n M) =
      Nat.card (ResidueField O) ^ modUniformizerRank O M := by
  have : Finite (QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M) :=
    (MuBase.muInvariant_eq_zero_iff_finite_quotSMulTop_C hϖ hM).mp hμ
  let V := QuotSMulTop (PowerSeries.C ϖ : O⟦X⟧) M
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp
    (omegaSeries_sub_X_pow_mem_span_C (p := p) hϖ n)
  have hω_eq : Iwasawa.omegaSeries p O n =
      (PowerSeries.X : O⟦X⟧) ^ p ^ n + PowerSeries.C ϖ * h :=
    eq_add_of_sub_eq' hh
  have hbot : Iwasawa.omegaSeries p O n • (⊤ : Submodule O⟦X⟧ V) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨v, -, rfl⟩ := hy
    rw [Submodule.mem_bot, hω_eq, add_smul]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    have hX0 : ((PowerSeries.X : O⟦X⟧) ^ p ^ n) • v = 0 := by
      rw [hk, add_comm, pow_add, mul_smul, X_pow_smul_quotSMulTop_C_eq_zero hϖ v, smul_zero]
    have hC0 : (PowerSeries.C ϖ * h) • v = 0 := by
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [mul_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul (h • m) (PowerSeries.C ϖ : O⟦X⟧)
        (⊤ : Submodule O⟦X⟧ M) trivial
    rw [hX0, hC0, add_zero]
  let eComm := (MuBase.quotSMulTopCommEquiv (PowerSeries.C ϖ : O⟦X⟧)
    (Iwasawa.omegaSeries p O n) (M := M)).symm
  let eBot : QuotSMulTop (Iwasawa.omegaSeries p O n) V ≃ₗ[O⟦X⟧] V :=
    Submodule.quotEquivOfEqBot _ hbot
  rw [Nat.card_congr (eComm.trans eBot).toEquiv,
    natCard_quotSMulTop_C_eq_pow_modUniformizerRank hϖ]

private lemma natCard_quotSMulTop_iterated_le_mul_coker {R A W : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W] (x y : R) (ψ : A →ₗ[R] W)
    [Finite (QuotSMulTop x (QuotSMulTop y A))] [Finite (W ⧸ LinearMap.range ψ)] :
    Nat.card (QuotSMulTop x (QuotSMulTop y W)) ≤
      Nat.card (W ⧸ LinearMap.range ψ) * Nat.card (QuotSMulTop x (QuotSMulTop y A)) := by
  have hex1 := MuBase.quotSMulTop_map_exact y (LinearMap.exact_map_mkQ_range ψ)
    (LinearMap.range ψ).mkQ_surjective
  have hsurj1 := QuotSMulTop.map_surjective y (LinearMap.range ψ).mkQ_surjective
  have hex2 := MuBase.quotSMulTop_map_exact x hex1 hsurj1
  have hsurj2 := QuotSMulTop.map_surjective x hsurj1
  let f₂ := QuotSMulTop.map x (QuotSMulTop.map y ψ)
  let g₂ := QuotSMulTop.map x (QuotSMulTop.map y (LinearMap.range ψ).mkQ)
  have hc := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker g₂)
  rw [Nat.card_congr (g₂.quotKerEquivOfSurjective hsurj2).toEquiv] at hc
  have hker_le : Nat.card (LinearMap.ker g₂) ≤ Nat.card (QuotSMulTop x (QuotSMulTop y A)) := by
    have hsurj_ker : Function.Surjective
        (fun a ↦ (⟨f₂ a, (hex2 (f₂ a)).mpr ⟨a, rfl⟩⟩ : LinearMap.ker g₂)) :=
      fun ⟨w, hw⟩ ↦
        let ⟨a, ha⟩ := (hex2 w).mp hw
        ⟨a, Subtype.ext ha⟩
    exact Nat.card_le_card_of_surjective _ hsurj_ker
  have hcoker_le : Nat.card (QuotSMulTop x (QuotSMulTop y (W ⧸ LinearMap.range ψ))) ≤
      Nat.card (W ⧸ LinearMap.range ψ) :=
    Nat.card_le_card_of_surjective _
      ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _))
  rw [hc, mul_comm]
  exact Nat.mul_le_mul hcoker_le hker_le

private lemma natCard_modCoinvariant_vertical_one {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CharP (ResidueField O) p] {ϖ : O} (hϖ : Irreducible ϖ) (n : ℕ) :
    Nat.card (ModCoinvariant p O ϖ n (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ 1)})) =
      Nat.card (ResidueField O) ^ p ^ n := by
  let W := O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ 1)}
  have hbotW : (PowerSeries.C ϖ : O⟦X⟧) •
      (⊤ : Submodule O⟦X⟧ (QuotSMulTop (Iwasawa.omegaSeries p O n) W)) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨z, -, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have h0 : (PowerSeries.C ϖ : O⟦X⟧) •
        Ideal.Quotient.mk (Ideal.span {PowerSeries.C (ϖ ^ 1)}) g = 0 := by
      rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        smul_eq_mul, pow_one, Ideal.mem_span_singleton]
      exact dvd_mul_right _ _
    rw [h0]
    exact Submodule.zero_mem _
  let eW : ModCoinvariant p O ϖ n W ≃ₗ[O⟦X⟧] QuotSMulTop (Iwasawa.omegaSeries p O n) W :=
    Submodule.quotEquivOfEqBot _ hbotW
  have hp_mem : (p : O) ∈ maximalIdeal O := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  rw [Nat.card_congr eW.toEquiv, Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one,
    TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow_one_add_X_pow_sub_one hϖ
      Fact.out hp_mem 1 n, one_mul]

/-- **Bounded mod-$\varpi$ coinvariant rank criterion for $\mu_{\mathcal{O}}(M) = 0$.** Over a
complete discrete valuation ring $\mathcal{O}$ with uniformizer $\varpi$ and finite residue field
of characteristic $p$, a finitely generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$
satisfies $\mu_{\mathcal{O}}(M) = 0$ if and only if there exists a constant $B \in \mathbb{N}$ such
that `ModCoinvariant p O ϖ n M` is finite of cardinality $\le B$ for every $n \in \mathbb{N}$. -/
theorem muInvariant_eq_zero_iff_exists_natCard_modCoinvariant_le {p : ℕ} [Fact p.Prime]
    {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] {ϖ : O} (hϖ : Irreducible ϖ)
    (hM : Module.IsTorsion O⟦X⟧ M) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      ∃ B : ℕ, ∀ n : ℕ,
        Finite (ModCoinvariant p O ϖ n M) ∧ Nat.card (ModCoinvariant p O ϖ n M) ≤ B := by
  let : Module O M := Module.compHom M (algebraMap O O⟦X⟧)
  have : IsScalarTower O O⟦X⟧ M := ⟨fun r s m ↦ by
    change (r • s) • m = algebraMap O O⟦X⟧ r • (s • m)
    rw [Algebra.smul_def, mul_smul]⟩
  refine ⟨fun hμ ↦ ⟨Nat.card (ResidueField O) ^ modUniformizerRank O M, fun n ↦ ?_⟩,
    fun ⟨B, hB⟩ ↦ ?_⟩
  · obtain ⟨hfin, _, hle⟩ := natCard_modCoinvariant_le_of_muInvariant_eq_zero p hϖ hM hμ n
    exact ⟨hfin, hle⟩
  · have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
    obtain ⟨r, a, b, m, F, k, hm, hFk, f, hf⟩ :=
      TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := M) hϖ
    rw [MuBase.muInvariant_eq_zero_iff_vertical_count_eq_zero_of_isPseudoIsomorphism_elementary
      hϖ hm (fun j ↦ (hFk j).1.monic) hf]
    by_contra ha
    let i₀ : Fin a := ⟨0, Nat.pos_of_ne_zero ha⟩
    have ⟨_, hcoker_fin⟩ := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite hdim).mp hf
    let W := O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ 1)}
    have hle_ideal : Ideal.span {PowerSeries.C (ϖ ^ m i₀)} ≤
        Ideal.span {PowerSeries.C (ϖ ^ 1)} := by
      rw [Ideal.span_singleton_le_span_singleton, map_pow, map_pow]
      exact pow_dvd_pow _ (Nat.one_le_iff_ne_zero.mpr (hm i₀))
    let pSnd := LinearMap.snd O⟦X⟧ (Fin r → O⟦X⟧)
      ((∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) ×
        (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}))
    let pFst := LinearMap.fst O⟦X⟧ (∀ i, O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)})
      (∀ j, O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)})
    let pIdx := LinearMap.proj (R := O⟦X⟧)
      (φ := fun i : Fin a ↦ O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) i₀
    let projW : TauCeti.Iwasawa.Elementary O ϖ r m F k →ₗ[O⟦X⟧] W :=
      Submodule.factor hle_ideal ∘ₗ pIdx ∘ₗ pFst ∘ₗ pSnd
    have hprojW_surj : Function.Surjective projW :=
      (Submodule.factor_surjective hle_ideal).comp
        ((Function.surjective_eval i₀).comp (Prod.fst_surjective.comp Prod.snd_surjective))
    let ψ : M →ₗ[O⟦X⟧] W := projW ∘ₗ f
    let cokerMap : (TauCeti.Iwasawa.Elementary O ϖ r m F k ⧸ LinearMap.range f) →ₗ[O⟦X⟧]
        (W ⧸ LinearMap.range ψ) :=
      Submodule.mapQ (LinearMap.range f) (LinearMap.range ψ) projW (by
        rintro _ ⟨x, rfl⟩
        exact ⟨x, rfl⟩)
    have hcokerMap_surj : Function.Surjective cokerMap := fun z ↦ by
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      obtain ⟨e, rfl⟩ := hprojW_surj w
      exact ⟨Submodule.Quotient.mk e, rfl⟩
    have : Finite (W ⧸ LinearMap.range ψ) := Finite.of_surjective cokerMap hcokerMap_surj
    obtain ⟨cK, hcK⟩ : ∃ cK : ℕ, cK = Nat.card (W ⧸ LinearMap.range ψ) :=
      ⟨Nat.card (W ⧸ LinearMap.range ψ), rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Nat.card (ResidueField O) := ⟨Nat.card (ResidueField O), rfl⟩
    have hq2 : 2 ≤ q := hq ▸ Finite.one_lt_card
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℕ, n₁ = cK * B + 1 := ⟨cK * B + 1, rfl⟩
    have hcardW_exact : Nat.card (ModCoinvariant p O ϖ n₁ W) = q ^ p ^ n₁ := by
      rw [natCard_modCoinvariant_vertical_one (p := p) hϖ n₁, ← hq]
    have : Finite (ModCoinvariant p O ϖ n₁ M) := (hB n₁).1
    have hcardW_bound : Nat.card (ModCoinvariant p O ϖ n₁ W) ≤ cK * B := by
      have h1 := natCard_quotSMulTop_iterated_le_mul_coker (PowerSeries.C ϖ : O⟦X⟧)
        (Iwasawa.omegaSeries p O n₁) ψ
      rw [← hcK] at h1
      exact h1.trans (Nat.mul_le_mul_left cK (hB n₁).2)
    rw [hcardW_exact] at hcardW_bound
    have hlt1 : n₁ < p ^ n₁ := Nat.lt_pow_self (by omega)
    have hlt2 : p ^ n₁ < q ^ p ^ n₁ := Nat.lt_pow_self (by omega)
    omega

end BoundedModUniformizerRank

/-! ### 2. Pure Linear Growth in Relative-Norm and Coinvariant Towers -/

section LinearTowerGrowth

/-- The linear growth slope $e \lambda_{\mathcal{O}}(M) \in \mathbb{N}$ of an
$\mathcal{O}\llbracket X \rrbracket$-module $M$ over a discrete valuation ring $\mathcal{O}$ at a
prime $p$, where $e = \mathrm{ramificationIndex}(p, \mathcal{O})$. -/
@[expose]
noncomputable def linearGrowthSlope (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] : ℕ :=
  Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M

/-- Definitional expansion of `linearGrowthSlope`. -/
theorem linearGrowthSlope_def (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    linearGrowthSlope p O M =
      Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M :=
  (rfl)

/-- On a trivial $\mathcal{O}\llbracket X \rrbracket$-module, `linearGrowthSlope` evaluates to
`0`. -/
@[scoped simp]
theorem linearGrowthSlope_of_subsingleton (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] [Subsingleton M] :
    linearGrowthSlope p O M = 0 := by
  rw [linearGrowthSlope_def, TauCeti.Iwasawa.lambdaInvariant_of_subsingleton, mul_zero]

/-- Over $\mathbb{Z}_p$, `linearGrowthSlope p ℤ_[p] M` simplifies to `lambdaInvariant ℤ_[p] M`. -/
@[scoped simp]
theorem linearGrowthSlope_padicInt (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] :
    linearGrowthSlope p ℤ_[p] M = TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M := by
  rw [linearGrowthSlope_def, Iwasawa.ramificationIndex_padicInt, one_mul]

/-- Additivity of `linearGrowthSlope` on binary products of finitely generated
$\mathcal{O}\llbracket X \rrbracket$-modules. -/
@[scoped simp]
theorem linearGrowthSlope_prod (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (M N : Type*) [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N] :
    linearGrowthSlope p O (M × N) = linearGrowthSlope p O M + linearGrowthSlope p O N := by
  rw [linearGrowthSlope_def, TauCeti.Iwasawa.lambdaInvariant_prod, mul_add, linearGrowthSlope_def,
    linearGrowthSlope_def]

section MixedCharGrowth

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CharP (ResidueField O) p]

/-- **Unconditional relative Iwasawa $p$-adic valuation growth theorem.** Over a complete
mixed-characteristic $(0, p)$ discrete valuation ring $\mathcal{O}$ with finite residue field of
degree $f = [k : \mathbb{F}_p]$ and ramification index $e = v_{\mathcal{O}}(p)$, for every finitely
generated torsion $\mathcal{O}\llbracket X \rrbracket$-module $M$ there exist $n_0 \le N$ such that
for all $n \ge N$, $M / \nu_{p, n_0, n} M$ is finite and
$v_p(\lvert M / \nu_{p, n_0, n} M \rvert) = v_p(\lvert M / \nu_{p, n_0, N} M \rvert) +
  f (\mu_{\mathcal{O}}(M)(p^n - p^N) + e \lambda_{\mathcal{O}}(M)(n - N))$. -/
theorem exists_padicValNat_natCard_quotSMulTop_nuSeries {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) :
    ∃ n₀ N : ℕ, n₀ ≤ N ∧ ∀ n ≥ N,
      Finite (QuotSMulTop (Iwasawa.nuSeries p O n₀ n) M) ∧
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ n) M)) =
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ N) M)) +
          Iwasawa.residueDegree p O *
            (TauCeti.Iwasawa.muInvariant O M * (p ^ n - p ^ N) +
              Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (n - N)) := by
  obtain ⟨n₀, N, hN₀, hN⟩ := Iwasawa.exists_natCard_quotSMulTop_nuSeries (p := p) (O := O) hM
  refine ⟨n₀, N, hN₀, fun n hn ↦ ?_⟩
  obtain ⟨hfin_n, hcard_n⟩ := hN n hn
  obtain ⟨hfin_N, _⟩ := hN N le_rfl
  have hpos_N : 0 < Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ N) M) := Nat.card_pos
  rw [Iwasawa.natCard_residueField_eq_pow_residueDegree p O, ← pow_mul, mul_comm] at hcard_n
  refine ⟨hfin_n, ?_⟩
  rw [hcard_n, Nat.padicValNat_def,
    multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt hpos_N.ne', ← Nat.padicValNat_def]

/-- **Pure linear cardinality growth in relative norm quotients under
$\mu_{\mathcal{O}}(M) = 0$.** -/
theorem exists_natCard_quotSMulTop_nuSeries_of_muInvariant_eq_zero {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ n₀ N : ℕ, n₀ ≤ N ∧ ∀ n ≥ N,
      Finite (QuotSMulTop (Iwasawa.nuSeries p O n₀ n) M) ∧
      Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ n) M) =
        Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ N) M) *
          Nat.card (ResidueField O) ^
            (Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (n - N)) := by
  obtain ⟨n₀, N, hN₀, hN⟩ := Iwasawa.exists_natCard_quotSMulTop_nuSeries (p := p) (O := O) hM
  refine ⟨n₀, N, hN₀, fun n hn ↦ ?_⟩
  obtain ⟨hfin_n, hcard_n⟩ := hN n hn
  rw [hμ, zero_mul, zero_add] at hcard_n
  exact ⟨hfin_n, hcard_n⟩

/-- **Pure linear $p$-adic valuation growth in relative norm quotients under
$\mu_{\mathcal{O}}(M) = 0$.** -/
theorem exists_padicValNat_natCard_quotSMulTop_nuSeries_of_muInvariant_eq_zero {M : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ n₀ N : ℕ, n₀ ≤ N ∧ ∀ n ≥ N,
      Finite (QuotSMulTop (Iwasawa.nuSeries p O n₀ n) M) ∧
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ n) M)) =
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ N) M)) +
          Iwasawa.residueDegree p O * (linearGrowthSlope p O M * (n - N)) := by
  obtain ⟨n₀, N, hN₀, hN⟩ := exists_padicValNat_natCard_quotSMulTop_nuSeries (p := p) (O := O) hM
  refine ⟨n₀, N, hN₀, fun n hn ↦ ?_⟩
  obtain ⟨hfin_n, hval_n⟩ := hN n hn
  rw [hμ, zero_mul, zero_add, ← linearGrowthSlope_def] at hval_n
  exact ⟨hfin_n, hval_n⟩

/-- **Pure linear cardinality growth in coinvariant towers under $\mu_{\mathcal{O}}(M) = 0$.** -/
theorem exists_natCard_quotSMulTop_omegaSeries_of_muInvariant_eq_zero {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M))
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M) =
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N) M) *
          Nat.card (ResidueField O) ^
            (Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (n - N)) := by
  obtain ⟨_, N, hN⟩ := Iwasawa.exists_natCard_quotSMulTop_omegaSeries (p := p) (O := O) hfin
  refine ⟨N, fun n hn ↦ ?_⟩
  have hcard := hN n hn
  rwa [hμ, zero_mul, zero_add] at hcard

/-- **Pure linear $p$-adic valuation growth in coinvariant towers under
$\mu_{\mathcal{O}}(M) = 0$.** -/
theorem exists_padicValNat_natCard_quotSMulTop_omegaSeries_of_muInvariant_eq_zero {M : Type*}
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M))
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ (N : ℕ) (ν : ℤ), ∀ n ≥ N,
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) =
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N) M)) +
          Iwasawa.residueDegree p O * (linearGrowthSlope p O M * (n - N)) ∧
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
        (Iwasawa.residueDegree p O : ℤ) * (linearGrowthSlope p O M : ℤ) * (n : ℤ) + ν := by
  obtain ⟨N, hN⟩ := exists_natCard_quotSMulTop_omegaSeries_of_muInvariant_eq_zero hfin hμ
  set C_N := Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N) M)
  have hCN_pos : 0 < C_N := by
    have := hfin N
    exact Nat.card_pos
  set f := Iwasawa.residueDegree p O
  set s := linearGrowthSlope p O M
  refine ⟨N, (padicValNat p C_N : ℤ) - (f : ℤ) * (s : ℤ) * (N : ℤ), fun n hn ↦ ?_⟩
  have hcard := hN n hn
  rw [← linearGrowthSlope_def, Iwasawa.natCard_residueField_eq_pow_residueDegree p O, ← pow_mul,
    mul_comm C_N] at hcard
  have hval : padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) =
      padicValNat p C_N + f * (s * (n - N)) := by
    rw [hcard, Nat.padicValNat_def,
      multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt hCN_pos.ne', ← Nat.padicValNat_def]
  refine ⟨hval, ?_⟩
  rw [hval]
  push_cast [hn]
  ring

private lemma sq_le_two_pow_succ : ∀ k : ℕ, k * k ≤ 2 ^ (k + 1)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | d + 4 => by
    have ih := sq_le_two_pow_succ (d + 3)
    have h1 : (d + 4) * (d + 4) = (d + 3) * (d + 3) + (2 * d + 7) := by ring
    have h2 : (d + 3) * (d + 3) = (2 * d + 7) + (d * d + 4 * d + 2) := by ring
    have h3 : 2 ^ (d + 4 + 1) = 2 ^ (d + 3 + 1) + 2 ^ (d + 3 + 1) := by ring
    omega

/-- **Linear coinvariant valuation bound criterion for $\mu_{\mathcal{O}}(M) = 0$.** Over a
complete mixed-characteristic $(0, p)$ discrete valuation ring $\mathcal{O}$ with finite residue
field, a finitely generated $\mathcal{O}\llbracket X \rrbracket$-module $M$ with finite coinvariant
quotients $M / \omega_{p, n} M$ has $\mu_{\mathcal{O}}(M) = 0$ if and only if
$v_p(\lvert M / \omega_{p, n} M \rvert)$ grows at most linearly in $n$. -/
theorem muInvariant_eq_zero_iff_exists_linear_padicValNat_omegaSeries {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      ∃ A B : ℕ, ∀ n : ℕ,
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) ≤ A * n + B := by
  refine ⟨fun hμ ↦ ?_, fun ⟨A, B, hAB⟩ ↦ ?_⟩
  · obtain ⟨N, _, hN⟩ :=
      exists_padicValNat_natCard_quotSMulTop_omegaSeries_of_muInvariant_eq_zero hfin hμ
    let vFn (k : ℕ) := padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O k) M))
    set A₀ := Iwasawa.residueDegree p O * linearGrowthSlope p O M
    set B₀ := ∑ k ∈ Finset.range (N + 1), vFn k
    refine ⟨A₀, B₀, fun n ↦ ?_⟩
    change vFn n ≤ A₀ * n + B₀
    by_cases hn : N ≤ n
    · have h1 : vFn n = vFn N + Iwasawa.residueDegree p O * (linearGrowthSlope p O M * (n - N)) :=
        (hN n hn).1
      have hN_le : vFn N ≤ B₀ :=
        Finset.single_le_sum (f := vFn) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_add_one N))
      have hmul_le : Iwasawa.residueDegree p O * (linearGrowthSlope p O M * (n - N)) ≤ A₀ * n := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_left A₀ (Nat.sub_le n N)
      omega
    · have hle_B : vFn n ≤ B₀ :=
        Finset.single_le_sum (f := vFn) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega
  · by_contra hμ_ne
    have hμ_pos : 1 ≤ TauCeti.Iwasawa.muInvariant O M := Nat.one_le_iff_ne_zero.mpr hμ_ne
    have hf_pos : 1 ≤ Iwasawa.residueDegree p O := Iwasawa.residueDegree_pos p O
    obtain ⟨_, N, hN⟩ := Iwasawa.exists_natCard_quotSMulTop_omegaSeries (p := p) (O := O) hfin
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    set S := N + B + p ^ N
    set m := 2 * A + S + 2
    set K := 2 * A + S + 3
    have hK_succ : K = m + 1 := by omega
    have hKN : N ≤ K := by omega
    have hcardK := hN K hKN
    have hCN_pos : 0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N) M) := by
      have := hfin N
      exact Nat.card_pos
    rw [Iwasawa.natCard_residueField_eq_pow_residueDegree p O, ← pow_mul, mul_comm] at hcardK
    have hvalK : padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O K) M)) =
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N) M)) +
          Iwasawa.residueDegree p O *
            (TauCeti.Iwasawa.muInvariant O M * (p ^ K - p ^ N) +
              Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (K - N)) := by
      rw [hcardK, Nat.padicValNat_def,
        multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt hCN_pos.ne', ← Nat.padicValNat_def]
    have hp_le : p ^ N ≤ p ^ K := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hKN
    have hlow : p ^ K ≤ padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O K) M)) +
        p ^ N := by
      have h1 : 1 * (1 * (p ^ K - p ^ N) + 0) ≤
          Iwasawa.residueDegree p O *
            (TauCeti.Iwasawa.muInvariant O M * (p ^ K - p ^ N) +
              Iwasawa.ramificationIndex p O * TauCeti.Iwasawa.lambdaInvariant O M * (K - N)) :=
        Nat.mul_le_mul hf_pos (Nat.add_le_add (Nat.mul_le_mul_right _ hμ_pos) (Nat.zero_le _))
      omega
    have hup : padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O K) M)) ≤
        A * K + B := hAB K
    have hsq_le : m * m ≤ p ^ K := by
      rw [hK_succ]
      exact (sq_le_two_pow_succ m).trans (Nat.pow_le_pow_left hp2 (m + 1))
    have halg : m * m = A * K + S + 1 +
        (2 * A * A + 3 * A * S + 5 * A + S * S + 3 * S + 3) := by
      change (2 * A + S + 2) * (2 * A + S + 2) =
        A * (2 * A + S + 3) + S + 1 + (2 * A * A + 3 * A * S + 5 * A + S * S + 3 * S + 3)
      ring
    omega

end MixedCharGrowth

end LinearTowerGrowth

/-! ### 3. Concrete $\mathbb{Z}_p\llbracket X \rrbracket$ Witnesses and $\mu > 0$ Sharpness -/

section ConcreteWitnessesAndSharpness

/-- The cubic Weierstrass Eisenstein $\mathbb{Z}_p\llbracket X \rrbracket$-module
$\mathbb{Z}_p\llbracket X \rrbracket / (X^3 - p)$ of $\mathbb{Z}_p$-rank $3$. -/
abbrev cubicEisensteinQuotient (p : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧) ^ 3 - (p : ℤ_[p]⟦X⟧)}

/-- The split rank-$3$ horizontal $\mathbb{Z}_p\llbracket X \rrbracket$-module
$(\mathbb{Z}_p\llbracket X \rrbracket / (X - p))^3$. -/
abbrev splitRankThreeModule (p : ℕ) [Fact p.Prime] : Type :=
  Fin 3 → (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧) - (p : ℤ_[p]⟦X⟧)})

/-- The cubic Eisenstein module perturbed by the finite pseudo-null module
$\mathbb{Z}_p\llbracket X \rrbracket / (p, X) \cong \mathbb{F}_p$. -/
abbrev perturbedCubicModule (p : ℕ) [Fact p.Prime] : Type :=
  cubicEisensteinQuotient p ×
    (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧), (PowerSeries.X : ℤ_[p]⟦X⟧)})

private lemma span_cubic_eq_span_coe (p : ℕ) [Fact p.Prime] :
    Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧) ^ 3 - (p : ℤ_[p]⟦X⟧)} =
      Ideal.span {((Polynomial.X ^ 3 - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)} := by
  rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C, map_natCast]

private lemma span_linear_eq_span_coe (p : ℕ) [Fact p.Prime] :
    Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧) - (p : ℤ_[p]⟦X⟧)} =
      Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧)} := by
  rw [Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C, map_natCast]

private lemma cubic_poly_properties (p : ℕ) [Fact p.Prime] :
    let F : ℤ_[p][X] := Polynomial.X ^ 3 - Polynomial.C (p : ℤ_[p])
    F.Monic ∧ F.natDegree = 3 ∧ F.IsDistinguishedAt (maximalIdeal ℤ_[p]) ∧ Irreducible F := by
  intro F
  have hE : F.IsEisensteinAt (maximalIdeal ℤ_[p]) :=
    TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible (PadicInt.irreducible_p (p := p))
      (by positivity)
  have hmon : F.Monic := Polynomial.monic_X_pow_sub_C (p : ℤ_[p]) (by norm_num)
  have hdeg : F.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C (n := 3) (a := (p : ℤ_[p]))
  have hdist : F.IsDistinguishedAt (maximalIdeal ℤ_[p]) := ⟨hE.isWeaklyEisensteinAt, hmon⟩
  have hdeg_pos : 0 < F.natDegree := by omega
  have hirr : Irreducible F :=
    hE.irreducible (maximalIdeal.isMaximal _).isPrime hmon.isPrimitive hdeg_pos
  exact ⟨hmon, hdeg, hdist, hirr⟩

/-- **Concrete $\mu = 0$ Witness 1: Irreducible cubic Eisenstein module
$\mathbb{Z}_p\llbracket X \rrbracket / (X^3 - p)$.** For every prime $p$,
$M = \mathbb{Z}_p\llbracket X \rrbracket / (X^3 - p)$ has $\mu_{\mathbb{Z}_p}(M) = 0$,
$\lambda_{\mathbb{Z}_p}(M) = 3$, finite mod-$p$ quotient $M / p M$ of exact cardinality $p^3$, and
exact linear relative-norm growth $\lvert M / \nu_{p, 4, n + 4} M \rvert = p^{3 n}$ for all
$n \in \mathbb{N}$. -/
theorem cubicEisenstein_mu_zero_linear_growth (p : ℕ) [Fact p.Prime] :
    Nontrivial (cubicEisensteinQuotient p) ∧
      Module.Finite ℤ_[p] (cubicEisensteinQuotient p) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (cubicEisensteinQuotient p) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (cubicEisensteinQuotient p) = 3 ∧
      (Finite (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) (cubicEisensteinQuotient p)) ∧
        Nat.card (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
          (cubicEisensteinQuotient p)) = p ^ 3) ∧
      (∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.nuSeries p ℤ_[p] 4 (n + 4)) (cubicEisensteinQuotient p)) ∧
        Nat.card (QuotSMulTop (Iwasawa.nuSeries p ℤ_[p] 4 (n + 4))
          (cubicEisensteinQuotient p)) = p ^ (3 * n) ∧
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.nuSeries p ℤ_[p] 4 (n + 4))
          (cubicEisensteinQuotient p))) = 3 * n) := by
  set F : ℤ_[p][X] := Polynomial.X ^ 3 - Polynomial.C (p : ℤ_[p])
  obtain ⟨_, hdeg, hdist, hirr⟩ := cubic_poly_properties p
  let M' := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)}
  let eM : cubicEisensteinQuotient p ≃ₗ[ℤ_[p]⟦X⟧] M' :=
    Submodule.quotEquivOfEq _ _ (span_cubic_eq_span_coe p)
  let eMO : cubicEisensteinQuotient p ≃ₗ[ℤ_[p]] M' := eM.restrictScalars ℤ_[p]
  have H := hdist.isWeierstrassFactorizationAt
  have : Module.Finite ℤ_[p] M' := H.finite_quotient
  have : Module.Free ℤ_[p] M' := H.free_quotient
  have hfinO : Module.Finite ℤ_[p] (cubicEisensteinQuotient p) := Module.Finite.equiv eMO.symm
  have : Module.Free ℤ_[p] (cubicEisensteinQuotient p) := Module.Free.of_equiv eMO.symm
  have hrank : Module.finrank ℤ_[p] (cubicEisensteinQuotient p) = 3 :=
    eMO.finrank_eq.trans (H.finrank_quotient.trans hdeg)
  have hnontriv : Nontrivial (cubicEisensteinQuotient p) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h0 : Module.finrank ℤ_[p] (cubicEisensteinQuotient p) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨htors, hμ⟩ :=
    (Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero
      (M := cubicEisensteinQuotient p)).mp hfinO
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (cubicEisensteinQuotient p) = 3 := by
    rw [eM.lambdaInvariant_eq]
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hdist hirr 1
    rw [pow_one, one_mul, hdeg] at h1
    exact h1
  have hfinp : Finite (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
      (cubicEisensteinQuotient p)) :=
    (MuBase.muInvariant_padicInt_eq_zero_iff_finite_quotSMulTop_p htors).mp hμ
  have hcardp : Nat.card (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
      (cubicEisensteinQuotient p)) = p ^ 3 := by
    rw [natCard_quotSMulTop_C_eq_pow_modUniformizerRank (PadicInt.irreducible_p (p := p)),
      modUniformizerRank_eq_finrank_of_free, hrank, PadicInt.card_residueField p]
  have hn₀ : F.natDegree * Iwasawa.ramificationIndex p ℤ_[p] < 4 := by
    rw [hdeg, Iwasawa.ramificationIndex_padicInt p]
    norm_num
  refine ⟨hnontriv, hfinO, hμ, hlam, ⟨hfinp, hcardp⟩, fun n ↦ ?_⟩
  let eNu := QuotSMulTop.congr (Iwasawa.nuSeries p ℤ_[p] 4 (n + 4)) eM
  have : Finite (QuotSMulTop (Iwasawa.nuSeries p ℤ_[p] 4 (n + 4)) M') :=
    Iwasawa.finite_quotSMulTop_nuSeries_quotient_span hdist hn₀ (n + 4)
  have hcard_nu : Nat.card (QuotSMulTop (Iwasawa.nuSeries p ℤ_[p] 4 (n + 4))
      (cubicEisensteinQuotient p)) = p ^ (3 * n) := by
    rw [Nat.card_congr eNu.toEquiv,
      Iwasawa.natCard_quotSMulTop_nuSeries_quotient_span hdist hn₀ (n + 4),
      PadicInt.card_residueField p, Iwasawa.ramificationIndex_padicInt p, hdeg, one_mul,
      Nat.add_sub_cancel]
  refine ⟨Finite.of_equiv _ eNu.symm.toEquiv, hcard_nu, ?_⟩
  rw [hcard_nu, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]

private lemma omegaSeries_cubic_unit_factor {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) :
    let F : ℤ_[p][X] := Polynomial.X ^ 3 - Polynomial.C (p : ℤ_[p])
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)}
    let x : M := Ideal.Quotient.mk _ PowerSeries.X
    ∃ U : ℤ_[p]⟦X⟧, IsUnit U ∧
      Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)}) (Iwasawa.omegaSeries p ℤ_[p] n) =
        algebraMap ℤ_[p] M ((p : ℤ_[p]) ^ n) * x * Ideal.Quotient.mk _ U := by
  intro F M x
  have hx3 : x ^ 3 = algebraMap ℤ_[p] M (p : ℤ_[p]) := by
    have hF_coe : (F : ℤ_[p]⟦X⟧) = PowerSeries.X ^ 3 - algebraMap ℤ_[p] ℤ_[p]⟦X⟧ (p : ℤ_[p]) := by
      change ((Polynomial.X ^ 3 - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) = _
      rw [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_C,
        PowerSeries.algebraMap_eq]
    have h0 : Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)}) (F : ℤ_[p]⟦X⟧) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hexp := congrArg (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})) hF_coe
    rw [h0, map_sub, map_pow] at hexp
    exact sub_eq_zero.mp hexp.symm
  have hunit_add : ∀ {U W : ℤ_[p]⟦X⟧}, IsUnit U → IsUnit (U + PowerSeries.X * W) := by
    intro U W hU
    rw [PowerSeries.isUnit_iff_constantCoeff] at hU ⊢
    simpa using hU
  induction n with
  | zero =>
    refine ⟨1, isUnit_one, ?_⟩
    rw [Iwasawa.omegaSeries_zero, pow_zero, map_one, one_mul, map_one, mul_one]
  | succ n ih =>
    obtain ⟨U, hU, hUn⟩ := ih
    set z : M := algebraMap ℤ_[p] M ((p : ℤ_[p]) ^ n) * x * Ideal.Quotient.mk _ U
    have hstep_ω : Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
        (Iwasawa.omegaSeries p ℤ_[p] (n + 1)) = (1 + z) ^ p - 1 := by
      have h1 : 1 + z = (1 + x) ^ p ^ n := by
        rw [← hUn, Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_pow, map_add,
          map_one, add_sub_cancel]
      rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_pow, map_add, map_one,
        pow_succ, pow_mul, ← h1]
    have hbinom : (1 + z) ^ p - 1 =
        (p : M) * z + (∑ k ∈ Finset.Ico 2 p, (p.choose k : M) * z ^ k) + z ^ p := by
      have hexp := add_pow z (1 : M) p
      rw [add_comm z 1] at hexp
      simp only [one_pow, mul_one] at hexp
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one] at hexp
      have hsplit : ∑ k ∈ Finset.range p, z ^ k * (p.choose k : M) =
          1 + (p : M) * z + ∑ k ∈ Finset.Ico 2 p, (p.choose k : M) * z ^ k := by
        have hr : Finset.range p = Finset.range 2 ∪ Finset.Ico 2 p := by
          ext k
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        have hdisj : Disjoint (Finset.range 2) (Finset.Ico 2 p) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rw [Finset.mem_range] at hk1
          rw [Finset.mem_Ico] at hk2
          omega
        rw [hr, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_one]
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
          Nat.choose_one_right]
        rw [mul_comm z (p : M)]
        congr 1
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm (z ^ k) _
      rw [hsplit] at hexp
      linear_combination hexp
    have hp_eq_alg : (p : M) = algebraMap ℤ_[p] M (p : ℤ_[p]) := by simp
    have hmid_div : ∃ y₁ : M, (∑ k ∈ Finset.Ico 2 p, (p.choose k : M) * z ^ k) =
        algebraMap ℤ_[p] M ((p : ℤ_[p]) ^ (n + 1)) * x * (x * y₁) := by
      have hterm : ∀ k : ℕ, ∃ t : M, k ∈ Finset.Ico 2 p →
          (p.choose k : M) * z ^ k =
            algebraMap ℤ_[p] M ((p : ℤ_[p]) ^ (n + 1)) * x * (x * t) := by
        intro k
        by_cases hk : k ∈ Finset.Ico 2 p
        · rw [Finset.mem_Ico] at hk
          obtain ⟨c, hc⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega) hk.2
          obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          refine ⟨(c : M) * (algebraMap ℤ_[p] M ((p : ℤ_[p]) ^ n)) ^ (j + 1) *
            (Ideal.Quotient.mk _ U) ^ (j + 2) * x ^ j, fun _ ↦ ?_⟩
          have hcast : ((p.choose (j + 2) : ℕ) : M) =
              algebraMap ℤ_[p] M (p : ℤ_[p]) * (c : M) := by
            rw [hc, Nat.cast_mul, hp_eq_alg]
          rw [hcast, pow_succ _ n, map_mul]
          simp only [z]
          ring
        · exact ⟨0, fun h ↦ absurd h hk⟩
      choose t ht using hterm
      refine ⟨∑ k ∈ Finset.Ico 2 p, t k, ?_⟩
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ ht k hk
    have hlast_div : ∃ y₂ : M, z ^ p =
        algebraMap ℤ_[p] M ((p : ℤ_[p]) ^ (n + 1)) * x * (x * y₂) := by
      rcases n with _ | n
      · obtain ⟨d, hd⟩ : ∃ d, p = d + 5 := ⟨p - 5, by omega⟩
        refine ⟨x ^ d * (Ideal.Quotient.mk _ U) ^ p, ?_⟩
        simp only [z, pow_zero, map_one, one_mul, zero_add, pow_one]
        have hxp : x ^ p = x ^ (d + 5) := congrArg (x ^ ·) hd
        rw [mul_pow, hxp, ← hx3]
        ring
      · have hnp : n + 2 ≤ (n + 1) * p := by
          have h1 : n + 2 ≤ n + 1 + 1 := le_rfl
          have h2 : n + 1 + 1 ≤ (n + 1) * 2 := by omega
          exact h2.trans (Nat.mul_le_mul_left (n + 1) (by omega))
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnp
        obtain ⟨e, he⟩ : ∃ e, p = e + 2 := ⟨p - 2, by omega⟩
        refine ⟨algebraMap ℤ_[p] M ((p : ℤ_[p]) ^ d) * x ^ e * (Ideal.Quotient.mk _ U) ^ p, ?_⟩
        simp only [z]
        have hxp : x ^ p = x ^ (e + 2) := congrArg (x ^ ·) he
        rw [mul_pow, mul_pow, ← map_pow, ← pow_mul, hd, pow_add, map_mul, hxp]
        ring
    obtain ⟨y₁, hy₁⟩ := hmid_div
    obtain ⟨y₂, hy₂⟩ := hlast_div
    obtain ⟨W, hW⟩ := Ideal.Quotient.mk_surjective (y₁ + y₂)
    refine ⟨U + PowerSeries.X * W, hunit_add hU, ?_⟩
    rw [hstep_ω, hbinom, hy₁, hy₂, map_add, map_mul]
    change _ = _ * x * (Ideal.Quotient.mk _ U + x * Ideal.Quotient.mk _ W)
    rw [hW, hp_eq_alg, pow_succ' (p : ℤ_[p]) n, map_mul]
    simp only [z]
    ring

/-- **Exact coinvariant cardinality $\lvert M / \omega_{p, n} M \rvert = p^{3 n + 1}$ on
$\mathbb{Z}_p\llbracket X \rrbracket / (X^3 - p)$ for $p \ge 5$.** -/
theorem cubicEisenstein_omegaSeries_exact_growth {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) :
    Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (cubicEisensteinQuotient p)) ∧
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (cubicEisensteinQuotient p)) =
        p ^ (3 * n + 1) ∧
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
        (cubicEisensteinQuotient p))) = 3 * n + 1 := by
  set F : ℤ_[p][X] := Polynomial.X ^ 3 - Polynomial.C (p : ℤ_[p])
  obtain ⟨_, hdeg, hdist, _⟩ := cubic_poly_properties p
  let M' := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)}
  have H := hdist.isWeierstrassFactorizationAt
  have : Module.Free ℤ_[p] M' := H.free_quotient
  have : Module.Finite ℤ_[p] M' := H.finite_quotient
  let x : M' := Ideal.Quotient.mk _ PowerSeries.X
  have hnorm_x : Algebra.norm ℤ_[p] x = (p : ℤ_[p]) := by
    have hcoe : (PowerSeries.X : ℤ_[p]⟦X⟧) = ((Polynomial.X ^ 1 : ℤ_[p][X]) : ℤ_[p]⟦X⟧) := by simp
    rw [show x = Ideal.Quotient.mk _ ((Polynomial.X ^ 1 : ℤ_[p][X]) : ℤ_[p]⟦X⟧) by rw [← hcoe],
      H.norm_mk_coe_eq_resultant, Polynomial.natDegree_pow, Polynomial.natDegree_X, mul_one, hdeg,
      Polynomial.resultant_X_pow_right F 3 1 (by rw [hdeg])]
    simp [F]
    ring
  obtain ⟨U, hU, hω⟩ := omegaSeries_cubic_unit_factor hp5 n
  have hu_norm : IsUnit (Algebra.norm ℤ_[p] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)}) U)) :=
    (hU.map (Ideal.Quotient.mk _)).map (Algebra.norm ℤ_[p])
  have hnorm_ω : Associated
      (Algebra.norm ℤ_[p] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
        (Iwasawa.omegaSeries p ℤ_[p] n)))
      ((p : ℤ_[p]) ^ (3 * n + 1)) := by
    rw [hω, map_mul, map_mul, Algebra.norm_algebraMap, H.finrank_quotient, hdeg, hnorm_x,
      ← pow_mul, mul_comm n 3, ← pow_succ]
    refine Associated.symm ⟨hu_norm.unit, ?_⟩
    rw [IsUnit.unit_spec]
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hne : Algebra.norm ℤ_[p] (Ideal.Quotient.mk (Ideal.span {(F : ℤ_[p]⟦X⟧)})
      (Iwasawa.omegaSeries p ℤ_[p] n)) ≠ 0 :=
    hnorm_ω.ne_zero_iff.mpr (pow_ne_zero _ hp0)
  obtain ⟨u, hu⟩ := hnorm_ω.symm
  have hcard' : Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M') = p ^ (3 * n + 1) := by
    rw [H.natCard_quotSMulTop hne, ← hu, mul_comm, Ideal.span_singleton_mul_left_unit u.isUnit,
      ← Nat.cast_pow, PadicInt.natCard_quotient_span (Nat.cast_ne_zero.mpr
        (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)), PadicInt.valuation_natCast,
      Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]
  have : Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M') :=
    (H.finite_quotSMulTop_iff _).mpr hne
  let eM : cubicEisensteinQuotient p ≃ₗ[ℤ_[p]⟦X⟧] M' :=
    Submodule.quotEquivOfEq _ _ (span_cubic_eq_span_coe p)
  let eΩ := QuotSMulTop.congr (Iwasawa.omegaSeries p ℤ_[p] n) eM
  have hcard : Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (cubicEisensteinQuotient p)) =
      p ^ (3 * n + 1) :=
    (Nat.card_congr eΩ.toEquiv).trans hcard'
  refine ⟨Finite.of_equiv _ eΩ.symm.toEquiv, hcard, ?_⟩
  rw [hcard, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]

/-- **Concrete $\mu = 0$ Witness 2: Split rank-$3$ horizontal module
$(\mathbb{Z}_p\llbracket X \rrbracket / (X - p))^3$.** For every odd prime $p$,
`splitRankThreeModule p` has $\mu = 0$, $\lambda = 3$, finite mod-$p$ quotient of cardinality
$p^3$, and exact coinvariant cardinality $p^{3 n + 3}$ for all $n \in \mathbb{N}$. -/
theorem splitRankThree_mu_zero_linear_growth (p : ℕ) [Fact p.Prime] (hp : Odd p) :
    Nontrivial (splitRankThreeModule p) ∧
      Module.Finite ℤ_[p] (splitRankThreeModule p) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (splitRankThreeModule p) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (splitRankThreeModule p) = 3 ∧
      (Finite (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) (splitRankThreeModule p)) ∧
        Nat.card (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
          (splitRankThreeModule p)) = p ^ 3) ∧
      (∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (splitRankThreeModule p)) ∧
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (splitRankThreeModule p)) =
          p ^ (3 * n + 3) ∧
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
          (splitRankThreeModule p))) = 3 * n + 3) := by
  let L₁ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {((Polynomial.X - Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) :
    ℤ_[p]⟦X⟧)}
  let e1 : (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[p]⟦X⟧) - (p : ℤ_[p]⟦X⟧)}) ≃ₗ[ℤ_[p]⟦X⟧]
      L₁ := Submodule.quotEquivOfEq _ _ (span_linear_eq_span_coe p)
  let ePi : splitRankThreeModule p ≃ₗ[ℤ_[p]⟦X⟧] (Fin 3 → L₁) :=
    LinearEquiv.piCongrRight fun _ ↦ e1
  obtain ⟨hnt1, hfin1, _, _, hμ1, hlam1, _⟩ :=
    Iwasawa.padicInt_quotient_X_sub_p_mu_zero_witness p
  obtain ⟨_, _, _, _, hω1⟩ := Iwasawa.padicInt_horizontal_growth_witness p hp
  have H := (Iwasawa.isDistinguishedAt_X_sub_C_padicInt p).isWeierstrassFactorizationAt
  have : Module.Free ℤ_[p] L₁ := H.free_quotient
  have : Module.Finite ℤ_[p] L₁ := hfin1
  let ePiO : splitRankThreeModule p ≃ₗ[ℤ_[p]] (Fin 3 → L₁) := ePi.restrictScalars ℤ_[p]
  have hfinO : Module.Finite ℤ_[p] (splitRankThreeModule p) := Module.Finite.equiv ePiO.symm
  have : Module.Free ℤ_[p] (splitRankThreeModule p) := Module.Free.of_equiv ePiO.symm
  have hrank : Module.finrank ℤ_[p] (splitRankThreeModule p) = 3 := by
    rw [ePiO.finrank_eq, Module.finrank_pi_fintype, H.finrank_quotient,
      Polynomial.natDegree_X_sub_C]
    simp
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[p] (splitRankThreeModule p) = 0 := by
    rw [ePi.muInvariant_eq, TauCeti.Iwasawa.muInvariant_pi, hμ1, Finset.sum_const_zero]
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (splitRankThreeModule p) = 3 := by
    rw [ePi.lambdaInvariant_eq, TauCeti.Iwasawa.lambdaInvariant_pi, hlam1]
    simp
  obtain ⟨htors, _⟩ := (Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero
    (M := splitRankThreeModule p)).mp hfinO
  have hfinp : Finite (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
      (splitRankThreeModule p)) :=
    (MuBase.muInvariant_padicInt_eq_zero_iff_finite_quotSMulTop_p htors).mp hμ
  have hcardp : Nat.card (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
      (splitRankThreeModule p)) = p ^ 3 := by
    rw [natCard_quotSMulTop_C_eq_pow_modUniformizerRank (PadicInt.irreducible_p (p := p)),
      modUniformizerRank_eq_finrank_of_free, hrank, PadicInt.card_residueField p]
  have hnt : Nontrivial (splitRankThreeModule p) := by
    let _ : Nontrivial L₁ := hnt1
    exact ePi.toEquiv.nontrivial
  refine ⟨hnt, hfinO, hμ, hlam, ⟨hfinp, hcardp⟩, fun n ↦ ?_⟩
  let r := Iwasawa.omegaSeries p ℤ_[p] n
  let eΩ : QuotSMulTop r (splitRankThreeModule p) ≃ₗ[ℤ_[p]⟦X⟧] Fin 3 → QuotSMulTop r L₁ :=
    QuotSMulTop.congr r ePi ≪≫ₗ QuotSMulTop.equivQuotTensor r (Fin 3 → L₁) ≪≫ₗ
      TensorProduct.piRight ℤ_[p]⟦X⟧ ℤ_[p]⟦X⟧ (ℤ_[p]⟦X⟧ ⧸ Ideal.span {r})
        (fun _ : Fin 3 ↦ L₁) ≪≫ₗ
      LinearEquiv.piCongrRight fun _ ↦ (QuotSMulTop.equivQuotTensor r L₁).symm
  have : Finite (QuotSMulTop r L₁) := (hω1 n).1
  have hcard_ω : Nat.card (QuotSMulTop r (splitRankThreeModule p)) = p ^ (3 * n + 3) := by
    rw [Nat.card_congr eΩ.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_fin, (hω1 n).2.1,
      ← pow_mul, show (n + 1) * 3 = 3 * n + 3 by ring]
  refine ⟨Finite.of_equiv _ eΩ.symm.toEquiv, hcard_ω, ?_⟩
  rw [hcard_ω, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]

/-- **Pseudo-null perturbation witness (`modUniformizerRank > lambdaInvariant`).** Adjoining the
finite pseudo-null module $\mathbb{Z}_p\llbracket X \rrbracket / (p, X) \cong \mathbb{F}_p$ to
`cubicEisensteinQuotient p` preserves $\mu = 0$ and $\lambda = 3$, while raising
`modUniformizerRank` from $3$ to $4$. -/
theorem perturbedCubic_modUniformizerRank_gt_lambda (p : ℕ) [Fact p.Prime] :
    TauCeti.Iwasawa.muInvariant ℤ_[p] (perturbedCubicModule p) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (perturbedCubicModule p) = 3 ∧
      modUniformizerRank ℤ_[p] (perturbedCubicModule p) = 4 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (perturbedCubicModule p) <
        modUniformizerRank ℤ_[p] (perturbedCubicModule p) := by
  obtain ⟨_, hfinC, hμC, hlamC, ⟨hfinpC, hcardC⟩, _⟩ := cubicEisenstein_mu_zero_linear_growth p
  let Q₀ := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧), (PowerSeries.X : ℤ_[p]⟦X⟧)}
  have hspanQ : Ideal.span {(p : ℤ_[p]⟦X⟧), (PowerSeries.X : ℤ_[p]⟦X⟧)} =
      Ideal.span {PowerSeries.C (p : ℤ_[p]), (PowerSeries.X : ℤ_[p]⟦X⟧)} := by
    simp [map_natCast]
  have hpn : TauCeti.Iwasawa.IsPseudoNull ℤ_[p]⟦X⟧ Q₀ := by
    rw [TauCeti.Iwasawa.isPseudoNull_quotient_iff, hspanQ]
    intro 𝔮 h𝔮
    exact PadicInt.one_lt_height_of_C_p_mem_of_X_mem
      (h𝔮 (Ideal.subset_span (by simp))) (h𝔮 (Ideal.subset_span (by simp)))
  have hdim : ringKrullDim ℤ_[p]⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have : Finite Q₀ := (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mp hpn
  have : Module.Finite ℤ_[p] Q₀ := Module.Finite.of_finite
  have : Module.Finite ℤ_[p] (cubicEisensteinQuotient p) := hfinC
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[p] (perturbedCubicModule p) = 0 := by
    rw [TauCeti.Iwasawa.muInvariant_prod, hμC, MuBase.muInvariant_eq_zero_of_isPseudoNull hpn,
      add_zero]
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (perturbedCubicModule p) = 3 := by
    rw [TauCeti.Iwasawa.lambdaInvariant_prod, hlamC, hpn.lambdaInvariant_eq_zero, add_zero]
  have hrankC : modUniformizerRank ℤ_[p] (cubicEisensteinQuotient p) = 3 := by
    have h1 := natCard_quotSMulTop_C_eq_pow_modUniformizerRank (M := cubicEisensteinQuotient p)
      (PadicInt.irreducible_p (p := p))
    rw [hcardC, PadicInt.card_residueField p] at h1
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h1.symm
  have hcardQ : Nat.card (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) Q₀) = p := by
    have hbotQ : (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ Q₀) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_smul_pointwise_iff_exists] at hy
      obtain ⟨q, -, rfl⟩ := hy
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [Submodule.mem_bot, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero, smul_eq_mul, hspanQ]
      exact Ideal.mul_mem_right g _ (Ideal.subset_span (by simp))
    let eQ1 : QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) Q₀ ≃ₗ[ℤ_[p]⟦X⟧] Q₀ :=
      Submodule.quotEquivOfEqBot _ hbotQ
    let φ : ℤ_[p]⟦X⟧ →+* ZMod p := (PadicInt.toZMod (p := p)).comp PowerSeries.constantCoeff
    have htoZMod_surj : Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
      fun z ↦ ⟨(z.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    have hφ_surj : Function.Surjective φ :=
      htoZMod_surj.comp fun r ↦ ⟨PowerSeries.C r, PowerSeries.constantCoeff_C r⟩
    have hkerφ : RingHom.ker φ =
        Ideal.span {(p : ℤ_[p]⟦X⟧), (PowerSeries.X : ℤ_[p]⟦X⟧)} := by
      ext f
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker, PadicInt.ker_toZMod,
        PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, hspanQ,
        Ideal.span_insert, Submodule.mem_sup]
      refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨u, hu, v, hv, huv⟩ ↦ ?_⟩
      · refine ⟨PowerSeries.C ((p : ℤ_[p]) * c), ?_, f - PowerSeries.C (constantCoeff f), ?_, ?_⟩
        · rw [Ideal.mem_span_singleton, _root_.map_mul PowerSeries.C]
          exact dvd_mul_right _ _
        · rw [← PowerSeries.ker_constantCoeff, RingHom.mem_ker, map_sub,
            constantCoeff_C, sub_self]
        · rw [← hc]
          abel
      · rw [Ideal.mem_span_singleton] at hu
        obtain ⟨g, rfl⟩ := hu
        rw [← PowerSeries.ker_constantCoeff, RingHom.mem_ker] at hv
        have hf0 : constantCoeff (PowerSeries.C (p : ℤ_[p]) * g + v) =
            (p : ℤ_[p]) * constantCoeff g := by
          rw [map_add, map_mul, constantCoeff_C, hv, add_zero]
        exact ⟨constantCoeff g, huv ▸ hf0⟩
    let eQ2 : Q₀ ≃+* ZMod p :=
      (Ideal.quotEquivOfEq hkerφ.symm).trans (RingHom.quotientKerEquivOfSurjective hφ_surj)
    rw [Nat.card_congr eQ1.toEquiv, Nat.card_congr eQ2.toEquiv, Nat.card_zmod]
  have hrankQ : modUniformizerRank ℤ_[p] Q₀ = 1 := by
    have : Finite (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) Q₀) :=
      Finite.of_surjective _ (Submodule.mkQ_surjective _)
    have h1 := natCard_quotSMulTop_C_eq_pow_modUniformizerRank (M := Q₀)
      (PadicInt.irreducible_p (p := p))
    rw [hcardQ, PadicInt.card_residueField p] at h1
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le (by simpa using h1.symm)
  have hrankTot : modUniformizerRank ℤ_[p] (perturbedCubicModule p) = 4 := by
    rw [modUniformizerRank_prod, hrankC, hrankQ]
  exact ⟨hμ, hlam, hrankTot, by omega⟩

/-- Explicit ring isomorphism identifying the vertical Iwasawa module
$V = \mathbb{Z}_p\llbracket X \rrbracket / (p)$ with $\mathbb{F}_p\llbracket X \rrbracket$. -/
@[expose]
noncomputable def verticalQuotientRingEquiv (p : ℕ) [Fact p.Prime] :
    (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧)}) ≃+* (ZMod p)⟦X⟧ := by
  have hker : RingHom.ker (PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) =
      Ideal.span {(p : ℤ_[p]⟦X⟧)} := by
    rw [PadicInt.ker_map_toZMod, map_natCast]
  have hsurj : Function.Surjective (PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p)) := by
    have h0 : Function.Surjective (PadicInt.toZMod : ℤ_[p] →+* ZMod p) :=
      fun z ↦ ⟨(z.val : ℤ_[p]), by rw [map_natCast, ZMod.natCast_zmod_val]⟩
    intro g
    refine ⟨PowerSeries.mk fun k ↦ Function.surjInv h0 (coeff k g), ?_⟩
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, Function.surjInv_eq h0]
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

/-- `verticalQuotientRingEquiv` acts on quotient classes via coefficientwise reduction
`PowerSeries.map PadicInt.toZMod`. -/
@[scoped simp]
theorem verticalQuotientRingEquiv_mk (p : ℕ) [Fact p.Prime] (f : ℤ_[p]⟦X⟧) :
    verticalQuotientRingEquiv p (Ideal.Quotient.mk _ f) =
      PowerSeries.map (PadicInt.toZMod : ℤ_[p] →+* ZMod p) f :=
  (rfl)

/-- Explicit additive equivalence identifying $V / p V$ with $\mathbb{F}_p\llbracket X \rrbracket$
for $V = \mathbb{Z}_p\llbracket X \rrbracket / (p)$. -/
@[expose]
noncomputable def quotSMulTopVerticalAddEquiv (p : ℕ) [Fact p.Prime] :
    QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧)}) ≃+ (ZMod p)⟦X⟧ := by
  let V := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧)}
  have hbot : (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ V) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_smul_pointwise_iff_exists] at hy
    obtain ⟨v, -, rfl⟩ := hy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [Submodule.mem_bot, ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, map_natCast, Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  exact (Submodule.quotEquivOfEqBot _ hbot).toAddEquiv.trans
    (verticalQuotientRingEquiv p).toAddEquiv

/-- **Sharpness counterexample for $\mu > 0$: $V = \mathbb{Z}_p\llbracket X \rrbracket / (p)$.**
For every prime $p$, $V = \mathbb{Z}_p\llbracket X \rrbracket / (p)$ satisfies
$\mu_{\mathbb{Z}_p}(V) = 1 > 0$, $V / p V \simeq \mathbb{F}_p\llbracket X \rrbracket$ is infinite,
every coinvariant quotient $V / \omega_{p, n} V$ has cardinality $p^{p^n}$ and $p$-adic valuation
$p^n$, and uniform mod-$p$ coinvariant boundedness fails. -/
theorem verticalPadic_mu_one_sharpness_counterexample (p : ℕ) [Fact p.Prime] :
    let V := ℤ_[p]⟦X⟧ ⧸ Ideal.span {(p : ℤ_[p]⟦X⟧)}
    TauCeti.Iwasawa.muInvariant ℤ_[p] V = 1 ∧
      0 < TauCeti.Iwasawa.muInvariant ℤ_[p] V ∧
      Nonempty (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) V ≃+ (ZMod p)⟦X⟧) ∧
      Infinite (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) V) ∧
      (∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V) ∧
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V) = p ^ p ^ n ∧
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V)) = p ^ n) ∧
      ¬ ∃ B : ℕ, ∀ n : ℕ,
        Nat.card (ModCoinvariant p ℤ_[p] (p : ℤ_[p]) n V) ≤ B := by
  intro V
  have hspan : Ideal.span {(p : ℤ_[p]⟦X⟧)} = Ideal.span {PowerSeries.C (p : ℤ_[p])} := by
    rw [map_natCast]
  let eV : V ≃ₗ[ℤ_[p]⟦X⟧] ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])} :=
    Submodule.quotEquivOfEq _ _ hspan
  obtain ⟨_, htors', hμ', _, hω'⟩ := Iwasawa.padicInt_vertical_growth_witness p
  have htors : Module.IsTorsion ℤ_[p]⟦X⟧ V := htors'.of_injective eV.injective
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[p] V = 1 := eV.muInvariant_eq.trans hμ'
  have hinj_monom : Function.Injective (fun d : ℕ ↦ ((PowerSeries.X : (ZMod p)⟦X⟧) ^ d)) := by
    intro d₁ d₂ hd
    by_contra hne
    have hc := congrArg (PowerSeries.coeff d₁) hd
    simp [PowerSeries.coeff_X_pow, hne] at hc
  have : Infinite (ZMod p)⟦X⟧ := Infinite.of_injective _ hinj_monom
  have hinf : Infinite (QuotSMulTop (PowerSeries.C (p : ℤ_[p]) : ℤ_[p]⟦X⟧) V) :=
    Infinite.of_injective (quotSMulTopVerticalAddEquiv p).symm
      (quotSMulTopVerticalAddEquiv p).symm.injective
  have hgrowth : ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V) ∧
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V) = p ^ p ^ n ∧
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) V)) = p ^ n := by
    intro n
    have := (hω' n).1
    let eΩ := QuotSMulTop.congr (Iwasawa.omegaSeries p ℤ_[p] n) eV
    exact ⟨Finite.of_equiv _ eΩ.symm.toEquiv,
      (Nat.card_congr eΩ.toEquiv).trans (hω' n).2.1,
      by rw [Nat.card_congr eΩ.toEquiv, (hω' n).2.2]⟩
  have hunbdd : ¬ ∃ B : ℕ, ∀ n : ℕ,
      Nat.card (ModCoinvariant p ℤ_[p] (p : ℤ_[p]) n V) ≤ B := by
    rintro ⟨B, hB⟩
    have hfin_mod : ∀ n : ℕ, Finite (ModCoinvariant p ℤ_[p] (p : ℤ_[p]) n V) := by
      intro n
      have := (hgrowth n).1
      exact Finite.of_surjective _ (Submodule.mkQ_surjective _)
    have hμ0 : TauCeti.Iwasawa.muInvariant ℤ_[p] V = 0 :=
      (muInvariant_eq_zero_iff_exists_natCard_modCoinvariant_le (p := p)
        (PadicInt.irreducible_p (p := p)) htors).mpr ⟨B, fun n ↦ ⟨hfin_mod n, hB n⟩⟩
    omega
  exact ⟨hμ, by omega, ⟨quotSMulTopVerticalAddEquiv p⟩, hinf, hgrowth, hunbdd⟩

end ConcreteWitnessesAndSharpness

end PaperLib.Iwasawa.PlusShaGrowth.MuVanishing
