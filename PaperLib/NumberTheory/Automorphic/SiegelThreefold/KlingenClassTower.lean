/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.OddIsotypicSplit
public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.Summary
public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import PaperLib.NumberTheory.Iwasawa.PoitouTate
public import PaperLib.RingTheory.Iwasawa.PowerSeriesInvariants
public import TauCeti.RingTheory.Iwasawa.LambdaInvariant
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.Algebra.Module.PID
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PowerSeriesIdeal
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Iwasawa Class-Group Growth Formula, Odd-Character $\lambda$-Splitting, and Colength Transfer

Formalizes Iwasawa class-group growth for cyclotomic $\mathbb{Z}_\ell$-towers of abelian CM fields
with $\mu = 0$ (Iwasawa 1959, 1973; Ferrero–Washington 1979; Washington GTM 83, Chs. 7, 10, 13):
1. Purely linear growth $v_\ell(|M / \omega_{\ell, n} M|) = \lambda^- n + \nu^-$ under $\mu = 0$,
   step differences, uniqueness, equivalence with $\mu = 0$, finite kernel/cokernel descent, and
   Ferrero–Washington linear-growth bridges.
2. Exact odd-character splitting $\lambda^- = \sum_{\psi \text{ odd}} \lambda_\psi$ (and $\mu,
   F_M, \mathrm{char}_\Lambda, \nu^-$) when $\ell \nmid [E : \mathbb{Q}]$.
3. Base-level ($X = 0$) colength and Fitting-ideal transfer $\mathrm{length}_{\mathcal{O}}(M / X M)
   = \sum_{\psi \text{ odd}} v_\varpi(L_\psi(0))$ linking base divisibility to $\lambda^- \ge 1$.
4. Ground instances at $\ell = 5$ (cyclic and $G = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$
   with $\lambda^- = 1 + 2 = 3$) and sharpness counterexamples (nonzero $\mu$ dominates quadratics;
   no Iwasawa triple is quadratic; $\ell \mid |G|$; pseudo-null $\nu$-shift; $X \mid f$).
-/

public section

noncomputable section

open IsLocalRing PowerSeries Submodule
open scoped BigOperators Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

private lemma classTower_padicValNat_eq_factorization {p n : ℕ} (hp : p.Prime) :
    padicValNat p n = n.factorization p := by
  rw [Nat.padicValNat_def, Nat.factorization_def n hp]

private lemma classTower_omegaSeries_zero (ℓ : ℕ) (O : Type*) [CommRing O] :
    Iwasawa.omegaSeries ℓ O 0 = (PowerSeries.X : O⟦X⟧) := by
  rw [Iwasawa.omegaSeries_def, Iwasawa.omegaPoly_def, pow_zero, pow_one, add_sub_cancel_left,
    Polynomial.coe_X]

/-! ### 1. Iwasawa Class-Group Growth Formula under $\mu = 0$ -/

section LinearGrowthMuZero

/-- **Iwasawa Class-Group Growth Formula over $\mathbb{Z}_\ell$ with $\mu = 0$**:
for a finitely generated $\mathbb{Z}_\ell\llbracket X \rrbracket$-module $M$ with finite layer
coinvariants $M / \omega_{\ell, n} M$ and $\mu_{\mathbb{Z}_\ell}(M) = 0$,
$v_\ell(|M / \omega_{\ell, n} M|) = \lambda^-(M) \cdot n + \nu^-$ for all $n \ge n_0$. -/
theorem classTower_linear_growth_padicInt_of_mu_zero {ℓ : ℕ} [Fact ℓ.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ]⟦X⟧ M] [Module.Finite ℤ_[ℓ]⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M))
    (hμ : TauCeti.Iwasawa.muInvariant ℤ_[ℓ] M = 0) :
    ∃ (n₀ : ℕ) (ν : ℤ), ∀ n ≥ n₀,
      0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M) ∧
      (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M)) : ℤ) =
        (TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] M : ℤ) * (n : ℤ) + ν := by
  obtain ⟨_, n₀, ν, hN⟩ :=
    Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries_padicInt ℓ hfin
  refine ⟨n₀, ν, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hval⟩ := hN n hn
  exact ⟨hpos, by rw [hval, hμ, Nat.cast_zero, zero_mul, zero_add]⟩

/-- **Iwasawa Class-Group Growth Formula over a Complete Mixed-Characteristic DVR ($\mu = 0$)**:
when $\mu_{\mathcal{O}}(M) = 0$ and every $M / \omega_{\ell, n} M$ is finite,
$v_\ell(|M / \omega_{\ell, n} M|) = f e \lambda_{\mathcal{O}}(M) \cdot n + \nu^-$ for
$n \ge n_0$. -/
theorem classTower_linear_growth_dvr_of_mu_zero {ℓ : ℕ} [Fact ℓ.Prime] {O M : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) ℓ]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ O n) M))
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ (n₀ : ℕ) (ν : ℤ), ∀ n ≥ n₀,
      0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ O n) M) ∧
      (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ O n) M)) : ℤ) =
        ((Iwasawa.residueDegree ℓ O * Iwasawa.ramificationIndex ℓ O *
          TauCeti.Iwasawa.lambdaInvariant O M : ℕ) : ℤ) * (n : ℤ) + ν := by
  obtain ⟨n₀, ν, hN⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin
  refine ⟨n₀, ν, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hval⟩ := hN n hn
  exact ⟨hpos, by rw [hval, hμ, Nat.cast_zero, mul_zero, zero_mul, zero_add]; push_cast; ring⟩

/-- **Step differences and uniqueness of $(\lambda^-, \nu^-)$ for eventual linear growth**:
if $v(n) = \lambda \cdot n + \nu$ in $\mathbb{Z}$ for all $n \ge n_0$, then:
1. $v(n + 1) = v(n) + \lambda$ for all $n \ge n_0$;
2. $v(n_0 + k) = v(n_0) + \lambda \cdot k$ for all $k \in \mathbb{N}$;
3. any second eventual linear representation $v(n) = \lambda' \cdot n + \nu'$ for $n \ge n_1$
   satisfies $\lambda = \lambda'$ and $\nu = \nu'$. -/
theorem classTower_step_diff_and_uniqueness_of_linear_growth {v : ℕ → ℕ} {lam n₀ : ℕ}
    {ν : ℤ} (hv : ∀ n ≥ n₀, (v n : ℤ) = (lam : ℤ) * (n : ℤ) + ν) :
    (∀ n ≥ n₀, v (n + 1) = v n + lam) ∧
    (∀ k : ℕ, v (n₀ + k) = v n₀ + lam * k) ∧
    (∀ {lam' n₁ : ℕ} {ν' : ℤ},
      (∀ n ≥ n₁, (v n : ℤ) = (lam' : ℤ) * (n : ℤ) + ν') →
        lam = lam' ∧ ν = ν') := by
  have hstep : ∀ n ≥ n₀, v (n + 1) = v n + lam := fun n hn ↦ by
    have h1 := hv n hn
    have h2 := hv (n + 1) (hn.trans (Nat.le_succ n))
    push_cast at h2
    have hZ : (v (n + 1) : ℤ) = (v n : ℤ) + (lam : ℤ) := by linarith
    exact_mod_cast hZ
  refine ⟨hstep, fun k ↦ ?_, fun {lam' n₁ ν'} hv' ↦ ?_⟩
  · induction k with
    | zero => simp
    | succ k ih => rw [← add_assoc, hstep (n₀ + k) (Nat.le_add_right n₀ k), ih]; ring
  · set m := max n₀ n₁
    have hm0 := hv m (le_max_left n₀ n₁)
    have hm1 := hv (m + 1) ((le_max_left n₀ n₁).trans (Nat.le_succ m))
    have hm0' := hv' m (le_max_right n₀ n₁)
    have hm1' := hv' (m + 1) ((le_max_right n₀ n₁).trans (Nat.le_succ m))
    push_cast at hm1 hm1'
    have hlam : lam = lam' := by exact_mod_cast (show (lam : ℤ) = (lam' : ℤ) by linarith)
    subst hlam; exact ⟨rfl, by linarith⟩

/-- **Exact equivalence between $\mu_{\mathbb{Z}_\ell}(M) = 0$ and purely linear coinvariant
growth**: for a finitely generated $\mathbb{Z}_\ell\llbracket X \rrbracket$-module $M$ with finite
layer coinvariants $M / \omega_{\ell, n} M$, $\mu_{\mathbb{Z}_\ell}(M) = 0$ holds if and only if
$v_\ell(|M / \omega_{\ell, n} M|) = \lambda \cdot n + \nu$ eventually, in which case necessarily
$\lambda = \lambda_{\mathbb{Z}_\ell}(M)$. -/
theorem classTower_mu_eq_zero_iff_linear_growth_padicInt {ℓ : ℕ} [Fact ℓ.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ]⟦X⟧ M] [Module.Finite ℤ_[ℓ]⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M)) :
    (TauCeti.Iwasawa.muInvariant ℤ_[ℓ] M = 0 ↔
      ∃ (lam n₀ : ℕ) (ν : ℤ), ∀ n ≥ n₀,
        (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M)) : ℤ) =
          (lam : ℤ) * (n : ℤ) + ν) ∧
    (∀ (lam n₀ : ℕ) (ν : ℤ),
      (∀ n ≥ n₀,
        (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M)) : ℤ) =
          (lam : ℤ) * (n : ℤ) + ν) →
      TauCeti.Iwasawa.muInvariant ℤ_[ℓ] M = 0 ∧
        lam = TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] M) := by
  have hiff := Iwasawa.DigitMuVanishing.muInvariant_eq_zero_iff_linear_val_omegaSeries
    (p := ℓ) (O := ℤ_[ℓ]) hfin
  refine ⟨hiff, fun lam n₀ ν hlin ↦ ?_⟩
  have hμ : TauCeti.Iwasawa.muInvariant ℤ_[ℓ] M = 0 := hiff.mpr ⟨lam, n₀, ν, hlin⟩
  obtain ⟨n₁, ν₁, hN₁⟩ := classTower_linear_growth_padicInt_of_mu_zero hfin hμ
  have huniq := (classTower_step_diff_and_uniqueness_of_linear_growth hlin).2.2
    (fun n hn ↦ (hN₁ n hn).2)
  exact ⟨hμ, huniq.1⟩

/-- **Finite kernel/cokernel class-tower descent transfer (Iwasawa 1959/1973)**:
if $M$ is finitely generated over $\mathbb{Z}_\ell\llbracket X \rrbracket$ with
$\mu_{\mathbb{Z}_\ell}(M) = 0$ and finite coinvariants $M / \omega_{\ell, n} M$, and a positive
class-number sequence $h(n) > 0$ satisfies $a_n \cdot h(n) = b_n \cdot |M / \omega_{\ell, n} M|$
for all $n \ge N_1$ with stabilized $\ell$-adic valuations $v_\ell(a_n) = c_a$ and
$v_\ell(b_n) = c_b$, then $(v_\ell(h(n)) : \mathbb{Z}) = \lambda_{\mathbb{Z}_\ell}(M) \cdot n +
\nu_{\mathrm{class}}$ for all $n \ge n_0$ with $\nu_{\mathrm{class}} = \nu_{\mathrm{alg}} + c_b -
c_a$. -/
theorem classTower_finite_kernel_cokernel_transfer {ℓ N₁ c_a c_b : ℕ} [Fact ℓ.Prime]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ]⟦X⟧ M] [Module.Finite ℤ_[ℓ]⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M))
    (hμ : TauCeti.Iwasawa.muInvariant ℤ_[ℓ] M = 0)
    {h a b : ℕ → ℕ} (hh : ∀ n ≥ N₁, 0 < h n) (ha_pos : ∀ n ≥ N₁, 0 < a n)
    (hb_pos : ∀ n ≥ N₁, 0 < b n)
    (hcomp : ∀ n ≥ N₁,
      a n * h n = b n * Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M))
    (hva : ∀ n ≥ N₁, padicValNat ℓ (a n) = c_a)
    (hvb : ∀ n ≥ N₁, padicValNat ℓ (b n) = c_b) :
    ∃ (n₀ : ℕ) (ν_alg ν_class : ℤ),
      ν_class = ν_alg + (c_b : ℤ) - (c_a : ℤ) ∧
      (∀ n ≥ n₀,
        (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M)) : ℤ) =
          (TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] M : ℤ) * (n : ℤ) + ν_alg) ∧
      (∀ n ≥ n₀,
        (padicValNat ℓ (h n) : ℤ) =
          (TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] M : ℤ) * (n : ℤ) + ν_class) := by
  have hℓ : ℓ.Prime := Fact.out
  obtain ⟨n₁, ν_alg, hN₁⟩ := classTower_linear_growth_padicInt_of_mu_zero hfin hμ
  refine ⟨max n₁ N₁, ν_alg, ν_alg + (c_b : ℤ) - (c_a : ℤ), rfl,
    fun n hn ↦ (hN₁ n (le_trans (le_max_left n₁ N₁) hn)).2, fun n hn ↦ ?_⟩
  have hn₁ : n₁ ≤ n := le_trans (le_max_left n₁ N₁) hn
  have hN₁n : N₁ ≤ n := le_trans (le_max_right n₁ N₁) hn
  obtain ⟨hcard_pos, hval_alg⟩ := hN₁ n hn₁
  have hfac := congrArg (fun x : ℕ ↦ x.factorization ℓ) (hcomp n hN₁n)
  rw [Nat.factorization_mul (ha_pos n hN₁n).ne' (hh n hN₁n).ne',
    Nat.factorization_mul (hb_pos n hN₁n).ne' hcard_pos.ne',
    Finsupp.add_apply, Finsupp.add_apply,
    ← classTower_padicValNat_eq_factorization hℓ,
    ← classTower_padicValNat_eq_factorization hℓ,
    ← classTower_padicValNat_eq_factorization hℓ,
    ← classTower_padicValNat_eq_factorization hℓ,
    hva n hN₁n, hvb n hN₁n] at hfac
  omega

/-- **Unconditional Ferrero–Washington Linear-Growth Bridge**: for every prime $\ell$, finite
family of odd Dirichlet characters $\chi_i$ of fundamental conductor $4$ ($\ell = 2$) or $\ell$
($\ell \neq 2$) into a complete mixed-characteristic DVR $\mathcal{O}$ of residue char $\ell$,
the product Stickelberger module $M = \prod_i \mathcal{O}\llbracket X \rrbracket / (F_{\chi_i})$
has $\mu_{\mathcal{O}}(M) = 0$ and purely linear $\ell$-adic valuation growth along both
$\nu_{\ell, n_0, n}$ and (under finite coinvariants) $\omega_{\ell, n}$. -/
theorem classTower_ferreroWashington_linear_growth_bridge (ℓ : ℕ) [Fact ℓ.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) ℓ]
    (hℓ : (ℓ : O) ∈ maximalIdeal O) {ι : Type*} [Finite ι]
    (χ : ι → MulChar (ZMod (if ℓ = 2 then 4 * 1 else 1 * ℓ)) O)
    (hχ_odd : ∀ i, χ i (-1) = -1) :
    let F : ι → O⟦X⟧ := fun i ↦
      Iwasawa.DigitMuVanishing.primeConductorStickelbergerSeries ℓ hℓ (χ i) (hχ_odd i)
    let M := ∀ i : ι, O⟦X⟧ ⧸ Ideal.span {F i}
    TauCeti.Iwasawa.muInvariant O M = 0 ∧
      (∃ (lam nu₀ n₀ N : ℕ), n₀ ≤ N ∧ ∀ k : ℕ,
        Finite (QuotSMulTop (Iwasawa.nuSeries ℓ O n₀ (N + k)) M) ∧
        padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.nuSeries ℓ O n₀ (N + k)) M)) =
          lam * k + nu₀) ∧
      ((∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ O n) M)) →
        ∃ (n₀ : ℕ) (ν : ℤ), ∀ n ≥ n₀,
          (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ O n) M)) : ℤ) =
            ((Iwasawa.residueDegree ℓ O * Iwasawa.ramificationIndex ℓ O *
              TauCeti.Iwasawa.lambdaInvariant O M : ℕ) : ℤ) * (n : ℤ) + ν) := by
  intro F M
  have hF_mu : ∀ i : ι, (F i).muInvariant = 0 := fun i ↦
    Iwasawa.DigitMuVanishing.muInvariant_primeConductorStickelbergerSeries
      ℓ hℓ (χ i) (hχ_odd i)
  obtain ⟨_, hμ, hnu⟩ :=
    Iwasawa.DigitMuVanishing.exists_linear_val_nuSeries_pi_quotient_span (p := ℓ) F hF_mu
  refine ⟨hμ, hnu, fun hfin ↦ ?_⟩
  obtain ⟨n₀, ν, hN⟩ := classTower_linear_growth_dvr_of_mu_zero hfin hμ
  exact ⟨n₀, ν, fun n hn ↦ (hN n hn).2⟩

end LinearGrowthMuZero

/-! ### 2. Exact Odd-Character Splitting $\lambda^- = \sum_{\psi \text{ odd}} \lambda_\psi$ when
$\ell \nmid [E : \mathbb{Q}]$ -/

section OddCharacterSplitting

/-- Canonical embedding of base-ring characters $\psi : G \to^* \mathcal{O}^\times$ into
Iwasawa-algebra characters $G \to^* (\mathcal{O}\llbracket X \rrbracket)^\times$ via constant
power series `PowerSeries.C`. -/
@[expose]
def classTowerEmbedCharToPowerSeries {G O : Type*} [Group G] [CommRing O]
    (ψ : G →* Oˣ) : G →* O⟦X⟧ˣ :=
  (Units.map (PowerSeries.C (R := O)).toMonoidHom).comp ψ

/-- Constant-series evaluation of `classTowerEmbedCharToPowerSeries`. -/
@[simp]
theorem classTower_embedCharToPowerSeries_apply {G O : Type*} [Group G] [CommRing O]
    (ψ : G →* Oˣ) (g : G) :
    ((classTowerEmbedCharToPowerSeries ψ g : O⟦X⟧ˣ) : O⟦X⟧) =
      PowerSeries.C ((ψ g : Oˣ) : O) :=
  rfl

/-- $\Lambda$-linear unscaled character sum $\sum_{g \in G} C(\psi(g)^{-1}) \cdot \rho(g) \in
\mathrm{End}_{\mathcal{O}\llbracket X \rrbracket}(M)$ for an $\mathcal{O}\llbracket X
\rrbracket$-linear representation $\rho$ of $G$ and $\psi : G \to^* \mathcal{O}^\times$. -/
@[expose]
def classTowerLambdaCharSum {G O M : Type*} [Group G] [Fintype G] [CommRing O]
    [AddCommGroup M] [Module O⟦X⟧ M] (ρ : G →* (M →ₗ[O⟦X⟧] M)) (ψ : G →* Oˣ) :
    M →ₗ[O⟦X⟧] M :=
  ∑ g : G, (PowerSeries.C (((ψ g)⁻¹ : Oˣ) : O)) • ρ g

/-- $\psi$-isotypic $\mathcal{O}\llbracket X \rrbracket$-submodule
$M^\psi = \mathrm{im}(\sum_{g \in G} C(\psi(g)^{-1}) \cdot \rho(g)) \subseteq M$. -/
@[expose]
def classTowerLambdaIsotypic {G O M : Type*} [Group G] [Fintype G] [CommRing O]
    [AddCommGroup M] [Module O⟦X⟧ M] (ρ : G →* (M →ₗ[O⟦X⟧] M)) (ψ : G →* Oˣ) :
    Submodule O⟦X⟧ M :=
  LinearMap.range (classTowerLambdaCharSum ρ ψ)

private lemma classTower_lambdaCharSum_eq_unscaledCharSum {G O M : Type*} [Group G] [Fintype G]
    [CommRing O] [AddCommGroup M] [Module O⟦X⟧ M] (ρ : G →* (M →ₗ[O⟦X⟧] M))
    (ψ : G →* Oˣ) :
    classTowerLambdaCharSum ρ ψ =
      SymplecticGsp4.OddIsotypicSplit.unscaledCharSum ρ
        (classTowerEmbedCharToPowerSeries ψ) := by
  ext x
  change (∑ g : G, (PowerSeries.C (((ψ g)⁻¹ : Oˣ) : O)) • ρ g) x =
    (∑ g : G,
      ((((classTowerEmbedCharToPowerSeries ψ g)⁻¹ : O⟦X⟧ˣ) : O⟦X⟧)) • ρ g) x
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hval : (((classTowerEmbedCharToPowerSeries ψ g)⁻¹ : O⟦X⟧ˣ) : O⟦X⟧) =
      PowerSeries.C (((ψ g)⁻¹ : Oˣ) : O) := by
    rw [← map_inv, classTower_embedCharToPowerSeries_apply, map_inv]
  rw [hval]

private lemma classTower_lambdaIsotypic_eq_charIsotypicSubmodule {G O M : Type*} [Group G]
    [Fintype G] [CommRing O] [AddCommGroup M] [Module O⟦X⟧ M]
    (ρ : G →* (M →ₗ[O⟦X⟧] M)) (ψ : G →* Oˣ) :
    classTowerLambdaIsotypic ρ ψ =
      SymplecticGsp4.OddIsotypicSplit.charIsotypicSubmodule ρ
        (classTowerEmbedCharToPowerSeries ψ) := by
  change LinearMap.range (classTowerLambdaCharSum ρ ψ) =
    LinearMap.range (SymplecticGsp4.OddIsotypicSplit.unscaledCharSum ρ
      (classTowerEmbedCharToPowerSeries ψ))
  rw [classTower_lambdaCharSum_eq_unscaledCharSum]

private lemma classTower_embedCharToPowerSeries_injective {G O : Type*} [Group G] [CommRing O] :
    Function.Injective (classTowerEmbedCharToPowerSeries (G := G) (O := O)) := by
  intro ψ₁ ψ₂ h
  refine DFunLike.ext ψ₁ ψ₂ fun g ↦ Units.ext ?_
  exact PowerSeries.C_injective (congrArg Units.val (DFunLike.congr_fun h g))

/-- Over an integral domain $\mathcal{O}$, if $|G \to^* \mathcal{O}^\times| = |G|$, then the
constant-series embedding $(G \to^* \mathcal{O}^\times) \to (G \to^* (\mathcal{O}\llbracket X
\rrbracket)^\times)$ is bijective and $|G \to^* (\mathcal{O}\llbracket X \rrbracket)^\times| =
|G|$. -/
theorem classTower_embedCharToPowerSeries_bijective {G O : Type*} [Group G] [Fintype G]
    [CommRing O] [IsDomain O] (hchars : Nat.card (G →* Oˣ) = Fintype.card G) :
    Function.Bijective (classTowerEmbedCharToPowerSeries (G := G) (O := O)) ∧
      Nat.card (G →* O⟦X⟧ˣ) = Fintype.card G := by
  obtain ⟨hfinO, _⟩ :=
    SymplecticGsp4.OddIsotypicSplit.finite_and_natCard_monoidHom_units_le (Q := G) (𝒪 := O)
  obtain ⟨hfinL, hleL⟩ :=
    SymplecticGsp4.OddIsotypicSplit.finite_and_natCard_monoidHom_units_le
      (Q := G) (𝒪 := O⟦X⟧)
  have _ : Finite (G →* Oˣ) := hfinO
  have _ : Finite (G →* O⟦X⟧ˣ) := hfinL
  have hgeL : Fintype.card G ≤ Nat.card (G →* O⟦X⟧ˣ) :=
    hchars ▸ Nat.card_le_card_of_injective _ classTower_embedCharToPowerSeries_injective
  have hcardL : Nat.card (G →* O⟦X⟧ˣ) = Fintype.card G := le_antisymm hleL hgeL
  let _ : Fintype (G →* Oˣ) := Fintype.ofFinite (G →* Oˣ)
  let _ : Fintype (G →* O⟦X⟧ˣ) := Fintype.ofFinite (G →* O⟦X⟧ˣ)
  have hft : Fintype.card (G →* Oˣ) = Fintype.card (G →* O⟦X⟧ˣ) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hchars, hcardL]
  exact ⟨(Fintype.bijective_iff_injective_and_card _).mpr
    ⟨classTower_embedCharToPowerSeries_injective, hft⟩, hcardL⟩

/-- Over a local ring $\mathcal{O}$ whose residue field has characteristic $\ell$, any natural
number $n$ with $\ell \nmid n$ is a unit in both $\mathcal{O}$ and $\mathcal{O}\llbracket X
\rrbracket$. -/
theorem classTower_isUnit_natCast_of_not_dvd {ℓ n : ℕ} {O : Type*} [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) ℓ] (hndvd : ¬ ℓ ∣ n) :
    IsUnit (n : O) ∧ IsUnit (n : O⟦X⟧) := by
  have huO : IsUnit (n : O) := by
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_natCast,
      CharP.cast_eq_zero_iff (ResidueField O) ℓ]
    exact hndvd
  refine ⟨huO, ?_⟩
  have huL := huO.map (PowerSeries.C (R := O))
  rwa [map_natCast] at huL

/-- **$\Lambda$-Module Odd-Character Isotypic Direct-Product Decomposition ($\ell \nmid |G|$)**:
let $G$ be finite abelian with complex conjugation $c \in G$ ($c^2 = 1$, $c \neq 1$), $\ell$ an
odd prime with $\ell \nmid |G|$, and $\mathcal{O}$ a local integral domain of residue char $\ell$
containing all $|G|$ characters of $G$. For any $\mathcal{O}\llbracket X \rrbracket$-module $M$
with commuting $\Lambda$-linear $G$-action $\rho$ satisfying $\rho(c) = -\mathrm{id}$, there is a
finite set $S_{\mathrm{odd}} \subseteq (G \to^* \mathcal{O}^\times)$ of exact size
$2 |S_{\mathrm{odd}}| = |G|$ consisting of odd characters ($\psi(c) = -1$) together with an
$\mathcal{O}\llbracket X \rrbracket$-linear isomorphism
$(\prod_{\psi \in S_{\mathrm{odd}}} M^\psi) \simeq_{\mathcal{O}\llbracket X \rrbracket} M$. -/
theorem classTower_exists_lambda_odd_isotypic_equiv {ℓ : ℕ} [Fact ℓ.Prime] {G O M : Type*}
    [Group G] [IsMulCommutative G] [Fintype G] [CommRing O] [IsDomain O] [IsLocalRing O]
    [CharP (ResidueField O) ℓ] [AddCommGroup M] [Module O⟦X⟧ M]
    (hℓ2 : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card G)
    (hchars : Nat.card (G →* Oˣ) = Fintype.card G)
    (c : G) (ρ : G →* (M →ₗ[O⟦X⟧] M))
    (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1) (hρc : ρ c = -LinearMap.id) :
    ∃ (S_odd : Finset (G →* Oˣ)),
      2 * S_odd.card = Fintype.card G ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      Nonempty ((∀ ψ : S_odd, classTowerLambdaIsotypic ρ ψ.1) ≃ₗ[O⟦X⟧] M) := by
  classical
  have hℓ_prime : ℓ.Prime := Fact.out
  have h2_ndvd : ¬ ℓ ∣ 2 := fun hd ↦
    hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ_prime Nat.prime_two).mp hd)
  have h2L : IsUnit (2 : O⟦X⟧) := by
    simpa only [Nat.cast_ofNat] using (classTower_isUnit_natCast_of_not_dvd (O := O) h2_ndvd).2
  have hGL : IsUnit (Fintype.card G : O⟦X⟧) :=
    (classTower_isUnit_natCast_of_not_dvd (O := O) hndvd).2
  obtain ⟨hbij, hcharsL⟩ := classTower_embedCharToPowerSeries_bijective (G := G) (O := O) hchars
  let eChar : (G →* Oˣ) ≃ (G →* O⟦X⟧ˣ) := Equiv.ofBijective _ hbij
  obtain ⟨S_Λ, hSΛ_card, hSΛ_odd, ⟨eΛ⟩⟩ :=
    SymplecticGsp4.OddIsotypicSplit.exists_odd_isotypic_linearEquiv
      c ρ h2L hGL hcharsL hc_sq hc_ne hρc
  let S_odd : Finset (G →* Oˣ) := S_Λ.map eChar.symm.toEmbedding
  refine ⟨S_odd, by rw [Finset.card_map, hSΛ_card], fun ψ hψ ↦ ?_, ?_⟩
  · rw [Finset.mem_map] at hψ
    obtain ⟨χ, hχ_mem, rfl⟩ := hψ
    have hχc : χ c = -1 := hSΛ_odd χ hχ_mem
    have hact : classTowerEmbedCharToPowerSeries (eChar.symm χ) = χ := eChar.apply_symm_apply χ
    have hval := congrArg (fun f : G →* O⟦X⟧ˣ ↦ (f c : O⟦X⟧)) hact
    rw [hχc, Units.val_neg, Units.val_one] at hval
    have hC : PowerSeries.C ((eChar.symm χ c : Oˣ) : O) = PowerSeries.C (-1 : O) := by
      simpa only [classTower_embedCharToPowerSeries_apply, map_neg, map_one] using hval
    exact Units.ext (PowerSeries.C_injective hC)
  · let eIdx : S_odd ≃ S_Λ :=
      { toFun := fun ψ ↦ ⟨eChar ψ.1, by
          have hmem := ψ.2
          rw [Finset.mem_map] at hmem
          obtain ⟨χ, hχ_mem, hχ_eq⟩ := hmem
          have h1 : eChar ψ.1 = χ := by
            rw [← hχ_eq]
            exact eChar.apply_symm_apply χ
          rwa [h1]⟩
        invFun := fun χ ↦ ⟨eChar.symm χ.1, Finset.mem_map.mpr ⟨χ.1, χ.2, rfl⟩⟩
        left_inv := fun ψ ↦ Subtype.ext (eChar.symm_apply_apply ψ.1)
        right_inv := fun χ ↦ Subtype.ext (eChar.apply_symm_apply χ.1) }
    have hsub_eq (χ : S_Λ) : classTowerLambdaIsotypic ρ (eIdx.symm χ).1 =
        SymplecticGsp4.OddIsotypicSplit.charIsotypicSubmodule ρ χ.1 := by
      rw [classTower_lambdaIsotypic_eq_charIsotypicSubmodule]
      exact congrArg (SymplecticGsp4.OddIsotypicSplit.charIsotypicSubmodule ρ)
        (eChar.apply_symm_apply χ.1)
    let ePi :=
      (LinearEquiv.piCongrLeft' O⟦X⟧
        (fun ψ : S_odd ↦ classTowerLambdaIsotypic ρ ψ.1) eIdx).trans
      (LinearEquiv.piCongrRight fun χ : S_Λ ↦ LinearEquiv.ofEq _ _ (hsub_eq χ))
    exact ⟨ePi.trans eΛ⟩

private lemma classTower_charIdeal_pi {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {ι : Type*} [Fintype ι] (N : ι → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module O⟦X⟧ (N i)] [∀ i, Module.Finite O⟦X⟧ (N i)]
    (htors : ∀ i, Module.IsTorsion O⟦X⟧ (N i)) :
    Module.IsTorsion O⟦X⟧ (∀ i : ι, N i) ∧
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (∀ i : ι, N i) =
        ∏ i : ι, TauCeti.Iwasawa.charIdeal O⟦X⟧ (N i) := by
  classical
  have hPi_tors : Module.IsTorsion O⟦X⟧ (∀ i : ι, N i) := fun x ↦ by
    choose c hc using fun i ↦ @htors i (x i)
    refine ⟨∏ i : ι, c i, funext fun i ↦ ?_⟩
    change ((∏ j : ι, c j : nonZeroDivisors O⟦X⟧) : O⟦X⟧) • x i = 0
    have hcoe : ((∏ j : ι, c j : nonZeroDivisors O⟦X⟧) : O⟦X⟧) =
        ∏ j : ι, (c j : O⟦X⟧) :=
      map_prod (nonZeroDivisors O⟦X⟧).subtype c Finset.univ
    rw [hcoe, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    have hci : (c i : O⟦X⟧) • x i = 0 := hc i
    rw [hci, smul_zero]
  refine ⟨hPi_tors, ?_⟩
  have heqv := LinearEquiv.ofTop (Submodule.torsion O⟦X⟧ (∀ i : ι, N i))
    (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@hPi_tors x))
  let D (i : ι) := TauCeti.Iwasawa.charDivisor O⟦X⟧ (Submodule.torsion O⟦X⟧ (N i))
  have hsum_prod (s : Finset ι) : ((∑ i ∈ s, D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) =
      ∏ i ∈ s, ((D i).prod fun 𝔮 m ↦ 𝔮.asIdeal ^ m) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
        (fun _ _ _ ↦ pow_add _ _ _), ih, Finset.prod_insert hi]
  rw [TauCeti.Iwasawa.charIdeal_def, ← heqv.charDivisor_eq,
    TauCeti.Iwasawa.charDivisor_torsion_pi, hsum_prod Finset.univ]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have heq_i := LinearEquiv.ofTop (Submodule.torsion O⟦X⟧ (N i))
    (eq_top_iff.mpr fun x _ ↦ (Submodule.mem_torsion_iff x).mpr (@htors i x))
  dsimp only [D]
  rw [heq_i.charDivisor_eq, ← TauCeti.Iwasawa.charIdeal_def]

private def classTower_quotSMulTopPiEquiv {A : Type*} [CommRing A] (g : A) {ι : Type*}
    (N : ι → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)] :
    QuotSMulTop g (∀ i : ι, N i) ≃ₗ[A] ∀ i : ι, QuotSMulTop g (N i) := by
  let pMap : (∀ i : ι, N i) →ₗ[A] ∀ i : ι, QuotSMulTop g (N i) :=
    LinearMap.pi fun i ↦ (g • (⊤ : Submodule A (N i))).mkQ ∘ₗ LinearMap.proj i
  have hp_ker : LinearMap.ker pMap = g • (⊤ : Submodule A (∀ i : ι, N i)) := by
    ext y
    simp only [pMap, LinearMap.mem_ker, funext_iff, LinearMap.pi_apply, LinearMap.comp_apply,
      Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun h ↦ ?_, fun ⟨z, _, hz⟩ i ↦ ⟨z i, trivial, hz i⟩⟩
    choose z _ hz using h
    exact ⟨z, trivial, hz⟩
  have hp_surj : Function.Surjective pMap := fun q ↦ by
    choose z hz using fun i ↦ Submodule.Quotient.mk_surjective _ (q i)
    exact ⟨z, funext hz⟩
  exact (Submodule.quotEquivOfEq _ _ hp_ker).symm.trans
    (LinearMap.quotKerEquivOfSurjective pMap hp_surj)

private def classTower_quotSMulTopEquivOfLinearEquiv {A M N : Type*} [CommRing A] (g : A)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    QuotSMulTop g M ≃ₗ[A] QuotSMulTop g N :=
  Submodule.Quotient.equiv (g • (⊤ : Submodule A M)) (g • (⊤ : Submodule A N)) e <| by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top,
      true_and]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (map_smul e g x).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨g • e.symm w, ⟨e.symm w, rfl⟩, by
        rw [map_smul]; change g • e (e.symm w) = g • w; rw [e.apply_symm_apply]⟩

/-- **Exact Odd-Character Splitting of $\mu$, $\lambda^- = \sum_{\psi \text{ odd}} \lambda_\psi$,
Characteristic Polynomials, and Characteristic Ideals ($\ell \nmid [E : \mathbb{Q}]$)**:
under the hypotheses of `classTower_exists_lambda_odd_isotypic_equiv` over a DVR $\mathcal{O}$
with finitely generated $\mathcal{O}\llbracket X \rrbracket$-module $M$:
1. $\mu_{\mathcal{O}}(M) = \sum_{\psi \in S_{\mathrm{odd}}} \mu_{\mathcal{O}}(M^\psi)$;
2. $\lambda_{\mathcal{O}}(M) = \sum_{\psi \in S_{\mathrm{odd}}} \lambda_{\mathcal{O}}(M^\psi)$;
3. $F_M = \prod_{\psi \in S_{\mathrm{odd}}} F_{M^\psi}$;
4. if $M$ is $\Lambda$-torsion, every $M^\psi$ is $\Lambda$-torsion and
   $\mathrm{char}_\Lambda(M) = \prod_{\psi \in S_{\mathrm{odd}}} \mathrm{char}_\Lambda(M^\psi)$;
5. for every $g \in \Lambda$,
   $M / g M \simeq_\Lambda \prod_{\psi \in S_{\mathrm{odd}}} M^\psi / g M^\psi$. -/
theorem classTower_odd_character_invariants_splitting {ℓ : ℕ} [Fact ℓ.Prime] {G O M : Type*}
    [Group G] [IsMulCommutative G] [Fintype G] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) ℓ]
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hℓ2 : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card G)
    (hchars : Nat.card (G →* Oˣ) = Fintype.card G)
    (c : G) (ρ : G →* (M →ₗ[O⟦X⟧] M))
    (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1) (hρc : ρ c = -LinearMap.id) :
    ∃ (S_odd : Finset (G →* Oˣ)),
      2 * S_odd.card = Fintype.card G ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      TauCeti.Iwasawa.muInvariant O M =
        ∑ ψ ∈ S_odd, TauCeti.Iwasawa.muInvariant O (classTowerLambdaIsotypic ρ ψ) ∧
      TauCeti.Iwasawa.lambdaInvariant O M =
        ∑ ψ ∈ S_odd, TauCeti.Iwasawa.lambdaInvariant O (classTowerLambdaIsotypic ρ ψ) ∧
      TauCeti.Iwasawa.charPoly O M =
        ∏ ψ ∈ S_odd, TauCeti.Iwasawa.charPoly O (classTowerLambdaIsotypic ρ ψ) ∧
      (Module.IsTorsion O⟦X⟧ M →
        (∀ ψ ∈ S_odd, Module.IsTorsion O⟦X⟧ (classTowerLambdaIsotypic ρ ψ)) ∧
        TauCeti.Iwasawa.charIdeal O⟦X⟧ M =
          ∏ ψ ∈ S_odd,
            TauCeti.Iwasawa.charIdeal O⟦X⟧ (classTowerLambdaIsotypic ρ ψ)) ∧
      (∀ g : O⟦X⟧, Nonempty (QuotSMulTop g M ≃ₗ[O⟦X⟧]
        ∀ ψ : S_odd, QuotSMulTop g (classTowerLambdaIsotypic ρ ψ.1))) := by
  classical
  have _ : IsNoetherian O⟦X⟧ M := isNoetherian_of_isNoetherianRing_of_finite O⟦X⟧ M
  have _ (ψ : G →* Oˣ) : Module.Finite O⟦X⟧ (classTowerLambdaIsotypic ρ ψ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨S_odd, hcard, hodd, ⟨e⟩⟩ :=
    classTower_exists_lambda_odd_isotypic_equiv hℓ2 hndvd hchars c ρ hc_sq hc_ne hρc
  have hμ : TauCeti.Iwasawa.muInvariant O M =
      ∑ ψ ∈ S_odd, TauCeti.Iwasawa.muInvariant O (classTowerLambdaIsotypic ρ ψ) := by
    rw [← e.muInvariant_eq, TauCeti.Iwasawa.muInvariant_pi, ← Finset.sum_attach S_odd]
    rfl
  have hlam : TauCeti.Iwasawa.lambdaInvariant O M =
      ∑ ψ ∈ S_odd, TauCeti.Iwasawa.lambdaInvariant O (classTowerLambdaIsotypic ρ ψ) := by
    rw [← e.lambdaInvariant_eq, TauCeti.Iwasawa.lambdaInvariant_pi, ← Finset.sum_attach S_odd]
    rfl
  have hpoly : TauCeti.Iwasawa.charPoly O M =
      ∏ ψ ∈ S_odd, TauCeti.Iwasawa.charPoly O (classTowerLambdaIsotypic ρ ψ) := by
    rw [← e.charPoly_eq, TauCeti.Iwasawa.charPoly_pi, ← Finset.prod_attach S_odd]
    rfl
  refine ⟨S_odd, hcard, hodd, hμ, hlam, hpoly, fun hM_tors ↦ ?_, fun g ↦ ?_⟩
  · have htors_sub :
        ∀ ψ : S_odd, Module.IsTorsion O⟦X⟧ (classTowerLambdaIsotypic ρ ψ.1) :=
      fun ψ ↦ hM_tors.of_injective (classTowerLambdaIsotypic ρ ψ.1).injective_subtype
    refine ⟨fun ψ hψ ↦ htors_sub ⟨ψ, hψ⟩, ?_⟩
    rw [← e.charIdeal_eq, (classTower_charIdeal_pi (O := O)
      (fun ψ : S_odd ↦ classTowerLambdaIsotypic ρ ψ.1) htors_sub).2,
      ← Finset.prod_attach S_odd]
    rfl
  · exact ⟨(classTower_quotSMulTopEquivOfLinearEquiv g e.symm).trans
      (classTower_quotSMulTopPiEquiv g (fun ψ : S_odd ↦ classTowerLambdaIsotypic ρ ψ.1))⟩

/-- **Simultaneous Splitting of Tower Growth $(\lambda^-, \nu^-)$ across Odd Characters over
$\mathbb{Z}_\ell$ ($\mu = 0$, $\ell \nmid |G|$)**:
if $\mu_{\mathbb{Z}_\ell}(M) = 0$ and every coinvariant $M / \omega_{\ell, n} M$ is finite, then
every odd-character summand $M^\psi$ satisfies $\mu_{\mathbb{Z}_\ell}(M^\psi) = 0$, layer
valuations add across $\psi \in S_{\mathrm{odd}}$, and past a common threshold $n_0$ every
component grows linearly with slope $\lambda_\psi$ and intercept $\nu_\psi$ summing to
$\lambda^- = \sum_{\psi \in S_{\mathrm{odd}}} \lambda_\psi$ and
$\nu^- = \sum_{\psi \in S_{\mathrm{odd}}} \nu_\psi$. -/
theorem classTower_odd_character_linear_growth_splitting {ℓ : ℕ} [Fact ℓ.Prime] {G M : Type*}
    [Group G] [IsMulCommutative G] [Fintype G] [AddCommGroup M] [Module ℤ_[ℓ]⟦X⟧ M]
    [Module.Finite ℤ_[ℓ]⟦X⟧ M]
    (hℓ2 : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card G)
    (hchars : Nat.card (G →* ℤ_[ℓ]ˣ) = Fintype.card G)
    (c : G) (ρ : G →* (M →ₗ[ℤ_[ℓ]⟦X⟧] M))
    (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1) (hρc : ρ c = -LinearMap.id)
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M))
    (hμ : TauCeti.Iwasawa.muInvariant ℤ_[ℓ] M = 0) :
    ∃ (S_odd : Finset (G →* ℤ_[ℓ]ˣ)) (n₀ : ℕ) (ν_char : (G →* ℤ_[ℓ]ˣ) → ℤ),
      2 * S_odd.card = Fintype.card G ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      (∀ ψ ∈ S_odd,
        TauCeti.Iwasawa.muInvariant ℤ_[ℓ] (classTowerLambdaIsotypic ρ ψ) = 0) ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] M =
        ∑ ψ ∈ S_odd,
          TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] (classTowerLambdaIsotypic ρ ψ) ∧
      (∀ n : ℕ,
        padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M)) =
          ∑ ψ ∈ S_odd, padicValNat ℓ
            (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n)
              (classTowerLambdaIsotypic ρ ψ)))) ∧
      (∀ ψ ∈ S_odd, ∀ n ≥ n₀,
        (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n)
          (classTowerLambdaIsotypic ρ ψ))) : ℤ) =
          (TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ]
            (classTowerLambdaIsotypic ρ ψ) : ℤ) * (n : ℤ) + ν_char ψ) ∧
      (∀ n ≥ n₀,
        (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M)) : ℤ) =
          (TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] M : ℤ) * (n : ℤ) +
            ∑ ψ ∈ S_odd, ν_char ψ) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have _ : IsNoetherian ℤ_[ℓ]⟦X⟧ M :=
    isNoetherian_of_isNoetherianRing_of_finite ℤ_[ℓ]⟦X⟧ M
  have _ (ψ : G →* ℤ_[ℓ]ˣ) :
      Module.Finite ℤ_[ℓ]⟦X⟧ (classTowerLambdaIsotypic ρ ψ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨S_odd, hcard, hodd, hμ_sum, hlam_sum, _, _, hquot⟩ :=
    classTower_odd_character_invariants_splitting (ℓ := ℓ) (O := ℤ_[ℓ])
      hℓ2 hndvd hchars c ρ hc_sq hc_ne hρc
  have hμ_each : ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.muInvariant ℤ_[ℓ] (classTowerLambdaIsotypic ρ ψ) = 0 :=
    Finset.sum_eq_zero_iff.mp (hμ_sum.symm.trans hμ)
  have hfin_each : ∀ ψ ∈ S_odd, ∀ n : ℕ,
      Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n)
        (classTowerLambdaIsotypic ρ ψ)) := fun ψ hψ n ↦ by
    obtain ⟨eQ⟩ := hquot (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n)
    have _ := Finite.of_equiv _ eQ.toEquiv
    exact Finite.of_surjective (fun f : (∀ χ : S_odd,
        QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) (classTowerLambdaIsotypic ρ χ.1)) ↦
        f ⟨ψ, hψ⟩)
      (fun y ↦ ⟨fun χ ↦ if h : χ = ⟨ψ, hψ⟩ then h ▸ y else 0, by simp⟩)
  have hprod_val (s : Finset S_odd) (f : S_odd → ℕ) (hf : ∀ i ∈ s, 0 < f i) :
      padicValNat ℓ (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat ℓ (f i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, classTower_padicValNat_eq_factorization hℓ,
        Nat.factorization_one, Finsupp.zero_apply]
    | insert a s ha ih =>
      have h1 : 0 < f a := hf a (Finset.mem_insert_self a s)
      have h2 : 0 < ∏ i ∈ s, f i :=
        Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        classTower_padicValNat_eq_factorization hℓ, Nat.factorization_mul h1.ne' h2.ne',
        Finsupp.add_apply, ← classTower_padicValNat_eq_factorization hℓ,
        ← classTower_padicValNat_eq_factorization hℓ,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
  have hval_split : ∀ n : ℕ,
      padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M)) =
        ∑ ψ ∈ S_odd, padicValNat ℓ
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n)
            (classTowerLambdaIsotypic ρ ψ))) := fun n ↦ by
    obtain ⟨eQ⟩ := hquot (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n)
    have _ (χ : S_odd) := hfin_each χ.1 χ.2 n
    rw [Nat.card_congr eQ.toEquiv, Nat.card_pi,
      hprod_val Finset.univ _ fun _ _ ↦ Nat.card_pos, ← Finset.sum_attach S_odd]
    rfl
  choose n_ψ ν_ψ hN_ψ using fun ψ : S_odd ↦
    classTower_linear_growth_padicInt_of_mu_zero (hfin_each ψ.1 ψ.2) (hμ_each ψ.1 ψ.2)
  let n₀ : ℕ := Finset.univ.sup n_ψ
  let ν_char : (G →* ℤ_[ℓ]ˣ) → ℤ :=
    fun ψ ↦ if h : ψ ∈ S_odd then ν_ψ ⟨ψ, h⟩ else 0
  have hchar_eq : ∀ ψ ∈ S_odd, ∀ n ≥ n₀,
      (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n)
        (classTowerLambdaIsotypic ρ ψ))) : ℤ) =
        (TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ]
          (classTowerLambdaIsotypic ρ ψ) : ℤ) * (n : ℤ) + ν_char ψ :=
    fun ψ hψ n hn ↦ by
    have hle : n_ψ ⟨ψ, hψ⟩ ≤ n₀ :=
      Finset.le_sup (f := n_ψ) (Finset.mem_univ (⟨ψ, hψ⟩ : S_odd))
    simpa only [ν_char, dite_eq_left_of_eq_true (eq_true hψ)] using
      (hN_ψ ⟨ψ, hψ⟩ n (hle.trans hn)).2
  refine ⟨S_odd, n₀, ν_char, hcard, hodd, hμ_each, hlam_sum, hval_split, hchar_eq,
    fun n hn ↦ ?_⟩
  rw [hval_split n, Nat.cast_sum,
    Finset.sum_congr rfl (fun ψ hψ ↦ hchar_eq ψ hψ n hn), Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Nat.cast_sum, ← hlam_sum]

end OddCharacterSplitting

/-! ### 3. Explicit Finite-Level Colength Transfer to Odd-Character $L$-Value Valuations -/

section ColengthTransfer

private lemma classTower_length_self_eq_top {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] : Module.length O O = ⊤ := by
  rw [ENat.eq_top_iff_forall_ge]
  intro m
  rw [← IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (R := O) m]
  exact Module.length_le_of_surjective (maximalIdeal O ^ m).mkQ (Submodule.mkQ_surjective _)

private lemma classTower_finite_and_natCard_of_length_ne_top {O T : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [AddCommGroup T] [Module O T] (hlen : Module.length O T ≠ ⊤) :
    Finite T ∧ Nat.card T = Nat.card (ResidueField O) ^ (Module.length O T).toNat := by
  classical
  have hfl : IsFiniteLength O T := Module.length_ne_top_iff.mp hlen
  have _ : IsNoetherian O T := (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have htors : Module.IsTorsion O T := fun x ↦ by
    have hker : LinearMap.ker (LinearMap.toSpanSingleton O T x) ≠ ⊥ := fun hbot ↦ by
      have hle := Module.length_le_of_injective _ (LinearMap.ker_eq_bot.mp hbot)
      rw [classTower_length_self_eq_top (O := O)] at hle
      exact hlen (top_le_iff.mp hle)
    obtain ⟨r, hr_mem, hr_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr_ne⟩, LinearMap.mem_ker.mp hr_mem⟩
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  have hI (i : ι) : O ∙ q i ^ k i = maximalIdeal O ^ k i := by
    rw [Ideal.submodule_span_eq, (hq i).maximalIdeal_eq, Ideal.span_singleton_pow]
  let ePi : T ≃ₗ[O] ∀ i : ι, O ⧸ maximalIdeal O ^ k i :=
    e.trans ((DirectSum.linearEquivFunOnFintype O ι _).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i)))
  have hlen_sum : Module.length O T = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [ePi.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal O (k i)
  have _ (i : ι) : Finite (O ⧸ maximalIdeal O ^ k i) :=
    Nat.finite_of_card_ne_zero <| by
      rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]
      exact pow_ne_zero _ Nat.card_pos.ne'
  refine ⟨Finite.of_equiv _ ePi.symm.toEquiv, ?_⟩
  have hpow (s : Finset ι) :
      ∏ i ∈ s, Nat.card (ResidueField O) ^ k i =
        Nat.card (ResidueField O) ^ ∑ i ∈ s, k i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
  rw [Nat.card_congr ePi.toEquiv, Nat.card_pi, hlen_sum, ENat.toNat_natCast, ← hpow Finset.univ]
  exact Finset.prod_congr rfl fun i _ ↦
    TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow (k i)

private lemma classTower_isPseudoNullFree_submodule {O M : Type*} [CommRing O]
    [AddCommGroup M] [Module O⟦X⟧ M]
    [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M] (N : Submodule O⟦X⟧ M) :
    TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ N :=
  TauCeti.Iwasawa.isPseudoNullFree_iff.mpr fun P hP ↦ by
    let Q : Submodule O⟦X⟧ M := P.map N.subtype
    let ePQ : P ≃ₗ[O⟦X⟧] Q := Submodule.equivMapOfInjective N.subtype N.injective_subtype P
    have hQ : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ Q :=
      hP.of_surjective ePQ.toLinearMap ePQ.surjective
    have hQbot : Q = ⊥ :=
      TauCeti.Iwasawa.isPseudoNullFree_iff.mp ‹TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M› Q hQ
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hxQ : (x : M) ∈ Q := ⟨x, hx, rfl⟩
    rw [hQbot, Submodule.mem_bot] at hxQ
    exact Subtype.ext hxQ

private lemma classTower_mu_and_lambda_of_charIdeal_eq_span {O N : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [AddCommGroup N] [Module O⟦X⟧ N]
    (hN : Module.IsTorsion O⟦X⟧ N) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ N = Ideal.span {f}) (hf : f ≠ 0) :
    ((TauCeti.Iwasawa.muInvariant O N : ℕ∞) = f.muInvariant) ∧
      TauCeti.Iwasawa.lambdaInvariant O N = f.lambdaInvariant := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hchar2 := TauCeti.Iwasawa.charIdeal_eq_span_C_pow_mul_charPoly hϖ hN
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (hchar.symm.trans hchar2)
  have hP := TauCeti.Iwasawa.isDistinguishedAt_charPoly (O := O) (M := N)
  have hμP : ((TauCeti.Iwasawa.charPoly O N : O[X]) : O⟦X⟧).muInvariant = 0 :=
    Iwasawa.DigitMuVanishing.muInvariant_coe_eq_zero_of_monic hP.monic
  have hlamP : ((TauCeti.Iwasawa.charPoly O N : O[X]) : O⟦X⟧).lambdaInvariant =
      (TauCeti.Iwasawa.charPoly O N).natDegree := by
    refine PowerSeries.lambdaInvariant_eq_iff.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [Polynomial.coeff_coe, hP.monic.coeff_natDegree, IsDiscreteValuationRing.addVal_one, hμP]
    · rw [Polynomial.coeff_coe, hμP]
      have hmem := hP.1.mem hi
      rw [mem_maximalIdeal, mem_nonunits_iff,
        ← IsDiscreteValuationRing.addVal_eq_zero_iff] at hmem
      exact pos_iff_ne_zero.mpr hmem
  have hμC : (PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O N) : O⟦X⟧).muInvariant =
      (TauCeti.Iwasawa.muInvariant O N : ℕ∞) := by
    rw [PowerSeries.muInvariant_C, IsDiscreteValuationRing.addVal_pow,
      TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr hϖ,
      nsmul_eq_mul, mul_one]
  have hlamC :
      (PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O N) : O⟦X⟧).lambdaInvariant = 0 := by
    refine PowerSeries.lambdaInvariant_eq_iff.mpr ⟨?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    rw [PowerSeries.coeff_zero_C, hμC, IsDiscreteValuationRing.addVal_pow,
      TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr hϖ,
      nsmul_eq_mul, mul_one]
  have hC_ne : (PowerSeries.C (ϖ ^ TauCeti.Iwasawa.muInvariant O N) : O⟦X⟧) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.constantCoeff (R := O)) h0
    rw [PowerSeries.constantCoeff_C, map_zero] at h1
    exact pow_ne_zero _ hϖ.ne_zero h1
  have hP_ne : ((TauCeti.Iwasawa.charPoly O N : O[X]) : O⟦X⟧) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff (TauCeti.Iwasawa.charPoly O N).natDegree) h0
    rw [Polynomial.coeff_coe, hP.monic.coeff_natDegree, map_zero] at h1
    exact one_ne_zero h1
  have hμ_eq : f.muInvariant = (TauCeti.Iwasawa.muInvariant O N : ℕ∞) := by
    have h1 := congrArg PowerSeries.muInvariant hu
    rw [PowerSeries.muInvariant_mul, PowerSeries.muInvariant_mul,
      PowerSeries.muInvariant_eq_zero_of_isUnit u.isUnit, add_zero, hμC, hμP, add_zero] at h1
    exact h1
  have hlam_eq : f.lambdaInvariant = TauCeti.Iwasawa.lambdaInvariant O N := by
    have h1 := congrArg PowerSeries.lambdaInvariant hu
    rw [PowerSeries.lambdaInvariant_mul hf u.ne_zero,
      PowerSeries.lambdaInvariant_eq_zero_of_isUnit u.isUnit, add_zero,
      PowerSeries.lambdaInvariant_mul hC_ne hP_ne, hlamC, zero_add, hlamP,
      ← TauCeti.Iwasawa.lambdaInvariant_def] at h1
    exact h1
  exact ⟨hμ_eq.symm, hlam_eq.symm⟩

/-- **Exact Base-Level ($X = 0$) Colength, Cardinality, and Fitting-Ideal Transfer**:
for a finitely generated torsion pseudo-null-free $\mathcal{O}\llbracket X \rrbracket$-module $N$
over a complete mixed-characteristic DVR $\mathcal{O}$ of residue characteristic $\ell$ with
$\mathrm{char}_\Lambda(N) = (f)$ and $f(0) \neq 0$:
1. $N[X] = 0$ and $N / X N$ is finite;
2. $\mathrm{length}_{\mathcal{O}}(N / X N) = v_{\mathcal{O}}(f(0))$;
3. $|N / X N| = |\mathcal{O}/\mathfrak{m}|^{v_{\mathcal{O}}(f(0))}$ and
   $v_\ell(|N / X N|) = f(\mathcal{O}/\mathbb{Z}_\ell) \cdot v_{\mathcal{O}}(f(0))$;
4. $\mathrm{Fitt}_0^{\Lambda}(N) = (f)$ and base change modulo $(X)$ identifies
   $\mathrm{Fitt}_0^{\Lambda/(X)}(N / X N)$ with the image of $(f)$. -/
theorem classTower_base_level_colength_and_fitting_transfer {ℓ : ℕ} [Fact ℓ.Prime]
    {O N : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (ResidueField O)] [CharP (ResidueField O) ℓ]
    [AddCommGroup N] [Module O N] [Module O⟦X⟧ N] [IsScalarTower O O⟦X⟧ N]
    [Module.Finite O⟦X⟧ N] [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ N]
    (hN : Module.IsTorsion O⟦X⟧ N) {f : O⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ N = Ideal.span {f}) (hf0 : f.constantCoeff ≠ 0) :
    Subsingleton (Submodule.torsionBy O⟦X⟧ N (PowerSeries.X : O⟦X⟧)) ∧
      Finite (QuotSMulTop (PowerSeries.X : O⟦X⟧) N) ∧
      Module.length O (QuotSMulTop (PowerSeries.X : O⟦X⟧) N) =
        IsDiscreteValuationRing.addVal O f.constantCoeff ∧
      Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) N) =
        Nat.card (ResidueField O) ^ (IsDiscreteValuationRing.addVal O f.constantCoeff).toNat ∧
      padicValNat ℓ (Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) N)) =
        Iwasawa.residueDegree ℓ O * (IsDiscreteValuationRing.addVal O f.constantCoeff).toNat ∧
      TauCeti.fittingIdeal O⟦X⟧ N 0 = Ideal.span {f} ∧
      TauCeti.fittingIdeal (O⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : O⟦X⟧)})
        (N ⧸ (Ideal.span {(PowerSeries.X : O⟦X⟧)} • (⊤ : Submodule O⟦X⟧ N))) 0 =
        (Ideal.span {f}).map (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : O⟦X⟧)})) := by
  have hsub := Iwasawa.subsingleton_torsionBy_X_of_isPseudoNullFree hN hchar hf0
  obtain ⟨hlen_eq, _, hlen_ne_top⟩ :=
    Iwasawa.eulerChar_length_enat_eq_addVal_constantCoeff hN hchar hf0
  have htors0 : Module.length O (Submodule.torsionBy O⟦X⟧ N (PowerSeries.X : O⟦X⟧)) = 0 :=
    Module.length_eq_zero_iff.mpr hsub
  rw [htors0, zero_add] at hlen_eq
  obtain ⟨hfin, hcard⟩ := classTower_finite_and_natCard_of_length_ne_top hlen_ne_top
  rw [hlen_eq] at hcard
  have hval : padicValNat ℓ (Nat.card (QuotSMulTop (PowerSeries.X : O⟦X⟧) N)) =
      Iwasawa.residueDegree ℓ O * (IsDiscreteValuationRing.addVal O f.constantCoeff).toNat := by
    rw [hcard, Iwasawa.natCard_residueField_eq_pow_residueDegree ℓ O, ← pow_mul,
      classTower_padicValNat_eq_factorization (Fact.out : ℓ.Prime),
      (Fact.out : ℓ.Prime).factorization_pow, Finsupp.single_eq_same]
  have hfitt : TauCeti.fittingIdeal O⟦X⟧ N 0 = Ideal.span {f} := by
    rw [← hchar]
    exact (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hN).mpr inferInstance
  have hfittQ := TauCeti.Iwasawa.fittingIdeal_quotient_smul_top
    (R := O⟦X⟧) (M := N) (Ideal.span {(PowerSeries.X : O⟦X⟧)}) 0
  rw [hfitt] at hfittQ
  exact ⟨hsub, hfin, hlen_eq, hcard, hval, hfitt, hfittQ⟩

/-- **Base-to-Tower Divisibility Transfer under $\mu = 0$**:
for any $f \in \mathcal{O}\llbracket X \rrbracket$ with $\mu(f) = 0$:
1. $f(0) \in \mathfrak{m}_{\mathcal{O}} \iff 1 \le \lambda(f)$ (every non-unit base-level
   $L$-value forces strictly positive $\lambda$-invariant);
2. $f(0) \notin \mathfrak{m}_{\mathcal{O}} \iff \lambda(f) = 0$. -/
theorem classTower_base_divisibility_iff_pos_lambda {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {f : O⟦X⟧} (hμ : f.muInvariant = 0) :
    (f.constantCoeff ∈ maximalIdeal O ↔ 1 ≤ f.lambdaInvariant) ∧
    (f.constantCoeff ∉ maximalIdeal O ↔ f.lambdaInvariant = 0) := by
  have hiff0 : f.constantCoeff ∉ maximalIdeal O ↔ f.lambdaInvariant = 0 := by
    constructor
    · intro hnot
      refine PowerSeries.lambdaInvariant_eq_iff.mpr
        ⟨?_, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hμ]
      rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hnot
      exact IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hnot
    · intro h0
      have hnot := Iwasawa.DigitMuVanishing.coeff_lambdaInvariant_notMem_of_mu_eq_zero hμ
      rwa [h0, PowerSeries.coeff_zero_eq_constantCoeff] at hnot
  refine ⟨?_, hiff0⟩
  constructor
  · intro hmem
    by_contra hlt
    exact (hiff0.mpr (by omega)) hmem
  · intro hge
    by_contra hnot
    have h0 := hiff0.mp hnot
    omega

/-- **Master Finite-Level Colength & Asymptotic Tower-Growth Transfer across Odd Characters**:
under odd-character splitting for a torsion pseudo-null-free $M$ with finite coinvariants and
$\mathrm{char}_\Lambda(M^\psi) = (L_\psi)$ ($\mu(L_\psi) = 0$, $L_\psi(0) \neq 0$):
$\mu_{\mathcal{O}}(M) = 0$, $\lambda_{\mathcal{O}}(M) = \sum_{\psi \in S_{\mathrm{odd}}}
\lambda(L_\psi)$, $\mathrm{length}_{\mathcal{O}}(M / \omega_{\ell, 0} M) = \sum_{\psi \in
S_{\mathrm{odd}}} v_{\mathcal{O}}(L_\psi(0))$, linear growth holds with slope
$f e \sum \lambda(L_\psi)$, and any $L_\psi(0) \in \mathfrak{m}_{\mathcal{O}}$ forces both
$1 \le \mathrm{length}_{\mathcal{O}}(M / \omega_{\ell, 0} M)$ and
$1 \le \lambda_{\mathcal{O}}(M)$. -/
theorem classTower_oddIsotypic_colength_and_tower_transfer {ℓ : ℕ} [Fact ℓ.Prime]
    {G O M : Type*} [Group G] [IsMulCommutative G] [Fintype G] [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] [CharP (ResidueField O) ℓ]
    [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] [TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ M]
    (hℓ2 : ℓ ≠ 2) (hndvd : ¬ ℓ ∣ Fintype.card G)
    (hchars : Nat.card (G →* Oˣ) = Fintype.card G)
    (c : G) (ρ : G →* (M →ₗ[O⟦X⟧] M))
    (hc_sq : c ^ 2 = 1) (hc_ne : c ≠ 1) (hρc : ρ c = -LinearMap.id)
    (hM_tors : Module.IsTorsion O⟦X⟧ M)
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries ℓ O n) M))
    (L : (G →* Oˣ) → O⟦X⟧)
    (hL_char : ∀ ψ : G →* Oˣ, ψ c = -1 →
      TauCeti.Iwasawa.charIdeal O⟦X⟧ (classTowerLambdaIsotypic ρ ψ) = Ideal.span {L ψ})
    (hL_mu : ∀ ψ : G →* Oˣ, ψ c = -1 → (L ψ).muInvariant = 0)
    (hL_c0 : ∀ ψ : G →* Oˣ, ψ c = -1 → (L ψ).constantCoeff ≠ 0) :
    ∃ (S_odd : Finset (G →* Oˣ)) (n₀ : ℕ) (ν : ℤ),
      2 * S_odd.card = Fintype.card G ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      TauCeti.Iwasawa.muInvariant O M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant O M = ∑ ψ ∈ S_odd, (L ψ).lambdaInvariant ∧
      Module.length O (QuotSMulTop (Iwasawa.omegaSeries ℓ O 0) M) =
        ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal O (L ψ).constantCoeff ∧
      padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ O 0) M)) =
        Iwasawa.residueDegree ℓ O *
          ∑ ψ ∈ S_odd, (IsDiscreteValuationRing.addVal O (L ψ).constantCoeff).toNat ∧
      (∀ n ≥ n₀,
        (padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ O n) M)) : ℤ) =
          ((Iwasawa.residueDegree ℓ O * Iwasawa.ramificationIndex ℓ O *
            (∑ ψ ∈ S_odd, (L ψ).lambdaInvariant) : ℕ) : ℤ) * (n : ℤ) + ν) ∧
      ((∃ ψ ∈ S_odd, (L ψ).constantCoeff ∈ maximalIdeal O) →
        1 ≤ (Module.length O (QuotSMulTop (Iwasawa.omegaSeries ℓ O 0) M)).toNat ∧
        1 ≤ TauCeti.Iwasawa.lambdaInvariant O M) := by
  classical
  have hℓ : ℓ.Prime := Fact.out
  have _ : IsNoetherian O⟦X⟧ M := isNoetherian_of_isNoetherianRing_of_finite O⟦X⟧ M
  have _ (ψ : G →* Oˣ) : Module.Finite O⟦X⟧ (classTowerLambdaIsotypic ρ ψ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨S_odd, hcard, hodd, hμ_sum, hlam_sum, _, htors_pack, hquot⟩ :=
    classTower_odd_character_invariants_splitting (ℓ := ℓ) (O := O)
      hℓ2 hndvd hchars c ρ hc_sq hc_ne hρc
  obtain ⟨htors_each, _⟩ := htors_pack hM_tors
  have hL_ne : ∀ ψ ∈ S_odd, L ψ ≠ 0 := fun ψ hψ h0 ↦
    hL_c0 ψ (hodd ψ hψ) (by rw [h0, map_zero])
  have hinv_each : ∀ ψ ∈ S_odd,
      TauCeti.Iwasawa.muInvariant O (classTowerLambdaIsotypic ρ ψ) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant O (classTowerLambdaIsotypic ρ ψ) =
        (L ψ).lambdaInvariant := by
    intro ψ hψ
    obtain ⟨hμ_e, hlam_e⟩ := classTower_mu_and_lambda_of_charIdeal_eq_span
      (htors_each ψ hψ) (hL_char ψ (hodd ψ hψ)) (hL_ne ψ hψ)
    rw [hL_mu ψ (hodd ψ hψ)] at hμ_e
    exact ⟨Nat.cast_eq_zero.mp hμ_e, hlam_e⟩
  have hμM : TauCeti.Iwasawa.muInvariant O M = 0 := by
    rw [hμ_sum]
    exact Finset.sum_eq_zero fun ψ hψ ↦ (hinv_each ψ hψ).1
  have hlamM : TauCeti.Iwasawa.lambdaInvariant O M = ∑ ψ ∈ S_odd, (L ψ).lambdaInvariant := by
    rw [hlam_sum]
    exact Finset.sum_congr rfl fun ψ hψ ↦ (hinv_each ψ hψ).2
  obtain ⟨eQ0⟩ := hquot (PowerSeries.X : O⟦X⟧)
  have hlen0 : Module.length O (QuotSMulTop (Iwasawa.omegaSeries ℓ O 0) M) =
      ∑ ψ ∈ S_odd, IsDiscreteValuationRing.addVal O (L ψ).constantCoeff := by
    rw [classTower_omegaSeries_zero ℓ O, (eQ0.restrictScalars O).length_eq,
      Module.length_pi_of_fintype, ← Finset.sum_attach S_odd]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have _ : TauCeti.Iwasawa.IsPseudoNullFree O⟦X⟧ (classTowerLambdaIsotypic ρ ψ.1) :=
      classTower_isPseudoNullFree_submodule (classTowerLambdaIsotypic ρ ψ.1)
    exact (classTower_base_level_colength_and_fitting_transfer (ℓ := ℓ)
      (htors_each ψ.1 ψ.2) (hL_char ψ.1 (hodd ψ.1 ψ.2)) (hL_c0 ψ.1 (hodd ψ.1 ψ.2))).2.2.1
  have hsum_enat (s : Finset (G →* Oˣ)) (hs : ∀ ψ ∈ s, (L ψ).constantCoeff ≠ 0) :
      (∑ ψ ∈ s, IsDiscreteValuationRing.addVal O (L ψ).constantCoeff) ≠ ⊤ ∧
      (∑ ψ ∈ s, IsDiscreteValuationRing.addVal O (L ψ).constantCoeff).toNat =
        ∑ ψ ∈ s, (IsDiscreteValuationRing.addVal O (L ψ).constantCoeff).toNat := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert ψ s hψ ih =>
      have h1 : IsDiscreteValuationRing.addVal O (L ψ).constantCoeff ≠ ⊤ :=
        IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (hs ψ (Finset.mem_insert_self ψ s))
      obtain ⟨h2, hto⟩ := ih fun χ hχ ↦ hs χ (Finset.mem_insert_of_mem hχ)
      rw [Finset.sum_insert hψ, Finset.sum_insert hψ]
      exact ⟨ENat.add_eq_top.not.mpr (not_or.mpr ⟨h1, h2⟩),
        by rw [ENat.toNat_add h1 h2, hto]⟩
  obtain ⟨hlen0_ne_top, htoNat_sum⟩ := hsum_enat S_odd fun ψ hψ ↦ hL_c0 ψ (hodd ψ hψ)
  rw [← hlen0] at hlen0_ne_top htoNat_sum
  have hval0 : padicValNat ℓ (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ O 0) M)) =
      Iwasawa.residueDegree ℓ O *
        ∑ ψ ∈ S_odd, (IsDiscreteValuationRing.addVal O (L ψ).constantCoeff).toNat := by
    obtain ⟨_, hcard0⟩ := classTower_finite_and_natCard_of_length_ne_top hlen0_ne_top
    rw [hcard0, htoNat_sum, Iwasawa.natCard_residueField_eq_pow_residueDegree ℓ O, ← pow_mul,
      classTower_padicValNat_eq_factorization hℓ, hℓ.factorization_pow, Finsupp.single_eq_same]
  obtain ⟨n₀, ν, hlin⟩ := classTower_linear_growth_dvr_of_mu_zero hfin hμM
  refine ⟨S_odd, n₀, ν, hcard, hodd, hμM, hlamM, hlen0, hval0, fun n hn ↦ ?_, ?_⟩
  · have h := (hlin n hn).2; rwa [hlamM] at h
  · rintro ⟨ψ₀, hψ₀, hmem₀⟩
    have hlam_ge : 1 ≤ (L ψ₀).lambdaInvariant :=
      (classTower_base_divisibility_iff_pos_lambda (hL_mu ψ₀ (hodd ψ₀ hψ₀))).1.mp hmem₀
    have hadd_pos : 1 ≤ (IsDiscreteValuationRing.addVal O (L ψ₀).constantCoeff).toNat := by
      have hne0 : IsDiscreteValuationRing.addVal O (L ψ₀).constantCoeff ≠ 0 := by
        rw [ne_eq, IsDiscreteValuationRing.addVal_eq_zero_iff]
        exact (mem_maximalIdeal _).mp hmem₀
      have hneTop :=
        IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr (hL_c0 ψ₀ (hodd ψ₀ hψ₀))
      have hne : (IsDiscreteValuationRing.addVal O (L ψ₀).constantCoeff).toNat ≠ 0 :=
        fun h0 ↦ hne0 (by rw [← ENat.natCast_toNat hneTop, h0, Nat.cast_zero])
      omega
    exact ⟨by rw [htoNat_sum]; exact hadd_pos.trans (Finset.single_le_sum
        (f := fun ψ ↦ (IsDiscreteValuationRing.addVal O (L ψ).constantCoeff).toNat)
        (fun _ _ ↦ Nat.zero_le _) hψ₀),
      by rw [hlamM]; exact hlam_ge.trans (Finset.single_le_sum
        (f := fun ψ ↦ (L ψ).lambdaInvariant) (fun _ _ ↦ Nat.zero_le _) hψ₀)⟩

end ColengthTransfer

/-! ### 4. Concrete Ground Instances and Sharpness Counterexamples -/

section GroundAndSharpness

private lemma classTower_isDistinguished_X_sub_p (p : ℕ) [Fact p.Prime] :
    (Polynomial.X - Polynomial.C (p : ℤ_[p])).IsDistinguishedAt (maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C (p : ℤ_[p])⟩
  rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hk
  subst hk
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  exact (maximalIdeal ℤ_[p]).neg_mem ((mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p)))

/-- **Ground realization 1 ($\ell = 5$, cyclic $\mu = 0, \lambda = 1$ linear class tower)**:
for $M = \mathbb{Z}_5\llbracket X \rrbracket / (X - 5)$, $\mu = 0$, $\lambda = 1$,
$f(0) = -5$ has $5$-adic valuation $1$, base-level colength $\mathrm{length}_{\mathbb{Z}_5}(M /
X M) = 1$, $|M / X M| = 5$, and exact linear growth $v_5(|M / \omega_{5, n} M|) = n + 1$. -/
theorem classTower_ground_ell5_cyclic_linear :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F : ℤ_[5][X] := Polynomial.X - Polynomial.C (5 : ℤ_[5])
    let M := ℤ_[5]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[5]⟦X⟧)}
    TauCeti.Iwasawa.muInvariant ℤ_[5] M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[5] M = 1 ∧
      IsDiscreteValuationRing.addVal ℤ_[5] ((F : ℤ_[5]⟦X⟧).constantCoeff) = 1 ∧
      Module.length ℤ_[5] (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] 0) M) = 1 ∧
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] 0) M) = 5 ∧
      (∀ n : ℕ,
        padicValNat 5 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) M)) = n + 1) := by
  intro _ F M
  have hw := Iwasawa.padicInt_horizontal_growth_witness 5 (by decide)
  simp only [Nat.cast_ofNat] at hw
  have hM_tors : Module.IsTorsion ℤ_[5]⟦X⟧ M := hw.2.1
  have hF_coe : (F : ℤ_[5]⟦X⟧) = PowerSeries.X - PowerSeries.C (5 : ℤ_[5]) := by
    simp only [F, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  have hc0 : (F : ℤ_[5]⟦X⟧).constantCoeff = -(5 : ℤ_[5]) := by
    rw [hF_coe, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub]
  have hv5 : IsDiscreteValuationRing.addVal ℤ_[5] ((F : ℤ_[5]⟦X⟧).constantCoeff) = 1 := by
    have hass : Associated (-(5 : ℤ_[5])) ((5 : ℕ) : ℤ_[5]) := ⟨-1, by norm_num⟩
    rw [hc0, (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hass,
      TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr
        (PadicInt.irreducible_p (p := 5))]
  have hc0_ne : (F : ℤ_[5]⟦X⟧).constantCoeff ≠ 0 := by
    rw [hc0, neg_ne_zero]
    exact Nat.cast_ne_zero.mpr (by decide)
  have hF_ne : (F : ℤ_[5]⟦X⟧) ≠ 0 := fun h0 ↦ hc0_ne (by rw [h0, map_zero])
  have _ : UniqueFactorizationMonoid ℤ_[5]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[5]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  have hchar : TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ M = Ideal.span {(F : ℤ_[5]⟦X⟧)} :=
    TauCeti.Iwasawa.charIdeal_quotient_span_singleton hF_ne
  have _ : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[5]⟦X⟧ M := by
    refine (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM_tors).mp ?_
    rw [hchar, TauCeti.fittingIdeal_quotient_zero]
  have htr := classTower_base_level_colength_and_fitting_transfer (ℓ := 5) hM_tors hchar hc0_ne
  have hlen0 : Module.length ℤ_[5] (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] 0) M) = 1 := by
    rw [classTower_omegaSeries_zero 5 ℤ_[5], htr.2.2.1, hv5]
  have hcard0 : Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] 0) M) = 5 := by
    simpa only [zero_add, pow_one] using (hw.2.2.2.2 0).2.1
  exact ⟨hw.2.2.1, hw.2.2.2.1, hv5, hlen0, hcard0, fun n ↦ (hw.2.2.2.2 n).2.2⟩

/-- **Ground realization 2 ($\ell = 5$, $G = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$,
2-odd-character splitting $\lambda^- = 1 + 2 = 3$)**:
over $\mathbb{Z}_5\llbracket X \rrbracket$, $G = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$
($|G| = 4$, $5 \nmid 4$, $c = \mathrm{ofAdd}(2)$) acts on
$M = (\mathbb{Z}_5\llbracket X \rrbracket / (X - 5)) \times (\mathbb{Z}_5\llbracket X \rrbracket /
((X - 5)^2))$ via the two conjugate odd $4$-th-root characters into $\mathbb{Z}_5^\times$:
$|S_{\mathrm{odd}}| = 2$, $\mu(M) = 0$, $\lambda(M) = 3 = \sum_{\psi \in S_{\mathrm{odd}}}
\lambda(M^\psi)$, and $\mathrm{length}_{\mathbb{Z}_5}(M / \omega_{5, 0} M) = 3$. -/
theorem classTower_ground_ell5_ZMod4_odd_split :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let G := Multiplicative (ZMod 4)
    let F : ℤ_[5][X] := Polynomial.X - Polynomial.C (5 : ℤ_[5])
    let M₁ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[5]⟦X⟧)}
    let M₂ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {((F ^ 2 : ℤ_[5][X]) : ℤ_[5]⟦X⟧)}
    let M := M₁ × M₂
    ∃ (c : G) (ρ : G →* (M →ₗ[ℤ_[5]⟦X⟧] M)) (S_odd : Finset (G →* ℤ_[5]ˣ)),
      c ^ 2 = 1 ∧ c ≠ 1 ∧ ρ c = -LinearMap.id ∧
      S_odd.card = 2 ∧
      (∀ ψ ∈ S_odd, ψ c = -1) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[5] M = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[5] M = 3 ∧
      (∑ ψ ∈ S_odd,
        TauCeti.Iwasawa.lambdaInvariant ℤ_[5] (classTowerLambdaIsotypic ρ ψ)) = 3 ∧
      Module.length ℤ_[5] (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] 0) M) = 3 := by
  classical
  intro _ G F M₁ M₂ M
  let u2 : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let ζ : ℤ_[5]ˣ := Iwasawa.DigitMuVanishing.teichmullerPadic 5 u2
  have hu2_sq : u2 ^ 2 = -1 := Units.ext (by decide : (2 : ZMod 5) ^ 2 = -1)
  have hζ_sq : ζ ^ 2 = -1 := by
    change (Iwasawa.DigitMuVanishing.teichmullerPadic 5 u2) ^ 2 = -1
    rw [← map_pow, hu2_sq]
    exact Iwasawa.DigitMuVanishing.teichmullerPadic_neg_one (p := 5) (by decide)
  have hζ_four : ζ ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hζ_sq]
    exact Units.ext (by simp)
  have hpow4 : ∀ k : ℕ, (ζ ^ k) ^ 4 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hζ_four, one_pow]
  let mkChar : ℕ → (G →* ℤ_[5]ˣ) := fun k ↦
    { toFun := fun g ↦ (ζ ^ k) ^ (Multiplicative.toAdd g).val
      map_one' := by change (ζ ^ k) ^ (0 : ZMod 4).val = 1; simp
      map_mul' := fun g₁ g₂ ↦ by
        change (ζ ^ k) ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val =
          (ζ ^ k) ^ (Multiplicative.toAdd g₁).val * (ζ ^ k) ^ (Multiplicative.toAdd g₂).val
        rw [ZMod.val_add, ← pow_add]
        have hmod := Nat.div_add_mod ((Multiplicative.toAdd g₁).val +
          (Multiplicative.toAdd g₂).val) 4
        conv_rhs => rw [← hmod]
        rw [pow_add, pow_mul, hpow4 k, one_pow, one_mul] }
  let χ : Fin 4 → (G →* ℤ_[5]ˣ) := fun i ↦ mkChar i.1
  have hχ_inj : Function.Injective χ := by
    intro i j hij
    have hval := DFunLike.congr_fun hij (Multiplicative.ofAdd (1 : ZMod 4))
    have hev : ∀ t : Fin 4, χ t (Multiplicative.ofAdd (1 : ZMod 4)) =
        Iwasawa.DigitMuVanishing.teichmullerPadic 5 (u2 ^ t.1) := fun t ↦ by
      change (ζ ^ t.1) ^ (1 : ZMod 4).val = _
      rw [show (1 : ZMod 4).val = 1 by decide, pow_one, map_pow]
    rw [hev i, hev j] at hval
    have hu := Iwasawa.DigitMuVanishing.teichmullerPadic_injective (p := 5) hval
    have hmod := congrArg Units.val hu
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact absurd hmod (by decide)
  have hcardG : Fintype.card G = 4 := by
    change Fintype.card (Multiplicative (ZMod 4)) = 4
    rw [Fintype.card_multiplicative, ZMod.card]
  obtain ⟨hfinChars, hleChars⟩ :=
    SymplecticGsp4.OddIsotypicSplit.finite_and_natCard_monoidHom_units_le (Q := G) (𝒪 := ℤ_[5])
  have _ : Finite (G →* ℤ_[5]ˣ) := hfinChars
  have hgeChars : 4 ≤ Nat.card (G →* ℤ_[5]ˣ) := by
    have h1 := Nat.card_le_card_of_injective χ hχ_inj
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
  have hchars : Nat.card (G →* ℤ_[5]ˣ) = Fintype.card G :=
    le_antisymm hleChars (hcardG.symm ▸ hgeChars)
  let c : G := Multiplicative.ofAdd (2 : ZMod 4)
  have hc_sq : c ^ 2 = 1 := by
    change Multiplicative.ofAdd ((2 : ZMod 4) + 2) = Multiplicative.ofAdd (0 : ZMod 4)
    decide
  have hc_ne : c ≠ 1 := fun h ↦
    (by decide : (2 : ZMod 4) ≠ 0) (Multiplicative.ofAdd.injective h)
  let ψ₁ : G →* ℤ_[5]ˣ := mkChar 1
  let ψ₂ : G →* ℤ_[5]ˣ := mkChar 3
  have hmulC : ∀ {N : Type} [AddCommGroup N] [Module ℤ_[5]⟦X⟧ N] (ψ : G →* ℤ_[5]ˣ)
      (g₁ g₂ : G) (x : N),
      PowerSeries.C ((ψ (g₁ * g₂) : ℤ_[5]ˣ) : ℤ_[5]) • x =
        PowerSeries.C ((ψ g₁ : ℤ_[5]ˣ) : ℤ_[5]) •
          (PowerSeries.C ((ψ g₂ : ℤ_[5]ˣ) : ℤ_[5]) • x) := fun ψ g₁ g₂ x ↦ by
    rw [map_mul, Units.val_mul, map_mul, mul_smul]
  let ρ : G →* (M →ₗ[ℤ_[5]⟦X⟧] M) :=
    { toFun := fun g ↦
        { toFun := fun p ↦ (PowerSeries.C ((ψ₁ g : ℤ_[5]ˣ) : ℤ_[5]) • p.1,
            PowerSeries.C ((ψ₂ g : ℤ_[5]ˣ) : ℤ_[5]) • p.2)
          map_add' := fun _ _ ↦ Prod.ext (smul_add _ _ _) (smul_add _ _ _)
          map_smul' := fun _ _ ↦ Prod.ext (smul_comm _ _ _) (smul_comm _ _ _) }
      map_one' := LinearMap.ext fun _ ↦ Prod.ext (by simp [map_one]) (by simp [map_one])
      map_mul' := fun g₁ g₂ ↦ LinearMap.ext fun p ↦
        Prod.ext (hmulC ψ₁ g₁ g₂ p.1) (hmulC ψ₂ g₁ g₂ p.2) }
  have hψ₁c : ψ₁ c = -1 := by
    change (ζ ^ 1) ^ (2 : ZMod 4).val = -1
    rw [pow_one, show (2 : ZMod 4).val = 2 by decide, hζ_sq]
  have hψ₂c : ψ₂ c = -1 := by
    change (ζ ^ 3) ^ (2 : ZMod 4).val = -1
    rw [show (2 : ZMod 4).val = 2 by decide, ← pow_mul, show 3 * 2 = 4 + 2 by decide,
      pow_add, hζ_four, one_mul, hζ_sq]
  have hnegC : ∀ {N : Type} [AddCommGroup N] [Module ℤ_[5]⟦X⟧ N] {u : ℤ_[5]ˣ},
      u = -1 → ∀ x : N,
        PowerSeries.C ((u : ℤ_[5]ˣ) : ℤ_[5]) • x = -x := fun hu x ↦ by
    rw [hu, Units.val_neg, Units.val_one, map_neg, map_one, neg_smul, one_smul]
  have hρc : ρ c = -LinearMap.id := LinearMap.ext fun p ↦
    Prod.ext (hnegC hψ₁c p.1) (hnegC hψ₂c p.2)
  have hndvd : ¬ 5 ∣ Fintype.card G := by rw [hcardG]; decide
  obtain ⟨S_odd, hS_card, hS_odd, _, hlam_sum, _, _, _⟩ :=
    classTower_odd_character_invariants_splitting (ℓ := 5) (O := ℤ_[5]) (M := M)
      (by decide) hndvd hchars c ρ hc_sq hc_ne hρc
  have hF_dist := classTower_isDistinguished_X_sub_p 5
  simp only [Nat.cast_ofNat] at hF_dist
  have hF_irr : Irreducible F := Polynomial.irreducible_X_sub_C (5 : ℤ_[5])
  have hμM : TauCeti.Iwasawa.muInvariant ℤ_[5] M = 0 := by
    change TauCeti.Iwasawa.muInvariant ℤ_[5] (M₁ × M₂) = 0
    rw [TauCeti.Iwasawa.muInvariant_prod]
    have h1 : TauCeti.Iwasawa.muInvariant ℤ_[5] M₁ = 0 :=
      Iwasawa.DigitMuVanishing.iwasawaMuInvariant_quotient_span_eq_zero
        (Iwasawa.DigitMuVanishing.muInvariant_coe_eq_zero_of_monic hF_dist.monic)
    have h2 : TauCeti.Iwasawa.muInvariant ℤ_[5] M₂ = 0 :=
      Iwasawa.DigitMuVanishing.iwasawaMuInvariant_quotient_span_eq_zero
        (Iwasawa.DigitMuVanishing.muInvariant_coe_eq_zero_of_monic (hF_dist.monic.pow 2))
    rw [h1, h2]
  have hlamM : TauCeti.Iwasawa.lambdaInvariant ℤ_[5] M = 3 := by
    have h1 : TauCeti.Iwasawa.lambdaInvariant ℤ_[5] M₁ = 1 := by
      have h := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hF_dist hF_irr 1
      rw [pow_one, one_mul, Polynomial.natDegree_X_sub_C] at h; exact h
    have h2 : TauCeti.Iwasawa.lambdaInvariant ℤ_[5] M₂ = 2 := by
      have h := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hF_dist hF_irr 2
      rw [Polynomial.natDegree_X_sub_C, mul_one] at h; exact h
    change TauCeti.Iwasawa.lambdaInvariant ℤ_[5] (M₁ × M₂) = 3
    rw [TauCeti.Iwasawa.lambdaInvariant_prod, h1, h2]
  have hlen1 : Module.length ℤ_[5] (QuotSMulTop (PowerSeries.X : ℤ_[5]⟦X⟧) M₁) = 1 := by
    have h := classTower_ground_ell5_cyclic_linear.2.2.2.1
    rwa [classTower_omegaSeries_zero 5 ℤ_[5]] at h
  have hlen2 : Module.length ℤ_[5] (QuotSMulTop (PowerSeries.X : ℤ_[5]⟦X⟧) M₂) = 2 := by
    have hF2_coe : ((F ^ 2 : ℤ_[5][X]) : ℤ_[5]⟦X⟧) =
        (PowerSeries.X - PowerSeries.C (5 : ℤ_[5])) ^ 2 := by
      simp only [F, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
    have hc0 : ((F ^ 2 : ℤ_[5][X]) : ℤ_[5]⟦X⟧).constantCoeff = (5 : ℤ_[5]) ^ 2 := by
      rw [hF2_coe, map_pow, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C]; ring
    have hc0_ne : ((F ^ 2 : ℤ_[5][X]) : ℤ_[5]⟦X⟧).constantCoeff ≠ 0 :=
      hc0 ▸ pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by decide))
    have hF2_ne : ((F ^ 2 : ℤ_[5][X]) : ℤ_[5]⟦X⟧) ≠ 0 :=
      fun h0 ↦ hc0_ne (by rw [h0, map_zero])
    have _ : UniqueFactorizationMonoid ℤ_[5]⟦X⟧ :=
      TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[5]⟦X⟧)
        TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
    have hM2_tors : Module.IsTorsion ℤ_[5]⟦X⟧ M₂ :=
      Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
        (mem_nonZeroDivisors_of_ne_zero hF2_ne)
    have hchar2 : TauCeti.Iwasawa.charIdeal ℤ_[5]⟦X⟧ M₂ =
        Ideal.span {((F ^ 2 : ℤ_[5][X]) : ℤ_[5]⟦X⟧)} :=
      TauCeti.Iwasawa.charIdeal_quotient_span_singleton hF2_ne
    have _ : TauCeti.Iwasawa.IsPseudoNullFree ℤ_[5]⟦X⟧ M₂ :=
      (TauCeti.Iwasawa.fittingIdeal_zero_eq_charIdeal_iff_isPseudoNullFree
        TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le hM2_tors).mp
        (by rw [hchar2, TauCeti.fittingIdeal_quotient_zero])
    have htr2 :=
      classTower_base_level_colength_and_fitting_transfer (ℓ := 5) hM2_tors hchar2 hc0_ne
    rw [htr2.2.2.1, hc0, IsDiscreteValuationRing.addVal_pow,
      show (5 : ℤ_[5]) = ((5 : ℕ) : ℤ_[5]) by norm_num,
      TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr
        (PadicInt.irreducible_p (p := 5)), nsmul_eq_mul, mul_one]
    rfl
  have hlenM : Module.length ℤ_[5] (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] 0) M) = 3 := by
    let X5 : ℤ_[5]⟦X⟧ := PowerSeries.X
    let pMap : M →ₗ[ℤ_[5]⟦X⟧] QuotSMulTop X5 M₁ × QuotSMulTop X5 M₂ :=
      LinearMap.prod
        ((X5 • (⊤ : Submodule ℤ_[5]⟦X⟧ M₁)).mkQ ∘ₗ
          LinearMap.fst ℤ_[5]⟦X⟧ M₁ M₂)
        ((X5 • (⊤ : Submodule ℤ_[5]⟦X⟧ M₂)).mkQ ∘ₗ
          LinearMap.snd ℤ_[5]⟦X⟧ M₁ M₂)
    have hp_ker : LinearMap.ker pMap = X5 • (⊤ : Submodule ℤ_[5]⟦X⟧ M) := by
      ext ⟨y₁, y₂⟩
      change ((Submodule.Quotient.mk y₁ : QuotSMulTop X5 M₁),
        (Submodule.Quotient.mk y₂ : QuotSMulTop X5 M₂)) = (0, 0) ↔ _
      rw [Prod.mk.injEq, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_smul_pointwise_iff_exists,
        Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨fun ⟨⟨z₁, _, hz₁⟩, ⟨z₂, _, hz₂⟩⟩ ↦
          ⟨(z₁, z₂), trivial, Prod.ext hz₁ hz₂⟩,
        fun ⟨⟨z₁, z₂⟩, _, hz⟩ ↦ ⟨⟨z₁, trivial, congrArg Prod.fst hz⟩,
          ⟨z₂, trivial, congrArg Prod.snd hz⟩⟩⟩
    have hp_surj : Function.Surjective pMap := fun ⟨q₁, q₂⟩ ↦ by
      obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      exact ⟨(y₁, y₂), rfl⟩
    let eProd : QuotSMulTop X5 M ≃ₗ[ℤ_[5]] QuotSMulTop X5 M₁ × QuotSMulTop X5 M₂ :=
      ((Submodule.quotEquivOfEq _ _ hp_ker).symm.trans
        (LinearMap.quotKerEquivOfSurjective pMap hp_surj)).restrictScalars ℤ_[5]
    rw [classTower_omegaSeries_zero 5 ℤ_[5], eProd.length_eq, Module.length_prod, hlen1, hlen2]
    rfl
  refine ⟨c, ρ, S_odd, hc_sq, hc_ne, hρc, by omega, hS_odd, hμM, hlamM, ?_, hlenM⟩
  rw [← hlam_sum, hlamM]

/-- **Sharpness Counterexample 1 (Nonzero $\mu$-invariant exceeds quadratic growth & no Iwasawa
triple has quadratic growth)**:
for every prime $\ell$:
1. $M_{\mathrm{vert}} = \mathbb{Z}_\ell\llbracket X \rrbracket / (\ell)$ has $\mu = 1 \neq 0$,
   $\lambda = 0$, and $v_\ell(|M_{\mathrm{vert}} / \omega_{\ell, n} M_{\mathrm{vert}}|) = \ell^n$;
2. this nonzero-$\mu$ growth strictly exceeds EVERY quadratic polynomial $A n^2 + B n + C$;
3. pure quadratic growth $v(n) = n^2$ is IMPOSSIBLE for ANY Iwasawa triple $(\mu, \lambda, \nu)$
   (proved via the second-difference identity $\Delta^2(\mu \ell^n + \lambda n + \nu) =
   \mu(\ell - 1)^2 \ell^n \neq 2$). -/
theorem classTower_sharpness_mu_pos_exceeds_quadratic (ℓ : ℕ) [Fact ℓ.Prime] :
    let M_vert := ℤ_[ℓ]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ])}
    TauCeti.Iwasawa.muInvariant ℤ_[ℓ] M_vert = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] M_vert = 0 ∧
      (∀ n : ℕ, padicValNat ℓ
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M_vert)) = ℓ ^ n) ∧
      (∀ A B C : ℕ, ∃ n : ℕ,
        A * n ^ 2 + B * n + C < padicValNat ℓ
          (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M_vert))) ∧
      ¬ ∃ (μ lam N : ℕ) (ν : ℤ), ∀ n ≥ N,
        (n : ℤ) ^ 2 = (μ : ℤ) * (ℓ : ℤ) ^ n + (lam : ℤ) * (n : ℤ) + ν := by
  intro M_vert
  have hℓ : ℓ.Prime := Fact.out
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  have hw := Iwasawa.padicInt_vertical_growth_witness ℓ
  have hval : ∀ n : ℕ, padicValNat ℓ
      (Nat.card (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M_vert)) = ℓ ^ n :=
    fun n ↦ (hw.2.2.2.2 n).2.2
  have h2m : ∀ m : ℕ, 10 ≤ m → m ^ 3 < 2 ^ m := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => decide
    | succ d ih =>
      have hstep : 3 * (10 + d) ^ 2 + 3 * (10 + d) + 1 < (10 + d) ^ 3 := by nlinarith
      calc (10 + (d + 1)) ^ 3 =
            (10 + d) ^ 3 + (3 * (10 + d) ^ 2 + 3 * (10 + d) + 1) := by ring
        _ < (10 + d) ^ 3 + (10 + d) ^ 3 := by omega
        _ < 2 ^ (10 + d) + 2 ^ (10 + d) := by omega
        _ = 2 ^ (10 + (d + 1)) := by rw [← add_assoc, pow_succ]; ring
  refine ⟨hw.2.2.1, hw.2.2.2.1, hval, ?_, ?_⟩
  · intro A B C
    let n := A + B + C + 11
    refine ⟨n, ?_⟩
    rw [hval n]
    have hn_def : n = A + B + C + 11 := rfl
    have hn_ge : 1 ≤ n := by omega
    have hBn : B * n ≤ B * n ^ 2 := Nat.mul_le_mul_left B (by nlinarith)
    have hCn : C ≤ C * n ^ 2 := Nat.le_mul_of_pos_right C (by nlinarith)
    have h1 : A * n ^ 2 + B * n + C ≤ (A + B + C) * n ^ 2 := by rw [add_mul, add_mul]; omega
    have h2 : (A + B + C) * n ^ 2 < n * n ^ 2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by nlinarith)
    have hpoly : A * n ^ 2 + B * n + C < n ^ 3 := by
      calc A * n ^ 2 + B * n + C ≤ (A + B + C) * n ^ 2 := h1
        _ < n * n ^ 2 := h2
        _ = n ^ 3 := by ring
    exact hpoly.trans ((h2m n (by omega)).trans_le (Nat.pow_le_pow_left hℓ2 n))
  · rintro ⟨μ, lam, N, ν, hN⟩
    let n := max N 2
    have h0 := hN n (le_max_left N 2)
    have h1 := hN (n + 1) ((le_max_left N 2).trans (Nat.le_succ n))
    have h2 := hN (n + 2) ((le_max_left N 2).trans (Nat.le_add_right n 2))
    push_cast at h1 h2
    have hdiff : ((μ : ℤ) * ((ℓ : ℤ) - 1) ^ 2 * (ℓ : ℤ) ^ n) = 2 := by
      have hp1 : (ℓ : ℤ) ^ (n + 1) = (ℓ : ℤ) * (ℓ : ℤ) ^ n := by rw [pow_succ, mul_comm]
      have hp2 : (ℓ : ℤ) ^ (n + 2) = (ℓ : ℤ) ^ 2 * (ℓ : ℤ) ^ n := by
        rw [pow_add, mul_comm]
      linear_combination -h2 + 2 * h1 - h0 - (μ : ℤ) * hp2 + 2 * (μ : ℤ) * hp1
    rcases Nat.eq_zero_or_pos μ with rfl | hμ_pos
    · norm_num at hdiff
    · have hsq : (1 : ℤ) ≤ ((ℓ : ℤ) - 1) ^ 2 := by
        have : (1 : ℤ) ≤ (ℓ : ℤ) - 1 := by omega
        nlinarith
      have hpow_ge : (4 : ℤ) ≤ (ℓ : ℤ) ^ n := by
        exact_mod_cast (calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (le_max_right N 2)
          _ ≤ ℓ ^ n := Nat.pow_le_pow_left hℓ2 n)
      have h1' : (1 : ℤ) ≤ (μ : ℤ) * ((ℓ : ℤ) - 1) ^ 2 := by nlinarith
      have hbig : (4 : ℤ) ≤ (μ : ℤ) * ((ℓ : ℤ) - 1) ^ 2 * (ℓ : ℤ) ^ n := by nlinarith
      omega

/-- **Sharpness Counterexamples 2 & 3 ($\ell \mid [E : \mathbb{Q}]$, pseudo-null $\nu$-shift, and
$X \mid f$ infinite coinvariants)**:
for every prime $\ell$:
1. for $G = \mathrm{Multiplicative}(\mathbb{Z}/\ell\mathbb{Z})$, $|G| = \ell$ is NOT a unit in
   $\mathbb{Z}_\ell$ or $\mathbb{Z}_\ell\llbracket X \rrbracket$;
2. the pseudo-null module $N_{\mathrm{pn}} = \mathbb{Z}_\ell\llbracket X \rrbracket / (\ell, X)$
   has $\mu = 0$, $\lambda = 0$, $\mathrm{char}_\Lambda = \Lambda$, yet
   $\mathrm{length}_{\mathbb{Z}_\ell}(N_{\mathrm{pn}} / X N_{\mathrm{pn}}) = 1 \neq 0$;
3. $M_0 = \mathbb{Z}_\ell\llbracket X \rrbracket / (X)$ has $\mu = 0$ and $\lambda = 1$, yet
   $M_0 / \omega_{\ell, n} M_0$ is INFINITE for every $n \in \mathbb{N}$. -/
theorem classTower_sharpness_degree_div_and_pseudoNull_and_aug (ℓ : ℕ) [Fact ℓ.Prime] :
    let G := Multiplicative (ZMod ℓ)
    let N_pn := ℤ_[ℓ]⟦X⟧ ⧸
      Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]), (PowerSeries.X : ℤ_[ℓ]⟦X⟧)}
    let M₀ := ℤ_[ℓ]⟦X⟧ ⧸ Ideal.span {((Polynomial.X : ℤ_[ℓ][X]) : ℤ_[ℓ]⟦X⟧)}
    (¬ IsUnit (Fintype.card G : ℤ_[ℓ]) ∧ ¬ IsUnit (Fintype.card G : ℤ_[ℓ]⟦X⟧)) ∧
      (TauCeti.Iwasawa.muInvariant ℤ_[ℓ] N_pn = 0 ∧
        TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] N_pn = 0 ∧
        TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ N_pn = ⊤ ∧
        Module.length ℤ_[ℓ] (QuotSMulTop (PowerSeries.X : ℤ_[ℓ]⟦X⟧) N_pn) = 1) ∧
      (TauCeti.Iwasawa.muInvariant ℤ_[ℓ] M₀ = 0 ∧
        TauCeti.Iwasawa.lambdaInvariant ℤ_[ℓ] M₀ = 1 ∧
        ∀ n : ℕ, Infinite (QuotSMulTop (Iwasawa.omegaSeries ℓ ℤ_[ℓ] n) M₀)) := by
  intro G N_pn M₀
  have hcardG : Fintype.card G = ℓ := by
    change Fintype.card (Multiplicative (ZMod ℓ)) = ℓ
    rw [Fintype.card_multiplicative, ZMod.card]
  have hnuO : ¬ IsUnit (Fintype.card G : ℤ_[ℓ]) := by
    rw [hcardG]; exact PadicInt.p_nonunit (p := ℓ)
  have hnuL : ¬ IsUnit (Fintype.card G : ℤ_[ℓ]⟦X⟧) := fun hu ↦ hnuO <| by
    have hc := hu.map (PowerSeries.constantCoeff (R := ℤ_[ℓ])); rwa [map_natCast] at hc
  have hpn : TauCeti.Iwasawa.IsPseudoNull ℤ_[ℓ]⟦X⟧ N_pn :=
    (TauCeti.Iwasawa.isPseudoNull_quotient_iff _).mpr fun 𝔮 h𝔮 ↦
      PadicInt.one_lt_height_of_C_p_mem_of_X_mem
        (h𝔮 (Ideal.subset_span (by simp))) (h𝔮 (Ideal.subset_span (by simp)))
  have hμ_pn : TauCeti.Iwasawa.muInvariant ℤ_[ℓ] N_pn = 0 :=
    TauCeti.Iwasawa.muInvariant_quotient_eq_zero fun h ↦ by
      have hX : (PowerSeries.X : ℤ_[ℓ]⟦X⟧) ∈
          (TauCeti.Iwasawa.verticalPrime ℤ_[ℓ]).asIdeal :=
        h (Ideal.subset_span (by simp))
      have h1 := (TauCeti.Iwasawa.mem_verticalPrime_iff.mp hX) 1
      rw [PowerSeries.coeff_one_X] at h1; exact (mem_maximalIdeal _).mp h1 isUnit_one
  have hlen_pn :
      Module.length ℤ_[ℓ] (QuotSMulTop (PowerSeries.X : ℤ_[ℓ]⟦X⟧) N_pn) = 1 := by
    have hX_zero :
        (PowerSeries.X : ℤ_[ℓ]⟦X⟧) • (⊤ : Submodule ℤ_[ℓ]⟦X⟧ N_pn) = ⊥ := by
      rw [Submodule.eq_bot_iff]; rintro _ ⟨y, -, rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right f _ (Ideal.subset_span (by simp)))
    let eQ : QuotSMulTop (PowerSeries.X : ℤ_[ℓ]⟦X⟧) N_pn ≃ₗ[ℤ_[ℓ]] N_pn :=
      ((Submodule.quotEquivOfEq _ _ hX_zero).trans
        (Submodule.quotEquivOfEqBot ⊥ rfl)).restrictScalars ℤ_[ℓ]
    let φ : ℤ_[ℓ]⟦X⟧ →ₗ[ℤ_[ℓ]] ℤ_[ℓ] ⧸ maximalIdeal ℤ_[ℓ] :=
      (Ideal.Quotient.mkₐ ℤ_[ℓ] (maximalIdeal ℤ_[ℓ])).toLinearMap ∘ₗ
        { toFun := PowerSeries.constantCoeff (R := ℤ_[ℓ]), map_add' := map_add _,
          map_smul' := by simp }
    have hkerφ : LinearMap.ker φ =
        (Ideal.span {PowerSeries.C (ℓ : ℤ_[ℓ]),
          (PowerSeries.X : ℤ_[ℓ]⟦X⟧)}).restrictScalars ℤ_[ℓ] := by
      ext f
      simp only [φ, LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, PadicInt.maximalIdeal_eq_span_p,
        Ideal.mem_span_singleton, Submodule.restrictScalars_mem]
      constructor
      · rintro ⟨a, ha⟩
        change PowerSeries.constantCoeff f = (ℓ : ℤ_[ℓ]) * a at ha
        obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr
          (show (f - PowerSeries.C (PowerSeries.constantCoeff f)).constantCoeff = 0 by
            rw [map_sub, constantCoeff_C, sub_self])
        have hdecomp : f = PowerSeries.C (PowerSeries.constantCoeff f) + PowerSeries.X * q := by
          linear_combination hq
        rw [hdecomp, ha, map_mul]
        exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
          (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      · intro hf; rw [Ideal.mem_span_pair] at hf; obtain ⟨g, h, rfl⟩ := hf
        refine ⟨PowerSeries.constantCoeff g, ?_⟩
        change PowerSeries.constantCoeff
          (g * PowerSeries.C (ℓ : ℤ_[ℓ]) + h * PowerSeries.X) = _
        rw [map_add, map_mul, map_mul, constantCoeff_C, constantCoeff_X,
          mul_zero, add_zero, mul_comm]
    have hsurjφ : Function.Surjective φ := fun q ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨PowerSeries.C a, by
        change Ideal.Quotient.mk _ (PowerSeries.constantCoeff (PowerSeries.C a)) = _
        rw [PowerSeries.constantCoeff_C]⟩
    let eN : N_pn ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] ⧸ maximalIdeal ℤ_[ℓ] :=
      (Submodule.Quotient.restrictScalarsEquiv ℤ_[ℓ] _).symm.trans
        ((Submodule.quotEquivOfEq _ _ hkerφ.symm).trans
          (LinearMap.quotKerEquivOfSurjective φ hsurjφ))
    rw [eQ.length_eq, eN.length_eq,
      (Submodule.quotEquivOfEq _ _ (pow_one (maximalIdeal ℤ_[ℓ])).symm).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal ℤ_[ℓ] 1, Nat.cast_one]
  have haug := Iwasawa.padicInt_augmentation_nu_growth_witness ℓ
  exact ⟨⟨hnuO, hnuL⟩,
    ⟨hμ_pn, hpn.lambdaInvariant_eq_zero, hpn.charIdeal_eq_top, hlen_pn⟩,
    ⟨haug.2.2.1, haug.2.2.2.1, fun n ↦ (haug.2.2.2.2.1 n).1⟩⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
