module

public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.CyclicHochschildSerre
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.LimitKernelControl
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TateTwistAlgebra
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TwistedCoinvariantQuotient
public import PaperLib.NumberTheory.EtaleCohomology.TowerNormDescent
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.NumberTheory.Iwasawa.ZpExtension

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.RingTheory.Support
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Tate-Twist Coinvariant Descent and Valuation Bounds in $\mathbb{Z}_p$-Towers

Building on the Galois $\mathbb{Z}_p$-tower norm filtrations and $\Lambda$-algebra character-twist
module bridges established in `PaperLib.NumberTheory.EtaleCohomology.TowerNormDescent`, this
module proves the Soulé–Jannsen coinvariant descent theorems, prime-support finiteness criteria,
uniform kernel/cokernel and $p$-adic valuation transfer bounds, Iwasawa $(\mu, \lambda, \nu)$
growth transfer, and cyclotomic $\mathbb{Z}_3$- and $\mathbb{Z}_5$-tower realizations with central
cyclotomic sharpness counterexamples.

Following C. Soulé, *Perfect forms and the Vandiver conjecture* (*J. Reine Angew. Math.* **517**,
1999, 209–221) and J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields* (2nd
ed., Springer, 2008, Chapters VIII–XI), this module establishes:

1. **Support criteria and twisted torsion stabilization**: ascending monotonicity and Noetherian
   finite-cardinality stabilization of `tateOmegaTorsion`, uniform finiteness and pseudo-nullity
   under `AvoidsTwistedSupport`, and exact equivalence between levelwise finiteness of
   $M / \theta_{p, n, u, i} M$ and `AvoidsTwistedSupport` / `AvoidsCyclotomicSupport` of
   `TwistedIwasawaModule`.
2. **Uniform twisted descent, valuation transfer, and exactness**: six-term snake exactness and
   short-exact projective-limit error bounds for `tateOmegaSeries`, uniform four-term kernel and
   cokernel cardinality bounds, equivalence of levelwise finiteness of $H_n$ with
   `AvoidsTwistedSupport`, uniform $p$-adic valuation transfer bounds
   $\lvert v_p(\# H_n) - v_p(\#(X_\infty / \theta_{p, n, u, i} X_\infty)) \rvert \le C$, asymptotic
   Iwasawa $(\mu, \lambda, \nu)$ valuation transfer, exact $\Lambda$-linear descent isomorphisms
   without nonzero finite submodules, and uniform pseudo-isomorphism twisted coinvariant bounds.
3. **Concrete cyclotomic $\mathbb{Z}_3$- and $\mathbb{Z}_5$-tower realizations and sharpness**:
   explicit `0`-axiom realizations along `ratCyclotomicZpExtension 3` ($u = 4, i = 1$) with
   nontrivial finite error and Eisenstein twist regularization, and along
   `ratCyclotomicZpExtension 5` ($u = 6, i = 1$) with exact twisted descent isomorphisms at every
   level $n \in \mathbb{N}$, paired with central untwisted ($i = 0$) cyclotomic sharpness on
   $\mathbb{Z}_3\llbracket X \rrbracket / (\omega_{3, 1}(X))$.

## Main declarations

* `EtaleCohomology.CoinvariantDescent.exists_natCard_tateOmegaTorsion_stabilizes`,
  `EtaleCohomology.CoinvariantDescent.finite_tateOmegaTorsion_of_avoidsTwistedSupport`,
  `EtaleCohomology.CoinvariantDescent.finite_quotSMulTop_omegaSeries_iff_avoidsSupport`,
  `EtaleCohomology.CoinvariantDescent.finite_quotSMulTop_tateOmega_iff_avoidsTwistedSupport`.
* `EtaleCohomology.CoinvariantDescent.tateOmega_snake_six_term_exact`,
  `EtaleCohomology.CoinvariantDescent.natCard_ker_coker_tateOmega_shortExact_left`,
  `EtaleCohomology.CoinvariantDescent.abs_padicValNat_tateOmega_shortExact_right`,
  `EtaleCohomology.CoinvariantDescent.exists_uniform_ker_coker_of_twisted_descent`,
  `EtaleCohomology.CoinvariantDescent.finite_descent_iff_avoidsTwistedSupport`,
  `EtaleCohomology.CoinvariantDescent.exists_uniform_padicValNat_of_twisted_descent`,
  `EtaleCohomology.CoinvariantDescent.exists_padicValNat_growth_of_twisted_descent`,
  `EtaleCohomology.CoinvariantDescent.twistedDescentEquivOfNoFiniteSubmodules`,
  `EtaleCohomology.CoinvariantDescent.isPseudoIsomorphism_tateOmega_uniform_bounds`.
* `EtaleCohomology.CoinvariantDescent.ratCyclotomicThree_twisted_descent_witness`,
  `EtaleCohomology.CoinvariantDescent.ratCyclotomicFive_exact_descent_witness`,
  `EtaleCohomology.CoinvariantDescent.padicThree_linear_avoidsCyclotomicSupport_witness`,
  `EtaleCohomology.CoinvariantDescent.padicFive_eisenstein_avoidsCyclotomicSupport_witness`,
  `EtaleCohomology.CoinvariantDescent.central_cyclotomic_infinite_descent_counterexample`.
-/

@[expose] public section

open Function IsLocalRing Polynomial PowerSeries Submodule
open EtaleCohomology.TowerDescent
open scoped Pointwise Polynomial PowerSeries

namespace EtaleCohomology.CoinvariantDescent

/-! ### 1. Support Characterization and Twisted Torsion Stabilization -/

section TwistedTorsionStabilizationAndSupport

/-- Ascending inclusion `tateOmegaTorsion p u i N m ≤ tateOmegaTorsion p u i N n` for $m \le n$. -/
theorem tateOmegaTorsion_le_of_le {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] (u : Oˣ)
    (i : ℤ) {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N] {m n : ℕ} (hmn : m ≤ n) :
    tateOmegaTorsion p u i N m ≤ tateOmegaTorsion p u i N n := by
  intro x hx
  rw [mem_tateOmegaTorsion_iff] at hx ⊢
  rw [← tateNuSeries_mul_tateOmegaSeries p u i hmn, mul_smul, hx, smul_zero]

/-- Monotonicity of `n ↦ tateOmegaTorsion p u i N n`. -/
theorem monotone_tateOmegaTorsion (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] (u : Oˣ)
    (i : ℤ) (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] :
    Monotone (tateOmegaTorsion p u i N) :=
  fun _ _ hmn ↦ tateOmegaTorsion_le_of_le u i hmn

/-- **Noetherian finite-cardinality stabilization for `tateOmegaTorsion`:** if $N$ is Noetherian
over $\mathcal{O}\llbracket X \rrbracket$ and every $N[\theta_{p, n, u, i}]$ is finite, then
`tateOmegaTorsionSup p u i N` stabilizes at some index $n_0 \in \mathbb{N}$ of positive finite
cardinality bounding (and divisible by) every level's cardinality. -/
theorem exists_natCard_tateOmegaTorsion_stabilizes {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] (u : Oˣ) (i : ℤ) {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N]
    [IsNoetherian O⟦X⟧ N] (hfin : ∀ n : ℕ, Finite (tateOmegaTorsion p u i N n)) :
    ∃ n₀ : ℕ,
      Finite (tateOmegaTorsionSup p u i N) ∧
      tateOmegaTorsionSup p u i N = tateOmegaTorsion p u i N n₀ ∧
      0 < Nat.card (tateOmegaTorsion p u i N n₀) ∧
      (∀ n ≥ n₀,
        Nat.card (tateOmegaTorsion p u i N n) = Nat.card (tateOmegaTorsion p u i N n₀)) ∧
      (∀ n : ℕ,
        Nat.card (tateOmegaTorsion p u i N n) ∣ Nat.card (tateOmegaTorsion p u i N n₀) ∧
        Nat.card (tateOmegaTorsion p u i N n) ≤ Nat.card (tateOmegaTorsion p u i N n₀)) := by
  obtain ⟨n₀, hn₀_eq⟩ :=
    WellFoundedGT.monotone_chain_condition ⟨tateOmegaTorsion p u i N,
      monotone_tateOmegaTorsion p u i N⟩
  have hstab : ∀ n ≥ n₀, tateOmegaTorsion p u i N n = tateOmegaTorsion p u i N n₀ :=
    fun n hn ↦ (hn₀_eq n hn).symm
  have hle_all : ∀ n : ℕ, tateOmegaTorsion p u i N n ≤ tateOmegaTorsion p u i N n₀ := fun n ↦ by
    obtain hle | hge := le_total n n₀
    · exact tateOmegaTorsion_le_of_le u i hle
    · rw [hstab n hge]
  have hsup : tateOmegaTorsionSup p u i N = tateOmegaTorsion p u i N n₀ := by
    rw [tateOmegaTorsionSup_def]
    exact le_antisymm (iSup_le hle_all) (le_iSup (fun k : ℕ ↦ tateOmegaTorsion p u i N k) n₀)
  have hfin₀ : Finite (tateOmegaTorsion p u i N n₀) := hfin n₀
  have hfin_sup : Finite (tateOmegaTorsionSup p u i N) := by
    rw [hsup]
    exact hfin₀
  have hpos₀ : 0 < Nat.card (tateOmegaTorsion p u i N n₀) := Nat.card_pos
  refine ⟨n₀, hfin_sup, hsup, hpos₀, fun n hn ↦ by rw [hstab n hn], fun n ↦ ?_⟩
  have hdvd : Nat.card (tateOmegaTorsion p u i N n) ∣ Nat.card (tateOmegaTorsion p u i N n₀) :=
    AddSubgroup.card_dvd_of_le (show (tateOmegaTorsion p u i N n).toAddSubgroup ≤
      (tateOmegaTorsion p u i N n₀).toAddSubgroup from hle_all n)
  exact ⟨hdvd, Nat.le_of_dvd hpos₀ hdvd⟩

/-- **Uniform finiteness of twisted $\theta$-torsion away from twisted cyclotomic primes.** -/
theorem finite_tateOmegaTorsion_of_avoidsTwistedSupport {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    {u : Oˣ} {i : ℤ} {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N]
    (havoid : AvoidsTwistedSupport p u i N) :
    (∀ n : ℕ, Finite (tateOmegaTorsion p u i N n)) ∧
      TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (tateOmegaTorsionSup p u i N) ∧
      Finite (tateOmegaTorsionSup p u i N) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hfin : ∀ n : ℕ, Finite (tateOmegaTorsion p u i N n) := fun n ↦ by
    have hfg : Module.Finite O⟦X⟧ (tateOmegaTorsion p u i N n) :=
      Module.Finite.of_injective (tateOmegaTorsion p u i N n).subtype
        (tateOmegaTorsion p u i N n).injective_subtype
    have hann : tateOmegaSeries p u i n ∈
        Module.annihilator O⟦X⟧ (tateOmegaTorsion p u i N n) := by
      rw [Module.mem_annihilator]
      intro y
      exact Subtype.ext (mem_tateOmegaTorsion_iff.mp y.2)
    have hpn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (tateOmegaTorsion p u i N n) :=
      TauCeti.Iwasawa.isPseudoNull_of_mem_annihilator (havoid n) hann
        (Module.support_subset_of_injective (tateOmegaTorsion p u i N n).subtype
          (tateOmegaTorsion p u i N n).injective_subtype)
    exact (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mp hpn
  obtain ⟨_, hfin_sup, _, _, _, _⟩ :=
    exists_natCard_tateOmegaTorsion_stabilizes u i hfin
  exact ⟨hfin, (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mpr hfin_sup, hfin_sup⟩

private lemma finite_quotSMulTop_iff_forall_support {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)] {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] (θ : O⟦X⟧) :
    Finite (QuotSMulTop θ M) ↔
      ∀ 𝔭 ∈ Module.support O⟦X⟧ M, 𝔭.asIdeal.height ≤ 1 → θ ∉ 𝔭.asIdeal := by
  have hdim : ringKrullDim O⟦X⟧ = 2 :=
    TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have hfgQ : Module.Finite O⟦X⟧ (QuotSMulTop θ M) :=
    Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  let eQuot : (M ⧸ (Ideal.span {θ} • (⊤ : Submodule O⟦X⟧ M))) ≃ₗ[O⟦X⟧] QuotSMulTop θ M :=
    Submodule.quotEquivOfEq _ _ (Submodule.ideal_span_singleton_smul θ ⊤)
  have hsupp : Module.support O⟦X⟧ (QuotSMulTop θ M) =
      Module.support O⟦X⟧ M ∩ PrimeSpectrum.zeroLocus (Ideal.span {θ}) := by
    rw [← eQuot.support_eq, Module.support_quotient]
  rw [← TauCeti.Iwasawa.isPseudoNull_iff_finite hdim, TauCeti.Iwasawa.isPseudoNull_iff_support,
    hsupp]
  constructor
  · rintro ⟨_, hht⟩ 𝔭 h𝔭 hle hmem
    have hz : 𝔭 ∈ PrimeSpectrum.zeroLocus (Ideal.span {θ}) := by
      rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.span_singleton_le_iff_mem]
      exact hmem
    exact (hht 𝔭 ⟨h𝔭, hz⟩).not_ge hle
  · intro havoid
    refine ⟨hfgQ, fun 𝔭 ⟨h𝔭, hz⟩ ↦ ?_⟩
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      Ideal.span_singleton_le_iff_mem] at hz
    exact not_le.mp fun hle ↦ havoid 𝔭 h𝔭 hle hz

/-- **Exact support criterion for untwisted coinvariant finiteness:** for a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module $M$ over a discrete valuation ring $\mathcal{O}$ with
finite residue field, $M / \omega_{p, n} M$ is finite for all $n \in \mathbb{N}$ if and only if
`AvoidsCyclotomicSupport p O M` holds. -/
theorem finite_quotSMulTop_omegaSeries_iff_avoidsSupport (p : ℕ) {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)] (M : Type*)
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) ↔
      AvoidsCyclotomicSupport p O M := by
  rw [avoidsCyclotomicSupport_iff]
  exact forall_congr' fun n ↦ finite_quotSMulTop_iff_forall_support (Iwasawa.omegaSeries p O n)

/-- **Exact support criterion for twisted coinvariant finiteness:** for a finitely generated
$\mathcal{O}\llbracket X \rrbracket$-module $M$ over a complete discrete valuation ring
$\mathcal{O}$ with finite residue field and $(u : \mathcal{O}) - 1 \in \mathfrak{m}_{\mathcal{O}}$,
levelwise finiteness of $M / \theta_{p, n, u, i} M$ is equivalent both to
`AvoidsTwistedSupport p u i M` and to `AvoidsCyclotomicSupport` of `TwistedIwasawaModule`. -/
theorem finite_quotSMulTop_tateOmega_iff_avoidsTwistedSupport (p : ℕ) {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) (i : ℤ) (M : Type*)
    [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    ((∀ n : ℕ, Finite (QuotSMulTop (tateOmegaSeries p u i n) M)) ↔
      AvoidsTwistedSupport p u i M) ∧
    ((∀ n : ℕ, Finite (QuotSMulTop (tateOmegaSeries p u i n) M)) ↔
      AvoidsCyclotomicSupport p O (TwistedIwasawaModule (maximalIdeal O) u hu i M)) := by
  have h1 : (∀ n : ℕ, Finite (QuotSMulTop (tateOmegaSeries p u i n) M)) ↔
      AvoidsTwistedSupport p u i M := by
    rw [avoidsTwistedSupport_iff]
    exact forall_congr' fun n ↦ finite_quotSMulTop_iff_forall_support (tateOmegaSeries p u i n)
  exact ⟨h1, h1.trans (avoidsCyclotomicSupport_twistedIwasawaModule_iff hu i p M).symm⟩

end TwistedTorsionStabilizationAndSupport

/-! ### 2. Uniform Kernel-Cokernel, Valuation, and Pseudo-Isomorphism Bounds -/

section UniformTwistedDescent

/-- **Six-term snake exact sequence for `tateOmegaSeries p u i n`.** -/
theorem tateOmega_snake_six_term_exact (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ)
    {E Y M : Type*} [AddCommGroup E] [Module O⟦X⟧ E] [AddCommGroup Y] [Module O⟦X⟧ Y]
    [AddCommGroup M] [Module O⟦X⟧ M] (n : ℕ) {ι : E →ₗ[O⟦X⟧] Y} {q : Y →ₗ[O⟦X⟧] M}
    (hι : Injective ι) (hιq : Exact ι q) (hq : Surjective q) :
    let θ := tateOmegaSeries p u i n
    Injective (TauCeti.torsionByMap θ ι :
        tateOmegaTorsion p u i E n →ₗ[O⟦X⟧] tateOmegaTorsion p u i Y n) ∧
      Exact (TauCeti.torsionByMap θ ι) (TauCeti.torsionByMap θ q) ∧
      Exact (TauCeti.torsionByMap θ q) (TauCeti.torsionByδ θ hιq hι hq) ∧
      Exact (TauCeti.torsionByδ θ hιq hι hq) (QuotSMulTop.map θ ι) ∧
      Exact (QuotSMulTop.map θ ι) (QuotSMulTop.map θ q) ∧
      Surjective (QuotSMulTop.map θ q) :=
  snake_six_term_exact (tateOmegaSeries p u i n) hι hιq hq

/-- **Short-exact left kernel/cokernel bounds for `tateOmegaSeries p u i n`:** in an exact
sequence $0 \to M \xrightarrow{j} Y \xrightarrow{\pi} E \to 0$ with $E$ finite, the induced
twisted coinvariant map has finite kernel and cokernel of cardinality dividing
$\lvert E[\theta_{p, n, u, i}] \rvert$ and at most $\lvert E \rvert$ uniformly in $n$. -/
theorem natCard_ker_coker_tateOmega_shortExact_left (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ)
    (i : ℤ) {M Y E : Type*} [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup Y] [Module O⟦X⟧ Y]
    [AddCommGroup E] [Module O⟦X⟧ E] [Finite E] (n : ℕ)
    {j : M →ₗ[O⟦X⟧] Y} {π : Y →ₗ[O⟦X⟧] E}
    (hj : Injective j) (hjπ : Exact j π) (hπ : Surjective π) :
    let θ := tateOmegaSeries p u i n
    Finite (LinearMap.ker (QuotSMulTop.map θ j)) ∧
      Nat.card (LinearMap.ker (QuotSMulTop.map θ j)) ∣ Nat.card (tateOmegaTorsion p u i E n) ∧
      Nat.card (LinearMap.ker (QuotSMulTop.map θ j)) ≤ Nat.card E ∧
      Nat.card (QuotSMulTop θ Y ⧸ LinearMap.range (QuotSMulTop.map θ j)) =
        Nat.card (tateOmegaTorsion p u i E n) ∧
      Nat.card (QuotSMulTop θ Y ⧸ LinearMap.range (QuotSMulTop.map θ j)) ≤ Nat.card E :=
  natCard_ker_quotSMulTop_map_left_le (tateOmegaSeries p u i n) hj hjπ hπ

/-- **Short-exact right $p$-adic valuation bound for `tateOmegaSeries p u i n`:** in an exact
sequence $0 \to E \xrightarrow{\iota} Y \xrightarrow{q} M \to 0$ with $E$ finite and
$M / \theta_{p, n, u, i} M$ finite, $Y / \theta_{p, n, u, i} Y$ is finite with $p$-adic valuation
discrepancy bounded by $v_p(\lvert E \rvert)$ uniformly in $n$. -/
theorem abs_padicValNat_tateOmega_shortExact_right {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    (u : Oˣ) (i : ℤ) {E Y M : Type*} [AddCommGroup E] [Module O⟦X⟧ E] [Finite E]
    [AddCommGroup Y] [Module O⟦X⟧ Y] [AddCommGroup M] [Module O⟦X⟧ M] (n : ℕ)
    {ι : E →ₗ[O⟦X⟧] Y} {q : Y →ₗ[O⟦X⟧] M} (hιq : Exact ι q) (hq : Surjective q)
    [Finite (QuotSMulTop (tateOmegaSeries p u i n) M)] :
    Finite (QuotSMulTop (tateOmegaSeries p u i n) Y) ∧
      |(padicValNat p (Nat.card (QuotSMulTop (tateOmegaSeries p u i n) Y)) : ℤ) -
        (padicValNat p (Nat.card (QuotSMulTop (tateOmegaSeries p u i n) M)) : ℤ)| ≤
          (padicValNat p (Nat.card E) : ℤ) :=
  abs_padicValNat_quotSMulTop_sub_le_of_finite_left (tateOmegaSeries p u i n) hιq hq

section DVRTwistedTower

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (ResidueField O)] {u : Oˣ} {i : ℤ} {E X N : Type*}
  [AddCommGroup E] [Module O⟦X⟧ E] [AddCommGroup X] [Module O⟦X⟧ X]
  [AddCommGroup N] [Module O⟦X⟧ N] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
  [∀ n, Module O⟦X⟧ (H n)]

/-- **Uniform finite-kernel and finite-cokernel bounds along a twisted coinvariant descent tower**
when $E$ is finite and $N$ avoids $(u, i)$-twisted cyclotomic height-one support. -/
theorem exists_uniform_ker_coker_of_twisted_descent [Finite E] [Module.Finite O⟦X⟧ N]
    (havoidN : AvoidsTwistedSupport p u i N)
    {α : ∀ n, tateOmegaTorsion p u i E n →ₗ[O⟦X⟧] QuotSMulTop (tateOmegaSeries p u i n) X}
    {f : ∀ n, QuotSMulTop (tateOmegaSeries p u i n) X →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] tateOmegaTorsion p u i N n}
    (hαf : ∀ n, Exact (α n) (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    ∃ n₀ : ℕ,
      (∀ n : ℕ,
        Finite (LinearMap.ker (f n)) ∧
        Nat.card (LinearMap.ker (f n)) ≤ Nat.card E ∧
        Finite (H n ⧸ LinearMap.range (f n)) ∧
        Nat.card (H n ⧸ LinearMap.range (f n)) ≤ Nat.card (tateOmegaTorsion p u i N n₀)) ∧
      (∀ n ≥ n₀,
        Nat.card (H n ⧸ LinearMap.range (f n)) = Nat.card (tateOmegaTorsion p u i N n₀)) := by
  obtain ⟨hfinN, _, _⟩ := finite_tateOmegaTorsion_of_avoidsTwistedSupport havoidN
  obtain ⟨n₀, _, _, _, hstab, hbound⟩ :=
    exists_natCard_tateOmegaTorsion_stabilizes u i hfinN
  refine ⟨n₀, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · have hfinEn : Finite (tateOmegaTorsion p u i E n) := inferInstance
    have hdvdE : Nat.card (tateOmegaTorsion p u i E n) ∣ Nat.card E :=
      AddSubgroup.card_addSubgroup_dvd_card (tateOmegaTorsion p u i E n).toAddSubgroup
    have hleE : Nat.card (tateOmegaTorsion p u i E n) ≤ Nat.card E :=
      Nat.le_of_dvd Nat.card_pos hdvdE
    obtain ⟨hfin_ker, _, hle_ker⟩ := natCard_ker_dvd_of_exact₄ (hαf n)
    have hfinNn : Finite (tateOmegaTorsion p u i N n) := hfinN n
    obtain ⟨hcoker_card, hcoker_fin_iff⟩ := natCard_coker_eq_of_exact₄ (hfg n) (hg n)
    refine ⟨hfin_ker, hle_ker.trans hleE, hcoker_fin_iff.mpr hfinNn, ?_⟩
    rw [hcoker_card]
    exact (hbound n).2
  · rw [(natCard_coker_eq_of_exact₄ (hfg n) (hg n)).1, hstab n hn]

/-- **Equivalence of levelwise finiteness of $H_n$ with `AvoidsTwistedSupport` /
`AvoidsCyclotomicSupport` of `TwistedIwasawaModule`.** -/
theorem finite_descent_iff_avoidsTwistedSupport [IsAdicComplete (maximalIdeal O) O]
    (hu : (u : O) - 1 ∈ maximalIdeal O) [Finite E] [Module.Finite O⟦X⟧ X]
    [Module.Finite O⟦X⟧ N] (havoidN : AvoidsTwistedSupport p u i N)
    {α : ∀ n, tateOmegaTorsion p u i E n →ₗ[O⟦X⟧] QuotSMulTop (tateOmegaSeries p u i n) X}
    {f : ∀ n, QuotSMulTop (tateOmegaSeries p u i n) X →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] tateOmegaTorsion p u i N n}
    (hαf : ∀ n, Exact (α n) (f n)) (hfg : ∀ n, Exact (f n) (g n)) :
    ((∀ n : ℕ, Finite (H n)) ↔ AvoidsTwistedSupport p u i X) ∧
    ((∀ n : ℕ, Finite (H n)) ↔
      AvoidsCyclotomicSupport p O (TwistedIwasawaModule (maximalIdeal O) u hu i X)) := by
  obtain ⟨hfinN, _, _⟩ := finite_tateOmegaTorsion_of_avoidsTwistedSupport havoidN
  have hlevel : (∀ n : ℕ, Finite (H n)) ↔
      (∀ n : ℕ, Finite (QuotSMulTop (tateOmegaSeries p u i n) X)) := by
    refine forall_congr' fun n ↦ ?_
    have hfinEn : Finite (tateOmegaTorsion p u i E n) := inferInstance
    have hfinNn : Finite (tateOmegaTorsion p u i N n) := hfinN n
    exact finite_iff_of_exact₄ (hαf n) (hfg n)
  obtain ⟨htw, huntw⟩ :=
    finite_quotSMulTop_tateOmega_iff_avoidsTwistedSupport p hu i X
  exact ⟨hlevel.trans htw, hlevel.trans huntw⟩

private lemma padicValNat_le_of_dvd_pos {a b : ℕ} (hb : 0 < b) (hdvd : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  obtain ⟨k, rfl⟩ := hdvd
  have ha : a ≠ 0 := left_ne_zero_of_mul hb.ne'
  have hk : k ≠ 0 := right_ne_zero_of_mul hb.ne'
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.multiplicity_mul ha hk]
  exact Nat.le_add_right _ _

/-- **Uniform two-sided $p$-adic valuation transfer bound along twisted coinvariant descent:**
`|v_p(#H_n) - v_p(#(X / θ_{p, n, u, i} X))| ≤ C` uniformly in $n \in \mathbb{N}$. -/
theorem exists_uniform_padicValNat_of_twisted_descent [Finite E] [Module.Finite O⟦X⟧ X]
    [Module.Finite O⟦X⟧ N] (havoidX : AvoidsTwistedSupport p u i X)
    (havoidN : AvoidsTwistedSupport p u i N)
    {α : ∀ n, tateOmegaTorsion p u i E n →ₗ[O⟦X⟧] QuotSMulTop (tateOmegaSeries p u i n) X}
    {f : ∀ n, QuotSMulTop (tateOmegaSeries p u i n) X →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] tateOmegaTorsion p u i N n}
    (hαf : ∀ n, Exact (α n) (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ,
      Finite (H n) ∧
      |(padicValNat p (Nat.card (H n)) : ℤ) -
        (padicValNat p (Nat.card (QuotSMulTop (tateOmegaSeries p u i n) X)) : ℤ)| ≤ C := by
  obtain ⟨hfinN, _, _⟩ := finite_tateOmegaTorsion_of_avoidsTwistedSupport havoidN
  obtain ⟨n₀, _, _, hpos₀, _, hbound⟩ :=
    exists_natCard_tateOmegaTorsion_stabilizes u i hfinN
  have hfinX : ∀ n : ℕ, Finite (QuotSMulTop (tateOmegaSeries p u i n) X) := fun n ↦
    (finite_quotSMulTop_iff_forall_support (tateOmegaSeries p u i n)).mpr (havoidX n)
  set C : ℤ := max (padicValNat p (Nat.card E) : ℤ)
    (padicValNat p (Nat.card (tateOmegaTorsion p u i N n₀)) : ℤ)
  refine ⟨C, le_trans (Nat.cast_nonneg _) (le_max_left _ _), fun n ↦ ?_⟩
  have hfinEn : Finite (tateOmegaTorsion p u i E n) := inferInstance
  have hfinNn : Finite (tateOmegaTorsion p u i N n) := hfinN n
  have hfinXn : Finite (QuotSMulTop (tateOmegaSeries p u i n) X) := hfinX n
  have hfinHn : Finite (H n) := (finite_iff_of_exact₄ (hαf n) (hfg n)).mpr hfinXn
  obtain ⟨_, habs⟩ := abs_padicValNat_sub_le_of_exact₄ (p := p) (hαf n) (hfg n) (hg n)
  have hdvdE : Nat.card (tateOmegaTorsion p u i E n) ∣ Nat.card E :=
    AddSubgroup.card_addSubgroup_dvd_card (tateOmegaTorsion p u i E n).toAddSubgroup
  have hvE : (padicValNat p (Nat.card (tateOmegaTorsion p u i E n)) : ℤ) ≤
      (padicValNat p (Nat.card E) : ℤ) :=
    Int.ofNat_le.mpr (padicValNat_le_of_dvd_pos Nat.card_pos hdvdE)
  have hvN : (padicValNat p (Nat.card (tateOmegaTorsion p u i N n)) : ℤ) ≤
      (padicValNat p (Nat.card (tateOmegaTorsion p u i N n₀)) : ℤ) :=
    Int.ofNat_le.mpr (padicValNat_le_of_dvd_pos hpos₀ (hbound n).1)
  exact ⟨hfinHn, habs.trans (max_le_max hvE hvN)⟩

/-- **Asymptotic Iwasawa $(\mu, \lambda, \nu)$ $p$-adic valuation growth along a short exact
twisted descent tower.** -/
theorem exists_padicValNat_growth_of_twisted_descent [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p]
    (hu : (u : O) - 1 ∈ maximalIdeal O) [Module.Finite O⟦X⟧ X] [Module.Finite O⟦X⟧ N]
    [Module O X] [IsScalarTower O O⟦X⟧ X]
    (havoidX : AvoidsTwistedSupport p u i X) (havoidN : AvoidsTwistedSupport p u i N)
    {f : ∀ n, QuotSMulTop (tateOmegaSeries p u i n) X →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] tateOmegaTorsion p u i N n}
    (hf : ∀ n, Injective (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    let X' := TwistedIwasawaModule (maximalIdeal O) u hu i X
    Module.IsTorsion O⟦X⟧ X' ∧
      ∃ (N₁ : ℕ) (ν_H : ℤ), ∀ n ≥ N₁,
        0 < Nat.card (H n) ∧
        (padicValNat p (Nat.card (H n)) : ℤ) =
          (Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O X' : ℤ) * (p : ℤ) ^ n +
            (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
              (TauCeti.Iwasawa.lambdaInvariant O X' : ℤ) * (n : ℤ) + ν_H := by
  intro X'
  have hfinX : ∀ n : ℕ, Finite (QuotSMulTop (tateOmegaSeries p u i n) X) := fun n ↦
    (finite_quotSMulTop_iff_forall_support (tateOmegaSeries p u i n)).mpr (havoidX n)
  have hfinX' : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) X') := fun n ↦ by
    have hfinXn : Finite (QuotSMulTop (tateOmegaSeries p u i n) X) := hfinX n
    exact Finite.of_equiv _ (twistedCoinvariantLinearEquiv hu i p n X).symm.toEquiv
  have hX'_tors : Module.IsTorsion O⟦X⟧ X' :=
    Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfinX'
  obtain ⟨N₀, ν_X, hgrowth⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfinX'
  obtain ⟨hfinN, _, _⟩ := finite_tateOmegaTorsion_of_avoidsTwistedSupport havoidN
  obtain ⟨n₀, _, _, hpos_coker, hstab_coker, _⟩ :=
    exists_natCard_tateOmegaTorsion_stabilizes u i hfinN
  refine ⟨hX'_tors, max N₀ n₀,
    ν_X + (padicValNat p (Nat.card (tateOmegaTorsion p u i N n₀)) : ℤ), fun n hn ↦ ?_⟩
  have hN₀ : N₀ ≤ n := (le_max_left N₀ n₀).trans hn
  have hn₀ : n₀ ≤ n := (le_max_right N₀ n₀).trans hn
  obtain ⟨hposX'_n, hvalX'_n⟩ := hgrowth n hN₀
  have hcard_eq : Nat.card (QuotSMulTop (tateOmegaSeries p u i n) X) =
      Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) X') :=
    (natCard_quotSMulTop_twistedIwasawaModule hu i p n X).symm
  have hposX_n : 0 < Nat.card (QuotSMulTop (tateOmegaSeries p u i n) X) :=
    hcard_eq.symm ▸ hposX'_n
  have hker_sub : Subsingleton (LinearMap.ker (f n)) :=
    (LinearMap.ker_eq_bot.mpr (hf n)) ▸ inferInstance
  have hfinNn : Finite (tateOmegaTorsion p u i N n) := hfinN n
  have hfinXn : Finite (QuotSMulTop (tateOmegaSeries p u i n) X) := hfinX n
  have hker1 : Nat.card (LinearMap.ker (f n)) = 1 := Nat.card_unique
  have hmul : Nat.card (H n) =
      Nat.card (QuotSMulTop (tateOmegaSeries p u i n) X) *
        Nat.card (tateOmegaTorsion p u i N n₀) := by
    have h4 := natCard_mul_ker_eq_natCard_mul_coker_of_exact₄ (hfg n) (hg n)
    rw [hker1, mul_one, hstab_coker n hn₀] at h4
    exact h4
  have hposH : 0 < Nat.card (H n) := by
    rw [hmul]
    exact Nat.mul_pos hposX_n hpos_coker
  have hvalH : (padicValNat p (Nat.card (H n)) : ℤ) =
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) X')) : ℤ) +
        (padicValNat p (Nat.card (tateOmegaTorsion p u i N n₀)) : ℤ) := by
    rw [hmul, hcard_eq, Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
      Nat.multiplicity_mul hposX'_n.ne' hpos_coker.ne', Nat.cast_add]
  refine ⟨hposH, ?_⟩
  rw [hvalH, hvalX'_n]
  ring

omit [Fact p.Prime] in
/-- **Uniform pseudo-isomorphism twisted coinvariant bounds:** for any pseudo-isomorphism
$\varphi : M \to M'$ of $\mathcal{O}\llbracket X \rrbracket$-modules, `ker φ` and `coker φ` are
finite and control finiteness and two-sided cardinalities of twisted coinvariants uniformly across
all levels $n \in \mathbb{N}$. -/
theorem isPseudoIsomorphism_tateOmega_uniform_bounds {M M' : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [AddCommGroup M'] [Module O⟦X⟧ M'] {φ : M →ₗ[O⟦X⟧] M'}
    (hφ : TauCeti.Iwasawa.IsPseudoIsomorphism φ) :
    Finite (LinearMap.ker φ) ∧
      Finite (M' ⧸ LinearMap.range φ) ∧
      ∀ n : ℕ,
        let θ := tateOmegaSeries p u i n
        (Finite (QuotSMulTop θ M) ↔ Finite (QuotSMulTop θ M')) ∧
        Nat.card (QuotSMulTop θ M') ≤
          Nat.card (M' ⧸ LinearMap.range φ) * Nat.card (QuotSMulTop θ M) ∧
        Nat.card (QuotSMulTop θ M) ≤
          Nat.card (LinearMap.ker φ) * Nat.card (M' ⧸ LinearMap.range φ) *
            Nat.card (QuotSMulTop θ M') := by
  obtain ⟨hK, hC, _, _, _⟩ :=
    isPseudoIsomorphism_quotSMulTop_uniform_bounds hφ (tateOmegaSeries p u i 0)
  refine ⟨hK, hC, fun n ↦ ?_⟩
  obtain ⟨_, _, hiff, hlo, hhi⟩ :=
    isPseudoIsomorphism_quotSMulTop_uniform_bounds hφ (tateOmegaSeries p u i n)
  exact ⟨hiff, hlo, hhi⟩

end DVRTwistedTower

/-- **Exact $\Lambda$-linear twisted coinvariant isomorphism in the absence of nonzero finite
submodules:** when $E$ is a subsingleton, $N[\theta_{p, n, u, i}]$ is finite, and $N$ has no
nonzero finite $\mathcal{O}\llbracket X \rrbracket$-submodules, $f_n$ promotes to an exact
$\mathcal{O}\llbracket X \rrbracket$-linear isomorphism
$X_\infty / \theta_{p, n, u, i} X_\infty \simeq_{\mathcal{O}\llbracket X \rrbracket} H_n$. -/
noncomputable def twistedDescentEquivOfNoFiniteSubmodules {p : ℕ} {O : Type*} [CommRing O]
    {u : Oˣ} {i : ℤ} {E X N : Type*} [AddCommGroup E] [Module O⟦X⟧ E] [Subsingleton E]
    [AddCommGroup X] [Module O⟦X⟧ X] [AddCommGroup N] [Module O⟦X⟧ N]
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module O⟦X⟧ (H n)]
    (n : ℕ) (hfinN : Finite (tateOmegaTorsion p u i N n))
    (hno_fin : ∀ F : Submodule O⟦X⟧ N, Finite F → F = ⊥)
    {α : tateOmegaTorsion p u i E n →ₗ[O⟦X⟧] QuotSMulTop (tateOmegaSeries p u i n) X}
    {f : QuotSMulTop (tateOmegaSeries p u i n) X →ₗ[O⟦X⟧] H n}
    {g : H n →ₗ[O⟦X⟧] tateOmegaTorsion p u i N n}
    (hαf : Exact α f) (hfg : Exact f g) :
    QuotSMulTop (tateOmegaSeries p u i n) X ≃ₗ[O⟦X⟧] H n := by
  have hsubN : Subsingleton (tateOmegaTorsion p u i N n) :=
    Submodule.subsingleton_iff_eq_bot.mpr (hno_fin (tateOmegaTorsion p u i N n) hfinN)
  exact descentEquivOfSubsingleton hαf hfg

@[scoped simp]
theorem twistedDescentEquivOfNoFiniteSubmodules_apply {p : ℕ} {O : Type*} [CommRing O]
    {u : Oˣ} {i : ℤ} {E X N : Type*} [AddCommGroup E] [Module O⟦X⟧ E] [Subsingleton E]
    [AddCommGroup X] [Module O⟦X⟧ X] [AddCommGroup N] [Module O⟦X⟧ N]
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module O⟦X⟧ (H n)]
    (n : ℕ) (hfinN : Finite (tateOmegaTorsion p u i N n))
    (hno_fin : ∀ F : Submodule O⟦X⟧ N, Finite F → F = ⊥)
    {α : tateOmegaTorsion p u i E n →ₗ[O⟦X⟧] QuotSMulTop (tateOmegaSeries p u i n) X}
    {f : QuotSMulTop (tateOmegaSeries p u i n) X →ₗ[O⟦X⟧] H n}
    {g : H n →ₗ[O⟦X⟧] tateOmegaTorsion p u i N n}
    (hαf : Exact α f) (hfg : Exact f g)
    (q : QuotSMulTop (tateOmegaSeries p u i n) X) :
    twistedDescentEquivOfNoFiniteSubmodules n hfinN hno_fin hαf hfg q = f q :=
  rfl

end UniformTwistedDescent

/-! ### 3. Cyclotomic $\mathbb{Z}_3$- and $\mathbb{Z}_5$-Tower Realizations and Sharpness -/

section RealizationsAndSharpness

section PadicThreeCyclotomicRealization

/-- **Concrete Ground Realization 1 (`p = 3`, `ratCyclotomicZpExtension 3`, `u = 4`, `i = 1`):**
vanishing of $(\mathbb{Z}_3(1))^{G_{\mathbb{Q}}}$, constant nonzero twisted descent kernel and
cokernel of order $3$ along $0 \to \mathfrak{m}_3/(X - 3) \to \Lambda_3/(X - 3) \to \mathbb{F}_3
\to 0$, and twist regularization of the degree-$2$ Eisenstein module
$\Lambda_3 / (X^2 + 3X + 3)$ from `¬ AvoidsCyclotomicSupport` to `AvoidsTwistedSupport` with
exact cardinality $3^{2n + 2}$ for $n \ge 1$. -/
theorem ratCyclotomicThree_twisted_descent_witness :
    let J₁ : Ideal ℤ_[3]⟦X⟧ :=
      Ideal.span {((Polynomial.X - Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}
    let 𝔪₃ : Ideal ℤ_[3]⟦X⟧ := maximalIdeal ℤ_[3]⟦X⟧
    let Y₁ := ℤ_[3]⟦X⟧ ⧸ J₁
    let M₁ : Submodule ℤ_[3]⟦X⟧ Y₁ := Submodule.map J₁.mkQ 𝔪₃
    let H₂ := ℤ_[3]⟦X⟧ ⧸
      Ideal.span {((Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}
    Iwasawa.IsZpExtension 3 ℚ (Iwasawa.ratCyclotomicZpExtension 3) ∧
      (Representation.tateLine 3 ℚ ℤ_[3] 1).invariants = ⊥ ∧
      (∀ n : ℕ,
        Nat.card (LinearMap.ker
          (QuotSMulTop.map (tateOmegaSeries 3 unitFourPadicThree 1 n) M₁.subtype)) = 3 ∧
        Nat.card (QuotSMulTop (tateOmegaSeries 3 unitFourPadicThree 1 n) Y₁ ⧸
          LinearMap.range
            (QuotSMulTop.map (tateOmegaSeries 3 unitFourPadicThree 1 n) M₁.subtype)) = 3 ∧
        Nat.card (QuotSMulTop (tateOmegaSeries 3 unitFourPadicThree 1 n) Y₁) = 3 ^ (n + 1)) ∧
      (¬ AvoidsCyclotomicSupport 3 ℤ_[3] H₂ ∧
        AvoidsTwistedSupport 3 unitFourPadicThree 1 H₂ ∧
        ∀ n ≥ 1,
          Nat.card (QuotSMulTop (tateOmegaSeries 3 unitFourPadicThree 1 n) H₂) =
            3 ^ (2 * n + 2)) := by
  intro J₁ 𝔪₃ Y₁ M₁ H₂
  have hJ₁𝔪₃ : J₁ ≤ 𝔪₃ := Ideal.span_singleton_le_iff_mem _ |>.mpr <| by
    apply Iwasawa.mem_maximalIdeal_of_constantCoeff_mem
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub, Ideal.neg_mem_iff, PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (3 : ℤ_[3])
  let E₃ := ℤ_[3]⟦X⟧ ⧸ 𝔪₃
  let j : M₁ →ₗ[ℤ_[3]⟦X⟧] Y₁ := M₁.subtype
  let π : Y₁ →ₗ[ℤ_[3]⟦X⟧] E₃ := Submodule.mapQ J₁ 𝔪₃ LinearMap.id hJ₁𝔪₃
  have hinj : Injective j := M₁.injective_subtype
  have hsurj : Surjective π := fun y ↦ by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective 𝔪₃ y
    exact ⟨Submodule.Quotient.mk r, rfl⟩
  have hex : Exact j π := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mapQ, Submodule.comap_id]
  have hcardE : Nat.card E₃ = 3 := by
    change Nat.card (ResidueField ℤ_[3]⟦X⟧) = 3
    rw [Nat.card_congr TauCeti.PowerSeries.residueFieldEquiv.toEquiv, PadicInt.card_residueField 3]
  have hfinE : Finite E₃ :=
    Nat.finite_of_card_ne_zero (hcardE.symm ▸ (by decide : (3 : ℕ) ≠ 0))
  obtain ⟨_, _, _, _, hlinY₁⟩ := padicInt_three_linear_twisted_coinvariant
  have htate_eq : ∀ n : ℕ,
      tateOmegaSeries 3 unitFourPadicThree 1 n =
        twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n)) := fun n ↦ by
    rw [tateOmegaSeries_def, zpow_one, coe_unitFourPadicThree]
  have hstep1 : ∀ n : ℕ,
      Nat.card (LinearMap.ker
        (QuotSMulTop.map (tateOmegaSeries 3 unitFourPadicThree 1 n) j)) = 3 ∧
      Nat.card (QuotSMulTop (tateOmegaSeries 3 unitFourPadicThree 1 n) Y₁ ⧸
        LinearMap.range (QuotSMulTop.map (tateOmegaSeries 3 unitFourPadicThree 1 n) j)) = 3 ∧
      Nat.card (QuotSMulTop (tateOmegaSeries 3 unitFourPadicThree 1 n) Y₁) = 3 ^ (n + 1) := by
    intro n
    set θ := tateOmegaSeries 3 unitFourPadicThree 1 n
    have hθ_eq : θ = twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n)) := htate_eq n
    obtain ⟨htorsY_bot, _, hcardY⟩ := hlinY₁ n
    rw [← hθ_eq] at htorsY_bot hcardY
    have hregY : Injective (fun y : Y₁ ↦ θ • y) := fun y₁ y₂ hy ↦ by
      change θ • y₁ = θ • y₂ at hy
      have hsub : θ • (y₁ - y₂) = 0 := by
        rw [smul_sub, hy, sub_self]
      exact sub_eq_zero.mp
        ((Submodule.mem_bot ℤ_[3]⟦X⟧).mp (htorsY_bot ▸ Submodule.mem_torsionBy_iff _ _ |>.mpr hsub))
    have hc_mem : (4 : ℤ_[3]) ^ (3 ^ n) - 1 ∈ maximalIdeal ℤ_[3] := by
      obtain ⟨hu4, _⟩ := isUnit_four_and_sub_one_mem_maximalIdeal_padicInt_three
      have hpow := unit_pow_sub_one_mem (α := hu4.unit)
        (by rwa [IsUnit.unit_spec]) (3 ^ n)
      rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hpow
    have hθ_m : θ ∈ 𝔪₃ := hθ_eq ▸ twistedOmegaSeries_mem_maximalIdeal 3 n hc_mem
    have htorsE_top : tateOmegaTorsion 3 unitFourPadicThree 1 E₃ n = ⊤ := by
      rw [tateOmegaTorsion_def, eq_top_iff]
      intro e _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective e
      rw [Submodule.mem_torsionBy_iff]
      change Ideal.Quotient.mk 𝔪₃ (θ * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact 𝔪₃.mul_mem_right r hθ_m
    have hinj_δ : Injective (TauCeti.torsionByδ θ hex hinj hsurj) :=
      TauCeti.injective_torsionByδ hex hinj hsurj hregY
    have hex_δ := TauCeti.exact_torsionByδ_quotSMulTop_map (r := θ) hex hinj hsurj
    have hker_card : Nat.card (LinearMap.ker (QuotSMulTop.map θ j)) = 3 := by
      rw [hex_δ.linearMap_ker_eq,
        ← Nat.card_congr (LinearEquiv.ofInjective _ hinj_δ).toEquiv,
        ← tateOmegaTorsion_def 3 unitFourPadicThree 1 E₃ n, htorsE_top,
        Nat.card_congr Submodule.topEquiv.toEquiv, hcardE]
    obtain ⟨_, _, _, hcoker_eq, _⟩ :=
      natCard_ker_coker_tateOmega_shortExact_left 3 unitFourPadicThree 1 n hinj hex hsurj
    rw [htorsE_top, Nat.card_congr Submodule.topEquiv.toEquiv, hcardE] at hcoker_eq
    exact ⟨hker_card, hcoker_eq, hcardY⟩
  obtain ⟨_, _, _, _, hinfH₂, hcardH₂_0, htwH₂⟩ :=
    padicInt_three_eisenstein_quadratic_twisted_coinvariant
  have hnot_avoidH₂ : ¬ AvoidsCyclotomicSupport 3 ℤ_[3] H₂ := by
    intro hav
    have hfin1 := (finite_quotSMulTop_omegaSeries_iff_avoidsSupport 3 H₂).mpr hav 1
    exact (not_finite_iff_infinite.mpr (hinfH₂ 1 le_rfl)) hfin1
  have hfin_all_H₂ : ∀ n : ℕ,
      Finite (QuotSMulTop (tateOmegaSeries 3 unitFourPadicThree 1 n) H₂) := by
    intro n
    rw [htate_eq n]
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rw [pow_zero, pow_one]
      exact Nat.finite_of_card_ne_zero (hcardH₂_0.symm ▸ (by decide : (3 : ℕ) ≠ 0))
    · exact (htwH₂ n hn_pos).2.1
  have havoid_tw_H₂ : AvoidsTwistedSupport 3 unitFourPadicThree 1 H₂ :=
    (finite_quotSMulTop_tateOmega_iff_avoidsTwistedSupport 3
      (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal unitFourPadicThree_mem_unitsPrincipal)
      1 H₂).1.mp hfin_all_H₂
  refine ⟨Iwasawa.instIsZpExtensionRatCyclotomic 3,
    invariants_tateLine_rat_padicInt_eq_bot 3 (by decide : (1 : ℤ) ≠ 0),
    hstep1, hnot_avoidH₂, havoid_tw_H₂, fun n hn ↦ ?_⟩
  rw [htate_eq n]
  exact (htwH₂ n hn).2.2

end PadicThreeCyclotomicRealization

section PadicFiveExactRealization

private lemma exists_pow_five_sub_one_mul_five {R : Type*} [CommRing R] (y : R)
    (hy1 : ∃ w₀ : R, y ^ 5 - 1 = 5 * w₀) (k : ℕ) (hk : 1 ≤ k) :
    ∃ w : R, y ^ (5 ^ k) - 1 = 5 * w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    rw [Nat.add_zero, pow_one]
    exact hy1
  | succ d ih =>
    obtain ⟨w, hw⟩ := ih (Nat.le_add_right 1 d)
    have hpow : y ^ (5 ^ (1 + (d + 1))) = (y ^ (5 ^ (1 + d))) ^ 5 := by
      rw [show 1 + (d + 1) = (1 + d) + 1 by omega, pow_succ, pow_mul]
    have hz : y ^ (5 ^ (1 + d)) = 1 + 5 * w := eq_add_of_sub_eq' hw
    refine ⟨5 * w + 50 * w ^ 2 + 250 * w ^ 3 + 625 * w ^ 4 + 625 * w ^ 5, ?_⟩
    rw [hpow, hz]
    ring

/-- **Concrete Ground Realization 2 (`p = 5`, `ratCyclotomicZpExtension 5`, `u = 6`, `i = 1`):**
vanishing of $(\mathbb{Z}_5(1))^{G_{\mathbb{Q}}}$, absence of nonzero finite submodules in
$M_5 = \mathbb{Z}_5\llbracket X \rrbracket / (X^2 + 5X + 5)$, exact twisted coinvariant cardinality
$5^{2n + 1}$ at every level $n \in \mathbb{N}$ (hence `AvoidsTwistedSupport` and trivial twisted
torsion), and exact $\Lambda_5$-linear descent isomorphism via
`twistedDescentEquivOfNoFiniteSubmodules` at all levels. -/
theorem ratCyclotomicFive_exact_descent_witness :
    have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let u₆ : ℤ_[5]ˣ :=
      (TauCeti.unitsPrincipalMk (p := 5) (f := 1) one_ne_zero (v := 6) ⟨1, by norm_num⟩).1
    let P : ℤ_[5][X] := Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5]) * Polynomial.X +
      Polynomial.C (5 : ℤ_[5])
    let M₅ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {(P : ℤ_[5]⟦X⟧)}
    Iwasawa.IsZpExtension 5 ℚ (Iwasawa.ratCyclotomicZpExtension 5) ∧
      (Representation.tateLine 5 ℚ ℤ_[5] 1).invariants = ⊥ ∧
      (∀ F : Submodule ℤ_[5]⟦X⟧ M₅, Finite F → F = ⊥) ∧
      AvoidsTwistedSupport 5 u₆ 1 M₅ ∧
      ∀ n : ℕ,
        tateOmegaTorsion 5 u₆ 1 M₅ n = ⊥ ∧
        Nat.card (QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅) = 5 ^ (2 * n + 1) ∧
        Nonempty (QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅ ≃ₗ[ℤ_[5]⟦X⟧]
          QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅) := by
  intro hp5 u₆ P M₅
  have hu₆_coe : (u₆ : ℤ_[5]) = 6 :=
    TauCeti.coe_unitsPrincipalMk (p := 5) (f := 1) one_ne_zero (v := 6) ⟨1, by norm_num⟩
  have hu₆_mem : u₆ ∈ TauCeti.unitsPrincipal 5 1 :=
    (TauCeti.unitsPrincipalMk (p := 5) (f := 1) one_ne_zero (v := 6) ⟨1, by norm_num⟩).2
  obtain ⟨_, _, _, hno_fin, _⟩ := eisenstein_degree_two_zero_torsion_witness
  have h5_mem : (5 : ℤ_[5]) ∈ maximalIdeal ℤ_[5] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self (5 : ℤ_[5])
  have hEis : P.IsEisensteinAt (maximalIdeal ℤ_[5]) :=
    TauCeti.isEisensteinAt_X_pow_add_C_mul_X_add_C_of_irreducible h5_mem PadicInt.irreducible_p
      (by decide : 2 ≤ 2)
  have hmonic : P.Monic := by
    change (Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5]) * Polynomial.X +
      Polynomial.C (5 : ℤ_[5])).Monic
    rw [add_assoc]
    exact Polynomial.monic_X_pow_add
      (Polynomial.degree_linear_le.trans_lt (by decide : (1 : WithBot ℕ) < (2 : ℕ)))
  have hdeg : P.natDegree = 2 :=
    Polynomial.natDegree_X_pow_add_C_mul_X_add_C (5 : ℤ_[5]) (5 : ℤ_[5]) (by decide : 2 ≤ 2)
  have hDist : P.IsDistinguishedAt (maximalIdeal ℤ_[5]) := ⟨⟨fun {k} hk ↦ hEis.mem hk⟩, hmonic⟩
  have H := hDist.isWeierstrassFactorizationAt
  have hfree : Module.Free ℤ_[5] M₅ := H.free_quotient
  have hfin : Module.Finite ℤ_[5] M₅ := H.finite_quotient
  have hfinrank : Module.finrank ℤ_[5] M₅ = 2 := by
    rw [H.finrank_quotient, hdeg]
  set J : Ideal ℤ_[5]⟦X⟧ := Ideal.span {(P : ℤ_[5]⟦X⟧)}
  have htate_eq : ∀ n : ℕ,
      tateOmegaSeries 5 u₆ 1 n =
        twistedOmegaSeries 5 n ((6 : ℤ_[5]) ^ (5 ^ n)) := fun n ↦ by
    rw [tateOmegaSeries_def, zpow_one, hu₆_coe]
  have hnorm0 : Algebra.norm ℤ_[5] (Ideal.Quotient.mk J (twistedOmegaSeries 5 0 (6 : ℤ_[5]))) =
      ((55 : ℕ) : ℤ_[5]) := by
    set r : ℤ_[5] := -5 * ((u₆⁻¹ : ℤ_[5]ˣ) : ℤ_[5])
    have h6inv : (6 : ℤ_[5]) * ((u₆⁻¹ : ℤ_[5]ˣ) : ℤ_[5]) = 1 := by
      rw [← hu₆_coe, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h6r : (6 : ℤ_[5]) * r = -5 := by
      dsimp only [r]
      linear_combination -5 * h6inv
    have hCr : Polynomial.C (6 : ℤ_[5]) * Polynomial.C r = -Polynomial.C (5 : ℤ_[5]) := by
      rw [← Polynomial.C_mul, h6r, map_neg]
    have h61 : Polynomial.C (6 : ℤ_[5]) - 1 = Polynomial.C (5 : ℤ_[5]) := by
      rw [← map_one Polynomial.C, ← map_sub]
      exact congrArg Polynomial.C (by norm_num : (6 : ℤ_[5]) - 1 = 5)
    have hθ0 : twistedOmegaPoly 5 0 (6 : ℤ_[5]) =
        Polynomial.C (6 : ℤ_[5]) * (Polynomial.X - Polynomial.C r) := by
      rw [twistedOmegaPoly_zero_level, Polynomial.smul_eq_C_mul, mul_sub, hCr, sub_neg_eq_add,
        mul_add, mul_one, ← h61]
      ring
    have hdeg_lin :
        (Polynomial.C (6 : ℤ_[5]) * (Polynomial.X - Polynomial.C r)).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
    rw [twistedOmegaSeries_def, H.norm_mk_coe_eq_resultant, hθ0,
      ← hmonic.resultant_of_le hdeg_lin, hdeg, Polynomial.resultant_C_mul_right,
      Polynomial.resultant_X_sub_C_right _ _ _ hdeg.le, Nat.cast_ofNat]
    change (6 : ℤ_[5]) ^ 2 * ((-1) ^ 2 *
      (Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5]) * Polynomial.X +
        Polynomial.C (5 : ℤ_[5])).eval r) = 55
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    linear_combination ((6 : ℤ_[5]) * r + 25) * h6r
  let x : M₅ := Ideal.Quotient.mk J PowerSeries.X
  have hx_rel : x ^ 2 + 5 * x + 5 = 0 := by
    have hP0 : Ideal.Quotient.mk J (P : ℤ_[5]⟦X⟧) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    have hexp : (P : ℤ_[5]⟦X⟧) = PowerSeries.X ^ 2 + 5 * PowerSeries.X + 5 := by
      change ((Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5]) * Polynomial.X +
        Polynomial.C (5 : ℤ_[5]) : ℤ_[5][X]) : ℤ_[5]⟦X⟧) = _
      push_cast
      rfl
    rw [hexp] at hP0
    simpa only [x, map_add, map_pow, map_mul, map_ofNat] using hP0
  have hunit_5_mul : ∀ q : M₅, IsUnit (1 + 5 * q) := fun q ↦ by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hu : IsUnit ((1 : ℤ_[5]⟦X⟧) + 5 * s) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, map_mul, map_ofNat,
        ← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h5s : (5 : ℤ_[5]) * PowerSeries.constantCoeff s ∈ maximalIdeal ℤ_[5] :=
        (maximalIdeal ℤ_[5]).mul_mem_right _ h5_mem
      have h1 : (1 : ℤ_[5]) ∈ maximalIdeal ℤ_[5] := by
        have hsub := (maximalIdeal ℤ_[5]).sub_mem hmem h5s
        simpa only [add_sub_cancel_right] using hsub
      exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h1
    simpa only [map_add, map_one, map_mul, map_ofNat] using hu.map (Ideal.Quotient.mk J)
  set y₀ : M₅ := 6 * (1 + x)
  have hphi_zero : ∃ u₀ : M₅ˣ, 1 + y₀ + y₀ ^ 2 + y₀ ^ 3 + y₀ ^ 4 = (5 : M₅) * u₀ := by
    have hcalc : (1 : M₅) + y₀ + y₀ ^ 2 + y₀ ^ 3 + y₀ ^ 4 =
        (5 : M₅) * (1 + 5 * (-1414) + (-5118) * x) := by
      dsimp only [y₀]
      linear_combination (1296 * x ^ 2 - 1080 * x + 7380) * hx_rel
    have huS : IsUnit ((1 : ℤ_[5]⟦X⟧) + 5 * (-1414) + (-5118) * PowerSeries.X) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_add, map_one, map_mul, map_ofNat,
        map_neg, map_ofNat, map_mul, map_neg, map_ofNat, PowerSeries.constantCoeff_X, mul_zero,
        add_zero, ← IsLocalRing.notMem_maximalIdeal]
      intro hmem
      have h5_neg : (5 : ℤ_[5]) * (-1414) ∈ maximalIdeal ℤ_[5] :=
        (maximalIdeal ℤ_[5]).mul_mem_right _ h5_mem
      have h1 : (1 : ℤ_[5]) ∈ maximalIdeal ℤ_[5] := by
        have hsub := (maximalIdeal ℤ_[5]).sub_mem hmem h5_neg
        simpa only [add_sub_cancel_right] using hsub
      exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h1
    have huM : IsUnit ((1 : M₅) + 5 * (-1414) + (-5118) * x) := by
      simpa only [x, map_add, map_one, map_mul, map_ofNat, map_neg] using
        huS.map (Ideal.Quotient.mk J)
    exact ⟨huM.unit, by rw [hcalc, IsUnit.unit_spec]⟩
  have hy₀_five : ∃ w₀ : M₅, y₀ ^ 5 - 1 = 5 * w₀ := by
    obtain ⟨u₀, hu₀⟩ := hphi_zero
    refine ⟨(u₀ : M₅) * (y₀ - 1), ?_⟩
    have hgeom : y₀ ^ 5 - 1 = (1 + y₀ + y₀ ^ 2 + y₀ ^ 3 + y₀ ^ 4) * (y₀ - 1) := by ring
    rw [hgeom, hu₀, mul_assoc]
  have hstep_factor : ∀ k : ℕ, ∃ uk : M₅ˣ,
      Ideal.Quotient.mk J
        (((Polynomial.cyclotomic (5 ^ (k + 1)) ℤ_[5]).comp
          (Polynomial.C (6 : ℤ_[5]) * (1 + Polynomial.X)) : ℤ_[5][X]) : ℤ_[5]⟦X⟧) =
        (5 : M₅) * uk := by
    intro k
    have hmk_cyc : Ideal.Quotient.mk J
        (((Polynomial.cyclotomic (5 ^ (k + 1)) ℤ_[5]).comp
          (Polynomial.C (6 : ℤ_[5]) * (1 + Polynomial.X)) : ℤ_[5][X]) : ℤ_[5]⟦X⟧) =
        1 + y₀ ^ (5 ^ k) + (y₀ ^ (5 ^ k)) ^ 2 + (y₀ ^ (5 ^ k)) ^ 3 +
          (y₀ ^ (5 ^ k)) ^ 4 := by
      have haev := PowerSeries.algHom_coe_eq_aeval (Ideal.Quotient.mkₐ ℤ_[5] J)
        ((Polynomial.cyclotomic (5 ^ (k + 1)) ℤ_[5]).comp
          (Polynomial.C (6 : ℤ_[5]) * (1 + Polynomial.X)))
      rw [Ideal.Quotient.mkₐ_eq_mk] at haev
      rw [haev, Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, map_add, map_one,
        Polynomial.aeval_X]
      change Polynomial.aeval y₀ (Polynomial.cyclotomic (5 ^ (k + 1)) ℤ_[5]) = _
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp5.out]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
        map_add, map_one, map_pow, Polynomial.aeval_X]
    rw [hmk_cyc]
    cases k with
    | zero =>
      rw [pow_zero, pow_one]
      exact hphi_zero
    | succ k =>
      obtain ⟨w, hw⟩ := exists_pow_five_sub_one_mul_five y₀ hy₀_five (k + 1)
        (Nat.succ_le_succ (Nat.zero_le k))
      have hz : y₀ ^ (5 ^ (k + 1)) = 1 + 5 * w := eq_add_of_sub_eq' hw
      set qk : M₅ := 2 * w + 10 * w ^ 2 + 25 * w ^ 3 + 25 * w ^ 4
      have hpoly : (1 : M₅) + (1 + 5 * w) + (1 + 5 * w) ^ 2 + (1 + 5 * w) ^ 3 +
          (1 + 5 * w) ^ 4 = (5 : M₅) * (1 + 5 * qk) := by
        dsimp only [qk]
        ring
      rw [hz, hpoly]
      exact ⟨(hunit_5_mul qk).unit, by rw [IsUnit.unit_spec]⟩
  have h5_ne : (5 : ℤ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide : (5 : ℕ) ≠ 0)
  have h55_ne : ((55 : ℕ) : ℤ_[5]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  have hv55 : (((55 : ℕ) : ℤ_[5])).valuation = 1 := by
    rw [PadicInt.valuation_natCast]
    change padicValNat 5 (5 * 11) = 1
    rw [Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by decide),
      Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  have hassoc_n : ∀ n : ℕ,
      Associated
        (Algebra.norm ℤ_[5]
          (Ideal.Quotient.mk J (twistedOmegaSeries 5 n ((6 : ℤ_[5]) ^ (5 ^ n)))))
        (((55 : ℕ) : ℤ_[5]) * (5 : ℤ_[5]) ^ (2 * n)) := by
    intro n
    induction n with
    | zero =>
      rw [mul_zero, pow_zero, pow_zero, pow_one, mul_one, hnorm0]
    | succ n ih =>
      have hstep_om : twistedOmegaSeries 5 (n + 1) ((6 : ℤ_[5]) ^ (5 ^ (n + 1))) =
          twistedNuSeries 5 n (n + 1) (6 : ℤ_[5]) *
            twistedOmegaSeries 5 n ((6 : ℤ_[5]) ^ (5 ^ n)) :=
        (twistedNuSeries_mul_twistedOmegaSeries 5 (Nat.le_succ n) (6 : ℤ_[5])).symm
      have hnu_one : twistedNuSeries 5 n (n + 1) (6 : ℤ_[5]) =
          (((Polynomial.cyclotomic (5 ^ (n + 1)) ℤ_[5]).comp
            (Polynomial.C (6 : ℤ_[5]) * (1 + Polynomial.X)) : ℤ_[5][X]) : ℤ_[5]⟦X⟧) := by
        rw [twistedNuSeries_succ_right 5 le_rfl, twistedNuSeries_self, one_mul]
      obtain ⟨un, hun⟩ := hstep_factor n
      have hnorm_nu : Associated
          (Algebra.norm ℤ_[5] (Ideal.Quotient.mk J (twistedNuSeries 5 n (n + 1) (6 : ℤ_[5]))))
          ((5 : ℤ_[5]) ^ 2) := by
        rw [hnu_one, hun, map_mul, show (5 : M₅) = algebraMap ℤ_[5] M₅ 5 from (map_ofNat _ 5).symm,
          Algebra.norm_algebraMap, hfinrank]
        exact associated_mul_unit_left _ _ (un.isUnit.map _)
      have hrhs_eq : (5 : ℤ_[5]) ^ 2 * (((55 : ℕ) : ℤ_[5]) * (5 : ℤ_[5]) ^ (2 * n)) =
          ((55 : ℕ) : ℤ_[5]) * (5 : ℤ_[5]) ^ (2 * (n + 1)) := by ring
      rw [hstep_om, map_mul, map_mul, ← hrhs_eq]
      exact hnorm_nu.mul_mul ih
  have hall_M₅ : ∀ n : ℕ,
      tateOmegaTorsion 5 u₆ 1 M₅ n = ⊥ ∧
      Finite (QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅) ∧
      Nat.card (QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅) = 5 ^ (2 * n + 1) := by
    intro n
    rw [tateOmegaTorsion_def, htate_eq n]
    have hrhs_ne : (((55 : ℕ) : ℤ_[5]) * (5 : ℤ_[5]) ^ (2 * n)) ≠ 0 :=
      mul_ne_zero h55_ne (pow_ne_zero _ h5_ne)
    have hδ_ne : Algebra.norm ℤ_[5]
        (Ideal.Quotient.mk J (twistedOmegaSeries 5 n ((6 : ℤ_[5]) ^ (5 ^ n)))) ≠ 0 :=
      (hassoc_n n).ne_zero_iff.mpr hrhs_ne
    obtain ⟨u_assoc, hu_assoc⟩ := hassoc_n n
    have hval_δ : (Algebra.norm ℤ_[5]
        (Ideal.Quotient.mk J (twistedOmegaSeries 5 n ((6 : ℤ_[5]) ^ (5 ^ n))))).valuation =
        2 * n + 1 := by
      have hpow_ne : ((5 : ℤ_[5]) ^ (2 * n)) ≠ 0 := pow_ne_zero _ h5_ne
      have hv_rhs : (((55 : ℕ) : ℤ_[5]) * (5 : ℤ_[5]) ^ (2 * n)).valuation = 2 * n + 1 := by
        have hcast_pow : ((5 : ℤ_[5]) ^ (2 * n)) = ((5 ^ (2 * n) : ℕ) : ℤ_[5]) :=
          (Nat.cast_pow 5 (2 * n)).symm
        rw [PadicInt.valuation_mul h55_ne hpow_ne, hv55, hcast_pow, PadicInt.valuation_natCast]
        have hvp : padicValNat 5 (5 ^ (2 * n)) = 2 * n := by
          rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]
        rw [hvp, add_comm]
      have hv_unit : ((u_assoc : ℤ_[5]ˣ) : ℤ_[5]).valuation = 0 := by
        have hmul1 : ((u_assoc : ℤ_[5]ˣ) : ℤ_[5]) * ((u_assoc⁻¹ : ℤ_[5]ˣ) : ℤ_[5]) = 1 :=
          Units.mul_inv u_assoc
        have hadd := congrArg PadicInt.valuation hmul1
        rw [PadicInt.valuation_mul u_assoc.ne_zero u_assoc⁻¹.ne_zero,
          PadicInt.valuation_one] at hadd
        omega
      have heq_val := congrArg PadicInt.valuation hu_assoc
      rw [PadicInt.valuation_mul hδ_ne u_assoc.ne_zero, hv_unit, add_zero, hv_rhs] at heq_val
      exact heq_val
    refine ⟨(H.torsionBy_eq_bot_iff _).mpr hδ_ne, (H.finite_quotSMulTop_iff _).mpr hδ_ne, ?_⟩
    rw [H.natCard_quotSMulTop hδ_ne, PadicInt.natCard_quotient_span hδ_ne, hval_δ]
  have havoid_M₅ : AvoidsTwistedSupport 5 u₆ 1 M₅ :=
    (finite_quotSMulTop_tateOmega_iff_avoidsTwistedSupport 5
      (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal hu₆_mem)
      1 M₅).1.mp (fun n ↦ (hall_M₅ n).2.1)
  obtain ⟨hfin_tors_M₅, _, _⟩ := finite_tateOmegaTorsion_of_avoidsTwistedSupport havoid_M₅
  refine ⟨Iwasawa.instIsZpExtensionRatCyclotomic 5,
    invariants_tateLine_rat_padicInt_eq_bot 5 (by decide : (1 : ℤ) ≠ 0),
    hno_fin, havoid_M₅, fun n ↦ ⟨(hall_M₅ n).1, (hall_M₅ n).2.2, ?_⟩⟩
  let idQ : QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅ →ₗ[ℤ_[5]⟦X⟧]
      QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅ := LinearMap.id
  let α₀ : tateOmegaTorsion 5 u₆ 1 PUnit.{1} n →ₗ[ℤ_[5]⟦X⟧]
      QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅ := 0
  let g₀ : QuotSMulTop (tateOmegaSeries 5 u₆ 1 n) M₅ →ₗ[ℤ_[5]⟦X⟧]
      tateOmegaTorsion 5 u₆ 1 M₅ n := 0
  have hαf : Exact α₀ idQ := fun q ↦
    ⟨fun hq ↦ ⟨0, hq.symm⟩, fun ⟨_, hk⟩ ↦ hk.symm.trans (LinearMap.zero_apply _)⟩
  have hfg : Exact idQ g₀ := fun q ↦ ⟨fun _ ↦ ⟨q, rfl⟩, fun _ ↦ rfl⟩
  exact ⟨twistedDescentEquivOfNoFiniteSubmodules
    (H := fun m ↦ QuotSMulTop (tateOmegaSeries 5 u₆ 1 m) M₅)
    n (hfin_tors_M₅ n) hno_fin hαf hfg⟩

end PadicFiveExactRealization

section UntwistedSupportWitnesses

/-- **Concrete `0`-axiom witness (`p = 3`) for `AvoidsCyclotomicSupport`:** over
$\mathbb{Z}_3\llbracket X \rrbracket$, the horizontal quotient $\Lambda_3 / (X - 3)$ avoids
untwisted cyclotomic height-one support and has finite $\omega_{3, n}$-torsion at all levels. -/
theorem padicThree_linear_avoidsCyclotomicSupport_witness :
    have _hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
    let Y₃ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {((Polynomial.X - Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) :
      ℤ_[3]⟦X⟧)}
    AvoidsCyclotomicSupport 3 ℤ_[3] Y₃ ∧ ∀ n : ℕ, Finite (omegaTorsion 3 ℤ_[3] Y₃ n) := by
  intro _hp3 Y₃
  obtain ⟨_, _, _, _, hgrowth⟩ := Iwasawa.padicInt_horizontal_growth_witness 3 ⟨1, rfl⟩
  have havoid : AvoidsCyclotomicSupport 3 ℤ_[3] Y₃ :=
    (finite_quotSMulTop_omegaSeries_iff_avoidsSupport 3 (O := ℤ_[3]) Y₃).mp fun n ↦ (hgrowth n).1
  exact ⟨havoid, (finite_omegaTorsion_of_avoidsCyclotomicSupport havoid).1⟩

/-- **Concrete `0`-axiom witness (`p = 5`) for `AvoidsCyclotomicSupport`:** over
$\mathbb{Z}_5\llbracket X \rrbracket$, the degree-$2$ Eisenstein quotient
$\Lambda_5 / (X^2 + 5X + 5)$ avoids untwisted cyclotomic height-one support with trivial
$\omega_{5, n}$-torsion at every level $n \in \mathbb{N}$. -/
theorem padicFive_eisenstein_avoidsCyclotomicSupport_witness :
    have _hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
    let P₅ : ℤ_[5][X] := Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5]) * Polynomial.X +
      Polynomial.C (5 : ℤ_[5])
    let M₅ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {(P₅ : ℤ_[5]⟦X⟧)}
    AvoidsCyclotomicSupport 5 ℤ_[5] M₅ ∧ ∀ n : ℕ, omegaTorsion 5 ℤ_[5] M₅ n = ⊥ := by
  intro _hp5 P₅ M₅
  obtain ⟨_, _, _, _, htors_fin⟩ := eisenstein_degree_two_zero_torsion_witness
  exact ⟨(finite_quotSMulTop_omegaSeries_iff_avoidsSupport 5 (O := ℤ_[5]) M₅).mp
    (fun n ↦ (htors_fin n).2), fun n ↦ (htors_fin n).1⟩

end UntwistedSupportWitnesses

section SharpnessCounterexample

/-- **Sharpness Counterexample: Central untwisted cyclotomic divisor $\omega_{3, 1}(X)$.**
At $i = 0$ ($u = 4 \in \mathbb{Z}_3^\times$), $N_3 = \mathbb{Z}_3\llbracket X \rrbracket /
(\omega_{3, 1}(X))$ is finitely generated and torsion over $\Lambda_3$, violates
`AvoidsTwistedSupport`, and has both $N_3[\theta_{3, n, 4, 0}]$ and
$N_3 / \theta_{3, n, 4, 0} N_3$ infinite for every $n \ge 1$. -/
theorem central_cyclotomic_infinite_descent_counterexample :
    let N₃ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {Iwasawa.omegaSeries 3 ℤ_[3] 1}
    Module.Finite ℤ_[3]⟦X⟧ N₃ ∧
      Module.IsTorsion ℤ_[3]⟦X⟧ N₃ ∧
      ¬ AvoidsTwistedSupport 3 unitFourPadicThree 0 N₃ ∧
      ∀ n ≥ 1,
        Infinite (tateOmegaTorsion 3 unitFourPadicThree 0 N₃ n) ∧
        Infinite (QuotSMulTop (tateOmegaSeries 3 unitFourPadicThree 0 n) N₃) := by
  intro N₃
  obtain ⟨hfg, htors, hnot_av, hinf_tors⟩ :=
    cyclotomic_quotient_infinite_omegaTorsion_counterexample
  have hnot_tw : ¬ AvoidsTwistedSupport 3 unitFourPadicThree 0 N₃ := by
    rwa [avoidsTwistedSupport_zero_twist]
  refine ⟨hfg, htors, hnot_tw, fun n hn ↦ ?_⟩
  rw [tateOmegaTorsion_zero_twist, tateOmegaSeries_zero_twist]
  obtain ⟨htop_n, hinf_n, _⟩ := hinf_tors n hn
  have hsmul_bot : (Iwasawa.omegaSeries 3 ℤ_[3] n • (⊤ : Submodule ℤ_[3]⟦X⟧ N₃)) = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨y, _, rfl⟩
    rw [Submodule.mem_bot]
    exact mem_omegaTorsion_iff.mp (htop_n ▸ Submodule.mem_top)
  have hinf_N₃ : Infinite N₃ :=
    Submodule.topEquiv.toEquiv.infinite_iff.mp (htop_n ▸ hinf_n)
  have hinf_quot : Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) N₃) :=
    (Submodule.quotEquivOfEqBot _ hsmul_bot).toEquiv.infinite_iff.mpr hinf_N₃
  exact ⟨hinf_n, hinf_quot⟩

end SharpnessCounterexample

end RealizationsAndSharpness

end EtaleCohomology.CoinvariantDescent
