module

public import Mathlib.Algebra.Module.Injective
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Henselian.Teichmuller
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.Algebra.Module.PID
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.Algebra.Module.Injective.PrincipalIdealRing
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.Finiteness.Cardinality
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Iwasawa Algebra Bridges, Pontryagin Duality, and $p$-Adic Arithmetic Foundations

Under standard Lean axioms, algebraic and $p$-adic analytic bridges for Iwasawa-theoretic
modularity lifting
(Herbrand–Ribet and rank-zero Birch and Swinnerton-Dyer deductions from Iwasawa main conjectures).

## Main declarations

1. **Characteristic-ideal criteria over $\mathcal{O}\llbracket X \rrbracket$**:
   `Iwasawa.nontrivial_iff_mem_maximalIdeal_of_charIdeal_eq_span` and
   `Iwasawa.finite_quotSMulTop_X_of_charIdeal_eq_span`.
2. **$p$-adic Prüfer group, Pontryagin duality, and Kummer rank-zero criterion**:
   `Iwasawa.PadicPruefer`, `Iwasawa.infinite_padicPruefer`, `Iwasawa.injective_padicPruefer`,
   `Iwasawa.finite_of_finite_hom_padicPruefer`, `Iwasawa.finite_ker_of_finite_coker_dual`,
   `Iwasawa.finite_ker_smul_of_finite_quot_dual`,
   `Iwasawa.finite_ker_smul_of_finite_quotSMulTop_dual`,
   `Iwasawa.finite_of_finite_tensor_padicPruefer`,
   `Iwasawa.finrank_eq_zero_of_finite_tensor_padicPruefer`.
3. **Teichmüller Dirichlet character**: `Iwasawa.teichmullerChar`,
   `Iwasawa.toZMod_teichmullerChar`, `Iwasawa.teichmullerChar_neg_one`,
   `Iwasawa.even_teichmullerChar_pow`, `Iwasawa.teichmullerChar_pow_sub_one`,
   `Iwasawa.teichmullerChar_pow_ne_one_of_not_dvd`, `Iwasawa.orderOf_teichmullerChar`.
4. **Bernoulli $p$-integrality and divisibility**:
   `Iwasawa.not_dvd_den_bernoulli_of_even_of_not_dvd`, `Iwasawa.dvd_num_iff_padicNorm_lt_one`,
   `Iwasawa.dvd_bernoulli_num_iff_padicNorm_lt_one`, `Iwasawa.dvd_num_div_nat_iff_dvd_num`.
5. **$p$-adic power series evaluation, congruence, and identity principle**:
   `Iwasawa.evalPadicPowerSeries`, `Iwasawa.toZMod_evalPadicPowerSeries_of_norm_lt_one`,
   `Iwasawa.dvd_evalPadicPowerSeries_iff_mem_maximalIdeal`,
   `Iwasawa.evalPadicPowerSeries_eq_zero_of_tendsto_zero`.
6. **Isotypic projector and ordinary Hecke quadratic unit root**:
   `Iwasawa.isotypicProjector`, `Iwasawa.isotypicProjector_comp_self`,
   `Iwasawa.mem_range_isotypicProjector_iff`, `Iwasawa.existsUnique_hecke_unit_root`,
   `Iwasawa.one_sub_inv_ne_zero_of_hecke_quad_of_hasse`.
-/

public section

open IsLocalRing PowerSeries
open scoped Pointwise PowerSeries TensorProduct

namespace Iwasawa

/-! ### 1. Characteristic-Ideal Nontriviality and Coinvariant Finiteness -/

section CharacteristicIdeal

variable {O M : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Finite (ResidueField O)] [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]

/-- **Maximal-ideal nontriviality criterion.** For a finitely generated torsion module $M$ over
$\Lambda = \mathcal{O}\llbracket X \rrbracket$ ($\mathcal{O}$ a DVR with finite residue field)
with $\mathrm{char}_\Lambda(M) = (f)$ and no nontrivial finite submodules,
$M$ is nontrivial iff $f \in \mathfrak{m}_\Lambda$. -/
theorem nontrivial_iff_mem_maximalIdeal_of_charIdeal_eq_span
    (hM : Module.IsTorsion O⟦X⟧ M)
    (hNoFin : ∀ S : Submodule O⟦X⟧ M, Finite S → S = ⊥)
    {f : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f}) :
    Nontrivial M ↔ f ∈ maximalIdeal O⟦X⟧ := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  refine ⟨fun hnt ↦ ?_, fun hf ↦ ?_⟩
  · by_contra hnot
    have htop : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = ⊤ :=
      hchar.trans (Ideal.span_singleton_eq_top.mpr (notMem_maximalIdeal.mp hnot))
    have : Finite M :=
      (TauCeti.Iwasawa.isPseudoNull_iff_finite hdim).mp
        ((TauCeti.Iwasawa.charIdeal_eq_top_iff hM).mp htop)
    have htop_bot : (⊤ : Submodule O⟦X⟧ M) = ⊥ := hNoFin ⊤ inferInstance
    obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact hx ((Submodule.mem_bot O⟦X⟧).mp (htop_bot ▸ Submodule.mem_top))
  · by_contra hnot
    have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hnot
    have htop : Ideal.span {f} = ⊤ := hchar.symm.trans TauCeti.Iwasawa.charIdeal_of_subsingleton
    exact (mem_maximalIdeal f).mp hf (Ideal.span_singleton_eq_top.mp htop)

/-- An elementary quotient `O⟦X⟧ ⧸ (𝔭 ^ n)` has finite `X`-coinvariants whenever `𝔭` is a
height-one prime not containing `X`. -/
private lemma finite_quotSMulTop_X_quotient_pow {𝔭 : Ideal O⟦X⟧} [𝔭.IsPrime]
    (hht : 𝔭.height = 1) (hX : (X : O⟦X⟧) ∉ 𝔭) (n : ℕ) :
    Finite (QuotSMulTop (X : O⟦X⟧) (O⟦X⟧ ⧸ 𝔭 ^ n)) := by
  let I : Ideal O⟦X⟧ := 𝔭 ^ n ⊔ Ideal.span {(X : O⟦X⟧)}
  have hpn : TauCeti.Iwasawa.IsPseudoNull O⟦X⟧ (O⟦X⟧ ⧸ I) := by
    rw [TauCeti.Iwasawa.isPseudoNull_quotient_iff]
    intro 𝔮 hI𝔮
    have h𝔭𝔮 : 𝔭 ≤ 𝔮.asIdeal := 𝔮.isPrime.le_of_pow_le (le_sup_left.trans hI𝔮)
    have hX𝔮 : (X : O⟦X⟧) ∈ 𝔮.asIdeal :=
      (le_sup_right.trans hI𝔮) (Ideal.mem_span_singleton_self _)
    simpa only [hht] using
      Ideal.height_strict_mono_of_isPrime (lt_of_le_of_ne h𝔭𝔮 fun heq ↦ hX (heq ▸ hX𝔮))
  have : Finite (O⟦X⟧ ⧸ I) :=
    (TauCeti.Iwasawa.isPseudoNull_iff_finite
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing).mp hpn
  let q : O⟦X⟧ →ₗ[O⟦X⟧] QuotSMulTop (X : O⟦X⟧) (O⟦X⟧ ⧸ 𝔭 ^ n) :=
    ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (O⟦X⟧ ⧸ 𝔭 ^ n))).mkQ.comp (𝔭 ^ n).mkQ
  have hle : I ≤ LinearMap.ker q := sup_le
    (fun a ha ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr ha, Submodule.Quotient.mk_zero])
    ((Ideal.span_singleton_le_iff_mem _).mpr <| by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨(𝔭 ^ n).mkQ 1, Submodule.mem_top, by
        change (X : O⟦X⟧) • (𝔭 ^ n).mkQ 1 = (𝔭 ^ n).mkQ X
        rw [← map_smul, smul_eq_mul, mul_one]⟩)
  refine Finite.of_surjective (Submodule.liftQ I q hle) fun y ↦ ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ z
  exact ⟨Submodule.Quotient.mk a, rfl⟩

/-- **Coinvariant finiteness when $f(0) \neq 0$.** For a finitely generated torsion module $M$ over
$\Lambda = \mathcal{O}\llbracket X \rrbracket$ ($\mathcal{O}$ a DVR with finite residue field)
with $\mathrm{char}_\Lambda(M) = (f)$ and $f(0) \neq 0$, the $X$-coinvariants $M / X M$ are
finite. -/
theorem finite_quotSMulTop_X_of_charIdeal_eq_span
    (hM : Module.IsTorsion O⟦X⟧ M)
    {f : O⟦X⟧} (hchar : TauCeti.Iwasawa.charIdeal O⟦X⟧ M = Ideal.span {f})
    (hf0 : f.constantCoeff ≠ 0) :
    Finite (M ⧸ (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ M)) := by
  classical
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  have : UniqueFactorizationMonoid O⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := O⟦X⟧) hdim.le
  obtain ⟨ι, _, 𝔭, n, h𝔭n, φ, hφ⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_pi_quotient_pow (A := O⟦X⟧) hM
  let E := ∀ i : ι, O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i
  change Finite (QuotSMulTop (X : O⟦X⟧) M)
  rw [hφ.finite_quotSMulTop_iff hdim (X : O⟦X⟧)]
  have hE_tors : Module.IsTorsion O⟦X⟧ E := by
    have hfac : ∀ i : ι, ∃ a : O⟦X⟧, a ≠ 0 ∧ a ∈ (𝔭 i).asIdeal ^ n i := fun i ↦ by
      have hne : (𝔭 i).asIdeal ≠ ⊥ := fun hbot ↦ by have := (h𝔭n i).1; simp [hbot] at this
      obtain ⟨a, ha_mem, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨a ^ n i, pow_ne_zero _ ha0, Ideal.pow_mem_pow ha_mem _⟩
    choose a ha0 ha_mem using hfac
    intro e
    refine ⟨⟨∏ i, a i, mem_nonZeroDivisors_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha0 i)⟩, funext fun i ↦ ?_⟩
    change (∏ j, a j) • e i = 0
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (e i)
    rw [← hr, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero, smul_eq_mul, smul_eq_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (ha_mem i))
  have hX_notMem : ∀ i : ι, (X : O⟦X⟧) ∉ (𝔭 i).asIdeal := fun i hXi ↦ by
    have hsupp_i : 𝔭 i ∈ Module.support O⟦X⟧ (O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) := by
      rw [Module.mem_support_iff_of_finite, Ideal.annihilator_quotient]
      exact Ideal.pow_le_self (h𝔭n i).2
    have hdiv_mem : 𝔭 i ∈ (TauCeti.Iwasawa.charDivisor O⟦X⟧ E).support :=
      (TauCeti.Iwasawa.mem_support_charDivisor hE_tors).mpr
        ⟨Module.support_subset_of_surjective (LinearMap.proj i) (LinearMap.proj_surjective i)
          hsupp_i, (h𝔭n i).1⟩
    have hchar_le : TauCeti.Iwasawa.charIdeal O⟦X⟧ E ≤ (𝔭 i).asIdeal := by
      rw [TauCeti.Iwasawa.charIdeal_def, Finsupp.prod, ← Finset.prod_erase_mul _ _ hdiv_mem]
      exact Ideal.mul_le_right.trans (Ideal.pow_le_self (Finsupp.mem_support_iff.mp hdiv_mem))
    have hf_mem : f ∈ (𝔭 i).asIdeal :=
      (hchar ▸ hφ.charIdeal_eq ▸ hchar_le) (Ideal.mem_span_singleton_self f)
    have hkerX : RingHom.ker (constantCoeff (R := O)) = Ideal.span {(X : O⟦X⟧)} :=
      PowerSeries.ker_constantCoeff
    have : (Ideal.span {(X : O⟦X⟧)}).IsPrime := hkerX ▸ RingHom.ker_isPrime _
    have heqX : Ideal.span {(X : O⟦X⟧)} = (𝔭 i).asIdeal := by
      by_contra hne
      have hpos : (⊥ : Ideal O⟦X⟧).height < (Ideal.span {(X : O⟦X⟧)}).height :=
        Ideal.height_strict_mono_of_isPrime (bot_lt_iff_ne_bot.mpr fun h0 ↦
          X_ne_zero (Ideal.mem_bot.mp (h0 ▸ Ideal.mem_span_singleton_self _)))
      rw [Ideal.height_bot] at hpos
      have hlt := Ideal.height_strict_mono_of_isPrime
        (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).mpr hXi) hne)
      rw [(h𝔭n i).1] at hlt
      exact (Order.one_le_iff_pos.mpr hpos).not_gt hlt
    exact hf0 (by rwa [← heqX, ← hkerX, RingHom.mem_ker] at hf_mem)
  have : ∀ i : ι, Finite (QuotSMulTop (X : O⟦X⟧) (O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i)) :=
    fun i ↦ finite_quotSMulTop_X_quotient_pow (h𝔭n i).1 (hX_notMem i) (n i)
  let ψ : E →ₗ[O⟦X⟧] ∀ i : ι, QuotSMulTop (X : O⟦X⟧) (O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i) :=
    LinearMap.pi fun i ↦
      ((X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ (O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i))).mkQ.comp (LinearMap.proj i)
  have hker_le : (X : O⟦X⟧) • (⊤ : Submodule O⟦X⟧ E) ≤ LinearMap.ker ψ := by
    rintro _ ⟨e, -, rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun i ↦ ?_)
    simp only [ψ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨e i, Submodule.mem_top, rfl⟩
  refine Finite.of_injective (Submodule.liftQ _ ψ hker_le) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot]
  intro e he
  have hcoord : ∀ i : ι, ∃ y : O⟦X⟧ ⧸ (𝔭 i).asIdeal ^ n i, (X : O⟦X⟧) • y = e i := fun i ↦ by
    have hi := congrFun (LinearMap.mem_ker.mp he) i
    simp only [ψ, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Pi.zero_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hi
    obtain ⟨y, -, hy⟩ := hi; exact ⟨y, hy⟩
  choose y hy using hcoord
  exact ⟨y, Submodule.mem_top, funext hy⟩

end CharacteristicIdeal

/-! ### 2. $p$-Adic Prüfer Group, Pontryagin Duality, and Kummer Rank-Zero Criterion -/

section PadicPrueferAndDuality

/-- The discrete $p$-divisible Prüfer quotient $\mathbb{Q}_p / \mathbb{Z}_p$ as a
$\mathbb{Z}_p$-module. -/
abbrev PadicPruefer (p : ℕ) [Fact p.Prime] : Type :=
  ℚ_[p] ⧸ LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])

/-- The coset $p^{-k} \bmod \mathbb{Z}_p$ in $\mathbb{Q}_p / \mathbb{Z}_p$ is nonzero for every
$k \ge 1$. -/
theorem padicPruefer_mk_inv_pow_ne_zero (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    (Submodule.Quotient.mk (((p : ℚ_[p]) ^ k)⁻¹) : PadicPruefer p) ≠ 0 := by
  intro h0
  rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨z, hz⟩
  have hnorm : ‖(Algebra.linearMap ℤ_[p] ℚ_[p] z : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one z
  rw [hz, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv] at hnorm
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hge : (p : ℝ) ^ 1 ≤ (p : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk
  linarith [pow_one (p : ℝ)]

/-- The $p$-adic Prüfer group $\mathbb{Q}_p / \mathbb{Z}_p$ is infinite. -/
theorem infinite_padicPruefer (p : ℕ) [hp : Fact p.Prime] : Infinite (PadicPruefer p) := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (Submodule.Quotient.mk (((p : ℚ_[p]) ^ n)⁻¹) : PadicPruefer p))
    fun m n hmn ↦ ?_
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this n m hmn.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  rcases (Submodule.Quotient.eq _).mp hmn with ⟨z, hz⟩
  have hnorm_le : ‖(Algebra.linearMap ℤ_[p] ℚ_[p] z : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one z
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp_pow (k : ℕ) : ‖((p : ℚ_[p]) ^ k)⁻¹‖ = (p : ℝ) ^ k := by
    rw [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  have heq : ((p : ℚ_[p]) ^ n)⁻¹ =
      ((p : ℚ_[p]) ^ m)⁻¹ + -(Algebra.linearMap ℤ_[p] ℚ_[p] z : ℚ_[p]) := by linear_combination hz
  have hle := Padic.nonarchimedean (((p : ℚ_[p]) ^ m)⁻¹)
    (-(Algebra.linearMap ℤ_[p] ℚ_[p] z : ℚ_[p]))
  rw [← heq, norm_neg, hp_pow, hp_pow] at hle
  have hlt_norm : (p : ℝ) ^ m < (p : ℝ) ^ n := pow_lt_pow_right₀ (by linarith) hlt
  have hge : (p : ℝ) ^ 1 ≤ (p : ℝ) ^ n := pow_le_pow_right₀ (by linarith) (by omega)
  rcases le_max_iff.mp hle with h | h <;> linarith [pow_one (p : ℝ)]

/-- The $p$-adic Prüfer group $\mathbb{Q}_p / \mathbb{Z}_p$ is an injective
$\mathbb{Z}_p$-module. -/
theorem injective_padicPruefer (p : ℕ) [Fact p.Prime] :
    Module.Injective ℤ_[p] (PadicPruefer p) :=
  inferInstance

/-- Every element of $\mathbb{Q}_p / \mathbb{Z}_p$ is annihilated by a power of $p$. -/
theorem exists_pow_smul_eq_zero_padicPruefer {p : ℕ} [hp : Fact p.Prime] (q : PadicPruefer p) :
    ∃ n : ℕ, p ^ n • q = 0 := by
  induction q using Submodule.Quotient.induction_on with | _ x =>
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖x‖ ≤ (p : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, hm.le.trans (by
      exact_mod_cast m.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.out.two_le m))⟩
  refine ⟨m, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  have hnorm : ‖((p : ℚ_[p]) ^ m) * x‖ ≤ 1 := by
    have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast hp.out.pos) m
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]
    exact (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hp0.le)).trans_eq (inv_mul_cancel₀ hp0.ne')
  let y : ℤ_[p] := ⟨((p : ℚ_[p]) ^ m) * x, hnorm⟩
  refine ⟨y, ?_⟩
  change (y : ℚ_[p]) = ((p ^ m : ℕ) : ℤ_[p]) • x
  simp [y, Algebra.smul_def]

/-- For every $k \in \mathbb{N}$, the $p^k$-torsion of $\mathbb{Q}_p / \mathbb{Z}_p$ is finite. -/
private lemma finite_pPow_torsion_padicPruefer (p k : ℕ) [hp : Fact p.Prime] :
    Finite {q : PadicPruefer p // p ^ k • q = 0} := by
  let _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.out.ne_zero⟩
  have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hlift : ∀ x : {q : PadicPruefer p // p ^ k • q = 0},
      ∃ z : ℤ_[p], Submodule.Quotient.mk ((z : ℚ_[p]) / (p : ℚ_[p]) ^ k) = x.1 := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨z, hz⟩ := hq
    refine ⟨z, congrArg Submodule.Quotient.mk (eq_div_of_mul_eq hpk ?_).symm⟩
    have hz' : (z : ℚ_[p]) = ((p ^ k : ℕ) : ℤ_[p]) • y := hz
    rw [hz', Algebra.smul_def, mul_comm]; simp
  choose z hz using hlift
  refine Finite.of_injective (fun x ↦ PadicInt.toZModPow k (z x)) fun x₁ x₂ heq ↦ ?_
  dsimp only at heq
  have hker : z x₁ - z x₂ ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
    rw [RingHom.mem_ker, map_sub, heq, sub_self]
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (PadicInt.ker_toZModPow (p := p) k ▸ hker)
  apply Subtype.ext
  rw [← hz x₁, ← hz x₂, Submodule.Quotient.eq]
  refine ⟨d, ?_⟩
  have hd_qp : (z x₁ : ℚ_[p]) - (z x₂ : ℚ_[p]) = (p : ℚ_[p]) ^ k * (d : ℚ_[p]) := by
    simpa [map_sub, map_mul, map_pow, map_natCast] using congrArg (algebraMap ℤ_[p] ℚ_[p]) hd
  rw [← sub_div, hd_qp, mul_div_cancel_left₀ _ hpk]; rfl

/-- Point separation for $p$-primary $\mathbb{Z}_p$-modules: every nonzero element annihilated by a
power of $p$ is detected by a $\mathbb{Z}_p$-linear character into $\mathbb{Q}_p / \mathbb{Z}_p$. -/
theorem exists_hom_padicPruefer_ne_zero {p : ℕ} [hp : Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] {x : M} (hx : x ≠ 0) (htors : ∃ n : ℕ, p ^ n • x = 0) :
    ∃ φ : M →ₗ[ℤ_[p]] PadicPruefer p, φ x ≠ 0 := by
  let I : Ideal ℤ_[p] := LinearMap.ker (LinearMap.toSpanSingleton ℤ_[p] M x)
  let a : ℤ_[p] := Submodule.IsPrincipal.generator I
  have hI : Ideal.span {a} = I := Submodule.IsPrincipal.span_singleton_generator I
  obtain ⟨n, hn⟩ := htors
  have ha0 : a ≠ 0 := fun h0 ↦ by
    have hpn : (p : ℤ_[p]) ^ n ∈ Ideal.span {a} := by
      rw [hI, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← Nat.cast_pow,
        Nat.cast_smul_eq_nsmul, hn]
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hpn
    exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero) hpn
  let k : ℕ := a.valuation
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hu : IsUnit a := by
      rw [PadicInt.unitCoeff_spec ha0, show a.valuation = 0 by omega, pow_zero, mul_one]
      exact (PadicInt.unitCoeff ha0).isUnit
    have h1 : (1 : ℤ_[p]) ∈ I :=
      (Ideal.eq_top_of_isUnit_mem I (hI ▸ Ideal.mem_span_singleton_self a) hu).symm ▸
        Submodule.mem_top
    exact hx (by simpa [I] using h1)
  let f₀ : ℤ_[p] →ₗ[ℤ_[p]] PadicPruefer p :=
    LinearMap.toSpanSingleton ℤ_[p] _ (Submodule.Quotient.mk (((p : ℚ_[p]) ^ k)⁻¹))
  have hle : I ≤ LinearMap.ker f₀ := by
    rw [← hI, Ideal.span_singleton_le_iff_mem, LinearMap.mem_ker, PadicInt.unitCoeff_spec ha0]
    simp only [f₀, LinearMap.toSpanSingleton_apply, mul_smul]
    have h0 : ((p : ℤ_[p]) ^ k) •
        (Submodule.Quotient.mk (((p : ℚ_[p]) ^ k)⁻¹) : PadicPruefer p) = 0 := by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨1, ?_⟩
      have hpk : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      rw [Algebra.linearMap_apply, map_one, Algebra.smul_def,
        show algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ k) = (p : ℚ_[p]) ^ k by simp,
        mul_inv_cancel₀ hpk]
    rw [h0, smul_zero]
  let e := LinearMap.quotKerEquivRange (LinearMap.toSpanSingleton ℤ_[p] M x)
  obtain ⟨φ, hφ⟩ := Module.Injective.extension_property ℤ_[p] _ _ _
    (Submodule.subtype _) (Submodule.subtype_injective _)
    ((Submodule.liftQ I f₀ hle).comp e.symm.toLinearMap)
  refine ⟨φ, ?_⟩
  have hmem : x ∈ LinearMap.range (LinearMap.toSpanSingleton ℤ_[p] M x) := ⟨1, one_smul _ x⟩
  have he : e.symm ⟨x, hmem⟩ = Submodule.Quotient.mk (1 : ℤ_[p]) :=
    e.injective (by rw [e.apply_symm_apply]; ext; exact (one_smul ℤ_[p] x).symm)
  have hφx : φ x = Submodule.liftQ I f₀ hle (e.symm ⟨x, hmem⟩) :=
    LinearMap.congr_fun hφ ⟨x, hmem⟩
  rw [hφx, he]
  simp only [Submodule.liftQ_apply, f₀, LinearMap.toSpanSingleton_apply, one_smul]
  exact padicPruefer_mk_inv_pow_ne_zero p hk_pos

/-- **Pontryagin dual finiteness descent.** If $M$ is a $p$-primary $\mathbb{Z}_p$-module whose
Pontryagin dual $\mathrm{Hom}_{\mathbb{Z}_p}(M, \mathbb{Q}_p / \mathbb{Z}_p)$ is finite, then $M$
itself is finite. -/
theorem finite_of_finite_hom_padicPruefer {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] (htors : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)
    (hfin : Finite (M →ₗ[ℤ_[p]] PadicPruefer p)) : Finite M := by
  let _ : Fintype (M →ₗ[ℤ_[p]] PadicPruefer p) := Fintype.ofFinite _
  let n : ℕ := Fintype.card (M →ₗ[ℤ_[p]] PadicPruefer p)
  have hn0 : (n : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let k : ℕ := (n : ℤ_[p]).valuation
  have hkill : ∀ x : M, p ^ k • x = 0 := fun x ↦ by
    have hnx : (n : ℤ_[p]) • x = 0 := by
      by_contra hne
      obtain ⟨φ, hφ⟩ := exists_hom_padicPruefer_ne_zero hne (htors ((n : ℤ_[p]) • x))
      apply hφ
      rw [map_smul, Nat.cast_smul_eq_nsmul]
      exact LinearMap.congr_fun (card_nsmul_eq_zero (x := φ)) x
    rw [PadicInt.unitCoeff_spec hn0, mul_smul] at hnx
    have hpk := (PadicInt.unitCoeff hn0).isUnit.smul_eq_zero.mp hnx
    rwa [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at hpk
  have : Finite {q : PadicPruefer p // p ^ k • q = 0} := finite_pPow_torsion_padicPruefer p k
  let ev : M → ((M →ₗ[ℤ_[p]] PadicPruefer p) → {q : PadicPruefer p // p ^ k • q = 0}) :=
    fun x φ ↦ ⟨φ x, by rw [← map_nsmul, hkill x, map_zero]⟩
  refine Finite.of_injective ev fun x₁ x₂ heq ↦ ?_
  by_contra hne
  obtain ⟨φ, hφ⟩ := exists_hom_padicPruefer_ne_zero (sub_ne_zero.mpr hne) (htors (x₁ - x₂))
  have h12 : φ x₁ = φ x₂ := congrArg Subtype.val (congrFun heq φ)
  exact hφ (by rw [map_sub, h12, sub_self])

/-- **General Pontryagin coinvariant-to-invariant finiteness descent.** Let $M$ be a $p$-primary
$\mathbb{Z}_p$-module and $T : M \to_{\mathbb{Z}_p} M$ a $\mathbb{Z}_p$-linear endomorphism. If
the cokernel of $T^*(\varphi) = \varphi \circ T$ on
$\mathrm{Hom}_{\mathbb{Z}_p}(M, \mathbb{Q}_p / \mathbb{Z}_p)$ is finite, then $\ker T$ is
finite. -/
theorem finite_ker_of_finite_coker_dual {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M]
    (htors : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0) (T : M →ₗ[ℤ_[p]] M)
    (hfin : Finite ((M →ₗ[ℤ_[p]] PadicPruefer p) ⧸
      LinearMap.range (LinearMap.lcomp ℤ_[p] (PadicPruefer p) T))) :
    Finite (LinearMap.ker T) := by
  let res : (M →ₗ[ℤ_[p]] PadicPruefer p) →ₗ[ℤ_[p]] (LinearMap.ker T →ₗ[ℤ_[p]] PadicPruefer p) :=
    LinearMap.lcomp ℤ_[p] (PadicPruefer p) (LinearMap.ker T).subtype
  have hle : LinearMap.range (LinearMap.lcomp ℤ_[p] (PadicPruefer p) T) ≤ LinearMap.ker res := by
    rintro _ ⟨ψ, rfl⟩
    refine LinearMap.mem_ker.mpr (LinearMap.ext fun ⟨x, hx⟩ ↦ ?_)
    simp [res, LinearMap.mem_ker.mp hx]
  have hsurj : Function.Surjective (Submodule.liftQ _ res hle) := fun χ ↦ by
    obtain ⟨φ, hφ⟩ := Module.Injective.extension_property ℤ_[p] _ _ _
      (LinearMap.ker T).subtype (Submodule.subtype_injective _) χ
    exact ⟨Submodule.Quotient.mk φ, hφ⟩
  exact finite_of_finite_hom_padicPruefer
    (fun ⟨x, _⟩ ↦ let ⟨n, hn⟩ := htors x; ⟨n, Subtype.ext hn⟩) (Finite.of_surjective _ hsurj)

/-- For a $p$-primary $\mathbb{Z}_p\llbracket X \rrbracket$-module $M$, if the $X$-coinvariants of
$\mathrm{Hom}_{\mathbb{Z}_p}(M, \mathbb{Q}_p / \mathbb{Z}_p)$ are finite, then
$\ker(X \cdot - : M \to M)$ is finite. -/
theorem finite_ker_smul_of_finite_quot_dual {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    (htors : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)
    (hfin : Finite ((M →ₗ[ℤ_[p]] PadicPruefer p) ⧸
      LinearMap.range (LinearMap.lcomp ℤ_[p] (PadicPruefer p)
        ((LinearMap.lsmul ℤ_[p]⟦X⟧ M (X : ℤ_[p]⟦X⟧)).restrictScalars ℤ_[p])))) :
    Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M (X : ℤ_[p]⟦X⟧))) :=
  finite_ker_of_finite_coker_dual htors
    ((LinearMap.lsmul ℤ_[p]⟦X⟧ M (X : ℤ_[p]⟦X⟧)).restrictScalars ℤ_[p]) hfin

/-- Version of `Iwasawa.finite_ker_smul_of_finite_quot_dual` for a
$\mathbb{Z}_p\llbracket X \rrbracket$-module $D$ identified $\mathbb{Z}_p$-linearly with
$\mathrm{Hom}_{\mathbb{Z}_p}(M, \mathbb{Q}_p / \mathbb{Z}_p)$ compatibly with the contragredient
$X$-action. -/
theorem finite_ker_smul_of_finite_quotSMulTop_dual {p : ℕ} [Fact p.Prime] {M D : Type*}
    [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    [AddCommGroup D] [Module ℤ_[p] D] [Module ℤ_[p]⟦X⟧ D] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ D]
    (htors : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)
    (e : D ≃ₗ[ℤ_[p]] (M →ₗ[ℤ_[p]] PadicPruefer p))
    (heX : ∀ (d : D) (m : M), e ((X : ℤ_[p]⟦X⟧) • d) m = e d ((X : ℤ_[p]⟦X⟧) • m))
    (hfin : Finite (QuotSMulTop (X : ℤ_[p]⟦X⟧) D)) :
    Finite (LinearMap.ker (LinearMap.lsmul ℤ_[p]⟦X⟧ M (X : ℤ_[p]⟦X⟧))) := by
  let T : M →ₗ[ℤ_[p]] M := (LinearMap.lsmul ℤ_[p]⟦X⟧ M (X : ℤ_[p]⟦X⟧)).restrictScalars ℤ_[p]
  let R := LinearMap.range (LinearMap.lcomp ℤ_[p] (PadicPruefer p) T)
  let q : D →ₗ[ℤ_[p]] ((M →ₗ[ℤ_[p]] PadicPruefer p) ⧸ R) := R.mkQ.comp e.toLinearMap
  have hle : ((X : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ D)).restrictScalars ℤ_[p] ≤
      LinearMap.ker q := by
    rintro _ ⟨d, -, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨e d, LinearMap.ext fun m ↦ (heX d m).symm⟩
  have hsurj : Function.Surjective (Submodule.liftQ _ q hle) := fun y ↦ by
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.Quotient.mk (e.symm φ), by simp [q]⟩
  have : Finite (D ⧸ ((X : ℤ_[p]⟦X⟧) • (⊤ : Submodule ℤ_[p]⟦X⟧ D)).restrictScalars ℤ_[p]) :=
    Finite.of_equiv _ (Submodule.Quotient.restrictScalarsEquiv ℤ_[p] _).symm.toEquiv
  exact finite_ker_smul_of_finite_quot_dual htors (Finite.of_surjective _ hsurj)

/-- **Kummer finiteness criterion.** If $A$ is a finitely generated $\mathbb{Z}$-module such that
$A \otimes_{\mathbb{Z}} (\mathbb{Q}_p / \mathbb{Z}_p)$ is finite, then $A$ is finite. -/
theorem finite_of_finite_tensor_padicPruefer {p : ℕ} [Fact p.Prime] {A : Type*}
    [AddCommGroup A] [Module.Finite ℤ A] (hfin : Finite (A ⊗[ℤ] PadicPruefer p)) :
    Finite A := by
  classical
  let Q := A ⧸ Submodule.torsion ℤ A
  have : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ Q
  have hemp : IsEmpty (Module.Free.ChooseBasisIndex ℤ Q) := by
    by_contra hne
    obtain ⟨i₀⟩ := not_isEmpty_iff.mp hne
    let π : A →ₗ[ℤ] ℤ := (b.coord i₀).comp (Submodule.torsion ℤ A).mkQ
    have hπ_surj : Function.Surjective π := fun z ↦ by
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (z • b i₀)
      exact ⟨a, by
        rw [LinearMap.comp_apply, ha, map_zsmul, b.coord_apply, b.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one]⟩
    have : Finite (PadicPruefer p) := Finite.of_surjective
      ((TensorProduct.lid ℤ (PadicPruefer p)).toLinearMap.comp
        (LinearMap.rTensor (PadicPruefer p) π))
      ((TensorProduct.lid ℤ (PadicPruefer p)).surjective.comp
        (LinearMap.rTensor_surjective (PadicPruefer p) hπ_surj))
    exact @not_finite (PadicPruefer p) (infinite_padicPruefer p) this
  have : Subsingleton Q := b.equivFun.subsingleton
  have htors : ∀ a : A, ∃ n : ℕ, 0 < n ∧ n • a = 0 := fun a ↦ by
    obtain ⟨⟨r, hr⟩, hra⟩ := (Submodule.mem_torsion_iff a).mp
      ((Submodule.Quotient.mk_eq_zero (Submodule.torsion ℤ A)).mp
        (Subsingleton.elim (Submodule.Quotient.mk a) 0))
    have hra' : r • a = 0 := hra
    refine ⟨r.natAbs, Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero hr), ?_⟩
    rcases Int.natAbs_eq r with h | h
    · rwa [h, natCast_zsmul] at hra'
    · have hneg : -(r.natAbs : ℤ) • a = 0 := by rwa [← h]
      rwa [neg_smul, neg_eq_zero, natCast_zsmul] at hneg
  obtain ⟨s, hs⟩ := ‹Module.Finite ℤ A›.fg_top
  choose n hn_pos hn_eq using htors
  let N : ℕ := ∏ x ∈ s, n x
  have : NeZero N := ⟨(Finset.prod_pos fun x _ ↦ hn_pos x).ne'⟩
  have hle : Ideal.span {(N : ℤ)} ≤ Module.annihilator ℤ A :=
    (Ideal.span_singleton_le_iff_mem _).mpr <| Module.mem_annihilator.mpr fun a ↦ by
      rw [natCast_zsmul]
      refine Submodule.span_induction (fun y hy ↦ ?_) (smul_zero N)
        (fun _ _ _ _ hy hz ↦ by rw [smul_add, hy, hz, add_zero])
        (fun _ _ _ hy ↦ by rw [← natCast_zsmul, smul_comm, natCast_zsmul, hy, smul_zero])
        (hs ▸ Submodule.mem_top : a ∈ Submodule.span ℤ (s : Set A))
      rw [show N = (∏ x ∈ s.erase y, n x) * n y from (Finset.prod_erase_mul s n hy).symm,
        mul_smul, hn_eq y, smul_zero]
  have : Finite (ℤ ⧸ Ideal.span {(N : ℤ)}) :=
    Finite.of_equiv _ (Int.quotientSpanNatEquivZMod N).symm.toEquiv
  exact Module.finite_iff_finite_quotient_annihilator.mpr
    (Finite.of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle))

/-- **Kummer rank-zero criterion.** If $A$ is a finitely generated $\mathbb{Z}$-module such that
$A \otimes_{\mathbb{Z}} (\mathbb{Q}_p / \mathbb{Z}_p)$ is finite, then
$\mathrm{finrank}_{\mathbb{Z}}\ A = 0$. -/
theorem finrank_eq_zero_of_finite_tensor_padicPruefer {p : ℕ} [Fact p.Prime] {A : Type*}
    [AddCommGroup A] [Module.Finite ℤ A] (hfin : Finite (A ⊗[ℤ] PadicPruefer p)) :
    Module.finrank ℤ A = 0 := by
  have : Finite A := finite_of_finite_tensor_padicPruefer hfin
  refine Module.IsTorsion.finrank_eq_zero (R := ℤ) fun a ↦
    ⟨⟨(Nat.card A : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr Nat.card_pos.ne')⟩,
      by change (Nat.card A : ℤ) • a = 0; rw [natCast_zsmul]; exact card_nsmul_eq_zero'⟩

end PadicPrueferAndDuality

/-! ### 3. Teichmüller Dirichlet Character $\omega_p$ -/

section TeichmullerCharacter

/-- The **Teichmüller Dirichlet character** $\omega_p$ of modulus $p$ with values in
$\mathbb{Z}_p$, built directly from `TauCeti.teichmuller ℤ_[p]` and `PadicInt.residueField`. -/
noncomputable def teichmullerChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℤ_[p] p :=
  MulChar.ofUnitHom ((TauCeti.teichmuller ℤ_[p]).comp
    (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv).toMonoidHom)

/-- Evaluation of `Iwasawa.teichmullerChar` on a unit $u \in (\mathbb{Z}/p\mathbb{Z})^\times$ is
the Henselian Teichmüller lift of its residue-field image. -/
@[simp] theorem teichmullerChar_unit (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) :
    teichmullerChar p (u : ZMod p) =
      (TauCeti.teichmuller ℤ_[p]
        (Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv u) : ℤ_[p]) := by
  simp [teichmullerChar]

/-- Reducing $\omega_p(x)$ modulo $p$ recovers $x \in \mathbb{Z}/p\mathbb{Z}$. -/
@[simp] theorem toZMod_teichmullerChar (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    PadicInt.toZMod (teichmullerChar p x) = x := by
  rcases eq_or_ne x 0 with rfl | hne
  · rw [MulChar.map_nonunit _ (not_isUnit_zero : ¬ IsUnit (0 : ZMod p)), map_zero]
  · obtain ⟨u, rfl⟩ := IsUnit.mk0 x hne
    rw [teichmullerChar_unit, PadicInt.toZMod_eq_residueField_comp_residue, RingHom.comp_apply,
      TauCeti.residue_teichmuller]; simp

/-- For every odd prime $p$, the Teichmüller character is odd: $\omega_p(-1) = -1$. -/
@[simp] theorem teichmullerChar_neg_one (p : ℕ) [hp : Fact p.Prime] (hodd : p ≠ 2) :
    teichmullerChar p (-1) = -1 := by
  have hneg : (-1 : ZMod p) = ((-1 : (ZMod p)ˣ) : ZMod p) := rfl
  have hodd_card : Odd (Nat.card (ResidueField ℤ_[p])) := by
    rw [PadicInt.card_residueField]; exact hp.out.odd_of_ne_two hodd
  have hmap : Units.mapEquiv (PadicInt.residueField (p := p)).symm.toMulEquiv (-1 : (ZMod p)ˣ) =
      -1 := by ext; simp
  rw [hneg, teichmullerChar_unit, hmap, TauCeti.teichmuller_neg_one ℤ_[p] hodd_card]; simp

/-- For every odd prime $p$ and even $k \in \mathbb{N}$, $\omega_p^k$ is even. -/
theorem even_teichmullerChar_pow {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {k : ℕ} (hk : Even k) :
    ((teichmullerChar p) ^ k).Even := by
  change ((teichmullerChar p) ^ k) (-1) = 1
  have hneg : (-1 : ZMod p) = ((-1 : (ZMod p)ˣ) : ZMod p) := rfl
  rw [hneg, MulChar.pow_apply_coe, Units.val_neg, Units.val_one, teichmullerChar_neg_one p hodd,
    hk.neg_one_pow]

/-- The Teichmüller character satisfies $\omega_p^{p - 1} = 1$. -/
@[simp] theorem teichmullerChar_pow_sub_one (p : ℕ) [hp : Fact p.Prime] :
    (teichmullerChar p) ^ (p - 1) = 1 := by
  apply MulChar.ext; intro u
  rw [MulChar.pow_apply_coe, MulChar.one_apply u.isUnit, teichmullerChar_unit,
    ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow]
  have hu : u ^ (p - 1) = 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    rw [← hcard]; exact pow_card_eq_one
  rw [hu, map_one, map_one, Units.val_one]

/-- If $(p - 1) \nmid k$, then the Teichmüller power character $\omega_p^k$ is nontrivial. -/
theorem teichmullerChar_pow_ne_one_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : ¬ (p - 1) ∣ k) : (teichmullerChar p) ^ k ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  intro hpow
  apply hk
  have hg_val := DFunLike.congr_fun hpow g.val
  rw [MulChar.pow_apply_coe, MulChar.one_apply g.isUnit] at hg_val
  have hmod := congrArg PadicInt.toZMod hg_val
  rw [map_pow, toZMod_teichmullerChar, map_one] at hmod
  have hord : orderOf g ∣ k := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using hmod))
  rwa [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime Fact.out] at hord

/-- The Teichmüller Dirichlet character $\omega_p$ has exact multiplicative order $p - 1$. -/
@[simp] theorem orderOf_teichmullerChar (p : ℕ) [Fact p.Prime] :
    orderOf (teichmullerChar p) = p - 1 :=
  Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (teichmullerChar_pow_sub_one p))
    (by_contra fun h ↦ teichmullerChar_pow_ne_one_of_not_dvd h (pow_orderOf_eq_one _))

end TeichmullerCharacter

/-! ### 4. Bernoulli $p$-Integrality and $p$-Adic Divisibility -/

section BernoulliPadic

private lemma norm_lt_one_iff_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [PadicInt.norm_lt_one_iff_dvd, PadicInt.toZMod_eq_zero_iff_dvd]

private lemma norm_eq_one_iff_toZMod_ne_zero {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    ‖x‖ = 1 ↔ PadicInt.toZMod x ≠ 0 := by
  rw [ne_eq, ← norm_lt_one_iff_toZMod_eq_zero, not_lt]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (PadicInt.norm_le_one x) h⟩

private lemma norm_natCast_padic_eq_one_of_not_dvd {p k : ℕ} [Fact p.Prime] (hk : ¬ p ∣ k) :
    ‖(k : ℚ_[p])‖ = 1 :=
  (norm_eq_one_iff_toZMod_ne_zero (k : ℤ_[p])).mpr (by
    rwa [map_natCast, Ne, ZMod.natCast_eq_zero_iff])

/-- **von Staudt–Clausen $p$-integrality of even Bernoulli numbers.** If $p$ is prime, $k$ is even,
and $(p - 1) \nmid k$, then $p$ does not divide the denominator of $B_k$. -/
theorem not_dvd_den_bernoulli_of_even_of_not_dvd {p k : ℕ} [hp : Fact p.Prime] (hk : Even k)
    (hndvd : ¬ (p - 1) ∣ k) :
    ¬ p ∣ (bernoulli k).den := by
  obtain ⟨m, rfl⟩ := hk.exists_two_nsmul
  rw [two_nsmul, ← two_mul] at hndvd ⊢
  rw [← Rat.padicValuation_le_one_iff]
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  have hsub : bernoulli (2 * m) = (z : ℚ) -
      ∑ q ∈ Finset.range (2 * m + 2) with q.Prime ∧ (q - 1) ∣ 2 * m, (1 : ℚ) / q := by linarith
  rw [hsub]
  refine ((Rat.padicValuation p).map_sub _ _).trans (max_le ?_ ?_)
  · rw [Rat.padicValuation_le_one_iff]; simp [hp.out.ne_one]
  · refine (Rat.padicValuation p).map_sum_le fun q hq ↦ ?_
    rcases Finset.mem_filter.mp hq with ⟨_, hq_prime, hq_dvd⟩
    have hqp : q ≠ p := fun heq ↦ hndvd (heq ▸ hq_dvd)
    rw [Rat.padicValuation_le_one_iff, show ((1 : ℚ) / q).den = q by simp [hq_prime.ne_zero]]
    exact fun hdvd ↦ hqp ((hq_prime.dvd_iff_eq hp.out.ne_one).mp hdvd)

/-- For a $p$-integral rational number $q \in \mathbb{Q}$ ($p \nmid \mathrm{den}(q)$), $p$ divides
the numerator of $q$ if and only if $\|q\|_p < 1$ in $\mathbb{Q}_p$. -/
theorem dvd_num_iff_padicNorm_lt_one {p : ℕ} [Fact p.Prime] {q : ℚ} (hden : ¬ p ∣ q.den) :
    (p : ℤ) ∣ q.num ↔ ‖(q : ℚ_[p])‖ < 1 := by
  have hcast : (q : ℚ_[p]) = ((q.num : ℤ_[p]) : ℚ_[p]) / (q.den : ℚ_[p]) := by
    simpa using (Rat.cast_def q)
  have hcoe_num : ‖((q.num : ℤ_[p]) : ℚ_[p])‖ = ‖(q.num : ℤ_[p])‖ := rfl
  rw [hcast, norm_div, norm_natCast_padic_eq_one_of_not_dvd hden, div_one, hcoe_num,
    norm_lt_one_iff_toZMod_eq_zero, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- For prime $p$ and even $k$ with $(p - 1) \nmid k$, $p$ divides the numerator of $B_k$ if and
only if $\|B_k\|_p < 1$ in $\mathbb{Q}_p$. -/
theorem dvd_bernoulli_num_iff_padicNorm_lt_one {p k : ℕ} [Fact p.Prime] (hk : Even k)
    (hndvd : ¬ (p - 1) ∣ k) :
    (p : ℤ) ∣ (bernoulli k).num ↔ ‖(bernoulli k : ℚ_[p])‖ < 1 :=
  dvd_num_iff_padicNorm_lt_one (not_dvd_den_bernoulli_of_even_of_not_dvd hk hndvd)

/-- If $p \nmid \mathrm{den}(q)$ and $p \nmid k$, then $p$ divides $\mathrm{num}(q / k)$ if and
only if $p$ divides $\mathrm{num}(q)$. -/
theorem dvd_num_div_nat_iff_dvd_num {p k : ℕ} [Fact p.Prime] {q : ℚ} (hden : ¬ p ∣ q.den)
    (hk : ¬ p ∣ k) :
    (p : ℤ) ∣ (q / (k : ℚ)).num ↔ (p : ℤ) ∣ q.num := by
  have hk0 : k ≠ 0 := fun h0 ↦ hk (h0 ▸ dvd_zero p)
  have hden_div : ¬ p ∣ (q / (k : ℚ)).den := fun hp_dvd ↦ by
    have hdvd := Rat.mul_den_dvd q ((1 : ℚ) / k)
    rw [mul_one_div, show ((1 : ℚ) / k).den = k by simp [hk0]] at hdvd
    rcases (Fact.out : p.Prime).dvd_mul.mp (hp_dvd.trans hdvd) with h1 | h2
    · exact hden h1
    · exact hk h2
  rw [dvd_num_iff_padicNorm_lt_one hden_div, dvd_num_iff_padicNorm_lt_one hden,
    Rat.cast_div, Rat.cast_natCast, norm_div, norm_natCast_padic_eq_one_of_not_dvd hk, div_one]

end BernoulliPadic

/-! ### 5. $p$-Adic Power Series Evaluation, Congruence, and Identity Principle -/

section PadicPowerSeriesEval

/-- Convergent $p$-adic evaluation $\sum_{n = 0}^{\infty} F_n x^n \in \mathbb{Z}_p$ of a formal
power series $F \in \mathbb{Z}_p\llbracket X \rrbracket$ at $x \in \mathbb{Z}_p$. -/
noncomputable def evalPadicPowerSeries {p : ℕ} [Fact p.Prime] (F : PowerSeries ℤ_[p])
    (x : ℤ_[p]) : ℤ_[p] :=
  ∑' n : ℕ, F.coeff n * x ^ n

/-- Definitional formula for `Iwasawa.evalPadicPowerSeries`. -/
theorem evalPadicPowerSeries_def {p : ℕ} [Fact p.Prime] (F : PowerSeries ℤ_[p]) (x : ℤ_[p]) :
    evalPadicPowerSeries F x = ∑' n : ℕ, F.coeff n * x ^ n := by rw [evalPadicPowerSeries]

/-- Evaluating a formal power series at $0$ recovers its constant coefficient. -/
@[simp] theorem evalPadicPowerSeries_zero {p : ℕ} [Fact p.Prime] (F : PowerSeries ℤ_[p]) :
    evalPadicPowerSeries F 0 = F.constantCoeff := by
  rw [evalPadicPowerSeries_def, tsum_eq_single 0 (fun n hn ↦ by rw [zero_pow hn, mul_zero])]; simp

/-- Evaluating the zero power series at any point yields $0$. -/
@[simp] theorem zero_evalPadicPowerSeries {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    evalPadicPowerSeries (0 : PowerSeries ℤ_[p]) x = 0 := by simp [evalPadicPowerSeries_def]

/-- Evaluating a constant power series $C(c)$ at any point yields $c$. -/
@[simp] theorem evalPadicPowerSeries_C {p : ℕ} [Fact p.Prime] (c x : ℤ_[p]) :
    evalPadicPowerSeries (C c) x = c := by
  rw [evalPadicPowerSeries_def, tsum_eq_single 0 (fun n hn ↦ by simp [coeff_C, hn])]; simp

/-- Evaluating the indeterminate $X$ at $x$ yields $x$. -/
@[simp] theorem evalPadicPowerSeries_X {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    evalPadicPowerSeries (X : PowerSeries ℤ_[p]) x = x := by
  rw [evalPadicPowerSeries_def, tsum_eq_single 1 (fun n hn ↦ by simp [coeff_X, hn])]; simp

/-- Every formal power series $F \in \mathbb{Z}_p\llbracket X \rrbracket$ is summable at any
$x \in \mathbb{Z}_p$ with $\|x\|_p < 1$. -/
theorem summable_evalPadicPowerSeries {p : ℕ} [Fact p.Prime] (F : PowerSeries ℤ_[p]) {x : ℤ_[p]}
    (hx : ‖(x : ℚ_[p])‖ < 1) : Summable (fun n : ℕ ↦ F.coeff n * x ^ n) := by
  refine .of_norm_bounded (g := fun n : ℕ ↦ ‖x‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg x) hx) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg x) n) (PadicInt.norm_le_one _)

/-- Additivity of `Iwasawa.evalPadicPowerSeries` on the open unit disk $\|x\|_p < 1$. -/
theorem evalPadicPowerSeries_add {p : ℕ} [Fact p.Prime] (F G : PowerSeries ℤ_[p]) {x : ℤ_[p]}
    (hx : ‖(x : ℚ_[p])‖ < 1) :
    evalPadicPowerSeries (F + G) x = evalPadicPowerSeries F x + evalPadicPowerSeries G x := by
  simp only [evalPadicPowerSeries_def, map_add, add_mul]
  exact (summable_evalPadicPowerSeries F hx).tsum_add (summable_evalPadicPowerSeries G hx)

/-- Subtraction linearity of `Iwasawa.evalPadicPowerSeries` on the open unit disk $\|x\|_p < 1$. -/
theorem evalPadicPowerSeries_sub {p : ℕ} [Fact p.Prime] (F G : PowerSeries ℤ_[p]) {x : ℤ_[p]}
    (hx : ‖(x : ℚ_[p])‖ < 1) :
    evalPadicPowerSeries (F - G) x = evalPadicPowerSeries F x - evalPadicPowerSeries G x := by
  simp only [evalPadicPowerSeries_def, map_sub, sub_mul]
  exact (summable_evalPadicPowerSeries F hx).tsum_sub (summable_evalPadicPowerSeries G hx)

/-- **Reduction congruence for $p$-adic power series evaluation.** For $x \in \mathbb{Z}_p$ with
$\|x\|_p < 1$, reducing $F(x)$ modulo $p$ agrees with reducing $F(0)$ modulo $p$. -/
theorem toZMod_evalPadicPowerSeries_of_norm_lt_one {p : ℕ} [Fact p.Prime] (F : PowerSeries ℤ_[p])
    {x : ℤ_[p]} (hx : ‖(x : ℚ_[p])‖ < 1) :
    PadicInt.toZMod (evalPadicPowerSeries F x) = PadicInt.toZMod F.constantCoeff := by
  have hx_mod : PadicInt.toZMod x = 0 := (norm_lt_one_iff_toZMod_eq_zero x).mp hx
  obtain ⟨S, hS⟩ :=
    Metric.tendsto_atTop.mp (summable_evalPadicPowerSeries F hx).hasSum 1 zero_lt_one
  have hdist : ‖(∑ n ∈ insert 0 S, F.coeff n * x ^ n) - evalPadicPowerSeries F x‖ < 1 := by
    rw [evalPadicPowerSeries_def, ← dist_eq_norm]
    exact hS (insert 0 S) (Finset.subset_insert 0 S)
  have hdiff := (norm_lt_one_iff_toZMod_eq_zero _).mp hdist
  rw [map_sub, sub_eq_zero] at hdiff
  rw [← hdiff, map_sum, Finset.sum_eq_single 0
    (fun n _ hn0 ↦ by rw [map_mul, map_pow, hx_mod, zero_pow hn0, mul_zero])
    (fun h0s ↦ absurd (Finset.mem_insert_self 0 S) h0s)]; simp

/-- For $x \in \mathbb{Z}_p$ with $\|x\|_p < 1$, $p \mid F(x)$ in $\mathbb{Z}_p$ if and only if
$F \in \mathfrak{m}_{\mathbb{Z}_p\llbracket X \rrbracket}$. -/
theorem dvd_evalPadicPowerSeries_iff_mem_maximalIdeal {p : ℕ} [Fact p.Prime]
    (F : PowerSeries ℤ_[p]) {x : ℤ_[p]} (hx : ‖(x : ℚ_[p])‖ < 1) :
    (p : ℤ_[p]) ∣ evalPadicPowerSeries F x ↔ F ∈ maximalIdeal ℤ_[p]⟦X⟧ := by
  rw [← PadicInt.toZMod_eq_zero_iff_dvd, toZMod_evalPadicPowerSeries_of_norm_lt_one F hx,
    PadicInt.toZMod_eq_zero_iff_dvd, TauCeti.PowerSeries.maximalIdeal_eq_comap_constantCoeff,
    Ideal.mem_comap, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

/-- **$p$-adic identity principle for formal power series.** If
$F \in \mathbb{Z}_p\llbracket X \rrbracket$ vanishes along a sequence $x_n \to 0$ with
$x_n \neq 0$ for all $n$, then $F = 0$. -/
theorem evalPadicPowerSeries_eq_zero_of_tendsto_zero {p : ℕ} [Fact p.Prime]
    {F : PowerSeries ℤ_[p]} {x : ℕ → ℤ_[p]}
    (hx_tendsto : Filter.Tendsto x Filter.atTop (nhds 0)) (hx_ne : ∀ n, x n ≠ 0)
    (heval : ∀ n, evalPadicPowerSeries F (x n) = 0) : F = 0 := by
  by_contra hF
  classical
  have hex : ∃ m : ℕ, F.coeff m ≠ 0 := by
    by_contra hno; push Not at hno; exact hF (PowerSeries.ext hno)
  let k := Nat.find hex
  have hk_zero : ∀ m < k, F.coeff m = 0 := fun m hm ↦ not_not.mp (Nat.find_min hex hm)
  have hck_pos : 0 < ‖F.coeff k‖ := norm_pos_iff.mpr (Nat.find_spec hex)
  have hnorm_tendsto : Filter.Tendsto (fun n ↦ ‖x n‖) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hx_tendsto
  have hbound : ∀ n : ℕ, ‖x n‖ < 1 → ‖F.coeff k‖ ≤ ‖x n‖ / (1 - ‖x n‖) := fun n hxn ↦ by
    let term : ℕ → ℤ_[p] := fun m ↦ F.coeff m * (x n) ^ m
    have hmaj : Summable (fun m : ℕ ↦ ‖x n‖ ^ m) :=
      summable_geometric_of_lt_one (norm_nonneg _) hxn
    have hnorm_le : ∀ m : ℕ, ‖term m‖ ≤ ‖x n‖ ^ m := fun m ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)
    have hsplit := (Summable.of_norm_bounded hmaj hnorm_le).sum_add_tsum_nat_add (k + 1)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
      simp [term, hk_zero i (Finset.mem_range.mp hi)], zero_add,
      show ∑' i, term i = 0 from heval n] at hsplit
    have htail_maj : Summable (fun i : ℕ ↦ ‖x n‖ ^ (i + (k + 1))) :=
      hmaj.comp_injective (add_left_injective (k + 1))
    have htail_norm : Summable (fun i : ℕ ↦ ‖term (i + (k + 1))‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ hnorm_le _) htail_maj
    have hgeom : (∑' i : ℕ, ‖x n‖ ^ (i + (k + 1))) = ‖x n‖ ^ (k + 1) * (1 - ‖x n‖)⁻¹ := by
      rw [show (fun i : ℕ ↦ ‖x n‖ ^ (i + (k + 1))) = fun i ↦ ‖x n‖ ^ (k + 1) * ‖x n‖ ^ i from
        funext fun i ↦ by ring, tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hxn]
    have hle1 : ‖F.coeff k‖ * ‖x n‖ ^ k ≤ ‖x n‖ ^ (k + 1) * (1 - ‖x n‖)⁻¹ := by
      rw [← norm_pow, ← norm_mul, show F.coeff k * x n ^ k = term k from rfl,
        eq_neg_of_add_eq_zero_left hsplit, norm_neg]
      exact (norm_tsum_le_tsum_norm htail_norm).trans
        ((htail_norm.tsum_le_tsum (fun _ ↦ hnorm_le _) htail_maj).trans hgeom.le)
    exact le_of_mul_le_mul_left
      (by rw [div_eq_mul_inv, mul_comm (‖x n‖ ^ k)]; exact hle1.trans_eq (by rw [pow_succ]; ring))
      (pow_pos (norm_pos_iff.mpr (hx_ne n)) k)
  have htend : Filter.Tendsto (fun n ↦ ‖x n‖ / (1 - ‖x n‖)) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = 0 / (1 - 0) by ring]
    exact hnorm_tendsto.div (tendsto_const_nhds.sub hnorm_tendsto) (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := ((hnorm_tendsto.eventually (gt_mem_nhds zero_lt_one)).and
    (htend.eventually (gt_mem_nhds hck_pos))).exists
  linarith [hbound n hn1]

end PadicPowerSeriesEval

/-! ### 6. Isotypic Projector and Ordinary Hecke Quadratic Unit Root -/

section IsotypicProjector

variable {R Δ M : Type*} [CommRing R] [Group Δ] [Fintype Δ]
  [AddCommGroup M] [Module R M] [DistribMulAction Δ M] [SMulCommClass Δ R M]

/-- The **$\chi$-isotypic projector** $e_\chi(x) = (\#\Delta)^{-1} \sum_{g \in \Delta} \chi(g)^{-1}
(g \cdot x)$ on an $R$-module $M$ with a commuting action of a finite group $\Delta$ whose order is
invertible in $R$. -/
noncomputable def isotypicProjector (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ) :
    M →ₗ[R] M where
  toFun x := ((hcard.unit⁻¹ : Rˣ) : R) • ∑ g : Δ, (((χ g)⁻¹ : Rˣ) : R) • (g • x)
  map_add' x y := by simp only [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [RingHom.id_apply]
    conv_rhs => rw [smul_comm r ((hcard.unit⁻¹ : Rˣ) : R), Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun g _ ↦ by rw [smul_comm g r, smul_comm r (((χ g)⁻¹ : Rˣ) : R)]

/-- Explicit finite-sum formula for `Iwasawa.isotypicProjector`. -/
theorem isotypicProjector_apply (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ) (x : M) :
    isotypicProjector hcard χ x =
      ((hcard.unit⁻¹ : Rˣ) : R) • ∑ g : Δ, (((χ g)⁻¹ : Rˣ) : R) • (g • x) := by
  rw [isotypicProjector]; rfl

/-- **$\Delta$-equivariance of `Iwasawa.isotypicProjector`**: $g \cdot e_\chi(x) = \chi(g) \cdot
e_\chi(x)$ for every $g \in \Delta$. -/
theorem isotypicProjector_smul (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ) (g : Δ) (x : M) :
    g • isotypicProjector hcard χ x = ((χ g : Rˣ) : R) • isotypicProjector hcard χ x := by
  rw [isotypicProjector_apply, smul_comm g ((hcard.unit⁻¹ : Rˣ) : R),
    smul_comm ((χ g : Rˣ) : R) ((hcard.unit⁻¹ : Rˣ) : R)]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Equiv.sum_comp (Equiv.mulLeft g)
    (fun h ↦ ((χ g : Rˣ) : R) • ((((χ h)⁻¹ : Rˣ) : R) • (h • x))) ▸
    Finset.sum_congr rfl fun h _ ↦ ?_
  simp only [Equiv.coe_mulLeft]
  rw [smul_comm g (((χ h)⁻¹ : Rˣ) : R), mul_smul, smul_smul ((χ g : Rˣ) : R), ← Units.val_mul,
    show χ g * (χ (g * h))⁻¹ = (χ h)⁻¹ by
      rw [map_mul, mul_inv, ← mul_assoc, mul_inv_cancel, one_mul]]

/-- Elements already in the $\chi$-eigenspace are fixed by `Iwasawa.isotypicProjector`. -/
theorem isotypicProjector_apply_of_forall_smul (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ)
    {x : M} (hx : ∀ g : Δ, g • x = ((χ g : Rˣ) : R) • x) : isotypicProjector hcard χ x = x := by
  rw [isotypicProjector_apply]
  have hterm : ∀ g : Δ, (((χ g)⁻¹ : Rˣ) : R) • (g • x) = x := fun g ↦ by
    rw [hx g, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, IsUnit.val_inv_mul hcard, one_smul]

/-- Pointwise idempotence $e_\chi(e_\chi(x)) = e_\chi(x)$ of `Iwasawa.isotypicProjector`. -/
@[simp] theorem isotypicProjector_idem (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ) (x : M) :
    isotypicProjector hcard χ (isotypicProjector hcard χ x) = isotypicProjector hcard χ x :=
  isotypicProjector_apply_of_forall_smul hcard χ fun g ↦ isotypicProjector_smul hcard χ g x

/-- **Idempotence of `Iwasawa.isotypicProjector`**: $e_\chi \circ e_\chi = e_\chi$. -/
@[simp] theorem isotypicProjector_comp_self (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ) :
    (isotypicProjector (M := M) hcard χ).comp (isotypicProjector hcard χ) =
      isotypicProjector hcard χ :=
  LinearMap.ext fun x ↦ isotypicProjector_idem hcard χ x

/-- **Characterization of the isotypic range**: $x \in \mathrm{im}(e_\chi)$ if and only if
$g \cdot x = \chi(g) \cdot x$ for all $g \in \Delta$. -/
theorem mem_range_isotypicProjector_iff (hcard : IsUnit (Nat.card Δ : R)) (χ : Δ →* Rˣ)
    (x : M) : x ∈ LinearMap.range (isotypicProjector hcard χ) ↔
      ∀ g : Δ, g • x = ((χ g : Rˣ) : R) • x :=
  ⟨fun ⟨_, hy⟩ g ↦ hy ▸ isotypicProjector_smul hcard χ g _,
   fun hx ↦ ⟨x, isotypicProjector_apply_of_forall_smul hcard χ hx⟩⟩

end IsotypicProjector

section HeckeUnitRoot

/-- **Ordinary Hecke unit root.** For a prime $p$ and $a \in \mathbb{Z}$ with $p \nmid a$, the
quadratic $X^2 - a X + p = 0$ has a unique unit root $\alpha \in \mathbb{Z}_p^\times$. -/
theorem existsUnique_hecke_unit_root {p : ℕ} [hp : Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ∃! α : ℤ_[p]ˣ, (α : ℤ_[p]) ^ 2 - (a : ℤ_[p]) * (α : ℤ_[p]) + (p : ℤ_[p]) = 0 := by
  have ha_mod : PadicInt.toZMod (a : ℤ_[p]) ≠ 0 := by
    rwa [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ha_norm : ‖(a : ℤ_[p])‖ = 1 := (norm_eq_one_iff_toZMod_ne_zero (a : ℤ_[p])).mpr ha_mod
  let F : Polynomial ℤ_[p] :=
    Polynomial.X ^ 2 - Polynomial.C (a : ℤ_[p]) * Polynomial.X + Polynomial.C (p : ℤ_[p])
  have hderiv : F.derivative.eval (a : ℤ_[p]) = (a : ℤ_[p]) := by
    simp [F, Polynomial.derivative_add, Polynomial.derivative_sub, Polynomial.derivative_mul]; ring
  have hlt : ‖F.eval (a : ℤ_[p])‖ < ‖F.derivative.eval (a : ℤ_[p])‖ ^ 2 := by
    rw [show F.eval (a : ℤ_[p]) = (p : ℤ_[p]) by simp [F]; ring, hderiv, ha_norm, one_pow,
      PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨z, hz0, hza, _⟩ := hensels_lemma hlt
  have hz_mod : PadicInt.toZMod z = PadicInt.toZMod (a : ℤ_[p]) := by
    have hlt1 : ‖z - (a : ℤ_[p])‖ < 1 := by
      rwa [show Polynomial.aeval (a : ℤ_[p]) F.derivative = (a : ℤ_[p]) by
        simpa [Polynomial.aeval_def] using hderiv, ha_norm] at hza
    exact sub_eq_zero.mp (map_sub PadicInt.toZMod z a ▸ (norm_lt_one_iff_toZMod_eq_zero _).mp hlt1)
  have hz_unit : IsUnit z :=
    PadicInt.isUnit_iff.mpr ((norm_eq_one_iff_toZMod_ne_zero z).mpr (hz_mod.symm ▸ ha_mod))
  refine ⟨hz_unit.unit, by simpa [F] using hz0, fun β hβ ↦ ?_⟩
  by_contra hne
  have hα : ((hz_unit.unit : ℤ_[p]ˣ) : ℤ_[p]) ^ 2 -
      (a : ℤ_[p]) * ((hz_unit.unit : ℤ_[p]ˣ) : ℤ_[p]) + (p : ℤ_[p]) = 0 := by simpa [F] using hz0
  have hfac : ((β : ℤ_[p]) - (hz_unit.unit : ℤ_[p])) *
      ((β : ℤ_[p]) + (hz_unit.unit : ℤ_[p]) - (a : ℤ_[p])) = 0 := by linear_combination hβ - hα
  have hap : (a : ℤ_[p]) = (β : ℤ_[p]) + (hz_unit.unit : ℤ_[p]) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (sub_ne_zero.mpr fun h ↦ hne (Units.ext h)))).symm
  have hprod : (β : ℤ_[p]) * (hz_unit.unit : ℤ_[p]) = (p : ℤ_[p]) := by
    linear_combination -hβ - (β : ℤ_[p]) * hap
  exact (PadicInt.irreducible_p (p := p)).not_isUnit (hprod ▸ (β * hz_unit.unit).isUnit)

/-- **Nonvanishing of the ordinary Euler factor under the Hasse bound.** For $p \ge 2$ and
$|a| \le 2\sqrt{p}$, any unit root $\alpha \in R^\times$ of $X^2 - a X + p = 0$ in a
characteristic-zero commutative ring $R$ satisfies $1 - \alpha^{-1} \neq 0$. -/
theorem one_sub_inv_ne_zero_of_hecke_quad_of_hasse {R : Type*} [CommRing R] [CharZero R]
    {p : ℕ} (hp : 2 ≤ p) {a : ℤ} (hHasse : |(a : ℝ)| ≤ 2 * Real.sqrt p)
    {α : Rˣ} (hα : (α : R) ^ 2 - (a : R) * (α : R) + (p : R) = 0) :
    (1 : R) - ((α⁻¹ : Rˣ) : R) ≠ 0 := by
  intro hsub
  have hα1 : (α : R) = 1 := by
    simpa [Units.mul_inv] using congrArg ((α : R) * ·) (sub_eq_zero.mp hsub)
  rw [hα1, one_pow, mul_one] at hα
  have hint : 1 + (p : ℤ) - a = 0 :=
    Int.cast_eq_zero.mp (show ((1 + (p : ℤ) - a : ℤ) : R) = 0 by rw [← hα]; push_cast; ring)
  have ha_real : (a : ℝ) = 1 + (p : ℝ) := by exact_mod_cast (by omega : a = 1 + (p : ℤ))
  have hsq : (a : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
    calc (a : ℝ) ^ 2 = |(a : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * Real.sqrt p) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hHasse 2
      _ = 4 * (p : ℝ) := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; norm_num
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [ha_real] at hsq; nlinarith

/-- Specialization of `Iwasawa.one_sub_inv_ne_zero_of_hecke_quad_of_hasse` to $\mathbb{Z}_p$. -/
theorem one_sub_inv_hecke_unit_root_ne_zero {p : ℕ} [hp : Fact p.Prime] {a : ℤ}
    (hHasse : |(a : ℝ)| ≤ 2 * Real.sqrt p) {α : ℤ_[p]ˣ}
    (hα : (α : ℤ_[p]) ^ 2 - (a : ℤ_[p]) * (α : ℤ_[p]) + (p : ℤ_[p]) = 0) :
    (1 : ℤ_[p]) - ((α⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) ≠ 0 :=
  one_sub_inv_ne_zero_of_hecke_quad_of_hasse hp.out.two_le hHasse hα

end HeckeUnitRoot

end Iwasawa
