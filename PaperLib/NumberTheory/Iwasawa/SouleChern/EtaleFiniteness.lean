module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.NumberField.Kummer.SelmerGroup
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Finiteness of $S$-Unramified Kummer Cohomology and Higher Étale Cohomology

This module develops the finiteness pillars underlying C. Soulé's higher étale Chern class
theory over the ring of $S$-integers $\mathcal{O}_{F,S}$ of a number field $F$ (Soulé 1979,
Theorem 5(i), p. 287; Dwyer–Friedlander 1985; Kolster 2004, Theorem 4.6):

1. **Unconditional finiteness of global $S$-unramified Kummer cohomology**: building atop
   `TauCeti.finite_unramifiedOutsideKummerCohomology`, we establish finiteness of
   $H^1_{\mathrm{unr}\text{-}S}(G_F, \mu_m)$ for any number field $F$, finite set of places $S$,
   and $m$ invertible in $F$ (hence unconditionally for all $m \ne 0$ and prime powers $\ell^n$).
2. **Fundamental finiteness equivalence for finitely generated $\mathbb{Z}_\ell$-modules**: for any
   prime $\ell$ and finitely generated $\mathbb{Z}_\ell$-module $H$, finiteness of $H$ is
   equivalent to $\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H) = 0$, to
   $(\ell^k : \mathbb{Z}_\ell) \cdot H = 0$ for some $k \in \mathbb{N}$, and to
   $\mathbb{Z}_\ell$-torsion, yielding rank-nullity and kernel finiteness under finite cokernel.
3. **Borel–Tate archimedean signature rank $d_i(r_1, r_2)$**: parity formulas, degree sum
   $d_i(F) + d_{i+1}(F) = [F : \mathbb{Q}]$, odd-weight positivity, and totally real / CM cases.
4. **Soulé's global Euler–Poincaré finiteness deduction and Kummer–Bockstein index**: from
   $\mathrm{rk}\,K_1 \le d_i$, $\mathrm{rk}\,H_1 = d_i + \mathrm{rk}\,H_2$ ($i \ge 2$), and finite
   cokernel of $\mathrm{ch}_{i,1} : K_1 \to H_1$, we deduce finiteness of $H_2$, exact rank
   $\mathrm{rk}\,H_1 = d_i = \mathrm{rk}\,K_1$, finiteness of $\ker(\mathrm{ch}_{i,1})$,
   totally real even-weight simultaneous finiteness, and the Bockstein index formula.
5. **Concrete non-vacuity realizations and weight-one sharpness**: two unconditional producers of
   `SouleEulerPoincareComplex` ($d_i = 0$ even weight and $d_i = 1$ odd weight) and the Hasse
   reciprocity kernel $B_\ell(S)$ proving $\mathrm{rk}\,H_2 = |S| - 1 \ge 1$ for $|S| \ge 2$.

## Main declarations

* `Iwasawa.SouleChern.Finiteness.finite_unramifiedOutsideKummerCohomology_of_isUnit`,
  `Iwasawa.SouleChern.Finiteness.finite_unramifiedOutsideKummerCohomology_of_ne_zero`,
  `Iwasawa.SouleChern.Finiteness.finite_unramifiedOutsideKummerCohomology_prime_pow`.
* `Iwasawa.SouleChern.Finiteness.tfae_finite_padicInt_module`,
  `Iwasawa.SouleChern.Finiteness.finite_iff_finrank_padic_eq_zero`,
  `Iwasawa.SouleChern.Finiteness.finrank_padic_eq_zero_iff_exists_pow_smul_top_eq_bot`,
  `Iwasawa.SouleChern.Finiteness.finite_iff_exists_pow_smul_top_eq_bot`,
  `Iwasawa.SouleChern.Finiteness.infinite_iff_finrank_padic_pos`,
  `Iwasawa.SouleChern.Finiteness.surjective_baseChange_padic_of_finite_coker`,
  `Iwasawa.SouleChern.Finiteness.finrank_padic_eq_add_finrank_ker_of_finite_coker`,
  `Iwasawa.SouleChern.Finiteness.finrank_padic_le_of_finite_coker`,
  `Iwasawa.SouleChern.Finiteness.finite_ker_iff_finrank_padic_eq_of_finite_coker`.
* `Iwasawa.SouleChern.Finiteness.borelTateRank`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_odd`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_even`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_two_mul`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_two_mul_add_one`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_zero_left`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_zero_right_two_mul`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_zero_right_two_mul_add_one`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_add_succ`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_pos_of_odd`,
  `Iwasawa.SouleChern.Finiteness.borelTateRank_pos_of_complex_pos`,
  `Iwasawa.SouleChern.Finiteness.numberFieldBorelTateRank`,
  `Iwasawa.SouleChern.Finiteness.numberFieldBorelTateRank_add_succ`,
  `Iwasawa.SouleChern.Finiteness.numberFieldBorelTateRank_pos_of_odd`,
  `Iwasawa.SouleChern.Finiteness.numberFieldBorelTateRank_even_of_isTotallyReal`,
  `Iwasawa.SouleChern.Finiteness.numberFieldBorelTateRank_odd_of_isTotallyReal`,
  `Iwasawa.SouleChern.Finiteness.two_mul_numberFieldBorelTateRank_of_isTotallyComplex`,
  `Iwasawa.SouleChern.Finiteness.two_mul_numberFieldBorelTateRank_of_isCMField`.
* `Iwasawa.SouleChern.Finiteness.SouleEulerPoincareComplex`,
  `Iwasawa.SouleChern.Finiteness.SouleEulerPoincareComplex.finrank_h1_le_k1`,
  `Iwasawa.SouleChern.Finiteness.SouleEulerPoincareComplex.finrank_h2_eq_zero`,
  `Iwasawa.SouleChern.Finiteness.SouleEulerPoincareComplex.finite_h2`,
  `Iwasawa.SouleChern.Finiteness.SouleEulerPoincareComplex.finrank_h1_eq_borelTateRank`,
  `Iwasawa.SouleChern.Finiteness.SouleEulerPoincareComplex.finrank_k1_eq_borelTateRank`,
  `Iwasawa.SouleChern.Finiteness.SouleEulerPoincareComplex.finite_ker_chernMap`,
  `Iwasawa.SouleChern.Finiteness.SouleEulerPoincareComplex.bijective_baseChange_chernMap`,
  `Iwasawa.SouleChern.Finiteness.soule_h2_finite_and_h1_rank_eq`,
  `Iwasawa.SouleChern.Finiteness.totallyReal_even_weight_all_finite`,
  `Iwasawa.SouleChern.Finiteness.isTotallyReal_even_weight_all_finite`.
* `Iwasawa.SouleChern.Finiteness.padicPowTorsion`,
  `Iwasawa.SouleChern.Finiteness.mem_padicPowTorsion_iff`,
  `Iwasawa.SouleChern.Finiteness.finite_padicPowTorsion`,
  `Iwasawa.SouleChern.Finiteness.finite_quotSMulTop_padicPow`,
  `Iwasawa.SouleChern.Finiteness.bockstein_natCard_torsion_eq_index`,
  `Iwasawa.SouleChern.Finiteness.bockstein_natCard_mul_eq`,
  `Iwasawa.SouleChern.Finiteness.bockstein_index_eq_natCard_h2_of_pow_smul_eq_bot`.
* `Iwasawa.SouleChern.Finiteness.totallyRealEvenWeightComplex`,
  `Iwasawa.SouleChern.Finiteness.totallyRealEvenWeight_soule_witness`,
  `Iwasawa.SouleChern.Finiteness.oddWeightRankOneComplex`,
  `Iwasawa.SouleChern.Finiteness.oddWeightRankOne_soule_witness`,
  `Iwasawa.SouleChern.Finiteness.brauerReciprocitySum`,
  `Iwasawa.SouleChern.Finiteness.brauerReciprocitySum_apply`,
  `Iwasawa.SouleChern.Finiteness.brauerReciprocityKernel`,
  `Iwasawa.SouleChern.Finiteness.mem_brauerReciprocityKernel_iff`,
  `Iwasawa.SouleChern.Finiteness.finrank_brauerReciprocityKernel`,
  `Iwasawa.SouleChern.Finiteness.finrank_h2_weight_one_eq_card_sub_one`,
  `Iwasawa.SouleChern.Finiteness.infinite_h2_weight_one_of_two_places`,
  `Iwasawa.SouleChern.Finiteness.infinite_brauerReciprocityKernel_of_two_places`,
  `Iwasawa.SouleChern.Finiteness.weight_one_two_places_sharpness_witness`.

## References

* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295.
* W. G. Dwyer and E. M. Friedlander, *Algebraic and etale K-theory*,
  Trans. Amer. Math. Soc. **292** (1985), 247–280.
* M. Kolster, *K-theory and arithmetic*, in *Contemporary Developments in Algebraic K-Theory*,
  ICTP Lecture Notes, Vol. 15, Abdus Salam ICTP, Trieste, 2004, pp. 191–258.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Submodule
open scoped Pointwise TensorProduct

namespace PaperLib.NumberTheory.Iwasawa.SouleChern.Finiteness

/-! ### 1. Global $S$-Unramified Kummer Cohomology Finiteness -/

section KummerFiniteness

variable {F : Type*} [Field F] [NumberField F]
  {τ : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)}
  {S : Set (HeightOneSpectrum (𝓞 F))}

/-- **Finiteness of global $S$-unramified Kummer cohomology (invertible $m$).**
Over any number field $F$ and any finite set $S$ of nonzero prime ideals of $\mathcal{O}_F$, if
$m \in \mathbb{N}$ is invertible in $F$, the subgroup
`TauCeti.unramifiedOutsideKummerCohomology τ S m` of classes in $H^1(G_F, \mu_m)$ unramified
outside $S$ is finite. -/
theorem finite_unramifiedOutsideKummerCohomology_of_isUnit {m : ℕ} (hS : S.Finite)
    (hm : IsUnit (m : F)) : Finite (TauCeti.unramifiedOutsideKummerCohomology τ S m) :=
  TauCeti.finite_unramifiedOutsideKummerCohomology hS hm

/-- **Unconditional finiteness of global $S$-unramified Kummer cohomology for $m \ne 0$.**
Because every number field $F$ has characteristic zero, every nonzero integer $m \ge 1$ is
automatically a unit in $F$, so $H^1_{\mathrm{unr}\text{-}S}(G_F, \mu_m)$ is finite for every
finite set of places $S$ and every $m \ne 0$. -/
theorem finite_unramifiedOutsideKummerCohomology_of_ne_zero {m : ℕ} (hS : S.Finite) (hm : m ≠ 0) :
    Finite (TauCeti.unramifiedOutsideKummerCohomology τ S m) := by
  have hm_unit : IsUnit (m : F) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)
  exact finite_unramifiedOutsideKummerCohomology_of_isUnit hS hm_unit

/-- **Unconditional finiteness of prime-power $S$-unramified Kummer cohomology.**
For any number field $F$, any finite set of finite places $S$, any prime $\ell$, and any exponent
$n \in \mathbb{N}$, the Kummer subgroup $H^1_{\mathrm{unr}\text{-}S}(G_F, \mu_{\ell^n})$ is
finite. -/
theorem finite_unramifiedOutsideKummerCohomology_prime_pow (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
    (hS : S.Finite) : Finite (TauCeti.unramifiedOutsideKummerCohomology τ S (ℓ ^ n)) := by
  have hpow : ℓ ^ n ≠ 0 := pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero
  exact finite_unramifiedOutsideKummerCohomology_of_ne_zero hS hpow

end KummerFiniteness

/-! ### 2. Fundamental Finiteness Equivalence for Finitely Generated $\mathbb{Z}_\ell$-Modules -/

section PadicModuleFiniteness

private lemma isTorsion_padicInt_of_finite (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*} [AddCommGroup H]
    [Module ℤ_[ℓ] H] (hfin : Finite H) : Module.IsTorsion ℤ_[ℓ] H := by
  intro x
  have hnotinj : ¬ Function.Injective (fun m : ℕ ↦ (m : ℤ_[ℓ]) • x) := by
    intro hinj
    have hN : Finite ℕ := @Finite.of_injective _ _ hfin _ hinj
    exact not_finite ℕ
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨m₁, m₂, heq, hne⟩ := hnotinj
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · set d : ℕ := m₂ - m₁
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
    have hd_eq : m₁ + d = m₂ := Nat.add_sub_of_le hlt.le
    have hd_ne : (d : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    refine ⟨⟨(d : ℤ_[ℓ]), mem_nonZeroDivisors_of_ne_zero hd_ne⟩, ?_⟩
    change (d : ℤ_[ℓ]) • x = 0
    have hcast : (m₂ : ℤ_[ℓ]) = (m₁ : ℤ_[ℓ]) + (d : ℤ_[ℓ]) := by
      rw [← hd_eq, Nat.cast_add]
    rw [hcast, add_smul] at heq
    exact add_left_cancel (heq.symm.trans (add_zero _).symm)
  · exact False.elim (hne rfl)
  · set d : ℕ := m₁ - m₂
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hgt
    have hd_eq : m₂ + d = m₁ := Nat.add_sub_of_le hgt.le
    have hd_ne : (d : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    refine ⟨⟨(d : ℤ_[ℓ]), mem_nonZeroDivisors_of_ne_zero hd_ne⟩, ?_⟩
    change (d : ℤ_[ℓ]) • x = 0
    have hcast : (m₁ : ℤ_[ℓ]) = (m₂ : ℤ_[ℓ]) + (d : ℤ_[ℓ]) := by
      rw [← hd_eq, Nat.cast_add]
    rw [hcast, add_smul] at heq
    exact add_left_cancel (heq.trans (add_zero _).symm)

private lemma finrank_padic_eq_zero_of_isTorsion (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*}
    [AddCommGroup H] [Module ℤ_[ℓ] H] (htors : Module.IsTorsion ℤ_[ℓ] H) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) = 0 := by
  have hsub : Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) :=
    (TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct ℚ_[ℓ]).mp htors
  exact Module.finrank_zero_of_subsingleton

private lemma isTorsion_of_finrank_padic_eq_zero (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*}
    [AddCommGroup H] [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H]
    (hrank : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) = 0) : Module.IsTorsion ℤ_[ℓ] H := by
  have hsub : Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) := Module.finrank_zero_iff.mp hrank
  exact (TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct ℚ_[ℓ]).mpr hsub

private lemma exists_pow_smul_top_eq_bot_of_isTorsion (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*}
    [AddCommGroup H] [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H] (htors : Module.IsTorsion ℤ_[ℓ] H) :
    ∃ k : ℕ, ((ℓ : ℤ_[ℓ]) ^ k) • (⊤ : Submodule ℤ_[ℓ] H) = ⊥ := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (⊤ : Submodule ℤ_[ℓ] H)
  have hex : ∀ x : H, ∃ k : ℕ, ((ℓ : ℤ_[ℓ]) ^ k) • x = 0 := by
    intro x
    obtain ⟨⟨r, hr⟩, hrx⟩ := @htors x
    have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
    obtain ⟨u, hu⟩ := PadicInt.dvd_pow_valuation hr0
    refine ⟨r.valuation, ?_⟩
    rw [hu, mul_comm, mul_smul]
    change u • ((⟨r, hr⟩ : nonZeroDivisors ℤ_[ℓ]) • x) = 0
    rw [hrx, smul_zero]
  choose k hk using hex
  refine ⟨s.sup k, ?_⟩
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨y, _, rfl⟩ := hz
  have hy_mem : y ∈ Submodule.span ℤ_[ℓ] (s : Set H) := by
    rw [hs]
    trivial
  have hspan_le :
      Submodule.span ℤ_[ℓ] (s : Set H) ≤
        LinearMap.ker (LinearMap.lsmul ℤ_[ℓ] H ((ℓ : ℤ_[ℓ]) ^ s.sup k)) := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.lsmul_apply]
    have hle : k x ≤ s.sup k := Finset.le_sup hx
    have hsplit : s.sup k = (s.sup k - k x) + k x := (Nat.sub_add_cancel hle).symm
    rw [hsplit, pow_add, mul_smul, hk x, smul_zero]
  have hker := hspan_le hy_mem
  rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hker
  rw [Submodule.mem_bot]
  exact hker

private lemma finite_of_exists_pow_smul_top_eq_bot (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*}
    [AddCommGroup H] [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H]
    (hpow : ∃ k : ℕ, ((ℓ : ℤ_[ℓ]) ^ k) • (⊤ : Submodule ℤ_[ℓ] H) = ⊥) : Finite H := by
  classical
  obtain ⟨k, hk⟩ := hpow
  have hkill : ∀ x : H, ((ℓ : ℤ_[ℓ]) ^ k) • x = 0 := by
    intro x
    have hmem : ((ℓ : ℤ_[ℓ]) ^ k) • x ∈ ((ℓ : ℤ_[ℓ]) ^ k) • (⊤ : Submodule ℤ_[ℓ] H) :=
      Submodule.smul_mem_pointwise_smul x ((ℓ : ℤ_[ℓ]) ^ k) ⊤ trivial
    rw [hk, Submodule.mem_bot] at hmem
    exact hmem
  set I : Ideal ℤ_[ℓ] := Ideal.span {(ℓ : ℤ_[ℓ]) ^ k}
  have hp_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hpk_ne : (ℓ : ℤ_[ℓ]) ^ k ≠ 0 := pow_ne_zero k hp_ne
  have _ : Finite (ℤ_[ℓ] ⧸ I) := PadicInt.finite_quotient_span hpk_ne
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (⊤ : Submodule ℤ_[ℓ] H)
  let ψ : s → ((ℤ_[ℓ] ⧸ I) →ₗ[ℤ_[ℓ]] H) := fun g ↦
    Submodule.liftQ I (LinearMap.toSpanSingleton ℤ_[ℓ] H g.1) (by
      intro r hr
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [mul_comm, mul_smul, hkill g.1, smul_zero])
  let Φ : (s → (ℤ_[ℓ] ⧸ I)) → H := fun u ↦ ∑ g : s, ψ g (u g)
  have hsurj : Function.Surjective Φ := by
    intro y
    have hy : y ∈ Submodule.span ℤ_[ℓ] (s : Set H) := by
      rw [hs]
      trivial
    obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hy
    refine ⟨fun g ↦ Ideal.Quotient.mk I (c g.1), ?_⟩
    dsimp only [Φ, ψ]
    have hsum : (∑ g : s, c g.1 • g.1) = ∑ g ∈ s, c g • g :=
      Finset.sum_coe_sort s fun g ↦ c g • g
    refine Eq.trans ?_ (hsum.trans hc)
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact Submodule.liftQ_apply I _ (c g.1)
  exact Finite.of_surjective Φ hsurj

/-- **Four-way finiteness equivalence for finitely generated $\mathbb{Z}_\ell$-modules.**
For any prime $\ell$ and any finitely generated $\mathbb{Z}_\ell$-module $H$, the following four
conditions are equivalent:
1. $H$ is finite;
2. $\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H) = 0$;
3. $(\ell^k : \mathbb{Z}_\ell) \cdot \top = \bot$ in `Submodule ℤ_[ℓ] H` for some $k$;
4. $H$ is a torsion $\mathbb{Z}_\ell$-module. -/
theorem tfae_finite_padicInt_module (ℓ : ℕ) [Fact ℓ.Prime] (H : Type*) [AddCommGroup H]
    [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H] :
    List.TFAE
      [Finite H,
       Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) = 0,
       ∃ k : ℕ, ((ℓ : ℤ_[ℓ]) ^ k) • (⊤ : Submodule ℤ_[ℓ] H) = ⊥,
       Module.IsTorsion ℤ_[ℓ] H] := by
  tfae_have 1 → 4 := isTorsion_padicInt_of_finite ℓ
  tfae_have 4 → 2 := finrank_padic_eq_zero_of_isTorsion ℓ
  tfae_have 2 → 4 := isTorsion_of_finrank_padic_eq_zero ℓ
  tfae_have 4 → 3 := exists_pow_smul_top_eq_bot_of_isTorsion ℓ
  tfae_have 3 → 1 := finite_of_exists_pow_smul_top_eq_bot ℓ
  tfae_finish

/-- **Fundamental finiteness equivalence (`finite_iff_finrank_padic_eq_zero`).**
A finitely generated $\mathbb{Z}_\ell$-module $H$ is finite if and only if its generic fiber
$\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H$ has $\mathbb{Q}_\ell$-dimension zero. -/
theorem finite_iff_finrank_padic_eq_zero (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*} [AddCommGroup H]
    [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H] :
    Finite H ↔ Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) = 0 := by
  refine ⟨fun hfin ↦ finrank_padic_eq_zero_of_isTorsion ℓ
    (isTorsion_padicInt_of_finite ℓ hfin), ?_⟩
  intro hrank
  exact finite_of_exists_pow_smul_top_eq_bot ℓ
    (exists_pow_smul_top_eq_bot_of_isTorsion ℓ (isTorsion_of_finrank_padic_eq_zero ℓ hrank))

/-- **Generic rank vanishing iff bounded $\ell^k$-annihilation.**
For a finitely generated $\mathbb{Z}_\ell$-module $H$,
$\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H) = 0$ if and only if some power
$\ell^k$ annihilates all of $H$. -/
theorem finrank_padic_eq_zero_iff_exists_pow_smul_top_eq_bot (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*}
    [AddCommGroup H] [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H] :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) = 0 ↔
      ∃ k : ℕ, ((ℓ : ℤ_[ℓ]) ^ k) • (⊤ : Submodule ℤ_[ℓ] H) = ⊥ := by
  refine ⟨fun hrank ↦ exists_pow_smul_top_eq_bot_of_isTorsion ℓ
    (isTorsion_of_finrank_padic_eq_zero ℓ hrank), ?_⟩
  intro hpow
  exact (finite_iff_finrank_padic_eq_zero ℓ).mp (finite_of_exists_pow_smul_top_eq_bot ℓ hpow)

/-- **Finiteness iff bounded $\ell^k$-annihilation** for finitely generated
$\mathbb{Z}_\ell$-modules. -/
theorem finite_iff_exists_pow_smul_top_eq_bot (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*} [AddCommGroup H]
    [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H] :
    Finite H ↔ ∃ k : ℕ, ((ℓ : ℤ_[ℓ]) ^ k) • (⊤ : Submodule ℤ_[ℓ] H) = ⊥ :=
  (finite_iff_finrank_padic_eq_zero ℓ).trans
    (finrank_padic_eq_zero_iff_exists_pow_smul_top_eq_bot ℓ)

/-- **Infinitude criterion via positive $\mathbb{Q}_\ell$-rank.**
A finitely generated $\mathbb{Z}_\ell$-module $H$ is infinite if and only if
$0 < \dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H)$. -/
theorem infinite_iff_finrank_padic_pos (ℓ : ℕ) [Fact ℓ.Prime] {H : Type*} [AddCommGroup H]
    [Module ℤ_[ℓ] H] [Module.Finite ℤ_[ℓ] H] :
    Infinite H ↔ 0 < Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H) := by
  rw [← not_finite_iff_infinite, finite_iff_finrank_padic_eq_zero ℓ, Nat.pos_iff_ne_zero]

/-- **Surjectivity of $\mathbb{Q}_\ell$-base change under finite cokernel.**
If $f : M \toₗ[\mathbb{Z}_\ell] N$ has finite cokernel $N / \mathrm{Im}(f)$, then
`f.baseChange ℚ_[ℓ]` is surjective. -/
theorem surjective_baseChange_padic_of_finite_coker (ℓ : ℕ) [Fact ℓ.Prime] {M N : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] [AddCommGroup N] [Module ℤ_[ℓ] N]
    (f : M →ₗ[ℤ_[ℓ]] N) (hcoker : Finite (N ⧸ LinearMap.range f)) :
    Function.Surjective (f.baseChange ℚ_[ℓ]) := by
  have htors : Module.IsTorsion ℤ_[ℓ] (N ⧸ LinearMap.range f) :=
    isTorsion_padicInt_of_finite ℓ hcoker
  have hsub : Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (N ⧸ LinearMap.range f)) :=
    (TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct ℚ_[ℓ]).mp htors
  have hex : Function.Exact (f.lTensor ℚ_[ℓ]) ((LinearMap.range f).mkQ.lTensor ℚ_[ℓ]) :=
    lTensor_exact ℚ_[ℓ] (LinearMap.exact_map_mkQ_range f) (LinearMap.range f).mkQ_surjective
  rw [LinearMap.baseChange_eq_lTensor]
  intro y
  exact (hex y).mp (Subsingleton.elim _ 0)

/-- **Generic rank-nullity formula for a $\mathbb{Z}_\ell$-linear map with finite cokernel.**
If $M$ is a finitely generated $\mathbb{Z}_\ell$-module and $f : M \toₗ[\mathbb{Z}_\ell] N$ has
finite cokernel, then $\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes M) =
\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes N) +
\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes \ker f)$. -/
theorem finrank_padic_eq_add_finrank_ker_of_finite_coker (ℓ : ℕ) [Fact ℓ.Prime] {M N : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    [AddCommGroup N] [Module ℤ_[ℓ] N]
    (f : M →ₗ[ℤ_[ℓ]] N) (hcoker : Finite (N ⧸ LinearMap.range f)) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) =
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] N) +
        Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] LinearMap.ker f) := by
  have _ : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  have hsurj : Function.Surjective (f.baseChange ℚ_[ℓ]) :=
    surjective_baseChange_padic_of_finite_coker ℓ f hcoker
  have _ : Module.Finite ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] N) := Module.Finite.of_surjective _ hsurj
  have hinj_l : Function.Injective ((LinearMap.ker f).subtype.lTensor ℚ_[ℓ]) :=
    Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.ker f).subtype
      (LinearMap.ker f).injective_subtype
  have hinj : Function.Injective ((LinearMap.ker f).subtype.baseChange ℚ_[ℓ]) := by
    rwa [LinearMap.baseChange_eq_lTensor]
  have hex_l : Function.Exact ((LinearMap.ker f).subtype.lTensor ℚ_[ℓ]) (f.lTensor ℚ_[ℓ]) :=
    Module.Flat.lTensor_exact ℚ_[ℓ] (LinearMap.exact_subtype_ker_map f)
  have hex : Function.Exact ((LinearMap.ker f).subtype.baseChange ℚ_[ℓ]) (f.baseChange ℚ_[ℓ]) := by
    intro z
    simpa only [LinearMap.baseChange_eq_lTensor, Set.mem_range] using hex_l z
  have hker_eq :
      LinearMap.ker (f.baseChange ℚ_[ℓ]) =
        LinearMap.range ((LinearMap.ker f).subtype.baseChange ℚ_[ℓ]) :=
    LinearMap.exact_iff.mp hex
  let eKer : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] LinearMap.ker f) ≃ₗ[ℚ_[ℓ]] LinearMap.ker (f.baseChange ℚ_[ℓ]) :=
    (LinearEquiv.ofInjective ((LinearMap.ker f).subtype.baseChange ℚ_[ℓ]) hinj).trans
      (LinearEquiv.ofEq _ _ hker_eq.symm)
  have hker_rank :
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] LinearMap.ker f) =
        Module.finrank ℚ_[ℓ] (LinearMap.ker (f.baseChange ℚ_[ℓ])) :=
    eKer.finrank_eq
  have hrange_eq : LinearMap.range (f.baseChange ℚ_[ℓ]) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrange_rank :
      Module.finrank ℚ_[ℓ] (LinearMap.range (f.baseChange ℚ_[ℓ])) =
        Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] N) := by
    rw [hrange_eq, finrank_top]
  have hrn := (LinearMap.finrank_range_add_finrank_ker (f.baseChange ℚ_[ℓ])).symm
  rw [hrange_rank, ← hker_rank] at hrn
  exact hrn

/-- **Generic rank bound under finite cokernel.**
If $M$ is finitely generated over $\mathbb{Z}_\ell$ and $f : M \toₗ[\mathbb{Z}_\ell] N$ has finite
cokernel, then $\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes N) \le
\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes M)$. -/
theorem finrank_padic_le_of_finite_coker (ℓ : ℕ) [Fact ℓ.Prime] {M N : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    [AddCommGroup N] [Module ℤ_[ℓ] N]
    (f : M →ₗ[ℤ_[ℓ]] N) (hcoker : Finite (N ⧸ LinearMap.range f)) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] N) ≤ Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) := by
  have heq := finrank_padic_eq_add_finrank_ker_of_finite_coker ℓ f hcoker
  omega

/-- **Kernel finiteness equivalence under finite cokernel.**
For a $\mathbb{Z}_\ell$-linear map $f : M \toₗ[\mathbb{Z}_\ell] N$ from a finitely generated
$\mathbb{Z}_\ell$-module $M$ with finite cokernel, $\ker(f)$ is finite iff $M$ and $N$ have equal
$\mathbb{Q}_\ell$-ranks. -/
theorem finite_ker_iff_finrank_padic_eq_of_finite_coker (ℓ : ℕ) [Fact ℓ.Prime] {M N : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M]
    [AddCommGroup N] [Module ℤ_[ℓ] N]
    (f : M →ₗ[ℤ_[ℓ]] N) (hcoker : Finite (N ⧸ LinearMap.range f)) :
    Finite (LinearMap.ker f) ↔
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] M) = Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] N) := by
  have _ : Module.Finite ℤ_[ℓ] (LinearMap.ker f) := inferInstance
  have heq := finrank_padic_eq_add_finrank_ker_of_finite_coker ℓ f hcoker
  rw [finite_iff_finrank_padic_eq_zero ℓ]
  omega

end PadicModuleFiniteness

/-! ### 3. Borel–Tate Archimedean Signature Rank $d_i(r_1, r_2)$ -/

section BorelTateRank

/-- **Borel–Tate archimedean signature rank $d_i(r_1, r_2)$.**
At higher weight $i \ge 2$ over a number field with $r_1$ real places and $r_2$ complex places,
Borel's rank of $K_{2i-1}(\mathcal{O}_F)$ and Tate's archimedean Euler–Poincaré contribution both
equal $r_1 + r_2$ when $i$ is odd and $r_2$ when $i$ is even. -/
@[expose]
def borelTateRank (r₁ r₂ i : ℕ) : ℕ :=
  if Odd i then r₁ + r₂ else r₂

/-- At odd weight $i$, `borelTateRank r₁ r₂ i = r₁ + r₂`. -/
theorem borelTateRank_odd (r₁ r₂ : ℕ) {i : ℕ} (hi : Odd i) :
    borelTateRank r₁ r₂ i = r₁ + r₂ := by
  simp [borelTateRank, hi]

/-- At even weight $i$, `borelTateRank r₁ r₂ i = r₂`. -/
theorem borelTateRank_even (r₁ r₂ : ℕ) {i : ℕ} (hi : Even i) :
    borelTateRank r₁ r₂ i = r₂ := by
  simp [borelTateRank, Nat.not_odd_iff_even.mpr hi]

/-- Simp evaluation of `borelTateRank` at $2m$. -/
@[simp]
theorem borelTateRank_two_mul (r₁ r₂ m : ℕ) : borelTateRank r₁ r₂ (2 * m) = r₂ :=
  borelTateRank_even r₁ r₂ ⟨m, by ring⟩

/-- Simp evaluation of `borelTateRank` at $2m + 1$. -/
@[simp]
theorem borelTateRank_two_mul_add_one (r₁ r₂ m : ℕ) :
    borelTateRank r₁ r₂ (2 * m + 1) = r₁ + r₂ :=
  borelTateRank_odd r₁ r₂ ⟨m, rfl⟩

/-- When $r_1 = 0$ (totally complex / CM signature), $d_i(0, r_2) = r_2$ for all weights $i$. -/
@[simp]
theorem borelTateRank_zero_left (r₂ i : ℕ) : borelTateRank 0 r₂ i = r₂ := by
  rcases Nat.even_or_odd i with hi | hi
  · exact borelTateRank_even 0 r₂ hi
  · rw [borelTateRank_odd 0 r₂ hi, zero_add]

/-- When $r_2 = 0$ (totally real signature) and $i = 2m$ is even, $d_{2m}(r_1, 0) = 0$. -/
theorem borelTateRank_zero_right_two_mul (r₁ m : ℕ) : borelTateRank r₁ 0 (2 * m) = 0 :=
  borelTateRank_two_mul r₁ 0 m

/-- When $r_2 = 0$ (totally real signature) and $i = 2m + 1$ is odd, $d_{2m+1}(r_1, 0) = r_1$. -/
theorem borelTateRank_zero_right_two_mul_add_one (r₁ m : ℕ) :
    borelTateRank r₁ 0 (2 * m + 1) = r₁ := by
  rw [borelTateRank_two_mul_add_one, add_zero]

/-- **Consecutive-weight degree sum:** $d_i(r_1, r_2) + d_{i+1}(r_1, r_2) = r_1 + 2 r_2$. -/
theorem borelTateRank_add_succ (r₁ r₂ i : ℕ) :
    borelTateRank r₁ r₂ i + borelTateRank r₁ r₂ (i + 1) = r₁ + 2 * r₂ := by
  rcases Nat.even_or_odd i with hi | hi
  · have hi1 : Odd (i + 1) := hi.add_one
    rw [borelTateRank_even r₁ r₂ hi, borelTateRank_odd r₁ r₂ hi1]
    omega
  · have hi1 : Even (i + 1) := hi.add_one
    rw [borelTateRank_odd r₁ r₂ hi, borelTateRank_even r₁ r₂ hi1]
    omega

/-- **Positivity at odd weight** whenever $r_1 + r_2 \ge 1$. -/
theorem borelTateRank_pos_of_odd {r₁ r₂ i : ℕ} (hr : 1 ≤ r₁ + r₂) (hi : Odd i) :
    0 < borelTateRank r₁ r₂ i := by
  rw [borelTateRank_odd r₁ r₂ hi]
  omega

/-- **Positivity at all weights** whenever $r_2 \ge 1$. -/
theorem borelTateRank_pos_of_complex_pos {r₁ r₂ : ℕ} (hr₂ : 1 ≤ r₂) (i : ℕ) :
    0 < borelTateRank r₁ r₂ i := by
  rcases Nat.even_or_odd i with hi | hi
  · rw [borelTateRank_even r₁ r₂ hi]
    omega
  · rw [borelTateRank_odd r₁ r₂ hi]
    omega

/-- **Number-field Borel–Tate signature rank $d_i(F)$**, specialized to the canonical Mathlib place
counts `InfinitePlace.nrRealPlaces F` and `InfinitePlace.nrComplexPlaces F`. -/
@[expose]
def numberFieldBorelTateRank (F : Type*) [Field F] [NumberField F] (i : ℕ) : ℕ :=
  borelTateRank (InfinitePlace.nrRealPlaces F) (InfinitePlace.nrComplexPlaces F) i

/-- **Number-field consecutive-weight degree identity:**
$d_i(F) + d_{i+1}(F) = [F : \mathbb{Q}]$. -/
theorem numberFieldBorelTateRank_add_succ (F : Type*) [Field F] [NumberField F] (i : ℕ) :
    numberFieldBorelTateRank F i + numberFieldBorelTateRank F (i + 1) = Module.finrank ℚ F := by
  rw [numberFieldBorelTateRank, numberFieldBorelTateRank, borelTateRank_add_succ]
  exact InfinitePlace.card_add_two_mul_card_eq_rank F

/-- **Unconditional odd-weight positivity over any number field $F$:**
since $[F : \mathbb{Q}] = r_1(F) + 2 r_2(F) \ge 1$, every odd $i$ satisfies $d_i(F) \ge 1$. -/
theorem numberFieldBorelTateRank_pos_of_odd (F : Type*) [Field F] [NumberField F] {i : ℕ}
    (hi : Odd i) : 0 < numberFieldBorelTateRank F i := by
  have hdeg_pos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hdeg_eq := InfinitePlace.card_add_two_mul_card_eq_rank F
  have hr : 1 ≤ InfinitePlace.nrRealPlaces F + InfinitePlace.nrComplexPlaces F := by
    omega
  exact borelTateRank_pos_of_odd hr hi

/-- **Totally real even-weight vanishing:** if $F$ is totally real and $i$ is even, $d_i(F) = 0$. -/
@[simp]
theorem numberFieldBorelTateRank_even_of_isTotallyReal (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] {i : ℕ} (hi : Even i) : numberFieldBorelTateRank F i = 0 := by
  rw [numberFieldBorelTateRank, borelTateRank_even _ _ hi, IsTotallyReal.nrComplexPlaces_eq_zero]

/-- **Totally real odd-weight degree formula:** if $F$ is totally real and $i$ is odd,
$d_i(F) = [F : \mathbb{Q}]$. -/
theorem numberFieldBorelTateRank_odd_of_isTotallyReal (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] {i : ℕ} (hi : Odd i) :
    numberFieldBorelTateRank F i = Module.finrank ℚ F := by
  rw [numberFieldBorelTateRank, borelTateRank_odd _ _ hi, IsTotallyReal.nrComplexPlaces_eq_zero,
    add_zero, IsTotallyReal.finrank]

/-- **Totally complex half-degree formula:** if $F$ is totally complex,
$2 d_i(F) = [F : \mathbb{Q}]$ for every weight $i$. -/
theorem two_mul_numberFieldBorelTateRank_of_isTotallyComplex (F : Type*) [Field F] [NumberField F]
    [IsTotallyComplex F] (i : ℕ) :
    2 * numberFieldBorelTateRank F i = Module.finrank ℚ F := by
  rw [numberFieldBorelTateRank, IsTotallyComplex.nrRealPlaces_eq_zero, borelTateRank_zero_left,
    IsTotallyComplex.finrank]

/-- **CM-field half-degree formula:** for every CM number field $F$ and every weight $i$,
$2 d_i(F) = [F : \mathbb{Q}]$. -/
theorem two_mul_numberFieldBorelTateRank_of_isCMField (F : Type*) [Field F] [NumberField F]
    [IsCMField F] (i : ℕ) :
    2 * numberFieldBorelTateRank F i = Module.finrank ℚ F :=
  two_mul_numberFieldBorelTateRank_of_isTotallyComplex F i

end BorelTateRank

/-! ### 4. Soulé's Global Euler–Poincaré Finiteness Theorem and Bockstein Torsion Index -/

section SouleFinitenessAndBockstein

/-- **Soulé Euler–Poincaré Chern complex at higher weight $i \ge 2$.**
Packages finitely generated $\mathbb{Z}_\ell$-modules $K_1$ (representing
$K_{2i-1}(\mathcal{O}_{F,S}) \otimes_{\mathbb{Z}} \mathbb{Z}_\ell$), $H_1$ (representing
$H^1(G_{F,S}, \mathbb{Z}_\ell(i))$), and $H_2$ (representing $H^2(G_{F,S}, \mathbb{Z}_\ell(i))$),
together with Soulé's $\mathbb{Z}_\ell$-linear Chern class homomorphism
$\mathrm{ch}_{i,1} : K_1 \toₗ[\mathbb{Z}_\ell] H_1$, Borel's rank inequality
$\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes K_1) \le d_i(r_1, r_2)$, and Tate's global
Euler–Poincaré characteristic formula
$\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes H_1) = d_i(r_1, r_2) +
  \dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes H_2)$ valid for all $i \ge 2$. -/
structure SouleEulerPoincareComplex (ℓ r₁ r₂ i : ℕ) [Fact ℓ.Prime]
    (K₁ H₁ H₂ : Type*) [AddCommGroup K₁] [Module ℤ_[ℓ] K₁] [Module.Finite ℤ_[ℓ] K₁]
    [AddCommGroup H₁] [Module ℤ_[ℓ] H₁] [Module.Finite ℤ_[ℓ] H₁]
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂] where
  /-- Higher-weight hypothesis $i \ge 2$, ensuring $H^0(G_{F,S}, \mathbb{Q}_\ell(i)) = 0$. -/
  two_le_weight : 2 ≤ i
  /-- Soulé's first higher étale Chern map $\mathrm{ch}_{i,1} : K_1 \toₗ[\mathbb{Z}_\ell] H_1$. -/
  chernMap : K₁ →ₗ[ℤ_[ℓ]] H₁
  /-- Borel's archimedean rank bound $\mathrm{rk}_{\mathbb{Z}_\ell}(K_1) \le d_i(r_1, r_2)$. -/
  finrank_k1_le : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] K₁) ≤ borelTateRank r₁ r₂ i
  /-- Tate's global Euler–Poincaré identity $\mathrm{rk}\,H_1 = d_i + \mathrm{rk}\,H_2$. -/
  finrank_h1_eq :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₁) =
      borelTateRank r₁ r₂ i + Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂)

namespace SouleEulerPoincareComplex

variable {ℓ r₁ r₂ i : ℕ} [Fact ℓ.Prime] {K₁ H₁ H₂ : Type*}
  [AddCommGroup K₁] [Module ℤ_[ℓ] K₁] [Module.Finite ℤ_[ℓ] K₁]
  [AddCommGroup H₁] [Module ℤ_[ℓ] H₁] [Module.Finite ℤ_[ℓ] H₁]
  [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂]

/-- Under finite cokernel of $\mathrm{ch}_{i,1}$, the generic rank of $H_1$ is bounded above by the
generic rank of $K_1$, and hence by $d_i(r_1, r_2)$. -/
theorem finrank_h1_le_k1 (C : SouleEulerPoincareComplex ℓ r₁ r₂ i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₁) ≤ Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] K₁) ∧
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] K₁) ≤ borelTateRank r₁ r₂ i :=
  ⟨finrank_padic_le_of_finite_coker ℓ C.chernMap hcoker, C.finrank_k1_le⟩

/-- **Generic rank vanishing of $H^2(G_{F,S}, \mathbb{Z}_\ell(i))$:**
combining $\mathrm{rk}\,H_1 \le \mathrm{rk}\,K_1 \le d_i$ with
$\mathrm{rk}\,H_1 = d_i + \mathrm{rk}\,H_2$ in $\mathbb{N}$ forces
$\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H_2) = 0$. -/
theorem finrank_h2_eq_zero (C : SouleEulerPoincareComplex ℓ r₁ r₂ i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂) = 0 := by
  have hle := finrank_padic_le_of_finite_coker ℓ C.chernMap hcoker
  have hk1 := C.finrank_k1_le
  have hh1 := C.finrank_h1_eq
  omega

/-- **Unconditional finiteness of $H^2(G_{F,S}, \mathbb{Z}_\ell(i))$**
(Soulé 1979, Theorem 5(i)). -/
theorem finite_h2 (C : SouleEulerPoincareComplex ℓ r₁ r₂ i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) : Finite H₂ :=
  (finite_iff_finrank_padic_eq_zero ℓ).mpr (C.finrank_h2_eq_zero hcoker)

/-- **Exact generic rank of $H^1(G_{F,S}, \mathbb{Z}_\ell(i))$:**
$\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H_1) = d_i(r_1, r_2)$. -/
theorem finrank_h1_eq_borelTateRank (C : SouleEulerPoincareComplex ℓ r₁ r₂ i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₁) = borelTateRank r₁ r₂ i := by
  have hh2 := C.finrank_h2_eq_zero hcoker
  have hh1 := C.finrank_h1_eq
  omega

/-- **Exact generic rank of $K_{2i-1,\ell}$:**
$\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} K_1) = d_i(r_1, r_2)$. -/
theorem finrank_k1_eq_borelTateRank (C : SouleEulerPoincareComplex ℓ r₁ r₂ i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] K₁) = borelTateRank r₁ r₂ i := by
  have hle := finrank_padic_le_of_finite_coker ℓ C.chernMap hcoker
  have hk1 := C.finrank_k1_le
  have hh1 := C.finrank_h1_eq_borelTateRank hcoker
  omega

/-- **Finiteness of $\ker(\mathrm{ch}_{i,1})$:** once $\mathrm{coker}(\mathrm{ch}_{i,1})$ is
finite, equality of generic ranks for $K_1$ and $H_1$ forces $\ker(\mathrm{ch}_{i,1})$ to be
finite as well. -/
theorem finite_ker_chernMap (C : SouleEulerPoincareComplex ℓ r₁ r₂ i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Finite (LinearMap.ker C.chernMap) := by
  rw [finite_ker_iff_finrank_padic_eq_of_finite_coker ℓ C.chernMap hcoker]
  rw [C.finrank_k1_eq_borelTateRank hcoker, C.finrank_h1_eq_borelTateRank hcoker]

/-- **Bijectivity of the rationalized Chern map
$\mathrm{id}_{\mathbb{Q}_\ell} \otimes \mathrm{ch}_{i,1}$:** finite kernel and finite cokernel
imply that `C.chernMap.baseChange ℚ_[ℓ]` is a $\mathbb{Q}_\ell$-linear bijection. -/
theorem bijective_baseChange_chernMap (C : SouleEulerPoincareComplex ℓ r₁ r₂ i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Function.Bijective (C.chernMap.baseChange ℚ_[ℓ]) := by
  have _ : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat ℚ_[ℓ] (nonZeroDivisors ℤ_[ℓ])
  have hsurj : Function.Surjective (C.chernMap.baseChange ℚ_[ℓ]) :=
    surjective_baseChange_padic_of_finite_coker ℓ C.chernMap hcoker
  have hker_fin : Finite (LinearMap.ker C.chernMap) := C.finite_ker_chernMap hcoker
  have hker_tors : Module.IsTorsion ℤ_[ℓ] (LinearMap.ker C.chernMap) :=
    isTorsion_padicInt_of_finite ℓ hker_fin
  have hker_sub : Subsingleton (ℚ_[ℓ] ⊗[ℤ_[ℓ]] LinearMap.ker C.chernMap) :=
    (TauCeti.Module.isTorsion_iff_subsingleton_tensorProduct ℚ_[ℓ]).mp hker_tors
  have hex : Function.Exact ((LinearMap.ker C.chernMap).subtype.lTensor ℚ_[ℓ])
      (C.chernMap.lTensor ℚ_[ℓ]) :=
    Module.Flat.lTensor_exact ℚ_[ℓ] (LinearMap.exact_subtype_ker_map C.chernMap)
  refine ⟨?_, hsurj⟩
  rw [LinearMap.baseChange_eq_lTensor]
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := (hex x).mp hx
  rw [Subsingleton.elim z 0, map_zero]

end SouleEulerPoincareComplex

/-- **Soulé's main theorem (`soule_h2_finite_and_h1_rank_eq`; Soulé 1979, Thm. 5(i), p. 287;
Kolster 2004, Thm. 4.6).**
For any `SouleEulerPoincareComplex` at weight $i \ge 2$ whose Chern map $\mathrm{ch}_{i,1}$ has
finite cokernel:
1. $\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H_2) = 0$;
2. $H_2$ is unconditionally finite (`Finite H₂`);
3. $\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H_1) = d_i(r_1, r_2)$;
4. $\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} K_1) = d_i(r_1, r_2)$; and
5. $\ker(\mathrm{ch}_{i,1})$ is finite (`Finite (LinearMap.ker C.chernMap)`). -/
theorem soule_h2_finite_and_h1_rank_eq {ℓ r₁ r₂ i : ℕ} [Fact ℓ.Prime] {K₁ H₁ H₂ : Type*}
    [AddCommGroup K₁] [Module ℤ_[ℓ] K₁] [Module.Finite ℤ_[ℓ] K₁]
    [AddCommGroup H₁] [Module ℤ_[ℓ] H₁] [Module.Finite ℤ_[ℓ] H₁]
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂]
    (C : SouleEulerPoincareComplex ℓ r₁ r₂ i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂) = 0 ∧
      Finite H₂ ∧
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₁) = borelTateRank r₁ r₂ i ∧
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] K₁) = borelTateRank r₁ r₂ i ∧
      Finite (LinearMap.ker C.chernMap) :=
  ⟨C.finrank_h2_eq_zero hcoker,
   C.finite_h2 hcoker,
   C.finrank_h1_eq_borelTateRank hcoker,
   C.finrank_k1_eq_borelTateRank hcoker,
   C.finite_ker_chernMap hcoker⟩

/-- **Totally real even-weight simultaneous finiteness ($r_2 = 0$, $i = 2m \ge 2$).**
When $r_2 = 0$ and $i \ge 2$ is even, $d_i(r_1, 0) = 0$, so all three finitely generated
$\mathbb{Z}_\ell$-modules $K_1$, $H_1$, and $H_2$ are simultaneously finite. -/
theorem totallyReal_even_weight_all_finite {ℓ r₁ i : ℕ} [Fact ℓ.Prime] {K₁ H₁ H₂ : Type*}
    [AddCommGroup K₁] [Module ℤ_[ℓ] K₁] [Module.Finite ℤ_[ℓ] K₁]
    [AddCommGroup H₁] [Module ℤ_[ℓ] H₁] [Module.Finite ℤ_[ℓ] H₁]
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂]
    (hi : Even i) (C : SouleEulerPoincareComplex ℓ r₁ 0 i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Finite K₁ ∧ Finite H₁ ∧ Finite H₂ := by
  have hd0 : borelTateRank r₁ 0 i = 0 := borelTateRank_even r₁ 0 hi
  have hk1_0 : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] K₁) = 0 := by
    rw [C.finrank_k1_eq_borelTateRank hcoker, hd0]
  have hh1_0 : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₁) = 0 := by
    rw [C.finrank_h1_eq_borelTateRank hcoker, hd0]
  exact ⟨(finite_iff_finrank_padic_eq_zero ℓ).mpr hk1_0,
    (finite_iff_finrank_padic_eq_zero ℓ).mpr hh1_0,
    C.finite_h2 hcoker⟩

/-- **Number-field totally real even-weight simultaneous finiteness.**
Over any totally real number field $F$ (`[IsTotallyReal F]`) and even weight $i \ge 2$, any
`SouleEulerPoincareComplex` attached to $(r_1(F), r_2(F))$ with finite Chern cokernel has
simultaneously finite $K_1$, $H_1$, and $H_2$. -/
theorem isTotallyReal_even_weight_all_finite (F : Type*) [Field F] [NumberField F]
    [IsTotallyReal F] {ℓ i : ℕ} [Fact ℓ.Prime] {K₁ H₁ H₂ : Type*}
    [AddCommGroup K₁] [Module ℤ_[ℓ] K₁] [Module.Finite ℤ_[ℓ] K₁]
    [AddCommGroup H₁] [Module ℤ_[ℓ] H₁] [Module.Finite ℤ_[ℓ] H₁]
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂]
    (hi : Even i)
    (C : SouleEulerPoincareComplex ℓ (InfinitePlace.nrRealPlaces F)
      (InfinitePlace.nrComplexPlaces F) i K₁ H₁ H₂)
    (hcoker : Finite (H₁ ⧸ LinearMap.range C.chernMap)) :
    Finite K₁ ∧ Finite H₁ ∧ Finite H₂ := by
  have hd0 :
      borelTateRank (InfinitePlace.nrRealPlaces F) (InfinitePlace.nrComplexPlaces F) i = 0 :=
    numberFieldBorelTateRank_even_of_isTotallyReal F hi
  have hk1_0 : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] K₁) = 0 := by
    rw [C.finrank_k1_eq_borelTateRank hcoker, hd0]
  have hh1_0 : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₁) = 0 := by
    rw [C.finrank_h1_eq_borelTateRank hcoker, hd0]
  exact ⟨(finite_iff_finrank_padic_eq_zero ℓ).mpr hk1_0,
    (finite_iff_finrank_padic_eq_zero ℓ).mpr hh1_0,
    C.finite_h2 hcoker⟩

/-- **The $\ell^n$-torsion submodule $M[\ell^n]$** of a $\mathbb{Z}_\ell$-module $M$. -/
@[expose]
def padicPowTorsion (ℓ n : ℕ) [Fact ℓ.Prime] (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M] :
    Submodule ℤ_[ℓ] M :=
  LinearMap.ker (LinearMap.lsmul ℤ_[ℓ] M ((ℓ : ℤ_[ℓ]) ^ n))

/-- Membership in `padicPowTorsion ℓ n M` holds iff $(\ell^n : \mathbb{Z}_\ell) \cdot x = 0$. -/
@[simp]
theorem mem_padicPowTorsion_iff {ℓ n : ℕ} [Fact ℓ.Prime] {M : Type*} [AddCommGroup M]
    [Module ℤ_[ℓ] M] {x : M} :
    x ∈ padicPowTorsion ℓ n M ↔ ((ℓ : ℤ_[ℓ]) ^ n) • x = 0 :=
  Iff.rfl

/-- For any finitely generated $\mathbb{Z}_\ell$-module $M$ and any $n \in \mathbb{N}$, the
$\ell^n$-torsion submodule $M[\ell^n]$ is finite. -/
theorem finite_padicPowTorsion (ℓ n : ℕ) [Fact ℓ.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] : Finite (padicPowTorsion ℓ n M) := by
  have _ : Module.Finite ℤ_[ℓ] (padicPowTorsion ℓ n M) := inferInstance
  refine (finite_iff_exists_pow_smul_top_eq_bot ℓ).mpr ⟨n, ?_⟩
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_smul_pointwise_iff_exists] at hz
  obtain ⟨y, _, rfl⟩ := hz
  rw [Submodule.mem_bot]
  apply Subtype.ext
  exact y.2

/-- For any finitely generated $\mathbb{Z}_\ell$-module $M$ and any $n \in \mathbb{N}$, the
mod-$\ell^n$ coinvariant quotient $M / \ell^n M$ (`QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) M`) is finite. -/
theorem finite_quotSMulTop_padicPow (ℓ n : ℕ) [Fact ℓ.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] :
    Finite (QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) M) := by
  let Q := M ⧸ ((ℓ : ℤ_[ℓ]) ^ n) • (⊤ : Submodule ℤ_[ℓ] M)
  have _ : Module.Finite ℤ_[ℓ] Q := inferInstance
  have hfinQ : Finite Q := by
    refine (finite_iff_exists_pow_smul_top_eq_bot ℓ).mpr ⟨n, ?_⟩
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_smul_pointwise_iff_exists] at hz
    obtain ⟨q, _, rfl⟩ := hz
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul m ((ℓ : ℤ_[ℓ]) ^ n) ⊤ trivial
  exact hfinQ

/-- **Kummer–Bockstein torsion-order index formula:**
in any short exact Bockstein sequence
$0 \to H_1 / \ell^n H_1 \xrightarrow{\iota} H^1_{\bmod \ell^n} \xrightarrow{\delta}
H_2[\ell^n] \to 0$, the cardinality $|H_2[\ell^n]|$ equals the subgroup index
$[H^1_{\bmod \ell^n} : \mathrm{Im}(\iota)]$. -/
theorem bockstein_natCard_torsion_eq_index (ℓ n : ℕ) [Fact ℓ.Prime] {H₁ H₂ H₁Mod : Type*}
    [AddCommGroup H₁] [Module ℤ_[ℓ] H₁] [AddCommGroup H₂] [Module ℤ_[ℓ] H₂]
    [AddCommGroup H₁Mod] (ι : QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) H₁ →+ H₁Mod)
    (δ : H₁Mod →+ padicPowTorsion ℓ n H₂) (hex : Function.Exact ι δ)
    (hsurj : Function.Surjective δ) :
    Nat.card (padicPowTorsion ℓ n H₂) = ι.range.index := by
  have hker_eq : δ.ker = ι.range := AddMonoidHom.exact_iff.mp hex
  rw [← hker_eq, AddSubgroup.index_eq_card]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective δ hsurj).toEquiv).symm

/-- **Kummer–Bockstein finiteness and multiplicative order identity:**
for finitely generated $\mathbb{Z}_\ell$-modules $H_1, H_2$ and an exact Bockstein sequence
$0 \to H_1 / \ell^n H_1 \xrightarrow{\iota} H^1_{\bmod \ell^n} \xrightarrow{\delta}
H_2[\ell^n] \to 0$, the middle mod-$\ell^n$ cohomology group $H^1_{\bmod \ell^n}$ is finite and
$|H^1_{\bmod \ell^n}| = |H_1 / \ell^n H_1| \cdot |H_2[\ell^n]|$. -/
theorem bockstein_natCard_mul_eq (ℓ n : ℕ) [Fact ℓ.Prime] {H₁ H₂ H₁Mod : Type*}
    [AddCommGroup H₁] [Module ℤ_[ℓ] H₁] [Module.Finite ℤ_[ℓ] H₁]
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂]
    [AddCommGroup H₁Mod] (ι : QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) H₁ →+ H₁Mod)
    (δ : H₁Mod →+ padicPowTorsion ℓ n H₂) (hinj : Function.Injective ι)
    (hex : Function.Exact ι δ) (hsurj : Function.Surjective δ) :
    Finite H₁Mod ∧
      Nat.card H₁Mod =
        Nat.card (QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) H₁) * Nat.card (padicPowTorsion ℓ n H₂) := by
  have _ : Finite (QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) H₁) := finite_quotSMulTop_padicPow ℓ n H₁
  have _ : Finite (padicPowTorsion ℓ n H₂) := finite_padicPowTorsion ℓ n H₂
  have hcard_range : Nat.card ι.range = Nat.card (QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) H₁) :=
    (Nat.card_congr (Equiv.ofInjective ι hinj)).symm
  have hidx : Nat.card (padicPowTorsion ℓ n H₂) = ι.range.index :=
    bockstein_natCard_torsion_eq_index ℓ n ι δ hex hsurj
  have hmul :
      Nat.card H₁Mod =
        Nat.card (QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) H₁) * Nat.card (padicPowTorsion ℓ n H₂) := by
    rw [← AddSubgroup.card_mul_index ι.range, hcard_range, hidx]
  have hc1 : Nat.card (QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) H₁) ≠ 0 := Nat.card_pos.ne'
  have hc2 : Nat.card (padicPowTorsion ℓ n H₂) ≠ 0 := Nat.card_pos.ne'
  have hne : Nat.card H₁Mod ≠ 0 := by
    rw [hmul]
    exact mul_ne_zero hc1 hc2
  exact ⟨Nat.finite_of_card_ne_zero hne, hmul⟩

/-- **Stabilized Kummer–Bockstein index for annihilated $H_2$:**
when $(\ell^n : \mathbb{Z}_\ell) \cdot \top = \bot$ on $H_2$, $H_2$ is finite and the Bockstein
index $[H^1_{\bmod \ell^n} : \mathrm{Im}(\iota)]$ equals the full order $|H_2|$. -/
theorem bockstein_index_eq_natCard_h2_of_pow_smul_eq_bot (ℓ n : ℕ) [Fact ℓ.Prime]
    {H₁ H₂ H₁Mod : Type*} [AddCommGroup H₁] [Module ℤ_[ℓ] H₁]
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂]
    [AddCommGroup H₁Mod] (ι : QuotSMulTop ((ℓ : ℤ_[ℓ]) ^ n) H₁ →+ H₁Mod)
    (δ : H₁Mod →+ padicPowTorsion ℓ n H₂) (hex : Function.Exact ι δ)
    (hsurj : Function.Surjective δ)
    (hann : ((ℓ : ℤ_[ℓ]) ^ n) • (⊤ : Submodule ℤ_[ℓ] H₂) = ⊥) :
    Finite H₂ ∧ ι.range.index = Nat.card H₂ := by
  have hfin : Finite H₂ := (finite_iff_exists_pow_smul_top_eq_bot ℓ).mpr ⟨n, hann⟩
  have htop : padicPowTorsion ℓ n H₂ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [mem_padicPowTorsion_iff]
    have hmem : ((ℓ : ℤ_[ℓ]) ^ n) • x ∈ ((ℓ : ℤ_[ℓ]) ^ n) • (⊤ : Submodule ℤ_[ℓ] H₂) :=
      Submodule.smul_mem_pointwise_smul x ((ℓ : ℤ_[ℓ]) ^ n) ⊤ trivial
    rw [hann, Submodule.mem_bot] at hmem
    exact hmem
  have hidx := (bockstein_natCard_torsion_eq_index ℓ n ι δ hex hsurj).symm
  rw [htop] at hidx
  refine ⟨hfin, hidx.trans ?_⟩
  exact Nat.card_congr (Submodule.topEquiv (R := ℤ_[ℓ]) (M := H₂)).toEquiv

end SouleFinitenessAndBockstein

/-! ### 5. Concrete Non-Vacuity Realizations and Weight-One Sharpness -/

section ConcreteWitnessesAndSharpness

private lemma finrank_padic_quotient_span_pow_eq_zero (ℓ k : ℕ) [Fact ℓ.Prime] :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k})) = 0 := by
  have hp_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have hpk_ne : (ℓ : ℤ_[ℓ]) ^ k ≠ 0 := pow_ne_zero k hp_ne
  have hfin : Finite (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k}) := PadicInt.finite_quotient_span hpk_ne
  exact (finite_iff_finrank_padic_eq_zero ℓ).mp hfin

private lemma natCard_padic_quotient_span_pow (ℓ k : ℕ) [Fact ℓ.Prime] :
    Nat.card (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k}) = ℓ ^ k := by
  have _ : NeZero (ℓ ^ k) := ⟨pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero⟩
  rw [Nat.card_congr (PadicInt.quotientSpanPowEquivZMod (p := ℓ) k).toEquiv, Nat.card_zmod]

/-- **Producer 1 (`totallyRealEvenWeightComplex`):** concrete unconditional
`SouleEulerPoincareComplex` at signature $(r_1, 0)$ and even weight $i = 2m \ge 2$
($d_{2m}(r_1, 0) = 0$), with $K_1 = \mathbb{Z}_\ell / (\ell)$, $H_1 = \mathbb{Z}_\ell / (\ell)$,
$H_2 = \mathbb{Z}_\ell / (\ell^2)$, and $\mathrm{ch}_{2m,1} = 0$. -/
@[expose]
def totallyRealEvenWeightComplex (ℓ r₁ m : ℕ) [Fact ℓ.Prime] (hm : 1 ≤ m) :
    SouleEulerPoincareComplex ℓ r₁ 0 (2 * m)
      (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])})
      (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])})
      (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) where
  two_le_weight := by omega
  chernMap := 0
  finrank_k1_le := by
    have h1 := finrank_padic_quotient_span_pow_eq_zero ℓ 1
    rw [pow_one] at h1
    rw [h1, borelTateRank_zero_right_two_mul]
  finrank_h1_eq := by
    have h1 := finrank_padic_quotient_span_pow_eq_zero ℓ 1
    rw [pow_one] at h1
    have h2 := finrank_padic_quotient_span_pow_eq_zero ℓ 2
    rw [h1, h2, borelTateRank_zero_right_two_mul]

/-- **Verification of Producer 1 (`totallyRealEvenWeight_soule_witness`):**
`totallyRealEvenWeightComplex` has finite cokernel of order $\ell$, nontrivial finite $H_2$ of
order $\ell^2$, and simultaneously finite $K_1, H_1, H_2$. -/
private theorem totallyRealEvenWeight_soule_witness (ℓ r₁ m : ℕ) [Fact ℓ.Prime] (hm : 1 ≤ m) :
    let C := totallyRealEvenWeightComplex ℓ r₁ m hm
    Finite ((ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) ⧸ LinearMap.range C.chernMap) ∧
      Nat.card (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) = ℓ ∧
      Nat.card (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) = ℓ ^ 2 ∧
      Nontrivial (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) ∧
      Finite (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) := by
  intro C
  have hp_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have _ : Finite (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) := PadicInt.finite_quotient_span hp_ne
  have hcoker : Finite ((ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) ⧸ LinearMap.range C.chernMap) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective (LinearMap.range C.chernMap))
  have hcard1 : Nat.card (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) = ℓ := by
    simpa only [pow_one] using natCard_padic_quotient_span_pow ℓ 1
  have hcard2 : Nat.card (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) = ℓ ^ 2 :=
    natCard_padic_quotient_span_pow ℓ 2
  have hfin2 : Finite (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) := C.finite_h2 hcoker
  have hgt1 : 1 < ℓ ^ 2 := by
    have h2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
    nlinarith
  have hnontriv : Nontrivial (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) := by
    refine (@Finite.one_lt_card_iff_nontrivial _ hfin2).mp ?_
    rwa [hcard2]
  exact ⟨hcoker, hcard1, hcard2, hnontriv, hfin2⟩

/-- **Producer 2 (`oddWeightRankOneComplex`):** concrete unconditional
`SouleEulerPoincareComplex` at imaginary-quadratic signature $(0, 1)$ and odd weight
$i = 2m + 1 \ge 3$ ($d_{2m+1}(0, 1) = 1$), with $K_1 = \mathbb{Z}_\ell$, mixed free-plus-torsion
$H_1 = \mathbb{Z}_\ell \times (\mathbb{Z}_\ell / (\ell))$, nontrivial torsion
$H_2 = \mathbb{Z}_\ell / (\ell)$, and non-surjective Chern map
$\mathrm{ch}_{2m+1,1}(x) = (\ell x, 0)$. -/
@[expose]
def oddWeightRankOneComplex (ℓ m : ℕ) [Fact ℓ.Prime] (hm : 1 ≤ m) :
    SouleEulerPoincareComplex ℓ 0 1 (2 * m + 1)
      ℤ_[ℓ]
      (ℤ_[ℓ] × (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}))
      (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) where
  two_le_weight := by omega
  chernMap :=
    (LinearMap.inl ℤ_[ℓ] ℤ_[ℓ] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])})).comp
      (LinearMap.lsmul ℤ_[ℓ] ℤ_[ℓ] (ℓ : ℤ_[ℓ]))
  finrank_k1_le := by
    rw [Module.finrank_baseChange, Module.finrank_self, borelTateRank_zero_left]
  finrank_h1_eq := by
    let Q := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}
    let e : (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (ℤ_[ℓ] × Q)) ≃ₗ[ℚ_[ℓ]]
        (ℚ_[ℓ] ⊗[ℤ_[ℓ]] ℤ_[ℓ]) × (ℚ_[ℓ] ⊗[ℤ_[ℓ]] Q) :=
      TensorProduct.prodRight ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ] ℤ_[ℓ] Q
    have hq0 : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] Q) = 0 := by
      have h1 := finrank_padic_quotient_span_pow_eq_zero ℓ 1
      rwa [pow_one] at h1
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_baseChange, Module.finrank_self, hq0,
      borelTateRank_zero_left]

/-- **Verification of Producer 2 (`oddWeightRankOne_soule_witness`):**
`oddWeightRankOneComplex` has non-surjective Chern map $x \mapsto (\ell x, 0)$ with finite
cokernel, injective Chern map ($\ker = \bot$), generic $H_1$-rank $1$, and nontrivial finite $H_2$
of cardinality $\ell$. -/
private theorem oddWeightRankOne_soule_witness (ℓ m : ℕ) [Fact ℓ.Prime] (hm : 1 ≤ m) :
    let C := oddWeightRankOneComplex ℓ m hm
    Finite ((ℤ_[ℓ] × (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])})) ⧸ LinearMap.range C.chernMap) ∧
      ¬ Function.Surjective C.chernMap ∧
      LinearMap.ker C.chernMap = ⊥ ∧
      Module.finrank ℚ_[ℓ]
        (ℚ_[ℓ] ⊗[ℤ_[ℓ]] (ℤ_[ℓ] × (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}))) = 1 ∧
      Finite (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) ∧
      Nat.card (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}) = ℓ := by
  intro C
  let Q := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}
  have hcoker : Finite ((ℤ_[ℓ] × Q) ⧸ LinearMap.range C.chernMap) := by
    refine (finite_iff_exists_pow_smul_top_eq_bot ℓ).mpr ⟨1, ?_⟩
    rw [pow_one, eq_bot_iff]
    intro z hz
    rw [Submodule.mem_smul_pointwise_iff_exists] at hz
    obtain ⟨w, _, rfl⟩ := hz
    obtain ⟨⟨a, q⟩, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range C.chernMap) w
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Submodule.mem_bot, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨a, ?_⟩
    have hqb : (ℓ : ℤ_[ℓ]) • (Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])}) b) = 0 := by
      change Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ])}) ((ℓ : ℤ_[ℓ]) * b) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨b, rfl⟩
    ext
    · rfl
    · exact hqb.symm
  have hnotsurj : ¬ Function.Surjective C.chernMap := by
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj (1, 0)
    have hx1 : (ℓ : ℤ_[ℓ]) * x = 1 := congrArg Prod.fst hx
    exact (PadicInt.irreducible_p (p := ℓ)).not_isUnit (.of_mul_eq_one x hx1)
  have hker_bot : LinearMap.ker C.chernMap = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have hx1 : (ℓ : ℤ_[ℓ]) * x = 0 := congrArg Prod.fst hx
    have hp_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
    rw [Submodule.mem_bot]
    exact (mul_eq_zero.mp hx1).resolve_left hp_ne
  obtain ⟨_, hfin2, hrank1, _, _⟩ := soule_h2_finite_and_h1_rank_eq C hcoker
  rw [borelTateRank_zero_left] at hrank1
  have hcard : Nat.card Q = ℓ := by
    simpa only [Q, pow_one] using natCard_padic_quotient_span_pow ℓ 1
  exact ⟨hcoker, hnotsurj, hker_bot, hrank1, hfin2, hcard⟩

/-- **Hasse reciprocity invariant-sum map** $\Sigma_S : \mathbb{Z}_\ell^S \toₗ[\mathbb{Z}_\ell]
\mathbb{Z}_\ell$ sending $(a_v)_{v \in S}$ to $\sum_{v \in S} a_v$. -/
@[expose]
def brauerReciprocitySum (ℓ : ℕ) [Fact ℓ.Prime] {P : Type*} (S : Finset P) :
    (S → ℤ_[ℓ]) →ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
  ∑ v : S, LinearMap.proj v

/-- Evaluation of `brauerReciprocitySum` as a sum over $v \in S$. -/
@[simp]
theorem brauerReciprocitySum_apply (ℓ : ℕ) [Fact ℓ.Prime] {P : Type*} (S : Finset P)
    (f : S → ℤ_[ℓ]) : brauerReciprocitySum ℓ S f = ∑ v : S, f v := by
  simp [brauerReciprocitySum]

/-- **Brauer–Hasse–Noether reciprocity kernel $B_\ell(S)$:**
the trace-zero hyperplane $\ker(\Sigma_S : \mathbb{Z}_\ell^S \to \mathbb{Z}_\ell)$, which receives
the surjective local-invariant homomorphism from $H^2(G_{F,S}, \mathbb{Z}_\ell(1))$ at weight
$i = 1$. -/
@[expose]
def brauerReciprocityKernel (ℓ : ℕ) [Fact ℓ.Prime] {P : Type*} (S : Finset P) :
    Submodule ℤ_[ℓ] (S → ℤ_[ℓ]) :=
  LinearMap.ker (brauerReciprocitySum ℓ S)

/-- Membership in `brauerReciprocityKernel ℓ S` holds iff $\sum_{v \in S} f(v) = 0$. -/
@[simp]
theorem mem_brauerReciprocityKernel_iff (ℓ : ℕ) [Fact ℓ.Prime] {P : Type*} (S : Finset P)
    {f : S → ℤ_[ℓ]} : f ∈ brauerReciprocityKernel ℓ S ↔ ∑ v : S, f v = 0 := by
  rw [brauerReciprocityKernel, LinearMap.mem_ker, brauerReciprocitySum_apply]

/-- **Generic rank of $B_\ell(S)$:** whenever $1 \le |S|$,
$\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} B_\ell(S)) = |S| - 1$. -/
theorem finrank_brauerReciprocityKernel (ℓ : ℕ) [Fact ℓ.Prime] {P : Type*} {S : Finset P}
    (hS : 1 ≤ S.card) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] brauerReciprocityKernel ℓ S) = S.card - 1 := by
  classical
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hS
  let v₀ : S := ⟨p₀, hp₀⟩
  have hsurj : Function.Surjective (brauerReciprocitySum ℓ S) := by
    intro c
    refine ⟨(Pi.single v₀ c : S → ℤ_[ℓ]), ?_⟩
    simp [brauerReciprocitySum_apply, Pi.single_apply]
  have hrange_top : LinearMap.range (brauerReciprocitySum ℓ S) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hcoker : Finite (ℤ_[ℓ] ⧸ LinearMap.range (brauerReciprocitySum ℓ S)) := by
    rw [hrange_top]
    infer_instance
  have hrn := finrank_padic_eq_add_finrank_ker_of_finite_coker ℓ (brauerReciprocitySum ℓ S) hcoker
  rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Module.finrank_baseChange, Module.finrank_self] at hrn
  change S.card = 1 + Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] brauerReciprocityKernel ℓ S) at hrn
  omega

/-- **Exact Brauer–Kummer rank $|S| - 1$ at weight $i = 1$:**
if $H_2$ is a finitely generated $\mathbb{Z}_\ell$-module admitting a local-invariant homomorphism
`inv : H₂ →ₗ[ℤ_[ℓ]] brauerReciprocityKernel ℓ S` with finite cokernel and $\mathbb{Z}_\ell$-torsion
kernel, then $\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H_2) = |S| - 1$
whenever $1 \le |S|$. -/
theorem finrank_h2_weight_one_eq_card_sub_one (ℓ : ℕ) [Fact ℓ.Prime] {P H₂ : Type*}
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂] {S : Finset P}
    (hS : 1 ≤ S.card) (inv : H₂ →ₗ[ℤ_[ℓ]] brauerReciprocityKernel ℓ S)
    (hcoker : Finite (brauerReciprocityKernel ℓ S ⧸ LinearMap.range inv))
    (hker : Module.IsTorsion ℤ_[ℓ] (LinearMap.ker inv)) :
    Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂) = S.card - 1 := by
  have _ : Module.Finite ℤ_[ℓ] (brauerReciprocityKernel ℓ S) := inferInstance
  have hrn := finrank_padic_eq_add_finrank_ker_of_finite_coker ℓ inv hcoker
  have hk0 : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] LinearMap.ker inv) = 0 :=
    finrank_padic_eq_zero_of_isTorsion ℓ hker
  rw [hk0, add_zero, finrank_brauerReciprocityKernel ℓ hS] at hrn
  exact hrn

/-- **Sharpness at weight $i = 1$ (`infinite_h2_weight_one_of_two_places`).**
Whenever $|S| \ge 2$ and a finitely generated $\mathbb{Z}_\ell$-module $H_2$ maps to the Hasse
reciprocity kernel $B_\ell(S)$ with finite cokernel (in particular, via any surjective
Brauer–Kummer invariant sequence $0 \to H_{2,\mathrm{tors}} \to H_2 \to B_\ell(S) \to 0$), we have
$\dim_{\mathbb{Q}_\ell}(\mathbb{Q}_\ell \otimes_{\mathbb{Z}_\ell} H_2) \ge |S| - 1 \ge 1$, and
consequently $H_2$ is **infinite** (`Infinite H₂`), proving that the hypothesis $i \ge 2$ in
Soulé's $H^2$-finiteness theorem cannot be relaxed to $i = 1$. -/
theorem infinite_h2_weight_one_of_two_places (ℓ : ℕ) [Fact ℓ.Prime] {P H₂ : Type*}
    [AddCommGroup H₂] [Module ℤ_[ℓ] H₂] [Module.Finite ℤ_[ℓ] H₂] {S : Finset P}
    (hS : 2 ≤ S.card) (inv : H₂ →ₗ[ℤ_[ℓ]] brauerReciprocityKernel ℓ S)
    (hcoker : Finite (brauerReciprocityKernel ℓ S ⧸ LinearMap.range inv)) :
    S.card - 1 ≤ Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂) ∧
      1 ≤ Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂) ∧
      Infinite H₂ := by
  have hS1 : 1 ≤ S.card := by omega
  have hle := finrank_padic_le_of_finite_coker ℓ inv hcoker
  rw [finrank_brauerReciprocityKernel ℓ hS1] at hle
  have hpos : 1 ≤ Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂) := by omega
  exact ⟨hle, hpos, (infinite_iff_finrank_padic_pos ℓ).mpr hpos⟩

/-- Unconditional infinitude of `brauerReciprocityKernel ℓ S` itself whenever $|S| \ge 2$. -/
theorem infinite_brauerReciprocityKernel_of_two_places (ℓ : ℕ) [Fact ℓ.Prime] {P : Type*}
    {S : Finset P} (hS : 2 ≤ S.card) : Infinite (brauerReciprocityKernel ℓ S) := by
  have _ : Module.Finite ℤ_[ℓ] (brauerReciprocityKernel ℓ S) := inferInstance
  have hcoker :
      Finite (brauerReciprocityKernel ℓ S ⧸
        LinearMap.range (LinearMap.id : brauerReciprocityKernel ℓ S →ₗ[ℤ_[ℓ]] _)) := by
    rw [LinearMap.range_id]
    infer_instance
  exact (infinite_h2_weight_one_of_two_places ℓ hS LinearMap.id hcoker).2.2

/-- **Concrete two-place weight-one sharpness witness (`S = {0, 1}`):**
the finitely generated $\mathbb{Z}_\ell$-module
$H_{2,\mathrm{model}} = (\mathbb{Z}_\ell / (\ell)) \times B_\ell(\{0, 1\})$ has nontrivial
$\ell$-torsion kernel of cardinality $\ell$, surjective local-invariant projection onto
$B_\ell(\{0, 1\})$, generic $\mathbb{Q}_\ell$-rank $1$, and is unconditionally `Infinite`. -/
private theorem weight_one_two_places_sharpness_witness (ℓ : ℕ) [Fact ℓ.Prime] :
    let S : Finset ℕ := {0, 1}
    let T := ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ])}
    let H₂ := T × brauerReciprocityKernel ℓ S
    S.card = 2 ∧
      Function.Surjective (LinearMap.snd ℤ_[ℓ] T (brauerReciprocityKernel ℓ S)) ∧
      Module.IsTorsion ℤ_[ℓ]
        (LinearMap.ker (LinearMap.snd ℤ_[ℓ] T (brauerReciprocityKernel ℓ S))) ∧
      Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂) = 1 ∧
      Infinite H₂ := by
  intro S T H₂
  have _ : Module.Finite ℤ_[ℓ] (brauerReciprocityKernel ℓ S) := inferInstance
  have _ : Module.Finite ℤ_[ℓ] H₂ := inferInstance
  have hcard : S.card = 2 := by decide
  have hS2 : 2 ≤ S.card := by omega
  have hS1 : 1 ≤ S.card := by omega
  let inv := LinearMap.snd ℤ_[ℓ] T (brauerReciprocityKernel ℓ S)
  have hsurj : Function.Surjective inv := Prod.snd_surjective
  have hcoker : Finite (brauerReciprocityKernel ℓ S ⧸ LinearMap.range inv) := by
    rw [LinearMap.range_eq_top.mpr hsurj]
    infer_instance
  have hp_ne : (ℓ : ℤ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have _ : Finite T := PadicInt.finite_quotient_span hp_ne
  have hker_eq : LinearMap.ker inv = LinearMap.range (LinearMap.inl ℤ_[ℓ] T _) :=
    LinearMap.ker_snd ℤ_[ℓ] T (brauerReciprocityKernel ℓ S)
  have hfin_ker : Finite (LinearMap.ker inv) := by
    rw [hker_eq]
    exact Set.finite_range (LinearMap.inl ℤ_[ℓ] T (brauerReciprocityKernel ℓ S))
  have htors_ker : Module.IsTorsion ℤ_[ℓ] (LinearMap.ker inv) :=
    isTorsion_padicInt_of_finite ℓ hfin_ker
  have hrank : Module.finrank ℚ_[ℓ] (ℚ_[ℓ] ⊗[ℤ_[ℓ]] H₂) = 1 := by
    have hr := finrank_h2_weight_one_eq_card_sub_one ℓ hS1 inv hcoker htors_ker
    rwa [hcard] at hr
  exact ⟨hcard, hsurj, htors_ker, hrank,
    (infinite_h2_weight_one_of_two_places ℓ hS2 inv hcoker).2.2⟩

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChern.Finiteness

end
