module

import TauCeti.RingTheory.Norm.Cokernel
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.CoinvariantNormQuotient

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.NumberTheory.Basic
import Mathlib.NumberTheory.Multiplicity
import TauCeti.Algebra.Module.Torsion.EulerQuotient
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.VerticalBlock
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.PowerSeries.Evaluation
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Weierstrass Twisted Coinvariant Growth and Uniform Pseudo-Isomorphism Bounds

Building on `EtaleCohomology.TowerDescent.CoinvariantNormQuotient`, this module analyzes twisted
coinvariant quotients $M / \theta_{p, n, c} M$ across elementary vertical and horizontal
Weierstrass blocks over $\Lambda = \mathcal{O}\llbracket X \rrbracket$, proves $\theta$-independent
kernel-cokernel cardinality bounds across pseudo-isomorphisms, and constructs concrete
realizations and cyclotomic sharpness counterexamples over $\mathbb{Z}_3\llbracket X \rrbracket$:

1. **Vertical Weierstrass blocks**: on $V_m = \mathcal{O}\llbracket X \rrbracket / (\varpi^m)$,
   multiplication by $\theta_{p, n, u}$ ($u \in \mathcal{O}^\times$, $u - 1 \in \mathfrak{m}$) has
   trivial kernel and finite cokernel of exact cardinality $q^{m p^n}$.
2. **Horizontal Weierstrass blocks and twisted asymptotic growth**: on
   $H = \mathcal{O}\llbracket X \rrbracket / (F)$ for distinguished $F \in \mathcal{O}[X]$ of
   degree $d$, finiteness of $H / \theta H$, injectivity $H[\theta] = 0$, and nonvanishing norm
   $N_{H/\mathcal{O}}(\overline{\theta}) \neq 0$ are equivalent. When $\alpha - 1 \in \mathfrak{m}$
   and $n \ge n_0 > d e$, $\lvert H / \theta_{p, n, \alpha^{p^n}} H \rvert =
   \lvert H / \theta_{p, n_0, \alpha^{p^{n_0}}} H \rvert \cdot q^{e d (n - n_0)}$.
3. **Uniform kernel-cokernel and pseudo-isomorphism bounds**: for any $R$-linear map $f : M \to N$
   with finite kernel and finite cokernel (including any pseudo-isomorphism of
   $\mathcal{O}\llbracket X \rrbracket$-modules), $\lvert N / \theta N \rvert \le
   \lvert \mathrm{coker}\, f \rvert \cdot \lvert M / \theta M \rvert$ and
   $\lvert M / \theta M \rvert \le \lvert \ker f \rvert \cdot \lvert \mathrm{coker}\, f \rvert
   \cdot \lvert N / \theta N \rvert$ uniformly in $\theta$, sharpening to
   $\lvert \ker f \rvert \cdot \lvert N / \theta N \rvert$ when $N[\theta]$ is finite.
4. **Explicit $\mathbb{Z}_3\llbracket X \rrbracket$ realizations and sharpness**: exact evaluations
   on the vertical block $\mathbb{Z}_3\llbracket X \rrbracket / (9)$, the linear horizontal block
   $\mathbb{Z}_3\llbracket X \rrbracket / (X - 3)$, and the degree-$2$ Eisenstein block
   $\mathbb{Z}_3\llbracket X \rrbracket / (X^2 + 3X + 3)$ at $\alpha = 4$, contrasted with
   untwisted cyclotomic failure at $c = 1$ on $\mathbb{Z}_3\llbracket X \rrbracket / (X^2 + 3X + 3)$
   and $\mathbb{Z}_3\llbracket X \rrbracket / (X)$.

## Main declarations

* `EtaleCohomology.TowerDescent.torsionBy_twistedOmegaSeries_quotient_span_C_pow_eq_bot`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_twistedOmegaSeries_quotient_span_C_pow`,
  `EtaleCohomology.TowerDescent.finite_quotSMulTop_twistedOmegaSeries_quotient_span_C_pow`.
* `EtaleCohomology.TowerDescent.finite_quotSMulTop_weierstrass_iff_torsionBy_eq_bot`,
  `EtaleCohomology.TowerDescent.finite_quotSMulTop_weierstrass_iff_norm_ne_zero`,
  `EtaleCohomology.TowerDescent.norm_mk_twistedOmegaSeries_eq_resultant`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_twistedNuSeries_quotient_span`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_twistedOmegaSeries_quotient_span`.
* `EtaleCohomology.TowerDescent.finite_quotSMulTop_iff_of_finite_ker_coker`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_target_le_of_finite_ker_coker`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_source_le_of_finite_ker_coker`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_source_le_of_finite_torsionBy`,
  `EtaleCohomology.TowerDescent.isPseudoIsomorphism_quotSMulTop_uniform_bounds`.
* `EtaleCohomology.TowerDescent.padicInt_three_vertical_twisted_coinvariant`,
  `EtaleCohomology.TowerDescent.padicInt_three_linear_twisted_coinvariant`,
  `EtaleCohomology.TowerDescent.padicInt_three_eisenstein_quadratic_twisted_coinvariant`,
  `EtaleCohomology.TowerDescent.padicInt_three_augmentation_untwisted_vs_twisted`.

## References

* C. Soulé (1999), *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517**,
  209–221, Lemma 1.4 and Theorem 2.1.
* J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed.,
  Springer, Chapter V (§5.3, Theorem 5.3.10) and Chapter XI (Proposition 11.1.4, Theorem 11.1.8).
-/

@[expose] public section

open IsLocalRing Polynomial PowerSeries
open scoped Pointwise Polynomial PowerSeries

namespace EtaleCohomology.TowerDescent

private lemma natCast_mem_maximalIdeal_of_charP (p : ℕ) (O : Type*) [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) p] : (p : O) ∈ maximalIdeal O := by
  rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]

private lemma natCast_mem_jacobson_bot_of_charP (p : ℕ) (O : Type*) [CommRing O] [IsLocalRing O]
    [CharP (ResidueField O) p] : (p : O) ∈ (⊥ : Ideal O).jacobson := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact natCast_mem_maximalIdeal_of_charP p O

private lemma natCard_quotient_span_dvr_of_ne_zero' {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] {δ : O} (hδ : δ ≠ 0) :
    ∃ v : ℕ, IsDiscreteValuationRing.addVal O δ = v ∧
      Nat.card (O ⧸ Ideal.span {δ}) = Nat.card (ResidueField O) ^ v := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨v, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hδ hϖ
  refine ⟨v, IsDiscreteValuationRing.addVal_def' u hϖ v, ?_⟩
  rw [Ideal.span_singleton_mul_left_unit u.isUnit, ← Ideal.span_singleton_pow,
    ← hϖ.maximalIdeal_eq, TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow]

/-! ### 1. Vertical Weierstrass Block Twisted Coinvariants -/

section VerticalWeierstrassBlocks

/-- For `u ∈ Oˣ` over a local ring `O` with `p` prime, `twistedOmegaSeries p n u` has nonzero
reduction modulo `maximalIdeal O`. -/
theorem residue_map_twistedOmegaSeries_ne_zero {O : Type*} [CommRing O] [IsLocalRing O]
    (p : ℕ) [Fact p.Prime] (n : ℕ) (u : Oˣ) :
    (twistedOmegaSeries p n (u : O)).map (IsLocalRing.residue O) ≠ 0 := by
  intro h0
  have hc := congrArg (PowerSeries.coeff (p ^ n)) h0
  rw [PowerSeries.coeff_map, map_zero, twistedOmegaSeries_def, twistedOmegaPoly_unit_eq_mul_C,
    mul_comm, Polynomial.coeff_coe, Polynomial.coeff_C_mul,
    ← natDegree_twistedOmegaDistinguishedPoly p n u,
    (monic_twistedOmegaDistinguishedPoly p n u).coeff_natDegree, mul_one] at hc
  exact (u.isUnit.map (IsLocalRing.residue O)).ne_zero hc

/-- **Vertical Weierstrass block injectivity:** for a uniformiser `ϖ` and unit `u ∈ Oˣ`,
`twistedOmegaSeries p n u` acts with trivial kernel on `O⟦X⟧ ⧸ (C (ϖ ^ m))`. -/
theorem torsionBy_twistedOmegaSeries_quotient_span_C_pow_eq_bot {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] {ϖ : O} (hϖ : Irreducible ϖ)
    (m n : ℕ) (u : Oˣ) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m)})
      (twistedOmegaSeries p n (u : O)) = ⊥ :=
  PowerSeries.torsionBy_quotient_span_C_pow_eq_bot hϖ.prime
    (residue_map_twistedOmegaSeries_ne_zero p n u) m

/-- **Vertical Weierstrass block exact cardinality:** for `u ∈ Oˣ` with `u - 1 ∈ 𝔪`,
`Nat.card ((O⟦X⟧ ⧸ (C (ϖ ^ m))) / θ_{p, n, u}) = q ^ (m * p ^ n)`. -/
theorem natCard_quotSMulTop_twistedOmegaSeries_quotient_span_C_pow {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] {ϖ : O} (hϖ : Irreducible ϖ)
    (m n : ℕ) {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) :
    Nat.card (QuotSMulTop (twistedOmegaSeries p n (u : O))
      (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m)})) =
      Nat.card (ResidueField O) ^ (m * p ^ n) := by
  have H := isWeierstrassFactorizationAt_twistedOmegaSeries
    (natCast_mem_maximalIdeal_of_charP p O) n hu
  rw [TauCeti.Iwasawa.natCard_quotSMulTop_quotient_span_C_pow hϖ H m,
    natDegree_twistedOmegaDistinguishedPoly p n u]

/-- **Vertical Weierstrass block finiteness:** when the residue field of `O` is finite and
`u - 1 ∈ 𝔪`, `(O⟦X⟧ ⧸ (C (ϖ ^ m))) / θ_{p, n, u}` is finite. -/
theorem finite_quotSMulTop_twistedOmegaSeries_quotient_span_C_pow {O : Type*} [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [Finite (ResidueField O)] {p : ℕ} [Fact p.Prime] [CharP (ResidueField O) p] {ϖ : O}
    (hϖ : Irreducible ϖ) (m n : ℕ) {u : Oˣ} (hu : (u : O) - 1 ∈ maximalIdeal O) :
    Finite (QuotSMulTop (twistedOmegaSeries p n (u : O))
      (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m)})) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_quotSMulTop_twistedOmegaSeries_quotient_span_C_pow hϖ m n hu]
  exact pow_ne_zero _ Nat.card_pos.ne'

/-- Specialization of vertical block twisted coinvariant cardinality to `ℤ_[p]⟦X⟧ ⧸ (p ^ m)`. -/
theorem natCard_quotSMulTop_twistedOmegaSeries_quotient_span_p_pow_padicInt {p : ℕ} [Fact p.Prime]
    (m n : ℕ) {u : ℤ_[p]ˣ} (hu : (u : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p]) :
    Nat.card (QuotSMulTop (twistedOmegaSeries p n (u : ℤ_[p]))
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((p : ℤ_[p]) ^ m)})) = p ^ (m * p ^ n) := by
  rw [natCard_quotSMulTop_twistedOmegaSeries_quotient_span_C_pow PadicInt.irreducible_p m n hu,
    PadicInt.card_residueField]

end VerticalWeierstrassBlocks

/-! ### 2. Horizontal Weierstrass Block Finiteness and Twisted Asymptotic Growth -/

section HorizontalWeierstrassTwistedGrowth

section EquivalenceAndResultant

/-- **Finiteness–injectivity equivalence on horizontal Weierstrass blocks `O⟦X⟧ ⧸ (F)`.** -/
theorem finite_quotSMulTop_weierstrass_iff_torsionBy_eq_bot {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    {F : O[X]} (hF : F.IsDistinguishedAt (maximalIdeal O)) (θ : O⟦X⟧) :
    Finite (QuotSMulTop θ (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})) ↔
      Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)}) θ = ⊥ := by
  have H := hF.isWeierstrassFactorizationAt
  rw [H.finite_quotSMulTop_iff, H.torsionBy_eq_bot_iff]

/-- **Finiteness–norm equivalence on horizontal Weierstrass blocks `O⟦X⟧ ⧸ (F)`.** -/
theorem finite_quotSMulTop_weierstrass_iff_norm_ne_zero {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    {F : O[X]} (hF : F.IsDistinguishedAt (maximalIdeal O)) (θ : O⟦X⟧) :
    Finite (QuotSMulTop θ (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})) ↔
      Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)}) θ) ≠ 0 :=
  hF.isWeierstrassFactorizationAt.finite_quotSMulTop_iff θ

/-- **Exact valuation cardinality of horizontal Weierstrass coinvariants.** -/
theorem exists_natCard_quotSMulTop_weierstrass_of_finite {O : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
    {F : O[X]} (hF : F.IsDistinguishedAt (maximalIdeal O)) {θ : O⟦X⟧}
    (hfin : Finite (QuotSMulTop θ (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)}))) :
    ∃ v : ℕ,
      IsDiscreteValuationRing.addVal O
        (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)}) θ)) = v ∧
      Nat.card (QuotSMulTop θ (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})) =
        Nat.card (ResidueField O) ^ v := by
  have H := hF.isWeierstrassFactorizationAt
  have hδ : Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)}) θ) ≠ 0 :=
    (H.finite_quotSMulTop_iff θ).mp hfin
  obtain ⟨v, hv_val, hv_card⟩ := natCard_quotient_span_dvr_of_ne_zero' hδ
  refine ⟨v, hv_val, ?_⟩
  rw [H.natCard_quotSMulTop hδ, hv_card]

/-- On `O⟦X⟧ ⧸ (F)`, the `O`-norm of `twistedOmegaSeries p n c` equals
`Res(F, twistedOmegaPoly p n c)`. -/
theorem norm_mk_twistedOmegaSeries_eq_resultant {O : Type*} [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) (p : ℕ) (n : ℕ) (c : O) :
    Algebra.norm O
      (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)}) (twistedOmegaSeries p n c)) =
      F.resultant (twistedOmegaPoly p n c) :=
  hF.isWeierstrassFactorizationAt.norm_mk_coe_eq_resultant (twistedOmegaPoly p n c)

/-- On `O⟦X⟧ ⧸ (F)`, the `O`-norm of `twistedNuSeries p m n α` equals
`Res(F, twistedNuPoly p m n α)`. -/
theorem norm_mk_twistedNuSeries_eq_resultant {O : Type*} [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) (p : ℕ) (m n : ℕ) (α : O) :
    Algebra.norm O
      (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)}) (twistedNuSeries p m n α)) =
      F.resultant (twistedNuPoly p m n α) :=
  hF.isWeierstrassFactorizationAt.norm_mk_coe_eq_resultant (twistedNuPoly p m n α)

end EquivalenceAndResultant

section TwistedCyclotomicEvaluation

private lemma natCast_dvd_pow_sub_one_of_sub_one_mem {O : Type*} [CommRing O] {I : Ideal O}
    {p e : ℕ} [hp : Fact p.Prime] (hI : I ^ e ≤ Ideal.span {(p : O)}) {α : O}
    (hα : α - 1 ∈ I) {k : ℕ} (hek : e ≤ k) :
    (p : O) ∣ α ^ (p ^ k) - 1 := by
  set z : O := α - 1
  have hz_mem : z ^ e ∈ Ideal.span {(p : O)} := hI (Ideal.pow_mem_pow hα e)
  rw [Ideal.mem_span_singleton] at hz_mem
  have hz_pk : (p : O) ∣ z ^ (p ^ k) :=
    hz_mem.trans (pow_dvd_pow z (hek.trans (Nat.lt_pow_self hp.out.one_lt).le))
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (1 : O) z k
  have hα_eq : α = 1 + z := by
    simp only [z]
    ring
  have hsub : (1 + z) ^ (p ^ k) - 1 = z ^ (p ^ k) + (p : O) * (z * r) := by
    rw [hr]
    ring
  rw [hα_eq, hsub]
  exact dvd_add hz_pk (dvd_mul_right _ _)

private lemma sq_dvd_aeval_cyclotomic_prime_pow_comp_twisted_sub {O : Type*} [CommRing O]
    {I : Ideal O} {F : O[X]} {p e : ℕ} [hp : Fact p.Prime] (hF : F.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) {α : O} (hα : α - 1 ∈ I)
    {S : Type*} [CommRing S] [Algebra O S] {t : S} (ht : Polynomial.aeval t F = 0)
    {j : ℕ} (hj : F.natDegree * e < j) :
    (p : S) ^ 2 ∣
      Polynomial.aeval t
        ((Polynomial.cyclotomic (p ^ (j + 1)) O).comp (Polynomial.C α * (1 + Polynomial.X))) -
      (p : S) := by
  rcases Nat.eq_zero_or_pos F.natDegree with hd0 | hd_pos
  · have hF1 : F = 1 := Polynomial.eq_one_of_monic_natDegree_zero hF.monic hd0
    rw [hF1, map_one] at ht
    have hsub : Subsingleton S := subsingleton_of_zero_eq_one ht.symm
    exact ⟨0, Subsingleton.elim _ _⟩
  · set k := F.natDegree * e
    have hek : e ≤ k := Nat.le_mul_of_pos_left e hd_pos
    have hα_dvd : (p : S) ∣ (algebraMap O S α) ^ (p ^ k) - 1 := by
      have hm := map_dvd (algebraMap O S) (natCast_dvd_pow_sub_one_of_sub_one_mem hI hα hek)
      rwa [map_natCast, map_sub, map_pow, map_one] at hm
    have ht_pow : (p : S) ∣ t ^ (p ^ k) :=
      (hF.natCast_dvd_pow_of_aeval_eq_zero hI ht).trans
        (pow_dvd_pow t (Nat.lt_pow_self hp.out.one_lt).le)
    have ht_dvd : (p : S) ∣ (1 + t) ^ (p ^ k) - 1 := by
      obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out (1 : S) t k
      have hring : (1 : S) ^ (p ^ k) + t ^ (p ^ k) + (p : S) * 1 * t * r - 1 =
          t ^ (p ^ k) + (p : S) * (t * r) := by ring
      rw [hr, hring]
      exact dvd_add ht_pow (dvd_mul_right _ _)
    set y : S := algebraMap O S α * (1 + t)
    have hy_k : (p : S) ∣ y ^ (p ^ k) - 1 := by
      have htele : y ^ (p ^ k) - 1 =
          ((algebraMap O S α) ^ (p ^ k) - 1) * (1 + t) ^ (p ^ k) + ((1 + t) ^ (p ^ k) - 1) := by
        simp only [y, mul_pow]
        ring
      rw [htele]
      exact dvd_add (dvd_mul_of_dvd_left hα_dvd _) ht_dvd
    have hy_j : (p : S) ^ 2 ∣ y ^ (p ^ j) - 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
      have hpow := dvd_sub_pow_of_dvd_sub hy_k (m + 1)
      have hkm : k + (m + 1) = k + m + 1 := by omega
      rw [one_pow, ← pow_mul, ← pow_add, hkm] at hpow
      exact (pow_dvd_pow (p : S) (by omega)).trans hpow
    have haeval : Polynomial.aeval t
        ((Polynomial.cyclotomic (p ^ (j + 1)) O).comp (Polynomial.C α * (1 + Polynomial.X))) -
        (p : S) =
        ∑ i ∈ Finset.range p, ((y ^ (p ^ j)) ^ i - 1) := by
      rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, map_add, map_one, Polynomial.aeval_X]
      change Polynomial.aeval y (Polynomial.cyclotomic (p ^ (j + 1)) O) - (p : S) = _
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp.out, map_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, nsmul_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_pow, map_pow, Polynomial.aeval_X]
    rw [haeval]
    exact Finset.dvd_sum fun i _ ↦ hy_j.trans (sub_one_dvd_pow_sub_one _ i)

/-- **Twisted cyclotomic factors act as `p` times units on `O⟦X⟧ ⧸ (F)`** for `j > deg F * e`. -/
theorem exists_mk_cyclotomic_prime_pow_comp_twisted_eq_mul_unit {O : Type*} [CommRing O]
    {I : Ideal O} {F : O[X]} {p e : ℕ} [Fact p.Prime] (hF : F.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) (hpO : (p : O) ∈ (⊥ : Ideal O).jacobson)
    {α : O} (hα : α - 1 ∈ I) {j : ℕ} (hj : F.natDegree * e < j) :
    ∃ u : (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})ˣ,
      Ideal.Quotient.mk _
        (((Polynomial.cyclotomic (p ^ (j + 1)) O).comp
          (Polynomial.C α * (1 + Polynomial.X)) : O[X]) : O⟦X⟧) =
        (p : O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)}) * (u : O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)}) := by
  set J := Ideal.span {(F : O⟦X⟧)}
  have hmk (g : O[X]) :
      Ideal.Quotient.mk J (g : O⟦X⟧) = Polynomial.aeval (Ideal.Quotient.mk J PowerSeries.X) g := by
    simpa only [Ideal.Quotient.mkₐ_eq_mk] using
      PowerSeries.algHom_coe_eq_aeval (Ideal.Quotient.mkₐ O J) g
  have hroot : Polynomial.aeval (Ideal.Quotient.mk J PowerSeries.X) F = 0 := by
    rw [← hmk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := sq_dvd_aeval_cyclotomic_prime_pow_comp_twisted_sub hF hI hα hroot hj
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hunit : IsUnit (1 + (p : O⟦X⟧) * c₀) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, map_one, map_natCast, add_comm]
    exact Ring.mem_jacobson_iff.1 ((Ideal.jacobson_bot (R := O)) ▸ hpO) _
  refine ⟨(hunit.map (Ideal.Quotient.mk J)).unit, ?_⟩
  rw [IsUnit.unit_spec, map_add, map_mul, map_one, map_natCast, hmk, sub_eq_iff_eq_add'.1 hc]
  ring

/-- For `n₀ > deg F * e`, the `O`-algebra norm of `twistedNuSeries p n₀ n α` on `O⟦X⟧ ⧸ (F)` is
associated to `p ^ (deg F * (n - n₀))`. -/
theorem associated_norm_mk_twistedNuSeries {O : Type*} [CommRing O] {I : Ideal O}
    [IsAdicComplete I O] {F : O[X]} {p e : ℕ} [Fact p.Prime] (hF : F.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) (hpO : (p : O) ∈ (⊥ : Ideal O).jacobson)
    {α : O} (hα : α - 1 ∈ I) {n₀ : ℕ} (hn₀ : F.natDegree * e < n₀) (n : ℕ) :
    Associated
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)}) (twistedNuSeries p n₀ n α)))
      ((p : O) ^ (F.natDegree * (n - n₀))) := by
  nontriviality O
  have H := hF.isWeierstrassFactorizationAt
  have hfree := H.free_quotient
  rw [twistedNuSeries_eq_prod_cyclotomic, map_prod, map_prod, pow_mul, ← Nat.card_Ico n₀ n,
    ← Finset.prod_const]
  refine Associated.prod _ _ _ fun j hj ↦ ?_
  obtain ⟨u, hu⟩ := exists_mk_cyclotomic_prime_pow_comp_twisted_eq_mul_unit hF hI hpO hα
    (hn₀.trans_le (Finset.mem_Ico.1 hj).1)
  rw [hu, map_mul, ← map_natCast (algebraMap O _), Algebra.norm_algebraMap, H.finrank_quotient]
  exact associated_mul_unit_left _ _ (u.isUnit.map _)

end TwistedCyclotomicEvaluation

section MixedCharDVRGrowth

private lemma associated_and_ne_zero_norm_twistedNuSeries_dvr {p : ℕ} [Fact p.Prime]
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p] {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) {α : O} (hα : α - 1 ∈ maximalIdeal O)
    {n₀ : ℕ} (hn₀ : F.natDegree * Iwasawa.ramificationIndex p O < n₀) (n : ℕ) :
    Associated
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)}) (twistedNuSeries p n₀ n α)))
      ((p : O) ^ (F.natDegree * (n - n₀))) ∧
    Algebra.norm O
      (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)}) (twistedNuSeries p n₀ n α)) ≠ 0 := by
  have hp0 : (p : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hassoc := associated_norm_mk_twistedNuSeries hF
    (Iwasawa.span_natCast_eq_maximalIdeal_pow_ramificationIndex p O).symm.le
    (natCast_mem_jacobson_bot_of_charP p O) hα hn₀ n
  exact ⟨hassoc, hassoc.ne_zero_iff.mpr (pow_ne_zero _ hp0)⟩

/-- **Horizontal block injectivity for `twistedNuSeries`** when `α - 1 ∈ 𝔪` and
`n₀ > deg F * e`. -/
theorem torsionBy_twistedNuSeries_quotient_span_eq_bot {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p] {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) {α : O} (hα : α - 1 ∈ maximalIdeal O)
    {n₀ : ℕ} (hn₀ : F.natDegree * Iwasawa.ramificationIndex p O < n₀) (n : ℕ) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)}) (twistedNuSeries p n₀ n α) = ⊥ :=
  (hF.isWeierstrassFactorizationAt.torsionBy_eq_bot_iff _).mpr
    (associated_and_ne_zero_norm_twistedNuSeries_dvr hF hα hn₀ n).2

/-- **Horizontal block exact cardinality for `twistedNuSeries`:**
`Nat.card (H / twistedNuSeries p n₀ n α • H) = q ^ (e * deg F * (n - n₀))`. -/
theorem natCard_quotSMulTop_twistedNuSeries_quotient_span {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [CharP (ResidueField O) p] {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) {α : O} (hα : α - 1 ∈ maximalIdeal O)
    {n₀ : ℕ} (hn₀ : F.natDegree * Iwasawa.ramificationIndex p O < n₀) (n : ℕ) :
    Nat.card (QuotSMulTop (twistedNuSeries p n₀ n α) (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})) =
      Nat.card (ResidueField O) ^
        (Iwasawa.ramificationIndex p O * F.natDegree * (n - n₀)) := by
  obtain ⟨hassoc, hδ⟩ := associated_and_ne_zero_norm_twistedNuSeries_dvr hF hα hn₀ n
  rw [hF.isWeierstrassFactorizationAt.natCard_quotSMulTop hδ]
  obtain ⟨v, hv_val, hv_card⟩ := natCard_quotient_span_dvr_of_ne_zero' hδ
  have hval : IsDiscreteValuationRing.addVal O
      (Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)})
        (twistedNuSeries p n₀ n α))) =
      ((Iwasawa.ramificationIndex p O * F.natDegree * (n - n₀) : ℕ) : ℕ∞) := by
    rw [(IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
      IsDiscreteValuationRing.addVal_pow, ← Iwasawa.coe_ramificationIndex p O, nsmul_eq_mul]
    push_cast
    ring
  rw [hv_card, ENat.natCast_inj.mp (hv_val.symm.trans hval)]

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CharP (ResidueField O) p]

/-- **Horizontal block finiteness for `twistedNuSeries`** when `α - 1 ∈ 𝔪` and `n₀ > deg F * e`. -/
theorem finite_quotSMulTop_twistedNuSeries_quotient_span {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) {α : O} (hα : α - 1 ∈ maximalIdeal O)
    {n₀ : ℕ} (hn₀ : F.natDegree * Iwasawa.ramificationIndex p O < n₀) (n : ℕ) :
    Finite (QuotSMulTop (twistedNuSeries p n₀ n α) (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})) :=
  (finite_quotSMulTop_weierstrass_iff_torsionBy_eq_bot hF _).mpr
    (torsionBy_twistedNuSeries_quotient_span_eq_bot hF hα hn₀ n)

/-- **Horizontal block injectivity for `twistedOmegaSeries`** for `n ≥ n₀ > deg F * e`. -/
theorem torsionBy_twistedOmegaSeries_quotient_span_eq_bot {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) {α : O} (hα : α - 1 ∈ maximalIdeal O)
    {n₀ n : ℕ} (hn₀ : F.natDegree * Iwasawa.ramificationIndex p O < n₀)
    (hfin₀ : Finite (QuotSMulTop (twistedOmegaSeries p n₀ (α ^ (p ^ n₀)))
      (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})))
    (hn : n₀ ≤ n) :
    Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})
      (twistedOmegaSeries p n (α ^ (p ^ n))) = ⊥ := by
  have H := hF.isWeierstrassFactorizationAt
  have hδ₀ := (H.finite_quotSMulTop_iff _).mp hfin₀
  have hδν := (associated_and_ne_zero_norm_twistedNuSeries_dvr hF hα hn₀ n).2
  rw [H.torsionBy_eq_bot_iff, ← twistedNuSeries_mul_twistedOmegaSeries p hn α, map_mul, map_mul]
  exact mul_ne_zero hδν hδ₀

/-- **Horizontal block finiteness for `twistedOmegaSeries`** for `n ≥ n₀ > deg F * e`. -/
theorem finite_quotSMulTop_twistedOmegaSeries_quotient_span {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) {α : O} (hα : α - 1 ∈ maximalIdeal O)
    {n₀ n : ℕ} (hn₀ : F.natDegree * Iwasawa.ramificationIndex p O < n₀)
    (hfin₀ : Finite (QuotSMulTop (twistedOmegaSeries p n₀ (α ^ (p ^ n₀)))
      (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})))
    (hn : n₀ ≤ n) :
    Finite (QuotSMulTop (twistedOmegaSeries p n (α ^ (p ^ n)))
      (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})) :=
  (finite_quotSMulTop_weierstrass_iff_torsionBy_eq_bot hF _).mpr
    (torsionBy_twistedOmegaSeries_quotient_span_eq_bot hF hα hn₀ hfin₀ hn)

/-- **Asymptotic twisted coinvariant growth on horizontal Weierstrass blocks:** for
`n ≥ n₀ > deg F * e`, `Nat.card (H / θ_{p, n, α ^ (p ^ n)} H) =
Nat.card (H / θ_{p, n₀, α ^ (p ^ n₀)} H) * q ^ (e * deg F * (n - n₀))`. -/
theorem natCard_quotSMulTop_twistedOmegaSeries_quotient_span {F : O[X]}
    (hF : F.IsDistinguishedAt (maximalIdeal O)) {α : O} (hα : α - 1 ∈ maximalIdeal O)
    {n₀ n : ℕ} (hn₀ : F.natDegree * Iwasawa.ramificationIndex p O < n₀)
    (hfin₀ : Finite (QuotSMulTop (twistedOmegaSeries p n₀ (α ^ (p ^ n₀)))
      (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})))
    (hn : n₀ ≤ n) :
    Nat.card (QuotSMulTop (twistedOmegaSeries p n (α ^ (p ^ n)))
        (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})) =
      Nat.card (QuotSMulTop (twistedOmegaSeries p n₀ (α ^ (p ^ n₀)))
        (O⟦X⟧ ⧸ Ideal.span {(F : O⟦X⟧)})) *
        Nat.card (ResidueField O) ^
          (Iwasawa.ramificationIndex p O * F.natDegree * (n - n₀)) := by
  have H := hF.isWeierstrassFactorizationAt
  set δ₀ := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)})
    (twistedOmegaSeries p n₀ (α ^ (p ^ n₀))))
  set δν := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)})
    (twistedNuSeries p n₀ n α))
  set δn := Algebra.norm O (Ideal.Quotient.mk (Ideal.span {(F : O⟦X⟧)})
    (twistedOmegaSeries p n (α ^ (p ^ n))))
  have hδ₀ : δ₀ ≠ 0 := (H.finite_quotSMulTop_iff _).mp hfin₀
  obtain ⟨hassoc, hδν⟩ := associated_and_ne_zero_norm_twistedNuSeries_dvr hF hα hn₀ n
  have hmul : δn = δν * δ₀ := by
    simp only [δn, δν, δ₀, ← twistedNuSeries_mul_twistedOmegaSeries p hn α, map_mul]
  have hδn : δn ≠ 0 := hmul ▸ mul_ne_zero hδν hδ₀
  rw [H.natCard_quotSMulTop hδn, H.natCard_quotSMulTop hδ₀]
  obtain ⟨v₀, hv₀_val, hv₀_card⟩ := natCard_quotient_span_dvr_of_ne_zero' hδ₀
  obtain ⟨vn, hvn_val, hvn_card⟩ := natCard_quotient_span_dvr_of_ne_zero' hδn
  have hval : IsDiscreteValuationRing.addVal O δn =
      ((v₀ + Iwasawa.ramificationIndex p O * F.natDegree * (n - n₀) : ℕ) : ℕ∞) := by
    rw [hmul, IsDiscreteValuationRing.addVal_mul, hv₀_val,
      (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mpr hassoc,
      IsDiscreteValuationRing.addVal_pow, ← Iwasawa.coe_ramificationIndex p O, nsmul_eq_mul]
    push_cast
    ring
  rw [hv₀_card, hvn_card, ENat.natCast_inj.mp (hvn_val.symm.trans hval), pow_add]

/-- Specialization of `natCard_quotSMulTop_twistedOmegaSeries_quotient_span` to `O = ℤ_[p]`. -/
theorem natCard_quotSMulTop_twistedOmegaSeries_quotient_span_padicInt {F : ℤ_[p][X]}
    (hF : F.IsDistinguishedAt (maximalIdeal ℤ_[p])) {α : ℤ_[p]}
    (hα : α - 1 ∈ maximalIdeal ℤ_[p]) {n₀ n : ℕ} (hn₀ : F.natDegree < n₀)
    (hfin₀ : Finite (QuotSMulTop (twistedOmegaSeries p n₀ (α ^ (p ^ n₀)))
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)})))
    (hn : n₀ ≤ n) :
    Nat.card (QuotSMulTop (twistedOmegaSeries p n (α ^ (p ^ n)))
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)})) =
      Nat.card (QuotSMulTop (twistedOmegaSeries p n₀ (α ^ (p ^ n₀)))
        (ℤ_[p]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[p]⟦X⟧)})) *
        p ^ (F.natDegree * (n - n₀)) := by
  have hn₀' : F.natDegree * Iwasawa.ramificationIndex p ℤ_[p] < n₀ := by
    rwa [Iwasawa.ramificationIndex_padicInt, mul_one]
  simpa only [PadicInt.card_residueField p, Iwasawa.ramificationIndex_padicInt p, one_mul] using
    natCard_quotSMulTop_twistedOmegaSeries_quotient_span hF hα hn₀' hfin₀ hn

end MixedCharDVRGrowth

end HorizontalWeierstrassTwistedGrowth

/-! ### 3. Uniform Kernel-Cokernel Comparison for Coinvariant Quotients -/

section UniformKernelCokernelComparison

private lemma natCard_middle_le_of_exact {R A B D : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
    {u : A →ₗ[R] B} {v : B →ₗ[R] D} (huv : Function.Exact u v) [Finite A] [Finite D] :
    Nat.card B ≤ Nat.card D * Nat.card A := by
  rw [LinearMap.card_eq_card_range_mul_card_ker v, huv.linearMap_ker_eq]
  exact Nat.mul_le_mul
    (Nat.card_le_card_of_injective _ (LinearMap.range v).injective_subtype)
    (Nat.card_le_card_of_surjective u.rangeRestrict u.surjective_rangeRestrict)

private lemma natCard_quotSMulTop_le_ker_mul_range {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (θ : R) (f : M →ₗ[R] N)
    [Finite (LinearMap.ker f)] [Finite (QuotSMulTop θ M)] :
    Nat.card (QuotSMulTop θ M) ≤
      Nat.card (LinearMap.ker f) * Nat.card (QuotSMulTop θ (LinearMap.range f)) := by
  have hK : Finite (QuotSMulTop θ (LinearMap.ker f)) :=
    Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hI : Finite (QuotSMulTop θ (LinearMap.range f)) :=
    Finite.of_surjective _ (QuotSMulTop.map_surjective θ f.surjective_rangeRestrict)
  have hex : Function.Exact (QuotSMulTop.map θ (LinearMap.ker f).subtype)
      (QuotSMulTop.map θ f.rangeRestrict) :=
    QuotSMulTop.map_exact θ f.exact_subtype_rangeRestrict f.surjective_rangeRestrict
  have hmid := natCard_middle_le_of_exact hex
  rw [mul_comm] at hmid
  exact hmid.trans (Nat.mul_le_mul_right _
    (Nat.card_le_card_of_surjective _ (Submodule.mkQ_surjective _)))

/-- Finiteness equivalence `Finite (M / θ M) ↔ Finite (N / θ N)` under finite kernel and
cokernel. -/
theorem finite_quotSMulTop_iff_of_finite_ker_coker {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (θ : R) (f : M →ₗ[R] N)
    [Finite (LinearMap.ker f)] [Finite (N ⧸ LinearMap.range f)] :
    Finite (QuotSMulTop θ M) ↔ Finite (QuotSMulTop θ N) :=
  TauCeti.finite_quotSMulTop_iff_of_finite_ker_of_finite_coker θ f

section GeneralLinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (θ : R) (f : M →ₗ[R] N) [Finite (LinearMap.ker f)] [Finite (N ⧸ LinearMap.range f)]

/-- **Uniform upper bound on target coinvariants:**
`Nat.card (N / θ N) ≤ Nat.card (coker f) * Nat.card (M / θ M)`. -/
theorem natCard_quotSMulTop_target_le_of_finite_ker_coker :
    Nat.card (QuotSMulTop θ N) ≤
      Nat.card (N ⧸ LinearMap.range f) * Nat.card (QuotSMulTop θ M) := by
  by_cases hM : Finite (QuotSMulTop θ M)
  · have hC : Finite (QuotSMulTop θ (N ⧸ LinearMap.range f)) :=
      Finite.of_surjective _ (Submodule.mkQ_surjective _)
    have hex : Function.Exact (QuotSMulTop.map θ f)
        (QuotSMulTop.map θ (LinearMap.range f).mkQ) :=
      QuotSMulTop.map_exact θ (LinearMap.exact_map_mkQ_range f) (LinearMap.range f).mkQ_surjective
    exact (natCard_middle_le_of_exact hex).trans (Nat.mul_le_mul_right _
      (Nat.card_le_card_of_surjective _ (Submodule.mkQ_surjective _)))
  · have hN : ¬ Finite (QuotSMulTop θ N) :=
      (TauCeti.finite_quotSMulTop_iff_of_finite_ker_of_finite_coker θ f).not.mp hM
    rw [not_finite_iff_infinite] at hN
    rw [Nat.card_eq_zero_of_infinite (α := QuotSMulTop θ N)]
    exact Nat.zero_le _

/-- **Uniform upper bound on source coinvariants:**
`Nat.card (M / θ M) ≤ Nat.card (ker f) * Nat.card (coker f) * Nat.card (N / θ N)`. -/
theorem natCard_quotSMulTop_source_le_of_finite_ker_coker :
    Nat.card (QuotSMulTop θ M) ≤
      Nat.card (LinearMap.ker f) * Nat.card (N ⧸ LinearMap.range f) *
        Nat.card (QuotSMulTop θ N) := by
  by_cases hM : Finite (QuotSMulTop θ M)
  · have hN : Finite (QuotSMulTop θ N) :=
      (TauCeti.finite_quotSMulTop_iff_of_finite_ker_of_finite_coker θ f).mp hM
    set I := LinearMap.range f
    set C := N ⧸ I
    have hCtors : Finite (Submodule.torsionBy R C θ) :=
      Finite.of_injective _ (Submodule.torsionBy R C θ).injective_subtype
    have hex2 : Function.Exact
        (TauCeti.torsionByδ θ (LinearMap.exact_subtype_mkQ I) I.injective_subtype
          I.mkQ_surjective)
        (QuotSMulTop.map θ I.subtype) :=
      TauCeti.exact_torsionByδ_quotSMulTop_map
        (LinearMap.exact_subtype_mkQ I) I.injective_subtype I.mkQ_surjective
    have hIN : Nat.card (QuotSMulTop θ I) ≤ Nat.card C * Nat.card (QuotSMulTop θ N) := by
      have hmid := natCard_middle_le_of_exact hex2
      rw [mul_comm] at hmid
      exact hmid.trans (Nat.mul_le_mul_right _
        (Nat.card_le_card_of_injective _ (Submodule.torsionBy R C θ).injective_subtype))
    calc Nat.card (QuotSMulTop θ M)
        ≤ Nat.card (LinearMap.ker f) * Nat.card (QuotSMulTop θ I) :=
          natCard_quotSMulTop_le_ker_mul_range θ f
      _ ≤ Nat.card (LinearMap.ker f) * (Nat.card C * Nat.card (QuotSMulTop θ N)) :=
          Nat.mul_le_mul_left _ hIN
      _ = Nat.card (LinearMap.ker f) * Nat.card C * Nat.card (QuotSMulTop θ N) :=
          (mul_assoc _ _ _).symm
  · rw [not_finite_iff_infinite] at hM
    rw [Nat.card_eq_zero_of_infinite (α := QuotSMulTop θ M)]
    exact Nat.zero_le _

/-- **Sharpened source bound under finite `N[θ]`:**
`Nat.card (M / θ M) ≤ Nat.card (ker f) * Nat.card (N / θ N)`. -/
theorem natCard_quotSMulTop_source_le_of_finite_torsionBy
    [Finite (Submodule.torsionBy R N θ)] :
    Nat.card (QuotSMulTop θ M) ≤
      Nat.card (LinearMap.ker f) * Nat.card (QuotSMulTop θ N) := by
  by_cases hM : Finite (QuotSMulTop θ M)
  · set I := LinearMap.range f
    have heuler := TauCeti.natCard_quotSMulTop_mul_natCard_torsionBy_of_exact_of_finite_right θ
      (LinearMap.exact_subtype_mkQ I) I.injective_subtype I.mkQ_surjective
    have htors_le : Nat.card (Submodule.torsionBy R I θ) ≤
        Nat.card (Submodule.torsionBy R N θ) :=
      Nat.card_le_card_of_injective _ (TauCeti.injective_torsionByMap I.injective_subtype)
    have hIN : Nat.card (QuotSMulTop θ I) ≤ Nat.card (QuotSMulTop θ N) := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := Submodule.torsionBy R N θ))
      rw [heuler]
      exact Nat.mul_le_mul_left _ htors_le
    exact (natCard_quotSMulTop_le_ker_mul_range θ f).trans (Nat.mul_le_mul_left _ hIN)
  · rw [not_finite_iff_infinite] at hM
    rw [Nat.card_eq_zero_of_infinite (α := QuotSMulTop θ M)]
    exact Nat.zero_le _

end GeneralLinearMap

/-- **Uniform pseudo-isomorphism coinvariant comparison over `O⟦X⟧`:** for any pseudo-isomorphism
`f : M →ₗ[O⟦X⟧] N` and any `θ : O⟦X⟧`, `M / θ M` and `N / θ N` have equivalent finiteness and
uniform multiplicative bounds controlled solely by `Nat.card (ker f)` and `Nat.card (coker f)`. -/
theorem isPseudoIsomorphism_quotSMulTop_uniform_bounds {O M N : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [AddCommGroup M] [Module O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N]
    {f : M →ₗ[O⟦X⟧] N} (hf : TauCeti.Iwasawa.IsPseudoIsomorphism f) (θ : O⟦X⟧) :
    Finite (LinearMap.ker f) ∧
      Finite (N ⧸ LinearMap.range f) ∧
      (Finite (QuotSMulTop θ M) ↔ Finite (QuotSMulTop θ N)) ∧
      Nat.card (QuotSMulTop θ N) ≤
        Nat.card (N ⧸ LinearMap.range f) * Nat.card (QuotSMulTop θ M) ∧
      Nat.card (QuotSMulTop θ M) ≤
        Nat.card (LinearMap.ker f) * Nat.card (N ⧸ LinearMap.range f) *
          Nat.card (QuotSMulTop θ N) := by
  have hdim : ringKrullDim O⟦X⟧ = 2 := TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing
  obtain ⟨hker, hcoker⟩ := (TauCeti.Iwasawa.isPseudoIsomorphism_iff_finite hdim).mp hf
  exact ⟨hker, hcoker, hf.finite_quotSMulTop_iff hdim θ,
    natCard_quotSMulTop_target_le_of_finite_ker_coker θ f,
    natCard_quotSMulTop_source_le_of_finite_ker_coker θ f⟩

end UniformKernelCokernelComparison

/-! ### 4. Concrete Realizations and Cyclotomic Sharpness over `ℤ_[3]⟦X⟧` -/

section PadicThreeRealizations

private lemma padicValNat_three_sixteen_pow_sub_one (n : ℕ) :
    padicValNat 3 (16 ^ (3 ^ n) - 1) = n + 1 := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hodd3 : Odd 3 := by decide
  have h := Nat.multiplicity_pow_sub_pow hodd3 (x := 16) (y := 1) (by decide) (by decide)
    (by decide) (pow_ne_zero n (by decide : (3 : ℕ) ≠ 0))
  have hmult15 : multiplicity 3 (16 - 1) = 1 := by
    have h15 : 16 - 1 = 3 * 5 := rfl
    rw [h15, Nat.multiplicity_mul (by decide) (by decide), Nat.Prime.multiplicity_self,
      multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  rw [one_pow, hmult15, Nat.multiplicity_prime_pow] at h
  rw [Nat.padicValNat_def, h, add_comm]

/-- **Vertical Block Realization: `ℤ_[3]⟦X⟧ / (9)` twisted by `4 ^ (3 ^ n)`.**
On `V₂ = ℤ_[3]⟦X⟧ / (C (3 ^ 2))`, `θ_{3, n, 4 ^ (3 ^ n)}` acts injectively with finite cokernel of
exact cardinality `3 ^ (2 * 3 ^ n)`. -/
theorem padicInt_three_vertical_twisted_coinvariant (n : ℕ) :
    let V₂ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {PowerSeries.C ((3 : ℤ_[3]) ^ 2)}
    let c := (4 : ℤ_[3]) ^ (3 ^ n)
    Submodule.torsionBy ℤ_[3]⟦X⟧ V₂ (twistedOmegaSeries 3 n c) = ⊥ ∧
      Finite (QuotSMulTop (twistedOmegaSeries 3 n c) V₂) ∧
      Nat.card (QuotSMulTop (twistedOmegaSeries 3 n c) V₂) = 3 ^ (2 * 3 ^ n) := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro V₂ c
  obtain ⟨hu4, hsub4⟩ := isUnit_four_and_sub_one_mem_maximalIdeal_padicInt_three
  set u : ℤ_[3]ˣ := hu4.unit ^ (3 ^ n)
  have hu_val : (u : ℤ_[3]) = c := by
    simp only [u, c, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hu_mem : (u : ℤ_[3]) - 1 ∈ maximalIdeal ℤ_[3] := by
    refine unit_pow_sub_one_mem ?_ (3 ^ n)
    rwa [IsUnit.unit_spec]
  rw [← hu_val]
  exact ⟨torsionBy_twistedOmegaSeries_quotient_span_C_pow_eq_bot 3 PadicInt.irreducible_p 2 n u,
    finite_quotSMulTop_twistedOmegaSeries_quotient_span_C_pow PadicInt.irreducible_p 2 n hu_mem,
    natCard_quotSMulTop_twistedOmegaSeries_quotient_span_p_pow_padicInt 2 n hu_mem⟩

/-- **Concrete Realization 1: Degree-1 linear block `ℤ_[3]⟦X⟧ / (X - 3)` twisted by `α = 4`.**
For every level `n : ℕ`, `H₁[θ_{3, n, 4 ^ (3 ^ n)}] = ⊥` and `H₁ / θ_{3, n, 4 ^ (3 ^ n)} H₁` is
finite of exact cardinality `3 ^ (n + 1)`. -/
theorem padicInt_three_linear_twisted_coinvariant :
    let H₁ := ℤ_[3]⟦X⟧ ⧸ Ideal.span
      {((Polynomial.X - Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}
    Nontrivial H₁ ∧
      Module.IsTorsion ℤ_[3]⟦X⟧ H₁ ∧
      TauCeti.Iwasawa.muInvariant ℤ_[3] H₁ = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[3] H₁ = 1 ∧
      ∀ n : ℕ,
        Submodule.torsionBy ℤ_[3]⟦X⟧ H₁ (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) = ⊥ ∧
        Finite (QuotSMulTop (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) H₁) ∧
        Nat.card (QuotSMulTop (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) H₁) =
          3 ^ (n + 1) := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro H₁
  obtain ⟨hnontriv, _, _, htors, hmu, hlam, _⟩ :=
    Iwasawa.padicInt_quotient_X_sub_p_mu_zero_witness 3
  refine ⟨hnontriv, htors, hmu, hlam, fun n ↦ ?_⟩
  have hG : (Polynomial.X - Polynomial.C (3 : ℤ_[3])).IsDistinguishedAt (maximalIdeal ℤ_[3]) := by
    refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_sub_C _⟩
    rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at hk
    subst hk
    simp [PadicInt.maximalIdeal_eq_span_p]
  have H := hG.isWeierstrassFactorizationAt
  have hpos : 0 < 16 ^ (3 ^ n) - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (pow_ne_zero n (by decide : (3 : ℕ) ≠ 0)) (by decide))
  have hnorm : Algebra.norm ℤ_[3]
      (Ideal.Quotient.mk (Ideal.span
        {((Polynomial.X - Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)})
        (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n)))) =
      (((16 ^ (3 ^ n) - 1 : ℕ) : ℤ_[3])) := by
    rw [twistedOmegaSeries_def, H.norm_mk_coe_eq_resultant, twistedOmegaPoly_def,
      Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl,
      Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    simp only [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X, smul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    have h13 : (1 : ℤ_[3]) + 3 = 4 := by norm_num
    have h44 : (4 : ℤ_[3]) ^ (3 ^ n) * (4 : ℤ_[3]) ^ (3 ^ n) = (16 : ℤ_[3]) ^ (3 ^ n) := by
      rw [← mul_pow]
      norm_num
    rw [h13, h44]
  have hne : (((16 ^ (3 ^ n) - 1 : ℕ) : ℤ_[3])) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  refine ⟨(H.torsionBy_eq_bot_iff _).mpr (hnorm ▸ hne),
    (H.finite_quotSMulTop_iff _).mpr (hnorm ▸ hne), ?_⟩
  rw [H.natCard_quotSMulTop (hnorm ▸ hne), hnorm, PadicInt.natCard_quotient_span hne,
    PadicInt.valuation_natCast, padicValNat_three_sixteen_pow_sub_one n]

/-- **Concrete Realization 2: Degree-2 Eisenstein block `ℤ_[3]⟦X⟧ / (X ^ 2 + 3 X + 3)` at
`α = 4`.** Here `F₂` is Eisenstein at `(3)`, irreducible, and distinguished of degree `2`
(`λ = 2`). Its untwisted quotients `H₂ / ω_{3, n} H₂` are infinite for `n ≥ 1`, while at `α = 4`
they are finite of cardinality `3` at `n = 0` and `3 ^ (2 * n + 2)` for all `n ≥ 1`. -/
theorem padicInt_three_eisenstein_quadratic_twisted_coinvariant :
    let F₂ : ℤ_[3][X] := Polynomial.X ^ 2 + 3 * Polynomial.X + 3
    let H₂ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {(F₂ : ℤ_[3]⟦X⟧)}
    F₂.IsEisensteinAt (maximalIdeal ℤ_[3]) ∧
      Irreducible F₂ ∧
      F₂.natDegree = 2 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[3] H₂ = 2 ∧
      (∀ n ≥ 1, Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) H₂)) ∧
      Nat.card (QuotSMulTop (twistedOmegaSeries 3 0 (4 : ℤ_[3])) H₂) = 3 ∧
      (∀ n ≥ 1,
        Submodule.torsionBy ℤ_[3]⟦X⟧ H₂ (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) = ⊥ ∧
        Finite (QuotSMulTop (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) H₂) ∧
        Nat.card (QuotSMulTop (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) H₂) =
          3 ^ (2 * n + 2)) := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro F₂ H₂
  have hF₂_eq : F₂ = (Polynomial.cyclotomic (3 ^ (0 + 1)) ℤ_[3]).comp (Polynomial.X + 1) := by
    change Polynomial.X ^ 2 + 3 * Polynomial.X + 3 = _
    rw [zero_add, pow_one, Polynomial.cyclotomic_three]
    simp only [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp]
    ring
  have hp3_prime : Prime (3 : ℤ_[3]) := (PadicInt.irreducible_p (p := 3)).prime
  have hEis : F₂.IsEisensteinAt (maximalIdeal ℤ_[3]) := by
    rw [PadicInt.maximalIdeal_eq_span_p, hF₂_eq]
    exact Polynomial.cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_of_prime 3 hp3_prime 0
  have hirr : Irreducible F₂ := by
    rw [hF₂_eq, zero_add]
    exact Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one 3 hp3_prime 1
  have hdist : F₂.IsDistinguishedAt (maximalIdeal ℤ_[3]) := by
    rw [hF₂_eq, zero_add]
    exact Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt 3
      (natCast_mem_maximalIdeal_of_charP 3 ℤ_[3]) 1
  have hdeg : F₂.natDegree = 2 := by
    rw [hF₂_eq, zero_add, pow_one, Polynomial.natDegree_cyclotomic_comp_X_add_one,
      Nat.totient_prime Nat.prime_three]
  have hlam : TauCeti.Iwasawa.lambdaInvariant ℤ_[3] H₂ = 2 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hdist hirr 1
    rwa [pow_one, one_mul, hdeg] at h1
  have H := hdist.isWeierstrassFactorizationAt
  have hfree := H.free_quotient
  have hfin := H.finite_quotient
  set J := Ideal.span {(F₂ : ℤ_[3]⟦X⟧)}
  have hx_cube : (1 + Ideal.Quotient.mk J PowerSeries.X) ^ 3 = 1 := by
    have hpoly_P : ((1 + Polynomial.X : ℤ_[3][X]) ^ 3 - 1) = Polynomial.X * F₂ := by
      change (1 + Polynomial.X : ℤ_[3][X]) ^ 3 - 1 =
        Polynomial.X * (Polynomial.X ^ 2 + 3 * Polynomial.X + 3)
      ring
    have hpoly : ((1 + PowerSeries.X : ℤ_[3]⟦X⟧) ^ 3 - 1) =
        PowerSeries.X * (F₂ : ℤ_[3]⟦X⟧) := by
      have hc := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[3])) hpoly_P
      simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
        Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
        Polynomial.coe_mul] using hc
    have hzero : Ideal.Quotient.mk J ((1 + PowerSeries.X : ℤ_[3]⟦X⟧) ^ 3 - 1) = 0 := by
      rw [hpoly, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact ⟨PowerSeries.X, mul_comm _ _⟩
    rw [map_sub, map_pow, map_add, map_one] at hzero
    exact sub_eq_zero.mp hzero
  have hx_pow : ∀ n ≥ 1, (1 + Ideal.Quotient.mk J PowerSeries.X) ^ (3 ^ n) = 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 m, pow_succ', pow_mul, hx_cube, one_pow]
  have hinf_untwisted : ∀ n ≥ 1, Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) H₂) := by
    intro n hn
    have hpos₂ : 0 < Module.finrank ℤ_[3] H₂ := by
      rw [H.finrank_quotient, hdeg]
      decide
    have : Nontrivial H₂ := Module.nontrivial_of_finrank_pos hpos₂
    refine TauCeti.Algebra.infinite_quotSMulTop_of_norm_eq_zero (A := ℤ_[3]) ?_
    have hmk0 : (algebraMap (ℤ_[3]⟦X⟧) H₂) (Iwasawa.omegaSeries 3 ℤ_[3] n) = 0 := by
      change Ideal.Quotient.mk J (Iwasawa.omegaSeries 3 ℤ_[3] n) = 0
      rw [Iwasawa.omegaSeries_eq_one_add_X_pow_sub_one, map_sub, map_pow, map_add, map_one,
        hx_pow n hn, sub_self]
    rw [hmk0, Algebra.norm_zero]
  have hcard0 : Nat.card (QuotSMulTop (twistedOmegaSeries 3 0 (4 : ℤ_[3])) H₂) = 3 := by
    obtain ⟨hu4, _⟩ := isUnit_four_and_sub_one_mem_maximalIdeal_padicInt_three
    set u₄ : ℤ_[3]ˣ := hu4.unit
    have h4inv : (4 : ℤ_[3]) * ((u₄⁻¹ : ℤ_[3]ˣ) : ℤ_[3]) = 1 := by
      rw [← IsUnit.unit_spec hu4, Units.mul_inv]
    set r : ℤ_[3] := -3 * ((u₄⁻¹ : ℤ_[3]ˣ) : ℤ_[3])
    have h4r : (4 : ℤ_[3]) * r = -3 := by
      simp only [r]
      linear_combination -3 * h4inv
    have hCr : Polynomial.C (4 : ℤ_[3]) * Polynomial.C r = -Polynomial.C (3 : ℤ_[3]) := by
      rw [← Polynomial.C_mul, h4r, map_neg]
    have h41 : Polynomial.C (4 : ℤ_[3]) - 1 = Polynomial.C (3 : ℤ_[3]) := by
      rw [← map_one Polynomial.C, ← map_sub]
      exact congrArg Polynomial.C (by norm_num : (4 : ℤ_[3]) - 1 = 3)
    have hθ0 : twistedOmegaPoly 3 0 (4 : ℤ_[3]) =
        Polynomial.C (4 : ℤ_[3]) * (Polynomial.X - Polynomial.C r) := by
      rw [twistedOmegaPoly_zero_level, Polynomial.smul_eq_C_mul, mul_sub, hCr, sub_neg_eq_add,
        mul_add, mul_one, ← h41]
      ring
    have hdeg_lin : (Polynomial.C (4 : ℤ_[3]) * (Polynomial.X - Polynomial.C r)).natDegree ≤ 1 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C]
    have hnorm0 : Algebra.norm ℤ_[3]
        (Ideal.Quotient.mk J (twistedOmegaSeries 3 0 (4 : ℤ_[3]))) = ((21 : ℕ) : ℤ_[3]) := by
      rw [twistedOmegaSeries_def, H.norm_mk_coe_eq_resultant, hθ0,
        ← hdist.monic.resultant_of_le hdeg_lin, hdeg, Polynomial.resultant_C_mul_right,
        Polynomial.resultant_X_sub_C_right _ _ _ hdeg.le, Nat.cast_ofNat]
      change (4 : ℤ_[3]) ^ 2 * ((-1) ^ 2 *
        (Polynomial.X ^ 2 + 3 * Polynomial.X + 3 : ℤ_[3][X]).eval r) = 21
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      linear_combination ((4 : ℤ_[3]) * r + 9) * h4r
    have h21_ne : ((21 : ℕ) : ℤ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    have hv21 : padicValNat 3 21 = 1 := by
      have h21 : (21 : ℕ) = 3 * 7 := rfl
      rw [h21, Nat.padicValNat_def, Nat.multiplicity_mul (by decide) (by decide),
        Nat.Prime.multiplicity_self, multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
    rw [H.natCard_quotSMulTop (hnorm0 ▸ h21_ne), hnorm0, PadicInt.natCard_quotient_span h21_ne,
      PadicInt.valuation_natCast, hv21, pow_one]
  refine ⟨hEis, hirr, hdeg, hlam, hinf_untwisted, hcard0, fun n hn ↦ ?_⟩
  have hmk_n : Ideal.Quotient.mk J (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) =
      algebraMap ℤ_[3] H₂ (((4 ^ (3 ^ n) - 1 : ℕ) : ℤ_[3])) := by
    rw [← Ideal.Quotient.mkₐ_eq_mk ℤ_[3] J, twistedOmegaSeries_eq, map_sub, map_smul, map_pow,
      map_add, map_one, Ideal.Quotient.mkₐ_eq_mk, hx_pow n hn, ← Algebra.algebraMap_eq_smul_one,
      ← map_one (algebraMap ℤ_[3] H₂), ← map_sub, Nat.cast_sub (Nat.one_le_pow _ _ (by decide)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hbase_pos : 0 < 4 ^ (3 ^ n) - 1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (pow_ne_zero n (by decide : (3 : ℕ) ≠ 0)) (by decide))
  have hne_sq : ((((4 ^ (3 ^ n) - 1) ^ 2 : ℕ) : ℤ_[3])) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sq_pos_of_pos hbase_pos).ne'
  have hnorm_n : Algebra.norm ℤ_[3]
      (Ideal.Quotient.mk J (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n)))) =
      ((((4 ^ (3 ^ n) - 1) ^ 2 : ℕ) : ℤ_[3])) := by
    rw [hmk_n, Algebra.norm_algebraMap, H.finrank_quotient, hdeg, Nat.cast_pow]
  have hval_sq : padicValNat 3 ((4 ^ (3 ^ n) - 1) ^ 2) = 2 * n + 2 := by
    have hm := padicValNat_three_four_pow_sub_one n
    rw [Nat.padicValNat_def] at hm ⊢
    rw [Nat.multiplicity_pow, hm]
    ring
  refine ⟨(H.torsionBy_eq_bot_iff _).mpr (hnorm_n ▸ hne_sq),
    (H.finite_quotSMulTop_iff _).mpr (hnorm_n ▸ hne_sq), ?_⟩
  rw [H.natCard_quotSMulTop (hnorm_n ▸ hne_sq), hnorm_n, PadicInt.natCard_quotient_span hne_sq,
    PadicInt.valuation_natCast, hval_sq]

/-- **Sharpness Counterexample: Untwisted cyclotomic root `F(X) = X` at `c = 1` vs
`c = 4 ^ (3 ^ n)`.** On `H₀ = ℤ_[3]⟦X⟧ / (X) ≃ ℤ_[3]`, at `c = 1` one has `θ_{3, n, 1}(0) = 0`,
`H₀[θ_{3, n, 1}] = ⊤ ≠ ⊥`, and `H₀ / θ_{3, n, 1} H₀` is infinite, whereas at `c = 4 ^ (3 ^ n)`
one has `H₀[θ_{3, n, c}] = ⊥` and `Nat.card (H₀ / θ_{3, n, c} H₀) = 3 ^ (n + 1)`. -/
theorem padicInt_three_augmentation_untwisted_vs_twisted (n : ℕ) :
    let H₀ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)}
    PowerSeries.constantCoeff (twistedOmegaSeries 3 n (1 : ℤ_[3])) = 0 ∧
      Submodule.torsionBy ℤ_[3]⟦X⟧ H₀ (twistedOmegaSeries 3 n (1 : ℤ_[3])) = ⊤ ∧
      Submodule.torsionBy ℤ_[3]⟦X⟧ H₀ (twistedOmegaSeries 3 n (1 : ℤ_[3])) ≠ ⊥ ∧
      Infinite (QuotSMulTop (twistedOmegaSeries 3 n (1 : ℤ_[3])) H₀) ∧
      Submodule.torsionBy ℤ_[3]⟦X⟧ H₀ (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) = ⊥ ∧
      Nat.card (QuotSMulTop (twistedOmegaSeries 3 n ((4 : ℤ_[3]) ^ (3 ^ n))) H₀) =
        3 ^ (n + 1) := by
  intro H₀
  have hconst0 : PowerSeries.constantCoeff (twistedOmegaSeries 3 n (1 : ℤ_[3])) = 0 := by
    rw [constantCoeff_twistedOmegaSeries, sub_self]
  obtain ⟨htop, hne, hinf, hbot, _, hcard⟩ := padicInt_three_tate_line_dichotomy n
  exact ⟨hconst0, htop, hne, hinf, hbot, hcard⟩

end PadicThreeRealizations

end EtaleCohomology.TowerDescent
