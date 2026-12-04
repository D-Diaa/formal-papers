/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Length
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenWeierstrass

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Spectrum, Pseudo-Null Modules, Pseudo-Isomorphisms, and Characteristic Ideals over $\Lambda$

Formalizes the foundational commutative-algebraic theory of the Iwasawa algebra
$\Lambda = \mathcal{O}\llbracket T \rrbracket$ over a complete discrete valuation ring
$(\mathcal{O}, \varpi)$, proved strictly from standard Lean axioms:

1. **Prime Spectrum of $\mathcal{O}\llbracket T \rrbracket$ and Height-$1$ DVR Localizations**:
   classifies every prime ideal $\mathfrak{p}$ of $\Lambda$ into height $0$ ($\bot$), height $1$
   (principal prime $(\pi)$), or height $2$ ($\mathfrak{m}_{\Lambda} = (C(\varpi), T)$), proves
   $\mathrm{height}(\mathfrak{m}_{\Lambda}) = 2$, and proves that $\Lambda_{\mathfrak{p}}$ is a
   discrete valuation ring for every height-$1$ prime $\mathfrak{p}$.
2. **Pseudo-Null $\Lambda$-Modules (6-Way TFAE)**:
   defines `lamBaseIsPseudoNull` ($\mathrm{height}(\mathrm{ann}_{\Lambda} M) \ge 2$) and proves
   equivalence with $\mathfrak{m}_{\Lambda}^{k}$-annihilation, vanishing at all height-$1$
   primes, finite $\Lambda$-length, finite $\mathcal{O}$-length, and (when $\kappa(\mathcal{O})$
   is finite) finite cardinality (`Finite M`).
3. **Pseudo-Isomorphisms and Equivalence Relation**:
   defines `lamBaseIsPseudoIso` (pseudo-null kernel and cokernel), proves equivalence with
   bijectivity of $\varphi_{\mathfrak{p}}$ at every height-$1$ prime, and proves reflexivity,
   transitivity, and symmetry on finitely generated torsion $\Lambda$-modules.
4. **Canonical Characteristic Ideals**:
   defines $\mathrm{char}_{\Lambda}(M) = \prod_{\mathrm{ht}(\mathfrak{p}) = 1}
   \mathfrak{p}^{\mathrm{length}_{\Lambda_{\mathfrak{p}}}(M_{\mathfrak{p}})}$ (`lamBaseCharIdeal`),
   and proves triviality on pseudo-null modules, invariance under pseudo-isomorphisms, exact
   multiplicativity in short exact sequences, cyclic quotient evaluation
   $\mathrm{char}_{\Lambda}(\Lambda / (f)) = (f)$, and finite-product multiplicativity.

## References

* N. Bourbaki, *Commutative Algebra*, Chapters 1–7, Springer, 1989, Chapter VII, §4.
* J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  **323**, Springer, 2008, Chapter V, §§1–3.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 13, §13.2.
-/

public section

noncomputable section

open IsDiscreteValuationRing IsLocalRing Polynomial PowerSeries Submodule
open scoped BigOperators Pointwise Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Prime Spectrum and Height-$1$ DVR Localizations -/

section SpectrumAndDVR

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

private lemma lamBase_mul_ne_zero_in_quot_prime {P : 𝒪[X]}
    (hP : P.IsDistinguishedAt (maximalIdeal 𝒪)) (hPirr : Irreducible P) {g : 𝒪⟦X⟧}
    (hg : g ∉ Ideal.span {(P : 𝒪⟦X⟧)}) :
    ∃ c : 𝒪, c ≠ 0 ∧ PowerSeries.C c ∈ Ideal.span {g, (P : 𝒪⟦X⟧)} := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  have hPprime : Prime (P : 𝒪⟦X⟧) := (weierPrep_prime_classification hϖ).2.1 P hP hPirr
  have _ : (Ideal.span {(P : 𝒪⟦X⟧)}).IsPrime :=
    (Ideal.span_singleton_prime hPprime.ne_zero).mpr hPprime
  let D := 𝒪⟦X⟧ ⧸ Ideal.span {(P : 𝒪⟦X⟧)}
  have _ : IsDomain D := Ideal.Quotient.isDomain (Ideal.span {(P : 𝒪⟦X⟧)})
  let b := weierPrepQuotBasis hP
  let gbar : D := Ideal.Quotient.mk _ g
  have hgbar_ne : gbar ≠ 0 := fun h0 ↦ hg ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  let L : D →ₗ[𝒪] D := LinearMap.mulLeft 𝒪 gbar
  let M : Matrix (Fin P.natDegree) (Fin P.natDegree) 𝒪 := LinearMap.toMatrix b b L
  have hmulVec_eq : ∀ v : Fin P.natDegree → 𝒪,
      M.mulVec v = b.equivFun (L (b.equivFun.symm v)) := fun v ↦ by
    have h1 := LinearMap.toMatrix_mulVec_repr b b L (b.equivFun.symm v)
    have h2 : (b.repr (b.equivFun.symm v) : Fin P.natDegree → 𝒪) = v := by
      rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h2] at h1
    exact h1.trans (b.equivFun_apply _).symm
  have hinj : Function.Injective M.mulVec := by
    intro v w hvw
    rw [hmulVec_eq v, hmulVec_eq w] at hvw
    exact b.equivFun.symm.injective (mul_left_cancel₀ hgbar_ne (b.equivFun.injective hvw))
  have hns : M.Nonsingular :=
    Matrix.Nonsingular.of_linearIndependent_col (Matrix.mulVec_injective_iff.mp hinj)
  have hdet_ne : M.det ≠ 0 := (Matrix.nonsingular_iff_det_ne_zero (A := M)).mp hns
  let h : D := b.equivFun.symm (M.adjugate.mulVec (b.equivFun (1 : D)))
  have hmul_eq : gbar * h = M.det • (1 : D) := by
    change L h = M.det • (1 : D)
    apply b.equivFun.injective
    change b.equivFun (L (b.equivFun.symm (M.adjugate.mulVec (b.equivFun (1 : D))))) = _
    rw [← hmulVec_eq, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective h
  have hmem : PowerSeries.C M.det - g * r ∈ Ideal.span {(P : 𝒪⟦X⟧)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hr, sub_eq_zero]
    have hC : Ideal.Quotient.mk (Ideal.span {(P : 𝒪⟦X⟧)}) (PowerSeries.C M.det) =
        M.det • (1 : D) := by
      change algebraMap 𝒪 D M.det = M.det • (1 : D)
      exact Algebra.algebraMap_eq_smul_one M.det
    rw [hC, hmul_eq]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨M.det, hdet_ne, Ideal.mem_span_pair.mpr ⟨r, q, ?_⟩⟩
  calc r * g + q * (P : 𝒪⟦X⟧) = g * r + (P : 𝒪⟦X⟧) * q := by ring
    _ = g * r + (PowerSeries.C M.det - g * r) := by rw [← hq]
    _ = PowerSeries.C M.det := by ring

/-- **Prime Spectrum Trichotomy and Exact Krull Heights in $\mathcal{O}\llbracket T \rrbracket$**:
every prime ideal $\mathfrak{p}$ of $\mathcal{O}\llbracket T \rrbracket$ is one of:
1. $\mathfrak{p} = \bot$ (height $0$),
2. $\mathfrak{p} = (\pi)$ for a prime element $\pi$ (height $1$), or
3. $\mathfrak{p} = \mathfrak{m}_{\mathcal{O}\llbracket T \rrbracket}$ (height $2$). -/
theorem lamBase_spec_trichotomy (p : Ideal 𝒪⟦X⟧) [p.IsPrime] :
    (p = ⊥ ∧ p.height = 0) ∨
      ((∃ π : 𝒪⟦X⟧, Prime π ∧ p = Ideal.span {π}) ∧ p.height = 1) ∨
      (p = maximalIdeal 𝒪⟦X⟧ ∧ p.height = 2) := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  have hmax_eq : maximalIdeal 𝒪⟦X⟧ = Ideal.span {PowerSeries.C ϖ, PowerSeries.X} :=
    (weierPrep_prime_classification hϖ).2.2.2
  have hfrom_Cϖ : ∀ (q : Ideal 𝒪⟦X⟧) [q.IsPrime], PowerSeries.C ϖ ∈ q →
      ∀ f ∈ q, f ∉ Ideal.span {PowerSeries.C ϖ} → maximalIdeal 𝒪⟦X⟧ ≤ q := by
    intro q hq hCϖ f hfq hfn
    have hfne : f ≠ 0 := fun h0 ↦ hfn (by simp [h0])
    obtain ⟨μ, P, u, hP, hfeq, _, _, _⟩ := weierPrep_factorization_exists_unique hϖ hfne
    have hμ0 : μ = 0 := by
      by_contra hne0
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      apply hfn
      rw [Ideal.mem_span_singleton]
      refine ⟨PowerSeries.C (ϖ ^ k) * (P : 𝒪⟦X⟧) * (u : 𝒪⟦X⟧), ?_⟩
      rw [hfeq, pow_succ, map_mul]; ring
    subst hμ0
    simp only [pow_zero, map_one, one_mul] at hfeq
    have hPq : (P : 𝒪⟦X⟧) ∈ q := by
      have h1 : (P : 𝒪⟦X⟧) = f * (u⁻¹ : 𝒪⟦X⟧ˣ) := by
        rw [hfeq, mul_assoc, Units.mul_inv, mul_one]
      rw [h1]
      exact q.mul_mem_right _ hfq
    have hPpos : 0 < P.natDegree := by
      by_contra h0
      have hd0 : P.natDegree = 0 := by omega
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP.monic hd0
      exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hPq (by simp [hP1]))
    have hXpow : PowerSeries.X ^ P.natDegree ∈ q := by
      set d := P.natDegree
      have hexp : P = Polynomial.X ^ d +
          ∑ i ∈ Finset.range d, Polynomial.C (P.coeff i) * Polynomial.X ^ i :=
        (weierPrep_isDistinguished_expansion hP).1
      have hdiff : (P : 𝒪⟦X⟧) - PowerSeries.X ^ d ∈ Ideal.span {PowerSeries.C ϖ} := by
        have hPcoe : (P : 𝒪⟦X⟧) = PowerSeries.X ^ d +
            ∑ i ∈ Finset.range d, PowerSeries.C (P.coeff i) * PowerSeries.X ^ i := by
          conv_lhs => rw [hexp]
          rw [Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X]
          congr 1; change Polynomial.coeToPowerSeries.ringHom _ = _; rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            simp [Polynomial.coeToPowerSeries.ringHom_apply]
        rw [hPcoe, add_sub_cancel_left]
        refine Ideal.sum_mem _ fun i hi ↦ ?_
        obtain ⟨a, ha⟩ :=
          ((weierPrep_isDistinguished_iff_uniformizer hϖ P).mp hP).2 i (Finset.mem_range.mp hi)
        rw [ha, map_mul, mul_assoc]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      have hdiff_q : (P : 𝒪⟦X⟧) - PowerSeries.X ^ d ∈ q :=
        (Ideal.span_singleton_le_iff_mem q).mpr hCϖ hdiff
      have hre : PowerSeries.X ^ d = (P : 𝒪⟦X⟧) - ((P : 𝒪⟦X⟧) - PowerSeries.X ^ d) := by ring
      rw [hre]; exact q.sub_mem hPq hdiff_q
    rw [hmax_eq]
    exact Ideal.span_le.mpr (Set.pair_subset hCϖ (hq.mem_of_pow_mem P.natDegree hXpow))
  have h_gt_prime_eq_max : ∀ (π : 𝒪⟦X⟧) (q : Ideal 𝒪⟦X⟧) [q.IsPrime],
      Prime π → Ideal.span {π} < q → q = maximalIdeal 𝒪⟦X⟧ := by
    intro π q hq hπ hlt
    refine le_antisymm (IsLocalRing.le_maximalIdeal hq.ne_top) ?_
    obtain ⟨g, hgq, hgn⟩ := IsConcreteLE.exists_of_lt hlt
    rcases (weierPrep_prime_classification hϖ).2.2.1 π hπ with hass | ⟨P, hP, hPirr, _, hass⟩
    · have hspan : Ideal.span {π} = Ideal.span {PowerSeries.C ϖ} :=
        Ideal.span_singleton_eq_span_singleton.mpr hass
      rw [hspan] at hlt hgn
      exact hfrom_Cϖ q (hlt.le (Ideal.subset_span rfl)) g hgq hgn
    · have hspan : Ideal.span {π} = Ideal.span {(P : 𝒪⟦X⟧)} :=
        Ideal.span_singleton_eq_span_singleton.mpr hass
      rw [hspan] at hlt hgn
      obtain ⟨c, hcne, hcmem⟩ := lamBase_mul_ne_zero_in_quot_prime hP hPirr hgn
      have hcq : PowerSeries.C c ∈ q :=
        (Ideal.span_le.mpr (Set.pair_subset hgq (hlt.le (Ideal.subset_span rfl)))) hcmem
      obtain ⟨k, uc, rfl⟩ := eq_unit_mul_pow_irreducible hcne hϖ
      rw [map_mul, map_pow] at hcq
      have hpowq : PowerSeries.C ϖ ^ k ∈ q :=
        (hq.mem_or_mem hcq).resolve_left fun hu ↦
          hq.ne_top (Ideal.eq_top_of_isUnit_mem q hu (uc.isUnit.map PowerSeries.C))
      have hCϖq : PowerSeries.C ϖ ∈ q := hq.mem_of_pow_mem k hpowq
      have hPnot : (P : 𝒪⟦X⟧) ∉ Ideal.span {PowerSeries.C ϖ} := by
        intro hmem
        rw [Ideal.mem_span_singleton] at hmem
        have hμ1 : (1 : ℕ∞) ≤ weierPrepMuVal (P : 𝒪⟦X⟧) := by
          have hle := (weierPrep_invariants_pow_and_dvd.2.1 _ _ hmem).1
          have h1 : weierPrepMuVal (PowerSeries.C ϖ : 𝒪⟦X⟧) = 1 := by
            simpa [pow_one] using ((weierPrep_invariants_basic hϖ).2.2.1 1).1
          exact h1 ▸ hle
        rw [((weierPrep_invariants_basic hϖ).2.2.2 P hP).1] at hμ1
        exact absurd hμ1 (by decide)
      exact hfrom_Cϖ q hCϖq (P : 𝒪⟦X⟧) (hlt.le (Ideal.subset_span rfl)) hPnot
  have hht_prime : ∀ (π : 𝒪⟦X⟧), Prime π → (Ideal.span {π}).height = 1 := fun π hπ ↦ by
    have _ : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
    have hle1 : (Ideal.span {π}).height ≤ 1 := by
      have hmin : Ideal.span {π} ∈ (Ideal.span {π}).minimalPrimes :=
        Ideal.minimalPrimes_eq_subsingleton_self (I := Ideal.span {π}) ▸ rfl
      exact Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
    have hge1 : (1 : ℕ∞) ≤ (Ideal.span {π}).height := by
      have hlt0 : (⊥ : Ideal 𝒪⟦X⟧) < Ideal.span {π} :=
        bot_lt_iff_ne_bot.mpr (by simp [hπ.ne_zero])
      simpa using Ideal.height_add_one_le_of_lt_of_isPrime hlt0
    exact le_antisymm hle1 hge1
  by_cases hpbot : p = ⊥
  · exact Or.inl ⟨hpbot, by rw [hpbot, Ideal.height_bot]⟩
  · obtain ⟨π, hπmem, hπ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot ‹_› hpbot
    have hle : Ideal.span {π} ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr hπmem
    by_cases heq : p = Ideal.span {π}
    · exact Or.inr (Or.inl ⟨⟨π, hπ, heq⟩, heq ▸ hht_prime π hπ⟩)
    · have hlt : Ideal.span {π} < p := lt_of_le_of_ne hle (Ne.symm heq)
      have hpmax : p = maximalIdeal 𝒪⟦X⟧ := h_gt_prime_eq_max π p hπ hlt
      refine Or.inr (Or.inr ⟨hpmax, le_antisymm ?_ ?_⟩)
      · obtain ⟨l, _, hlen⟩ := p.exists_ltSeries_length_eq_height
        rw [← hlen]
        by_contra hgt
        have h3 : 3 ≤ l.length := by
          have h2lt : 2 < l.length := by exact_mod_cast (lt_of_not_ge hgt)
          omega
        let q1 := l ⟨1, by omega⟩
        let q2 := l ⟨2, by omega⟩
        let q3 := l ⟨3, by omega⟩
        have h01 : l ⟨0, by omega⟩ < q1 := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have h12 : q1 < q2 := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
        have h23 : q2 < q3 := l.strictMono (Fin.mk_lt_mk.mpr (by omega))
        obtain ⟨π1, hπ1m, hπ1⟩ :=
          Ideal.IsPrime.exists_mem_prime_of_ne_bot q1.isPrime (ne_bot_of_gt h01)
        have hπ1_lt : Ideal.span {π1} < q2.asIdeal :=
          lt_of_le_of_lt ((Ideal.span_singleton_le_iff_mem _).mpr hπ1m) h12
        have hq2_max : q2.asIdeal = maximalIdeal 𝒪⟦X⟧ :=
          h_gt_prime_eq_max π1 q2.asIdeal hπ1 hπ1_lt
        exact not_le_of_gt h23
          (show q3.asIdeal ≤ q2.asIdeal from
            hq2_max ▸ IsLocalRing.le_maximalIdeal q3.isPrime.ne_top)
      · have _ : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
        have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
        rw [hht_prime π hπ] at hstep
        exact le_trans (show (2 : ℕ∞) ≤ 1 + 1 from le_rfl) hstep

/-- Every principal prime ideal $(\pi)$ in $\mathcal{O}\llbracket T \rrbracket$ has height $1$. -/
theorem lamBase_height_span_prime {π : 𝒪⟦X⟧} (hπ : Prime π) :
    (Ideal.span {π}).height = 1 := by
  have _ : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ
  rcases lamBase_spec_trichotomy (Ideal.span {π}) with ⟨hb, _⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
  · exact absurd (by simpa using hb) hπ.ne_zero
  · exact h1
  · have hmin : Ideal.span {π} ∈ (Ideal.span {π}).minimalPrimes :=
      Ideal.minimalPrimes_eq_subsingleton_self (I := Ideal.span {π}) ▸ rfl
    have hle1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin
    rw [h2] at hle1; exact absurd hle1 (by decide)

/-- The maximal ideal of $\mathcal{O}\llbracket T \rrbracket$ has exact Krull height $2$. -/
theorem lamBase_height_maximalIdeal : (maximalIdeal 𝒪⟦X⟧).height = 2 := by
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible 𝒪
  have hC := (weierPrep_prime_classification hϖ).1
  have _ : (Ideal.span {PowerSeries.C ϖ}).IsPrime :=
    (Ideal.span_singleton_prime hC.ne_zero).mpr hC
  have hle : Ideal.span {PowerSeries.C ϖ} ≤ maximalIdeal 𝒪⟦X⟧ := by
    rw [(weierPrep_prime_classification hϖ).2.2.2]
    exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have hlt : Ideal.span {PowerSeries.C ϖ} < maximalIdeal 𝒪⟦X⟧ :=
    lt_of_le_of_ne hle fun heq ↦ by
      have hX : PowerSeries.X ∈ Ideal.span {PowerSeries.C ϖ} := by
        rw [heq, (weierPrep_prime_classification hϖ).2.2.2]
        exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
      have hμ := (weierPrep_invariants_pow_and_dvd.2.1 _ _ (Ideal.mem_span_singleton.mp hX)).1
      have h1w : weierPrepMuVal (PowerSeries.C ϖ : 𝒪⟦X⟧) = 1 := by
        simpa [pow_one] using ((weierPrep_invariants_basic hϖ).2.2.1 1).1
      have h0x : weierPrepMuVal (PowerSeries.X : 𝒪⟦X⟧) = 0 := by
        simpa using ((weierPrep_invariants_basic hϖ).2.2.2 Polynomial.X
          (weierPrep_isDistinguished_constructors (𝒪 := 𝒪)).2.1).1
      rw [h1w, h0x] at hμ; exact absurd hμ (by decide)
  have hge2 : (2 : ℕ∞) ≤ (maximalIdeal 𝒪⟦X⟧).height := by
    have hstep := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    rw [lamBase_height_span_prime hC] at hstep
    exact le_trans (show (2 : ℕ∞) ≤ 1 + 1 from le_rfl) hstep
  rcases lamBase_spec_trichotomy (maximalIdeal 𝒪⟦X⟧) with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩
  · rw [h0] at hge2; exact absurd hge2 (by decide)
  · rw [h1] at hge2; exact absurd hge2 (by decide)
  · exact h2

/-- **Height-$1$ Localization of $\mathcal{O}\llbracket T \rrbracket$ is a DVR**:
at every height-$1$ prime ideal $\mathfrak{p}$ of $\mathcal{O}\llbracket T \rrbracket$, the
localization $\Lambda_{\mathfrak{p}}$ is a discrete valuation ring. -/
theorem lamBase_isDVR_atHeightOne (p : Ideal 𝒪⟦X⟧) [p.IsPrime] (hp : p.height = 1) :
    IsDiscreteValuationRing (Localization.AtPrime p) := by
  have hpr : ∃ π : 𝒪⟦X⟧, Prime π ∧ p = Ideal.span {π} := by
    rcases lamBase_spec_trichotomy p with ⟨_, h0⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
    · rw [h0] at hp; exact absurd hp (by decide)
    · exact h1
    · rw [h2] at hp; exact absurd hp (by decide)
  obtain ⟨π, hπ, rfl⟩ := hpr
  let R := Localization.AtPrime (Ideal.span {π})
  have hπ_not_unit : ¬ IsUnit (algebraMap 𝒪⟦X⟧ R π) := by
    intro hu
    have hmem : algebraMap 𝒪⟦X⟧ R π ∈ maximalIdeal R := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {π})]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
    exact IsLocalRing.notMem_maximalIdeal.mpr hu hmem
  have hmk_unit : ∀ (c : 𝒪⟦X⟧) (s : (Ideal.span {π}).primeCompl), ¬ (π ∣ c) →
      IsUnit (IsLocalization.mk' R c s) := fun c s hnc ↦ by
    have hcmem : c ∈ (Ideal.span {π}).primeCompl := by
      simpa [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton] using hnc
    have hu1 := IsLocalization.map_units R ⟨c, hcmem⟩
    have hu2 := IsLocalization.map_units R s
    have heq : IsLocalization.mk' R c s =
        algebraMap 𝒪⟦X⟧ R c * ((hu2.unit⁻¹ : Rˣ) : R) := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc]
      have : ((hu2.unit⁻¹ : Rˣ) : R) * algebraMap 𝒪⟦X⟧ R s.1 = 1 := Units.inv_mul hu2.unit
      rw [this, mul_one]
    rw [heq]
    exact hu1.mul hu2.unit⁻¹.isUnit
  refine ofHasUnitMulPowIrreducibleFactorization ⟨algebraMap 𝒪⟦X⟧ R π, ?_, ?_⟩
  · refine ⟨hπ_not_unit, fun a b hab ↦ ?_⟩
    obtain ⟨⟨a₁, sa⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {π}).primeCompl a
    obtain ⟨⟨b₁, sb⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {π}).primeCompl b
    dsimp only at hab
    have hEq : a₁ * b₁ = π * (sa.1 * sb.1) := by
      have h1 : IsLocalization.mk' R (a₁ * b₁) (sa * sb) =
          IsLocalization.mk' R π (1 : (Ideal.span {π}).primeCompl) := by
        rw [IsLocalization.mk'_mul, ← hab, IsLocalization.mk'_one]
      have h2 := (IsLocalization.mk'_eq_iff_eq (M := (Ideal.span {π}).primeCompl) (S := R)).mp h1
      have h3 := IsLocalization.injective R (Ideal.span {π}).primeCompl_le_nonZeroDivisors
        (by simpa [← map_mul] using h2)
      simpa [mul_comm] using h3
    have hnot_both : ¬ (π ∣ a₁ ∧ π ∣ b₁) := by
      rintro ⟨⟨a₂, rfl⟩, ⟨b₂, rfl⟩⟩
      have hmul : π * (sa.1 * sb.1) = π * (π * (a₂ * b₂)) := by
        calc π * (sa.1 * sb.1) = (π * a₂) * (π * b₂) := hEq.symm
          _ = π * (π * (a₂ * b₂)) := by ring
      have hmem : sa.1 * sb.1 ∈ Ideal.span {π} :=
        Ideal.mem_span_singleton.mpr ⟨a₂ * b₂, mul_left_cancel₀ hπ.ne_zero hmul⟩
      exact (sa * sb).2 hmem
    rcases hπ.dvd_or_dvd ⟨sa.1 * sb.1, hEq⟩ with ha | hb
    · exact Or.inr (hmk_unit b₁ sb fun h ↦ hnot_both ⟨ha, h⟩)
    · exact Or.inl (hmk_unit a₁ sa fun h ↦ hnot_both ⟨h, hb⟩)
  · intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span {π}).primeCompl x
    dsimp only at hx ⊢
    have ha0 : a ≠ 0 := fun h0 ↦ hx (by simp [h0])
    have hfin : FiniteMultiplicity π a := FiniteMultiplicity.of_not_isUnit hπ.not_isUnit ha0
    let k := multiplicity π a
    obtain ⟨y, hy⟩ := pow_multiplicity_dvd π a
    have hny : ¬ (π ∣ y) := by
      rintro ⟨z, rfl⟩
      exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k)
        ⟨z, by rw [hy, pow_succ]; ring⟩
    have hymem : y ∈ (Ideal.span {π}).primeCompl := by
      simpa [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton] using hny
    have huy := IsLocalization.map_units R ⟨y, hymem⟩
    have hus := IsLocalization.map_units R s
    refine ⟨k, huy.unit * hus.unit⁻¹, ?_⟩
    rw [Units.val_mul, ← mul_assoc, Eq.comm, IsLocalization.mk'_eq_iff_eq_mul]
    have hinv : ((hus.unit⁻¹ : Rˣ) : R) * algebraMap 𝒪⟦X⟧ R s.1 = 1 := Units.inv_mul hus.unit
    calc algebraMap 𝒪⟦X⟧ R a = algebraMap 𝒪⟦X⟧ R (π ^ k * y) := by rw [← hy]
      _ = algebraMap 𝒪⟦X⟧ R π ^ k * (huy.unit : R) * 1 := by
          rw [map_mul, map_pow, mul_one]; rfl
      _ = algebraMap 𝒪⟦X⟧ R π ^ k * (huy.unit : R) *
            (((hus.unit⁻¹ : Rˣ) : R) * algebraMap 𝒪⟦X⟧ R s.1) := by rw [hinv]
      _ = algebraMap 𝒪⟦X⟧ R π ^ k * (huy.unit : R) * ((hus.unit⁻¹ : Rˣ) : R) *
            algebraMap 𝒪⟦X⟧ R s.1 := by ring

end SpectrumAndDVR

/-! ### 2. Pseudo-Null $\Lambda$-Modules (6-Way TFAE) -/

section PseudoNullModules

/-- A $\Lambda$-module $M$ over $\Lambda = \mathcal{O}\llbracket T \rrbracket$ is
**pseudo-null** if its annihilator has height at least $2$ in $\Lambda$ (which includes the zero
module, whose annihilator is $\top$ of height $\top \ge 2$). -/
@[expose]
def lamBaseIsPseudoNull {𝒪 : Type*} [CommRing 𝒪] (M : Type*) [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] : Prop :=
  (2 : ℕ∞) ≤ (Module.annihilator 𝒪⟦X⟧ M).height

/-- Any subsingleton $\Lambda$-module is pseudo-null. -/
@[simp]
theorem lamBase_isPseudoNull_of_subsingleton {𝒪 : Type*} [CommRing 𝒪] (M : Type*)
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Subsingleton M] : lamBaseIsPseudoNull (𝒪 := 𝒪) M := by
  have hann : Module.annihilator 𝒪⟦X⟧ M = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (Module.mem_annihilator.mpr fun _ ↦ Subsingleton.elim _ _)
  simp [lamBaseIsPseudoNull, hann]

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma lamBase_subsingleton_localized_of_mem_ann {M : Type*} [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] {p : Ideal 𝒪⟦X⟧} [p.IsPrime] {a : 𝒪⟦X⟧} (ha : a ∈ Module.annihilator 𝒪⟦X⟧ M)
    (hap : a ∉ p) : Subsingleton (LocalizedModule.AtPrime p M) :=
  ⟨fun x y ↦ LocalizedModule.induction_on₂ (fun m₁ m₂ s₁ s₂ ↦ by
    rw [LocalizedModule.mk_eq]
    refine ⟨⟨a, (Ideal.mem_primeCompl_iff).mpr hap⟩, ?_⟩
    change a • (s₂.1 • m₁) = a • (s₁.1 • m₂)
    rw [smul_comm a s₂.1, smul_comm a s₁.1, Module.mem_annihilator.mp ha,
      Module.mem_annihilator.mp ha, smul_zero, smul_zero]) x y⟩

/-- **Height $\ge 2$ Ideal Characterization in $\mathcal{O}\llbracket T \rrbracket$**:
an ideal $I$ of $\mathcal{O}\llbracket T \rrbracket$ satisfies $\mathrm{height}(I) \ge 2$ if and
only if $\mathfrak{m}_{\Lambda}^{k} \le I$ for some $k \in \mathbb{N}$, if and only if $I \ne \bot$
and $I$ is not contained in any height-$1$ prime ideal. -/
theorem lamBase_height_ge_two_iff (I : Ideal 𝒪⟦X⟧) :
    ((2 : ℕ∞) ≤ I.height ↔ ∃ k : ℕ, maximalIdeal 𝒪⟦X⟧ ^ k ≤ I) ∧
      ((2 : ℕ∞) ≤ I.height ↔
        I ≠ ⊥ ∧ ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → ¬ I ≤ p) := by
  have h1 : (2 : ℕ∞) ≤ I.height ↔ ∃ k : ℕ, maximalIdeal 𝒪⟦X⟧ ^ k ≤ I := by
    constructor
    · intro h2
      by_cases htop : I = ⊤
      · exact ⟨0, by simp [htop]⟩
      have hrad : I.radical = maximalIdeal 𝒪⟦X⟧ := by
        rw [Ideal.radical_eq_sInf]
        refine le_antisymm (sInf_le ⟨IsLocalRing.le_maximalIdeal htop, inferInstance⟩) ?_
        refine le_sInf fun q ⟨hIq, hq⟩ ↦ ?_
        have hq2 : (2 : ℕ∞) ≤ q.height := h2.trans (Ideal.height_mono hIq)
        rcases lamBase_spec_trichotomy q with ⟨_, h0⟩ | ⟨_, h1'⟩ | ⟨rfl, _⟩
        · rw [h0] at hq2; exact absurd hq2 (by decide)
        · rw [h1'] at hq2; exact absurd hq2 (by decide)
        · exact le_rfl
      exact Ideal.exists_pow_le_of_le_radical_of_fg hrad.symm.le (IsNoetherian.noetherian _)
    · rintro ⟨k, hk⟩
      by_cases htop : I = ⊤
      · simp [htop]
      rw [I.height_eq_inf_minimalPrimes]
      refine le_iInf₂ fun q hq ↦ ?_
      have _ := hq.isPrime
      have hqeq : q = maximalIdeal 𝒪⟦X⟧ :=
        le_antisymm (IsLocalRing.le_maximalIdeal hq.isPrime.ne_top)
          (hq.isPrime.le_of_pow_le (hk.trans hq.le))
      rw [hqeq, lamBase_height_maximalIdeal]
  refine ⟨h1, ⟨fun h2 ↦ ⟨?_, fun p _ hp hIp ↦ ?_⟩, ?_⟩⟩
  · rintro rfl; rw [Ideal.height_bot] at h2; exact absurd h2 (by decide)
  · have h := h2.trans (Ideal.height_mono hIp); rw [hp] at h; exact absurd h (by decide)
  · rintro ⟨hne, hall⟩
    by_cases htop : I = ⊤
    · simp [htop]
    rw [I.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun q hq ↦ ?_
    have _ := hq.isPrime
    rcases lamBase_spec_trichotomy q with ⟨rfl, _⟩ | ⟨_, hht1⟩ | ⟨_, hht2⟩
    · exact absurd (le_bot_iff.mp hq.le) hne
    · exact absurd hq.le (hall q hht1)
    · rw [hht2]

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma lamBase_length_lt_top_of_pow_max_le_ann :
    ∀ (n : ℕ) {N : Type*} [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module.Finite 𝒪⟦X⟧ N],
      maximalIdeal 𝒪⟦X⟧ ^ n ≤ Module.annihilator 𝒪⟦X⟧ N → Module.length 𝒪⟦X⟧ N < ⊤ := by
  intro n
  induction n with
  | zero =>
    intro N _ _ _ hle
    have _ : Subsingleton N := ⟨fun x y ↦ by
      have h1m : (1 : 𝒪⟦X⟧) ∈ Module.annihilator 𝒪⟦X⟧ N := hle (by simp)
      have hx : x = 0 := by simpa using Module.mem_annihilator.mp h1m x
      have hy : y = 0 := by simpa using Module.mem_annihilator.mp h1m y
      rw [hx, hy]⟩
    rw [Module.length_eq_zero]
    exact WithTop.coe_lt_top 0
  | succ n ih =>
    intro N _ _ _ hle
    let K : Submodule 𝒪⟦X⟧ N := maximalIdeal 𝒪⟦X⟧ • (⊤ : Submodule 𝒪⟦X⟧ N)
    have _ : Module.Finite 𝒪⟦X⟧ K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    have hlenK : Module.length 𝒪⟦X⟧ K < ⊤ := ih fun a ha ↦ by
      rw [Module.mem_annihilator]
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change a • x = 0
      refine Submodule.smul_induction_on hx (fun r hr y _ ↦ ?_)
        (fun y z hy hz ↦ by rw [smul_add, hy, hz, add_zero])
      rw [smul_smul]
      exact Module.mem_annihilator.mp (hle (pow_succ (maximalIdeal 𝒪⟦X⟧) n ▸
        Ideal.mul_mem_mul ha hr)) y
    let Q := N ⧸ K
    have hQ_ann : maximalIdeal 𝒪⟦X⟧ ≤ Module.annihilator 𝒪⟦X⟧ Q := fun r hr ↦ by
      rw [Module.mem_annihilator]
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K q
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    let _ : Module (ResidueField 𝒪⟦X⟧) Q :=
      Module.compHom Q (Ideal.Quotient.lift (maximalIdeal 𝒪⟦X⟧)
        (Module.toAddMonoidEnd 𝒪⟦X⟧ Q) fun r hr ↦ by
          ext q; exact Module.mem_annihilator.mp (hQ_ann hr) q)
    have _ : IsScalarTower 𝒪⟦X⟧ (ResidueField 𝒪⟦X⟧) Q :=
      ⟨fun r k q ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective k
        change (r * a) • q = r • a • q
        rw [mul_smul]⟩
    have _ : Module.Finite (ResidueField 𝒪⟦X⟧) Q := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪⟦X⟧) (M := Q)
      refine ⟨⟨s, eq_top_iff.mpr fun q _ ↦ ?_⟩⟩
      have hq : q ∈ Submodule.span 𝒪⟦X⟧ (s : Set Q) := hs.symm ▸ Submodule.mem_top
      exact Submodule.span_induction (fun _ hy ↦ Submodule.subset_span hy) (zero_mem _)
        (fun _ _ _ _ ha hb ↦ add_mem ha hb)
        (fun r a _ ha ↦ Submodule.smul_mem _ (IsLocalRing.residue 𝒪⟦X⟧ r) ha) hq
    have hlenQ : Module.length 𝒪⟦X⟧ Q = Module.length (ResidueField 𝒪⟦X⟧) Q :=
      Module.length_eq_of_surjective (S := 𝒪⟦X⟧) (R := ResidueField 𝒪⟦X⟧)
        Ideal.Quotient.mk_surjective
    have hex : Function.Exact K.subtype K.mkQ :=
      LinearMap.exact_iff.mpr (by rw [Submodule.ker_mkQ, Submodule.range_subtype])
    rw [Module.length_eq_add_of_exact K.subtype K.mkQ K.injective_subtype
      (Submodule.mkQ_surjective K) hex, hlenQ, Module.length_eq_finrank]
    exact WithTop.add_lt_top.mpr ⟨hlenK, ENat.natCast_lt_top _⟩

omit [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
private lemma lamBase_finite_of_finite_sub_and_quot {G : Type*} [AddCommGroup G] [Module 𝒪⟦X⟧ G]
    (H : Submodule 𝒪⟦X⟧ G) [Finite H] [Finite (G ⧸ H)] : Finite G := by
  choose sec hsec using Submodule.Quotient.mk_surjective H
  refine Finite.of_injective (fun g : G ↦ ((Submodule.Quotient.mk g : G ⧸ H),
      (⟨g - sec (Submodule.Quotient.mk g : G ⧸ H), by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, hsec, sub_self]⟩ : H)))
    fun g₁ g₂ heq ↦ ?_
  have h1 : (Submodule.Quotient.mk g₁ : G ⧸ H) = Submodule.Quotient.mk g₂ := congr_arg Prod.fst heq
  have h2 : g₁ - sec (Submodule.Quotient.mk g₁ : G ⧸ H) =
      g₂ - sec (Submodule.Quotient.mk g₂ : G ⧸ H) := congr_arg (fun p ↦ p.2.1) heq
  rw [h1] at h2; exact sub_left_injective h2

/-- **6-Way Characterization of Pseudo-Null $\Lambda$-Modules**:
for every finitely generated $\Lambda$-module $M$ (with compatible $\mathcal{O}$-scalar action),
the following are equivalent:
1. `lamBaseIsPseudoNull M` ($\mathrm{height}(\mathrm{ann}_{\Lambda} M) \ge 2$),
2. $\mathfrak{m}_{\Lambda}^{k} \le \mathrm{ann}_{\Lambda}(M)$ for some $k \in \mathbb{N}$,
3. $M_{\mathfrak{p}} = 0$ at every height-$1$ prime $\mathfrak{p}$ of $\Lambda$,
4. $M$ has finite $\Lambda$-length ($\mathrm{length}_{\Lambda}(M) < \top$),
5. $M$ has finite $\mathcal{O}$-length ($\mathrm{length}_{\mathcal{O}}(M) < \top$),
and (6) whenever $\kappa(\mathcal{O})$ is finite, $M$ has finite cardinality (`Finite M`). -/
theorem lamBase_pseudoNull_tfae {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module 𝒪 M] [IsScalarTower 𝒪 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M] :
    (lamBaseIsPseudoNull (𝒪 := 𝒪) M ↔
      ∃ k : ℕ, maximalIdeal 𝒪⟦X⟧ ^ k ≤ Module.annihilator 𝒪⟦X⟧ M) ∧
    (lamBaseIsPseudoNull (𝒪 := 𝒪) M ↔
      ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
        Subsingleton (LocalizedModule.AtPrime p M)) ∧
    (lamBaseIsPseudoNull (𝒪 := 𝒪) M ↔ Module.length 𝒪⟦X⟧ M < ⊤) ∧
    (lamBaseIsPseudoNull (𝒪 := 𝒪) M ↔ Module.length 𝒪 M < ⊤) ∧
    (Finite (ResidueField 𝒪) → (lamBaseIsPseudoNull (𝒪 := 𝒪) M ↔ Finite M)) := by
  have h1 := (lamBase_height_ge_two_iff (Module.annihilator 𝒪⟦X⟧ M)).1
  have hsub_iff : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime],
      Subsingleton (LocalizedModule.AtPrime p M) ↔ ¬ Module.annihilator 𝒪⟦X⟧ M ≤ p := fun p _ ↦ by
    constructor
    · intro hsub hle
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪⟦X⟧) (M := M)
      have hkill : ∀ m ∈ s, ∃ r ∈ p.primeCompl, r • m = 0 := fun m _ ↦ by
        have hm0 : LocalizedModule.mk m 1 = (0 : LocalizedModule.AtPrime p M) :=
          Subsingleton.elim _ _
        rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hm0
        obtain ⟨u, hu⟩ := hm0
        simp only [one_smul, smul_zero] at hu
        exact ⟨u.1, u.2, hu⟩
      choose r hr_mem hr_kill using hkill
      let Rprod : 𝒪⟦X⟧ := ∏ m ∈ s.attach, r m.1 m.2
      have hR_ann : Rprod ∈ Module.annihilator 𝒪⟦X⟧ M := by
        rw [Module.mem_annihilator]
        intro x
        have hx : x ∈ Submodule.span 𝒪⟦X⟧ (s : Set M) := hs.symm ▸ Submodule.mem_top
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by rw [smul_add, ha, hb, add_zero])
          (fun c a _ ha ↦ by rw [smul_comm, ha, smul_zero]) hx
        obtain ⟨t, ht⟩ :=
          Finset.dvd_prod_of_mem (fun m : {x // x ∈ s} ↦ r m.1 m.2) (Finset.mem_attach s ⟨y, hy⟩)
        change (∏ m ∈ s.attach, r m.1 m.2) • y = 0
        rw [ht, mul_comm, mul_smul, hr_kill y hy, smul_zero]
      exact (p.primeCompl.prod_mem fun m _ ↦ hr_mem m.1 m.2) (hle hR_ann)
    · intro hnle
      obtain ⟨a, ha_ann, ha_np⟩ := IsConcreteLE.not_le_iff_exists.mp hnle
      exact lamBase_subsingleton_localized_of_mem_ann ha_ann ha_np
  have hloc_iff : lamBaseIsPseudoNull (𝒪 := 𝒪) M ↔
      ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
        Subsingleton (LocalizedModule.AtPrime p M) := by
    rw [lamBaseIsPseudoNull, (lamBase_height_ge_two_iff _).2]
    constructor
    · rintro ⟨_, hall⟩ p _ hp; exact (hsub_iff p).mpr (hall p hp)
    · intro hall
      refine ⟨?_, fun p _ hp ↦ (hsub_iff p).mp (hall p hp)⟩
      intro hbot
      have _ : (Ideal.span ({PowerSeries.X} : Set 𝒪⟦X⟧)).IsPrime :=
        (Ideal.span_singleton_prime PowerSeries.X_ne_zero).mpr PowerSeries.prime_X
      exact (hsub_iff (Ideal.span {PowerSeries.X})).mp
        (hall _ (lamBase_height_span_prime PowerSeries.prime_X)) (hbot ▸ bot_le)
  have hlenΛ : lamBaseIsPseudoNull (𝒪 := 𝒪) M ↔ Module.length 𝒪⟦X⟧ M < ⊤ := by
    constructor
    · intro hpn
      obtain ⟨k, hk⟩ := h1.mp hpn
      exact lamBase_length_lt_top_of_pow_max_le_ann k hk
    · intro hlt
      rw [hloc_iff]
      intro p _ hp
      rw [hsub_iff p]
      intro hle
      have _ : IsArtinian 𝒪⟦X⟧ M :=
        (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlt.ne)).2
      have hmax_sub : maximalIdeal 𝒪⟦X⟧ ≤ p := fun r hr ↦ by
        let f : ℕ →o (Submodule 𝒪⟦X⟧ M)ᵒᵈ :=
          ⟨fun n ↦ OrderDual.toDual ((r ^ n) • (⊤ : Submodule 𝒪⟦X⟧ M)), fun a b hab ↦ by
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
            change (r ^ (a + d)) • (⊤ : Submodule 𝒪⟦X⟧ M) ≤ (r ^ a) • (⊤ : Submodule 𝒪⟦X⟧ M)
            rw [pow_add, mul_smul]
            rintro _ ⟨x, _, rfl⟩
            exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top⟩
        obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes f
        have hstab : (r ^ n) • (⊤ : Submodule 𝒪⟦X⟧ M) = (r ^ (n + 1)) • (⊤ : Submodule 𝒪⟦X⟧ M) :=
          congr_arg OrderDual.ofDual (hn (n + 1) (Nat.le_succ n))
        have hzero : (r ^ n) • (⊤ : Submodule 𝒪⟦X⟧ M) = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {r}) _
            (IsNoetherian.noetherian _)
            (by
              rw [Submodule.ideal_span_singleton_smul]
              exact le_of_eq (hstab.trans (by rw [pow_succ', mul_smul])))
            ((Ideal.span_singleton_le_iff_mem _).mpr
              (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hr))
        have hrn : r ^ n ∈ Module.annihilator 𝒪⟦X⟧ M := Module.mem_annihilator.mpr fun x ↦
          (Submodule.mem_bot 𝒪⟦X⟧).mp
            (hzero ▸ Submodule.smul_mem_pointwise_smul x (r ^ n) ⊤ Submodule.mem_top)
        exact ‹p.IsPrime›.mem_of_pow_mem n (hle hrn)
      have hpeq : p = maximalIdeal 𝒪⟦X⟧ :=
        le_antisymm (IsLocalRing.le_maximalIdeal ‹p.IsPrime›.ne_top) hmax_sub
      rw [hpeq, lamBase_height_maximalIdeal] at hp
      exact absurd hp (by decide)
  have hlocHom : IsLocalHom (algebraMap 𝒪 𝒪⟦X⟧) :=
    ⟨fun a ha ↦ by simpa [PowerSeries.isUnit_iff_constantCoeff] using ha⟩
  have hres_surj :
      Function.Surjective (algebraMap (ResidueField 𝒪) (ResidueField 𝒪⟦X⟧)) := fun y ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨IsLocalRing.residue 𝒪 (PowerSeries.constantCoeff f), ?_⟩
    change Ideal.Quotient.mk (maximalIdeal 𝒪⟦X⟧) (PowerSeries.C (PowerSeries.constantCoeff f)) =
      Ideal.Quotient.mk (maximalIdeal 𝒪⟦X⟧) f
    rw [Ideal.Quotient.eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hlen𝒪 : lamBaseIsPseudoNull (𝒪 := 𝒪) M ↔ Module.length 𝒪 M < ⊤ := by
    have hres_iso : Module.length (ResidueField 𝒪) (ResidueField 𝒪⟦X⟧) = 1 := by
      rw [Module.length_eq_of_surjective hres_surj, Module.length_eq_rank, Module.rank_self]
      simp
    have hrest : Module.length 𝒪 M = Module.length 𝒪⟦X⟧ M := by
      have h := IsLocalRing.length_restrictScalars 𝒪 𝒪⟦X⟧ M
      rw [hres_iso, mul_one] at h
      exact h
    rw [hlenΛ, hrest]
  refine ⟨h1, hloc_iff, hlenΛ, hlen𝒪, fun _ ↦ ?_⟩
  rw [hlenΛ]
  constructor
  · intro hlt
    obtain ⟨s, hs_bot, hs_top⟩ :=
      isFiniteLength_iff_exists_compositionSeries.mp (Module.length_ne_top_iff.mp hlt.ne)
    have hfin_resΛ : Finite (ResidueField 𝒪⟦X⟧) := Finite.of_surjective _ hres_surj
    have hstep : ∀ k : Fin (s.length + 1), Finite (s k) := fun k ↦ by
      induction k using Fin.induction with
      | zero => rw [show s 0 = ⊥ from hs_bot]; infer_instance
      | succ i ih =>
        have hcov : s i.castSucc ⋖ s i.succ := s.step i
        let f : s i.castSucc →ₗ[𝒪⟦X⟧] s i.succ := Submodule.inclusion hcov.le
        have hsimp : IsSimpleModule 𝒪⟦X⟧ (s i.succ ⧸ LinearMap.range f) := by
          rwa [Submodule.range_inclusion, ← covBy_iff_quot_is_simple hcov.le]
        obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimp
        rw [IsLocalRing.eq_maximalIdeal hm] at e
        have _ : Finite (s i.succ ⧸ LinearMap.range f) :=
          @Finite.of_equiv _ _ hfin_resΛ e.symm.toEquiv
        have _ : Finite (LinearMap.range f) :=
          Finite.of_surjective f.rangeRestrict (fun ⟨y, hy⟩ ↦ by
            obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩)
        exact lamBase_finite_of_finite_sub_and_quot (LinearMap.range f)
    have _ : Finite (⊤ : Submodule 𝒪⟦X⟧ M) := hs_top ▸ hstep (Fin.last s.length)
    exact Finite.of_equiv _ (Submodule.topEquiv (R := 𝒪⟦X⟧) (M := M)).toEquiv
  · intro _
    have _ : IsArtinian 𝒪⟦X⟧ M := inferInstance
    exact Module.length_ne_top.lt_top

end PseudoNullModules

/-! ### 3. Pseudo-Isomorphisms and Canonical Characteristic Ideals -/

section PseudoIsoAndCharIdeal

/-- A $\Lambda$-linear map $\varphi : M \to_{\Lambda} N$ is a **pseudo-isomorphism** if both its
kernel and cokernel are pseudo-null $\Lambda$-modules. -/
@[expose]
def lamBaseIsPseudoIso {𝒪 : Type*} [CommRing 𝒪] {M N : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [AddCommGroup N] [Module 𝒪⟦X⟧ N] (φ : M →ₗ[𝒪⟦X⟧] N) : Prop :=
  lamBaseIsPseudoNull (𝒪 := 𝒪) (LinearMap.ker φ) ∧
    lamBaseIsPseudoNull (𝒪 := 𝒪) (N ⧸ LinearMap.range φ)

/-- The identity map is a pseudo-isomorphism. -/
@[simp]
theorem lamBase_isPseudoIso_id {𝒪 : Type*} [CommRing 𝒪] (M : Type*) [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] :
    lamBaseIsPseudoIso (𝒪 := 𝒪) (LinearMap.id (R := 𝒪⟦X⟧) (M := M)) :=
  ⟨by have _ : Subsingleton (LinearMap.ker (LinearMap.id (R := 𝒪⟦X⟧) (M := M))) := by
        rw [LinearMap.ker_id]; infer_instance
      exact lamBase_isPseudoNull_of_subsingleton _,
   by have _ : Subsingleton (M ⧸ LinearMap.range (LinearMap.id (R := 𝒪⟦X⟧) (M := M))) := by
        rw [LinearMap.range_id]; infer_instance
      exact lamBase_isPseudoNull_of_subsingleton _⟩

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

/-- **Height-$1$ Bijectivity Criterion for Pseudo-Isomorphisms**:
a $\Lambda$-linear map $\varphi : M \to_{\Lambda} N$ between finitely generated $\Lambda$-modules
is a pseudo-isomorphism if and only if $\varphi_{\mathfrak{p}} : M_{\mathfrak{p}} \to
N_{\mathfrak{p}}$ is bijective for every height-$1$ prime ideal $\mathfrak{p}$ of $\Lambda$. -/
theorem lamBase_isPseudoIso_iff_bijective_atHeightOne {M N : Type*}
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module.Finite 𝒪⟦X⟧ N]
    (φ : M →ₗ[𝒪⟦X⟧] N) :
    lamBaseIsPseudoIso (𝒪 := 𝒪) φ ↔
      ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
        Function.Bijective (LocalizedModule.map p.primeCompl φ) := by
  let _ : Module 𝒪 M := Module.compHom M (PowerSeries.C (R := 𝒪))
  have _ : IsScalarTower 𝒪 𝒪⟦X⟧ M := ⟨fun a f m ↦ by
    rw [Algebra.smul_def]; exact mul_smul (PowerSeries.C a) f m⟩
  let _ : Module 𝒪 N := Module.compHom N (PowerSeries.C (R := 𝒪))
  have _ : IsScalarTower 𝒪 𝒪⟦X⟧ N := ⟨fun a f n ↦ by
    rw [Algebra.smul_def]; exact mul_smul (PowerSeries.C a) f n⟩
  have _ : Module.Finite 𝒪⟦X⟧ (LinearMap.ker φ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have _ : Module.Finite 𝒪⟦X⟧ (N ⧸ LinearMap.range φ) := Module.Finite.quotient _ _
  rw [lamBaseIsPseudoIso, (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := LinearMap.ker φ)).2.1,
    (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := N ⧸ LinearMap.range φ)).2.1, ← forall_and]
  refine forall_congr' fun p ↦ ?_; rw [← forall_and]
  refine forall_congr' fun _ ↦ ?_; rw [← forall_and]
  refine forall_congr' fun _ ↦ ?_
  have hinj : Subsingleton (LocalizedModule.AtPrime p (LinearMap.ker φ)) ↔
      Function.Injective (LocalizedModule.map p.primeCompl φ) := by
    let e := (LinearMap.ker φ).localizedEquiv p.primeCompl
    have hker : LinearMap.ker (LocalizedModule.map p.primeCompl φ) =
        (LinearMap.ker φ).localized p.primeCompl :=
      (LinearMap.localized'_ker_eq_ker_localizedMap (Localization.AtPrime p) p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl M) (LocalizedModule.mkLinearMap p.primeCompl N)
        φ).symm
    rw [← LinearMap.ker_eq_bot, hker, ← Submodule.subsingleton_iff_eq_bot]
    exact ⟨fun _ ↦ Equiv.subsingleton e.toEquiv, fun _ ↦ Equiv.subsingleton e.symm.toEquiv⟩
  have hsurj : Subsingleton (LocalizedModule.AtPrime p (N ⧸ LinearMap.range φ)) ↔
      Function.Surjective (LocalizedModule.map p.primeCompl φ) :=
    (LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker p.primeCompl φ).symm
  rw [hinj, hsurj]; rfl

omit [IsAdicComplete (maximalIdeal 𝒪) 𝒪] in
/-- Every finitely generated torsion $\Lambda$-module has a nonzero global annihilator. -/
theorem lamBase_exists_nonzero_annihilator {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M) :
    ∃ a : 𝒪⟦X⟧, a ≠ 0 ∧ a ∈ Module.annihilator 𝒪⟦X⟧ M := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪⟦X⟧) (M := M)
  have hkill : ∀ m ∈ s, ∃ r : 𝒪⟦X⟧, r ≠ 0 ∧ r • m = 0 := fun m _ ↦ by
    obtain ⟨r, hr⟩ := @hM m
    exact ⟨r.1, mem_nonZeroDivisors_iff_ne_zero.mp r.2, hr⟩
  choose r hr_ne hr_kill using hkill
  refine ⟨∏ m ∈ s.attach, r m.1 m.2, Finset.prod_ne_zero_iff.mpr fun m _ ↦ hr_ne m.1 m.2, ?_⟩
  rw [Module.mem_annihilator]
  intro x
  have hx : x ∈ Submodule.span 𝒪⟦X⟧ (s : Set M) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun u v _ _ hu hv ↦ by rw [smul_add, hu, hv, add_zero])
    (fun c u _ hu ↦ by rw [smul_comm, hu, smul_zero]) hx
  obtain ⟨t, ht⟩ :=
    Finset.dvd_prod_of_mem (fun m : {x // x ∈ s} ↦ r m.1 m.2) (Finset.mem_attach s ⟨y, hy⟩)
  rw [ht, mul_comm, mul_smul, hr_kill y hy, smul_zero]

/-- **Composition of Pseudo-Isomorphisms**:
the composition of two pseudo-isomorphisms between finitely generated $\Lambda$-modules is a
pseudo-isomorphism. -/
theorem lamBase_pseudoIso_comp {M N P : Type*}
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module.Finite 𝒪⟦X⟧ N]
    [AddCommGroup P] [Module 𝒪⟦X⟧ P] [Module.Finite 𝒪⟦X⟧ P]
    {φ : M →ₗ[𝒪⟦X⟧] N} {ψ : N →ₗ[𝒪⟦X⟧] P}
    (hφ : lamBaseIsPseudoIso (𝒪 := 𝒪) φ) (hψ : lamBaseIsPseudoIso (𝒪 := 𝒪) ψ) :
    lamBaseIsPseudoIso (𝒪 := 𝒪) (ψ.comp φ) := by
  rw [lamBase_isPseudoIso_iff_bijective_atHeightOne] at hφ hψ ⊢
  intro p _ hp
  have hcomp : (LocalizedModule.map p.primeCompl (ψ.comp φ) : _ → _) =
      (LocalizedModule.map p.primeCompl ψ) ∘ (LocalizedModule.map p.primeCompl φ) := by
    funext x
    exact LocalizedModule.induction_on (fun m s ↦ by simp [LocalizedModule.map_mk]) x
  rw [hcomp]
  exact (hψ p hp).comp (hφ p hp)

/-- **Symmetry of Pseudo-Isomorphism on Finitely Generated Torsion Modules**:
if $\varphi : M \to_{\Lambda} N$ is a pseudo-isomorphism between finitely generated torsion
$\Lambda$-modules, then there exists a reverse pseudo-isomorphism $\psi : N \to_{\Lambda} M$. -/
theorem lamBase_pseudoIso_symm {M N : Type*}
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module.Finite 𝒪⟦X⟧ N]
    (hM : Module.IsTorsion 𝒪⟦X⟧ M) (hN : Module.IsTorsion 𝒪⟦X⟧ N)
    {φ : M →ₗ[𝒪⟦X⟧] N} (hφ : lamBaseIsPseudoIso (𝒪 := 𝒪) φ) :
    ∃ ψ : N →ₗ[𝒪⟦X⟧] M, lamBaseIsPseudoIso (𝒪 := 𝒪) ψ := by
  obtain ⟨aM, haM_ne, haM_ann⟩ := lamBase_exists_nonzero_annihilator (𝒪 := 𝒪) hM
  obtain ⟨aN, haN_ne, haN_ann⟩ := lamBase_exists_nonzero_annihilator (𝒪 := 𝒪) hN
  let a : 𝒪⟦X⟧ := aM * aN
  have ha_ne : a ≠ 0 := mul_ne_zero haM_ne haN_ne
  obtain ⟨k₁, hk₁⟩ := (lamBase_height_ge_two_iff _).1.mp hφ.1
  obtain ⟨k₂, hk₂⟩ := (lamBase_height_ge_two_iff _).1.mp hφ.2
  let J : Ideal 𝒪⟦X⟧ := Module.annihilator 𝒪⟦X⟧ (LinearMap.ker φ) ⊓
    Module.annihilator 𝒪⟦X⟧ (N ⧸ LinearMap.range φ)
  have hJ2 : (2 : ℕ∞) ≤ J.height := (lamBase_height_ge_two_iff J).1.mpr
    ⟨k₁ + k₂, le_inf ((Ideal.pow_le_pow_right (Nat.le_add_right k₁ k₂)).trans hk₁)
      ((Ideal.pow_le_pow_right (Nat.le_add_left k₂ k₁)).trans hk₂)⟩
  let S : Set (Ideal 𝒪⟦X⟧) := (Ideal.span {a}).minimalPrimes
  have hSfin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing 𝒪⟦X⟧ (Ideal.span {a})
  have hnot_sub : ¬ (J : Set 𝒪⟦X⟧) ⊆ ⋃ p ∈ S, (p : Set 𝒪⟦X⟧) := by
    rw [Ideal.subset_union_prime_finite hSfin ⊥ ⊥ (fun p hp _ _ ↦ hp.isPrime)]
    rintro ⟨p, hp, hJp⟩
    have _ := hp.isPrime
    exact absurd ((hJ2.trans (Ideal.height_mono hJp)).trans
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp)) (by decide)
  obtain ⟨s, hsJ, hs_not⟩ := Set.not_subset.mp hnot_sub
  have hs_notp : ∀ p ∈ S, s ∉ p := fun p hp hsp ↦ hs_not (Set.mem_biUnion hp hsp)
  have hex_lift : ∀ y : N, ∃ x : M, φ x = s • y := fun y ↦ by
    have hq : s • (Submodule.Quotient.mk y : N ⧸ LinearMap.range φ) = 0 :=
      Module.mem_annihilator.mp hsJ.2 _
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hq
  choose lift hlift using hex_lift
  have hwell : ∀ (y : N) (x : M), φ x = s • y → s • x = s • lift y := fun y x hx ↦ by
    have hker : x - lift y ∈ LinearMap.ker φ := by
      rw [LinearMap.mem_ker, map_sub, hx, hlift y, sub_self]
    have h0 : s • (x - lift y) = 0 :=
      congr_arg Subtype.val (Module.mem_annihilator.mp hsJ.1 ⟨x - lift y, hker⟩)
    rwa [smul_sub, sub_eq_zero] at h0
  let ψ : N →ₗ[𝒪⟦X⟧] M :=
    { toFun := fun y ↦ s • lift y
      map_add' := fun y₁ y₂ ↦ by
        rw [← smul_add]
        exact (hwell _ _ (by rw [map_add, hlift, hlift, smul_add])).symm
      map_smul' := fun r y ↦ by
        simp only [RingHom.id_apply]
        rw [smul_comm r s]
        exact (hwell _ _ (by rw [map_smul, hlift, smul_comm])).symm }
  have hcomp1 : ∀ x : M, ψ (φ x) = (s * s) • x := fun x ↦ by
    change s • lift (φ x) = (s * s) • x
    rw [mul_smul, ← hwell (φ x) (s • x) (map_smul φ s x)]
  have hcomp2 : ∀ y : N, φ (ψ y) = (s * s) • y := fun y ↦ by
    change φ (s • lift y) = (s * s) • y
    rw [map_smul, hlift y, mul_smul]
  refine ⟨ψ, (lamBase_isPseudoIso_iff_bijective_atHeightOne ψ).mpr fun p _ hp ↦ ?_⟩
  by_cases hap : a ∈ p
  · have hp_min : p ∈ S := by
      obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le
        ((Ideal.span_singleton_le_iff_mem p).mpr hap)
      have _ := hq.isPrime
      have hqne : q ≠ ⊥ := fun hb ↦ ha_ne (by
        have : a ∈ (⊥ : Ideal 𝒪⟦X⟧) := hb ▸ hq.le (Ideal.subset_span rfl)
        simpa using this)
      have hq1 : p.height ≤ q.height := by
        rw [hp]
        exact le_trans (by simp)
          (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hqne))
      exact (q.eq_of_le_of_height_le hqp hq1) ▸ hq
    have hss_mem : s * s ∈ p.primeCompl :=
      p.primeCompl.mul_mem (hs_notp p hp_min) (hs_notp p hp_min)
    have hunit := IsLocalization.map_units (Localization.AtPrime p) ⟨s * s, hss_mem⟩
    constructor
    · intro x₁ x₂ hEq
      have hsmul : ∀ z : LocalizedModule.AtPrime p N,
          LocalizedModule.map p.primeCompl φ (LocalizedModule.map p.primeCompl ψ z) =
            (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) (s * s)) • z := fun z ↦
        LocalizedModule.induction_on (fun y t ↦ by
          rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hcomp2,
            algebraMap_smul, LocalizedModule.smul'_mk]) z
      have h1 : (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) (s * s)) • x₁ =
          (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) (s * s)) • x₂ := by
        rw [← hsmul x₁, ← hsmul x₂, hEq]
      have := congr_arg (fun z ↦ ((hunit.unit⁻¹ : (Localization.AtPrime p)ˣ) :
        Localization.AtPrime p) • z) h1
      simpa [smul_smul, Units.inv_mul] using this
    · intro z
      exact LocalizedModule.induction_on (fun x t ↦
        ⟨LocalizedModule.mk (φ x) (t * ⟨s * s, hss_mem⟩), by
          rw [LocalizedModule.map_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.mk_smul, hcomp1 x, mul_smul]⟩) z
  · have _ := lamBase_subsingleton_localized_of_mem_ann (Ideal.mul_mem_right aN _ haM_ann) hap
    have _ := lamBase_subsingleton_localized_of_mem_ann (Ideal.mul_mem_left _ aM haN_ann) hap
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end PseudoIsoAndCharIdeal

section CharIdeal

/-- Local length exponent $e_{\mathfrak{p}}(M) =
\mathrm{length}_{\Lambda_{\mathfrak{p}}}(M_{\mathfrak{p}}) \in \mathbb{N}_{\infty}$ of a
$\Lambda$-module $M$ at a prime ideal $\mathfrak{p}$ of $\Lambda$. -/
@[expose]
def lamBaseLocalExp {𝒪 : Type*} [CommRing 𝒪] (p : Ideal 𝒪⟦X⟧) [p.IsPrime] (M : Type*)
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] : ℕ∞ :=
  Module.length (Localization.AtPrime p) (LocalizedModule.AtPrime p M)

/-- The local length exponent of any subsingleton module is $0$. -/
@[simp]
theorem lamBase_localExp_of_subsingleton {𝒪 : Type*} [CommRing 𝒪] (p : Ideal 𝒪⟦X⟧) [p.IsPrime]
    (M : Type*) [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Subsingleton M] :
    lamBaseLocalExp (𝒪 := 𝒪) p M = 0 := by
  have _ : Subsingleton (LocalizedModule.AtPrime p M) :=
    ⟨fun x y ↦ LocalizedModule.induction_on₂ (fun _ _ _ _ ↦ by
      rw [LocalizedModule.mk_eq]; exact ⟨1, Subsingleton.elim _ _⟩) x y⟩
  exact Module.length_eq_zero

/-- Single-prime factor appearing in the characteristic ideal product:
$\mathfrak{p}^{e_{\mathfrak{p}}(M)}$ if $\mathfrak{p}$ is a height-$1$ prime, and $1 = \top$
otherwise. -/
@[expose]
def lamBaseCharFactor {𝒪 : Type*} [CommRing 𝒪] (M : Type*) [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    (p : Ideal 𝒪⟦X⟧) : Ideal 𝒪⟦X⟧ :=
  @dite _ (p.IsPrime ∧ p.height = 1) (Classical.propDecidable _)
    (fun hp ↦ let _ := hp.1; p ^ (lamBaseLocalExp (𝒪 := 𝒪) p M).toNat)
    (fun _ ↦ 1)

/-- At a height-$1$ prime $\mathfrak{p}$, `lamBaseCharFactor M p` equals
$\mathfrak{p}^{e_{\mathfrak{p}}(M)}$. -/
theorem lamBase_charFactor_of_height_one {𝒪 : Type*} [CommRing 𝒪] {M : Type*} [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] (p : Ideal 𝒪⟦X⟧) [p.IsPrime] (hp : p.height = 1) :
    lamBaseCharFactor (𝒪 := 𝒪) M p = p ^ (lamBaseLocalExp (𝒪 := 𝒪) p M).toNat := by
  unfold lamBaseCharFactor; split_ifs with hc; · rfl
  · exact absurd ⟨‹_›, hp⟩ hc

/-- Outside height-$1$ prime ideals, `lamBaseCharFactor M p` is trivial (`1`). -/
theorem lamBase_charFactor_of_not_height_one {𝒪 : Type*} [CommRing 𝒪] {M : Type*}
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] {p : Ideal 𝒪⟦X⟧} (hp : ¬ (p.IsPrime ∧ p.height = 1)) :
    lamBaseCharFactor (𝒪 := 𝒪) M p = 1 := by
  unfold lamBaseCharFactor; split_ifs; rfl

/-- Canonical **characteristic ideal** of a finitely generated torsion $\Lambda$-module $M$:
$\mathrm{char}_{\Lambda}(M) = \prod_{\mathrm{ht}(\mathfrak{p}) = 1}
\mathfrak{p}^{e_{\mathfrak{p}}(M)}$. -/
@[expose]
def lamBaseCharIdeal {𝒪 : Type*} [CommRing 𝒪] (M : Type*) [AddCommGroup M]
    [Module 𝒪⟦X⟧ M] : Ideal 𝒪⟦X⟧ :=
  ∏ᶠ (p : Ideal 𝒪⟦X⟧), lamBaseCharFactor (𝒪 := 𝒪) M p

/-- The characteristic ideal of any subsingleton $\Lambda$-module is $\top$. -/
@[simp]
theorem lamBase_charIdeal_of_subsingleton {𝒪 : Type*} [CommRing 𝒪] (M : Type*)
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Subsingleton M] : lamBaseCharIdeal (𝒪 := 𝒪) M = ⊤ := by
  rw [lamBaseCharIdeal, finprod_eq_one_of_forall_eq_one, Ideal.one_eq_top]
  intro p; unfold lamBaseCharFactor; split_ifs with hc
  · have _ := hc.1; simp
  · rfl

variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]

/-- Finiteness of local length exponents and finite height-$1$ support for every finitely generated
torsion $\Lambda$-module. -/
theorem lamBase_localExp_finite_and_support {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (hM : Module.IsTorsion 𝒪⟦X⟧ M) :
    (∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 → lamBaseLocalExp (𝒪 := 𝒪) p M < ⊤) ∧
      (Function.mulSupport (lamBaseCharFactor (𝒪 := 𝒪) M)).Finite := by
  obtain ⟨a, ha_ne, ha_ann⟩ := lamBase_exists_nonzero_annihilator (𝒪 := 𝒪) hM
  have hfin : ∀ (p : Ideal 𝒪⟦X⟧) [p.IsPrime], p.height = 1 →
      lamBaseLocalExp (𝒪 := 𝒪) p M < ⊤ := fun p _ hp ↦ by
    have _ : IsDiscreteValuationRing (Localization.AtPrime p) := lamBase_isDVR_atHeightOne p hp
    have _ : Module.Finite (Localization.AtPrime p) (LocalizedModule.AtPrime p M) := by
      obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := 𝒪⟦X⟧) (M := M)
      refine Module.finite_def.mpr (Submodule.fg_def.mpr
        ⟨(LocalizedModule.mkLinearMap p.primeCompl M) '' (s : Set M),
          s.finite_toSet.image _, eq_top_iff.mpr fun z _ ↦ ?_⟩)
      exact LocalizedModule.induction_on (fun m t ↦ by
        have hm : m ∈ Submodule.span 𝒪⟦X⟧ (s : Set M) := hs.symm ▸ Submodule.mem_top
        have hmk : LocalizedModule.mk m t =
            (Localization.mk (1 : 𝒪⟦X⟧) t : Localization.AtPrime p) •
              LocalizedModule.mkLinearMap p.primeCompl M m := by
          rw [LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_smul_mk, one_smul, mul_one]
        rw [hmk]
        refine Submodule.smul_mem _ _ ?_
        refine Submodule.span_induction
          (fun y hy ↦ Submodule.subset_span (Set.mem_image_of_mem _ hy))
          (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun r y _ hy ↦ by
            have hsm : LocalizedModule.mkLinearMap p.primeCompl M (r • y) =
                algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) r •
                  LocalizedModule.mkLinearMap p.primeCompl M y := by
              rw [algebraMap_smul, map_smul]
            rw [hsm]
            exact Submodule.smul_mem _ _ hy) hm) z
    have htors : Module.IsTorsion (Localization.AtPrime p) (LocalizedModule.AtPrime p M) := by
      intro z
      have ha_loc_ne : algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) a ≠ 0 := fun h0 ↦ ha_ne <|
        IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors
          (by simpa using h0)
      refine ⟨⟨algebraMap _ _ a, mem_nonZeroDivisors_of_ne_zero ha_loc_ne⟩, ?_⟩
      exact LocalizedModule.induction_on (fun m t ↦ by
        change (algebraMap 𝒪⟦X⟧ (Localization.AtPrime p) a) • LocalizedModule.mk m t = 0
        rw [algebraMap_smul, LocalizedModule.smul'_mk, Module.mem_annihilator.mp ha_ann,
          LocalizedModule.zero_mk]) z
    obtain ⟨ι, _, q, hq, e, ⟨eqv⟩⟩ := Module.equiv_directSum_of_isTorsion htors
    rw [lamBaseLocalExp, eqv.length_eq,
      (DirectSum.linearEquivFunOnFintype _ _ _).length_eq, Module.length_pi_of_fintype]
    refine WithTop.sum_lt_top.mpr fun i _ ↦ ?_
    have hq_span : Submodule.span (Localization.AtPrime p) {q i ^ e i} =
        Ideal.span {q i ^ e i} := rfl
    rw [hq_span, weierPrep_length_quotient_span_singleton, AddValuation.map_pow,
      addVal_uniformizer (hq i)]
    exact ENat.natCast_lt_top _
  refine ⟨hfin, (Ideal.finite_minimalPrimes_of_isNoetherianRing 𝒪⟦X⟧ (Ideal.span {a})).subset
    fun p hp_supp ↦ ?_⟩
  rw [Function.mem_mulSupport, lamBaseCharFactor] at hp_supp
  split_ifs at hp_supp with hc
  · rcases hc with ⟨hp_prime, hht1⟩
    have hap : a ∈ p := by
      by_contra ha_np
      have _ := lamBase_subsingleton_localized_of_mem_ann ha_ann ha_np
      have h0 : lamBaseLocalExp (𝒪 := 𝒪) p M = 0 := Module.length_eq_zero
      exact hp_supp (by simp [h0])
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le
      ((Ideal.span_singleton_le_iff_mem p).mpr hap)
    have _ := hq.isPrime
    have hqne : q ≠ ⊥ := fun hb ↦ ha_ne (by
      have : a ∈ (⊥ : Ideal 𝒪⟦X⟧) := hb ▸ hq.le (Ideal.subset_span rfl)
      simpa using this)
    have hq1 : p.height ≤ q.height := by
      rw [hht1]
      exact le_trans (by simp)
        (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr hqne))
    exact (q.eq_of_le_of_height_le hqp hq1) ▸ hq
  · exact absurd rfl hp_supp

/-- **Pseudo-Null Modules Have Trivial Characteristic Ideal**:
if $M$ is finitely generated and pseudo-null, then $\mathrm{char}_{\Lambda}(M) = \top$. -/
theorem lamBase_charIdeal_of_pseudoNull {M : Type*} [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [Module.Finite 𝒪⟦X⟧ M] (h : lamBaseIsPseudoNull (𝒪 := 𝒪) M) :
    lamBaseCharIdeal (𝒪 := 𝒪) M = ⊤ := by
  let _ : Module 𝒪 M := Module.compHom M (PowerSeries.C (R := 𝒪))
  have _ : IsScalarTower 𝒪 𝒪⟦X⟧ M := ⟨fun a f m ↦ by
    rw [Algebra.smul_def]; exact mul_smul (PowerSeries.C a) f m⟩
  have hall := (lamBase_pseudoNull_tfae (𝒪 := 𝒪) (M := M)).2.1.mp h
  rw [lamBaseCharIdeal, finprod_eq_one_of_forall_eq_one, Ideal.one_eq_top]
  intro p
  by_cases hc : p.IsPrime ∧ p.height = 1
  · have _ := hc.1
    rw [lamBase_charFactor_of_height_one p hc.2]
    have _ := hall p hc.2
    have h0 : lamBaseLocalExp (𝒪 := 𝒪) p M = 0 := Module.length_eq_zero
    simp [h0]
  · exact lamBase_charFactor_of_not_height_one hc

/-- **Preservation of Characteristic Ideal under Pseudo-Isomorphism**:
if $\varphi : M \to_{\Lambda} N$ is a pseudo-isomorphism of finitely generated $\Lambda$-modules,
then $\mathrm{char}_{\Lambda}(M) = \mathrm{char}_{\Lambda}(N)$. -/
theorem lamBase_charIdeal_of_pseudoIso {M N : Type*}
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module.Finite 𝒪⟦X⟧ N]
    {φ : M →ₗ[𝒪⟦X⟧] N} (hφ : lamBaseIsPseudoIso (𝒪 := 𝒪) φ) :
    lamBaseCharIdeal (𝒪 := 𝒪) M = lamBaseCharIdeal (𝒪 := 𝒪) N := by
  have hbij := (lamBase_isPseudoIso_iff_bijective_atHeightOne φ).mp hφ
  rw [lamBaseCharIdeal, lamBaseCharIdeal]
  congr 1; ext p
  by_cases hc : p.IsPrime ∧ p.height = 1
  · have _ := hc.1
    rw [lamBase_charFactor_of_height_one p hc.2, lamBase_charFactor_of_height_one p hc.2]
    let e : LocalizedModule.AtPrime p M ≃ₗ[Localization.AtPrime p]
        LocalizedModule.AtPrime p N :=
      LinearEquiv.ofBijective (LocalizedModule.map p.primeCompl φ) (hbij p hc.2)
    have hlen : lamBaseLocalExp (𝒪 := 𝒪) p M = lamBaseLocalExp (𝒪 := 𝒪) p N := e.length_eq
    rw [hlen]
  · rw [lamBase_charFactor_of_not_height_one hc, lamBase_charFactor_of_not_height_one hc]

/-- **Exact Multiplicativity of Characteristic Ideals in Short Exact Sequences**:
if $0 \to M' \xrightarrow{i} M \xrightarrow{q} M'' \to 0$ is exact of finitely generated torsion
$\Lambda$-modules, then
$\mathrm{char}_{\Lambda}(M) = \mathrm{char}_{\Lambda}(M') \cdot \mathrm{char}_{\Lambda}(M'')$. -/
theorem lamBase_charIdeal_mul_of_exact {M' M M'' : Type*}
    [AddCommGroup M'] [Module 𝒪⟦X⟧ M'] [Module.Finite 𝒪⟦X⟧ M']
    [AddCommGroup M] [Module 𝒪⟦X⟧ M]
    [AddCommGroup M''] [Module 𝒪⟦X⟧ M''] [Module.Finite 𝒪⟦X⟧ M'']
    (hM' : Module.IsTorsion 𝒪⟦X⟧ M') (hM'' : Module.IsTorsion 𝒪⟦X⟧ M'')
    {i : M' →ₗ[𝒪⟦X⟧] M} {q : M →ₗ[𝒪⟦X⟧] M''}
    (hi : Function.Injective i) (hq : Function.Surjective q) (hex : Function.Exact i q) :
    lamBaseCharIdeal (𝒪 := 𝒪) M =
      lamBaseCharIdeal (𝒪 := 𝒪) M' * lamBaseCharIdeal (𝒪 := 𝒪) M'' := by
  obtain ⟨hfin', hsupp'⟩ := lamBase_localExp_finite_and_support (𝒪 := 𝒪) hM'
  obtain ⟨hfin'', hsupp''⟩ := lamBase_localExp_finite_and_support (𝒪 := 𝒪) hM''
  rw [lamBaseCharIdeal, lamBaseCharIdeal, lamBaseCharIdeal, ← finprod_mul_distrib hsupp' hsupp'']
  congr 1; ext p
  by_cases hc : p.IsPrime ∧ p.height = 1
  · have _ := hc.1
    rw [lamBase_charFactor_of_height_one p hc.2, lamBase_charFactor_of_height_one p hc.2,
      lamBase_charFactor_of_height_one p hc.2, ← pow_add]
    have hadd : lamBaseLocalExp (𝒪 := 𝒪) p M =
        lamBaseLocalExp (𝒪 := 𝒪) p M' + lamBaseLocalExp (𝒪 := 𝒪) p M'' :=
      Module.length_eq_add_of_exact _ _ (LocalizedModule.map_injective p.primeCompl i hi)
        (LocalizedModule.map_surjective p.primeCompl q hq)
        (LocalizedModule.map_exact p.primeCompl i q hex)
    rw [hadd, ENat.toNat_add (hfin' p hc.2).ne (hfin'' p hc.2).ne]
  · rw [lamBase_charFactor_of_not_height_one hc, lamBase_charFactor_of_not_height_one hc,
      lamBase_charFactor_of_not_height_one hc, mul_one]

/-- **Characteristic Ideal of Cyclic Quotients**:
for every nonzero $f \in \mathcal{O}\llbracket T \rrbracket$,
$\mathrm{char}_{\Lambda}(\Lambda / (f)) = (f)$. -/
theorem lamBase_charIdeal_quot_span_singleton {f : 𝒪⟦X⟧} (hf : f ≠ 0) :
    lamBaseCharIdeal (𝒪 := 𝒪) (𝒪⟦X⟧ ⧸ Ideal.span {f}) = Ideal.span {f} := by
  have htors_cyc : ∀ {g : 𝒪⟦X⟧}, g ≠ 0 → Module.IsTorsion 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {g}) :=
    fun {g} hg x ↦ ⟨⟨g, mem_nonZeroDivisors_of_ne_zero hg⟩, by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk (Ideal.span {g}) (g * r) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right r _ (Ideal.subset_span rfl)⟩
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hf
  | h₂ u hu =>
    have _ : Subsingleton (𝒪⟦X⟧ ⧸ Ideal.span {u}) := by
      rw [Ideal.span_singleton_eq_top.mpr hu]; infer_instance
    rw [lamBase_charIdeal_of_subsingleton, Ideal.span_singleton_eq_top.mpr hu]
  | h₃ a p ha0 hp ih =>
    let iMap : (𝒪⟦X⟧ ⧸ Ideal.span {a}) →ₗ[𝒪⟦X⟧] (𝒪⟦X⟧ ⧸ Ideal.span {p * a}) :=
      Submodule.liftQ (Ideal.span {a}) ((Ideal.span {p * a}).mkQ.comp (LinearMap.mulLeft 𝒪⟦X⟧ p))
        fun x hx ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
          exact ⟨c, by change p * (a * c) = p * a * c; ring⟩
    let qMap : (𝒪⟦X⟧ ⧸ Ideal.span {p * a}) →ₗ[𝒪⟦X⟧] (𝒪⟦X⟧ ⧸ Ideal.span {p}) :=
      Submodule.liftQ (Ideal.span {p * a}) (Ideal.span {p}).mkQ fun x hx ↦ by
        rw [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Ideal.mem_span_singleton]
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hx
        exact ⟨a * c, by ring⟩
    have hi_inj : Function.Injective iMap := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker] at hx
      change Ideal.Quotient.mk (Ideal.span {p * a}) (p * r) = 0 at hx
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hx)
      rw [Submodule.mem_bot]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr
        (Ideal.mem_span_singleton.mpr ⟨c, mul_left_cancel₀ hp.ne_zero (by rw [hc]; ring)⟩)
    have hq_surj : Function.Surjective qMap := fun y ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact ⟨Ideal.Quotient.mk _ r, rfl⟩
    have hex_pq : Function.Exact iMap qMap := by
      rw [LinearMap.exact_iff]
      ext x
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      change Ideal.Quotient.mk (Ideal.span {p}) r = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, rfl⟩; exact ⟨Ideal.Quotient.mk _ c, rfl⟩
      · rintro ⟨y, hy⟩
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
        change Ideal.Quotient.mk (Ideal.span {p * a}) (p * c) =
          Ideal.Quotient.mk (Ideal.span {p * a}) r at hy
        obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq).mp hy)
        exact ⟨c - a * d, by
          calc r = p * c - (p * c - r) := by ring
            _ = p * c - p * a * d := by rw [hd]
            _ = p * (c - a * d) := by ring⟩
    rw [lamBase_charIdeal_mul_of_exact (htors_cyc ha0) (htors_cyc hp.ne_zero) hi_inj hq_surj hex_pq,
      ih ha0]
    have hchar_p : lamBaseCharIdeal (𝒪 := 𝒪) (𝒪⟦X⟧ ⧸ Ideal.span {p}) = Ideal.span {p} := by
      have _ : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
      have hp_ht1 : (Ideal.span {p}).height = 1 := lamBase_height_span_prime hp
      have hother : ∀ q ≠ Ideal.span {p},
          lamBaseCharFactor (𝒪 := 𝒪) (𝒪⟦X⟧ ⧸ Ideal.span {p}) q = 1 := fun q hqne ↦ by
        by_cases hc : q.IsPrime ∧ q.height = 1
        · have _ := hc.1
          rw [lamBase_charFactor_of_height_one q hc.2]
          have hp_nq : p ∉ q := fun hpq ↦ hqne
            ((Ideal.span {p}).eq_of_le_of_height_le ((Ideal.span_singleton_le_iff_mem q).mpr hpq)
              (hp_ht1 ▸ hc.2.le)).symm
          have hp_ann : p ∈ Module.annihilator 𝒪⟦X⟧ (𝒪⟦X⟧ ⧸ Ideal.span {p}) :=
            Module.mem_annihilator.mpr fun m ↦ by
              obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective m
              change Ideal.Quotient.mk (Ideal.span {p}) (p * g) = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.mul_mem_right g _ (Ideal.subset_span rfl)
          have _ := lamBase_subsingleton_localized_of_mem_ann hp_ann hp_nq
          have h0 : lamBaseLocalExp (𝒪 := 𝒪) q (𝒪⟦X⟧ ⧸ Ideal.span {p}) = 0 := Module.length_eq_zero
          simp [h0]
        · exact lamBase_charFactor_of_not_height_one hc
      rw [lamBaseCharIdeal, finprod_eq_single _ (Ideal.span {p}) hother,
        lamBase_charFactor_of_height_one (Ideal.span {p}) hp_ht1]
      let R := Localization.AtPrime (Ideal.span {p})
      have _ : IsDiscreteValuationRing R :=
        lamBase_isDVR_atHeightOne (Ideal.span {p}) hp_ht1
      have hirr : Irreducible (algebraMap 𝒪⟦X⟧ R p) := by
        rw [irreducible_iff_uniformizer,
          ← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {p}) R,
          Ideal.map_span, Set.image_singleton]
      let e0 := IsLocalizedModule.linearEquiv (Ideal.span {p}).primeCompl
        (LocalizedModule.mkLinearMap (Ideal.span {p}).primeCompl (𝒪⟦X⟧ ⧸ Ideal.span {p}))
        ((Ideal.span {p}).toLocalizedQuotient' R (Ideal.span {p}).primeCompl
          (Algebra.linearMap 𝒪⟦X⟧ R))
      let e1 : LocalizedModule.AtPrime (Ideal.span {p}) (𝒪⟦X⟧ ⧸ Ideal.span {p}) ≃ₗ[R]
          R ⧸ (Ideal.span {p}).localized' R (Ideal.span {p}).primeCompl
            (Algebra.linearMap 𝒪⟦X⟧ R) :=
        LinearEquiv.ofBijective
          (e0.toLinearMap.extendScalarsOfIsLocalization (Ideal.span {p}).primeCompl R)
          e0.bijective
      have hsp : (Ideal.span {p}).localized' R (Ideal.span {p}).primeCompl
          (Algebra.linearMap 𝒪⟦X⟧ R) = Ideal.span {algebraMap 𝒪⟦X⟧ R p} := by
        rw [Submodule.localized'_span, Set.image_singleton]; rfl
      let e2 := e1.trans (Submodule.quotEquivOfEq _ _ hsp)
      have hexp1 : lamBaseLocalExp (𝒪 := 𝒪) (Ideal.span {p}) (𝒪⟦X⟧ ⧸ Ideal.span {p}) = 1 := by
        rw [lamBaseLocalExp, e2.length_eq, weierPrep_length_quotient_span_singleton,
          addVal_uniformizer hirr]
      rw [hexp1]; simp
    rw [hchar_p, Ideal.span_singleton_mul_span_singleton, mul_comm]

/-- **Binary Product Multiplicativity of Characteristic Ideals**:
$\mathrm{char}_{\Lambda}(M \times N) = \mathrm{char}_{\Lambda}(M) \cdot
\mathrm{char}_{\Lambda}(N)$ for finitely generated torsion $\Lambda$-modules $M, N$. -/
theorem lamBase_charIdeal_prod {M N : Type*}
    [AddCommGroup M] [Module 𝒪⟦X⟧ M] [Module.Finite 𝒪⟦X⟧ M]
    [AddCommGroup N] [Module 𝒪⟦X⟧ N] [Module.Finite 𝒪⟦X⟧ N]
    (hM : Module.IsTorsion 𝒪⟦X⟧ M) (hN : Module.IsTorsion 𝒪⟦X⟧ N) :
    lamBaseCharIdeal (𝒪 := 𝒪) (M × N) =
      lamBaseCharIdeal (𝒪 := 𝒪) M * lamBaseCharIdeal (𝒪 := 𝒪) N :=
  lamBase_charIdeal_mul_of_exact hM hN LinearMap.inl_injective LinearMap.snd_surjective .inl_snd

/-- **Finite Product Multiplicativity of Characteristic Ideals**:
for any finite family of finitely generated torsion $\Lambda$-modules $\{F_{i}\}_{i \in \iota}$,
$\mathrm{char}_{\Lambda}(\prod_{i} F_{i}) = \prod_{i} \mathrm{char}_{\Lambda}(F_{i})$. -/
theorem lamBase_charIdeal_pi {ι : Type*} [Fintype ι] (F : ι → Type*)
    [∀ i, AddCommGroup (F i)] [∀ i, Module 𝒪⟦X⟧ (F i)] [∀ i, Module.Finite 𝒪⟦X⟧ (F i)]
    (hF : ∀ i, Module.IsTorsion 𝒪⟦X⟧ (F i)) :
    lamBaseCharIdeal (𝒪 := 𝒪) (∀ i, F i) = ∏ i, lamBaseCharIdeal (𝒪 := 𝒪) (F i) := by
  have hfin : ∀ (n : ℕ) (G : Fin n → Type _) [∀ i, AddCommGroup (G i)]
      [∀ i, Module 𝒪⟦X⟧ (G i)] [∀ i, Module.Finite 𝒪⟦X⟧ (G i)],
      (∀ i, Module.IsTorsion 𝒪⟦X⟧ (G i)) →
      lamBaseCharIdeal (𝒪 := 𝒪) (∀ i, G i) = ∏ i, lamBaseCharIdeal (𝒪 := 𝒪) (G i) := by
    intro n
    induction n with
    | zero =>
      intro G _ _ _ _
      rw [Fin.prod_univ_zero, lamBase_charIdeal_of_subsingleton, Ideal.one_eq_top]
    | succ n ih =>
      intro G _ _ _ hG
      let eqv : (∀ i : Fin (n + 1), G i) ≃ₗ[𝒪⟦X⟧] G 0 × (∀ i : Fin n, G i.succ) :=
        { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
          invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := fun f ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hpi : lamBaseIsPseudoIso (𝒪 := 𝒪) eqv.toLinearMap :=
        (lamBase_isPseudoIso_iff_bijective_atHeightOne _).mpr fun p _ _ ↦
          ⟨LocalizedModule.map_injective p.primeCompl _ eqv.injective,
           LocalizedModule.map_surjective p.primeCompl _ eqv.surjective⟩
      have htors_tail : Module.IsTorsion 𝒪⟦X⟧ (∀ i : Fin n, G i.succ) := fun x ↦ by
        choose r hr using fun i ↦ @hG i.succ (x i)
        refine ⟨∏ i, r i, funext fun i ↦ ?_⟩
        obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
        have hval : ((∏ j, r j : nonZeroDivisors 𝒪⟦X⟧) : 𝒪⟦X⟧) = (r i : 𝒪⟦X⟧) * (t : 𝒪⟦X⟧) := by
          simpa using congr_arg Subtype.val ht
        have hri : (r i : 𝒪⟦X⟧) • x i = 0 := hr i
        change ((∏ j, r j : nonZeroDivisors 𝒪⟦X⟧) : 𝒪⟦X⟧) • x i = 0
        rw [hval, mul_comm, mul_smul, hri, smul_zero]
      rw [lamBase_charIdeal_of_pseudoIso hpi, lamBase_charIdeal_prod (hG 0) htors_tail,
        ih (fun i ↦ G i.succ) (fun i ↦ hG i.succ), Fin.prod_univ_succ]
  let e := (Fintype.equivFin ι).symm
  let eqv := LinearEquiv.piCongrLeft 𝒪⟦X⟧ F e
  have hpi : lamBaseIsPseudoIso (𝒪 := 𝒪) eqv.toLinearMap :=
    (lamBase_isPseudoIso_iff_bijective_atHeightOne _).mpr fun p _ _ ↦
      ⟨LocalizedModule.map_injective p.primeCompl _ eqv.injective,
       LocalizedModule.map_surjective p.primeCompl _ eqv.surjective⟩
  rw [← lamBase_charIdeal_of_pseudoIso hpi, hfin _ (fun i ↦ F (e i)) (fun i ↦ hF (e i)),
    e.prod_comp (fun i ↦ lamBaseCharIdeal (𝒪 := 𝒪) (F i))]

end CharIdeal

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
