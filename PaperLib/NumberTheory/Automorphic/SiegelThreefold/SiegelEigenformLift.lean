/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEigenformBase
public import PaperLib.NumberTheory.Automorphic.SymplecticGsp4.DvrFittingTransfer
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Gauss-Polynomial Cayley--Hamilton Multi-Eigenform Lifting Over DVRs

This module eliminates rank-$1$ localization hypotheses from congruence-depth lifting over discrete
valuation rings (DVRs). Let $\mathcal{O}$ be a DVR with uniformizer $\varpi$, and let $T$ be a
commutative $\mathcal{O}$-algebra embedded injectively ($\pi : T \hookrightarrow \prod_{i=1}^r O_i$)
into a finite product of finite free integral-domain DVR extensions $O_i / \mathcal{O}$ (with
maximal ideals $\mathfrak{p}_i$, ramification indices $e_i$, and residue degrees $f_i$). Given ANY
$\mathcal{O}$-algebra homomorphism $\bar\phi : T \to \mathcal{O}/(\varpi^k)$ with kernel
$I = \ker \bar\phi$ and component valuations $I \cdot O_i = \mathfrak{p}_i^{m_i}$, we prove
unconditionally:

1. **Component Nonvanishing & Valuation Bounds (Part (a))**: $I \cdot O_i \ne \bot$,
   $e_i f_i = \mathrm{finrank}_{\mathcal{O}}(O_i)$, and $m_i \le k e_i$ for every $i$.
2. **Simultaneous Gauss-Polynomial Valuation (Part (b))**: the generic polynomial
   $U = \sum_j X^j t_j \in I \cdot T[X]$ (where $t_j \in I$ achieves
   $v_{\mathfrak{p}_j}(\pi_j(t_j)) = m_j$) attains exact valuation $v_{\mathfrak{p}_i}(\pi_i(U))
   = m_i$ simultaneously for every $i$.
3. **Cayley--Hamilton Multi-Eigenform Depth Inequality (Part (c))**: the monic annihilating
   polynomial $P(Y) = \prod_i \mathrm{charpoly}_{O_i/\mathcal{O}}(\pi_i(U))(Y) \in
   (\mathcal{O}[X])[Y]$ satisfies $P(U) = 0$, $\varpi^k \mid P(0)$ in $\mathcal{O}[X]_{(\varpi)}$,
   and hence
   $$k \le \sum_{i=1}^r f_i m_i$$
   (specializing to $k \le \sum_{i=1}^r m_i$ when $O_i = \mathcal{O}$ splits completely).
4. **Repeated-Packet Polynomial Dimension Specialization (Part (d))**: filtering to surviving
   components ($m_i \ge 1$) and repeating each $(i, m_i)$ exactly $f_i$ times yields a finite
   family of length $r_{\mathrm{rep}} = \sum_{m_i \ge 1} f_i$ satisfying $k \le \sum_j m_j$ and
   quadratic total degree bound $\sum_j d_j \le (\sum_i d_i)^2$.
5. **Ground Realizations & Sharpness at $\ell = 11$**:
   - Rank-$2$ congruent Hecke algebra $A_2 = \{(a, b) \in \mathbb{Z}_{11}^2 \mid 11 \mid a - b\}$
     with $\bar\phi_2(a, b) = (a + b)/2 \pmod{11^2}$ ($k = 2$, $m_0 = m_1 = 1$, strictly sharp);
   - Rank-$3$ cubic $3$-eigenform congruence at $\ell = 11$ ($k = 3$, $m_0 = m_1 = m_2 = 1$,
     strictly sharp);
   - Non-reduced nilpotent sharpness counterexample $\mathbb{Z}_{11}[\varepsilon]/(\varepsilon^2)$
     with $\varepsilon \mapsto 0 \pmod{11^k}$ violating the reduced bound for arbitrary $k \ge 1$.

## Main definitions

* `survivingPacketIndices`, `repeatedPacketCount`: surviving congruent indices ($m_i \ge 1$) and
  weighted repetition cardinality.
* `padicUnitOfNotDvd`: explicit unit in $\mathbb{Z}_\ell^\times$ for natural numbers not
  divisible by $\ell$.
* `rankTwoCongruentSubalg`, `rankTwoCongruentHom`, `rankThreeCubicSubalg`,
  `rankThreeCubicHom`, `dualNumberCongruenceHom`: concrete $\mathbb{Z}_\ell$ ground algebras and
  sharpness homomorphisms.

## Main results

* `gauss_cayleyHamilton_multiEigenform_depth_bound`, `split_multiEigenform_depth_bound`:
  unconditional multi-eigenform congruence depth inequality without rank-$1$ assumptions.
* `exists_repeatedPacket_specialization`, `repeatedPacket_quadratic_degree_bound`: filtered
  repeated-packet specialization with weighted/quadratic total degree bounds.
* `rankTwoCongruent_sharp_realization`, `rankTwoCongruent11_sharp_realization`,
  `rankThreeCubic_sharp_realization`, `rankThreeCubic11_sharp_realization`,
  `dualNumber_nonreduced_sharpness`, `dualNumber11_nonreduced_sharpness`: concrete ground
  realizations (for general primes $\ell$ and specialized to $\ell = 11$) and sharpness checks.

## Source Correspondence

* `\label{thm:sel-depth-bound}` — `gauss_cayleyHamilton_multiEigenform_depth_bound`,
  `split_multiEigenform_depth_bound`.
* `\label{thm:sel-repeated-packets}` — `exists_repeatedPacket_specialization`,
  `repeatedPacket_quadratic_degree_bound`.
* `\label{thm:sel-ground-sharpness}` — `rankTwoCongruent_sharp_realization`,
  `rankTwoCongruent11_sharp_realization`, `rankThreeCubic_sharp_realization`,
  `rankThreeCubic11_sharp_realization`, `dualNumber_nonreduced_sharpness`,
  `dualNumber11_nonreduced_sharpness`.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987, §11.
* D. G. Northcott, *Finite Free Resolutions*, Cambridge University Press, 1976, Chapter 3.
* H. Hida, *Iwasawa modules attached to congruences of cusp forms*, *Ann. Sci. Éc. Norm. Supér.*
  (4) **19** (1986), 231–273.
* E. Urban, *Selmer groups and the Eisenstein--Klingen ideal*, *Duke Math. J.* **106** (2001),
  485–525.
-/

public section

noncomputable section

open IsDiscreteValuationRing Matrix Polynomial
open PaperLib.NumberTheory.Automorphic.SymplecticGsp4
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEigenformBase
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEigenformLift

private theorem finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (k : ℕ) : (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

/-! ### 1. Gauss-Polynomial Cayley--Hamilton Multi-Eigenform Depth Inequality (Parts a--c) -/

section MultiEigenformDepthInequality

/-- **Gauss-Polynomial Cayley--Hamilton Multi-Eigenform Depth Inequality (Parts a, b, c)**:
for ANY DVR `𝒪` with uniformizer `ϖ`, any finite family of finite free integral-domain DVR
extensions `O_i / 𝒪` (`i : Fin r`), any commutative `𝒪`-algebra `T` embedded injectively via
`π : T →ₐ[𝒪] ∀ i, O_i i` (with **NO** rank-$1$ localization assumption), and any `𝒪`-algebra
homomorphism `φbar : T →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ k})` with kernel `I := ker φbar`:
1. **(a)** For every `i : Fin r`, `I · O_i ≠ ⊥`, with exact ramification index `e_i ≥ 1`, residue
   degree `f_i ≥ 1` (`e_i * f_i = Module.finrank 𝒪 (O_i i)`), and component valuation `m_i : ℕ`
   such that `I · O_i = maximalIdeal (O_i i) ^ m_i` and `m_i ≤ k * e_i`.
2. **(b)** There exist uniformizers `ϖ_i` of `O_i`, a Gauss polynomial `U ∈ T[X]` with all
   coefficients in `I` (`U.map φbar = 0`), and primitive polynomials `Q_i ∈ (O_i i)[X]`
   (`IsUnit (Q_i.coeff i)`) such that `U.map π_i = C (ϖ_i ^ m_i) * Q_i` simultaneously for all `i`.
3. **(c)** The monic Cayley--Hamilton product polynomial `P ∈ (𝒪[X])[Y]` annihilates `U` in `T[X]`,
   satisfies `algebraMap 𝒪[X] (GaussLocalRing 𝒪) (C (ϖ ^ k)) ∣ algebraMap 𝒪[X] (GaussLocalRing 𝒪)
   (P.coeff 0)` in `GaussLocalRing 𝒪 = 𝒪[X]_{(ϖ)}`, and yields the exact **Multi-Eigenform
   Congruence Sum Bound** `k ≤ ∑ i : Fin r, f_i * m_i`. -/
theorem gauss_cayleyHamilton_multiEigenform_depth_bound {𝒪 T : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (k r : ℕ)
    (O_i : Fin r → Type*)
    [∀ i, CommRing (O_i i)] [∀ i, IsDomain (O_i i)] [∀ i, IsDiscreteValuationRing (O_i i)]
    [∀ i, Algebra 𝒪 (O_i i)] [∀ i, Module.Finite 𝒪 (O_i i)] [∀ i, Module.Free 𝒪 (O_i i)]
    [CommRing T] [Algebra 𝒪 T]
    (π : T →ₐ[𝒪] ∀ i : Fin r, O_i i) (hπ_inj : Function.Injective π)
    (φbar : T →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ k})) :
    let I : Ideal T := RingHom.ker φbar.toRingHom
    let π_i : (i : Fin r) → T →ₐ[𝒪] O_i i := fun i ↦ (Pi.evalAlgHom 𝒪 O_i i).comp π
    let A : (i : Fin r) → Ideal (O_i i) := fun i ↦ Ideal.map (π_i i).toRingHom I
    ∃ (e f m : Fin r → ℕ) (ϖ_i : ∀ i, O_i i) (U : T[X]) (Q : ∀ i, (O_i i)[X]) (P : (𝒪[X])[X]),
      (∀ i, 1 ≤ e i ∧ 1 ≤ f i ∧ e i * f i = Module.finrank 𝒪 (O_i i) ∧
        Irreducible (ϖ_i i) ∧
        Ideal.span {algebraMap 𝒪 (O_i i) ϖ} = IsLocalRing.maximalIdeal (O_i i) ^ e i ∧
        Module.length 𝒪 (O_i i ⧸ IsLocalRing.maximalIdeal (O_i i)) = (f i : ℕ∞) ∧
        A i ≠ ⊥ ∧
        A i = IsLocalRing.maximalIdeal (O_i i) ^ m i ∧
        m i ≤ k * e i) ∧
      ((∀ d : ℕ, U.coeff d ∈ I) ∧
        (Polynomial.mapRingHom φbar.toRingHom) U = 0 ∧
        ∀ i, IsUnit ((Q i).coeff (i : ℕ)) ∧
          (Polynomial.mapRingHom (π_i i).toRingHom) U =
            Polynomial.C (ϖ_i i ^ m i) * Q i) ∧
      (P.Monic ∧
        Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap 𝒪 T)) U P = 0 ∧
        (∀ d : ℕ, (P.coeff 0).coeff d ∈ Ideal.span {ϖ ^ k}) ∧
        algebraMap 𝒪[X] (GaussLocalRing 𝒪) (Polynomial.C (ϖ ^ k)) ∣
          algebraMap 𝒪[X] (GaussLocalRing 𝒪) (P.coeff 0) ∧
        k ≤ ∑ i : Fin r, f i * m i) := by
  classical
  dsimp only
  let I : Ideal T := RingHom.ker φbar.toRingHom
  let π_i : (i : Fin r) → T →ₐ[𝒪] O_i i := fun i ↦ (Pi.evalAlgHom 𝒪 O_i i).comp π
  let A : (i : Fin r) → Ideal (O_i i) := fun i ↦ Ideal.map (π_i i).toRingHom I
  have hExt : ∀ i : Fin r,
      algebraMap 𝒪 (O_i i) ϖ ≠ 0 ∧
        ∃ e f : ℕ, 1 ≤ e ∧ 1 ≤ f ∧
          Ideal.span {algebraMap 𝒪 (O_i i) ϖ} = IsLocalRing.maximalIdeal (O_i i) ^ e ∧
          Module.length 𝒪 (O_i i ⧸ IsLocalRing.maximalIdeal (O_i i)) = (f : ℕ∞) ∧
          e * f = Module.finrank 𝒪 (O_i i) :=
    fun i ↦ dvr_extension_ramification_residue_identity (S := O_i i) hϖ
  let e : Fin r → ℕ := fun i ↦ (hExt i).2.choose
  let f : Fin r → ℕ := fun i ↦ (hExt i).2.choose_spec.choose
  have hef_spec : ∀ i : Fin r,
      1 ≤ e i ∧ 1 ≤ f i ∧
        Ideal.span {algebraMap 𝒪 (O_i i) ϖ} = IsLocalRing.maximalIdeal (O_i i) ^ e i ∧
        Module.length 𝒪 (O_i i ⧸ IsLocalRing.maximalIdeal (O_i i)) = (f i : ℕ∞) ∧
        e i * f i = Module.finrank 𝒪 (O_i i) :=
    fun i ↦ (hExt i).2.choose_spec.choose_spec
  have hϖk_I : algebraMap 𝒪 T (ϖ ^ k) ∈ I := by
    change φbar (algebraMap 𝒪 T (ϖ ^ k)) = 0
    rw [AlgHom.commutes]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
  have hϖk_A : ∀ i : Fin r, algebraMap 𝒪 (O_i i) (ϖ ^ k) ∈ A i := fun i ↦ by
    have hcomm : (π_i i) (algebraMap 𝒪 T (ϖ ^ k)) = algebraMap 𝒪 (O_i i) (ϖ ^ k) :=
      (π_i i).commutes _
    exact hcomm ▸ Ideal.mem_map_of_mem (π_i i).toRingHom hϖk_I
  have hA_ne : ∀ i : Fin r, A i ≠ ⊥ := fun i hbot ↦ by
    have hmem := hϖk_A i
    rw [hbot, Submodule.mem_bot, map_pow] at hmem
    exact pow_ne_zero k (hExt i).1 hmem
  let ϖ_i : ∀ i : Fin r, O_i i := fun i ↦ (exists_irreducible (O_i i)).choose
  have hϖ_i : ∀ i : Fin r, Irreducible (ϖ_i i) := fun i ↦ (exists_irreducible (O_i i)).choose_spec
  have hmax_i : ∀ i : Fin r, IsLocalRing.maximalIdeal (O_i i) = Ideal.span {ϖ_i i} :=
    fun i ↦ (irreducible_iff_uniformizer (ϖ_i i)).mp (hϖ_i i)
  let m : Fin r → ℕ := fun i ↦ (ideal_eq_span_pow_irreducible (hA_ne i) (hϖ_i i)).choose
  have hm_span : ∀ i : Fin r, A i = Ideal.span {ϖ_i i ^ m i} :=
    fun i ↦ (ideal_eq_span_pow_irreducible (hA_ne i) (hϖ_i i)).choose_spec
  have hm_max : ∀ i : Fin r, A i = IsLocalRing.maximalIdeal (O_i i) ^ m i := fun i ↦ by
    rw [hm_span i, hmax_i i, Ideal.span_singleton_pow]
  have hm_le_ke : ∀ i : Fin r, m i ≤ k * e i := fun i ↦ by
    have hle : IsLocalRing.maximalIdeal (O_i i) ^ (k * e i) ≤
        IsLocalRing.maximalIdeal (O_i i) ^ m i := by
      rw [← hm_max i, mul_comm, pow_mul, ← (hef_spec i).2.2.1, Ideal.span_singleton_pow,
        ← map_pow, Ideal.span_singleton_le_iff_mem]
      exact hϖk_A i
    have hlen := DvrFittingTransfer.dvr_ideal_le_iff_length_quot_ge.mp hle
    rw [DvrFittingTransfer.dvr_length_quot_maximalIdeal_pow (O_i i) (O_i i) (m i),
      DvrFittingTransfer.dvr_length_quot_maximalIdeal_pow (O_i i) (O_i i) (k * e i),
      DvrFittingTransfer.dvr_length_quot_maximalIdeal (O_i i), mul_one, mul_one,
      ENat.natCast_le_natCast] at hlen
    exact hlen
  have hex_gen : ∀ i : Fin r, ∃ t ∈ I, Ideal.span {π_i i t} = Ideal.span {ϖ_i i ^ m i} := fun i ↦ by
    by_contra hall_ne
    push Not at hall_ne
    have hA_le_succ : A i ≤ Ideal.span {ϖ_i i ^ (m i + 1)} := by
      rw [Ideal.map_le_iff_le_comap]
      intro t htI
      rw [Ideal.mem_comap]
      change π_i i t ∈ Ideal.span {ϖ_i i ^ (m i + 1)}
      by_cases h0 : π_i i t = 0
      · exact h0 ▸ Submodule.zero_mem _
      · obtain ⟨n, hn⟩ := ideal_eq_span_pow_irreducible
          (mt Ideal.span_singleton_eq_bot.mp h0) (hϖ_i i)
        have hle_m : Ideal.span {ϖ_i i ^ n} ≤ Ideal.span {ϖ_i i ^ m i} := by
          rw [← hn, ← hm_span i, Ideal.span_singleton_le_iff_mem]
          exact Ideal.mem_map_of_mem (π_i i).toRingHom htI
        have hlen := DvrFittingTransfer.dvr_ideal_le_iff_length_quot_ge.mp hle_m
        rw [dvr_length_quot_span_pow (hϖ_i i) (m i), dvr_length_quot_span_pow (hϖ_i i) n,
          ENat.natCast_le_natCast] at hlen
        have hne : n ≠ m i := fun hnm ↦ hall_ne t htI (hnm ▸ hn)
        have hpow : Ideal.span {ϖ_i i ^ n} ≤ Ideal.span {ϖ_i i ^ (m i + 1)} :=
          Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow (ϖ_i i) (by omega))
        exact hpow (hn ▸ Ideal.mem_span_singleton_self _)
    rw [hm_span i] at hA_le_succ
    have hbad := DvrFittingTransfer.dvr_ideal_le_iff_length_quot_ge.mp hA_le_succ
    rw [dvr_length_quot_span_pow (hϖ_i i) (m i), dvr_length_quot_span_pow (hϖ_i i) (m i + 1),
      ENat.natCast_le_natCast] at hbad
    omega
  let t_gen : Fin r → T := fun i ↦ (hex_gen i).choose
  have ht_I : ∀ i : Fin r, t_gen i ∈ I := fun i ↦ (hex_gen i).choose_spec.1
  have ht_span : ∀ i : Fin r, Ideal.span {π_i i (t_gen i)} = Ideal.span {ϖ_i i ^ m i} :=
    fun i ↦ (hex_gen i).choose_spec.2
  let U : T[X] := ∑ j : Fin r, Polynomial.C (t_gen j) * Polynomial.X ^ (j : ℕ)
  have hU_coeff_I : ∀ d : ℕ, U.coeff d ∈ I := fun d ↦ by
    simp only [U, finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Submodule.sum_mem I fun j _ ↦ ?_
    split_ifs
    · simpa using ht_I j
    · simp
  have hU_phi0 : (Polynomial.mapRingHom φbar.toRingHom) U = 0 := by
    rw [Polynomial.coe_mapRingHom]
    ext d
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact hU_coeff_I d
  have hQ_fac : ∀ i : Fin r, ∃ Q : (O_i i)[X], IsUnit (Q.coeff (i : ℕ)) ∧
      (Polynomial.mapRingHom (π_i i).toRingHom) U = Polynomial.C (ϖ_i i ^ m i) * Q := fun i ↦ by
    have hmem_ij : ∀ j : Fin r, π_i i (t_gen j) ∈ Ideal.span {ϖ_i i ^ m i} := fun j ↦ by
      rw [← hm_span i]
      exact Ideal.mem_map_of_mem (π_i i).toRingHom (ht_I j)
    obtain ⟨u_unit, hu_unit⟩ := Ideal.span_singleton_eq_span_singleton.mp (ht_span i).symm
    let cQ : Fin r → O_i i := fun j ↦
      if j = i then (u_unit : O_i i) else (Ideal.mem_span_singleton.mp (hmem_ij j)).choose
    have hcQ : ∀ j : Fin r, π_i i (t_gen j) = ϖ_i i ^ m i * cQ j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa [cQ] using hu_unit.symm
      · simp only [cQ, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        exact (Ideal.mem_span_singleton.mp (hmem_ij j)).choose_spec
    let Q : (O_i i)[X] := ∑ j : Fin r, Polynomial.C (cQ j) * Polynomial.X ^ (j : ℕ)
    refine ⟨Q, ?_, ?_⟩
    · have hQi : Q.coeff (i : ℕ) = (u_unit : O_i i) := by
        simp only [Q, finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp [cQ]
        · intro j _ hji
          simp [show ¬ ((i : ℕ) = (j : ℕ)) from fun h ↦ hji (Fin.ext h.symm)]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      exact hQi ▸ u_unit.isUnit
    · rw [Polynomial.coe_mapRingHom]
      simp only [U, Q, Polynomial.map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
        ← mul_assoc, ← Polynomial.C_mul, ← hcQ j]
      rfl
  let Q : ∀ i : Fin r, (O_i i)[X] := fun i ↦ (hQ_fac i).choose
  have hQ_unit : ∀ i : Fin r, IsUnit ((Q i).coeff (i : ℕ)) := fun i ↦ (hQ_fac i).choose_spec.1
  have hQ_eq : ∀ i : Fin r,
      (Polynomial.mapRingHom (π_i i).toRingHom) U = Polynomial.C (ϖ_i i ^ m i) * Q i :=
    fun i ↦ (hQ_fac i).choose_spec.2
  let b_i : ∀ i : Fin r, Module.Basis (Fin (Module.finrank 𝒪 (O_i i))) 𝒪 (O_i i) :=
    fun i ↦ Module.finBasis 𝒪 (O_i i)
  let M_i : ∀ i : Fin r,
      Matrix (Fin (Module.finrank 𝒪 (O_i i))) (Fin (Module.finrank 𝒪 (O_i i))) 𝒪[X] :=
    fun i ↦ polyLeftMulMatrix (b_i i) ((Polynomial.mapRingHom (π_i i).toRingHom) U)
  let P_i : Fin r → (𝒪[X])[X] := fun i ↦ (M_i i).charpoly
  let P : (𝒪[X])[X] := ∏ i : Fin r, P_i i
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Matrix.charpoly_monic _
  have hkill_i : ∀ i : Fin r,
      Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap 𝒪 (O_i i)))
        ((Polynomial.mapRingHom (π_i i).toRingHom) U) (P_i i) = 0 := fun i ↦ by
    apply (polyLeftMulMatrix_laws (b_i i)).1
    rw [map_zero, Polynomial.hom_eval₂]
    have hcomp : (polyLeftMulMatrix (b_i i)).comp
        (Polynomial.mapRingHom (algebraMap 𝒪 (O_i i))) = algebraMap 𝒪[X] _ :=
      RingHom.ext fun g ↦ (polyLeftMulMatrix_laws (b_i i)).2.2 g
    rw [hcomp]
    exact Matrix.aeval_self_charpoly (M_i i)
  have hP_kill_U : Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap 𝒪 T)) U P = 0 := by
    ext d
    apply hπ_inj
    rw [Polynomial.coeff_zero, map_zero]
    ext i
    rw [Pi.zero_apply]
    have hcoeff_map :
        (π (Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap 𝒪 T)) U P |>.coeff d)) i =
          ((Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap 𝒪 T)) U P).map
            (π_i i).toRingHom).coeff d :=
      (Polynomial.coeff_map (π_i i).toRingHom d).symm
    rw [hcoeff_map, ← Polynomial.coe_mapRingHom]
    have hmapP :
        (Polynomial.mapRingHom (π_i i).toRingHom)
          (Polynomial.eval₂ (Polynomial.mapRingHom (algebraMap 𝒪 T)) U P) = 0 := by
      rw [Polynomial.hom_eval₂]
      have hcomp : (Polynomial.mapRingHom (π_i i).toRingHom).comp
          (Polynomial.mapRingHom (algebraMap 𝒪 T)) =
            Polynomial.mapRingHom (algebraMap 𝒪 (O_i i)) := by
        ext a <;> simp
      rw [hcomp]
      let evR : (𝒪[X])[X] →+* (O_i i)[X] :=
        Polynomial.eval₂RingHom (Polynomial.mapRingHom (algebraMap 𝒪 (O_i i)))
          ((Polynomial.mapRingHom (π_i i).toRingHom) U)
      change evR P = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hkill_i i)
    rw [hmapP, Polynomial.coeff_zero]
  have hP0_mod :
      (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {ϖ ^ k}))) (P.coeff 0) = 0 := by
    have hmap0 := congrArg (Polynomial.mapRingHom φbar.toRingHom) hP_kill_U
    rw [map_zero, Polynomial.hom_eval₂, hU_phi0] at hmap0
    have hcomp : (Polynomial.mapRingHom φbar.toRingHom).comp
        (Polynomial.mapRingHom (algebraMap 𝒪 T)) =
          Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {ϖ ^ k})) := by
      ext a <;> simp
    rw [hcomp] at hmap0
    have hev0 : Polynomial.eval₂
        (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {ϖ ^ k}))) 0 P =
          (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {ϖ ^ k}))) (P.coeff 0) :=
      Polynomial.eval₂_at_zero _
    rwa [hev0] at hmap0
  have hP0_coeffs : ∀ d : ℕ, (P.coeff 0).coeff d ∈ Ideal.span {ϖ ^ k} := fun d ↦ by
    have hd := congrArg (fun p ↦ p.coeff d) hP0_mod
    rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero] at hd
    exact (Ideal.Quotient.eq_zero_iff_mem).mp hd
  have hP0_poly_dvd : Polynomial.C (ϖ ^ k) ∣ P.coeff 0 := by
    have hdiv : ∀ d : ℕ, ϖ ^ k ∣ (P.coeff 0).coeff d := fun d ↦
      Ideal.mem_span_singleton.mp (hP0_coeffs d)
    refine ⟨∑ d ∈ (P.coeff 0).support, Polynomial.monomial d (hdiv d).choose, ?_⟩
    ext d
    rw [Polynomial.coeff_C_mul, finset_sum_coeff]
    by_cases hd : d ∈ (P.coeff 0).support
    · rw [Finset.sum_eq_single d]
      · rw [Polynomial.coeff_monomial_same]; exact (hdiv d).choose_spec
      · intro n _ hnd; exact Polynomial.coeff_monomial_of_ne _ hnd.symm
      · intro hnot; exact absurd hd hnot
    · rw [Finset.sum_eq_zero, mul_zero, Polynomial.notMem_support_iff.mp hd]
      intro n hn; exact Polynomial.coeff_monomial_of_ne _ (fun heq ↦ hd (heq ▸ hn))
  have hP0_gauss_dvd :
      algebraMap 𝒪[X] (GaussLocalRing 𝒪) (Polynomial.C (ϖ ^ k)) ∣
        algebraMap 𝒪[X] (GaussLocalRing 𝒪) (P.coeff 0) :=
    map_dvd (algebraMap 𝒪[X] (GaussLocalRing 𝒪)) hP0_poly_dvd
  let D₀ : 𝒪 := ∏ i : Fin r, ((Algebra.leftMulMatrix (b_i i)) (ϖ_i i ^ m i)).det
  let R_tot : 𝒪[X] := ∏ i : Fin r, (polyLeftMulMatrix (b_i i) (Q i)).det
  let sign_tot : 𝒪 := ∏ i : Fin r, (-1 : 𝒪) ^ Module.finrank 𝒪 (O_i i)
  have hP0_prod : P.coeff 0 = ∏ i : Fin r, (P_i i).coeff 0 := by
    have h0 : Polynomial.eval₂ (RingHom.id 𝒪[X]) 0 P = P.coeff 0 := Polynomial.eval₂_at_zero _
    let ev0 : (𝒪[X])[X] →+* 𝒪[X] := Polynomial.eval₂RingHom (RingHom.id 𝒪[X]) 0
    calc P.coeff 0 = ev0 P := h0.symm
      _ = ∏ i : Fin r, ev0 (P_i i) := map_prod ev0 P_i Finset.univ
      _ = ∏ i : Fin r, (P_i i).coeff 0 :=
          Finset.prod_congr rfl fun i _ ↦ Polynomial.eval₂_at_zero _
  have hdet_fac : Polynomial.C sign_tot * P.coeff 0 = Polynomial.C D₀ * R_tot := by
    rw [hP0_prod, show Polynomial.C sign_tot = _ from map_prod Polynomial.C _ _,
      show Polynomial.C D₀ = _ from map_prod Polynomial.C _ _,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsign_det := Matrix.det_eq_sign_charpoly_coeff (M_i i)
    rw [Fintype.card_fin] at hsign_det
    have hC_neg : Polynomial.C ((-1 : 𝒪) ^ Module.finrank 𝒪 (O_i i)) =
        (-1 : 𝒪[X]) ^ Module.finrank 𝒪 (O_i i) := by rw [map_pow, map_neg, map_one]
    rw [hC_neg, ← hsign_det]
    dsimp only [M_i]
    rw [hQ_eq i, map_mul, Matrix.det_mul, (polyLeftMulMatrix_laws (b_i i)).2.1, ← RingHom.map_det]
  have hR_unit : ∃ d_u : ℕ, IsUnit (R_tot.coeff d_u) := by
    have hnot_mem : R_tot ∉ gaussPrimeIdeal 𝒪 := by
      dsimp only [R_tot]
      intro hmem
      have hExIn : ∃ i ∈ (Finset.univ : Finset (Fin r)),
          (polyLeftMulMatrix (b_i i) (Q i)).det ∈ gaussPrimeIdeal 𝒪 :=
        (isPrime_gaussPrimeIdeal 𝒪).1.prod_mem_iff.mp hmem
      obtain ⟨i, _, hi⟩ := hExIn
      obtain ⟨⟨d_i, hd_i⟩, _⟩ := exists_isUnit_coeff_det_polyLeftMulMatrix (b_i i) (hQ_unit i)
      exact (isUnit_algebraMap_gaussLocalRing_of_isUnit_coeff hd_i).1 hi
    by_contra hno; push Not at hno
    apply hnot_mem
    rw [mem_gaussPrimeIdeal_iff]
    intro d
    exact by_contra fun hnot ↦ hno d (IsLocalRing.notMem_maximalIdeal.mp hnot)
  obtain ⟨d_u, huR⟩ := hR_unit
  have hD₀_dvd : ϖ ^ k ∣ D₀ := by
    apply gauss_dvd_reflection k huR
    have hmap_fac := congrArg (algebraMap 𝒪[X] (GaussLocalRing 𝒪)) hdet_fac
    rw [← hmap_fac, map_mul]
    exact dvd_mul_of_dvd_right hP0_gauss_dvd _
  have hk_le_sum : k ≤ ∑ i : Fin r, f i * m i := by
    have hD₀_le : Ideal.span {D₀} ≤ Ideal.span {ϖ ^ k} :=
      Ideal.span_singleton_le_span_singleton.mpr hD₀_dvd
    have hlen_le := DvrFittingTransfer.dvr_ideal_le_iff_length_quot_ge.mp hD₀_le
    rw [dvr_length_quot_span_pow hϖ k] at hlen_le
    have hD₀_len : Module.length 𝒪 (𝒪 ⧸ Ideal.span {D₀}) = ((∑ i : Fin r, f i * m i : ℕ) : ℕ∞) := by
      calc Module.length 𝒪 (𝒪 ⧸ Ideal.span {D₀})
          = ∑ i : Fin r, Module.length 𝒪
              (𝒪 ⧸ Ideal.span {((Algebra.leftMulMatrix (b_i i)) (ϖ_i i ^ m i)).det}) :=
            dvr_length_quot_span_prod Finset.univ _
        _ = ∑ i : Fin r, Module.length 𝒪 (O_i i ⧸ Ideal.span {ϖ_i i ^ m i}) :=
            Finset.sum_congr rfl fun i _ ↦
              DvrFittingTransfer.length_quot_span_det_leftMulMatrix_eq (b_i i)
                (pow_ne_zero (m i) (hϖ_i i).ne_zero)
        _ = ∑ i : Fin r, (m i : ℕ∞) * (f i : ℕ∞) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hpow : Ideal.span {ϖ_i i ^ m i} = IsLocalRing.maximalIdeal (O_i i) ^ m i := by
              rw [hmax_i i, Ideal.span_singleton_pow]
            rw [((Submodule.quotEquivOfEq _ _ hpow).restrictScalars 𝒪).length_eq,
              DvrFittingTransfer.dvr_length_quot_maximalIdeal_pow 𝒪 (O_i i) (m i),
              (hef_spec i).2.2.2.1]
        _ = ((∑ i : Fin r, f i * m i : ℕ) : ℕ∞) := by
            rw [Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Nat.cast_mul, mul_comm]
    rw [hD₀_len, ENat.natCast_le_natCast] at hlen_le
    exact hlen_le
  exact ⟨e, f, m, ϖ_i, U, Q, P,
    fun i ↦ ⟨(hef_spec i).1, (hef_spec i).2.1, (hef_spec i).2.2.2.2, hϖ_i i,
      (hef_spec i).2.2.1, (hef_spec i).2.2.2.1, hA_ne i, hm_max i, hm_le_ke i⟩,
    ⟨hU_coeff_I, hU_phi0, fun i ↦ ⟨hQ_unit i, hQ_eq i⟩⟩,
    ⟨hP_monic, hP_kill_U, hP0_coeffs, hP0_gauss_dvd, hk_le_sum⟩⟩

/-- **Completely Split Multi-Eigenform Depth Bound**: when every local factor equals `𝒪` itself
(`O_i i = 𝒪`, so `e_i = f_i = 1`), any injective `π : T →ₐ[𝒪] (Fin r → 𝒪)` and congruence
`φbar : T →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ k})` yield `k ≤ ∑ i : Fin r, m_i` with `m_i ≤ k`. -/
theorem split_multiEigenform_depth_bound {𝒪 T : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (k r : ℕ)
    [CommRing T] [Algebra 𝒪 T]
    (π : T →ₐ[𝒪] (Fin r → 𝒪)) (hπ_inj : Function.Injective π)
    (φbar : T →ₐ[𝒪] (𝒪 ⧸ Ideal.span {ϖ ^ k})) :
    ∃ m : Fin r → ℕ,
      (∀ i : Fin r,
        Ideal.map ((Pi.evalAlgHom 𝒪 (fun _ : Fin r ↦ 𝒪) i).comp π).toRingHom
          (RingHom.ker φbar.toRingHom) = IsLocalRing.maximalIdeal 𝒪 ^ m i ∧ m i ≤ k) ∧
      k ≤ ∑ i : Fin r, m i := by
  obtain ⟨e, f, m, _, _, _, _, hA, _, hC⟩ :=
    gauss_cayleyHamilton_multiEigenform_depth_bound hϖ k r (fun _ ↦ 𝒪) π hπ_inj φbar
  have hf1 : ∀ i : Fin r, f i = 1 := fun i ↦ by
    have hlen := (hA i).2.2.2.2.2.1
    rw [DvrFittingTransfer.dvr_length_quot_maximalIdeal 𝒪] at hlen
    exact ENat.natCast_inj.mp hlen.symm
  have he1 : ∀ i : Fin r, e i = 1 := fun i ↦ by
    have hef := (hA i).2.2.1
    rw [hf1 i, mul_one, Module.finrank_self] at hef
    exact hef
  refine ⟨m, fun i ↦ ⟨(hA i).2.2.2.2.2.2.2.1, ?_⟩, ?_⟩
  · simpa [he1 i] using (hA i).2.2.2.2.2.2.2.2
  · simpa [hf1] using hC.2.2.2.2

end MultiEigenformDepthInequality

/-! ### 2. Repeated-Packet Polynomial Dimension Specialization (Part d) -/

section RepeatedPacketSpecialization

/-- Surviving congruent component indices `{ i : Fin r | 1 ≤ m i }`. -/
@[expose]
def survivingPacketIndices {r : ℕ} (m : Fin r → ℕ) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ 1 ≤ m i

/-- Membership characterization for `survivingPacketIndices`. -/
@[simp]
theorem mem_survivingPacketIndices {r : ℕ} (m : Fin r → ℕ) (i : Fin r) :
    i ∈ survivingPacketIndices m ↔ 1 ≤ m i := by
  simp [survivingPacketIndices]

/-- Total repeated-packet length `r_rep = ∑ i ∈ survivingPacketIndices m, w i`. -/
@[expose]
def repeatedPacketCount {r : ℕ} (m w : Fin r → ℕ) : ℕ :=
  ∑ i ∈ survivingPacketIndices m, w i

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    (∑ i ∈ s, d i * d i) ≤ (∑ i ∈ s, d i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, sq (d a)]
    have hnonneg : 0 ≤ 2 * d a * ∑ i ∈ t, d i := Nat.zero_le _
    linarith

/-- **Weighted Repeated-Packet Polynomial Dimension Specialization**:
filtering a finite family `(m, w, d)` on `Fin r` to surviving congruent components (`1 ≤ m i`) and
repeating each surviving index `i` exactly `w i` times produces a reindexing map
`src : Fin (repeatedPacketCount m w) → Fin r` satisfying:
1. Every repeated packet has positive depth `1 ≤ m (src j)`;
2. Exact depth sum preservation `∑ j, m (src j) = ∑ i, w i * m i` (hence `k ≤ ∑ j, m (src j)`
   whenever `k ≤ ∑ i, w i * m i`);
3. Polynomial total degree bound `∑ j, d (src j) ≤ c * (∑ i, d i) ^ 2` whenever
   `∀ i, w i ≤ c * d i`. -/
theorem exists_repeatedPacket_specialization {r k c : ℕ} (m w d : Fin r → ℕ)
    (hk : k ≤ ∑ i : Fin r, w i * m i) (hwd : ∀ i : Fin r, w i ≤ c * d i) :
    ∃ src : Fin (repeatedPacketCount m w) → Fin r,
      (∀ j : Fin (repeatedPacketCount m w), 1 ≤ m (src j)) ∧
      (∑ j : Fin (repeatedPacketCount m w), m (src j)) = ∑ i : Fin r, w i * m i ∧
      k ≤ ∑ j : Fin (repeatedPacketCount m w), m (src j) ∧
      (∑ j : Fin (repeatedPacketCount m w), d (src j)) ≤ c * (∑ i : Fin r, d i) ^ 2 := by
  classical
  let Sig := Σ i : survivingPacketIndices m, Fin (w i.1)
  have hcard : Fintype.card Sig = repeatedPacketCount m w := by
    rw [Fintype.card_sigma, repeatedPacketCount]
    simp only [Fintype.card_fin]
    exact Finset.sum_attach (survivingPacketIndices m) w
  let eRep : Fin (repeatedPacketCount m w) ≃ Sig :=
    (finCongr hcard.symm).trans (Fintype.equivFin Sig).symm
  let src : Fin (repeatedPacketCount m w) → Fin r := fun j ↦ (eRep j).1.1
  have hSumGen : ∀ g : Fin r → ℕ,
      (∑ j : Fin (repeatedPacketCount m w), g (src j)) =
        ∑ i ∈ survivingPacketIndices m, w i * g i := fun g ↦ by
    calc (∑ j : Fin (repeatedPacketCount m w), g (src j))
        = ∑ p : Sig, g p.1.1 :=
          Fintype.sum_equiv eRep (fun j ↦ g (src j)) (fun p ↦ g p.1.1) fun _ ↦ rfl
      _ = ∑ i : survivingPacketIndices m, ∑ _t : Fin (w i.1), g i.1 := Fintype.sum_sigma _
      _ = ∑ i : survivingPacketIndices m, w i.1 * g i.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = ∑ i ∈ survivingPacketIndices m, w i * g i :=
          Finset.sum_attach (survivingPacketIndices m) (fun i ↦ w i * g i)
  have hSurv : ∀ j : Fin (repeatedPacketCount m w), 1 ≤ m (src j) := fun j ↦
    (Finset.mem_filter.mp (eRep j).1.2).2
  have hSumM : (∑ j : Fin (repeatedPacketCount m w), m (src j)) = ∑ i : Fin r, w i * m i := by
    rw [hSumGen m]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ ?_
    have hm0 : m i = 0 := by
      have h1 : ¬ (1 ≤ m i) := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      omega
    rw [hm0, mul_zero]
  have hSumD : (∑ j : Fin (repeatedPacketCount m w), d (src j)) ≤
      c * (∑ i : Fin r, d i) ^ 2 := by
    rw [hSumGen d]
    calc (∑ i ∈ survivingPacketIndices m, w i * d i)
        ≤ ∑ i : Fin r, w i * d i :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ i : Fin r, (c * d i) * d i :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right (d i) (hwd i)
      _ = c * ∑ i : Fin r, d i * d i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ c * (∑ i : Fin r, d i) ^ 2 :=
          Nat.mul_le_mul_left c (sum_sq_le_sq_sum Finset.univ d)
  exact ⟨src, hSurv, hSumM, hSumM.symm ▸ hk, hSumD⟩

/-- **(d) Repeated-Packet Quadratic Total Degree Bound** (`w = f`, `c = 1`):
repeating each surviving congruent component `(i, m_i)` (`1 ≤ m_i`) exactly `f_i` times
(`f_i ≤ d_i`) yields a family of length `r_rep = ∑_{m_i ≥ 1} f_i` with `k ≤ ∑ j, m (src j)` and
`∑ j, d (src j) ≤ (∑ i, d i) ^ 2`. -/
theorem repeatedPacket_quadratic_degree_bound {r k : ℕ} (m f d : Fin r → ℕ)
    (hk : k ≤ ∑ i : Fin r, f i * m i) (hfd : ∀ i : Fin r, f i ≤ d i) :
    ∃ src : Fin (repeatedPacketCount m f) → Fin r,
      (∀ j : Fin (repeatedPacketCount m f), 1 ≤ m (src j)) ∧
      (∑ j : Fin (repeatedPacketCount m f), m (src j)) = ∑ i : Fin r, f i * m i ∧
      k ≤ ∑ j : Fin (repeatedPacketCount m f), m (src j) ∧
      (∑ j : Fin (repeatedPacketCount m f), d (src j)) ≤ (∑ i : Fin r, d i) ^ 2 := by
  obtain ⟨src, hS, hM, hkM, hD⟩ :=
    exists_repeatedPacket_specialization (c := 1) m f d hk (fun i ↦ by simpa using hfd i)
  exact ⟨src, hS, hM, hkM, by simpa using hD⟩

end RepeatedPacketSpecialization

/-! ### 3. Concrete Ground Realizations (General `ℓ` and `ℓ = 11`) and Non-Reduced Sharpness -/

section GroundRealizationsAndSharpness

/-- Explicit unit in `ℤ_[ℓ]ˣ` for any natural number `n` not divisible by the prime `ℓ`. -/
@[expose]
def padicUnitOfNotDvd (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) (hnd : ¬ (ℓ ∣ n)) : (ℤ_[ℓ])ˣ :=
  (IsLocalRing.notMem_maximalIdeal.mp fun hmem ↦ by
    have hcop : Nat.Coprime ℓ n := hℓ.out.coprime_iff_not_dvd.mpr hnd
    have hbez : (1 : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ n + (n : ℤ) * Nat.gcdB ℓ n := by
      have hg := Nat.gcd_eq_gcd_ab ℓ n
      rwa [hcop.gcd_eq_one, Int.natCast_one] at hg
    have h1_eq : (1 : ℤ_[ℓ]) =
        (ℓ : ℤ_[ℓ]) * (Nat.gcdA ℓ n : ℤ_[ℓ]) + (n : ℤ_[ℓ]) * (Nat.gcdB ℓ n : ℤ_[ℓ]) := by
      simpa using congrArg (Int.cast : ℤ → ℤ_[ℓ]) hbez
    have hℓ_mem : (ℓ : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self _
    have h1_mem : (1 : ℤ_[ℓ]) ∈ IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [h1_eq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hℓ_mem) (Ideal.mul_mem_right _ _ hmem)
    exact (Ideal.IsPrime.ne_top (I := IsLocalRing.maximalIdeal ℤ_[ℓ]) inferInstance)
      (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)).unit

/-- Coercion of `padicUnitOfNotDvd ℓ n hnd` back to `ℤ_[ℓ]`. -/
@[simp]
theorem coe_padicUnitOfNotDvd (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hnd : ¬ (ℓ ∣ n)) :
    ((padicUnitOfNotDvd ℓ n hnd : (ℤ_[ℓ])ˣ) : ℤ_[ℓ]) = n :=
  rfl

/-- Rank-$2$ congruent Hecke $\mathbb{Z}_\ell$-subalgebra
$A_2 = \{(a, b) \in \mathbb{Z}_\ell \times \mathbb{Z}_\ell \mid \ell \mid a - b\}$. -/
@[expose]
def rankTwoCongruentSubalg (ℓ : ℕ) [Fact ℓ.Prime] :
    Subalgebra ℤ_[ℓ] (Fin 2 → ℤ_[ℓ]) where
  carrier := {x : Fin 2 → ℤ_[ℓ] | (ℓ : ℤ_[ℓ]) ∣ (x 0 - x 1)}
  mul_mem' {x y} hx hy := by
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u * y 0 + x 1 * v, ?_⟩
    change x 0 * y 0 - x 1 * y 1 = (ℓ : ℤ_[ℓ]) * (u * y 0 + x 1 * v)
    linear_combination y 0 * hu + x 1 * hv
  one_mem' := ⟨0, by simp⟩
  add_mem' {x y} hx hy := by
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨u + v, ?_⟩
    change (x 0 + y 0) - (x 1 + y 1) = (ℓ : ℤ_[ℓ]) * (u + v)
    linear_combination hu + hv
  zero_mem' := ⟨0, by simp⟩
  algebraMap_mem' r := ⟨0, by simp⟩

/-- Membership characterization for `rankTwoCongruentSubalg`. -/
@[simp]
theorem mem_rankTwoCongruentSubalg {ℓ : ℕ} [Fact ℓ.Prime] (x : Fin 2 → ℤ_[ℓ]) :
    x ∈ rankTwoCongruentSubalg ℓ ↔ (ℓ : ℤ_[ℓ]) ∣ (x 0 - x 1) :=
  Iff.rfl

/-- Surjective mod-$\ell^2$ congruence homomorphism
$\bar\phi_2 : A_2 \to_{\mathbb{Z}_\ell} \mathbb{Z}_\ell / (\ell^2)$,
$(a, b) \mapsto (a + b) / 2 \pmod{\ell^2}$ for any odd prime $\ell$ (`¬ ℓ ∣ 2`). -/
@[expose]
def rankTwoCongruentHom (ℓ : ℕ) [Fact ℓ.Prime] (h2 : ¬ (ℓ ∣ 2)) :
    rankTwoCongruentSubalg ℓ →ₐ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2}) :=
  let u2 : (ℤ_[ℓ])ˣ := padicUnitOfNotDvd ℓ 2 h2
  let mk2 := Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2})
  { toFun := fun x ↦ mk2 ((x.1 0 + x.1 1) * (↑u2⁻¹ : ℤ_[ℓ]))
    map_one' := by
      have h2inv : (2 : ℤ_[ℓ]) * (↑u2⁻¹ : ℤ_[ℓ]) = 1 := by
        have h := u2.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
      change mk2 (((1 : ℤ_[ℓ]) + 1) * (↑u2⁻¹ : ℤ_[ℓ])) = 1
      rw [show ((1 : ℤ_[ℓ]) + 1) * (↑u2⁻¹ : ℤ_[ℓ]) = 1 by linear_combination h2inv, map_one]
    map_mul' := fun x y ↦ by
      obtain ⟨r, hr⟩ := x.2
      obtain ⟨s, hs⟩ := y.2
      have h2inv : (2 : ℤ_[ℓ]) * (↑u2⁻¹ : ℤ_[ℓ]) = 1 := by
        have h := u2.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
      change mk2 ((x.1 0 * y.1 0 + x.1 1 * y.1 1) * (↑u2⁻¹ : ℤ_[ℓ])) =
        mk2 ((x.1 0 + x.1 1) * (↑u2⁻¹ : ℤ_[ℓ])) * mk2 ((y.1 0 + y.1 1) * (↑u2⁻¹ : ℤ_[ℓ]))
      rw [← map_mul, Ideal.Quotient.eq]
      have hdiff :
          (x.1 0 * y.1 0 + x.1 1 * y.1 1) * (↑u2⁻¹ : ℤ_[ℓ]) -
            ((x.1 0 + x.1 1) * (↑u2⁻¹ : ℤ_[ℓ])) * ((y.1 0 + y.1 1) * (↑u2⁻¹ : ℤ_[ℓ])) =
          (ℓ : ℤ_[ℓ]) ^ 2 * (r * s * (↑u2⁻¹ : ℤ_[ℓ]) ^ 2) := by
        have h4 : 2 * (x.1 0 * y.1 0 + x.1 1 * y.1 1) -
            (x.1 0 + x.1 1) * (y.1 0 + y.1 1) = (x.1 0 - x.1 1) * (y.1 0 - y.1 1) := by ring
        calc (x.1 0 * y.1 0 + x.1 1 * y.1 1) * (↑u2⁻¹ : ℤ_[ℓ]) -
              ((x.1 0 + x.1 1) * (↑u2⁻¹ : ℤ_[ℓ])) * ((y.1 0 + y.1 1) * (↑u2⁻¹ : ℤ_[ℓ]))
            = (2 * (x.1 0 * y.1 0 + x.1 1 * y.1 1) - (x.1 0 + x.1 1) * (y.1 0 + y.1 1)) *
                (↑u2⁻¹ : ℤ_[ℓ]) ^ 2 := by
              linear_combination (x.1 0 * y.1 0 + x.1 1 * y.1 1) * (↑u2⁻¹ : ℤ_[ℓ]) * h2inv.symm
          _ = ((x.1 0 - x.1 1) * (y.1 0 - y.1 1)) * (↑u2⁻¹ : ℤ_[ℓ]) ^ 2 := by rw [h4]
          _ = (ℓ : ℤ_[ℓ]) ^ 2 * (r * s * (↑u2⁻¹ : ℤ_[ℓ]) ^ 2) := by rw [hr, hs]; ring
      rw [hdiff]
      exact Ideal.mem_span_singleton.mpr ⟨r * s * (↑u2⁻¹ : ℤ_[ℓ]) ^ 2, rfl⟩
    map_zero' := by simp [mk2]
    map_add' := fun x y ↦ by
      change mk2 (((x.1 0 + y.1 0) + (x.1 1 + y.1 1)) * (↑u2⁻¹ : ℤ_[ℓ])) =
        mk2 ((x.1 0 + x.1 1) * (↑u2⁻¹ : ℤ_[ℓ])) + mk2 ((y.1 0 + y.1 1) * (↑u2⁻¹ : ℤ_[ℓ]))
      rw [← map_add]; congr 1; ring
    commutes' := fun a ↦ by
      have h2inv : (2 : ℤ_[ℓ]) * (↑u2⁻¹ : ℤ_[ℓ]) = 1 := by
        have h := u2.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
      change mk2 ((a + a) * (↑u2⁻¹ : ℤ_[ℓ])) = mk2 a
      congr 1; linear_combination a * h2inv }

/-- **Ground Realization (i): Strictly Sharp Rank-$2$ Congruent Hecke Algebra for Odd Primes**:
for any odd prime `ℓ` (`¬ ℓ ∣ 2`), on $A_2 = \{(a, b) \in \mathbb{Z}_\ell^2 \mid \ell \mid a - b\}$
with $\bar\phi_2(a, b) = (a + b) / 2 \pmod{\ell^2}$:
1. $\bar\phi_2$ is surjective and $A_2 \hookrightarrow \mathbb{Z}_\ell^2$ is injective;
2. Both component ideals satisfy $I \cdot \mathbb{Z}_\ell = \mathfrak{m}_\ell^1$ ($m_0 = m_1 = 1$);
3. Neither individual component reaches depth $k = 2$ ($m_0 < 2$, $m_1 < 2$), yet the
   multi-eigenform sum bound is strictly sharp: $k = 2 = m_0 + m_1$. -/
theorem rankTwoCongruent_sharp_realization (ℓ : ℕ) [Fact ℓ.Prime] (h2 : ¬ (ℓ ∣ 2)) :
    Function.Surjective (rankTwoCongruentHom ℓ h2) ∧
      Function.Injective (rankTwoCongruentSubalg ℓ).val ∧
      (∀ i : Fin 2,
        Ideal.map ((Pi.evalAlgHom ℤ_[ℓ] (fun _ : Fin 2 ↦ ℤ_[ℓ]) i).comp
            (rankTwoCongruentSubalg ℓ).val).toRingHom
          (RingHom.ker (rankTwoCongruentHom ℓ h2).toRingHom) =
            IsLocalRing.maximalIdeal ℤ_[ℓ] ^ 1) ∧
      (∃ m : Fin 2 → ℕ,
        m 0 = 1 ∧ m 1 = 1 ∧ m 0 < 2 ∧ m 1 < 2 ∧ 2 = ∑ i : Fin 2, m i ∧
        ∀ i : Fin 2,
          Ideal.map ((Pi.evalAlgHom ℤ_[ℓ] (fun _ : Fin 2 ↦ ℤ_[ℓ]) i).comp
              (rankTwoCongruentSubalg ℓ).val).toRingHom
            (RingHom.ker (rankTwoCongruentHom ℓ h2).toRingHom) =
              IsLocalRing.maximalIdeal ℤ_[ℓ] ^ m i) := by
  have hmax : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
    PadicInt.maximalIdeal_eq_span_p
  have hSurj : Function.Surjective (rankTwoCongruentHom ℓ h2) := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨algebraMap ℤ_[ℓ] (rankTwoCongruentSubalg ℓ) a, (rankTwoCongruentHom ℓ h2).commutes a⟩
  let u2 : (ℤ_[ℓ])ˣ := padicUnitOfNotDvd ℓ 2 h2
  have h2inv : (2 : ℤ_[ℓ]) * (↑u2⁻¹ : ℤ_[ℓ]) = 1 := by
    have h := u2.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
  have hComp : ∀ i : Fin 2,
      Ideal.map ((Pi.evalAlgHom ℤ_[ℓ] (fun _ : Fin 2 ↦ ℤ_[ℓ]) i).comp
          (rankTwoCongruentSubalg ℓ).val).toRingHom
        (RingHom.ker (rankTwoCongruentHom ℓ h2).toRingHom) =
          IsLocalRing.maximalIdeal ℤ_[ℓ] ^ 1 := fun i ↦ by
    rw [pow_one, hmax]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      obtain ⟨r, hr⟩ := x.2
      have hker : (x.1 0 + x.1 1) * (↑u2⁻¹ : ℤ_[ℓ]) ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2} :=
        (Ideal.Quotient.eq_zero_iff_mem).mp hx
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hker
      have hsum : x.1 0 + x.1 1 = (ℓ : ℤ_[ℓ]) ^ 2 * (2 * s) := by
        linear_combination 2 * hs - (x.1 0 + x.1 1) * h2inv
      fin_cases i
      · refine ⟨((ℓ : ℤ_[ℓ]) * (2 * s) + r) * (↑u2⁻¹ : ℤ_[ℓ]), ?_⟩
        change x.1 0 = _
        have h2x0 : 2 * x.1 0 = (ℓ : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) * (2 * s) + r) := by
          linear_combination hsum + hr
        linear_combination (↑u2⁻¹ : ℤ_[ℓ]) * h2x0 - x.1 0 * h2inv
      · refine ⟨((ℓ : ℤ_[ℓ]) * (2 * s) - r) * (↑u2⁻¹ : ℤ_[ℓ]), ?_⟩
        change x.1 1 = _
        have h2x1 : 2 * x.1 1 = (ℓ : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) * (2 * s) - r) := by
          linear_combination hsum - hr
        linear_combination (↑u2⁻¹ : ℤ_[ℓ]) * h2x1 - x.1 1 * h2inv
    · rw [Ideal.span_singleton_le_iff_mem]
      let t : rankTwoCongruentSubalg ℓ :=
        ⟨![(ℓ : ℤ_[ℓ]), -(ℓ : ℤ_[ℓ])], ⟨2, by change (ℓ : ℤ_[ℓ]) - -(ℓ : ℤ_[ℓ]) = _; ring⟩⟩
      have ht_ker : t ∈ RingHom.ker (rankTwoCongruentHom ℓ h2).toRingHom := by
        change Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 2})
          (((ℓ : ℤ_[ℓ]) + -(ℓ : ℤ_[ℓ])) * _) = 0
        simp
      have hmem := Ideal.mem_map_of_mem
        ((Pi.evalAlgHom ℤ_[ℓ] (fun _ : Fin 2 ↦ ℤ_[ℓ]) i).comp
          (rankTwoCongruentSubalg ℓ).val).toRingHom ht_ker
      fin_cases i
      · exact hmem
      · have hneg := Submodule.neg_mem _ hmem
        simpa [t] using hneg
  exact ⟨hSurj, Subtype.val_injective, hComp, ![1, 1], rfl, rfl, by decide, by decide,
    by simp [Fin.sum_univ_two], fun i ↦ by fin_cases i <;> exact hComp _⟩

/-- Closed `0`-hypothesis specialization of `rankTwoCongruent_sharp_realization` at `ℓ = 11`. -/
theorem rankTwoCongruent11_sharp_realization :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    ∃ h2 : ¬ (11 ∣ 2),
      Function.Surjective (rankTwoCongruentHom 11 h2) ∧
      Function.Injective (rankTwoCongruentSubalg 11).val ∧
      (∀ i : Fin 2,
        Ideal.map ((Pi.evalAlgHom ℤ_[11] (fun _ : Fin 2 ↦ ℤ_[11]) i).comp
            (rankTwoCongruentSubalg 11).val).toRingHom
          (RingHom.ker (rankTwoCongruentHom 11 h2).toRingHom) =
            IsLocalRing.maximalIdeal ℤ_[11] ^ 1) ∧
      (∃ m : Fin 2 → ℕ,
        m 0 = 1 ∧ m 1 = 1 ∧ m 0 < 2 ∧ m 1 < 2 ∧ 2 = ∑ i : Fin 2, m i) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h2 : ¬ (11 ∣ 2) := by omega
  obtain ⟨hS, hI, hC, m, h0, h1, hlt0, hlt1, hsum, _⟩ := rankTwoCongruent_sharp_realization 11 h2
  exact ⟨h2, hS, hI, hC, m, h0, h1, hlt0, hlt1, hsum⟩

/-- Rank-$3$ cubic congruent $\mathbb{Z}_\ell$-subalgebra inside $\mathbb{Z}_\ell^3$ spanned by
`1`, `v = ![ℓ, -ℓ, 2 * ℓ]`, and `v ^ 2 = ![ℓ ^ 2, ℓ ^ 2, 4 * ℓ ^ 2]` (satisfying
`v ^ 3 - 2 * ℓ * v ^ 2 - ℓ ^ 2 * v + 2 * ℓ ^ 3 = 0`). -/
@[expose]
def rankThreeCubicSubalg (ℓ : ℕ) [Fact ℓ.Prime] : Subalgebra ℤ_[ℓ] (Fin 3 → ℤ_[ℓ]) where
  carrier := {x : Fin 3 → ℤ_[ℓ] |
    ∃ c₀ c₁ c₂ : ℤ_[ℓ],
      x 0 = c₀ + (ℓ : ℤ_[ℓ]) * c₁ + (ℓ : ℤ_[ℓ]) ^ 2 * c₂ ∧
      x 1 = c₀ - (ℓ : ℤ_[ℓ]) * c₁ + (ℓ : ℤ_[ℓ]) ^ 2 * c₂ ∧
      x 2 = c₀ + 2 * (ℓ : ℤ_[ℓ]) * c₁ + 4 * (ℓ : ℤ_[ℓ]) ^ 2 * c₂}
  mul_mem' {x y} hx hy := by
    rcases hx with ⟨c₀, c₁, c₂, hx0, hx1, hx2⟩
    rcases hy with ⟨d₀, d₁, d₂, hy0, hy1, hy2⟩
    refine ⟨c₀ * d₀ - 2 * (ℓ : ℤ_[ℓ]) ^ 3 * (c₁ * d₂ + c₂ * d₁) - 4 * (ℓ : ℤ_[ℓ]) ^ 4 * (c₂ * d₂),
      c₀ * d₁ + c₁ * d₀ + (ℓ : ℤ_[ℓ]) ^ 2 * (c₁ * d₂ + c₂ * d₁),
      c₀ * d₂ + c₁ * d₁ + c₂ * d₀ + 2 * (ℓ : ℤ_[ℓ]) * (c₁ * d₂ + c₂ * d₁) +
        5 * (ℓ : ℤ_[ℓ]) ^ 2 * (c₂ * d₂), ?_, ?_, ?_⟩
    · change x 0 * y 0 = _; rw [hx0, hy0]; ring
    · change x 1 * y 1 = _; rw [hx1, hy1]; ring
    · change x 2 * y 2 = _; rw [hx2, hy2]; ring
  one_mem' := ⟨1, 0, 0, by simp, by simp, by simp⟩
  add_mem' {x y} hx hy := by
    rcases hx with ⟨c₀, c₁, c₂, hx0, hx1, hx2⟩
    rcases hy with ⟨d₀, d₁, d₂, hy0, hy1, hy2⟩
    refine ⟨c₀ + d₀, c₁ + d₁, c₂ + d₂, ?_, ?_, ?_⟩
    · change x 0 + y 0 = _; rw [hx0, hy0]; ring
    · change x 1 + y 1 = _; rw [hx1, hy1]; ring
    · change x 2 + y 2 = _; rw [hx2, hy2]; ring
  zero_mem' := ⟨0, 0, 0, by simp, by simp, by simp⟩
  algebraMap_mem' r := ⟨r, 0, 0, by simp, by simp, by simp⟩

/-- Membership characterization for `rankThreeCubicSubalg`. -/
@[simp]
theorem mem_rankThreeCubicSubalg {ℓ : ℕ} [Fact ℓ.Prime] (x : Fin 3 → ℤ_[ℓ]) :
    x ∈ rankThreeCubicSubalg ℓ ↔
      ∃ c₀ c₁ c₂ : ℤ_[ℓ],
        x 0 = c₀ + (ℓ : ℤ_[ℓ]) * c₁ + (ℓ : ℤ_[ℓ]) ^ 2 * c₂ ∧
        x 1 = c₀ - (ℓ : ℤ_[ℓ]) * c₁ + (ℓ : ℤ_[ℓ]) ^ 2 * c₂ ∧
        x 2 = c₀ + 2 * (ℓ : ℤ_[ℓ]) * c₁ + 4 * (ℓ : ℤ_[ℓ]) ^ 2 * c₂ :=
  Iff.rfl

/-- Surjective mod-$\ell^3$ cubic congruence homomorphism
$\bar\phi_3 : A_3 \to_{\mathbb{Z}_\ell} \mathbb{Z}_\ell / (\ell^3)$,
$(x_0, x_1, x_2) \mapsto (3 x_0 + x_1 - x_2) / 3 \pmod{\ell^3}$ for any prime $\ell \nmid 3$. -/
@[expose]
def rankThreeCubicHom (ℓ : ℕ) [Fact ℓ.Prime] (h3 : ¬ (ℓ ∣ 3)) :
    rankThreeCubicSubalg ℓ →ₐ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 3}) :=
  let u3 : (ℤ_[ℓ])ˣ := padicUnitOfNotDvd ℓ 3 h3
  let mk3 := Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 3})
  { toFun := fun x ↦ mk3 ((3 * x.1 0 + x.1 1 - x.1 2) * (↑u3⁻¹ : ℤ_[ℓ]))
    map_one' := by
      have h3inv : (3 : ℤ_[ℓ]) * (↑u3⁻¹ : ℤ_[ℓ]) = 1 := by
        have h := u3.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
      change mk3 ((3 * 1 + 1 - 1) * (↑u3⁻¹ : ℤ_[ℓ])) = 1
      rw [show (3 * (1 : ℤ_[ℓ]) + 1 - 1) * (↑u3⁻¹ : ℤ_[ℓ]) = 1 by linear_combination h3inv,
        map_one]
    map_mul' := fun x y ↦ by
      rcases x.2 with ⟨c₀, c₁, c₂, hx0, hx1, hx2⟩
      rcases y.2 with ⟨d₀, d₁, d₂, hy0, hy1, hy2⟩
      have h3inv : (3 : ℤ_[ℓ]) * (↑u3⁻¹ : ℤ_[ℓ]) = 1 := by
        have h := u3.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
      have hcx : (3 * x.1 0 + x.1 1 - x.1 2) * (↑u3⁻¹ : ℤ_[ℓ]) = c₀ := by
        rw [hx0, hx1, hx2]; linear_combination c₀ * h3inv
      have hcy : (3 * y.1 0 + y.1 1 - y.1 2) * (↑u3⁻¹ : ℤ_[ℓ]) = d₀ := by
        rw [hy0, hy1, hy2]; linear_combination d₀ * h3inv
      have hcxy : (3 * (x.1 0 * y.1 0) + x.1 1 * y.1 1 - x.1 2 * y.1 2) * (↑u3⁻¹ : ℤ_[ℓ]) =
          c₀ * d₀ - (ℓ : ℤ_[ℓ]) ^ 3 * (2 * (c₁ * d₂ + c₂ * d₁) + 4 * (ℓ : ℤ_[ℓ]) * (c₂ * d₂)) := by
        rw [hx0, hx1, hx2, hy0, hy1, hy2]
        have hlin :
            3 * ((c₀ + (ℓ : ℤ_[ℓ]) * c₁ + (ℓ : ℤ_[ℓ]) ^ 2 * c₂) *
                (d₀ + (ℓ : ℤ_[ℓ]) * d₁ + (ℓ : ℤ_[ℓ]) ^ 2 * d₂)) +
              (c₀ - (ℓ : ℤ_[ℓ]) * c₁ + (ℓ : ℤ_[ℓ]) ^ 2 * c₂) *
                (d₀ - (ℓ : ℤ_[ℓ]) * d₁ + (ℓ : ℤ_[ℓ]) ^ 2 * d₂) -
              (c₀ + 2 * (ℓ : ℤ_[ℓ]) * c₁ + 4 * (ℓ : ℤ_[ℓ]) ^ 2 * c₂) *
                (d₀ + 2 * (ℓ : ℤ_[ℓ]) * d₁ + 4 * (ℓ : ℤ_[ℓ]) ^ 2 * d₂) =
            3 * (c₀ * d₀ - (ℓ : ℤ_[ℓ]) ^ 3 *
              (2 * (c₁ * d₂ + c₂ * d₁) + 4 * (ℓ : ℤ_[ℓ]) * (c₂ * d₂))) := by
          ring
        rw [hlin]
        linear_combination (c₀ * d₀ - (ℓ : ℤ_[ℓ]) ^ 3 *
          (2 * (c₁ * d₂ + c₂ * d₁) + 4 * (ℓ : ℤ_[ℓ]) * (c₂ * d₂))) * h3inv
      change mk3 ((3 * (x.1 0 * y.1 0) + x.1 1 * y.1 1 - x.1 2 * y.1 2) * (↑u3⁻¹ : ℤ_[ℓ])) =
        mk3 ((3 * x.1 0 + x.1 1 - x.1 2) * (↑u3⁻¹ : ℤ_[ℓ])) *
          mk3 ((3 * y.1 0 + y.1 1 - y.1 2) * (↑u3⁻¹ : ℤ_[ℓ]))
      rw [hcx, hcy, hcxy, ← map_mul, Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton.mpr
        ⟨-(2 * (c₁ * d₂ + c₂ * d₁) + 4 * (ℓ : ℤ_[ℓ]) * (c₂ * d₂)), by ring⟩
    map_zero' := by simp [mk3]
    map_add' := fun x y ↦ by
      change mk3 ((3 * (x.1 0 + y.1 0) + (x.1 1 + y.1 1) - (x.1 2 + y.1 2)) * (↑u3⁻¹ : ℤ_[ℓ])) =
        mk3 ((3 * x.1 0 + x.1 1 - x.1 2) * (↑u3⁻¹ : ℤ_[ℓ])) +
          mk3 ((3 * y.1 0 + y.1 1 - y.1 2) * (↑u3⁻¹ : ℤ_[ℓ]))
      rw [← map_add]; congr 1; ring
    commutes' := fun a ↦ by
      have h3inv : (3 : ℤ_[ℓ]) * (↑u3⁻¹ : ℤ_[ℓ]) = 1 := by
        have h := u3.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
      change mk3 ((3 * a + a - a) * (↑u3⁻¹ : ℤ_[ℓ])) = mk3 a
      congr 1; linear_combination a * h3inv }

/-- **Ground Realization (ii): Sharp $3$-Eigenform Cubic Congruence for Primes $\ell \ge 5$**:
for any prime `ℓ` with `¬ ℓ ∣ 2` and `¬ ℓ ∣ 3`, on `rankThreeCubicSubalg ℓ` with
`rankThreeCubicHom ℓ h3`:
1. `rankThreeCubicHom ℓ h3` is surjective and `(rankThreeCubicSubalg ℓ).val` is injective;
2. Every component ideal satisfies $I \cdot \mathbb{Z}_\ell = \mathfrak{m}_\ell^1$
   ($m_0 = m_1 = m_2 = 1$);
3. Exact equality $k = 3 = m_0 + m_1 + m_2$. -/
theorem rankThreeCubic_sharp_realization (ℓ : ℕ) [Fact ℓ.Prime] (h2 : ¬ (ℓ ∣ 2))
    (h3 : ¬ (ℓ ∣ 3)) :
    Function.Surjective (rankThreeCubicHom ℓ h3) ∧
      Function.Injective (rankThreeCubicSubalg ℓ).val ∧
      (∀ i : Fin 3,
        Ideal.map ((Pi.evalAlgHom ℤ_[ℓ] (fun _ : Fin 3 ↦ ℤ_[ℓ]) i).comp
            (rankThreeCubicSubalg ℓ).val).toRingHom
          (RingHom.ker (rankThreeCubicHom ℓ h3).toRingHom) =
            IsLocalRing.maximalIdeal ℤ_[ℓ] ^ 1) ∧
      (∃ m : Fin 3 → ℕ,
        m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 1 ∧ 3 = ∑ i : Fin 3, m i ∧
        ∀ i : Fin 3,
          Ideal.map ((Pi.evalAlgHom ℤ_[ℓ] (fun _ : Fin 3 ↦ ℤ_[ℓ]) i).comp
              (rankThreeCubicSubalg ℓ).val).toRingHom
            (RingHom.ker (rankThreeCubicHom ℓ h3).toRingHom) =
              IsLocalRing.maximalIdeal ℤ_[ℓ] ^ m i) := by
  have hmax : IsLocalRing.maximalIdeal ℤ_[ℓ] = Ideal.span {(ℓ : ℤ_[ℓ])} :=
    PadicInt.maximalIdeal_eq_span_p
  have hSurj : Function.Surjective (rankThreeCubicHom ℓ h3) := fun q ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨algebraMap ℤ_[ℓ] (rankThreeCubicSubalg ℓ) a, (rankThreeCubicHom ℓ h3).commutes a⟩
  let u3 : (ℤ_[ℓ])ˣ := padicUnitOfNotDvd ℓ 3 h3
  have h3inv : (3 : ℤ_[ℓ]) * (↑u3⁻¹ : ℤ_[ℓ]) = 1 := by
    have h := u3.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
  have hComp : ∀ i : Fin 3,
      Ideal.map ((Pi.evalAlgHom ℤ_[ℓ] (fun _ : Fin 3 ↦ ℤ_[ℓ]) i).comp
          (rankThreeCubicSubalg ℓ).val).toRingHom
        (RingHom.ker (rankThreeCubicHom ℓ h3).toRingHom) =
          IsLocalRing.maximalIdeal ℤ_[ℓ] ^ 1 := fun i ↦ by
    rw [pow_one, hmax]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]
      rcases x.2 with ⟨c₀, c₁, c₂, hx0, hx1, hx2⟩
      have hker : c₀ ∈ Ideal.span {(ℓ : ℤ_[ℓ]) ^ 3} := by
        have h0 := (Ideal.Quotient.eq_zero_iff_mem).mp hx
        have hcx : (3 * x.1 0 + x.1 1 - x.1 2) * (↑u3⁻¹ : ℤ_[ℓ]) = c₀ := by
          rw [hx0, hx1, hx2]; linear_combination c₀ * h3inv
        rwa [← hcx]
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hker
      fin_cases i
      · refine ⟨(ℓ : ℤ_[ℓ]) ^ 2 * s + c₁ + (ℓ : ℤ_[ℓ]) * c₂, ?_⟩
        change x.1 0 = _; rw [hx0, hs]; ring
      · refine ⟨(ℓ : ℤ_[ℓ]) ^ 2 * s - c₁ + (ℓ : ℤ_[ℓ]) * c₂, ?_⟩
        change x.1 1 = _; rw [hx1, hs]; ring
      · refine ⟨(ℓ : ℤ_[ℓ]) ^ 2 * s + 2 * c₁ + 4 * (ℓ : ℤ_[ℓ]) * c₂, ?_⟩
        change x.1 2 = _; rw [hx2, hs]; ring
    · rw [Ideal.span_singleton_le_iff_mem]
      let v : rankThreeCubicSubalg ℓ :=
        ⟨![(ℓ : ℤ_[ℓ]), -(ℓ : ℤ_[ℓ]), 2 * (ℓ : ℤ_[ℓ])],
          ⟨0, 1, 0, by change (ℓ : ℤ_[ℓ]) = _; ring,
            by change -(ℓ : ℤ_[ℓ]) = _; ring,
            by change 2 * (ℓ : ℤ_[ℓ]) = _; ring⟩⟩
      have hv_ker : v ∈ RingHom.ker (rankThreeCubicHom ℓ h3).toRingHom := by
        change Ideal.Quotient.mk (Ideal.span {(ℓ : ℤ_[ℓ]) ^ 3})
          ((3 * (ℓ : ℤ_[ℓ]) + -(ℓ : ℤ_[ℓ]) - 2 * (ℓ : ℤ_[ℓ])) * _) = 0
        have h0 : 3 * (ℓ : ℤ_[ℓ]) + -(ℓ : ℤ_[ℓ]) - 2 * (ℓ : ℤ_[ℓ]) = 0 := by ring
        rw [h0, zero_mul, map_zero]
      have hmem := Ideal.mem_map_of_mem
        ((Pi.evalAlgHom ℤ_[ℓ] (fun _ : Fin 3 ↦ ℤ_[ℓ]) i).comp
          (rankThreeCubicSubalg ℓ).val).toRingHom hv_ker
      fin_cases i
      · exact hmem
      · have hneg := Submodule.neg_mem _ hmem
        simpa [v] using hneg
      · let u2 : (ℤ_[ℓ])ˣ := padicUnitOfNotDvd ℓ 2 h2
        have h2inv : (2 : ℤ_[ℓ]) * (↑u2⁻¹ : ℤ_[ℓ]) = 1 := by
          have h := u2.mul_inv; rwa [coe_padicUnitOfNotDvd] at h
        have hmul := Ideal.mul_mem_right (↑u2⁻¹ : ℤ_[ℓ]) _ hmem
        have hv2 : (v.1 2) * (↑u2⁻¹ : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) := by
          change (2 * (ℓ : ℤ_[ℓ])) * (↑u2⁻¹ : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ])
          linear_combination (ℓ : ℤ_[ℓ]) * h2inv
        simpa [hv2] using hmul
  exact ⟨hSurj, Subtype.val_injective, hComp, ![1, 1, 1], rfl, rfl, rfl,
    by simp [Fin.sum_univ_three], fun i ↦ by fin_cases i <;> exact hComp _⟩

/-- Closed `0`-hypothesis specialization of `rankThreeCubic_sharp_realization` at `ℓ = 11`. -/
theorem rankThreeCubic11_sharp_realization :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    ∃ h3 : ¬ (11 ∣ 3),
      Function.Surjective (rankThreeCubicHom 11 h3) ∧
      Function.Injective (rankThreeCubicSubalg 11).val ∧
      (∀ i : Fin 3,
        Ideal.map ((Pi.evalAlgHom ℤ_[11] (fun _ : Fin 3 ↦ ℤ_[11]) i).comp
            (rankThreeCubicSubalg 11).val).toRingHom
          (RingHom.ker (rankThreeCubicHom 11 h3).toRingHom) =
            IsLocalRing.maximalIdeal ℤ_[11] ^ 1) ∧
      (∃ m : Fin 3 → ℕ, m 0 = 1 ∧ m 1 = 1 ∧ m 2 = 1 ∧ 3 = ∑ i : Fin 3, m i) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h2 : ¬ (11 ∣ 2) := by omega
  have h3 : ¬ (11 ∣ 3) := by omega
  obtain ⟨hS, hI, hC, m, h0, h1, h2m, hsum, _⟩ := rankThreeCubic_sharp_realization 11 h2 h3
  exact ⟨h3, hS, hI, hC, m, h0, h1, h2m, hsum⟩

/-- Congruence homomorphism $\bar\phi_k : \mathbb{Z}_\ell[\varepsilon]/(\varepsilon^2) \to
\mathbb{Z}_\ell/(\ell^k)$ sending $a + b\varepsilon \mapsto a \pmod{\ell^k}$
(`ε ↦ 0 mod ℓ^k`). -/
@[expose]
def dualNumberCongruenceHom (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    DualNumber ℤ_[ℓ] →ₐ[ℤ_[ℓ]] (ℤ_[ℓ] ⧸ Ideal.span {(ℓ : ℤ_[ℓ]) ^ k}) :=
  (Ideal.Quotient.mkₐ ℤ_[ℓ] (Ideal.span {(ℓ : ℤ_[ℓ]) ^ k})).comp
    (TrivSqZeroExt.fstHom ℤ_[ℓ] _ _)

/-- Evaluation of `dualNumberCongruenceHom ℓ k` on `DualNumber.eps`. -/
@[simp]
theorem dualNumberCongruenceHom_eps (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    dualNumberCongruenceHom ℓ k DualNumber.eps = 0 := by
  change Ideal.Quotient.mk _ (TrivSqZeroExt.fst (DualNumber.eps : DualNumber ℤ_[ℓ])) = 0
  rw [DualNumber.eps, TrivSqZeroExt.fst_inr, map_zero]

/-- **Sharpness Counterexample (Non-Reduced $\mathbb{Z}_\ell[\varepsilon]/(\varepsilon^2)$)**:
dropping reducedness destroys the multi-eigenform congruence bound for arbitrary depth $k \ge 1$:
1. `DualNumber ℤ_[ℓ]` is NOT reduced (`DualNumber.eps ≠ 0` and `DualNumber.eps ^ 2 = 0`);
2. No `ℤ_[ℓ]`-algebra homomorphism `DualNumber ℤ_[ℓ] →ₐ[ℤ_[ℓ]] (∀ i : Fin r, O_i i)` into any
   product of integral domains can be injective;
3. For EVERY `k : ℕ`, `dualNumberCongruenceHom ℓ k` is surjective and sends `DualNumber.eps ↦ 0`
   modulo `ℓ ^ k`;
4. Its Eisenstein augmentation `lam = TrivSqZeroExt.fstHom` has vanishing Hida congruence ideal
   `hidaCongruenceIdeal lam = ⊥` (infinite congruence depth `⊤`), and the empty cuspidal component
   sum `∑ _i : Fin 0, 0 = 0 < k` is violated for every `k ≥ 1`. -/
theorem dualNumber_nonreduced_sharpness (ℓ : ℕ) [Fact ℓ.Prime] :
    ¬ IsReduced (DualNumber ℤ_[ℓ]) ∧
      (∀ (r : ℕ) (O_i : Fin r → Type) [∀ i, CommRing (O_i i)] [∀ i, IsDomain (O_i i)]
          [∀ i, Algebra ℤ_[ℓ] (O_i i)] (π : DualNumber ℤ_[ℓ] →ₐ[ℤ_[ℓ]] ∀ i : Fin r, O_i i),
        ¬ Function.Injective π) ∧
      (∀ k : ℕ,
        Function.Surjective (dualNumberCongruenceHom ℓ k) ∧
        (DualNumber.eps : DualNumber ℤ_[ℓ]) ∈
          RingHom.ker (dualNumberCongruenceHom ℓ k).toRingHom) ∧
      DvrFittingTransfer.hidaCongruenceIdeal
        (TrivSqZeroExt.fstHom ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ]) = ⊥ ∧
      (∀ k : ℕ, 1 ≤ k → ¬ (k ≤ ∑ _i : Fin 0, (0 : ℕ))) := by
  have heps_ne : (DualNumber.eps : DualNumber ℤ_[ℓ]) ≠ 0 := by
    intro h0
    have h1 : TrivSqZeroExt.snd (DualNumber.eps : DualNumber ℤ_[ℓ]) = 0 := by
      rw [h0, TrivSqZeroExt.snd_zero]
    rw [DualNumber.eps, TrivSqZeroExt.snd_inr] at h1
    exact one_ne_zero h1
  have heps_sq : (DualNumber.eps : DualNumber ℤ_[ℓ]) ^ 2 = 0 := by
    rw [sq]; exact DualNumber.eps_mul_eps
  refine ⟨fun hRed ↦ heps_ne (hRed.eq_zero _ ⟨2, heps_sq⟩), ?_, ?_, ?_,
    fun k hk ↦ by simp; omega⟩
  · intro r O_i _ _ _ π hInj
    have h0 : π DualNumber.eps = 0 := by
      ext i
      have hsq : (π DualNumber.eps i) ^ 2 = 0 := by
        rw [← Pi.pow_apply, ← map_pow, heps_sq, map_zero, Pi.zero_apply]
      exact eq_zero_of_pow_eq_zero hsq
    exact heps_ne (hInj (h0.trans (map_zero π).symm))
  · intro k
    refine ⟨fun q ↦ ?_, dualNumberCongruenceHom_eps ℓ k⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨algebraMap ℤ_[ℓ] (DualNumber ℤ_[ℓ]) a, (dualNumberCongruenceHom ℓ k).commutes a⟩
  · rw [DvrFittingTransfer.hidaCongruenceIdeal_eq_map, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot]
    have hmem_eps : (DualNumber.eps : DualNumber ℤ_[ℓ]) ∈
        DvrFittingTransfer.heckeAugIdeal (TrivSqZeroExt.fstHom ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ]) := by
      change TrivSqZeroExt.fst (DualNumber.eps : DualNumber ℤ_[ℓ]) = 0
      rw [DualNumber.eps, TrivSqZeroExt.fst_inr]
    have hmul0 : x * (DualNumber.eps : DualNumber ℤ_[ℓ]) = 0 :=
      Submodule.mem_annihilator.mp hx _ hmem_eps
    have hsnd := congrArg TrivSqZeroExt.snd hmul0
    rw [TrivSqZeroExt.snd_zero, DualNumber.eps, TrivSqZeroExt.snd_mul,
      TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, MulOpposite.op_zero, zero_smul, add_zero,
      smul_eq_mul, mul_one] at hsnd
    exact hsnd

/-- Closed `0`-hypothesis specialization of `dualNumber_nonreduced_sharpness` at `ℓ = 11`. -/
theorem dualNumber11_nonreduced_sharpness :
    let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    ¬ IsReduced (DualNumber ℤ_[11]) ∧
      (∀ (r : ℕ) (O_i : Fin r → Type) [∀ i, CommRing (O_i i)] [∀ i, IsDomain (O_i i)]
          [∀ i, Algebra ℤ_[11] (O_i i)] (π : DualNumber ℤ_[11] →ₐ[ℤ_[11]] ∀ i : Fin r, O_i i),
        ¬ Function.Injective π) ∧
      (∀ k : ℕ,
        Function.Surjective (dualNumberCongruenceHom 11 k) ∧
        (DualNumber.eps : DualNumber ℤ_[11]) ∈
          RingHom.ker (dualNumberCongruenceHom 11 k).toRingHom) ∧
      DvrFittingTransfer.hidaCongruenceIdeal
        (TrivSqZeroExt.fstHom ℤ_[11] ℤ_[11] ℤ_[11]) = ⊥ ∧
      (∀ k : ℕ, 1 ≤ k → ¬ (k ≤ ∑ _i : Fin 0, (0 : ℕ))) := by
  let _ : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact dualNumber_nonreduced_sharpness 11

end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelEigenformLift
