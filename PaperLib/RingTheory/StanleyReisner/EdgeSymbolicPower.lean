/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import PaperLib.RingTheory.Ideal.AssociatedSymbolicPower
public import PaperLib.RingTheory.StanleyReisner.Defs
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal

import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import PaperLib.RingTheory.MvPolynomial.MonomialSymbolic

/-!
# Minimal-Prime Primary Decomposition and Symbolic Powers of Edge Ideals

For any simple graph `G : SimpleGraph V` and commutative semiring `R`, the edge ideal
`G.edgeIdeal R` equals the intersection of the coordinate prime ideals
`MvPolynomial.coordVarIdeal R C` over all minimal vertex covers `C` of `G`
(`SimpleGraph.edgeIdeal_eq_iInf_isMinimalVertexCover`), and over a nontrivial commutative semiring
without zero divisors these ideals form precisely `(G.edgeIdeal R).minimalPrimes`
(`SimpleGraph.minimalPrimes_edgeIdeal_eq`). When `V` is finite, they form a finite minimal primary
decomposition `SimpleGraph.minimalVertexCoverPrimes R G` of `G.edgeIdeal R`, which over an integral
domain identifies `associatedPrimes` with `minimalPrimes` and `associatedSymbolicPow` with
`minimalSymbolicPow`, expresses `(G.edgeIdeal R).associatedSymbolicPow n` as the intersection of
ordinary powers `(MvPolynomial.coordVarIdeal R C) ^ n`, and characterizes monic monomial membership
by `s ≤ ∑ v ∈ C, α v` across all minimal vertex covers `C : Finset V`.

For bipartite graphs on a finite vertex set over an integral domain, the
Simis–Vasconcelos–Villarreal theorem
(`SimpleGraph.IsBipartite.associatedSymbolicPow_edgeIdeal_eq_pow`) proves that every
associated-prime and minimal-prime symbolic power of `G.edgeIdeal R` coincides with its ordinary
power `G.edgeIdeal R ^ s`, proved combinatorially via Hall's marriage theorem applied to a
vertex-multiplicity blowup. Concrete examples include `completeBipartiteGraph V₁ V₂`, even cycle
graphs (`cycleGraph 4` over `ℚ`), and the triangle `K₃ = (⊤ : SimpleGraph (Fin 3))`
(`cycleGraph 3`), where `X 0 * X 1 * X 2 ∈ I^{(2)} \ I^2` separates the ordinary square from the
symbolic square. All results are proved under standard Lean axioms.

## Main definitions

* `SimpleGraph.minimalVertexCoverPrimes`: the finite set of coordinate prime ideals
  `MvPolynomial.coordVarIdeal R (C : Set V)` indexed by minimal vertex covers `C : Finset V` of `G`
  when `[Finite V]`.

## Main results

* `SimpleGraph.exists_isMinimalVertexCover_subset`,
  `SimpleGraph.edgeIdeal_eq_iInf_isMinimalVertexCover`,
  `SimpleGraph.edgeIdeal_eq_iInf_isMinimalVertexCover_finset`,
  `SimpleGraph.edgeIdeal_eq_finsetInf_minimalVertexCoverPrimes`,
  `SimpleGraph.isMinimalPrimaryDecomposition_minimalVertexCoverPrimes`,
  `SimpleGraph.minimalPrimes_edgeIdeal_eq`: minimal vertex cover primary decomposition and minimal
  primes of edge ideals.
* `SimpleGraph.associatedPrimes_edgeIdeal_eq`,
  `SimpleGraph.associatedSymbolicPow_edgeIdeal_eq_minimalSymbolicPow`,
  `SimpleGraph.minimalSymbolicPow_edgeIdeal_eq_iInf_pow_isMinimalVertexCover`,
  `SimpleGraph.associatedSymbolicPow_edgeIdeal_eq_iInf_pow_isMinimalVertexCover`,
  `SimpleGraph.monomial_one_mem_associatedSymbolicPow_edgeIdeal_iff`,
  `SimpleGraph.isMonomialIdeal_associatedSymbolicPow_edgeIdeal`: associated primes, symbolic powers,
  coordinate-power intersections, and monomial membership criteria.
* `SimpleGraph.IsBipartite.associatedSymbolicPow_edgeIdeal_eq_pow`,
  `SimpleGraph.IsBipartite.minimalSymbolicPow_edgeIdeal_eq_pow`: Simis–Vasconcelos–Villarreal
  theorem for bipartite edge ideals.
* `SimpleGraph.associatedSymbolicPow_edgeIdeal_completeBipartiteGraph`,
  `SimpleGraph.associatedSymbolicPow_edgeIdeal_cycleGraph_even`,
  `SimpleGraph.associatedSymbolicPow_edgeIdeal_cycleGraph_four`,
  `SimpleGraph.X_prod_mem_associatedSymbolicPow_two_top_fin_three`,
  `SimpleGraph.X_prod_notMem_edgeIdeal_sq_top_fin_three`,
  `SimpleGraph.edgeIdeal_sq_lt_associatedSymbolicPow_two_top_fin_three`,
  `SimpleGraph.edgeIdeal_sq_lt_associatedSymbolicPow_two_cycleGraph_three`: bipartite equality and
  odd-cycle strict-separation examples.

## References

* A. Simis, W. V. Vasconcelos, and R. H. Villarreal, "On the ideal theory of graphs",
  *J. Algebra* 167 (1994), 389–416, `doi:10.1006/jabr.1994.1192`.
* J. Herzog and T. Hibi, *Monomial Ideals*, Graduate Texts in Mathematics 260, Springer, 2011,
  `doi:10.1007/978-0-85729-106-6`.
* R. H. Villarreal, *Monomial Algebras*, Pure and Applied Mathematics 238, Marcel Dekker, 2001,
  `doi:10.1201/9780824746193`.
* E. Miller and B. Sturmfels, *Combinatorial Commutative Algebra*, Graduate Texts in Mathematics
  227, Springer, 2005, `doi:10.1007/b138602`.
* N. C. Minh and N. V. Trung, "Cohen–Macaulayness of monomial ideals and symbolic powers of
  Stanley–Reisner ideals", *Adv. Math.* 226 (2011), 1285–1306, `doi:10.1016/j.aim.2010.08.005`.
-/

public section

namespace SimpleGraph

/-! ### 1. Minimal-prime primary decomposition and symbolic powers of edge ideals -/

section PrimaryDecomposition

variable {V : Type*}

private lemma X_mem_coordVarIdeal_iff {R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set V} {v : V} :
    (MvPolynomial.X v : MvPolynomial V R) ∈ MvPolynomial.coordVarIdeal R S ↔ v ∈ S := by
  classical
  refine ⟨fun h ↦ ?_, fun hv ↦ by
    rw [MvPolynomial.coordVarIdeal_def]
    exact Ideal.subset_span ⟨v, hv, rfl⟩⟩
  rw [MvPolynomial.mem_coordVarIdeal_iff, MvPolynomial.support_X] at h
  obtain ⟨w, hw, hwv⟩ := h (Finsupp.single v 1) (Finset.mem_singleton_self _)
  by_contra hv
  exact hwv (Finsupp.single_eq_of_ne (fun heq ↦ hv (heq ▸ hw)))

/-- Every vertex cover `C` of a simple graph `G` contains a minimal vertex cover `D ⊆ C`. -/
theorem exists_isMinimalVertexCover_subset {G : SimpleGraph V} {C : Set V}
    (hC : G.IsVertexCover C) :
    ∃ D ⊆ C, G.IsMinimalVertexCover D := by
  let F : Set (Set V) := {S : Set V | G.IsIndepSet S ∧ Cᶜ ⊆ S}
  have hCc : Cᶜ ∈ F := ⟨isVertexCover_iff_isIndepSet_compl.mp hC, Set.Subset.rfl⟩
  have hzorn : ∃ M, Cᶜ ⊆ M ∧ Maximal (· ∈ F) M := by
    refine zorn_subset_nonempty F (fun c hcF hc_chain hc_ne ↦ ?_) Cᶜ hCc
    refine ⟨⋃₀ c, ⟨fun u hu v hv hne hadj ↦ ?_, ?_⟩, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨S₁, hS₁c, huS₁⟩ := Set.mem_sUnion.mp hu
      obtain ⟨S₂, hS₂c, hvS₂⟩ := Set.mem_sUnion.mp hv
      rcases hc_chain.total hS₁c hS₂c with h12 | h21
      · exact (hcF hS₂c).1 (h12 huS₁) hvS₂ hne hadj
      · exact (hcF hS₁c).1 huS₁ (h21 hvS₂) hne hadj
    · obtain ⟨S₀, hS₀c⟩ := hc_ne
      exact (hcF hS₀c).2.trans (Set.subset_sUnion_of_mem hS₀c)
  obtain ⟨M, _, hMF, hMmax⟩ := hzorn
  refine ⟨Mᶜ, Set.compl_subset_comm.mp hMF.2, ?_⟩
  rw [isMinimalVertexCover_iff]
  refine ⟨isVertexCover_iff_isIndepSet_compl.mpr (by simpa only [compl_compl] using hMF.1), ?_⟩
  intro D hD hDM
  have hMD : M ⊆ Dᶜ := Set.subset_compl_comm.mp hDM
  have hDF : Dᶜ ∈ F := ⟨isVertexCover_iff_isIndepSet_compl.mp hD, hMF.2.trans hMD⟩
  exact Set.compl_subset_comm.mp (hMmax hDF hMD)

/-- Over any commutative semiring `R`, the edge ideal `G.edgeIdeal R` equals the intersection of
`MvPolynomial.coordVarIdeal R C` over all minimal vertex covers `C` of `G`. -/
theorem edgeIdeal_eq_iInf_isMinimalVertexCover (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    G.edgeIdeal R =
      ⨅ (C : Set V) (_ : G.IsMinimalVertexCover C), MvPolynomial.coordVarIdeal R C := by
  rw [edgeIdeal_eq_iInf_span_X_isVertexCover]
  simp only [← MvPolynomial.coordVarIdeal_def]
  refine le_antisymm (le_iInf₂ fun C hC ↦ iInf₂_le C hC.isVertexCover) (le_iInf₂ fun C hC ↦ ?_)
  obtain ⟨D, hDC, hDmin⟩ := exists_isMinimalVertexCover_subset hC
  exact (iInf₂_le D hDmin).trans (MvPolynomial.coordVarIdeal_mono R hDC)

/-- Over any commutative semiring `R` and finite vertex type `V`, `G.edgeIdeal R` equals the
intersection of `MvPolynomial.coordVarIdeal R (C : Set V)` over all minimal vertex covers
`C : Finset V` of `G`. -/
theorem edgeIdeal_eq_iInf_isMinimalVertexCover_finset (R : Type*) [CommSemiring R] [Finite V]
    (G : SimpleGraph V) :
    G.edgeIdeal R =
      ⨅ (C : Finset V) (_ : G.IsMinimalVertexCover (C : Set V)),
        MvPolynomial.coordVarIdeal R (C : Set V) := by
  rw [edgeIdeal_eq_iInf_isMinimalVertexCover]
  refine le_antisymm (le_iInf₂ fun C hC ↦ iInf₂_le (C : Set V) hC) (le_iInf₂ fun C hC ↦ ?_)
  have hCfin := Set.toFinite C
  refine iInf₂_le_of_le hCfin.toFinset ?_ (by rw [hCfin.coe_toFinset])
  simpa only [hCfin.coe_toFinset] using hC

/-- The finite set of coordinate prime ideals `MvPolynomial.coordVarIdeal R (C : Set V)` indexed
by minimal vertex covers `C : Finset V` of `G` when `[Finite V]`. -/
@[expose] noncomputable def minimalVertexCoverPrimes (R : Type*) [CommSemiring R] [Finite V]
    (G : SimpleGraph V) : Finset (Ideal (MvPolynomial V R)) :=
  (Set.toFinite ((fun C : Finset V ↦ MvPolynomial.coordVarIdeal R (C : Set V)) ''
    {C : Finset V | G.IsMinimalVertexCover (C : Set V)})).toFinset

/-- Definitional unfolding of `SimpleGraph.minimalVertexCoverPrimes`. -/
lemma minimalVertexCoverPrimes_def (R : Type*) [CommSemiring R] [Finite V] (G : SimpleGraph V) :
    G.minimalVertexCoverPrimes R =
      (Set.toFinite ((fun C : Finset V ↦ MvPolynomial.coordVarIdeal R (C : Set V)) ''
        {C : Finset V | G.IsMinimalVertexCover (C : Set V)})).toFinset :=
  rfl

/-- Membership criterion for `SimpleGraph.minimalVertexCoverPrimes`. -/
theorem mem_minimalVertexCoverPrimes_iff {R : Type*} [CommSemiring R] [Finite V]
    {G : SimpleGraph V} {P : Ideal (MvPolynomial V R)} :
    P ∈ G.minimalVertexCoverPrimes R ↔
      ∃ C : Finset V, G.IsMinimalVertexCover (C : Set V) ∧
        P = MvPolynomial.coordVarIdeal R (C : Set V) := by
  rw [minimalVertexCoverPrimes_def, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨C, hC, hP⟩ ↦ ⟨C, hC, hP.symm⟩, fun ⟨C, hC, hP⟩ ↦ ⟨C, hC, hP.symm⟩⟩

/-- Set-level membership criterion for `SimpleGraph.minimalVertexCoverPrimes`. -/
theorem mem_minimalVertexCoverPrimes_iff_set {R : Type*} [CommSemiring R] [Finite V]
    {G : SimpleGraph V} {P : Ideal (MvPolynomial V R)} :
    P ∈ G.minimalVertexCoverPrimes R ↔
      ∃ C : Set V, G.IsMinimalVertexCover C ∧ P = MvPolynomial.coordVarIdeal R C := by
  rw [mem_minimalVertexCoverPrimes_iff]
  refine ⟨fun ⟨C, hC, hP⟩ ↦ ⟨(C : Set V), hC, hP⟩, fun ⟨C, hC, hP⟩ ↦ ?_⟩
  have hCfin := Set.toFinite C
  exact ⟨hCfin.toFinset, by simpa only [hCfin.coe_toFinset] using hC,
    by simpa only [hCfin.coe_toFinset] using hP⟩

/-- Over any commutative semiring `R` and finite vertex type `V`, the infimum of
`G.minimalVertexCoverPrimes R` equals `G.edgeIdeal R`. -/
theorem edgeIdeal_eq_finsetInf_minimalVertexCoverPrimes (R : Type*) [CommSemiring R] [Finite V]
    (G : SimpleGraph V) :
    (G.minimalVertexCoverPrimes R).inf id = G.edgeIdeal R := by
  rw [Finset.inf_eq_iInf, edgeIdeal_eq_iInf_isMinimalVertexCover_finset]
  refine le_antisymm (le_iInf₂ fun C hC ↦ ?_) (le_iInf₂ fun P hP ↦ ?_)
  · exact iInf₂_le (MvPolynomial.coordVarIdeal R (C : Set V))
      (mem_minimalVertexCoverPrimes_iff.mpr ⟨C, hC, rfl⟩)
  · obtain ⟨C, hC, rfl⟩ := mem_minimalVertexCoverPrimes_iff.mp hP
    exact iInf₂_le C hC

/-- Over a nontrivial commutative semiring without zero divisors and a finite vertex type `V`,
`G.minimalVertexCoverPrimes R` is a minimal primary decomposition of `G.edgeIdeal R`. -/
theorem isMinimalPrimaryDecomposition_minimalVertexCoverPrimes (R : Type*) [CommSemiring R]
    [Nontrivial R] [NoZeroDivisors R] [Finite V] (G : SimpleGraph V) :
    (G.edgeIdeal R).IsMinimalPrimaryDecomposition (G.minimalVertexCoverPrimes R) := by
  classical
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨?_, ?_, ?_, ?_⟩
  · exact edgeIdeal_eq_finsetInf_minimalVertexCoverPrimes R G
  · intro Q hQ
    obtain ⟨C, _, rfl⟩ := mem_minimalVertexCoverPrimes_iff.mp hQ
    exact (MvPolynomial.isPrime_coordVarIdeal R (C : Set V)).isPrimary
  · intro Q₁ hQ₁ Q₂ hQ₂ hne hrad
    obtain ⟨C₁, _, rfl⟩ := mem_minimalVertexCoverPrimes_iff.mp (Finset.mem_coe.mp hQ₁)
    obtain ⟨C₂, _, rfl⟩ := mem_minimalVertexCoverPrimes_iff.mp (Finset.mem_coe.mp hQ₂)
    rw [(MvPolynomial.isPrime_coordVarIdeal R (C₁ : Set V)).radical,
      (MvPolynomial.isPrime_coordVarIdeal R (C₂ : Set V)).radical] at hrad
    exact hne hrad
  · intro Q hQ hle
    obtain ⟨C, hC, rfl⟩ := mem_minimalVertexCoverPrimes_iff.mp hQ
    let others := (G.minimalVertexCoverPrimes R).erase (MvPolynomial.coordVarIdeal R (C : Set V))
    have hwitness (Q' : others) : ∃ v : V,
        (MvPolynomial.X v : MvPolynomial V R) ∈ Q'.1 ∧ v ∉ C := by
      obtain ⟨hQ'_ne, hQ'_mem⟩ := Finset.mem_erase.mp Q'.2
      obtain ⟨C', hC', hQ'_eq⟩ := mem_minimalVertexCoverPrimes_iff.mp hQ'_mem
      have hnot_sub : ¬ (C' : Set V) ⊆ (C : Set V) := fun hsub ↦ by
        have heq_set : (C : Set V) = (C' : Set V) :=
          Set.Subset.antisymm ((isMinimalVertexCover_iff.mp hC).2 hC'.isVertexCover hsub) hsub
        exact hQ'_ne (hQ'_eq ▸ heq_set ▸ rfl)
      obtain ⟨v, hvC', hvC⟩ := Set.not_subset.mp hnot_sub
      refine ⟨v, hQ'_eq ▸ (X_mem_coordVarIdeal_iff (R := R)).mpr hvC', ?_⟩
      simpa only [Finset.mem_coe] using hvC
    choose v hv_mem hv_not using hwitness
    let w : MvPolynomial V R := ∏ Q' ∈ others.attach, MvPolynomial.X (v Q')
    have hw_inf : w ∈ others.inf id := by
      rw [Submodule.mem_finsetInf]
      intro Q' hQ'
      rw [id_eq]
      let q : others := ⟨Q', hQ'⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem
        (fun x : others ↦ (MvPolynomial.X (v x) : MvPolynomial V R))
        (Finset.mem_attach others q)
      change (∏ x ∈ others.attach, MvPolynomial.X (v x)) ∈ Q'
      rw [hc]
      exact Q'.mul_mem_right c (hv_mem q)
    have hw_not : w ∉ MvPolynomial.coordVarIdeal R (C : Set V) := by
      have hprime := MvPolynomial.isPrime_coordVarIdeal R (C : Set V)
      have hmem : ∀ Q' ∈ others.attach,
          (MvPolynomial.X (v Q') : MvPolynomial V R) ∈
            (MvPolynomial.coordVarIdeal R (C : Set V)).primeCompl := fun Q' _ ↦
        show (MvPolynomial.X (v Q') : MvPolynomial V R) ∉ MvPolynomial.coordVarIdeal R (C : Set V)
          from mt (X_mem_coordVarIdeal_iff (R := R)).mp (hv_not Q')
      exact (MvPolynomial.coordVarIdeal R (C : Set V)).primeCompl.prod_mem hmem
    exact hw_not (hle hw_inf)

/-- Over a nontrivial commutative semiring without zero divisors, the minimal primes over
`G.edgeIdeal R` are precisely the coordinate variable ideals `MvPolynomial.coordVarIdeal R C`
indexed by minimal vertex covers `C` of `G`. -/
theorem minimalPrimes_edgeIdeal_eq (R : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R]
    {G : SimpleGraph V} {P : Ideal (MvPolynomial V R)} :
    P ∈ (G.edgeIdeal R).minimalPrimes ↔
      ∃ C : Set V, G.IsMinimalVertexCover C ∧ P = MvPolynomial.coordVarIdeal R C := by
  constructor
  · intro hP
    have hP_prime : P.IsPrime := hP.1.1
    have hle : G.edgeIdeal R ≤ P := hP.1.2
    let D : Set V := {v : V | (MvPolynomial.X v : MvPolynomial V R) ∈ P}
    have hD : G.IsVertexCover D := fun u v hadj ↦
      hP_prime.mem_or_mem (hle (mul_X_mem_edgeIdeal_of_adj R hadj))
    obtain ⟨C, hCD, hCmin⟩ := exists_isMinimalVertexCover_subset hD
    have hCP : MvPolynomial.coordVarIdeal R C ≤ P := by
      rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hvC, rfl⟩
      exact hCD hvC
    have hGC : G.edgeIdeal R ≤ MvPolynomial.coordVarIdeal R C := by
      rw [edgeIdeal_eq_iInf_isMinimalVertexCover]
      exact iInf₂_le C hCmin
    have hPC : P ≤ MvPolynomial.coordVarIdeal R C :=
      hP.2 ⟨MvPolynomial.isPrime_coordVarIdeal R C, hGC⟩ hCP
    exact ⟨C, hCmin, le_antisymm hPC hCP⟩
  · rintro ⟨C, hCmin, rfl⟩
    refine ⟨⟨MvPolynomial.isPrime_coordVarIdeal R C, ?_⟩, fun Q ⟨hQ_prime, hGQ⟩ hQC ↦ ?_⟩
    · rw [edgeIdeal_eq_iInf_isMinimalVertexCover]
      exact iInf₂_le C hCmin
    · let D : Set V := {v : V | (MvPolynomial.X v : MvPolynomial V R) ∈ Q}
      have hD : G.IsVertexCover D := fun u v hadj ↦
        hQ_prime.mem_or_mem (hGQ (mul_X_mem_edgeIdeal_of_adj R hadj))
      have hDC : D ⊆ C := fun v hv ↦ (X_mem_coordVarIdeal_iff (R := R)).mp (hQC hv)
      have hCD : C ⊆ D := (isMinimalVertexCover_iff.mp hCmin).2 hD hDC
      rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨v, hvC, rfl⟩
      exact hCD hvC

end PrimaryDecomposition

section SymbolicPowerFormula

variable {V : Type*}

private lemma symbolicPow_coordVarIdeal_eq_pow {R : Type*} [CommRing R] [IsDomain R]
    (S : Set V) [hP : (MvPolynomial.coordVarIdeal R S).IsPrime] (n : ℕ) :
    (MvPolynomial.coordVarIdeal R S).symbolicPow n = (MvPolynomial.coordVarIdeal R S) ^ n := by
  have hmon := MvPolynomial.isMonomialIdeal_coordVarIdeal R S
  have hsupp : ∀ α ∈ MvPolynomial.minimalMonomialExponents (MvPolynomial.coordVarIdeal R S),
      (α.support : Set V) ⊆ S :=
    hmon.minimalMonomialExponents_subset_of_isPrimary hP.isPrimary hP.radical.le
  have hsat := hmon.pow_isSaturatedBy_coordVarIdeal_primeCompl hsupp n
  rw [Ideal.symbolicPow_def]
  exact Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp hsat

/-- Over an integral domain `R` and a finite vertex type `V`, the associated primes of
`G.edgeIdeal R` coincide with its minimal primes. -/
theorem associatedPrimes_edgeIdeal_eq (R : Type*) [CommRing R] [IsDomain R] [Finite V]
    (G : SimpleGraph V) :
    (G.edgeIdeal R).associatedPrimes = (G.edgeIdeal R).minimalPrimes :=
  Ideal.associatedPrimes_eq_minimalPrimes_of_isRadical_of_isMinimalPrimaryDecomposition
    (G.isRadical_edgeIdeal R) (isMinimalPrimaryDecomposition_minimalVertexCoverPrimes R G)

/-- Over an integral domain `R` and a finite vertex type `V`, the associated-prime and minimal-prime
symbolic powers of `G.edgeIdeal R` coincide for every `n : ℕ`. -/
theorem associatedSymbolicPow_edgeIdeal_eq_minimalSymbolicPow (R : Type*) [CommRing R]
    [IsDomain R] [Finite V] (G : SimpleGraph V) (n : ℕ) :
    (G.edgeIdeal R).associatedSymbolicPow n = (G.edgeIdeal R).minimalSymbolicPow n :=
  Ideal.associatedSymbolicPow_eq_minimalSymbolicPow_of_isRadical_of_isMinimalPrimaryDecomposition
    (G.isRadical_edgeIdeal R) (isMinimalPrimaryDecomposition_minimalVertexCoverPrimes R G) n

/-- Over an integral domain `R`, `(G.edgeIdeal R).minimalSymbolicPow n` equals the intersection of
`(MvPolynomial.coordVarIdeal R C) ^ n` over all minimal vertex covers `C` of `G`. -/
theorem minimalSymbolicPow_edgeIdeal_eq_iInf_pow_isMinimalVertexCover (R : Type*) [CommRing R]
    [IsDomain R] (G : SimpleGraph V) (n : ℕ) :
    (G.edgeIdeal R).minimalSymbolicPow n =
      ⨅ (C : Set V) (_ : G.IsMinimalVertexCover C), (MvPolynomial.coordVarIdeal R C) ^ n := by
  rw [Ideal.minimalSymbolicPow_def]
  refine le_antisymm (le_iInf₂ fun C hC ↦ ?_) (le_iInf fun ⟨P, hP⟩ ↦ ?_)
  · have hP : MvPolynomial.coordVarIdeal R C ∈ (G.edgeIdeal R).minimalPrimes :=
      (minimalPrimes_edgeIdeal_eq R).mpr ⟨C, hC, rfl⟩
    have hle := iInf_le (fun q : (G.edgeIdeal R).minimalPrimes ↦ q.1.symbolicPow n)
      ⟨MvPolynomial.coordVarIdeal R C, hP⟩
    have hc_prime : (MvPolynomial.coordVarIdeal R C).IsPrime :=
      MvPolynomial.isPrime_coordVarIdeal R C
    rwa [symbolicPow_coordVarIdeal_eq_pow C n] at hle
  · obtain ⟨C, hC, hpeq⟩ := (minimalPrimes_edgeIdeal_eq R).mp hP
    have hle := iInf₂_le (f := fun (D : Set V) (_ : G.IsMinimalVertexCover D) ↦
      (MvPolynomial.coordVarIdeal R D) ^ n) C hC
    have hp_prime : P.IsPrime := hP.isPrime
    have heq : (MvPolynomial.coordVarIdeal R C) ^ n = P.symbolicPow n := by
      subst hpeq
      exact (symbolicPow_coordVarIdeal_eq_pow C n (hP := hp_prime)).symm
    rwa [heq] at hle

/-- Over an integral domain `R` and a finite vertex type `V`,
`(G.edgeIdeal R).associatedSymbolicPow n` equals the intersection of
`(MvPolynomial.coordVarIdeal R C) ^ n` over all minimal vertex covers `C` of `G`. -/
theorem associatedSymbolicPow_edgeIdeal_eq_iInf_pow_isMinimalVertexCover (R : Type*)
    [CommRing R] [IsDomain R] [Finite V] (G : SimpleGraph V) (n : ℕ) :
    (G.edgeIdeal R).associatedSymbolicPow n =
      ⨅ (C : Set V) (_ : G.IsMinimalVertexCover C), (MvPolynomial.coordVarIdeal R C) ^ n :=
  (associatedSymbolicPow_edgeIdeal_eq_minimalSymbolicPow R G n).trans
    (minimalSymbolicPow_edgeIdeal_eq_iInf_pow_isMinimalVertexCover R G n)

/-- Over an integral domain `R` and a finite vertex type `V`, a monic monomial `monomial α 1` lies
in `(G.edgeIdeal R).associatedSymbolicPow s` if and only if `s ≤ ∑ v ∈ C, α v` for every minimal
vertex cover `C : Finset V` of `G`. -/
theorem monomial_one_mem_associatedSymbolicPow_edgeIdeal_iff {R : Type*} [CommRing R] [IsDomain R]
    [Finite V] {G : SimpleGraph V} {α : V →₀ ℕ} {s : ℕ} :
    MvPolynomial.monomial α (1 : R) ∈ (G.edgeIdeal R).associatedSymbolicPow s ↔
      ∀ C : Finset V, G.IsMinimalVertexCover (C : Set V) → s ≤ ∑ v ∈ C, α v := by
  rw [associatedSymbolicPow_edgeIdeal_eq_iInf_pow_isMinimalVertexCover, Ideal.mem_iInf]
  refine ⟨fun h C hC ↦ ?_, fun h C ↦ ?_⟩
  · exact (MvPolynomial.monomial_one_mem_coordVarIdeal_pow_iff (R := R)).mp
      (Ideal.mem_iInf.mp (h (C : Set V)) hC)
  · rw [Ideal.mem_iInf]
    intro hC
    have hCfin := Set.toFinite C
    have hmem : MvPolynomial.monomial α (1 : R) ∈
        (MvPolynomial.coordVarIdeal R (hCfin.toFinset : Set V)) ^ s :=
      (MvPolynomial.monomial_one_mem_coordVarIdeal_pow_iff (R := R)).mpr
        (h hCfin.toFinset (by simpa only [hCfin.coe_toFinset] using hC))
    simpa only [hCfin.coe_toFinset] using hmem

private lemma isMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] (G : SimpleGraph V) :
    MvPolynomial.IsMonomialIdeal (G.edgeIdeal R) :=
  G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet R ▸
    MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal R G.indepLowerSet

/-- Over an integral domain `R` and a finite vertex type `V`, every associated-prime symbolic power
`(G.edgeIdeal R).associatedSymbolicPow s` is a monomial ideal. -/
theorem isMonomialIdeal_associatedSymbolicPow_edgeIdeal (R : Type*) [CommRing R] [IsDomain R]
    [Finite V] (G : SimpleGraph V) (s : ℕ) :
    MvPolynomial.IsMonomialIdeal ((G.edgeIdeal R).associatedSymbolicPow s) :=
  (isMonomialIdeal_edgeIdeal R G).isMonomialIdeal_associatedSymbolicPow s

end SymbolicPowerFormula

/-! ### 2. Simis–Vasconcelos–Villarreal Theorem -/

section SimisVasconcelosVillarreal

private lemma prod_mem_pow_of_mem {R : Type*} [CommSemiring R] {I : Ideal R} {ι : Type*}
    {s : Finset ι} {f : ι → R} (hf : ∀ i ∈ s, f i ∈ I) :
    ∏ i ∈ s, f i ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, Ideal.one_eq_top,
      Submodule.mem_top]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma IsBipartiteWith.isVertexCover_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) : G.IsVertexCover A := fun _ _ hadj ↦ by
  rcases hAB.mem_of_adj hadj with ⟨hu, _⟩ | ⟨_, hv⟩
  · exact Or.inl hu
  · exact Or.inr hv

private lemma finset_card_filter_sigma {α : Type*} [Fintype α] (m : α → ℕ)
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun x : (a : α) × Fin (m a) ↦ P x.1)).card =
      ∑ a ∈ Finset.univ.filter P, m a := by
  classical
  have hbij :
      (Finset.univ.filter (fun x : (a : α) × Fin (m a) ↦ P x.1)).card =
        ((Finset.univ.filter P).sigma (fun a ↦ (Finset.univ : Finset (Fin (m a))))).card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x.1, x.2⟩) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _⟩
    · intro x₁ _ x₂ _ h
      exact h
    · intro ⟨a, i⟩ hmem
      rw [Finset.mem_sigma, Finset.mem_filter] at hmem
      exact ⟨⟨a, i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1.2⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  refine Finset.sum_congr rfl fun a _ ↦ Fintype.card_fin (m a)

private lemma sum_le_of_isMinimalVertexCover_subset {V : Type*} {G : SimpleGraph V}
    {C : Set V} [DecidablePred (· ∈ C)] (hC : G.IsVertexCover C) (α : V →₀ ℕ) [Finite V] {s : ℕ}
    (hα : ∀ C' : Finset V, G.IsMinimalVertexCover (C' : Set V) → s ≤ ∑ v ∈ C', α v) :
    s ≤ ∑ v ∈ α.support.filter (· ∈ C), α v := by
  classical
  obtain ⟨D, hDC, hDmin⟩ := exists_isMinimalVertexCover_subset hC
  have hDfin := Set.toFinite D
  have hle : s ≤ ∑ v ∈ hDfin.toFinset, α v :=
    hα hDfin.toFinset (by simpa only [hDfin.coe_toFinset] using hDmin)
  refine hle.trans ?_
  rw [← Finset.sum_filter_ne_zero]
  refine Finset.sum_le_sum_of_subset fun v hv ↦ ?_
  rw [Finset.mem_filter] at hv ⊢
  refine ⟨Finsupp.mem_support_iff.mpr hv.2, ?_⟩
  exact hDC (hDfin.mem_toFinset.mp hv.1)

private lemma sum_filter_eq_sum_coe_filter {α : Type*} (s t : Finset α) (ht : t ⊆ s)
    (f : α → ℕ) [DecidablePred (· ∈ t)] :
    ∑ v ∈ t, f v = ∑ a ∈ Finset.univ.filter (fun a : s ↦ a.1 ∈ t), f a.1 := by
  classical
  rw [Finset.sum_filter, Finset.sum_coe_sort s (fun v ↦ if v ∈ t then f v else 0),
    ← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun v ↦ ?_) fun _ _ ↦ rfl
  rw [Finset.mem_filter]
  exact ⟨fun hv ↦ ⟨ht hv, hv⟩, fun ⟨_, hv⟩ ↦ hv⟩

private lemma hall_condition_blowup {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Set V} [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)]
    (hAB : G.IsBipartiteWith A B) (α : V →₀ ℕ) {s : ℕ}
    (hα_cov : ∀ C : Finset V, G.IsMinimalVertexCover (C : Set V) → s ≤ ∑ v ∈ C, α v) :
    let A_fin : Finset V := α.support.filter (· ∈ A)
    let B_fin : Finset V := α.support.filter (· ∈ B)
    let A_blow := (a : A_fin) × Fin (α a.1)
    let B_blow := (b : B_fin) × Fin (α b.1)
    let f : A_blow → Finset (B_blow ⊕ Fin (Fintype.card A_blow - s)) := fun x ↦
      (Finset.univ.filter (fun y : B_blow ↦ G.Adj x.1.1 y.1.1)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin (Fintype.card A_blow - s))).map ⟨Sum.inr, Sum.inr_injective⟩
    ∀ S : Finset A_blow, S.card ≤ (S.biUnion f).card := by
  classical
  intro A_fin B_fin A_blow B_blow f S
  by_cases hSne : S.Nonempty
  · -- Step 1: Identify `S.biUnion f` as the disjoint union of blowup neighbors and dummy elements.
    let N_S : Finset B_blow :=
      Finset.univ.filter (fun y : B_blow ↦ ∃ x ∈ S, G.Adj x.1.1 y.1.1)
    have hbi : S.biUnion f =
        N_S.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          (Finset.univ : Finset (Fin (Fintype.card A_blow - s))).map
            ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext z
      rcases z with y | k
      · constructor
        · intro hz
          rw [Finset.mem_biUnion] at hz
          obtain ⟨x, hxS, hfx⟩ := hz
          dsimp only [f] at hfx
          rcases Finset.mem_union.mp hfx with hm₁ | hm₂
          · obtain ⟨y', hy', hy_eq⟩ := Finset.mem_map.mp hm₁
            have hyeq : y' = y := Sum.inl.inj hy_eq
            rw [Finset.mem_union]
            exact Or.inl (Finset.mem_map.mpr
              ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxS, (Finset.mem_filter.mp hy').2⟩,
                congrArg Sum.inl hyeq⟩)
          · obtain ⟨k', _, hk_eq⟩ := Finset.mem_map.mp hm₂
            exact absurd hk_eq Sum.inr_ne_inl
        · intro hz
          rcases Finset.mem_union.mp hz with hm₁ | hm₂
          · obtain ⟨y', hy', hy_eq⟩ := Finset.mem_map.mp hm₁
            obtain ⟨_, x, hxS, hadj⟩ := Finset.mem_filter.mp hy'
            refine Finset.mem_biUnion.mpr ⟨x, hxS, ?_⟩
            dsimp only [f]
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_map.mpr
              ⟨y', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hy_eq⟩))
          · obtain ⟨k', _, hk_eq⟩ := Finset.mem_map.mp hm₂
            exact absurd hk_eq Sum.inr_ne_inl
      · constructor
        · intro _
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩))
        · intro _
          obtain ⟨x₀, hx₀⟩ := hSne
          refine Finset.mem_biUnion.mpr ⟨x₀, hx₀, ?_⟩
          dsimp only [f]
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩))
    have hdisj_lr : Disjoint (N_S.map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ : Finset (Fin (Fintype.card A_blow - s))).map
          ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro z hz₁ hz₂
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hz₁
      obtain ⟨k, _, hlk⟩ := Finset.mem_map.mp hz₂
      exact Sum.inl_ne_inr hlk.symm
    rw [hbi, Finset.card_union_of_disjoint hdisj_lr, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    -- Step 2: Build the vertex cover `C_S = (A \ S_A) ∪ S_B` and lower-bound its `α`-weight by `s`.
    let S_A : Set V :=
      {a : V | ∃ ha : a ∈ A_fin, ∃ i : Fin (α a), (⟨⟨a, ha⟩, i⟩ : A_blow) ∈ S}
    let S_B : Set V := {b ∈ B | ∃ a ∈ S_A, G.Adj a b}
    let C_S : Set V := (A \ S_A) ∪ S_B
    have hC_S : G.IsVertexCover C_S := by
      intro u v hadj
      rcases hAB.mem_of_adj hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · by_cases huSA : u ∈ S_A
        · exact Or.inr (Or.inr ⟨hvB, u, huSA, hadj⟩)
        · exact Or.inl (Or.inl ⟨huA, huSA⟩)
      · by_cases hvSA : v ∈ S_A
        · exact Or.inl (Or.inr ⟨huB, v, hvSA, hadj.symm⟩)
        · exact Or.inr (Or.inl ⟨hvA, hvSA⟩)
    have hs_CS : s ≤ ∑ v ∈ α.support.filter (· ∈ C_S), α v :=
      sum_le_of_isMinimalVertexCover_subset hC_S α hα_cov
    -- Step 3: Split the `α`-weight over `C_S` into uncovered `A`- and neighbor `B`-vertices.
    let A_rem : Finset V := A_fin.filter (· ∉ S_A)
    let B_nbr : Finset V := B_fin.filter (· ∈ S_B)
    have hfilt_sub : α.support.filter (· ∈ C_S) ⊆ A_rem ∪ B_nbr := by
      intro v hv
      rw [Finset.mem_filter] at hv
      rw [Finset.mem_union]
      rcases hv.2 with ⟨hvA, hvSA⟩ | hvSB
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv.1, hvA⟩, hvSA⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hv.1, hvSB.1⟩, hvSB⟩)
    have hdisj_AB : Disjoint A_rem B_nbr := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      have hvA' : v ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hvA).1).2
      have hvB' : v ∈ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hvB).1).2
      exact Set.disjoint_left.mp hAB.disjoint hvA' hvB'
    have hsum_CS_le : ∑ v ∈ α.support.filter (· ∈ C_S), α v ≤
        ∑ v ∈ A_rem, α v + ∑ v ∈ B_nbr, α v := by
      calc
        ∑ v ∈ α.support.filter (· ∈ C_S), α v ≤ ∑ v ∈ A_rem ∪ B_nbr, α v :=
          Finset.sum_le_sum_of_subset hfilt_sub
        _ = ∑ v ∈ A_rem, α v + ∑ v ∈ B_nbr, α v := Finset.sum_union hdisj_AB
    -- Step 4: Bound each summand by blowup cardinalities and conclude Hall's inequality.
    have hA_rem_le : ∑ v ∈ A_rem, α v ≤ (Finset.univ \ S).card := by
      rw [sum_filter_eq_sum_coe_filter A_fin A_rem (Finset.filter_subset _ _) α,
        ← finset_card_filter_sigma (fun a : A_fin ↦ α a.1) (fun a ↦ a.1 ∈ A_rem)]
      refine Finset.card_le_card fun x hx ↦ ?_
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ x, fun hxS ↦ ?_⟩
      have hnotSA : x.1.1 ∉ S_A := (Finset.mem_filter.mp hx.2).2
      exact hnotSA ⟨x.1.2, x.2, hxS⟩
    have hB_nbr_le : ∑ v ∈ B_nbr, α v ≤ N_S.card := by
      rw [sum_filter_eq_sum_coe_filter B_fin B_nbr (Finset.filter_subset _ _) α,
        ← finset_card_filter_sigma (fun b : B_fin ↦ α b.1) (fun b ↦ b.1 ∈ B_nbr)]
      refine Finset.card_le_card fun y hy ↦ ?_
      rw [Finset.mem_filter] at hy
      obtain ⟨_, a, ⟨ha, i, hxS⟩, hadj⟩ := (Finset.mem_filter.mp hy.2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨⟨⟨a, ha⟩, i⟩, hxS, hadj⟩⟩
    have hpart : (Finset.univ \ S).card + S.card = Fintype.card A_blow := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)]
      exact Finset.card_univ
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
    exact Nat.zero_le _

private lemma sum_single_one_apply {V ι : Type*} [DecidableEq V] (s : Finset ι)
    (g : ι → V) (v : V) :
    (∑ x ∈ s, (Finsupp.single (g x) 1 : V →₀ ℕ) v) = (s.filter (fun x ↦ g x = v)).card := by
  simp_rw [Finsupp.single_apply, Finset.sum_boole, Nat.cast_id]

private lemma card_filter_sigma_proj_le {V ι : Type*} [DecidableEq V] {S : Set V}
    [DecidablePred (· ∈ S)] (α : V →₀ ℕ) (t : Finset ι)
    (g : ι → (a : α.support.filter (· ∈ S)) × Fin (α a.1)) (hg : Function.Injective g) (v : V) :
    (t.filter (fun x ↦ (g x).1.1 = v)).card ≤ if v ∈ S then α v else 0 := by
  classical
  split_ifs with hvS
  · have hle_range : (t.filter (fun x ↦ (g x).1.1 = v)).card ≤ (Finset.range (α v)).card := by
      refine Finset.card_le_card_of_injOn (fun x ↦ ((g x).2 : ℕ)) ?_ ?_
      · intro x hx
        have hx_eq : (g x).1.1 = v := (Finset.mem_filter.mp hx).2
        rw [Finset.mem_coe, Finset.mem_range, ← hx_eq]
        exact (g x).2.isLt
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : (g x₁).1.1 = v := (Finset.mem_filter.mp hx₁).2
        have h2 : (g x₂).1.1 = v := (Finset.mem_filter.mp hx₂).2
        have hf1 : (g x₁).1 = (g x₂).1 := Subtype.ext (h1.trans h2.symm)
        refine hg (Sigma.ext hf1 ?_)
        exact (Fin.heq_ext_iff (by rw [h1, h2])).mpr heq
    simpa only [Finset.card_range] using hle_range
  · rw [Finset.card_eq_zero.mpr]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [Finset.mem_filter] at hx
    exact hvS (hx.2 ▸ (Finset.mem_filter.mp (g x).1.2).2)

/-- **Simis–Vasconcelos–Villarreal theorem.** Over an integral domain `R` and a finite vertex type
`V`, if `G : SimpleGraph V` is bipartite, then every associated-prime symbolic power of
`G.edgeIdeal R` equals its ordinary power:
`(G.edgeIdeal R).associatedSymbolicPow s = G.edgeIdeal R ^ s` for all `s : ℕ`. -/
theorem IsBipartite.associatedSymbolicPow_edgeIdeal_eq_pow {V R : Type*} [Finite V]
    [CommRing R] [IsDomain R] {G : SimpleGraph V} (hG : G.IsBipartite) (s : ℕ) :
    (G.edgeIdeal R).associatedSymbolicPow s = G.edgeIdeal R ^ s := by
  classical
  rcases eq_or_ne s 0 with rfl | _
  · rw [Ideal.associatedSymbolicPow_zero, pow_zero, Ideal.one_eq_top]
  -- Step 1: Reduce to monic monomials and build the vertex-multiplicity blowup.
  refine le_antisymm ?_ (Ideal.pow_le_associatedSymbolicPow (G.edgeIdeal R) s)
  have hL : MvPolynomial.IsMonomialIdeal ((G.edgeIdeal R).associatedSymbolicPow s) :=
    isMonomialIdeal_associatedSymbolicPow_edgeIdeal R G s
  rw [← hL.monomialUpperSet_subset_iff]
  intro α hα
  rw [MvPolynomial.coe_monomialUpperSet, Set.mem_ofPred_eq] at hα ⊢
  have hα_cov : ∀ C : Finset V, G.IsMinimalVertexCover (C : Set V) → s ≤ ∑ v ∈ C, α v :=
    monomial_one_mem_associatedSymbolicPow_edgeIdeal_iff.mp hα
  obtain ⟨A, B, hAB⟩ := hG.exists_isBipartiteWith
  let A_fin : Finset V := α.support.filter (· ∈ A)
  let B_fin : Finset V := α.support.filter (· ∈ B)
  let A_blow := (a : A_fin) × Fin (α a.1)
  let B_blow := (b : B_fin) × Fin (α b.1)
  -- Step 2: Verify `s ≤ |A_blow|` and apply Hall's marriage theorem with dummy vertices.
  have hs_le_card : s ≤ Fintype.card A_blow := by
    have hsum : s ≤ ∑ v ∈ A_fin, α v :=
      sum_le_of_isMinimalVertexCover_subset hAB.isVertexCover_left α hα_cov
    refine hsum.trans_eq ?_
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    exact (Finset.sum_coe_sort A_fin (fun v ↦ α v)).symm
  let f : A_blow → Finset (B_blow ⊕ Fin (Fintype.card A_blow - s)) := fun x ↦
    (Finset.univ.filter (fun y : B_blow ↦ G.Adj x.1.1 y.1.1)).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ : Finset (Fin (Fintype.card A_blow - s))).map ⟨Sum.inr, Sum.inr_injective⟩
  have hhall : ∀ S : Finset A_blow, S.card ≤ (S.biUnion f).card :=
    hall_condition_blowup hAB α hα_cov
  obtain ⟨φ, hφ_inj, hφ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective f).mp hhall
  -- Step 3: Extract the matched subset `M ⊆ A_blow` of size at least `s`.
  let M : Finset A_blow := Finset.univ.filter (fun x : A_blow ↦ (φ x).isLeft)
  have hs_le_M : s ≤ M.card := by
    have hright : ∀ x ∈ Finset.univ \ M, (φ x).isRight := fun x hx ↦ by
      have hx' := Finset.mem_sdiff.mp hx
      rw [Finset.mem_filter, not_and] at hx'
      exact Sum.not_isLeft.mp (hx'.2 (Finset.mem_univ _))
    let ψ : (Finset.univ \ M : Finset A_blow) → Fin (Fintype.card A_blow - s) := fun x ↦
      (φ x.1).getRight (hright x.1 x.2)
    have hψ_inj : Function.Injective ψ := fun x₁ x₂ h ↦ Subtype.ext <| hφ_inj <| by
      rw [← Sum.inr_getRight (φ x₁.1) (hright x₁.1 x₁.2),
        ← Sum.inr_getRight (φ x₂.1) (hright x₂.1 x₂.2)]
      exact congrArg Sum.inr h
    have hcard_le : (Finset.univ \ M).card ≤ Fintype.card A_blow - s := by
      have hfc := Fintype.card_le_of_injective ψ hψ_inj
      simpa only [Fintype.card_coe, Fintype.card_fin] using hfc
    have hpart : (Finset.univ \ M).card + M.card = Fintype.card A_blow := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)]
      exact Finset.card_univ
    omega
  let y (x : M) : B_blow := (φ x.1).getLeft (Finset.mem_filter.mp x.2).2
  have hy_inj : Function.Injective y := fun x₁ x₂ h ↦ Subtype.ext <| hφ_inj <| by
    have h1 := (Finset.mem_filter.mp x₁.2).2
    have h2 := (Finset.mem_filter.mp x₂.2).2
    rw [← Sum.inl_getLeft (φ x₁.1) h1, ← Sum.inl_getLeft (φ x₂.1) h2]
    exact congrArg Sum.inl h
  have hy_adj (x : M) : G.Adj x.1.1.1 (y x).1.1 := by
    have hmem := hφ_mem x.1
    have hleft : φ x.1 = Sum.inl (y x) :=
      (Sum.inl_getLeft (φ x.1) (Finset.mem_filter.mp x.2).2).symm
    rw [hleft] at hmem
    rcases Finset.mem_union.mp hmem with hm₁ | hm₂
    · obtain ⟨z, hz, hzeq⟩ := Finset.mem_map.mp hm₁
      have hz' := (Finset.mem_filter.mp hz).2
      have hzy : z = y x := Sum.inl.inj hzeq
      exact hzy ▸ hz'
    · obtain ⟨k, _, hkeq⟩ := Finset.mem_map.mp hm₂
      exact absurd hkeq Sum.inr_ne_inl
  -- Step 4: Form the matched edge-product exponent `β` and verify `β ≤ α`.
  let β : V →₀ ℕ :=
    ∑ x ∈ M.attach, (Finsupp.single x.1.1.1 1 + Finsupp.single (y x).1.1 1)
  have hβ_le : β ≤ α := by
    intro v
    dsimp only [β]
    rw [Finset.sum_apply']
    simp_rw [Finsupp.add_apply]
    rw [Finset.sum_add_distrib, sum_single_one_apply M.attach (fun x ↦ x.1.1.1) v,
      sum_single_one_apply M.attach (fun x ↦ (y x).1.1) v]
    have hA_bound := card_filter_sigma_proj_le α M.attach (fun x : M ↦ x.1) Subtype.coe_injective v
    have hB_bound := card_filter_sigma_proj_le α M.attach y hy_inj v
    by_cases hvA : v ∈ A
    · have hvB : v ∉ B := Set.disjoint_left.mp hAB.disjoint hvA
      simp only [hvA, hvB, ite_true, ite_false] at hA_bound hB_bound
      omega
    · simp only [hvA, ite_false] at hA_bound
      by_cases hvB : v ∈ B
      · simp only [hvB, ite_true] at hB_bound
        omega
      · simp only [hvB, ite_false] at hB_bound
        omega
  -- Step 5: Show `monomial β 1 ∈ G.edgeIdeal R ^ s` and conclude for `α` by divisibility.
  have hβ_mem : MvPolynomial.monomial β (1 : R) ∈ G.edgeIdeal R ^ s := by
    have hprod_mon (t : Finset M) (g : M → V →₀ ℕ) :
        MvPolynomial.monomial (∑ x ∈ t, g x) (1 : R) =
          ∏ x ∈ t, MvPolynomial.monomial (g x) (1 : R) := by
      induction t using Finset.induction_on with
      | empty => simp [MvPolynomial.monomial_zero']
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih,
          MvPolynomial.monomial_mul_monomial, mul_one]
    have hprod_eq : MvPolynomial.monomial β (1 : R) =
        ∏ x ∈ M.attach,
          (MvPolynomial.X x.1.1.1 * MvPolynomial.X (y x).1.1 : MvPolynomial V R) := by
      rw [show β = ∑ x ∈ M.attach, (Finsupp.single x.1.1.1 1 + Finsupp.single (y x).1.1 1)
        from rfl, hprod_mon]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    have hmem_pow : MvPolynomial.monomial β (1 : R) ∈ G.edgeIdeal R ^ M.card := by
      rw [hprod_eq, ← Finset.card_attach (s := M)]
      exact prod_mem_pow_of_mem fun x _ ↦ mul_X_mem_edgeIdeal_of_adj R (hy_adj x)
    exact Ideal.pow_le_pow_right hs_le_M hmem_pow
  exact MvPolynomial.monomial_one_mem_of_le hβ_le hβ_mem

/-- Over an integral domain `R` and a finite vertex type `V`, if `G : SimpleGraph V` is bipartite,
then `(G.edgeIdeal R).minimalSymbolicPow s = G.edgeIdeal R ^ s` for every `s : ℕ`. -/
theorem IsBipartite.minimalSymbolicPow_edgeIdeal_eq_pow {V R : Type*} [Finite V]
    [CommRing R] [IsDomain R] {G : SimpleGraph V} (hG : G.IsBipartite) (s : ℕ) :
    (G.edgeIdeal R).minimalSymbolicPow s = G.edgeIdeal R ^ s := by
  rw [← associatedSymbolicPow_edgeIdeal_eq_minimalSymbolicPow]
  exact hG.associatedSymbolicPow_edgeIdeal_eq_pow s

end SimisVasconcelosVillarreal

/-! ### 3. Bipartite and odd-cycle examples -/

section Witnesses

private lemma X_prod_fin_three_eq_monomial {R : Type*} [CommSemiring R] :
    (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) R) *
        MvPolynomial.X 1 * MvPolynomial.X 2 =
      MvPolynomial.monomial
        (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 1 + Finsupp.single 2 1) (1 : R) := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, one_mul]

/-- Every associated-prime symbolic power of the edge ideal of a finite complete bipartite graph
`completeBipartiteGraph V₁ V₂` over an integral domain coincides with its ordinary power. -/
theorem associatedSymbolicPow_edgeIdeal_completeBipartiteGraph {V₁ V₂ R : Type*}
    [Finite V₁] [Finite V₂] [CommRing R] [IsDomain R] (s : ℕ) :
    ((completeBipartiteGraph V₁ V₂).edgeIdeal R).associatedSymbolicPow s =
      (completeBipartiteGraph V₁ V₂).edgeIdeal R ^ s :=
  (IsBipartite.completeBipartiteGraph V₁ V₂).associatedSymbolicPow_edgeIdeal_eq_pow s

/-- Every associated-prime symbolic power of the edge ideal of an even cycle graph `cycleGraph n`
over an integral domain coincides with its ordinary power. -/
theorem associatedSymbolicPow_edgeIdeal_cycleGraph_even {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} (hn : Even n) (s : ℕ) :
    ((cycleGraph n).edgeIdeal R).associatedSymbolicPow s = (cycleGraph n).edgeIdeal R ^ s :=
  (IsBipartite.cycleGraph_of_even hn).associatedSymbolicPow_edgeIdeal_eq_pow s

/-- Concrete bipartite witness over `ℚ`: on the `4`-cycle `cycleGraph 4`, every associated-prime
symbolic power equals the ordinary power. -/
theorem associatedSymbolicPow_edgeIdeal_cycleGraph_four (s : ℕ) :
    ((cycleGraph 4).edgeIdeal ℚ).associatedSymbolicPow s = (cycleGraph 4).edgeIdeal ℚ ^ s :=
  associatedSymbolicPow_edgeIdeal_cycleGraph_even (by decide) s

/-- On the triangle `K₃ = (⊤ : SimpleGraph (Fin 3))` over `ℚ`, the cubic squarefree monomial
`X 0 * X 1 * X 2` belongs to `((⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ).associatedSymbolicPow 2`. -/
theorem X_prod_mem_associatedSymbolicPow_two_top_fin_three :
    (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) *
        MvPolynomial.X 1 * MvPolynomial.X 2 ∈
      ((⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ).associatedSymbolicPow 2 := by
  rw [X_prod_fin_three_eq_monomial, monomial_one_mem_associatedSymbolicPow_edgeIdeal_iff]
  intro C hC
  let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  change 2 ≤ ∑ v ∈ C, α v
  have hcov : (⊤ : SimpleGraph (Fin 3)).IsVertexCover (C : Set (Fin 3)) := hC.isVertexCover
  have hcard : 2 ≤ C.card := by
    by_contra hlt
    have hle1 : C.card ≤ 1 := by omega
    have hsdiff : 2 ≤ (Finset.univ \ C).card := by
      have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ C).card)
    rw [Finset.mem_sdiff] at hu hv
    rcases hcov ((top_adj u v).mpr huv) with huC | hvC
    · exact hu.2 huC
    · exact hv.2 hvC
  have hsum_eq : ∑ v ∈ C, α v = C.card := by
    have hα_one : ∀ v : Fin 3, α v = 1 := by
      intro v
      fin_cases v <;> simp [α]
    simp_rw [hα_one, Finset.sum_const, smul_eq_mul, mul_one]
  omega

/-- On `K₃ = (⊤ : SimpleGraph (Fin 3))` over `ℚ`, `X 0 * X 1 * X 2` does not belong to the
ordinary square `(⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ ^ 2`. -/
theorem X_prod_notMem_edgeIdeal_sq_top_fin_three :
    (MvPolynomial.X (0 : Fin 3) : MvPolynomial (Fin 3) ℚ) *
        MvPolynomial.X 1 * MvPolynomial.X 2 ∉
      (⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ ^ 2 := by
  intro hmem
  have hle : (⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ ≤ MvPolynomial.idealOfVars (Fin 3) ℚ ^ 2 := by
    rw [edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, _, rfl⟩
    rw [sq]
    exact Ideal.mul_mem_mul (Ideal.subset_span ⟨u, rfl⟩) (Ideal.subset_span ⟨v, rfl⟩)
  have hpow4 : (⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ ^ 2 ≤
      MvPolynomial.idealOfVars (Fin 3) ℚ ^ 4 := by
    calc
      (⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ ^ 2 ≤
          (MvPolynomial.idealOfVars (Fin 3) ℚ ^ 2) ^ 2 := Ideal.pow_right_mono hle 2
      _ = MvPolynomial.idealOfVars (Fin 3) ℚ ^ 4 := by rw [← pow_mul]
  let α : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  have hmem4 : MvPolynomial.monomial α (1 : ℚ) ∈ MvPolynomial.idealOfVars (Fin 3) ℚ ^ 4 :=
    X_prod_fin_three_eq_monomial (R := ℚ) ▸ hpow4 hmem
  rw [MvPolynomial.monomial_mem_pow_idealOfVars_iff 4 α one_ne_zero] at hmem4
  have hdeg : α.degree = 3 := by
    simp [α, map_add, Finsupp.degree_single]
  omega

/-- Strict separation sharpness witness on the odd cycle `K₃ = (⊤ : SimpleGraph (Fin 3))` over
`ℚ`: `(⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ ^ 2 <
((⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ).associatedSymbolicPow 2`. -/
theorem edgeIdeal_sq_lt_associatedSymbolicPow_two_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ ^ 2 <
      ((⊤ : SimpleGraph (Fin 3)).edgeIdeal ℚ).associatedSymbolicPow 2 :=
  lt_of_le_not_ge (Ideal.pow_le_associatedSymbolicPow _ 2) fun hle ↦
    X_prod_notMem_edgeIdeal_sq_top_fin_three
      (hle X_prod_mem_associatedSymbolicPow_two_top_fin_three)

/-- Strict separation sharpness witness on `cycleGraph 3` over `ℚ`:
`(cycleGraph 3).edgeIdeal ℚ ^ 2 < ((cycleGraph 3).edgeIdeal ℚ).associatedSymbolicPow 2`. -/
theorem edgeIdeal_sq_lt_associatedSymbolicPow_two_cycleGraph_three :
    (cycleGraph 3).edgeIdeal ℚ ^ 2 < ((cycleGraph 3).edgeIdeal ℚ).associatedSymbolicPow 2 := by
  rw [cycleGraph_three_eq_top]
  exact edgeIdeal_sq_lt_associatedSymbolicPow_two_top_fin_three

end Witnesses

end SimpleGraph

end
