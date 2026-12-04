module

public import PaperLib.Combinatorics.SimpleGraph.WellCovered
public import PaperLib.RingTheory.StanleyReisner.EdgeRingDepth
public import TauCeti.RingTheory.CohenMacaulay.Ring

import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.Basic
import PaperLib.AlgebraicGeometry.Scheme.StanleyReisner.IrreducibleComponent.KrullDimension
import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.RingTheory.CohenMacaulay.Equidimensional
import PaperLib.RingTheory.CohenMacaulay.PerfectModule
import PaperLib.RingTheory.CohenMacaulay.Permanence.Constructions
import PaperLib.RingTheory.CohenMacaulay.Unmixed.Macaulay
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Cohen–Macaulay Graph Edge Rings and Complete Bipartite Characterization

Over a field `k`, this module defines Cohen–Macaulay graphs `SimpleGraph.IsCohenMacaulayGraph` via
Cohen–Macaulayness of the edge ring `G.EdgeRing k = MvPolynomial V k ⧸ G.edgeIdeal k`, proves
connectedness of `PrimeSpectrum (G.EdgeRing k)` over arbitrary vertex types, establishes the
fundamental equivalence `G.IsCohenMacaulayGraph k ↔ G.edgeRingDepth k = G.edgeRingDim k` for
finite graphs, deduces well-coveredness, the Ravindra–Gitler–Valencia bound, closures under `⊥`,
`⊤`, and disjoint sums `⊕g`, and classifies all Cohen–Macaulay complete bipartite graphs.

1. **Definition and bridges**: `G.IsCohenMacaulayGraph k` is defined as
   `TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k)`, with isomorphism invariance, identification with
   `MvPolynomial.StanleyReisnerRing k G.indepComplex.faceIdeal`, and complement duality with
   `G.cliqueComplex`.
2. **Connected spectrum and homological depth-equals-dimension criterion**: Every idempotent in
   `G.EdgeRing k` is `0` or `1`, so `PrimeSpectrum (G.EdgeRing k)` is connected for every vertex
   type `V`. For finite `V`, equidimensionality of connected Cohen–Macaulay finite-type
   `k`-algebras and grade–height equality yield `G.IsCohenMacaulayGraph k ↔ G.edgeRingDepth k =
   G.edgeRingDim k`; conversely, `edgeRingDepth = edgeRingDim` forces every minimal prime of
   `G.edgeIdeal k` to have the same height `G.edgeRingProjDim k`, proving perfection of
   `G.edgeIdeal k`. Consequently every Cohen–Macaulay graph is well-covered, `⊥`, `⊤`, and
   disjoint sums of Cohen–Macaulay graphs are Cohen–Macaulay.
3. **Complete bipartite characterization and concrete witnesses**: For finite nonempty `V₁` and
   `V₂`, Mayer–Vietoris depth gives `(completeBipartiteGraph V₁ V₂).edgeRingDepth k = 1`, while
   `edgeRingDim = max (Nat.card V₁) (Nat.card V₂)`. Hence `completeBipartiteGraph V₁ V₂` is
   Cohen–Macaulay if and only if `IsEmpty V₁ ∨ IsEmpty V₂ ∨ (Nat.card V₁ = 1 ∧ Nat.card V₂ = 1)`.
   Over `ℚ`, `⊤ : SimpleGraph (Fin 2)` is Cohen–Macaulay while `completeBipartiteGraph (Fin 2)
   (Fin 2)` is well-covered yet not Cohen–Macaulay.

## Main declarations

- `SimpleGraph.IsCohenMacaulayGraph`, `SimpleGraph.isCohenMacaulayGraph_def`,
  `SimpleGraph.isCohenMacaulayGraph_iff`,
  `SimpleGraph.isCohenMacaulayGraph_iff_stanleyReisnerRing`,
  `SimpleGraph.Iso.isCohenMacaulayGraph_iff`,
  `SimpleGraph.isCohenMacaulayGraph_compl_cliqueComplex_iff`,
  `SimpleGraph.isCohenMacaulayGraph_iff_stanleyReisnerRing_compl_cliqueComplex`.
- `SimpleGraph.connectedSpace_primeSpectrum_edgeRing`,
  `SimpleGraph.isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim`,
  `SimpleGraph.isWellCovered_of_isCohenMacaulayGraph`,
  `SimpleGraph.two_mul_indepNum_le_natCard_of_isCohenMacaulayGraph`,
  `SimpleGraph.isCohenMacaulayGraph_bot`, `SimpleGraph.isCohenMacaulayGraph_top`,
  `SimpleGraph.isCohenMacaulayGraph_sum`.
- `SimpleGraph.edgeRingDepth_completeBipartiteGraph`,
  `SimpleGraph.edgeRingDim_completeBipartiteGraph`,
  `SimpleGraph.isCohenMacaulayGraph_completeBipartiteGraph_iff`,
  `SimpleGraph.isCohenMacaulayGraph_completeBipartiteGraph_iff_of_nonempty`,
  `SimpleGraph.isWellCovered_completeBipartiteGraph_iff`,
  `SimpleGraph.isCohenMacaulayGraph_top_fin_two_rat`,
  `SimpleGraph.not_isCohenMacaulayGraph_completeBipartiteGraph_fin_two_rat`,
  `SimpleGraph.isWellCovered_and_not_isCohenMacaulayGraph_completeBipartiteGraph_fin_two_rat`.
-/

public section

namespace SimpleGraph

open CategoryTheory

/-! ### 1. Definition and Basic Bridges -/

section BasicBridges

universe u v w
variable {V : Type u}

/-- A simple graph `G` is **Cohen–Macaulay over a field `k`** if its edge ring `G.EdgeRing k`
is a Cohen–Macaulay ring (`TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k)`). -/
def IsCohenMacaulayGraph (k : Type v) [Field k] (G : SimpleGraph V) : Prop :=
  TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k)

/-- Definitional formula for `SimpleGraph.IsCohenMacaulayGraph`. -/
theorem isCohenMacaulayGraph_def (k : Type v) [Field k] (G : SimpleGraph V) :
    G.IsCohenMacaulayGraph k = TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) := (rfl)

/-- Characterization of `SimpleGraph.IsCohenMacaulayGraph` in terms of
`TauCeti.Ring.IsCohenMacaulay`. -/
@[simp, grind =] theorem isCohenMacaulayGraph_iff (k : Type v) [Field k] (G : SimpleGraph V) :
    G.IsCohenMacaulayGraph k ↔ TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) := Iff.rfl

/-- `G` is Cohen–Macaulay over `k` if and only if the Stanley–Reisner ring of its independence
complex `G.indepComplex` is Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_iff_stanleyReisnerRing (k : Type v) [Field k] (G : SimpleGraph V) :
    G.IsCohenMacaulayGraph k ↔
      TauCeti.Ring.IsCohenMacaulay (MvPolynomial.StanleyReisnerRing k G.indepComplex.faceIdeal) :=
  RingEquiv.isCohenMacaulay_iff (G.edgeRingAlgEquivStanleyReisnerRing k).toRingEquiv

/-- Graph isomorphisms preserve Cohen–Macaulayness over any field `k`. -/
theorem Iso.isCohenMacaulayGraph_iff (k : Type v) [Field k] {G : SimpleGraph V}
    {W : Type w} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCohenMacaulayGraph k ↔ H.IsCohenMacaulayGraph k :=
  RingEquiv.isCohenMacaulay_iff (G.edgeRingAlgEquivOfIso k e).toRingEquiv

/-- The Stanley–Reisner ring of the clique complex `G.cliqueComplex` is Cohen–Macaulay if and
only if the complement graph `Gᶜ` is Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_compl_cliqueComplex_iff (k : Type v) [Field k] (G : SimpleGraph V) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial.StanleyReisnerRing k G.cliqueComplex.faceIdeal) ↔
      Gᶜ.IsCohenMacaulayGraph k := by
  rw [G.cliqueComplex_eq_indepComplex_compl, (Gᶜ.isCohenMacaulayGraph_iff_stanleyReisnerRing k)]

/-- `G` is Cohen–Macaulay over `k` if and only if the Stanley–Reisner ring of the clique complex
of its complement `Gᶜ` is Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_iff_stanleyReisnerRing_compl_cliqueComplex (k : Type v) [Field k]
    (G : SimpleGraph V) :
    G.IsCohenMacaulayGraph k ↔
      TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial.StanleyReisnerRing k Gᶜ.cliqueComplex.faceIdeal) := by
  rw [isCohenMacaulayGraph_compl_cliqueComplex_iff, compl_compl]

end BasicBridges

/-! ### 2. Connected Spectrum and Depth-Equals-Dimension Equivalence -/

section ConnectedAndEquivalence

universe u v w
variable {V : Type u} {W : Type w}

private lemma mem_edgeIdeal_of_constantCoeff_eq_zero_of_sq_sub_mem {k : Type v} [Field k]
    {G : SimpleGraph V} {f : MvPolynomial V k} (hc : MvPolynomial.constantCoeff f = 0)
    (hsq : f ^ 2 - f ∈ G.edgeIdeal k) :
    f ∈ G.edgeIdeal k := by
  by_contra hf
  classical
  rw [mem_edgeIdeal_iff] at hf
  push Not at hf
  let A : Finset (V →₀ ℕ) := f.support.filter fun m ↦ G.IsIndepSet (m.support : Set V)
  have hA : A.Nonempty := by
    obtain ⟨m, hm_supp, hm_ind⟩ := hf
    exact ⟨m, Finset.mem_filter.mpr ⟨hm_supp, hm_ind⟩⟩
  obtain ⟨m₀, hm₀A, hm₀min⟩ := Finset.exists_min_image A Finsupp.degree hA
  obtain ⟨hm₀_supp, hm₀_ind⟩ := Finset.mem_filter.mp hm₀A
  have h0_notMem : (0 : V →₀ ℕ) ∉ f.support := by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq, hc]
    exact not_not.mpr rfl
  have hpos_deg : ∀ m ∈ f.support, 0 < m.degree := fun m hm ↦ by
    have hm0 : m ≠ 0 := fun h ↦ h0_notMem (h ▸ hm)
    exact Nat.pos_of_ne_zero (fun h ↦ hm0 ((Finsupp.degree_eq_zero_iff m).mp h))
  have hsq_coeff : (f ^ 2).coeff m₀ = 0 := by
    rw [sq, MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_contra hmul
    obtain ⟨hx1, hx2⟩ := mul_ne_zero_iff.mp hmul
    have hx1_supp : x.1 ∈ f.support := MvPolynomial.mem_support_iff.mpr hx1
    have hx2_supp : x.2 ∈ f.support := MvPolynomial.mem_support_iff.mpr hx2
    have hadd : x.1 + x.2 = m₀ := Finset.mem_antidiagonal.mp hx
    have hsub : (x.1.support : Set V) ⊆ (m₀.support : Set V) := by
      intro v hv
      simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hv ⊢
      rw [← hadd, Finsupp.add_apply]
      omega
    have hx1A : x.1 ∈ A := Finset.mem_filter.mpr ⟨hx1_supp, hm₀_ind.mono hsub⟩
    have hle := hm₀min x.1 hx1A
    have hdeg_add : m₀.degree = x.1.degree + x.2.degree := by
      rw [← hadd, map_add]
    have hpos2 := hpos_deg x.2 hx2_supp
    omega
  have hcoeff_ne : (f ^ 2 - f).coeff m₀ ≠ 0 := by
    rw [MvPolynomial.coeff_sub, hsq_coeff, zero_sub, neg_ne_zero]
    exact MvPolynomial.mem_support_iff.mp hm₀_supp
  exact (mem_edgeIdeal_iff.mp hsq) m₀ (MvPolynomial.mem_support_iff.mpr hcoeff_ne) hm₀_ind

private lemma edgeRing_isIdempotentElem_eq_zero_or_one (k : Type v) [Field k] (G : SimpleGraph V)
    {e : G.EdgeRing k} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective e
  have hsq : f ^ 2 - f ∈ G.edgeIdeal k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow]
    exact sub_eq_zero.mpr (by rw [sq]; exact he)
  have hcc : MvPolynomial.constantCoeff (f ^ 2 - f) = 0 := by
    have hmem : f ^ 2 - f ∈ MvPolynomial.idealOfVars V k := G.edgeIdeal_le_idealOfVars k hsq
    have hle : MvPolynomial.idealOfVars V k ≤
        RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial V k →+* k) := by
      rw [MvPolynomial.idealOfVars, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      simp
    exact RingHom.mem_ker.mp (hle hmem)
  rw [map_sub, map_pow] at hcc
  have hfac : MvPolynomial.constantCoeff f * (MvPolynomial.constantCoeff f - 1) = 0 := by
    linear_combination hcc
  rcases mul_eq_zero.mp hfac with hc0 | hc1
  · left
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact mem_edgeIdeal_of_constantCoeff_eq_zero_of_sq_sub_mem hc0 hsq
  · right
    have hc1' : MvPolynomial.constantCoeff (1 - f) = 0 := by
      rw [map_sub, map_one]
      exact sub_eq_zero.mpr (sub_eq_zero.mp hc1).symm
    have hsq' : (1 - f) ^ 2 - (1 - f) ∈ G.edgeIdeal k := by
      have heq : (1 - f) ^ 2 - (1 - f) = f ^ 2 - f := by ring
      rwa [heq]
    have hmem' := mem_edgeIdeal_of_constantCoeff_eq_zero_of_sq_sub_mem hc1' hsq'
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one] at hmem'
    exact (sub_eq_zero.mp hmem').symm

/-- For every simple graph `G` (on an arbitrary vertex type `V`) and every field `k`, the prime
spectrum `PrimeSpectrum (G.EdgeRing k)` is connected. -/
theorem connectedSpace_primeSpectrum_edgeRing (k : Type v) [Field k] (G : SimpleGraph V) :
    ConnectedSpace (PrimeSpectrum (G.EdgeRing k)) :=
  TauCeti.connectedSpace_primeSpectrum_iff_idempotent_eq_zero_or_one.mpr fun _ he ↦
    G.edgeRing_isIdempotentElem_eq_zero_or_one k he

/-- **Cohen–Macaulay characterization of graph edge rings**: over a field `k` and finite vertex
type `V`, `G` is Cohen–Macaulay over `k` if and only if `G.edgeRingDepth k = G.edgeRingDim k`. -/
theorem isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim [Finite V] (k : Type v) [Field k]
    (G : SimpleGraph V) :
    G.IsCohenMacaulayGraph k ↔ G.edgeRingDepth k = G.edgeRingDim k := by
  constructor
  · intro hcm
    have : TauCeti.Ring.IsCohenMacaulay (G.EdgeRing k) := hcm
    have : ConnectedSpace (PrimeSpectrum (G.EdgeRing k)) :=
      G.connectedSpace_primeSpectrum_edgeRing k
    obtain ⟨d, hdim, -, hmax, -⟩ :=
      Ring.exists_dim_of_isCohenMacaulay_of_connectedSpace k (G.EdgeRing k)
    let S := MvPolynomial V k
    let m := MvPolynomial.idealOfVars V k
    let mR : Ideal (G.EdgeRing k) := m.map (algebraMap S (G.EdgeRing k))
    have hm_max : m.IsMaximal := TauCeti.idealOfVars_isMaximal V k
    have hmR_max : mR.IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      have e := DoubleQuot.quotQuotEquivQuotOfLE (G.edgeIdeal_le_idealOfVars k)
      let _ : Field (S ⧸ m) := Ideal.Quotient.field m
      exact e.toMulEquiv.isField (Field.toIsField (S ⧸ m))
    have hmR_ht : (mR.height : WithBot ℕ∞) = (G.edgeRingDim k : WithBot ℕ∞) := by
      rw [hmax mR, ← hdim, G.coe_edgeRingDim k]
    have hmR_ht' : mR.height = (G.edgeRingDim k : ℕ∞) := WithBot.coe_inj.mp hmR_ht
    have hmR_dep : mR.depth (ModuleCat.of (G.EdgeRing k) (G.EdgeRing k)) =
        (G.edgeRingDim k : ℕ∞) := by
      rw [TauCeti.Ring.IsCohenMacaulay.grade_eq_height mR, hmR_ht']
    have hdep_eq : m.depth (ModuleCat.of S (G.EdgeRing k)) = (G.edgeRingDim k : ℕ∞) := by
      rw [Ideal.depth_restrictScalars_eq_map (A := S) (S := G.EdgeRing k) (N := G.EdgeRing k) m]
      exact hmR_dep
    rw [← G.coe_edgeRingDepth k] at hdep_eq
    exact_mod_cast hdep_eq
  · intro hcm
    let S := MvPolynomial V k
    let I := G.edgeIdeal k
    have : TauCeti.Ring.IsCohenMacaulay S := MvPolynomial.isCohenMacaulay_iff.mpr inferInstance
    have hI_ne_top : I ≠ ⊤ := G.edgeIdeal_ne_top k
    have hpd_ne_top : projectiveDimension (ModuleCat.of S (S ⧸ I)) ≠ ⊤ := by
      rw [← G.coe_edgeRingProjDim k]
      intro htop
      exact ENat.natCast_ne_top (G.edgeRingProjDim k) (WithBot.coe_inj.mp htop)
    have hmin_ht : ∀ q ∈ I.minimalPrimes, q.height = (G.edgeRingProjDim k : ℕ∞) := by
      intro q hq
      change q ∈ (G.edgeIdeal k).minimalPrimes at hq
      rw [G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet k,
        PaperLib.MvPolynomial.minimalPrimes_stanleyReisnerIdeal] at hq
      obtain ⟨F, hF_mem, rfl⟩ := hq
      have hF_fac := LowerSet.isFacet_iff.mp (LowerSet.mem_facets_iff.mp hF_mem)
      have hF_max : Maximal G.IsIndepSet F :=
        ⟨mem_indepLowerSet_iff.mp hF_fac.1,
          fun _ hT hFT ↦ hF_fac.2 (mem_indepLowerSet_iff.mpr hT) hFT⟩
      have hF_card : F.ncard = G.indepNum :=
        G.ncard_eq_indepNum_of_edgeRingDepth_eq_edgeRingDim hcm hF_max
      have hq_prime : (MvPolynomial.coordVarIdeal k Fᶜ).IsPrime :=
        MvPolynomial.isPrime_coordVarIdeal k Fᶜ
      have : IrreducibleSpace (PrimeSpectrum S) :=
        PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mpr
          (by rw [nilradical_eq_zero]; exact Ideal.isPrime_bot)
      have hdim_form :=
        Ideal.height_add_ringKrullDim_quotient_of_finiteType k (MvPolynomial.coordVarIdeal k Fᶜ)
      rw [PaperLib.MvPolynomial.ringKrullDim_quotient_coordVarIdeal_compl k F,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, zero_add, Nat.card_coe_set_eq F, hF_card] at hdim_form
      have hsum := G.edgeRingProjDim_add_edgeRingDepth k
      rw [hcm, G.edgeRingDim_eq_indepNum k] at hsum
      rw [← hsum, Nat.cast_add] at hdim_form
      have h_enat : (MvPolynomial.coordVarIdeal k Fᶜ).height + (G.indepNum : ℕ∞) =
          (G.edgeRingProjDim k : ℕ∞) + (G.indepNum : ℕ∞) := by
        exact_mod_cast hdim_form
      cases hqht : (MvPolynomial.coordVarIdeal k Fᶜ).height with
      | top =>
        rw [hqht, top_add] at h_enat
        exact absurd h_enat (ENat.top_ne_natCast _)
      | coe m =>
        rw [hqht] at h_enat
        have hm : m + G.indepNum = G.edgeRingProjDim k + G.indepNum := by
          exact_mod_cast h_enat
        have hm' : m = G.edgeRingProjDim k := by omega
        rw [hm']
    have hI_dep : I.depth (ModuleCat.of S S) = (G.edgeRingProjDim k : ℕ∞) := by
      rw [TauCeti.Ring.IsCohenMacaulay.grade_eq_height I, I.height_eq_inf_minimalPrimes]
      have hne : I.minimalPrimes.Nonempty := by
        obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes hI_ne_top
        exact ⟨q, hq⟩
      have hconst : (⨅ q ∈ I.minimalPrimes, q.height) =
          ⨅ _ ∈ I.minimalPrimes, (G.edgeRingProjDim k : ℕ∞) :=
        iInf_congr fun q ↦ iInf_congr fun hq ↦ hmin_ht q hq
      rw [hconst, biInf_const hne]
    have hperf : I.IsPerfect := by
      rw [Ideal.isPerfect_iff]
      refine ⟨hI_ne_top, hpd_ne_top, ?_⟩
      rw [hI_dep, ← G.coe_edgeRingProjDim k]
      rfl
    exact hperf.isCohenMacaulay_quotient

/-- Every finite Cohen–Macaulay graph over a field `k` is well-covered. -/
theorem isWellCovered_of_isCohenMacaulayGraph [Finite V] {k : Type v} [Field k]
    {G : SimpleGraph V} (h : G.IsCohenMacaulayGraph k) :
    G.IsWellCovered := by
  have hcm := (G.isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim k).mp h
  rw [isWellCovered_def]
  intro S T hS hT
  have hS' := G.ncard_eq_indepNum_of_edgeRingDepth_eq_edgeRingDim hcm hS
  have hT' := G.ncard_eq_indepNum_of_edgeRingDepth_eq_edgeRingDim hcm hT
  rw [← (Set.toFinite S).cast_ncard_eq, ← (Set.toFinite T).cast_ncard_eq, hS', hT']

/-- **Ravindra–Gitler–Valencia bound for Cohen–Macaulay graphs**: every finite Cohen–Macaulay
graph without isolated vertices satisfies `2 * G.indepNum ≤ Nat.card V`. -/
theorem two_mul_indepNum_le_natCard_of_isCohenMacaulayGraph [Finite V] {k : Type v} [Field k]
    {G : SimpleGraph V} (h : G.IsCohenMacaulayGraph k) (hiso : ∀ v : V, ∃ w : V, G.Adj v w) :
    2 * G.indepNum ≤ Nat.card V :=
  two_mul_indepNum_le_natCard_of_edgeRingDepth_eq_edgeRingDim
    ((G.isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim k).mp h) hiso

/-- For every finite vertex type `V` and field `k`, the edgeless graph `⊥` is Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_bot [Finite V] (k : Type v) [Field k] :
    (⊥ : SimpleGraph V).IsCohenMacaulayGraph k := by
  rw [isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim, edgeRingDepth_bot,
    edgeRingDim_eq_indepNum, indepNum_bot]

/-- For every finite vertex type `V` and field `k`, the complete graph `⊤` is Cohen–Macaulay. -/
theorem isCohenMacaulayGraph_top [Finite V] (k : Type v) [Field k] :
    (⊤ : SimpleGraph V).IsCohenMacaulayGraph k := by
  rw [isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim, edgeRingDim_eq_indepNum]
  by_cases hne : Nonempty V
  · rw [edgeRingDepth_top, indepNum_top_of_nonempty]
  · rw [not_nonempty_iff] at hne
    rw [edgeRingDepth_of_isEmpty, indepNum_of_isEmpty]

/-- The disjoint sum `G ⊕g H` of finite graphs is Cohen–Macaulay over `k` if and only if both
`G` and `H` are Cohen–Macaulay over `k`. -/
theorem isCohenMacaulayGraph_sum [Finite V] [Finite W] (k : Type v) [Field k]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).IsCohenMacaulayGraph k ↔ G.IsCohenMacaulayGraph k ∧ H.IsCohenMacaulayGraph k := by
  rw [isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim,
    isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim,
    isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim,
    edgeRingDepth_sum, edgeRingDim_sum]
  have hG := G.edgeRingDepth_le_edgeRingDim k
  have hH := H.edgeRingDepth_le_edgeRingDim k
  omega

end ConnectedAndEquivalence

/-! ### 3. Complete Bipartite Graph Characterization and Concrete Witnesses -/

section CompleteBipartite

universe u₁ u₂ v

private lemma edgeIdeal_completeBipartiteGraph_eq_inf (V₁ : Type u₁) (V₂ : Type u₂) (k : Type v)
    [Field k] :
    (completeBipartiteGraph V₁ V₂).edgeIdeal k =
      MvPolynomial.coordVarIdeal k (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)) ⊓
        MvPolynomial.coordVarIdeal k (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) := by
  ext f
  simp only [mem_edgeIdeal_iff, Ideal.mem_inf, MvPolynomial.mem_coordVarIdeal_iff]
  constructor
  · intro hf
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · have hnot := hf m hm
      by_contra hno
      push Not at hno
      apply hnot
      rintro (x₁ | x₂) hx (y₁ | y₂) hy hxy hadj <;> simp at hadj
      · exact (Finsupp.mem_support_iff.mp hx) (hno (Sum.inl x₁) ⟨x₁, rfl⟩)
      · exact (Finsupp.mem_support_iff.mp hy) (hno (Sum.inl y₁) ⟨y₁, rfl⟩)
    · have hnot := hf m hm
      by_contra hno
      push Not at hno
      apply hnot
      rintro (x₁ | x₂) hx (y₁ | y₂) hy hxy hadj <;> simp at hadj
      · exact (Finsupp.mem_support_iff.mp hy) (hno (Sum.inr y₂) ⟨y₂, rfl⟩)
      · exact (Finsupp.mem_support_iff.mp hx) (hno (Sum.inr x₂) ⟨x₂, rfl⟩)
  · rintro ⟨h1, h2⟩ m hm hindep
    obtain ⟨_, ⟨v₁, rfl⟩, hv₁⟩ := h1 m hm
    obtain ⟨_, ⟨v₂, rfl⟩, hv₂⟩ := h2 m hm
    exact hindep (Finsupp.mem_support_iff.mpr hv₁) (Finsupp.mem_support_iff.mpr hv₂)
      (by simp) (by simp)

private lemma depth_idealOfVars_quotient_coordVarIdeal_compl {U : Type u₁} [Finite U]
    (k : Type v) [Field k] (S : Set U) :
    (MvPolynomial.idealOfVars U k).depth
      (ModuleCat.of (MvPolynomial U k) (MvPolynomial U k ⧸ MvPolynomial.coordVarIdeal k Sᶜ)) =
      (Nat.card ↥S : ℕ∞) := by
  let A := MvPolynomial U k
  let Q := A ⧸ MvPolynomial.coordVarIdeal k Sᶜ
  let B := MvPolynomial ↥S k
  have : IsNoetherianRing Q := Ideal.Quotient.isNoetherianRing _
  have : IsNoetherianRing B := MvPolynomial.isNoetherianRing
  have h1 : (MvPolynomial.idealOfVars U k).depth (ModuleCat.of A Q) =
      ((MvPolynomial.idealOfVars U k).map (algebraMap A Q)).depth (ModuleCat.of Q Q) :=
    Ideal.depth_restrictScalars_eq_map (A := A) (S := Q) (N := Q) (MvPolynomial.idealOfVars U k)
  let e : Q ≃+* B := (PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv k S).toRingEquiv
  let _ : Algebra Q B := e.toRingHom.toAlgebra
  let _ : Module Q B := Module.compHom B e.toRingHom
  let _ : IsScalarTower Q B B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let φL : Q ≃ₗ[Q] B := { e.toAddEquiv with map_smul' := fun q x ↦ map_mul e q x }
  let J : Ideal Q := (MvPolynomial.idealOfVars U k).map (algebraMap A Q)
  have h2 : J.depth (ModuleCat.of Q Q) = (J.map (algebraMap Q B)).depth (ModuleCat.of B B) :=
    (Ideal.depth_eq_of_linearEquiv J φL).trans (Ideal.depth_restrictScalars_eq_map J)
  have hmap : J.map (algebraMap Q B) = MvPolynomial.idealOfVars ↥S k := by
    change (J.map e.toRingHom) = MvPolynomial.idealOfVars ↥S k
    dsimp [J]
    rw [Ideal.map_map, MvPolynomial.idealOfVars, Ideal.map_span]
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      change PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv k S
          (Ideal.Quotient.mk (MvPolynomial.coordVarIdeal k Sᶜ) (MvPolynomial.X u)) ∈
        MvPolynomial.idealOfVars ↥S k
      rw [PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv_mk]
      by_cases hu : u ∈ S
      · rw [PaperLib.MvPolynomial.coordProj_X_mem k hu]
        exact Ideal.subset_span ⟨⟨u, hu⟩, rfl⟩
      · rw [PaperLib.MvPolynomial.coordProj_X_notMem k hu]
        exact Ideal.zero_mem _
    · rintro _ ⟨u, rfl⟩
      refine Ideal.subset_span ⟨MvPolynomial.X u.1, ⟨u.1, rfl⟩, ?_⟩
      change PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv k S
          (Ideal.Quotient.mk (MvPolynomial.coordVarIdeal k Sᶜ) (MvPolynomial.X u.1)) =
        MvPolynomial.X u
      rw [PaperLib.MvPolynomial.quotientCoordVarIdealComplAlgEquiv_mk,
        PaperLib.MvPolynomial.coordProj_X_mem k u.2]
  have : Fintype ↥S := Fintype.ofFinite ↥S
  rw [h1, h2, hmap, MvPolynomial.depth_idealOfVars_self, Nat.card_eq_fintype_card]

private lemma depth_idealOfVars_quotient_self {U : Type u₁} (k : Type v) [Field k] :
    (MvPolynomial.idealOfVars U k).depth
      (ModuleCat.of (MvPolynomial U k)
        (MvPolynomial U k ⧸ MvPolynomial.idealOfVars U k)) = 0 := by
  let S := MvPolynomial U k
  let m := MvPolynomial.idealOfVars U k
  rw [Ideal.depth_eq_zero_iff_nontrivial_linearMap]
  have hm_max : m.IsMaximal := TauCeti.idealOfVars_isMaximal U k
  have hnt : Nontrivial (S ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm_max.ne_top
  exact ⟨⟨LinearMap.id, 0, fun h ↦ by
    have h1 := LinearMap.congr_fun h (1 : S ⧸ m)
    exact one_ne_zero h1⟩⟩

/-- For finite nonempty vertex sets `V₁` and `V₂` and any field `k`, the edge ring of the
complete bipartite graph `completeBipartiteGraph V₁ V₂` has depth `1`. -/
@[simp] theorem edgeRingDepth_completeBipartiteGraph {V₁ : Type u₁} {V₂ : Type u₂}
    [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂] (k : Type v) [Field k] :
    (completeBipartiteGraph V₁ V₂).edgeRingDepth k = 1 := by
  let S := MvPolynomial (V₁ ⊕ V₂) k
  let I₁ := MvPolynomial.coordVarIdeal k (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂))
  let I₂ := MvPolynomial.coordVarIdeal k (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂))
  let m := MvPolynomial.idealOfVars (V₁ ⊕ V₂) k
  have hinf : I₁ ⊓ I₂ = (completeBipartiteGraph V₁ V₂).edgeIdeal k :=
    (edgeIdeal_completeBipartiteGraph_eq_inf V₁ V₂ k).symm
  have hsup : I₁ ⊔ I₂ = m := by
    rw [← MvPolynomial.coordVarIdeal_union, Set.range_inl_union_range_inr,
      MvPolynomial.coordVarIdeal_univ]
  have hcompl₁ : (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂))ᶜ =
      Set.range (Sum.inl : V₁ → V₁ ⊕ V₂) := by
    ext x; rcases x with x | x <;> simp
  have hcompl₂ : (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂))ᶜ =
      Set.range (Sum.inr : V₂ → V₁ ⊕ V₂) := by
    ext x; rcases x with x | x <;> simp
  have hd₁ : m.depth (ModuleCat.of S (S ⧸ I₁)) = (Nat.card V₂ : ℕ∞) := by
    have hI₁ : I₁ = MvPolynomial.coordVarIdeal k (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂))ᶜ := by
      rw [hcompl₁]
    rw [hI₁, depth_idealOfVars_quotient_coordVarIdeal_compl]
    congr 1
    exact Nat.card_congr (Equiv.ofInjective Sum.inr Sum.inr_injective).symm
  have hd₂ : m.depth (ModuleCat.of S (S ⧸ I₂)) = (Nat.card V₁ : ℕ∞) := by
    have hI₂ : I₂ = MvPolynomial.coordVarIdeal k (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂))ᶜ := by
      rw [hcompl₂]
    rw [hI₂, depth_idealOfVars_quotient_coordVarIdeal_compl]
    congr 1
    exact Nat.card_congr (Equiv.ofInjective Sum.inl Sum.inl_injective).symm
  have hdsup : m.depth (ModuleCat.of S (S ⧸ (I₁ ⊔ I₂))) = 0 := by
    rw [hsup]
    exact depth_idealOfVars_quotient_self k
  have hpos₁ : 0 < Nat.card V₁ := Nat.card_pos
  have hpos₂ : 0 < Nat.card V₂ := Nat.card_pos
  have hlt : m.depth (ModuleCat.of S (S ⧸ (I₁ ⊔ I₂))) <
      m.depth (ModuleCat.of S (S ⧸ I₁)) ⊓ m.depth (ModuleCat.of S (S ⧸ I₂)) := by
    rw [hdsup, hd₁, hd₂, lt_inf_iff]
    exact ⟨Nat.cast_pos.mpr hpos₂, Nat.cast_pos.mpr hpos₁⟩
  have hmv := Ideal.depth_inf_quotient_eq_succ_of_lt m I₁ I₂ hlt
  rw [hdsup, zero_add, hinf] at hmv
  have hdep : ((completeBipartiteGraph V₁ V₂).edgeRingDepth k : ℕ∞) = 1 := by
    rw [coe_edgeRingDepth]
    exact hmv
  exact_mod_cast hdep

/-- For finite vertex sets `V₁` and `V₂` and any field `k`, the edge-ring dimension of
`completeBipartiteGraph V₁ V₂` equals `max (Nat.card V₁) (Nat.card V₂)`. -/
theorem edgeRingDim_completeBipartiteGraph {V₁ : Type u₁} {V₂ : Type u₂}
    [Finite V₁] [Finite V₂] (k : Type v) [Field k] :
    (completeBipartiteGraph V₁ V₂).edgeRingDim k = max (Nat.card V₁) (Nat.card V₂) := by
  rw [edgeRingDim_eq_indepNum, indepNum_completeBipartiteGraph]

private lemma completeBipartiteGraph_eq_bot_of_isEmpty_left {V₁ : Type u₁} {V₂ : Type u₂}
    (h : IsEmpty V₁) : completeBipartiteGraph V₁ V₂ = ⊥ := by
  ext (x | x) (y | y)
  · simp
  · exact (h.false x).elim
  · exact (h.false y).elim
  · simp

private lemma completeBipartiteGraph_eq_bot_of_isEmpty_right {V₁ : Type u₁} {V₂ : Type u₂}
    (h : IsEmpty V₂) : completeBipartiteGraph V₁ V₂ = ⊥ := by
  ext (x | x) (y | y)
  · simp
  · exact (h.false y).elim
  · exact (h.false x).elim
  · simp

/-- **Classification of Cohen–Macaulay complete bipartite graphs**: over finite vertex sets
`V₁` and `V₂` and any field `k`, `completeBipartiteGraph V₁ V₂` is Cohen–Macaulay if and only
if `V₁` is empty, `V₂` is empty, or `Nat.card V₁ = 1 ∧ Nat.card V₂ = 1`. -/
theorem isCohenMacaulayGraph_completeBipartiteGraph_iff {V₁ : Type u₁} {V₂ : Type u₂}
    [Finite V₁] [Finite V₂] (k : Type v) [Field k] :
    (completeBipartiteGraph V₁ V₂).IsCohenMacaulayGraph k ↔
      IsEmpty V₁ ∨ IsEmpty V₂ ∨ (Nat.card V₁ = 1 ∧ Nat.card V₂ = 1) := by
  by_cases h₁ : IsEmpty V₁
  · rw [completeBipartiteGraph_eq_bot_of_isEmpty_left h₁]
    exact iff_of_true (isCohenMacaulayGraph_bot k) (Or.inl h₁)
  · by_cases h₂ : IsEmpty V₂
    · rw [completeBipartiteGraph_eq_bot_of_isEmpty_right h₂]
      exact iff_of_true (isCohenMacaulayGraph_bot k) (Or.inr (Or.inl h₂))
    · have : Nonempty V₁ := not_isEmpty_iff.mp h₁
      have : Nonempty V₂ := not_isEmpty_iff.mp h₂
      have hpos₁ : 1 ≤ Nat.card V₁ := Nat.card_pos
      have hpos₂ : 1 ≤ Nat.card V₂ := Nat.card_pos
      rw [isCohenMacaulayGraph_iff_edgeRingDepth_eq_edgeRingDim,
        edgeRingDepth_completeBipartiteGraph, edgeRingDim_completeBipartiteGraph]
      simp only [h₁, h₂, false_or]
      omega

/-- Nonempty specialization of `SimpleGraph.isCohenMacaulayGraph_completeBipartiteGraph_iff`:
a complete bipartite graph with nonempty finite parts `V₁` and `V₂` is Cohen–Macaulay over `k` if
and only if `Nat.card V₁ = 1 ∧ Nat.card V₂ = 1`. -/
theorem isCohenMacaulayGraph_completeBipartiteGraph_iff_of_nonempty {V₁ : Type u₁} {V₂ : Type u₂}
    [Finite V₁] [Finite V₂] [Nonempty V₁] [Nonempty V₂] (k : Type v) [Field k] :
    (completeBipartiteGraph V₁ V₂).IsCohenMacaulayGraph k ↔
      Nat.card V₁ = 1 ∧ Nat.card V₂ = 1 := by
  rw [isCohenMacaulayGraph_completeBipartiteGraph_iff]
  simp [not_isEmpty_of_nonempty]

/-- Over finite vertex sets `V₁` and `V₂`, `completeBipartiteGraph V₁ V₂` is well-covered if and
only if `V₁` is empty, `V₂` is empty, or `Nat.card V₁ = Nat.card V₂`. -/
theorem isWellCovered_completeBipartiteGraph_iff {V₁ : Type u₁} {V₂ : Type u₂}
    [Finite V₁] [Finite V₂] :
    (completeBipartiteGraph V₁ V₂).IsWellCovered ↔
      IsEmpty V₁ ∨ IsEmpty V₂ ∨ Nat.card V₁ = Nat.card V₂ := by
  by_cases h₁ : IsEmpty V₁
  · rw [completeBipartiteGraph_eq_bot_of_isEmpty_left h₁]
    simp [h₁, isWellCovered_bot]
  · by_cases h₂ : IsEmpty V₂
    · rw [completeBipartiteGraph_eq_bot_of_isEmpty_right h₂]
      simp [h₂, isWellCovered_bot]
    · have : Nonempty V₁ := not_isEmpty_iff.mp h₁
      have : Nonempty V₂ := not_isEmpty_iff.mp h₂
      let G := completeBipartiteGraph V₁ V₂
      have hind_inl : G.IsIndepSet (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)) := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ hadj
        simp [G] at hadj
      have hind_inr : G.IsIndepSet (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) := by
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _ hadj
        simp [G] at hadj
      have hmax_inl : Maximal G.IsIndepSet (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)) := by
        refine ⟨hind_inl, fun S hS hsub x hxS ↦ ?_⟩
        rcases x with x₁ | x₂
        · exact ⟨x₁, rfl⟩
        · obtain ⟨v₁⟩ := ‹Nonempty V₁›
          exfalso
          exact hS (hsub ⟨v₁, rfl⟩) hxS (by simp) (by simp [G])
      have hmax_inr : Maximal G.IsIndepSet (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)) := by
        refine ⟨hind_inr, fun S hS hsub x hxS ↦ ?_⟩
        rcases x with x₁ | x₂
        · obtain ⟨v₂⟩ := ‹Nonempty V₂›
          exfalso
          exact hS hxS (hsub ⟨v₂, rfl⟩) (by simp) (by simp [G])
        · exact ⟨x₂, rfl⟩
      have hcard_inl : (Set.range (Sum.inl : V₁ → V₁ ⊕ V₂)).encard = (Nat.card V₁ : ℕ∞) := by
        rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.card_coe_set_eq,
          Nat.card_congr (Equiv.ofInjective Sum.inl Sum.inl_injective).symm]
      have hcard_inr : (Set.range (Sum.inr : V₂ → V₁ ⊕ V₂)).encard = (Nat.card V₂ : ℕ∞) := by
        rw [← (Set.toFinite _).cast_ncard_eq, ← Nat.card_coe_set_eq,
          Nat.card_congr (Equiv.ofInjective Sum.inr Sum.inr_injective).symm]
      simp only [h₁, h₂, false_or]
      constructor
      · intro hwell
        rw [isWellCovered_def] at hwell
        have heq := hwell hmax_inl hmax_inr
        rw [hcard_inl, hcard_inr] at heq
        exact_mod_cast heq
      · intro hcard
        rw [isWellCovered_def]
        intro S T hS hT
        have hS_cases : S = Set.range Sum.inl ∨ S = Set.range Sum.inr := by
          by_cases hSl : ∃ v₁, Sum.inl v₁ ∈ S
          · left
            obtain ⟨v₁, hv₁⟩ := hSl
            have hsub : S ⊆ Set.range Sum.inl := fun x hx ↦ by
              rcases x with x₁ | x₂
              · exact ⟨x₁, rfl⟩
              · exact (hS.1 hv₁ hx (by simp) (by simp)).elim
            exact Set.Subset.antisymm hsub (hS.2 hind_inl hsub)
          · right
            have hsub : S ⊆ Set.range Sum.inr := fun x hx ↦ by
              rcases x with x₁ | x₂
              · exact (hSl ⟨x₁, hx⟩).elim
              · exact ⟨x₂, rfl⟩
            exact Set.Subset.antisymm hsub (hS.2 hind_inr hsub)
        have hT_cases : T = Set.range Sum.inl ∨ T = Set.range Sum.inr := by
          by_cases hTl : ∃ v₁, Sum.inl v₁ ∈ T
          · left
            obtain ⟨v₁, hv₁⟩ := hTl
            have hsub : T ⊆ Set.range Sum.inl := fun x hx ↦ by
              rcases x with x₁ | x₂
              · exact ⟨x₁, rfl⟩
              · exact (hT.1 hv₁ hx (by simp) (by simp)).elim
            exact Set.Subset.antisymm hsub (hT.2 hind_inl hsub)
          · right
            have hsub : T ⊆ Set.range Sum.inr := fun x hx ↦ by
              rcases x with x₁ | x₂
              · exact (hTl ⟨x₁, hx⟩).elim
              · exact ⟨x₂, rfl⟩
            exact Set.Subset.antisymm hsub (hT.2 hind_inr hsub)
        rcases hS_cases with rfl | rfl <;> rcases hT_cases with rfl | rfl
        · rfl
        · rw [hcard_inl, hcard_inr, hcard]
        · rw [hcard_inl, hcard_inr, hcard]
        · rfl

/-- Concrete witness: the complete graph `⊤ : SimpleGraph (Fin 2)` is Cohen–Macaulay over `ℚ`. -/
theorem isCohenMacaulayGraph_top_fin_two_rat :
    (⊤ : SimpleGraph (Fin 2)).IsCohenMacaulayGraph ℚ :=
  isCohenMacaulayGraph_top ℚ

/-- Concrete witness: `completeBipartiteGraph (Fin 2) (Fin 2)` (`K_{2,2} ≅ C₄`) is not
Cohen–Macaulay over `ℚ`. -/
theorem not_isCohenMacaulayGraph_completeBipartiteGraph_fin_two_rat :
    ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsCohenMacaulayGraph ℚ := by
  rw [isCohenMacaulayGraph_completeBipartiteGraph_iff_of_nonempty]
  norm_num

/-- Concrete separation witness: `completeBipartiteGraph (Fin 2) (Fin 2)` is well-covered yet not
Cohen–Macaulay over `ℚ`. -/
theorem isWellCovered_and_not_isCohenMacaulayGraph_completeBipartiteGraph_fin_two_rat :
    (completeBipartiteGraph (Fin 2) (Fin 2)).IsWellCovered ∧
      ¬ (completeBipartiteGraph (Fin 2) (Fin 2)).IsCohenMacaulayGraph ℚ :=
  ⟨isWellCovered_completeBipartiteGraph_iff.mpr (Or.inr (Or.inr rfl)),
    not_isCohenMacaulayGraph_completeBipartiteGraph_fin_two_rat⟩

end CompleteBipartite

end SimpleGraph

end
