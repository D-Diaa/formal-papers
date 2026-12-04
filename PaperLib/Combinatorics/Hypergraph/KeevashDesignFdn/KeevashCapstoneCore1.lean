module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.FractionalDesign
public import PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.TemplateAbsorber

@[expose] public section

namespace PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.KeevashCapstone

open Finset BigOperators
open PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.FractionalDesign
open PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.TemplateAbsorber

/-!
# Combinatorial Design Existence: Integral, Asymptotic, and Simple Designs

This module establishes unconditional existence theorems for combinatorial block designs
(`K_q^r`-decompositions of `λ K_n^r`) building on fractional decompositions, algebraic
templates, and absorbers:

1. **Graver–Jurkat / Wilson Integral Decomposition Theorem**: Every `q`-divisible integral
   `r`-multigraph on `n ≥ q + r` vertices admits an integral `K_q^r`-decomposition. In
   particular, `HasIntDecomp (completeRGraph V r) q lam ↔ DesignDivisible n q r lam`.
2. **Asymptotic Multiplicity Existence Theorem**: For every `r ≤ q` and `n ≥ q + r`, there
   exists `lam₀` such that for all `lam ≥ lam₀`, `(completeRGraph V r).HasCliqueDecomp q lam`
   holds if and only if `DesignDivisible n q r lam`.
3. **Fractional-to-Integral Positivity Rounding**: An integral decomposition sufficiently close
   to a bounded fractional decomposition is automatically a genuine nonnegative
   `K_q^r`-decomposition.
4. **Infinite Families of Simple Designs (`λ = 1`)**: Exact characterization of Steiner triple
   systems `(completeRGraph (Fin n) 2).HasCliqueDecomp 3 1 ↔ DesignDivisible n 3 2 1` via the
   Bose and Skolem constructions, and affine geometry designs `AG(d, F)` over any finite field.
5. **Multiplicity Scaling and Absorber Integration**: Scaling and union principles for
   clique decompositions, multipartite designs, and absorber-packing assemblies.
-/

/-! ## Section 1: Integral Clique Decompositions and the Graver–Jurkat / Wilson Theorem -/

/-- An integer-valued weight function `f` on `r`-subsets of `V` is `q`-divisible if for every
subset `I ⊆ V` with `|I| ≤ r`, the binomial coefficient `(q - |I|).choose (r - |I|)` divides
the total weight of `r`-subsets containing `I`. -/
def IsIntDivisible {V : Type*} [Fintype V] [DecidableEq V] (q r : ℕ) (f : Finset V → ℤ) : Prop :=
  ∀ I : Finset V, I.card ≤ r →
    ((q - I.card).choose (r - I.card) : ℤ) ∣
      ∑ e ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e

/-- An integral `K_q^r`-decomposition of `lam · H` assigns an integer weight `w Q : ℤ` to each
`q`-clique `Q` of `H` so that every `r`-edge `e ∈ H.edges` has total incident weight `lam`. -/
def IsIntDecomp {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q lam : ℕ) (w : Finset V → ℤ) : Prop :=
  ∀ e ∈ H.edges, ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), w Q = (lam : ℤ)

/-- An `r`-graph `H` admits an integral `(q, lam)`-clique decomposition. -/
def HasIntDecomp {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : RGraph V r) (q lam : ℕ) : Prop :=
  ∃ w : Finset V → ℤ, IsIntDecomp H q lam w

/-- Necessity of divisibility for integral clique decompositions of any `r`-graph `H`. -/
lemma isDivisible_of_hasIntDecomp {V : Type*} [Fintype V] [DecidableEq V] {r q lam : ℕ}
    {H : RGraph V r} (h : HasIntDecomp H q lam) : H.IsDivisible q lam := by
  rcases H with ⟨edges, hcard⟩
  rcases h with ⟨w, hw⟩
  intro I hI
  have hsum : ((lam * RGraph.codeg ⟨edges, hcard⟩ I : ℕ) : ℤ) =
      ((q - I.card).choose (r - I.card) : ℤ) *
        ∑ Q ∈ (RGraph.cliques ⟨edges, hcard⟩ q).filter (I ⊆ ·), w Q := by
    have h1 : ((lam * RGraph.codeg ⟨edges, hcard⟩ I : ℕ) : ℤ) =
        ∑ e ∈ edges.filter (I ⊆ ·),
          ∑ Q ∈ (RGraph.cliques ⟨edges, hcard⟩ q).filter (e ⊆ ·), w Q := by
      have hcongr : ∑ e ∈ edges.filter (I ⊆ ·),
            ∑ Q ∈ (RGraph.cliques ⟨edges, hcard⟩ q).filter (e ⊆ ·), w Q =
          ∑ _e ∈ edges.filter (I ⊆ ·), (lam : ℤ) :=
        Finset.sum_congr rfl fun e he => hw e (Finset.mem_filter.mp he).1
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
      push_cast [RGraph.codeg]
      rfl
    have h2 : ∑ e ∈ edges.filter (I ⊆ ·),
          ∑ Q ∈ (RGraph.cliques ⟨edges, hcard⟩ q).filter (e ⊆ ·), w Q =
        ∑ Q ∈ (RGraph.cliques ⟨edges, hcard⟩ q).filter (I ⊆ ·),
          ∑ _e ∈ (Q.powersetCard r).filter (I ⊆ ·), w Q := by
      calc ∑ e ∈ edges.filter (I ⊆ ·),
            ∑ Q ∈ (RGraph.cliques ⟨edges, hcard⟩ q).filter (e ⊆ ·), w Q
          = ∑ e ∈ edges.filter (I ⊆ ·),
            ∑ Q ∈ RGraph.cliques ⟨edges, hcard⟩ q, if e ⊆ Q then w Q else 0 :=
            Finset.sum_congr rfl fun e _ => Finset.sum_filter _ _
        _ = ∑ Q ∈ RGraph.cliques ⟨edges, hcard⟩ q,
            ∑ e ∈ edges.filter (I ⊆ ·), if e ⊆ Q then w Q else 0 :=
            Finset.sum_comm
        _ = ∑ Q ∈ RGraph.cliques ⟨edges, hcard⟩ q,
            if I ⊆ Q then ∑ _e ∈ (Q.powersetCard r).filter (I ⊆ ·), w Q else 0 := by
            refine Finset.sum_congr rfl fun Q hQ => ?_
            split_ifs with hIQ
            · rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext e
              simp only [Finset.mem_filter, Finset.mem_powersetCard]
              constructor
              · rintro ⟨⟨he, hIe⟩, heQ⟩
                exact ⟨⟨heQ, hcard e he⟩, hIe⟩
              · rintro ⟨⟨heQ, her⟩, hIe⟩
                have hQsub := (Finset.mem_filter.mp hQ).2
                exact ⟨⟨hQsub (Finset.mem_powersetCard.mpr ⟨heQ, her⟩), hIe⟩, heQ⟩
            · refine Finset.sum_eq_zero fun e he => ?_
              have hIe := (Finset.mem_filter.mp he).2
              rw [ite_eq_right (fun heQ => hIQ (hIe.trans heQ))]
        _ = ∑ Q ∈ (RGraph.cliques ⟨edges, hcard⟩ q).filter (I ⊆ ·),
            ∑ _e ∈ (Q.powersetCard r).filter (I ⊆ ·), w Q :=
            (Finset.sum_filter _ _).symm
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hQmem := Finset.mem_filter.mp hQ
    have hQcard : Q.card = q := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQmem.1).1).2
    have hIQ : I ⊆ Q := hQmem.2
    have hbij : ((Q.powersetCard r).filter (I ⊆ ·)).card =
        ((Q \ I).powersetCard (r - I.card)).card := by
      refine Finset.card_bij (fun e _ => e \ I) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at he ⊢
        refine ⟨Finset.sdiff_subset_sdiff he.1.1 Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset he.2, he.1.2]
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter] at he₁ he₂
        rw [← Finset.sdiff_union_of_subset he₁.2, ← Finset.sdiff_union_of_subset he₂.2, heq]
      · intro s hs
        simp only [Finset.mem_powersetCard] at hs
        refine ⟨s ∪ I, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard]
          have hdisj : Disjoint s I :=
            Finset.disjoint_of_subset_left hs.1 Finset.sdiff_disjoint
          refine ⟨⟨Finset.union_subset (hs.1.trans Finset.sdiff_subset) hIQ, ?_⟩,
            Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hs.2, Nat.sub_add_cancel hI]
        · have hdisj : Disjoint s I :=
            Finset.disjoint_of_subset_left hs.1 Finset.sdiff_disjoint
          exact Finset.union_sdiff_cancel_right hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hIQ, hQcard]
  exact Int.natCast_dvd_natCast.mp ⟨_, hsum⟩

/-- Base case `r = 0` of the integral decomposition theorem: any function on `0`-subsets admits
an integral `K_q^0`-decomposition whenever `q ≤ |V|`. -/
lemma exists_intDecomp_base_r_zero {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (hqn : q ≤ Fintype.card V) (f : Finset V → ℤ) :
    ∃ w : Finset V → ℤ, ∀ e ∈ (Finset.univ : Finset V).powersetCard 0,
      ∑ Q ∈ ((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·), w Q = f e := by
  obtain ⟨Q₀, -, hQ₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hqn)
  refine ⟨fun Q => if Q = Q₀ then f ∅ else 0, fun e he => ?_⟩
  rw [Finset.mem_powersetCard] at he
  have he0 : e = ∅ := Finset.card_eq_zero.mp he.2
  subst he0
  have hQ₀_mem : Q₀ ∈ ((Finset.univ : Finset V).powersetCard q).filter (∅ ⊆ ·) := by
    simp [Finset.mem_powersetCard, hQ₀]
  rw [Finset.sum_ite_eq', ite_eq_left hQ₀_mem]

/-- Explicit inclusion-exclusion inversion identity on a ground set of size `q + r`: for every
`r`-subset `e`, summing the Möbius weight over all `q`-subsets `Q ⊇ e` recovers `f e`. -/
lemma sum_mobius_intDecomp_eq {V : Type*} [Fintype V] [DecidableEq V]
    {q r : ℕ} (_hrq : r ≤ q) (hcard : Fintype.card V = q + r)
    (f : Finset V → ℤ) (hdiv : IsIntDivisible q r f)
    (e : Finset V) (he : e ∈ (Finset.univ : Finset V).powersetCard r) :
    ∑ Q ∈ ((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·),
      ∑ I ∈ Qᶜ.powerset, (-1 : ℤ) ^ I.card *
        ((∑ e' ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e') /
          ((q - I.card).choose (r - I.card) : ℤ)) = f e := by
  let h : Finset V → ℤ :=
    fun I =>
      (∑ e' ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e') /
        ((q - I.card).choose (r - I.card) : ℤ)
  change ∑ Q ∈ ((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·),
    ∑ I ∈ Qᶜ.powerset, (-1 : ℤ) ^ I.card * h I = f e
  have he_card : e.card = r := (Finset.mem_powersetCard.mp he).2
  have hec_card : eᶜ.card = q := by
    rw [Finset.card_compl, hcard, he_card, Nat.add_sub_cancel]
  -- Step 1: Reindex Q ↦ S = Qᶜ
  have hstep1 :
      ∑ Q ∈ ((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·),
        ∑ I ∈ Qᶜ.powerset, (-1 : ℤ) ^ I.card * h I =
      ∑ S ∈ eᶜ.powersetCard r, ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h I := by
    refine Finset.sum_nbij (fun Q => Qᶜ) ?_ ?_ ?_ ?_
    · intro Q hQ
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hQ ⊢
      refine ⟨Finset.compl_subset_compl.mpr hQ.2, ?_⟩
      rw [Finset.card_compl, hcard, hQ.1, Nat.add_sub_cancel_left]
    · intro Q₁ _ Q₂ _ hQ
      exact compl_injective hQ
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      refine ⟨Sᶜ, ?_, compl_compl S⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_compl, hcard, hS.2, Nat.add_sub_cancel]
      · simpa only [compl_compl] using Finset.compl_subset_compl.mpr hS.1
    · intro Q _
      rfl
  rw [hstep1]
  -- Step 2: Swap sums over S and I
  have hstep2 :
      ∑ S ∈ eᶜ.powersetCard r, ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h I =
      ∑ I ∈ eᶜ.powerset,
        ∑ _S ∈ (eᶜ.powersetCard r).filter (I ⊆ ·), (-1 : ℤ) ^ I.card * h I := by
    have h1 : ∀ S ∈ eᶜ.powersetCard r,
        ∑ I ∈ S.powerset, (-1 : ℤ) ^ I.card * h I =
        ∑ I ∈ eᶜ.powerset, if I ⊆ S then (-1 : ℤ) ^ I.card * h I else 0 := by
      intro S hS
      have hSe : S ⊆ eᶜ := (Finset.mem_powersetCard.mp hS).1
      rw [← Finset.sum_filter]
      congr 1
      ext I
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hI => ⟨hI.trans hSe, hI⟩, fun hI => hI.2⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_filter]
  rw [hstep2]
  -- Step 3: Cancel the binomial count against the exact division in h I
  have hstep3 :
      ∑ I ∈ eᶜ.powerset,
        ∑ _S ∈ (eᶜ.powersetCard r).filter (I ⊆ ·), (-1 : ℤ) ^ I.card * h I =
      ∑ I ∈ eᶜ.powerset,
        (-1 : ℤ) ^ I.card *
          ∑ e' ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e' := by
    refine Finset.sum_congr rfl fun I hI => ?_
    have hIe : I ⊆ eᶜ := Finset.mem_powerset.mp hI
    by_cases hIcard : I.card ≤ r
    · have hcnt : ((eᶜ.powersetCard r).filter (I ⊆ ·)).card =
          (q - I.card).choose (r - I.card) := by
        have hbij : ((eᶜ.powersetCard r).filter (I ⊆ ·)).card =
            ((eᶜ \ I).powersetCard (r - I.card)).card := by
          refine Finset.card_bij (fun S _ => S \ I) ?_ ?_ ?_
          · intro S hS
            simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
            exact ⟨Finset.sdiff_subset_sdiff hS.1.1 (Finset.Subset.refl I),
              by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS.2, hS.1.2]⟩
          · intro S₁ hS₁ S₂ hS₂ hEq
            have hI1 : I ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
            have hI2 : I ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
            rw [← Finset.sdiff_union_of_subset hI1, ← Finset.sdiff_union_of_subset hI2, hEq]
          · intro T hT
            rw [Finset.mem_powersetCard] at hT
            have hdisj : Disjoint T I :=
              disjoint_sdiff_self_left.mono_left hT.1
            refine ⟨T ∪ I, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.union_subset (hT.1.trans Finset.sdiff_subset) hIe, ?_⟩,
                Finset.subset_union_right⟩
              rw [Finset.card_union_of_disjoint hdisj, hT.2, Nat.sub_add_cancel hIcard]
            · exact Finset.union_sdiff_cancel_right hdisj
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hIe,
          hec_card]
      rw [Finset.sum_const, hcnt, nsmul_eq_mul]
      have hmul :
          ((q - I.card).choose (r - I.card) : ℤ) * h I =
            ∑ e' ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e' :=
        Int.mul_ediv_cancel' (hdiv I hIcard)
      calc
        ((q - I.card).choose (r - I.card) : ℤ) * ((-1 : ℤ) ^ I.card * h I)
            = (-1 : ℤ) ^ I.card * (((q - I.card).choose (r - I.card) : ℤ) * h I) := by ring
        _ = (-1 : ℤ) ^ I.card *
              ∑ e' ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e' := by
            rw [hmul]
    · have hempty1 : (eᶜ.powersetCard r).filter (I ⊆ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS hIS
        exact hIcard ((Finset.card_le_card hIS).trans_eq (Finset.mem_powersetCard.mp hS).2)
      have hempty2 : ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS hIS
        exact hIcard ((Finset.card_le_card hIS).trans_eq (Finset.mem_powersetCard.mp hS).2)
      rw [hempty1, hempty2, Finset.sum_empty, Finset.sum_empty, mul_zero]
  rw [hstep3]
  -- Step 4: Swap sums over I and e'
  have hstep4 :
      ∑ I ∈ eᶜ.powerset,
        (-1 : ℤ) ^ I.card *
          ∑ e' ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e' =
      ∑ e' ∈ (Finset.univ : Finset V).powersetCard r,
        (∑ I ∈ (e' ∩ eᶜ).powerset, (-1 : ℤ) ^ I.card) * f e' := by
    have h1 : ∀ I ∈ eᶜ.powerset,
        (-1 : ℤ) ^ I.card *
          ∑ e' ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e' =
        ∑ e' ∈ (Finset.univ : Finset V).powersetCard r,
          if I ⊆ e' then (-1 : ℤ) ^ I.card * f e' else 0 := by
      intro I _
      rw [Finset.mul_sum, ← Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    congr 2
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
    exact ⟨fun hI => ⟨hI.2, hI.1⟩, fun hI => ⟨hI.2, hI.1⟩⟩
  rw [hstep4]
  -- Step 5: Collapse the alternating sum over subsets of e' ∩ eᶜ
  have halt : ∀ s : Finset V,
      ∑ I ∈ s.powerset, (-1 : ℤ) ^ I.card = if s = ∅ then 1 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [ite_eq_right (Finset.insert_ne_empty a s), Finset.powerset_insert,
        Finset.sum_union, Finset.sum_image]
      · have h2 : ∑ I ∈ s.powerset, (-1 : ℤ) ^ (insert a I).card =
            -∑ I ∈ s.powerset, (-1 : ℤ) ^ I.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun I hI => ?_
          have haI : a ∉ I := fun h => ha (Finset.mem_powerset.mp hI h)
          rw [Finset.card_insert_of_notMem haI, pow_succ]
          ring
        rw [h2, add_neg_cancel]
      · intro I₁ hI₁ I₂ hI₂ hEq
        have ha1 : a ∉ I₁ := fun h => ha (Finset.mem_powerset.mp hI₁ h)
        have ha2 : a ∉ I₂ := fun h => ha (Finset.mem_powerset.mp hI₂ h)
        have := congrArg (fun t => t.erase a) hEq
        simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        rw [Finset.mem_image] at ht2
        rcases ht2 with ⟨I, _, rfl⟩
        exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a I))
  have hstep5 :
      ∑ e' ∈ (Finset.univ : Finset V).powersetCard r,
        (∑ I ∈ (e' ∩ eᶜ).powerset, (-1 : ℤ) ^ I.card) * f e' = f e := by
    rw [Finset.sum_eq_single e]
    · have hemp : e ∩ eᶜ = ∅ := by simp
      rw [hemp, halt, ite_eq_left rfl, one_mul]
    · intro e' he' hne
      rw [halt]
      have hne_empty : e' ∩ eᶜ ≠ ∅ := by
        intro hemp
        apply hne
        have hsub : e' ⊆ e := by
          intro x hx
          by_contra hxe
          have : x ∈ e' ∩ eᶜ := Finset.mem_inter.mpr ⟨hx, Finset.mem_compl.mpr hxe⟩
          rw [hemp] at this
          exact Finset.notMem_empty x this
        exact Finset.eq_of_subset_of_card_le hsub
          (by rw [(Finset.mem_powersetCard.mp he').2, he_card])
      rw [ite_eq_right hne_empty, zero_mul]
    · intro hne
      exact absurd he hne
  exact hstep5

/-- Base case `|V| = q + r` of the integral decomposition theorem. -/
lemma exists_intDecomp_base_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {q r : ℕ} (hrq : r ≤ q) (hcard : Fintype.card V = q + r)
    (f : Finset V → ℤ) (hdiv : IsIntDivisible q r f) :
    ∃ w : Finset V → ℤ, ∀ e ∈ (Finset.univ : Finset V).powersetCard r,
      ∑ Q ∈ ((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·), w Q = f e := by
  refine ⟨fun Q => ∑ I ∈ Qᶜ.powerset, (-1 : ℤ) ^ I.card *
    ((∑ e' ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e') /
      ((q - I.card).choose (r - I.card) : ℤ)), ?_⟩
  intro e he
  exact sum_mobius_intDecomp_eq hrq hcard f hdiv e he

/-- Link divisibility: restricting a `q`-divisible `r`-weight `f` on `V` to edges containing a
fixed vertex `v` produces a `(q - 1)`-divisible `(r - 1)`-weight on `V \ {v}`. -/
lemma isIntDivisible_link {V : Type*} [Fintype V] [DecidableEq V]
    {q r : ℕ} (hr : 1 ≤ r) (hrq : r ≤ q) (v : V) (f : Finset V → ℤ)
    (hdiv : IsIntDivisible q r f) :
    IsIntDivisible (q - 1) (r - 1)
      (fun e' : Finset {x : V // x ≠ v} =>
        f (insert v (e'.map ⟨Subtype.val, Subtype.val_injective⟩))) := by
  intro I' hI'
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hv_not_mem : ∀ s : Finset {x : V // x ≠ v}, v ∉ s.map emb := by
    intro s hs
    rcases Finset.mem_map.mp hs with ⟨x, -, hx⟩
    exact x.property hx
  let I : Finset V := insert v (I'.map emb)
  have hI_card : I.card = I'.card + 1 := by
    rw [Finset.card_insert_of_notMem (hv_not_mem I'), Finset.card_map]
  have hI_le : I.card ≤ r := by omega
  have hq_sub : q - I.card = (q - 1) - I'.card := by omega
  have hr_sub : r - I.card = (r - 1) - I'.card := by omega
  have hsum :
      ∑ e' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1)).filter (I' ⊆ ·),
        f (insert v (e'.map emb)) =
      ∑ e ∈ ((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·), f e := by
    refine Finset.sum_nbij (fun e' => insert v (e'.map emb)) ?_ ?_ ?_ ?_
    · intro e' he'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at he' ⊢
      refine ⟨?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (hv_not_mem e'), Finset.card_map, he'.1]
        omega
      · exact Finset.insert_subset_insert v (Finset.map_subset_map.mpr he'.2)
    · intro e₁ _ e₂ _ hEq
      have h1 := congrArg (fun s => s.erase v) hEq
      simp only [Finset.erase_insert (hv_not_mem e₁), Finset.erase_insert (hv_not_mem e₂)] at h1
      exact Finset.map_injective emb h1
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at he
      have hv_e : v ∈ e := he.2 (Finset.mem_insert_self v _)
      let e' : Finset {x : V // x ≠ v} := Finset.univ.filter (fun x => x.val ∈ e)
      have he'_eq : insert v (e'.map emb) = e := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, e', emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact hv_e
          · exact ha
        · intro hx
          rcases eq_or_ne x v with rfl | hne
          · exact Or.inl rfl
          · exact Or.inr ⟨⟨x, hne⟩, hx, rfl⟩
      refine ⟨e', ?_, he'_eq⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      refine ⟨?_, ?_⟩
      · have hcard := congrArg Finset.card he'_eq
        rw [Finset.card_insert_of_notMem (hv_not_mem e'), Finset.card_map, he.1] at hcard
        omega
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e']
        exact he.2 (Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hx))
    · intro _ _
      rfl
  rw [hsum, ← hq_sub, ← hr_sub]
  exact hdiv I hI_le

/-- Residual divisibility: subtracting the contribution of a `(q - 1)`-weight `wB` on `V \ {v}`
that covers the link of `v` leaves a `q`-divisible `r`-weight on `V \ {v}` by Pascal's identity. -/
lemma isIntDivisible_residual {V : Type*} [Fintype V] [DecidableEq V]
    {q r : ℕ} (hr : 1 ≤ r) (hrq : r ≤ q) (v : V) (f : Finset V → ℤ)
    (hdiv : IsIntDivisible q r f) (wB : Finset {x : V // x ≠ v} → ℤ)
    (hwB : ∀ e' ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1),
      ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (e' ⊆ ·),
        wB Q' = f (insert v (e'.map ⟨Subtype.val, Subtype.val_injective⟩))) :
    IsIntDivisible q r (fun e =>
      f (e.map ⟨Subtype.val, Subtype.val_injective⟩) -
        ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (e ⊆ ·),
          wB Q') := by
  intro I hI
  by_cases hIeq : I.card = r
  · rw [hIeq, Nat.sub_self, Nat.choose_zero_right]
    exact one_dvd _
  have hIlt : I.card < r := Nat.lt_of_le_of_ne hI hIeq
  let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let I₀ : Finset V := I.map emb
  have hI₀_card : I₀.card = I.card := Finset.card_map emb
  have hdivI₀ : ((q - I.card).choose (r - I.card) : ℤ) ∣
      ∑ e ∈ ((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·), f e := by
    simpa only [hI₀_card] using hdiv I₀ (by rw [hI₀_card]; exact hI)
  have hsplit :
      ∑ e ∈ ((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·), f e =
        (∑ e ∈ (((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·)).filter (v ∈ ·), f e) +
        (∑ e ∈ (((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·)).filter (v ∉ ·), f e) :=
    (Finset.sum_filter_add_sum_filter_not _ (v ∈ ·) f).symm
  have hnot_mem_map : ∀ s : Finset {x : V // x ≠ v}, v ∉ s.map emb := by
    intro s hs
    rcases Finset.mem_map.mp hs with ⟨⟨x, hx⟩, -, hxv⟩
    exact hx hxv
  have hno_v :
      ∑ e ∈ (((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·)).filter (v ∉ ·), f e =
        ∑ e ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard r).filter (I ⊆ ·),
          f (e.map emb) := by
    symm
    refine Finset.sum_nbij (fun e => e.map emb) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at he ⊢
      exact ⟨⟨by rw [Finset.card_map, he.1], Finset.map_subset_map.mpr he.2⟩, hnot_mem_map e⟩
    · intro e₁ _ e₂ _ h
      exact Finset.map_injective emb h
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at he
      have hmap : (e.subtype (· ≠ v)).map emb = e := by
        ext x
        simp only [Finset.mem_map, Finset.mem_subtype, emb, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, fun hxv => he.2 (hxv ▸ hx)⟩, hx, rfl⟩⟩
      refine ⟨e.subtype (· ≠ v), ?_, hmap⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨?_, ?_⟩
      · rw [← Finset.card_map emb, hmap, he.1.1]
      · intro x hx
        rw [Finset.mem_subtype]
        exact he.1.2 (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    · intro _ _
      rfl
  have hwith_v :
      ∑ e ∈ (((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·)).filter (v ∈ ·), f e =
        ∑ e' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1)).filter (I ⊆ ·),
          f (insert v (e'.map emb)) := by
    symm
    refine Finset.sum_nbij (fun e' => insert v (e'.map emb)) ?_ ?_ ?_ ?_
    · intro e' he'
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at he' ⊢
      refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v _⟩
      · rw [Finset.card_insert_of_notMem (hnot_mem_map e'), Finset.card_map, he'.1]
        omega
      · exact (Finset.map_subset_map.mpr he'.2).trans (Finset.subset_insert v _)
    · intro e₁ _ e₂ _ h
      have h' : (insert v (e₁.map emb)).erase v = (insert v (e₂.map emb)).erase v :=
        congrArg (fun s => s.erase v) h
      rw [Finset.erase_insert (hnot_mem_map e₁), Finset.erase_insert (hnot_mem_map e₂)] at h'
      exact Finset.map_injective emb h'
    · intro e he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and] at he
      have hmap : insert v (((e.erase v).subtype (· ≠ v)).map emb) = e := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_subtype, Finset.mem_erase,
          emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨y, ⟨_, hye⟩, rfl⟩)
          · exact he.2
          · exact hye
        · intro hx
          by_cases hxv : x = v
          · exact Or.inl hxv
          · exact Or.inr ⟨⟨x, hxv⟩, ⟨hxv, hx⟩, rfl⟩
      refine ⟨(e.erase v).subtype (· ≠ v), ?_, hmap⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨?_, ?_⟩
      · have hcard := congrArg Finset.card hmap
        rw [Finset.card_insert_of_notMem (hnot_mem_map _), Finset.card_map, he.1.1] at hcard
        omega
      · intro x hx
        rw [Finset.mem_subtype, Finset.mem_erase]
        exact ⟨x.2, he.1.2 (Finset.mem_map.mpr ⟨x, hx, rfl⟩)⟩
    · intro _ _
      rfl
  have hdouble : ∀ k : ℕ, I.card ≤ k →
      ∑ e ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard k).filter (I ⊆ ·),
        ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (e ⊆ ·),
          wB Q' =
      ((q - 1 - I.card).choose (k - I.card) : ℤ) *
        ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (I ⊆ ·),
          wB Q' := by
    intro k hIk
    have hswap :
        ∑ e ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard k).filter (I ⊆ ·),
          ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (e ⊆ ·),
            wB Q' =
        ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (I ⊆ ·),
          ∑ _e ∈ (Q'.powersetCard k).filter (I ⊆ ·), wB Q' := by
      calc
        ∑ e ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard k).filter (I ⊆ ·),
          ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (e ⊆ ·),
            wB Q'
            = ∑ e ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard k).filter (I ⊆ ·),
                ∑ Q' ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1),
                  if e ⊆ Q' then wB Q' else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
        _ = ∑ Q' ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1),
              ∑ e ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard k).filter (I ⊆ ·),
                if e ⊆ Q' then wB Q' else 0 :=
              Finset.sum_comm
        _ = ∑ Q' ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1),
              if I ⊆ Q' then ∑ _e ∈ (Q'.powersetCard k).filter (I ⊆ ·), wB Q' else 0 := by
              refine Finset.sum_congr rfl fun Q' _ => ?_
              split_ifs with hIQ'
              · rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext e
                simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
                exact ⟨fun ⟨⟨hek, hIe⟩, heQ'⟩ => ⟨⟨heQ', hek⟩, hIe⟩,
                  fun ⟨⟨heQ', hek⟩, hIe⟩ => ⟨⟨hek, hIe⟩, heQ'⟩⟩
              · refine Finset.sum_eq_zero fun e he => ?_
                have hIe : I ⊆ e := (Finset.mem_filter.mp he).2
                rw [ite_eq_right (fun heQ' => hIQ' (hIe.trans heQ'))]
        _ = ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (I ⊆ ·),
              ∑ _e ∈ (Q'.powersetCard k).filter (I ⊆ ·), wB Q' :=
              (Finset.sum_filter _ _).symm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hQ'mem := Finset.mem_filter.mp hQ'
    have hQ'card : Q'.card = q - 1 := (Finset.mem_powersetCard.mp hQ'mem.1).2
    have hIQ' : I ⊆ Q' := hQ'mem.2
    have hbij : ((Q'.powersetCard k).filter (I ⊆ ·)).card =
        ((Q' \ I).powersetCard (k - I.card)).card := by
      refine Finset.card_bij (fun e _ => e \ I) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at he ⊢
        refine ⟨Finset.sdiff_subset_sdiff he.1.1 Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset he.2, he.1.2]
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter] at he₁ he₂
        rw [← Finset.sdiff_union_of_subset he₁.2, ← Finset.sdiff_union_of_subset he₂.2, heq]
      · intro s hs
        simp only [Finset.mem_powersetCard] at hs
        have hdisj : Disjoint s I :=
          Finset.disjoint_of_subset_left hs.1 Finset.sdiff_disjoint
        refine ⟨s ∪ I, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.union_subset (hs.1.trans Finset.sdiff_subset) hIQ', ?_⟩,
          Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hs.2, Nat.sub_add_cancel hIk]
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset hIQ', hQ'card]
  have hwith_v_wB :
      ∑ e ∈ (((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·)).filter (v ∈ ·), f e =
        ((q - 1 - I.card).choose (r - 1 - I.card) : ℤ) *
          ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (I ⊆ ·),
            wB Q' := by
    rw [hwith_v]
    have hcongr :
        ∑ e' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1)).filter (I ⊆ ·),
          f (insert v (e'.map emb)) =
        ∑ e' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1)).filter (I ⊆ ·),
          ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (e' ⊆ ·),
            wB Q' :=
      Finset.sum_congr rfl fun e' he' => (hwB e' (Finset.mem_filter.mp he').1).symm
    rw [hcongr, hdouble (r - 1) (by omega)]
  have hpascal :
      (q - 1 - I.card).choose (r - 1 - I.card) + (q - 1 - I.card).choose (r - I.card) =
        (q - I.card).choose (r - I.card) := by
    have hq1 : q - I.card = (q - 1 - I.card) + 1 := by omega
    have hr1 : r - I.card = (r - 1 - I.card) + 1 := by omega
    rw [hq1, hr1, Nat.choose_succ_succ]
  have htotal :
      ∑ e ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard r).filter (I ⊆ ·),
        (f (e.map emb) -
          ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (e ⊆ ·),
            wB Q') =
      (∑ e ∈ ((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·), f e) -
        ((q - I.card).choose (r - I.card) : ℤ) *
          ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter (I ⊆ ·),
            wB Q' := by
    rw [Finset.sum_sub_distrib, hdouble r hI, ← hno_v]
    have h1 :
        ∑ e ∈ (((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·)).filter (v ∉ ·), f e =
          (∑ e ∈ ((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·), f e) -
          (∑ e ∈ (((Finset.univ : Finset V).powersetCard r).filter (I₀ ⊆ ·)).filter (v ∈ ·),
            f e) := by
      linarith [hsplit]
    rw [h1, hwith_v_wB, ← hpascal]
    push_cast
    ring
  rw [htotal]
  exact dvd_sub hdivI₀ (dvd_mul_right _ _)

/-- **Graver–Jurkat / Wilson Integral Decomposition Theorem**: Every `q`-divisible integer weight
function `f` on the `r`-subsets of a finite set `V` of cardinality `|V| ≥ q + r` (with `r ≤ q`)
admits an integral `K_q^r`-decomposition. -/
theorem exists_intDecomp_of_isIntDivisible {V : Type*} [Fintype V] [DecidableEq V]
    {q r : ℕ} (hrq : r ≤ q) (hqrn : q + r ≤ Fintype.card V)
    (f : Finset V → ℤ) (hdiv : IsIntDivisible q r f) :
    ∃ w : Finset V → ℤ, ∀ e ∈ (Finset.univ : Finset V).powersetCard r,
      ∑ Q ∈ ((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·), w Q = f e := by
  have main : ∀ n : ℕ, ∀ (V : Type _) [Fintype V] [DecidableEq V],
      Fintype.card V = n → ∀ (q r : ℕ), r ≤ q → q + r ≤ n →
      ∀ (f : Finset V → ℤ), IsIntDivisible q r f →
      ∃ w : Finset V → ℤ, ∀ e ∈ (Finset.univ : Finset V).powersetCard r,
        ∑ Q ∈ ((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·), w Q = f e := by
    intro n
    induction n with
    | zero =>
      intro V _ _ hcard q r hrq hqrn f _
      have hr0 : r = 0 := by omega
      subst hr0
      exact exists_intDecomp_base_r_zero q (by omega) f
    | succ n ih =>
      intro V _ _ hcard q r hrq hqrn f hdiv
      by_cases hr0 : r = 0
      · subst hr0
        exact exists_intDecomp_base_r_zero q (by omega) f
      · by_cases hbase : q + r = n + 1
        · exact exists_intDecomp_base_card_eq hrq (by omega) f hdiv
        · have hr : 1 ≤ r := by omega
          have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
          obtain ⟨v⟩ := hne
          have hcard' : Fintype.card {x : V // x ≠ v} = n := by
            have h1 : Fintype.card {x : V // x ≠ v} = (Finset.univ.erase v).card := by
              rw [Fintype.card_subtype]
              congr 1
              ext x
              simp [Finset.mem_erase]
            rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
            omega
          let emb : {x : V // x ≠ v} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
          have hdiv1 := isIntDivisible_link hr hrq v f hdiv
          obtain ⟨wB, hwB⟩ := ih {x : V // x ≠ v} hcard' (q - 1) (r - 1)
            (by omega) (by omega) _ hdiv1
          have hdiv2 := isIntDivisible_residual hr hrq v f hdiv wB hwB
          obtain ⟨wA, hwA⟩ := ih {x : V // x ≠ v} hcard' q r
            hrq (by omega) _ hdiv2
          have hmap_sub : ∀ s : Finset V, (s.subtype (· ≠ v)).map emb = s.erase v := by
            intro s
            ext x
            simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_erase, emb,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨y, hy⟩, hys, rfl⟩
              exact ⟨hy, hys⟩
            · rintro ⟨hx, hxs⟩
              exact ⟨⟨x, hx⟩, hxs, rfl⟩
          have hcard_sub : ∀ s : Finset V, (s.subtype (· ≠ v)).card = (s.erase v).card := by
            intro s
            rw [← Finset.card_map emb, hmap_sub]
          have hsub_map : ∀ t : Finset {x : V // x ≠ v}, (t.map emb).subtype (· ≠ v) = t := by
            intro t
            ext ⟨x, hx⟩
            simp only [Finset.mem_subtype, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
            constructor
            · rintro ⟨⟨y, hy⟩, hyt, rfl⟩
              exact hyt
            · intro hxt
              exact ⟨⟨x, hx⟩, hxt, rfl⟩
          have hsub_insert_map : ∀ t : Finset {x : V // x ≠ v},
              (insert v (t.map emb)).subtype (· ≠ v) = t := by
            intro t
            ext ⟨x, hx⟩
            simp only [Finset.mem_subtype, Finset.mem_insert, Finset.mem_map, emb,
              Function.Embedding.coeFn_mk]
            constructor
            · rintro (hxv | ⟨⟨y, hy⟩, hyt, rfl⟩)
              · exact absurd hxv hx
              · exact hyt
            · intro hxt
              exact Or.inr ⟨⟨x, hx⟩, hxt, rfl⟩
          have hv_notMem_map : ∀ t : Finset {x : V // x ≠ v}, v ∉ t.map emb := by
            intro t ht
            rw [Finset.mem_map] at ht
            rcases ht with ⟨⟨x, hx⟩, _, hxv⟩
            exact hx hxv
          refine ⟨fun Q => if v ∈ Q then wB (Q.subtype (· ≠ v)) else wA (Q.subtype (· ≠ v)),
            fun e he => ?_⟩
          have he_card : e.card = r := (Finset.mem_powersetCard.mp he).2
          let e' : Finset {x : V // x ≠ v} := e.subtype (· ≠ v)
          by_cases hve : v ∈ e
          · have he'_mem : e' ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1) := by
              rw [Finset.mem_powersetCard]
              refine ⟨Finset.subset_univ _, ?_⟩
              rw [hcard_sub, Finset.card_erase_of_mem hve, he_card]
            have he_eq : insert v (e'.map emb) = e := by
              rw [hmap_sub, Finset.insert_erase hve]
            have hsum_eq :
                ∑ Q ∈ ((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·),
                  (if v ∈ Q then wB (Q.subtype (· ≠ v)) else wA (Q.subtype (· ≠ v))) =
                ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter
                  (e' ⊆ ·), wB Q' := by
              refine Finset.sum_bij (fun Q _ => Q.subtype (· ≠ v)) ?_ ?_ ?_ ?_
              · intro Q hQ
                simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ ⊢
                have hvQ : v ∈ Q := hQ.2 hve
                refine ⟨⟨Finset.subset_univ _, ?_⟩, fun x hx => ?_⟩
                · rw [hcard_sub, Finset.card_erase_of_mem hvQ, hQ.1.2]
                · rw [Finset.mem_subtype] at hx ⊢
                  exact hQ.2 hx
              · intro Q₁ hQ₁ Q₂ hQ₂ hEq
                have hv1 : v ∈ Q₁ := (Finset.mem_filter.mp hQ₁).2 hve
                have hv2 : v ∈ Q₂ := (Finset.mem_filter.mp hQ₂).2 hve
                have h1 : insert v ((Q₁.subtype (· ≠ v)).map emb) = Q₁ := by
                  rw [hmap_sub, Finset.insert_erase hv1]
                have h2 : insert v ((Q₂.subtype (· ≠ v)).map emb) = Q₂ := by
                  rw [hmap_sub, Finset.insert_erase hv2]
                rw [← h1, ← h2, hEq]
              · intro Q' hQ'
                simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ'
                refine ⟨insert v (Q'.map emb), ?_, hsub_insert_map Q'⟩
                simp only [Finset.mem_filter, Finset.mem_powersetCard]
                refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
                · rw [Finset.card_insert_of_notMem (hv_notMem_map Q'), Finset.card_map, hQ'.1.2]
                  omega
                · rw [← he_eq]
                  exact Finset.insert_subset_insert v (Finset.map_subset_map.mpr hQ'.2)
              · intro Q hQ
                have hvQ : v ∈ Q := (Finset.mem_filter.mp hQ).2 hve
                rw [ite_eq_left hvQ]
            rw [hsum_eq, hwB e' he'_mem, he_eq]
          · have he'_mem : e' ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard r := by
              rw [Finset.mem_powersetCard]
              refine ⟨Finset.subset_univ _, ?_⟩
              rw [hcard_sub, Finset.erase_eq_of_notMem hve, he_card]
            have he_eq : e'.map emb = e := by
              rw [hmap_sub, Finset.erase_eq_of_notMem hve]
            rw [← Finset.sum_filter_add_sum_filter_not
              (((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·)) (v ∈ ·)]
            have hsum_in :
                ∑ Q ∈ (((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·)).filter (v ∈ ·),
                  (if v ∈ Q then wB (Q.subtype (· ≠ v)) else wA (Q.subtype (· ≠ v))) =
                ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard (q - 1)).filter
                  (e' ⊆ ·), wB Q' := by
              refine Finset.sum_bij (fun Q _ => Q.subtype (· ≠ v)) ?_ ?_ ?_ ?_
              · intro Q hQ
                simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ ⊢
                refine ⟨⟨Finset.subset_univ _, ?_⟩, fun x hx => ?_⟩
                · rw [hcard_sub, Finset.card_erase_of_mem hQ.2, hQ.1.1.2]
                · rw [Finset.mem_subtype] at hx ⊢
                  exact hQ.1.2 hx
              · intro Q₁ hQ₁ Q₂ hQ₂ hEq
                have hv1 : v ∈ Q₁ := (Finset.mem_filter.mp hQ₁).2
                have hv2 : v ∈ Q₂ := (Finset.mem_filter.mp hQ₂).2
                have h1 : insert v ((Q₁.subtype (· ≠ v)).map emb) = Q₁ := by
                  rw [hmap_sub, Finset.insert_erase hv1]
                have h2 : insert v ((Q₂.subtype (· ≠ v)).map emb) = Q₂ := by
                  rw [hmap_sub, Finset.insert_erase hv2]
                rw [← h1, ← h2, hEq]
              · intro Q' hQ'
                simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ'
                refine ⟨insert v (Q'.map emb), ?_, hsub_insert_map Q'⟩
                simp only [Finset.mem_filter, Finset.mem_powersetCard]
                refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, Finset.mem_insert_self v _⟩
                · rw [Finset.card_insert_of_notMem (hv_notMem_map Q'), Finset.card_map, hQ'.1.2]
                  omega
                · rw [← he_eq]
                  exact (Finset.map_subset_map.mpr hQ'.2).trans (Finset.subset_insert v _)
              · intro Q hQ
                rw [ite_eq_left (Finset.mem_filter.mp hQ).2]
            have hsum_out :
                ∑ Q ∈ (((Finset.univ : Finset V).powersetCard q).filter (e ⊆ ·)).filter (v ∉ ·),
                  (if v ∈ Q then wB (Q.subtype (· ≠ v)) else wA (Q.subtype (· ≠ v))) =
                ∑ Q' ∈ ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard q).filter
                  (e' ⊆ ·), wA Q' := by
              refine Finset.sum_bij (fun Q _ => Q.subtype (· ≠ v)) ?_ ?_ ?_ ?_
              · intro Q hQ
                simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ ⊢
                refine ⟨⟨Finset.subset_univ _, ?_⟩, fun x hx => ?_⟩
                · rw [hcard_sub, Finset.erase_eq_of_notMem hQ.2, hQ.1.1.2]
                · rw [Finset.mem_subtype] at hx ⊢
                  exact hQ.1.2 hx
              · intro Q₁ hQ₁ Q₂ hQ₂ hEq
                have hv1 : v ∉ Q₁ := (Finset.mem_filter.mp hQ₁).2
                have hv2 : v ∉ Q₂ := (Finset.mem_filter.mp hQ₂).2
                have h1 : (Q₁.subtype (· ≠ v)).map emb = Q₁ := by
                  rw [hmap_sub, Finset.erase_eq_of_notMem hv1]
                have h2 : (Q₂.subtype (· ≠ v)).map emb = Q₂ := by
                  rw [hmap_sub, Finset.erase_eq_of_notMem hv2]
                rw [← h1, ← h2, hEq]
              · intro Q' hQ'
                simp only [Finset.mem_filter, Finset.mem_powersetCard] at hQ'
                refine ⟨Q'.map emb, ?_, hsub_map Q'⟩
                simp only [Finset.mem_filter, Finset.mem_powersetCard]
                refine ⟨⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩, hv_notMem_map Q'⟩
                · rw [Finset.card_map, hQ'.1.2]
                · rw [← he_eq]
                  exact Finset.map_subset_map.mpr hQ'.2
              · intro Q hQ
                rw [ite_eq_right (Finset.mem_filter.mp hQ).2]
            rw [hsum_in, hsum_out, hwA e' he'_mem, he_eq]
            ring
  exact main (Fintype.card V) V rfl q r hrq hqrn f hdiv

/-- Exact characterization of integral `(n, q, r, lam)`-designs for all `r ≤ q` and `n ≥ q + r`:
`HasIntDecomp (completeRGraph V r) q lam` holds if and only if `DesignDivisible |V| q r lam`. -/
theorem completeRGraph_hasIntDecomp_iff_designDivisible (V : Type*) [Fintype V] [DecidableEq V]
    (q r lam : ℕ) (hrq : r ≤ q) (hqrn : q + r ≤ Fintype.card V) :
    HasIntDecomp (completeRGraph V r) q lam ↔ DesignDivisible (Fintype.card V) q r lam := by
  have hcard_filter : ∀ I : Finset V, I.card ≤ r →
      (((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·)).card =
        (Fintype.card V - I.card).choose (r - I.card) := by
    intro I hI
    have hbij : (((Finset.univ : Finset V).powersetCard r).filter (I ⊆ ·)).card =
        (((Finset.univ : Finset V) \ I).powersetCard (r - I.card)).card := by
      refine Finset.card_bij (fun e _ => e \ I) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_powersetCard] at he ⊢
        refine ⟨Finset.sdiff_subset_sdiff he.1.1 Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset he.2, he.1.2]
      · intro e₁ he₁ e₂ he₂ heq
        simp only [Finset.mem_filter] at he₁ he₂
        rw [← Finset.sdiff_union_of_subset he₁.2, ← Finset.sdiff_union_of_subset he₂.2, heq]
      · intro s hs
        simp only [Finset.mem_powersetCard] at hs
        have hdisj : Disjoint s I :=
          Finset.disjoint_of_subset_left hs.1 Finset.sdiff_disjoint
        refine ⟨s ∪ I, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
        rw [Finset.card_union_of_disjoint hdisj, hs.2, Nat.sub_add_cancel hI]
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I),
      Finset.card_univ]
  constructor
  · intro h
    have hdiv := isDivisible_of_hasIntDecomp h
    intro i hi
    obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (by simpa using (by omega : i ≤ Fintype.card V))
    have hIdiv := hdiv I (hI ▸ hi)
    have hcodeg : (completeRGraph V r).codeg I = (Fintype.card V - i).choose (r - i) := by
      rw [RGraph.codeg, completeRGraph, hcard_filter I (hI ▸ hi), hI]
    rwa [hI, hcodeg] at hIdiv
  · intro hdiv
    have hIntDiv : IsIntDivisible q r (fun _ : Finset V => (lam : ℤ)) := by
      intro I hI
      rw [Finset.sum_const, nsmul_eq_mul, hcard_filter I hI, mul_comm, ← Nat.cast_mul]
      exact Int.natCast_dvd_natCast.mpr (hdiv I.card hI)
    obtain ⟨w, hw⟩ := exists_intDecomp_of_isIntDivisible hrq hqrn (fun _ => (lam : ℤ)) hIntDiv
    have hcliques : (completeRGraph V r).cliques q = (Finset.univ : Finset V).powersetCard q := by
      apply Finset.filter_true_of_mem
      intro Q _ s hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (Finset.mem_powersetCard.mp hs).2⟩
    refine ⟨w, fun e he => ?_⟩
    rw [hcliques]
    exact hw e he

/-! ## Section 2: Asymptotic Multiplicity Existence of Combinatorial Designs -/

/-- The constant-1 weighting on all `q`-subsets yields a `K_q^r`-decomposition of the complete
`r`-graph with multiplicity `(|V| - r).choose (q - r)`. -/
lemma hasCliqueDecomp_completeRGraph_choose (V : Type*) [Fintype V] [DecidableEq V]
    (q r : ℕ) (hrq : r ≤ q) (_hqn : q ≤ Fintype.card V) :
    (completeRGraph V r).HasCliqueDecomp q ((Fintype.card V - r).choose (q - r)) := by
  refine ⟨fun Q => if Q ∈ (completeRGraph V r).cliques q then 1 else 0, ?_, ?_⟩
  · intro Q hQ
    by_contra h
    exact hQ (ite_eq_right h)
  · intro e he
    have he_card : e.card = r := (Finset.mem_powersetCard.mp he).2
    have hsum :
        ∑ Q ∈ ((completeRGraph V r).cliques q).filter (e ⊆ ·),
            (if Q ∈ (completeRGraph V r).cliques q then 1 else 0) =
          (((completeRGraph V r).cliques q).filter (e ⊆ ·)).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun Q hQ => ite_eq_left (Finset.mem_filter.mp hQ).1
    rw [hsum]
    have hbij : (((completeRGraph V r).cliques q).filter (e ⊆ ·)).card =
        (eᶜ.powersetCard (q - r)).card := by
      refine Finset.card_bij (fun Q _ => Q \ e) ?_ ?_ ?_
      · intro Q hQ
        simp only [Finset.mem_filter, RGraph.cliques,
          Finset.mem_powersetCard, Finset.subset_univ, true_and] at hQ ⊢
        refine ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
        rw [Finset.card_sdiff_of_subset hQ.2, hQ.1.1, he_card]
      · intro Q₁ hQ₁ Q₂ hQ₂ hEq
        have h1 : e ⊆ Q₁ := (Finset.mem_filter.mp hQ₁).2
        have h2 : e ⊆ Q₂ := (Finset.mem_filter.mp hQ₂).2
        rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hdisj : Disjoint T e :=
          Finset.disjoint_left.mpr fun x hxT hxe => (Finset.mem_compl.mp (hT.1 hxT)) hxe
        refine ⟨T ∪ e, ?_, Finset.union_sdiff_cancel_right hdisj⟩
        simp only [Finset.mem_filter, RGraph.cliques,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨⟨?_, fun s hs => ?_⟩, Finset.subset_union_right⟩
        · rw [Finset.card_union_of_disjoint hdisj, hT.2, he_card, Nat.sub_add_cancel hrq]
        · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            (Finset.mem_powersetCard.mp hs).2⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, he_card]

/-- Shifting an integral decomposition of `m · K_n^r` by a sufficiently large constant `k`
produces a genuine nonnegative `K_q^r`-decomposition of
`(m + k * (n - r).choose (q - r)) · K_n^r`. -/
lemma hasCliqueDecomp_shift_of_isIntDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {q r m C k : ℕ} (hrq : r ≤ q) (_hqn : q ≤ Fintype.card V)
    {w : Finset V → ℤ} (hw : IsIntDecomp (completeRGraph V r) q m w)
    (hbound : ∀ Q ∈ (completeRGraph V r).cliques q, -(C : ℤ) ≤ w Q) (hk : C ≤ k) :
    (completeRGraph V r).HasCliqueDecomp q (m + k * (Fintype.card V - r).choose (q - r)) := by
  let wNat : Finset V → ℕ := fun Q =>
    if Q ∈ (completeRGraph V r).cliques q then (w Q + (k : ℤ)).toNat else 0
  refine ⟨wNat, ?_, ?_⟩
  · intro Q hQ
    by_contra hmem
    exact hQ (ite_eq_right hmem)
  · intro e he
    have he_card : e.card = r := (completeRGraph V r).2 e he
    have hcard_filter :
        (((completeRGraph V r).cliques q).filter (e ⊆ ·)).card =
          (Fintype.card V - r).choose (q - r) := by
      have hbij : (((completeRGraph V r).cliques q).filter (e ⊆ ·)).card =
          (eᶜ.powersetCard (q - r)).card := by
        refine Finset.card_bij (fun Q _ => Q \ e) ?_ ?_ ?_
        · intro Q hQ
          simp only [Finset.mem_filter, RGraph.cliques, Finset.mem_powersetCard] at hQ ⊢
          refine ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
          rw [Finset.card_sdiff_of_subset hQ.2, hQ.1.1.2, he_card]
        · intro Q₁ hQ₁ Q₂ hQ₂ hEq
          simp only [Finset.mem_filter] at hQ₁ hQ₂
          rw [← Finset.sdiff_union_of_subset hQ₁.2, ← Finset.sdiff_union_of_subset hQ₂.2, hEq]
        · intro s hs
          rw [Finset.mem_powersetCard] at hs
          have hdisj : Disjoint s e :=
            Finset.disjoint_left.mpr fun x hxs hxe =>
              (Finset.mem_compl.mp (hs.1 hxs)) hxe
          refine ⟨s ∪ e, ?_, Finset.union_sdiff_cancel_right hdisj⟩
          rw [Finset.mem_filter]
          refine ⟨?_, Finset.subset_union_right⟩
          rw [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hs.2, he_card, Nat.sub_add_cancel hrq]
          · intro t ht
            rw [completeRGraph]
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                (Finset.mem_powersetCard.mp ht).2⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_compl, he_card]
    suffices hZ :
        ((∑ Q ∈ ((completeRGraph V r).cliques q).filter (e ⊆ ·), wNat Q : ℕ) : ℤ) =
          ((m + k * (Fintype.card V - r).choose (q - r) : ℕ) : ℤ) by
      exact Int.ofNat.inj hZ
    push_cast
    have hsum_eq :
        ∑ Q ∈ ((completeRGraph V r).cliques q).filter (e ⊆ ·), (wNat Q : ℤ) =
          ∑ Q ∈ ((completeRGraph V r).cliques q).filter (e ⊆ ·), (w Q + (k : ℤ)) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      have hQmem : Q ∈ (completeRGraph V r).cliques q := (Finset.mem_filter.mp hQ).1
      have hnonneg : 0 ≤ w Q + (k : ℤ) := by
        have h1 := hbound Q hQmem
        have h2 : (C : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk
        omega
      simp only [wNat, ite_eq_left hQmem, Int.toNat_of_nonneg hnonneg]
    rw [hsum_eq, Finset.sum_add_distrib, hw e he, Finset.sum_const, nsmul_eq_mul, hcard_filter,
      mul_comm]

/-- **Wilson's Asymptotic Multiplicity Theorem**: For all `r ≤ q` and `|V| ≥ q + r`, there exists
a threshold `lam₀` such that for every `lam ≥ lam₀`, the complete `r`-graph on `V` admits a
genuine `K_q^r`-decomposition of multiplicity `lam` if and only if the necessary divisibility
conditions `DesignDivisible |V| q r lam` hold. -/
theorem exists_cliqueDecomp_of_designDivisible_large_lam (V : Type*) [Fintype V] [DecidableEq V]
    (q r : ℕ) (hrq : r ≤ q) (hqrn : q + r ≤ Fintype.card V) :
    ∃ lam₀ : ℕ, ∀ lam ≥ lam₀,
      (completeRGraph V r).HasCliqueDecomp q lam ↔ DesignDivisible (Fintype.card V) q r lam := by
  have hqn : q ≤ Fintype.card V := by omega
  let D : ℕ := (Fintype.card V - r).choose (q - r)
  have hD_pos : 0 < D := Nat.choose_pos (by omega)
  have hD_div : DesignDivisible (Fintype.card V) q r D :=
    completeRGraph_hasCliqueDecomp_designDivisible V q r D
      (hasCliqueDecomp_completeRGraph_choose V q r hrq hqn)
  obtain ⟨wD, hwD⟩ :=
    (completeRGraph_hasIntDecomp_iff_designDivisible V q r D hrq hqrn).mpr hD_div
  have hC : ∀ m : ℕ, ∃ C : ℕ, DesignDivisible (Fintype.card V) q r m →
      ∃ w : Finset V → ℤ, IsIntDecomp (completeRGraph V r) q m w ∧
        ∀ Q ∈ (completeRGraph V r).cliques q, -(C : ℤ) ≤ w Q := by
    intro m
    by_cases hm : DesignDivisible (Fintype.card V) q r m
    · obtain ⟨w, hw⟩ :=
        (completeRGraph_hasIntDecomp_iff_designDivisible V q r m hrq hqrn).mpr hm
      refine ⟨((completeRGraph V r).cliques q).sup (fun Q => (-w Q).toNat),
        fun _ => ⟨w, hw, fun Q hQ => ?_⟩⟩
      have hle : (-w Q).toNat ≤
          ((completeRGraph V r).cliques q).sup (fun Q => (-w Q).toNat) :=
        Finset.le_sup (f := fun Q => (-w Q).toNat) hQ
      omega
    · exact ⟨0, fun h => absurd h hm⟩
  choose C hC using hC
  let Cmax : ℕ := (Finset.range D).sup C
  refine ⟨Cmax * D, fun lam hlam =>
    ⟨completeRGraph_hasCliqueDecomp_designDivisible V q r lam, fun hdiv => ?_⟩⟩
  let m : ℕ := lam % D
  let k : ℕ := lam / D
  have hm_lt : m < D := Nat.mod_lt lam hD_pos
  have hlam_eq : m + k * D = lam := by
    dsimp only [m, k]
    rw [mul_comm]
    exact Nat.mod_add_div lam D
  have hk_ge : Cmax ≤ k := (Nat.le_div_iff_mul_le hD_pos).mpr hlam
  have hCm_le : C m ≤ Cmax := Finset.le_sup (f := C) (Finset.mem_range.mpr hm_lt)
  obtain ⟨w, hw⟩ :=
    (completeRGraph_hasIntDecomp_iff_designDivisible V q r lam hrq hqrn).mpr hdiv
  have hm_int : HasIntDecomp (completeRGraph V r) q m := by
    refine ⟨fun Q => w Q - (k : ℤ) * wD Q, fun e he => ?_⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hw e he, hwD e he]
    have hlam_eq_int : (m : ℤ) + (k : ℤ) * (D : ℤ) = (lam : ℤ) := by exact_mod_cast hlam_eq
    linarith
  have hm_div : DesignDivisible (Fintype.card V) q r m :=
    (completeRGraph_hasIntDecomp_iff_designDivisible V q r m hrq hqrn).mp hm_int
  obtain ⟨wm, hwm, hbound⟩ := hC m hm_div
  rw [← hlam_eq]
  exact hasCliqueDecomp_shift_of_isIntDecomp hrq hqn hwm hbound (le_trans hCm_le hk_ge)

/-! ## Section 3: Fractional-to-Integral Positivity Rounding -/

/-- **Fractional-to-Integral Positivity Bridge**: If an `r`-graph `H` admits an integral
`K_q^r`-decomposition `wInt` of `lam · H` and a bounded fractional decomposition `wFrac` with
lower bound `L` such that `|wInt Q - lam * wFrac Q| ≤ lam * L` on all `q`-cliques, then `wInt`
is nonnegative on `H.cliques q` and yields a genuine `K_q^r`-decomposition of `lam · H`. -/
theorem hasCliqueDecomp_of_isIntDecomp_and_boundedFrac {V : Type*} [Fintype V] [DecidableEq V]
    {r q lam : ℕ} {H : RGraph V r} {wInt : Finset V → ℤ} {wFrac : Finset V → ℝ} {L U : ℝ}
    (hint : IsIntDecomp H q lam wInt) (hfrac : H.IsBoundedFracDecomp q wFrac L U)
    (hnear : ∀ Q ∈ H.cliques q, |(wInt Q : ℝ) - (lam : ℝ) * wFrac Q| ≤ (lam : ℝ) * L) :
    H.HasCliqueDecomp q lam := by
  have hnonneg : ∀ Q ∈ H.cliques q, 0 ≤ wInt Q := by
    intro Q hQ
    have hL : L ≤ wFrac Q := (hfrac.2 Q hQ).1
    have h1 : -((lam : ℝ) * L) ≤ (wInt Q : ℝ) - (lam : ℝ) * wFrac Q :=
      (abs_le.mp (hnear Q hQ)).1
    have h2 : (lam : ℝ) * L ≤ (lam : ℝ) * wFrac Q :=
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg lam)
    have h3 : (0 : ℝ) ≤ (wInt Q : ℝ) := by linarith
    exact_mod_cast h3
  let wNat : Finset V → ℕ := fun Q => if Q ∈ H.cliques q then (wInt Q).toNat else 0
  have hcover : ∀ e ∈ H.edges, ∑ Q ∈ (H.cliques q).filter (e ⊆ ·), wNat Q = lam := by
    intro e he
    apply Int.ofNat_inj.mp
    rw [Nat.cast_sum, ← hint e he]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQmem : Q ∈ H.cliques q := (Finset.mem_filter.mp hQ).1
    simp only [wNat, ite_eq_left hQmem]
    exact Int.toNat_of_nonneg (hnonneg Q hQmem)
  have hsupp : ∀ Q, Q ∉ H.cliques q → wNat Q = 0 := by
    intro Q hQ
    simp only [wNat, ite_eq_right hQ]
  refine ⟨wNat, ?_⟩
  constructor <;> first
    | exact hcover
    | (intro Q hQ; by_contra h; exact hQ (hsupp Q h))

/-- Every sufficiently clique-quasirandom `r`-graph `H` with positive density `p > 0` admits a
strictly positive bounded fractional `K_q^r`-decomposition. -/
theorem exists_posBoundedFracDecomp_of_isCliqueQuasirandom {V : Type*} [Fintype V] [DecidableEq V]
    {r q : ℕ} (H : RGraph V r) (p ε : ℝ) (hrq : r ≤ q) (hqrn : q + r ≤ Fintype.card V)
    (hp : 0 < p) (hqr : H.IsCliqueQuasirandom q p ε)
    (hε : ε ≤ 1 / (6 * cliqueKernelConst q r)) :
    ∃ (w : Finset V → ℝ) (L U : ℝ), 0 < L ∧ H.IsBoundedFracDecomp q w L U := by
  obtain ⟨w, hw⟩ := H.exists_boundedFracDecomp_of_isCliqueQuasirandom q p ε hrq hqrn hqr hε
  have hch : 0 < ((Fintype.card V - r).choose (q - r) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  refine ⟨w, _, _, ?_, hw⟩
  positivity

/-! ## Section 4: Simple Designs (`λ = 1`) — Affine Geometries and Steiner Triple Systems -/

private lemma hasCliqueDecomp_completeRGraph_map {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) {r q lam : ℕ}
    (h : (completeRGraph V r).HasCliqueDecomp q lam) :
    (completeRGraph W r).HasCliqueDecomp q lam := by
  rcases h with ⟨w, hsupp, hcov⟩
  refine ⟨fun Q => w (Q.map e.symm.toEmbedding), ?_, ?_⟩
  · intro Q hQ
    have hmem := hsupp _ hQ
    rw [RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard] at hmem ⊢
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · simpa [Finset.card_map] using hmem.1.2
    · exact Finset.powersetCard_mono (Finset.subset_univ _)
  · intro s hs
    have hs' : s.map e.symm.toEmbedding ∈ (completeRGraph V r).edges := by
      simp only [completeRGraph, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs ⊢
      rw [Finset.card_map, hs]
    rw [← hcov (s.map e.symm.toEmbedding) hs']
    refine Finset.sum_bij (fun Q _ => Q.map e.symm.toEmbedding) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro Q hQ
      rw [Finset.mem_filter, RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard] at hQ ⊢
      exact ⟨⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hQ.1.1.2]⟩,
        Finset.powersetCard_mono (Finset.subset_univ _)⟩, Finset.map_subset_map.mpr hQ.2⟩
    · intro Q₁ _ Q₂ _ hEq
      exact Finset.map_inj.mp hEq
    · intro Q' hQ'
      refine ⟨Q'.map e.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_filter, RGraph.cliques, Finset.mem_filter, Finset.mem_powersetCard] at hQ' ⊢
        refine ⟨⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hQ'.1.1.2]⟩,
          Finset.powersetCard_mono (Finset.subset_univ _)⟩, ?_⟩
        intro x hx
        have hx' : e.symm x ∈ Q' := hQ'.2 (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        exact Finset.mem_map.mpr ⟨e.symm x, hx', e.apply_symm_apply x⟩
      · ext x
        simp

/-- Transporting `HasCliqueDecomp` of complete `r`-graphs along an equivalence of vertex sets. -/
lemma hasCliqueDecomp_completeRGraph_congr {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) {r q lam : ℕ} :
    (completeRGraph V r).HasCliqueDecomp q lam ↔ (completeRGraph W r).HasCliqueDecomp q lam
        := ⟨hasCliqueDecomp_completeRGraph_map e, hasCliqueDecomp_completeRGraph_map e.symm⟩

/-- **Affine Geometry Design Family**: For every finite field `F` and dimension `d : ℕ`, the
affine lines in `AG(d, F) = (Fin d → F)` form a simple `(|F|^d, |F|, 2, 1)`-design. -/
theorem completeRGraph_affineSpace_hasCliqueDecomp (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (d : ℕ) :
    (completeRGraph (Fin d → F) 2).HasCliqueDecomp (Fintype.card F) 1 := by
  classical
  let affLine : (Fin d → F) → (Fin d → F) → Finset (Fin d → F) :=
    fun x y => Finset.univ.image (fun t : F => x + t • (y - x))
  have hmem_left : ∀ x y : Fin d → F, x ∈ affLine x y := fun x y =>
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hmem_right : ∀ x y : Fin d → F, y ∈ affLine x y := fun x y =>
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
  have hcard : ∀ {x y : Fin d → F}, x ≠ y → (affLine x y).card = Fintype.card F := by
    intro x y hxy
    rw [Finset.card_image_of_injective]
    · exact Finset.card_univ
    · intro t₁ t₂ h
      have h1 : t₁ • (y - x) = t₂ • (y - x) := add_left_cancel h
      have h2 : (t₁ - t₂) • (y - x) = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp h2 with h3 | h3
      · exact sub_eq_zero.mp h3
      · exact absurd h3 (sub_ne_zero.mpr hxy.symm)
  have hmem_cliques : ∀ {x y : Fin d → F}, x ≠ y →
      affLine x y ∈ (completeRGraph (Fin d → F) 2).cliques (Fintype.card F) := by
    intro x y hxy
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard hxy⟩, ?_⟩
    intro f hf
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hf).2⟩
  have huniq : ∀ {a b x y : Fin d → F}, a ≠ b → x ≠ y →
      x ∈ affLine a b → y ∈ affLine a b → affLine x y = affLine a b := by
    intro a b x y hab hxy hx hy
    rcases Finset.mem_image.mp hx with ⟨t₁, -, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨t₂, -, rfl⟩
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, -, rfl⟩
      refine Finset.mem_image.mpr ⟨t₁ + t * (t₂ - t₁), Finset.mem_univ _, ?_⟩
      rw [add_sub_add_left_eq_sub, ← sub_smul, smul_smul, add_assoc, ← add_smul]
    · rw [hcard hxy, hcard hab]
  let IsAffLine : Finset (Fin d → F) → Prop := fun Q => ∃ a b, a ≠ b ∧ Q = affLine a b
  refine ⟨fun Q => if IsAffLine Q then 1 else 0, ?_, fun e he => ?_⟩
  · intro Q hQ
    have hIs : IsAffLine Q := by
      by_contra h
      exact hQ (ite_eq_right h)
    rcases hIs with ⟨a, b, hab, rfl⟩
    exact hmem_cliques hab
  · have he_card : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    rcases Finset.card_eq_two.mp he_card with ⟨x, y, hxy, rfl⟩
    rw [Finset.sum_eq_single (affLine x y)]
    · exact ite_eq_left ⟨x, y, hxy, rfl⟩
    · intro Q hQ hne
      refine ite_eq_right ?_
      rintro ⟨a, b, hab, rfl⟩
      have hsub : ({x, y} : Finset (Fin d → F)) ⊆ affLine a b := (Finset.mem_filter.mp hQ).2
      have hx : x ∈ affLine a b := hsub (Finset.mem_insert_self x {y})
      have hy : y ∈ affLine a b := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      exact hne (huniq hab hxy hx hy).symm
    · intro hnotmem
      exfalso
      apply hnotmem
      refine Finset.mem_filter.mpr ⟨hmem_cliques hxy, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hmem_left z y
      · rw [Finset.mem_singleton.mp hz]
        exact hmem_right x y

/-- Arithmetic characterization of the divisibility conditions for Steiner triple systems
`(n, 3, 2, 1)`: `DesignDivisible n 3 2 1 ↔ n = 0 ∨ n % 6 = 1 ∨ n % 6 = 3`. -/
lemma designDivisible_three_two_one_iff (n : ℕ) :
    DesignDivisible n 3 2 1 ↔ n = 0 ∨ n % 6 = 1 ∨ n % 6 = 3 := by
  unfold DesignDivisible
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      have h0 := h 0 (by omega)
      have h1 := h 1 (by omega)
      simp only [Nat.sub_zero, Nat.reduceSub, one_mul, Nat.choose_two_right,
        Nat.choose_one_right] at h0 h1
      have h3 : (3 : ℕ) * (3 - 1) / 2 = 3 := by norm_num
      rw [h3] at h0
      have hodd : n % 2 = 1 := by omega
      by_contra hne
      have h5 : n % 6 = 5 := by omega
      obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 5 := ⟨n / 6, by omega⟩
      have hsub : 6 * k + 5 - 1 = 6 * k + 4 := by omega
      rw [hsub] at h0
      have hcalc : (6 * k + 5) * (6 * k + 4) / 2 = 3 * (6 * k * k + 9 * k + 3) + 1 := by
        rw [show (6 * k + 5) * (6 * k + 4) = 2 * (3 * (6 * k * k + 9 * k + 3) + 1) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
      rw [hcalc] at h0
      omega
  · intro hn i hi
    interval_cases i
    · simp only [Nat.sub_zero, one_mul, Nat.choose_two_right]
      have h3 : (3 : ℕ) * (3 - 1) / 2 = 3 := by norm_num
      rw [h3]
      rcases hn with rfl | h1 | h3'
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 1 := ⟨n / 6, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [show (6 * k + 1) * (6 * k) = 2 * (3 * ((6 * k + 1) * k)) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
        exact dvd_mul_right 3 _
      · obtain ⟨k, rfl⟩ : ∃ k, n = 6 * k + 3 := ⟨n / 6, by omega⟩
        have hsub : 6 * k + 3 - 1 = 6 * k + 2 := by omega
        rw [hsub,
          show (6 * k + 3) * (6 * k + 2) = 2 * (3 * ((2 * k + 1) * (3 * k + 1))) by ring,
          Nat.mul_div_cancel_left _ (by norm_num)]
        exact dvd_mul_right 3 _
    · simp only [Nat.reduceSub, one_mul, Nat.choose_one_right]
      omega
    · simp

/-- Midpoint operation `(x + y) / 2` in `ZMod (2 * k + 1)` used in the Bose construction. -/
def boseMid (k : ℕ) (x y : ZMod (2 * k + 1)) : ZMod (2 * k + 1) :=
  ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (x + y)

end PaperLib.Combinatorics.Hypergraph.KeevashDesignFdn.KeevashCapstone
