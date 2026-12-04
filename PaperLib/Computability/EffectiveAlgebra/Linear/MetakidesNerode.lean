/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.EffectiveAlgebra.Linear.Dependence
public import PaperLib.Computability.EffectiveAlgebra.Polynomial.Basic

import PaperLib.Computability.EffectiveAlgebra.Congruence
import PaperLib.Computability.EffectiveAlgebra.Linear.Steinitz
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import TauCeti.Computability.RE

/-!
# Polynomial Space Dependence Algorithm and the Metakides--Nerode Counterexample

Effective linear dependence in univariate polynomial spaces `D[X]` over computable division rings,
the Metakides--Nerode Mal'cev quotient `ℚ[X] ⧸ W_g` whose finite linear dependence problem is
many-one equivalent to `Set.range g`, and the resulting infinite-dimensional `Denumerable`
computable `ℚ`-vector space without a dependence algorithm or computable basis.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Polynomial.instHasDependenceAlgorithm`: dependence algorithm on the univariate
  polynomial space `D[X]` over any computable division ring `D`.
* `PaperLib.Polynomial.metakidesNerodeSubspace`: the `ℚ`-subspace `W_g ≤ ℚ[X]` spanned by
  `{X^(4 g(k)) - (k + 1) X^(4 g(k) + 2) | k : ℕ}`.
* `PaperLib.Polynomial.MetakidesNerodeSpace`: the quotient `ℚ`-vector space
  `V_g = ℚ[X] ⧸ metakidesNerodeSubspace g`.
* `PaperLib.Polynomial.metakidesNerodeDenumerable`: canonical Mal'cev `Denumerable` encoding of
  `MetakidesNerodeSpace g` for injective computable `g : ℕ → ℕ`.

## Main results

* `PaperLib.Polynomial.computablePred_mem_metakidesNerodeSubspace`: for injective computable
  `g : ℕ → ℕ`, membership in `metakidesNerodeSubspace g` is computable.
* `PaperLib.Polynomial.linearIndependent_odd_powers_metakidesNerodeSpace`,
  `PaperLib.Polynomial.not_finite_metakidesNerodeSpace`,
  `PaperLib.Polynomial.infinite_metakidesNerodeSpace`: infinite dimensionality and cardinality of
  `MetakidesNerodeSpace g`.
* `PaperLib.Polynomial.isComputableModule_metakidesNerodeSpace`,
  `PaperLib.Polynomial.computable_mkQ_metakidesNerodeSpace`: computable `ℚ`-vector space structure
  and computable quotient projection on `MetakidesNerodeSpace g`.
* `PaperLib.Polynomial.isLinearDependent_pair_metakidesNerodeSpace_iff`: two-vector linear
  dependence reduction `[mkQ (X^(4n)), mkQ (X^(4n + 2))]` iff `n ∈ Set.range g`.
* `PaperLib.Polynomial.hasDependenceAlgorithm_metakidesNerodeSpace_iff`: `MetakidesNerodeSpace g`
  has a `ℚ`-dependence algorithm iff `Set.range g` is computable.
* `PaperLib.Polynomial.exists_denumerable_computable_vectorSpace_not_hasDependenceAlgorithm`:
  existence of an infinite-dimensional `Denumerable` computable `ℚ`-vector space with neither a
  dependence algorithm nor a computable basis.

## References

* G. Metakides and A. Nerode, *Recursively enumerable vector spaces*, Annals of Mathematical
  Logic **11** (1977), 147–171, doi:10.1016/0003-4843(77)90015-8.
* A. Fröhlich and J. C. Shepherdson, *Effective procedures in field theory*, Philosophical
  Transactions of the Royal Society of London, Series A **248** (1956), 407–432,
  doi:10.1098/rsta.1956.0003.
* R. A. Shore, *Controlling the dependence degree of a recursively enumerable vector space*,
  Journal of Symbolic Logic **43** (1978), 13–22, doi:10.2307/2271945.
* I. Kalantari and A. Retzlaff, *Maximal vector spaces under automorphisms of the lattice of
  recursively enumerable vector spaces*, Journal of Symbolic Logic **42** (1977), 481–491,
  doi:10.2307/2271869.
* C. J. Ash and J. Knight, *Computable Structures and the Hyperarithmetical Hierarchy*,
  Studies in Logic and the Foundations of Mathematics **144**, Elsevier, 2000,
  doi:10.1016/s0049-237x(00)x8001-9.

## Tags

effective algebra, computable vector space, dependence algorithm, Metakides-Nerode, Mal'cev
quotient, polynomial ring
-/

public section

open Polynomial

namespace PaperLib.Polynomial

/-! ### Polynomial Space Dependence Algorithm -/

private lemma linearIndependent_X_pow {D : Type*} [DivisionRing D] :
    LinearIndependent D (fun n : ℕ ↦ (X : D[X]) ^ n) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hci := congrArg (fun p : D[X] ↦ p.coeff i) hc
  simpa [finsetSum_coeff, coeff_X_pow, hi] using hci

/-- Over any computable division ring `D` (and in particular over any computable field `K` such as
`ℚ`), the polynomial space `D[X]` possesses a dependence algorithm over `D`. -/
instance instHasDependenceAlgorithm {D : Type*} [Primcodable D] [DivisionRing D]
    [IsComputableRing D] : Module.HasDependenceAlgorithm D D[X] := by
  let B : Set D[X] := Set.range (fun n : ℕ ↦ (X : D[X]) ^ n)
  have hB_mem : ∀ p : D[X], p ∈ B ↔ p = monomial p.natDegree (1 : D) := fun p ↦ by
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨n, rfl⟩
      rw [natDegree_X_pow, ← C_mul_X_pow_eq_monomial, map_one, one_mul]
    · rw [← C_mul_X_pow_eq_monomial, map_one, one_mul] at hp
      exact ⟨p.natDegree, hp.symm⟩
  have hB_comp : ComputablePred (· ∈ B) :=
    (Computable.id.computablePred_eq
      (computable₂_monomial.comp computable_natDegree (Computable.const (1 : D)))).of_eq
      fun p ↦ (hB_mem p).symm
  have hB_span : Submodule.span D B = ⊤ := by
    rw [eq_top_iff]; intro p _
    rw [p.as_sum_range_C_mul_X_pow]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  have hB_li : LinearIndepOn D id B := by
    have hinj : Function.Injective (fun b : B ↦ b.1.natDegree) := fun b₁ b₂ hdeg ↦ by
      obtain ⟨n₁, hn₁⟩ := b₁.2; obtain ⟨n₂, hn₂⟩ := b₂.2
      dsimp only at hdeg hn₁ hn₂
      rw [← hn₁, ← hn₂, natDegree_X_pow, natDegree_X_pow] at hdeg
      exact Subtype.ext (by rw [← hn₁, ← hn₂, hdeg])
    have heq : (id ∘ Subtype.val : B → D[X]) =
        (fun n : ℕ ↦ (X : D[X]) ^ n) ∘ (fun b : B ↦ b.1.natDegree) := by
      ext ⟨p, n, rfl⟩; simp
    change LinearIndependent D (id ∘ Subtype.val : B → D[X])
    rw [heq]
    exact linearIndependent_X_pow.comp _ hinj
  exact Module.IsComputableBasis.hasDependenceAlgorithm
    (Module.isComputableBasis_iff.mpr ⟨hB_comp, hB_span, hB_li⟩)

/-! ### The Metakides--Nerode Quotient Space and Counterexample -/

section MetakidesNerode

/-- The Metakides--Nerode `ℚ`-subspace `W_g ≤ ℚ[X]` spanned by
`{X^(4 g(k)) - (k + 1) X^(4 g(k) + 2) | k : ℕ}`. -/
noncomputable def metakidesNerodeSubspace (g : ℕ → ℕ) : Submodule ℚ ℚ[X] :=
  Submodule.span ℚ (Set.range fun k : ℕ ↦
    (X : ℚ[X]) ^ (4 * g k) - ((k : ℚ) + 1) • (X : ℚ[X]) ^ (4 * g k + 2))

/-- Each defining generator `X^(4 g(k)) - (k + 1) X^(4 g(k) + 2)` belongs to
`PaperLib.Polynomial.metakidesNerodeSubspace g`. -/
@[simp] theorem sub_smul_mem_metakidesNerodeSubspace (g : ℕ → ℕ) (k : ℕ) :
    (X : ℚ[X]) ^ (4 * g k) - ((k : ℚ) + 1) • (X : ℚ[X]) ^ (4 * g k + 2) ∈
      metakidesNerodeSubspace g :=
  Submodule.subset_span ⟨k, rfl⟩

/-- The Metakides--Nerode quotient `ℚ`-vector space `V_g = ℚ[X] ⧸ W_g`. -/
abbrev MetakidesNerodeSpace (g : ℕ → ℕ) : Type := ℚ[X] ⧸ metakidesNerodeSubspace g

private def mnBlockRel (g : ℕ → ℕ) (f : ℚ[X]) (m : ℕ) : Prop :=
  f.coeff (4 * m + 1) = 0 ∧ f.coeff (4 * m + 3) = 0 ∧
    (∀ k : ℕ, g k = m → f.coeff (4 * m + 2) + ((k : ℚ) + 1) * f.coeff (4 * m) = 0) ∧
    (m ∉ Set.range g → f.coeff (4 * m) = 0 ∧ f.coeff (4 * m + 2) = 0)

private lemma mem_metakidesNerodeSubspace_iff {g : ℕ → ℕ} (hg : Function.Injective g) (f : ℚ[X]) :
    f ∈ metakidesNerodeSubspace g ↔ ∀ m : ℕ, mnBlockRel g f m := by
  -- Step 1: Collect polynomials satisfying all four-exponent block relations into a subspace `M`.
  let M : Submodule ℚ ℚ[X] :=
    { carrier := {p | ∀ m : ℕ, mnBlockRel g p m}
      zero_mem' := fun _ ↦ ⟨by simp, by simp, fun _ _ ↦ by simp, fun _ ↦ ⟨by simp, by simp⟩⟩
      add_mem' := fun {p q} hp hq m ↦ by
        obtain ⟨h1, h3, hk, hnr⟩ := hp m
        obtain ⟨q1, q3, qk, qnr⟩ := hq m
        refine ⟨by simp [h1, q1], by simp [h3, q3], fun k hgm ↦ ?_, fun hm ↦ ?_⟩
        · have := hk k hgm; have := qk k hgm; simp only [coeff_add]; linarith
        · simp [(hnr hm).1, (hnr hm).2, (qnr hm).1, (qnr hm).2]
      smul_mem' := fun r p hp m ↦ by
        obtain ⟨h1, h3, hk, hnr⟩ := hp m
        refine ⟨by simp [h1], by simp [h3], fun k hgm ↦ ?_, fun hm ↦ ?_⟩
        · have hkm := hk k hgm; simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
          calc r * p.coeff (4 * m + 2) + ((k : ℚ) + 1) * (r * p.coeff (4 * m))
              = r * (p.coeff (4 * m + 2) + ((k : ℚ) + 1) * p.coeff (4 * m)) := by ring
            _ = 0 := by rw [hkm, mul_zero]
        · simp [(hnr hm).1, (hnr hm).2] }
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · -- Step 2: Every defining generator lies in `M` by injectivity of `g`, so `W_g ≤ M`.
    have hsub : Set.range (fun k : ℕ ↦
        (X : ℚ[X]) ^ (4 * g k) - ((k : ℚ) + 1) • (X : ℚ[X]) ^ (4 * g k + 2)) ⊆ (M : Set ℚ[X]) := by
      rintro _ ⟨k, rfl⟩ m
      have hc : ∀ d,
          ((X : ℚ[X]) ^ (4 * g k) - ((k : ℚ) + 1) • (X : ℚ[X]) ^ (4 * g k + 2)).coeff d =
            (if d = 4 * g k then 1 else 0) - ((k : ℚ) + 1) * (if d = 4 * g k + 2 then 1 else 0) :=
        fun d ↦ by simp [coeff_X_pow]
      refine ⟨by rw [hc]; split_ifs <;> first | omega | simp,
        by rw [hc]; split_ifs <;> first | omega | simp, fun j hj ↦ ?_, fun hm ↦ ?_⟩
      · subst hj
        by_cases hjk : j = k
        · subst hjk; rw [hc, hc]; split_ifs <;> first | omega | ring
        · have hne : g j ≠ g k := fun h ↦ hjk (hg h)
          rw [hc, hc]; split_ifs <;> first | omega | simp
      · have hne : m ≠ g k := fun h ↦ hm ⟨k, h.symm⟩
        exact ⟨by rw [hc]; split_ifs <;> first | omega | simp,
          by rw [hc]; split_ifs <;> first | omega | simp⟩
    exact (Submodule.span_le.mpr hsub) hf
  · -- Step 3: Decompose `f ∈ M` into its four-exponent blocks; each block is a generator multiple.
    have hsum : f = ∑ m ∈ Finset.range (natDegree f / 4 + 1),
        (f.coeff (4 * m) • (X : ℚ[X]) ^ (4 * m) +
         f.coeff (4 * m + 1) • (X : ℚ[X]) ^ (4 * m + 1) +
         f.coeff (4 * m + 2) • (X : ℚ[X]) ^ (4 * m + 2) +
         f.coeff (4 * m + 3) • (X : ℚ[X]) ^ (4 * m + 3)) := by
      ext d
      simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul,
        mul_ite, mul_one, mul_zero, coeff_add]
      by_cases hlt : d / 4 < natDegree f / 4 + 1
      · rw [Finset.sum_eq_single (d / 4)]
        · rcases (show d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 by omega) with
            h0 | h1 | h2 | h3 <;>
            { split_ifs <;> try omega
              simp only [zero_add, add_zero]; exact congrArg f.coeff (by omega) }
        · intro b _ hb; split_ifs <;> first | omega | simp
        · intro hnot; exact (hnot (Finset.mem_range.mpr hlt)).elim
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
        have hbr : b < natDegree f / 4 + 1 := Finset.mem_range.mp hb
        split_ifs <;> first | omega | simp
    rw [hsum]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    obtain ⟨h1, h3, hk, hnr⟩ := hf m
    rw [h1, h3, zero_smul, zero_smul, add_zero, add_zero]
    by_cases hm : m ∈ Set.range g
    · obtain ⟨k, hgk⟩ := hm
      have h2 : f.coeff (4 * m + 2) = -(((k : ℚ) + 1) * f.coeff (4 * m)) := by linarith [hk k hgk]
      have hgen := sub_smul_mem_metakidesNerodeSubspace g k
      convert Submodule.smul_mem _ (f.coeff (4 * m)) hgen using 1
      rw [hgk, h2, smul_sub, smul_smul]; module
    · rw [(hnr hm).1, (hnr hm).2, zero_smul, zero_smul, add_zero]; exact Submodule.zero_mem _

/-- For any injective computable `g : ℕ → ℕ`, `metakidesNerodeSubspace g` is a computable subspace
of `ℚ[X]`. -/
theorem computablePred_mem_metakidesNerodeSubspace {g : ℕ → ℕ} (hg_inj : Function.Injective g)
    (hg_comp : Computable g) : ComputablePred (· ∈ metakidesNerodeSubspace g) := by
  -- Step 1: Build the computable candidate-index extractor `kCand` and block predicate `hblk`.
  let kCand : ℚ[X] × ℕ → ℕ := fun p ↦
    ((-p.1.coeff (4 * p.2 + 2) / p.1.coeff (4 * p.2)).num.natAbs) - 1
  have hc4 : ∀ r : ℕ, Computable fun p : ℚ[X] × ℕ ↦ p.1.coeff (4 * p.2 + r) := fun r ↦
    computable₂_coeff.comp Computable.fst
      (((Computable.const 4).mul Computable.snd).add (Computable.const r))
  have hrat : Computable fun p : ℚ[X] × ℕ ↦ -p.1.coeff (4 * p.2 + 2) / p.1.coeff (4 * p.2) :=
    computable₂_div_of_divisionRing.comp (hc4 2).neg (hc4 0)
  have hkCand : Computable kCand :=
    Primrec.pred.to_comp.comp (Computability.primrec_int_natAbs.to_comp.comp
      (Computability.computable_rat_num.comp hrat))
  have hblk : ComputablePred fun p : ℚ[X] × ℕ ↦
      p.1.coeff (4 * p.2 + 1) = 0 ∧ p.1.coeff (4 * p.2 + 3) = 0 ∧
        ((p.1.coeff (4 * p.2) = 0 ∧ p.1.coeff (4 * p.2 + 2) = 0) ∨
          (p.1.coeff (4 * p.2) ≠ 0 ∧ g (kCand p) = p.2 ∧
            p.1.coeff (4 * p.2 + 2) + ((kCand p : ℚ) + 1) * p.1.coeff (4 * p.2) = 0)) :=
    ((hc4 1).computablePred_eq (Computable.const 0)).and
      (((hc4 3).computablePred_eq (Computable.const 0)).and
        (PaperLib.ComputablePred.or
          (((hc4 0).computablePred_eq (Computable.const 0)).and
            ((hc4 2).computablePred_eq (Computable.const 0)))
          ((((hc4 0).computablePred_eq (Computable.const 0)).not).and
            (((hg_comp.comp hkCand).computablePred_eq Computable.snd).and
              (((hc4 2).add (((Computable.natCast hkCand).add (Computable.const (1 : ℚ))).mul
                (hc4 0))).computablePred_eq (Computable.const 0))))))
  have hrange : Computable fun f : ℚ[X] ↦ List.range (natDegree f / 4 + 1) :=
    Primrec.list_range.to_comp.comp (Computable.succ.comp
      (Primrec.nat_div.to_comp.comp computable_natDegree (Computable.const 4)))
  -- Step 2: Match bounded universal verification over `natDegree f / 4 + 1` blocks with `W_g`.
  refine (ComputablePred.forall_mem_list hrange hblk).of_eq fun f ↦ ?_
  rw [mem_metakidesNerodeSubspace_iff hg_inj]
  refine ⟨fun h m ↦ ?_, fun hall m _ ↦ ?_⟩
  · by_cases hm : m < natDegree f / 4 + 1
    · obtain ⟨h1, h3, hor⟩ := h m (List.mem_range.mpr hm)
      refine ⟨h1, h3, fun k hgk ↦ ?_, fun hnr ↦ ?_⟩
      · rcases hor with ⟨ha0, hb0⟩ | ⟨_, hgk0, heq0⟩
        · simp [ha0, hb0]
        · obtain rfl := hg_inj (hgk0.trans hgk.symm); exact heq0
      · rcases hor with ⟨ha0, hb0⟩ | ⟨_, hgk0, _⟩
        · exact ⟨ha0, hb0⟩
        · exact (hnr ⟨_, hgk0⟩).elim
    · have hc0 : ∀ r, f.coeff (4 * m + r) = 0 := fun r ↦
        coeff_eq_zero_of_natDegree_lt (by omega)
      have h00 : f.coeff (4 * m) = 0 := by simpa using hc0 0
      exact ⟨hc0 1, hc0 3, fun _ _ ↦ by simp [h00, hc0 2], fun _ ↦ ⟨h00, hc0 2⟩⟩
  · obtain ⟨h1, h3, hk, hnr⟩ := hall m
    refine ⟨h1, h3, ?_⟩
    by_cases ha0 : f.coeff (4 * m) = 0
    · refine Or.inl ⟨ha0, ?_⟩
      by_cases hmr : m ∈ Set.range g
      · obtain ⟨k, hgk⟩ := hmr; simpa [ha0] using hk k hgk
      · exact (hnr hmr).2
    · have hmr : m ∈ Set.range g := by by_contra hnot; exact ha0 (hnr hnot).1
      obtain ⟨k, hgk⟩ := hmr
      have hkm := hk k hgk
      have hdiv : -f.coeff (4 * m + 2) / f.coeff (4 * m) = ((k + 1 : ℕ) : ℚ) := by
        rw [div_eq_iff ha0]; push_cast; linarith
      have hk_eq : kCand (f, m) = k := by
        dsimp only [kCand]; rw [hdiv, Rat.num_natCast, Int.natAbs_natCast]; omega
      exact Or.inr ⟨ha0, by dsimp only; rw [hk_eq, hgk], by dsimp only; rw [hk_eq]; exact hkm⟩

/-- For any injective `g : ℕ → ℕ`, the odd-power cosets `m ↦ mkQ (X^(2m + 1))` are `ℚ`-linearly
independent in `MetakidesNerodeSpace g`. -/
theorem linearIndependent_odd_powers_metakidesNerodeSpace {g : ℕ → ℕ}
    (hg_inj : Function.Injective g) :
    LinearIndependent ℚ fun m : ℕ ↦ (metakidesNerodeSubspace g).mkQ (X ^ (2 * m + 1)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hmem : (∑ m ∈ s, c m • (X : ℚ[X]) ^ (2 * m + 1)) ∈ metakidesNerodeSubspace g := by
    rw [← Submodule.Quotient.mk_eq_zero]; change (metakidesNerodeSubspace g).mkQ _ = 0
    rwa [map_sum, Finset.sum_congr rfl fun m _ ↦ map_smul _ _ _]
  have hall := (mem_metakidesNerodeSubspace_iff hg_inj _).mp hmem (i / 2)
  have hodd : (∑ m ∈ s, c m • (X : ℚ[X]) ^ (2 * m + 1)).coeff (2 * i + 1) = 0 := by
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · convert hall.1 using 2; omega
    · convert hall.2.1 using 2; omega
  simp only [finsetSum_coeff, AddMonoidAlgebra.coeff_smul_apply, coeff_X_pow, smul_eq_mul, mul_ite,
    mul_one, mul_zero] at hodd
  rw [Finset.sum_eq_single i (fun b _ hbi ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
    (fun hni ↦ (hni hi).elim)] at hodd
  simpa using hodd

/-- `MetakidesNerodeSpace g` is infinite-dimensional over `ℚ` whenever `g` is injective. -/
theorem not_finite_metakidesNerodeSpace {g : ℕ → ℕ} (hg_inj : Function.Injective g) :
    ¬ Module.Finite ℚ (MetakidesNerodeSpace g) := fun hfin ↦
  @Module.Finite.not_linearIndependent_of_infinite ℚ (MetakidesNerodeSpace g) _ _ _ hfin _ ℕ _ _
    (linearIndependent_odd_powers_metakidesNerodeSpace hg_inj)

/-- `MetakidesNerodeSpace g` is infinite whenever `g` is injective. -/
theorem infinite_metakidesNerodeSpace {g : ℕ → ℕ} (hg_inj : Function.Injective g) :
    Infinite (MetakidesNerodeSpace g) :=
  Infinite.of_injective _ (linearIndependent_odd_powers_metakidesNerodeSpace hg_inj).injective

/-- Canonical Mal'cev `Denumerable` encoding of `MetakidesNerodeSpace g` for injective computable
`g : ℕ → ℕ`. -/
@[instance_reducible] noncomputable def metakidesNerodeDenumerable {g : ℕ → ℕ}
    (hg_inj : Function.Injective g) (hg_comp : Computable g) :
    Denumerable (MetakidesNerodeSpace g) :=
  have _ : Infinite (MetakidesNerodeSpace g) := infinite_metakidesNerodeSpace hg_inj
  (metakidesNerodeSubspace g).malcevDenumerable
    (computablePred_mem_metakidesNerodeSubspace hg_inj hg_comp)

/-- Under `metakidesNerodeDenumerable hg_inj hg_comp`, `MetakidesNerodeSpace g` is a computable
`ℚ`-vector space. -/
theorem isComputableModule_metakidesNerodeSpace {g : ℕ → ℕ} (hg_inj : Function.Injective g)
    (hg_comp : Computable g) :
    let _ : Denumerable (MetakidesNerodeSpace g) := metakidesNerodeDenumerable hg_inj hg_comp
    IsComputableModule ℚ (MetakidesNerodeSpace g) :=
  have _ : Infinite (MetakidesNerodeSpace g) := infinite_metakidesNerodeSpace hg_inj
  (metakidesNerodeSubspace g).isComputableModule_quotient_denumerable
    (computablePred_mem_metakidesNerodeSubspace hg_inj hg_comp)

/-- Under `metakidesNerodeDenumerable hg_inj hg_comp`, the quotient map
`(metakidesNerodeSubspace g).mkQ : ℚ[X] →ₗ[ℚ] MetakidesNerodeSpace g` is computable. -/
theorem computable_mkQ_metakidesNerodeSpace {g : ℕ → ℕ} (hg_inj : Function.Injective g)
    (hg_comp : Computable g) :
    let _ : Denumerable (MetakidesNerodeSpace g) := metakidesNerodeDenumerable hg_inj hg_comp
    Computable (metakidesNerodeSubspace g).mkQ :=
  have _ : Infinite (MetakidesNerodeSpace g) := infinite_metakidesNerodeSpace hg_inj
  (metakidesNerodeSubspace g).computable_mkQ_malcevDenumerable
    (computablePred_mem_metakidesNerodeSubspace hg_inj hg_comp)

/-- Exact two-vector linear dependence reduction in `MetakidesNerodeSpace g`:
`[mkQ (X^(4n)), mkQ (X^(4n + 2))]` is `ℚ`-linearly dependent iff `n ∈ Set.range g`. -/
theorem isLinearDependent_pair_metakidesNerodeSpace_iff {g : ℕ → ℕ}
    (hg_inj : Function.Injective g) (n : ℕ) :
    List.IsLinearDependent ℚ
      [(metakidesNerodeSubspace g).mkQ (X ^ (4 * n)),
       (metakidesNerodeSubspace g).mkQ (X ^ (4 * n + 2))] ↔ n ∈ Set.range g := by
  rw [List.isLinearDependent_iff_exists_list]
  refine ⟨fun ⟨C, hlen, ⟨r, hr, hne⟩, hsum⟩ ↦ ?_, fun ⟨k, hgk⟩ ↦ ?_⟩
  · rcases C with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp at hlen; done)
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
      add_zero, ← map_smul, ← map_add] at hsum
    have hmem : a • (X : ℚ[X]) ^ (4 * n) + b • (X : ℚ[X]) ^ (4 * n + 2) ∈
        metakidesNerodeSubspace g := (Submodule.Quotient.mk_eq_zero _).mp hsum
    by_contra hnot
    obtain ⟨ha0, hb0⟩ := ((mem_metakidesNerodeSubspace_iff hg_inj _).mp hmem n).2.2.2 hnot
    have ha : a = 0 := by simpa [coeff_X_pow] using ha0
    have hb : b = 0 := by simpa [coeff_X_pow] using hb0
    subst ha; subst hb; exact hne (by simpa using hr)
  · subst hgk
    refine ⟨[1, -((k : ℚ) + 1)], rfl, ⟨1, List.mem_cons_self, one_ne_zero⟩, ?_⟩
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
      add_zero, one_smul, neg_smul, ← sub_eq_add_neg]
    rw [← map_smul, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact sub_smul_mem_metakidesNerodeSubspace g k

/-- **Metakides--Nerode Dependence Equivalence**: under Mal'cev's `Denumerable` encoding,
`MetakidesNerodeSpace g` has a `ℚ`-dependence algorithm iff `Set.range g` is computable. -/
theorem hasDependenceAlgorithm_metakidesNerodeSpace_iff {g : ℕ → ℕ}
    (hg_inj : Function.Injective g) (hg_comp : Computable g) :
    let _ : Denumerable (MetakidesNerodeSpace g) := metakidesNerodeDenumerable hg_inj hg_comp
    Module.HasDependenceAlgorithm ℚ (MetakidesNerodeSpace g) ↔
      ComputablePred (· ∈ Set.range g) := by
  let _ : Denumerable (MetakidesNerodeSpace g) := metakidesNerodeDenumerable hg_inj hg_comp
  have _ : Infinite (MetakidesNerodeSpace g) := infinite_metakidesNerodeSpace hg_inj
  have hmk : Computable (metakidesNerodeSubspace g).mkQ :=
    computable_mkQ_metakidesNerodeSpace hg_inj hg_comp
  refine ⟨fun hAlg ↦ ?_, fun hRange ↦ ?_⟩
  · -- Step 1: Forward direction via the two-vector many-one reduction `n ↦ [X^(4n), X^(4n+2)]`.
    have hmon : ∀ r : ℕ, Computable fun n : ℕ ↦ (X : ℚ[X]) ^ (4 * n + r) := fun r ↦
      (computable₂_monomial.comp (((Computable.const 4).mul Computable.id).add (Computable.const r))
        (Computable.const (1 : ℚ))).of_eq fun n ↦ by
        simpa using (C_mul_X_pow_eq_monomial (R := ℚ) (a := 1) (n := 4 * n + r)).symm
    have hpair : Computable fun n : ℕ ↦
        [(metakidesNerodeSubspace g).mkQ (X ^ (4 * n)),
         (metakidesNerodeSubspace g).mkQ (X ^ (4 * n + 2))] :=
      Computable.list_cons.comp (hmk.comp (hmon 0))
        (Computable.list_cons.comp (hmk.comp (hmon 2)) (Computable.const []))
    exact (ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk _ hpair)
      (@Module.computablePred_isLinearDependent ℚ _ _ _ _ _ _ hAlg)).of_eq
      (isLinearDependent_pair_metakidesNerodeSpace_iff hg_inj)
  · -- Step 2: Converse — construct a total computable inverse `kFn` on `Set.range g`.
    classical
    have hdom : ∀ m : ℕ, ∃ k : ℕ, g k = if m ∈ Set.range g then m else g 0 := fun m ↦ by
      split_ifs with hm <;> [exact hm; exact ⟨0, rfl⟩]
    let decR : DecidableRel (fun m k : ℕ ↦ g k = if m ∈ Set.range g then m else g 0) :=
      fun m ↦ Classical.decPred _
    let kFn : ℕ → ℕ := fun m ↦ @Nat.find _ (decR m) (hdom m)
    have htarget : Computable fun m : ℕ ↦ if m ∈ Set.range g then m else g 0 :=
      (Computable.cond hRange.decide Computable.id (Computable.const (g 0))).of_eq fun m ↦ by
        by_cases hm : m ∈ Set.range g <;> simp [hm]
    have hkFn : Computable kFn := @Computable.find _ _ _ decR
      ((hg_comp.comp Computable.snd).computablePred_eq (htarget.comp Computable.fst)) hdom
    have hkFn_eq : ∀ k : ℕ, kFn (g k) = k := fun k ↦ by
      have hspec : g (kFn (g k)) = if g k ∈ Set.range g then g k else g 0 :=
        @Nat.find_spec _ (decR (g k)) (hdom (g k))
      have hmem : g k ∈ Set.range g := ⟨k, rfl⟩
      simp only [hmem, ↓reduceIte] at hspec; exact hg_inj hspec
    -- Step 3: Define a computable linear projection `π : ℚ[X] →ₗ[ℚ] ℚ[X]` with `ker π = W_g`.
    let πCoeff : ℚ[X] → ℕ → ℚ := fun f i ↦
      if i % 4 = 0 ∧ (i / 4) ∈ Set.range g then 0
      else if i % 4 = 2 ∧ (i / 4) ∈ Set.range g then
        f.coeff i + ((kFn (i / 4) : ℚ) + 1) * f.coeff (i - 2)
      else f.coeff i
    have hπCoeff_gt : ∀ (f : ℚ[X]) (i : ℕ), natDegree f + 3 ≤ i → πCoeff f i = 0 := fun f i hi ↦ by
      dsimp only [πCoeff]
      have hc1 : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have hc2 : f.coeff (i - 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      split_ifs <;> simp [hc1, hc2]
    have hval_aux : ∀ (h : ℚ[X]) (i : ℕ),
        (((List.range (natDegree h + 3)).map (πCoeff h))[i]?).getD 0 = πCoeff h i := fun h i ↦ by
      by_cases hi : i < natDegree h + 3
      · rw [List.getElem?_eq_getElem (by simpa using hi)]; simp
      · rw [List.getElem?_eq_none (by simpa using not_lt.mp hi), Option.getD_none]
        exact (hπCoeff_gt h i (not_lt.mp hi)).symm
    let π : ℚ[X] →ₗ[ℚ] ℚ[X] :=
      { toFun := fun f ↦ ofList ((List.range (natDegree f + 3)).map (πCoeff f))
        map_add' := fun p q ↦ by
          ext i; simp only [coeff_ofList, coeff_add, List.getD_eq_getElem?_getD, hval_aux]
          dsimp only [πCoeff]; simp only [coeff_add]; split_ifs <;> ring
        map_smul' := fun r p ↦ by
          ext i; simp only [RingHom.id_apply, AddMonoidAlgebra.coeff_smul_apply, coeff_ofList,
            smul_eq_mul, List.getD_eq_getElem?_getD, hval_aux]
          dsimp only [πCoeff]
          simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]; split_ifs <;> ring }
    have hcoeff_π : ∀ (f : ℚ[X]) (i : ℕ), (π f).coeff i = πCoeff f i := fun f i ↦ by
      change (ofList ((List.range (natDegree f + 3)).map (πCoeff f))).coeff i = πCoeff f i
      rw [coeff_ofList, List.getD_eq_getElem?_getD, hval_aux]
    have hπ_comp : Computable π := by
      have hm4 : ∀ r : ℕ, Computable fun p : ℚ[X] × ℕ ↦
          decide (p.2 % 4 = r) && decide ((p.2 / 4) ∈ Set.range g) := fun r ↦
        Primrec.and.to_comp.comp
          ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 4))
            (Primrec.const r)).decide.to_comp)
          (hRange.decide.comp (Primrec.nat_div.to_comp.comp Computable.snd (Computable.const 4)))
      have hbr2 : Computable fun p : ℚ[X] × ℕ ↦
          p.1.coeff p.2 + ((kFn (p.2 / 4) : ℚ) + 1) * p.1.coeff (p.2 - 2) :=
        (computable₂_coeff.comp Computable.fst Computable.snd).add
          (((Computable.natCast (hkFn.comp (Primrec.nat_div.to_comp.comp Computable.snd
            (Computable.const 4)))).add (Computable.const (1 : ℚ))).mul
            (computable₂_coeff.comp Computable.fst
              (Primrec.nat_sub.to_comp.comp Computable.snd (Computable.const 2))))
      have hπc : Computable₂ πCoeff := Computable₂.mk <|
        (Computable.cond (hm4 0) (Computable.const (0 : ℚ))
          (Computable.cond (hm4 2) hbr2
            (computable₂_coeff.comp Computable.fst Computable.snd))).of_eq fun ⟨f, i⟩ ↦ by
          dsimp only [πCoeff]
          by_cases h0 : i % 4 = 0 <;> by_cases h2 : i % 4 = 2 <;>
            by_cases hr : (i / 4) ∈ Set.range g <;> simp [h0, h2, hr]
      exact (computable_ofList.comp (Computable.list_map
        (Primrec.list_range.to_comp.comp (computable_natDegree.add (Computable.const 3)))
        hπc)).of_eq fun _ ↦ rfl
    have hker : LinearMap.ker π = metakidesNerodeSubspace g := by
      ext f; rw [LinearMap.mem_ker, mem_metakidesNerodeSubspace_iff hg_inj]
      refine ⟨fun h0 m ↦ ?_, fun hall ↦ ?_⟩
      · have hi : ∀ r, πCoeff f (4 * m + r) = 0 := fun r ↦ by rw [← hcoeff_π, h0, coeff_zero]
        have h1 : f.coeff (4 * m + 1) = 0 := by
          have h := hi 1; dsimp only [πCoeff] at h; split_ifs at h <;> omega
        have h3 : f.coeff (4 * m + 3) = 0 := by
          have h := hi 3; dsimp only [πCoeff] at h; split_ifs at h <;> omega
        refine ⟨h1, h3, fun k hgk ↦ ?_, fun hnr ↦ ?_⟩
        · have h := hi 2; dsimp only [πCoeff] at h
          have hmem : (4 * m + 2) / 4 ∈ Set.range g := ⟨k, by omega⟩
          split_ifs at h with c1 c2
          · omega
          · subst hgk
            have hdiv : (4 * g k + 2) / 4 = g k := by omega
            have hsub : 4 * g k + 2 - 2 = 4 * g k := by omega
            rwa [hdiv, hkFn_eq k, hsub] at h
          · exact (c2 ⟨by omega, hmem⟩).elim
        · have ha := hi 0; have hb := hi 2; dsimp only [πCoeff] at ha hb
          have hdiv0 : (4 * m + 0) / 4 = m := by omega
          have hdiv2 : (4 * m + 2) / 4 = m := by omega
          split_ifs at ha with c0 c2
          · exact (hnr (hdiv0 ▸ c0.2)).elim
          · exact (hnr (hdiv0 ▸ c2.2)).elim
          · split_ifs at hb with c1 c2
            · omega
            · exact (hnr (hdiv2 ▸ c2.2)).elim
            · exact ⟨by simpa using ha, hb⟩
      · ext i; rw [coeff_zero, hcoeff_π]; dsimp only [πCoeff]
        obtain ⟨h1, h3, hk, hnr⟩ := hall (i / 4)
        split_ifs with c0 c2
        · rfl
        · obtain ⟨k, hgk⟩ := c2.2
          have hkm := hk k hgk; rw [← hgk, hkFn_eq k]
          have hi_eq : i = 4 * (i / 4) + 2 := by omega
          rwa [hi_eq, Nat.add_sub_cancel]
        · rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with
            r0 | r1 | r2 | r3
          · have hnot : (i / 4) ∉ Set.range g := fun hmr ↦ c0 ⟨r0, hmr⟩
            convert (hnr hnot).1 using 2; omega
          · convert h1 using 2; omega
          · have hnot : (i / 4) ∉ Set.range g := fun hmr ↦ c2 ⟨r2, hmr⟩
            convert (hnr hnot).2 using 2; omega
          · convert h3 using 2; omega
    -- Step 4: Descend `π` to a computable injective map `V_g ↪ₗ ℚ[X]` and pull back dependence.
    let liftπ : MetakidesNerodeSpace g →ₗ[ℚ] ℚ[X] :=
      Submodule.liftQ (metakidesNerodeSubspace g) π (le_of_eq hker.symm)
    have hlift_inj : LinearMap.ker liftπ = ⊥ := Submodule.ker_liftQ_eq_bot _ _ _ hker.le
    have hsec : Computable (metakidesNerodeSubspace g).malcevSection :=
      (metakidesNerodeSubspace g).computable_malcevSection_denumerable
        (computablePred_mem_metakidesNerodeSubspace hg_inj hg_comp)
    have hlift_comp : Computable liftπ := (hπ_comp.comp hsec).of_eq fun q ↦ by
      conv_rhs => rw [← (metakidesNerodeSubspace g).mkQ_malcevSection q]
      rfl
    have hmapL : Computable (List.map liftπ) :=
      Computable.list_map Computable.id (hlift_comp.comp Computable.snd).to₂
    exact ⟨(ComputablePred.computable_of_manyOneReducible (ManyOneReducible.mk _ hmapL)
      (Module.computablePred_isLinearDependent ℚ ℚ[X])).of_eq fun L ↦ by
        rw [List.isLinearDependent_def, List.isLinearDependent_def]
        exact not_congr (List.isLinearIndependent_map_of_injective liftπ
          (LinearMap.ker_eq_bot.mp hlift_inj) L)⟩

/-- **Metakides--Nerode Counterexample**: there exists an infinite-dimensional `Denumerable`
computable `ℚ`-vector space `V` that admits neither a `ℚ`-dependence algorithm nor a computable
`ℚ`-linear basis. -/
theorem exists_denumerable_computable_vectorSpace_not_hasDependenceAlgorithm :
    ∃ (V : Type) (_ : Denumerable V) (_ : AddCommGroup V) (_ : Module ℚ V),
      ¬ Module.Finite ℚ V ∧ IsComputableModule ℚ V ∧
      ¬ Module.HasDependenceAlgorithm ℚ V ∧ ¬ ∃ B : Set V, Module.IsComputableBasis ℚ V B := by
  obtain ⟨A, -, hA_not, g, hg_comp, hg_inj, hg_range⟩ :=
    Computability.exists_computable_injective_not_computablePred_range
  let _ : Denumerable (MetakidesNerodeSpace g) := metakidesNerodeDenumerable hg_inj hg_comp
  have hMod : IsComputableModule ℚ (MetakidesNerodeSpace g) :=
    isComputableModule_metakidesNerodeSpace hg_inj hg_comp
  have hnotAlg : ¬ Module.HasDependenceAlgorithm ℚ (MetakidesNerodeSpace g) := fun hAlg ↦
    hA_not (hg_range ▸ (hasDependenceAlgorithm_metakidesNerodeSpace_iff hg_inj hg_comp).mp hAlg)
  refine ⟨MetakidesNerodeSpace g, inferInstance, inferInstance, inferInstance,
    not_finite_metakidesNerodeSpace hg_inj, hMod, hnotAlg, ?_⟩
  exact (Module.hasDependenceAlgorithm_iff_exists_isComputableBasis ℚ
    (MetakidesNerodeSpace g)).mpr.mt hnotAlg

end MetakidesNerode

/-! ### Private Non-Degeneracy and Separation Witnesses -/

private theorem exists_linearDependence_and_basis_witnesses :
    (List.IsLinearIndependent ℚ [(1 : ℚ[X]), X] ∧
      ¬ List.IsLinearDependent ℚ [(1 : ℚ[X]), X]) ∧
    (List.IsLinearDependent ℚ [(1 : ℚ[X]), 2] ∧
      ¬ List.IsLinearIndependent ℚ [(1 : ℚ[X]), 2]) ∧
    (¬ Module.Finite ℚ ℚ[X] ∧ Module.HasDependenceAlgorithm ℚ ℚ[X]) ∧
    (∃ (V : Type) (_ : Denumerable V) (_ : AddCommGroup V) (_ : Module ℚ V) (B₁ B₂ : Set V),
      ¬ Module.Finite ℚ V ∧ IsComputableModule ℚ V ∧ Module.HasDependenceAlgorithm ℚ V ∧
      Module.IsComputableBasis ℚ V B₁ ∧ ¬ Module.IsComputableBasis ℚ V B₂) := by
  have hli : List.IsLinearIndependent ℚ [(1 : ℚ[X]), X] := by
    rw [List.isLinearIndependent_cons_iff, List.isLinearIndependent_singleton]
    refine ⟨X_ne_zero, fun hmem ↦ ?_⟩
    obtain ⟨C, hlen, hsum⟩ := List.mem_span_setOf_mem_iff_exists_list.mp hmem
    rcases C with _ | ⟨c, _ | _⟩ <;> try (simp at hlen; done)
    simp only [List.zipWith_cons_cons, List.zipWith_nil_right, List.sum_cons, List.sum_nil,
      add_zero] at hsum
    have h0 := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hsum; simp at h0
  have hld : List.IsLinearDependent ℚ [(1 : ℚ[X]), 2] :=
    List.isLinearDependent_iff_exists_list.mpr
      ⟨[-2, 1], rfl, ⟨1, by simp, one_ne_zero⟩, by
        rw [show (2 : ℚ[X]) = C 2 from rfl]
        ext n; simp [coeff_C, coeff_one]⟩
  have hinfQX : ¬ Module.Finite ℚ ℚ[X] := fun hfin ↦
    @Module.Finite.not_linearIndependent_of_infinite ℚ ℚ[X] _ _ _ hfin _ ℕ _ _
      linearIndependent_X_pow
  let _ : Denumerable (MetakidesNerodeSpace (id : ℕ → ℕ)) :=
    metakidesNerodeDenumerable Function.injective_id Computable.id
  have hModId : IsComputableModule ℚ (MetakidesNerodeSpace (id : ℕ → ℕ)) :=
    isComputableModule_metakidesNerodeSpace Function.injective_id Computable.id
  have hAlgId : Module.HasDependenceAlgorithm ℚ (MetakidesNerodeSpace (id : ℕ → ℕ)) :=
    (hasDependenceAlgorithm_metakidesNerodeSpace_iff Function.injective_id Computable.id).mpr
      ((Computable.const true).computablePred_eq (Computable.const true) |>.of_eq fun _ ↦ by simp)
  refine ⟨⟨hli, List.not_isLinearDependent_iff.mpr hli⟩,
    ⟨hld, (List.isLinearDependent_def ℚ _).mp hld⟩,
    ⟨hinfQX, inferInstance⟩,
    ⟨MetakidesNerodeSpace id, inferInstance, inferInstance, inferInstance,
      Module.steinitzBasis ℚ (MetakidesNerodeSpace id), ∅,
      not_finite_metakidesNerodeSpace Function.injective_id, hModId, hAlgId,
      Module.isComputableBasis_steinitzBasis ℚ (MetakidesNerodeSpace id),
      fun hemp ↦ ?_⟩⟩
  have htop := (Module.isComputableBasis_iff.mp hemp).2.1; rw [Submodule.span_empty] at htop
  have _ : Nontrivial (MetakidesNerodeSpace (id : ℕ → ℕ)) :=
    @Infinite.instNontrivial _ (infinite_metakidesNerodeSpace Function.injective_id)
  exact bot_ne_top htop

end PaperLib.Polynomial
end
