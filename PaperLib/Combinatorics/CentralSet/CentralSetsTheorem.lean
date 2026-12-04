module

public import PaperLib.Combinatorics.CentralSet.CSetUltrafilter
public import PaperLib.Combinatorics.CentralSet.QuasiCentral

/-!
# Ultrafilter Characterization of C Sets and the Central Sets Theorem

This module completes the algebraic characterization of combinatorial $C$ sets and derives the
general and commutative Central Sets Theorems, building on
`PaperLib.Combinatorics.CentralSet.CSetUltrafilter` and
`PaperLib.Combinatorics.CentralSet.QuasiCentral`:

1. **Algebraic characterization of $C$ sets
   (`Semigroup.isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters`)**: in any nonempty
   semigroup $S$, a subset $A \subseteq S$ is a combinatorial $C$ set if and only if $A \in p$ for
   some idempotent ultrafilter $p \in J(S)$, proved in the backward direction by strong recursion
   on finite set cardinality $|F|$ (valid for uncountable semigroups). Additive counterparts include
   `AddSemigroup.isCSet_iff_exists_isIdempotent_add_jSet`,
   `AddSemigroup.isCommCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters`, and
   `AddSemigroup.isCommCSet_iff_exists_isIdempotent_add_jSet`.
2. **The Central Sets Theorem**: every quasi-central set (and in particular every central set) is
   a combinatorial $C$ set in any semigroup (`Semigroup.IsQuasiCentralSet.isCSet`,
   `Semigroup.isCSet_of_isCentralSet`), and in any commutative additive semigroup $S$, every
   additively central, quasi-central, or $C$ set satisfies `AddSemigroup.IsCommCSet`
   (`AddSemigroup.isCommCSet_of_isAddCentralSet`, `AddSemigroup.IsQuasiCentralSet.isCommCSet`,
   `AddSemigroup.IsCSet.isCommCSet`).
3. **Concrete `[Nontrivial]` witnesses**: `AddSemigroup.isCommCSet_even_nat` and
   `AddSemigroup.not_isCommCSet_odd_nat` on `(ℕ, +)`.

## Main declarations

- `Semigroup.isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters`,
  `AddSemigroup.isCSet_iff_exists_isIdempotent_add_jSet`,
  `AddSemigroup.isCommCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters`,
  `AddSemigroup.isCommCSet_iff_exists_isIdempotent_add_jSet`: algebraic characterization of
  $C$ sets via idempotent ultrafilters in $J(S)$.
- `Semigroup.IsQuasiCentralSet.isCSet`, `Semigroup.isCSet_of_isCentralSet`,
  `AddSemigroup.isCSet_of_isAddCentralSet`, `AddSemigroup.IsQuasiCentralSet.isCSet`,
  `AddSemigroup.isCommCSet_of_isAddCentralSet`, `AddSemigroup.IsQuasiCentralSet.isCommCSet`,
  `AddSemigroup.IsCSet.isCommCSet`: the general and commutative Central Sets Theorems.
- `AddSemigroup.isCommCSet_even_nat`, `AddSemigroup.not_isCommCSet_odd_nat`: concrete
  `[Nontrivial]` parity witnesses on `(ℕ, +)`.
-/

public section

open scoped PaperLib.UltrafilterSemigroup

/-! ### 1. Algebraic Characterization of Combinatorial C Sets -/

namespace Semigroup
section AlgebraicChar

private structure PrefixBlock (S : Type*) where
  m : ℕ+
  α : Fin ((m : ℕ) + 1) → S
  τ : IncreasingTuple m

private def evalWord {S : Type*} [Semigroup S] (b : PrefixBlock S) (f : ℕ+ → S) : S :=
  combinatorialWord b.m b.α b.τ f

private inductive PrevChain {S : Type*} [Semigroup S] (n : ℕ)
    (prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S)
    (F : Finset (ℕ+ → S)) : NonemptyFinset (ℕ+ → S) → S → Prop
  | single (E : NonemptyFinset (ℕ+ → S)) (hEF : (E : Finset (ℕ+ → S)) ⊂ F)
      (hEn : (E : Finset (ℕ+ → S)).card ≤ n) (f : ℕ+ → S) (hf : f ∈ (E : Finset (ℕ+ → S))) :
      PrevChain n prev F E (evalWord (prev E hEn) f)
  | snoc (H E : NonemptyFinset (ℕ+ → S)) (hHE : (H : Finset (ℕ+ → S)) ⊂ (E : Finset (ℕ+ → S)))
      (hEF : (E : Finset (ℕ+ → S)) ⊂ F) (hEn : (E : Finset (ℕ+ → S)).card ≤ n)
      (f : ℕ+ → S) (hf : f ∈ (E : Finset (ℕ+ → S))) (y : S) (hy : PrevChain n prev F H y) :
      PrevChain n prev F E (y * evalWord (prev E hEn) f)

private lemma prevChain_card_le {S : Type*} [Semigroup S] {n : ℕ}
    {prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S}
    {F : Finset (ℕ+ → S)} {E : NonemptyFinset (ℕ+ → S)} {y : S}
    (hy : PrevChain n prev F E y) : (E : Finset (ℕ+ → S)).card ≤ n := by
  cases hy with
  | single _ _ hEn _ _ => exact hEn
  | snoc _ _ _ _ hEn _ _ _ _ => exact hEn

private local instance instDecidableEqNonemptyFinset {α : Type*} [DecidableEq α] :
    DecidableEq (NonemptyFinset α) := fun a b ↦
  decidable_of_iff (a.toFinset = b.toFinset) ⟨NonemptyFinset.ext, congrArg NonemptyFinset.toFinset⟩

private def stepFinset {S : Type*} [Semigroup S] [DecidableEq S] [DecidableEq (ℕ+ → S)] (n : ℕ)
    (prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S)
    (F : Finset (ℕ+ → S)) : Finset (NonemptyFinset (ℕ+ → S) × S) :=
  (F.ssubsets.attach).biUnion fun p ↦
    if hEn : p.1.Nonempty ∧ p.1.card ≤ n then
      p.1.image fun f ↦
        ((⟨p.1, hEn.1⟩ : NonemptyFinset (ℕ+ → S)), evalWord (prev ⟨p.1, hEn.1⟩ hEn.2) f)
    else ∅

private def prevChainFinset {S : Type*} [Semigroup S] [DecidableEq S] [DecidableEq (ℕ+ → S)]
    (n : ℕ) (prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S)
    (F : Finset (ℕ+ → S)) : ℕ → Finset (NonemptyFinset (ℕ+ → S) × S)
  | 0 => ∅
  | r + 1 =>
    let cur := prevChainFinset n prev F r
    let base := stepFinset n prev F
    let ext := cur.biUnion fun p ↦ base.biUnion fun q ↦
      if (p.1 : Finset (ℕ+ → S)) ⊂ (q.1 : Finset (ℕ+ → S)) then {(q.1, p.2 * q.2)} else ∅
    cur ∪ base ∪ ext

private lemma prevChainFinset_mono {S : Type*} [Semigroup S] [DecidableEq S]
    [DecidableEq (ℕ+ → S)] (n : ℕ)
    (prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S)
    (F : Finset (ℕ+ → S)) {a b : ℕ} (hab : a ≤ b) :
    prevChainFinset n prev F a ⊆ prevChainFinset n prev F b := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | @step m _ ih =>
    intro x hx
    rw [prevChainFinset]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (ih hx))

private lemma mem_prevChainFinset_of_prevChain {S : Type*} [Semigroup S] [DecidableEq S]
    [DecidableEq (ℕ+ → S)] (n : ℕ)
    (prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S)
    (F : Finset (ℕ+ → S)) {E : NonemptyFinset (ℕ+ → S)} {y : S}
    (hy : PrevChain n prev F E y) :
    (E, y) ∈ prevChainFinset n prev F (E : Finset (ℕ+ → S)).card := by
  induction hy with
  | single E hEF hEn f hf =>
    have hpos : 0 < (E : Finset (ℕ+ → S)).card := E.nonempty.card_pos
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hr, prevChainFinset]
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    rw [stepFinset, Finset.mem_biUnion]
    refine ⟨⟨(E : Finset (ℕ+ → S)), Finset.mem_ssubsets.mpr hEF⟩, Finset.mem_attach _ _, ?_⟩
    dsimp only
    rw [dite_eq_left ⟨E.nonempty, hEn⟩, Finset.mem_image]
    exact ⟨f, hf, rfl⟩
  | snoc H E hHE hEF hEn f hf y _ ih =>
    have hlt : (H : Finset (ℕ+ → S)).card < (E : Finset (ℕ+ → S)).card := Finset.card_lt_card hHE
    have hpos : 0 < (E : Finset (ℕ+ → S)).card := E.nonempty.card_pos
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hHle : (H : Finset (ℕ+ → S)).card ≤ r := by omega
    have hHr : (H, y) ∈ prevChainFinset n prev F r := prevChainFinset_mono n prev F hHle ih
    rw [hr, prevChainFinset]
    refine Finset.mem_union_right _ ?_
    rw [Finset.mem_biUnion]
    refine ⟨(H, y), hHr, Finset.mem_biUnion.mpr ⟨(E, evalWord (prev E hEn) f), ?_, ?_⟩⟩
    · rw [stepFinset, Finset.mem_biUnion]
      refine ⟨⟨(E : Finset (ℕ+ → S)), Finset.mem_ssubsets.mpr hEF⟩, Finset.mem_attach _ _, ?_⟩
      dsimp only
      rw [dite_eq_left ⟨E.nonempty, hEn⟩, Finset.mem_image]
      exact ⟨f, hf, rfl⟩
    · rw [ite_eq_left hHE]; exact Finset.mem_singleton_self _

private lemma prevChain_of_mem_prevChainFinset {S : Type*} [Semigroup S] [DecidableEq S]
    [DecidableEq (ℕ+ → S)] (n : ℕ)
    (prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S)
    (F : Finset (ℕ+ → S)) (r : ℕ) {p : NonemptyFinset (ℕ+ → S) × S}
    (hp : p ∈ prevChainFinset n prev F r) : PrevChain n prev F p.1 p.2 := by
  induction r generalizing p with
  | zero => simp [prevChainFinset] at hp
  | succ r ih =>
    rw [prevChainFinset] at hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_union.mp hp1 with hpcur | hpbase
      · exact ih hpcur
      · rw [stepFinset, Finset.mem_biUnion] at hpbase
        rcases hpbase with ⟨⟨E, hE⟩, _, hmem⟩
        dsimp only at hmem
        split_ifs at hmem with hEn
        · rw [Finset.mem_image] at hmem
          rcases hmem with ⟨f, hf, rfl⟩
          exact PrevChain.single ⟨E, hEn.1⟩ (Finset.mem_ssubsets.mp hE) hEn.2 f hf
        · cases hmem
    · rw [Finset.mem_biUnion] at hp2
      rcases hp2 with ⟨p₁, hp₁, hp2'⟩
      rw [Finset.mem_biUnion] at hp2'
      rcases hp2' with ⟨q, hq, hmem⟩
      split_ifs at hmem with hsub
      · rw [Finset.mem_singleton] at hmem
        subst hmem
        rw [stepFinset, Finset.mem_biUnion] at hq
        rcases hq with ⟨⟨E, hE⟩, _, hqmem⟩
        dsimp only at hqmem
        split_ifs at hqmem with hEn
        · rw [Finset.mem_image] at hqmem
          rcases hqmem with ⟨f, hf, hqeq⟩
          have hq1 : q.1 = ⟨E, hEn.1⟩ := (Prod.ext_iff.mp hqeq).1.symm
          have hq2 : q.2 = evalWord (prev ⟨E, hEn.1⟩ hEn.2) f := (Prod.ext_iff.mp hqeq).2.symm
          rw [hq1, hq2]
          exact PrevChain.snoc p₁.1 ⟨E, hEn.1⟩ (hq1 ▸ hsub) (Finset.mem_ssubsets.mp hE) hEn.2
            f hf p₁.2 (ih hp₁)
        · cases hqmem
      · cases hmem

private lemma prevChain_mem_Astar {S : Type*} [Semigroup S] (n : ℕ)
    (prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S)
    (Astar : Set S)
    (hprod : ∀ (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S))
      (hGcard : ∀ i, (G i : Finset (ℕ+ → S)).card ≤ n),
      StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) →
      ∀ f : Fin (k : ℕ) → (ℕ+ → S), (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) →
        finProd k (fun i ↦ evalWord (prev (G i) (hGcard i)) (f i)) ∈ Astar)
    {F : Finset (ℕ+ → S)} {E : NonemptyFinset (ℕ+ → S)} {y : S}
    (hy : PrevChain n prev F E y) : y ∈ Astar := by
  have hex : ∃ (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S))
      (hGcard : ∀ i, (G i : Finset (ℕ+ → S)).card ≤ n)
      (f : Fin (k : ℕ) → (ℕ+ → S)),
      StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) ∧
      G ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩ = E ∧
      (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) ∧
      y = finProd k (fun i ↦ evalWord (prev (G i) (hGcard i)) (f i)) := by
    induction hy with
    | single E hEF hEn f hf =>
      refine ⟨1, fun _ ↦ E, fun _ ↦ hEn, fun _ ↦ f, fun i j hij ↦ by
          exfalso; have := i.isLt.trans_eq PNat.one_coe
          have := j.isLt.trans_eq PNat.one_coe; have : (i : ℕ) < (j : ℕ) := hij; omega,
        rfl, fun _ ↦ hf, by rw [finProd_one]⟩
    | snoc H E hHE hEF hEn f hf z _ ih =>
      obtain ⟨k, Gseq, hGcard, fseq, hstrict, hlast, hfseq, rfl⟩ := ih
      let G' := snocSeq Gseq E
      have hG'card : ∀ i, (G' i : Finset (ℕ+ → S)).card ≤ n := fun i ↦ by
        by_cases hi : (i : ℕ) < (k : ℕ)
        · rw [show G' i = Gseq ⟨i, hi⟩ from snocSeq_of_lt Gseq E hi]; exact hGcard _
        · rw [show G' i = E from snocSeq_of_not_lt Gseq E hi]; exact hEn
      refine ⟨k + 1, G', hG'card, snocSeq fseq f,
        snocSeq_strictMono k Gseq hstrict hlast hHE, snocSeq_last Gseq E,
        mem_snocSeq k Gseq E fseq f hfseq hf, ?_⟩
      let pseq : Fin (k : ℕ) →
          { A : NonemptyFinset (ℕ+ → S) // (A : Finset (ℕ+ → S)).card ≤ n } :=
        fun i ↦ ⟨Gseq i, hGcard i⟩
      let pE : { A : NonemptyFinset (ℕ+ → S) // (A : Finset (ℕ+ → S)).card ≤ n } := ⟨E, hEn⟩
      refine (finProd_snocSeq k pseq pE (fun A g ↦ evalWord (prev A.1 A.2) g) fseq f).trans ?_
      refine congrArg (finProd (k + 1)) (funext fun i ↦ ?_)
      by_cases hi : (i : ℕ) < (k : ℕ)
      · have heq1 : (snocSeq pseq pE i).1 = G' i := by
          rw [snocSeq_of_lt pseq pE hi, show G' i = Gseq ⟨i, hi⟩ from snocSeq_of_lt Gseq E hi]
        have heq2 : snocSeq pseq pE i = ⟨G' i, hG'card i⟩ := Subtype.ext heq1
        exact congrArg (fun x ↦ evalWord (prev x.1 x.2) (snocSeq fseq f i)) heq2
      · have heq1 : (snocSeq pseq pE i).1 = G' i := by
          rw [snocSeq_of_not_lt pseq pE hi, show G' i = E from snocSeq_of_not_lt Gseq E hi]
        have heq2 : snocSeq pseq pE i = ⟨G' i, hG'card i⟩ := Subtype.ext heq1
        exact congrArg (fun x ↦ evalWord (prev x.1 x.2) (snocSeq fseq f i)) heq2
  obtain ⟨k, G, hGcard, f, hstrict, _, hf, rfl⟩ := hex
  exact hprod k G hGcard hstrict f hf

private structure StageInv {S : Type*} [Semigroup S] (Astar : Set S) (n : ℕ) where
  data : ∀ F : NonemptyFinset (ℕ+ → S), (F : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S
  ord : ∀ F G : NonemptyFinset (ℕ+ → S),
    ∀ (hF : (F : Finset (ℕ+ → S)).card ≤ n) (hG : (G : Finset (ℕ+ → S)).card ≤ n),
    (F : Finset (ℕ+ → S)) ⊂ (G : Finset (ℕ+ → S)) → (data F hF).τ.last < (data G hG).τ.first
  prod_mem : ∀ (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S)),
    ∀ (hGcard : ∀ i, (G i : Finset (ℕ+ → S)).card ≤ n),
    StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))) →
    ∀ f : Fin (k : ℕ) → (ℕ+ → S), (∀ i, f i ∈ (G i : Finset (ℕ+ → S))) →
      finProd k (fun i ↦ evalWord (data (G i) (hGcard i)) (f i)) ∈ Astar

private lemma finProd_prevChain {S : Type*} [Semigroup S] (n : ℕ)
    (prev : ∀ E : NonemptyFinset (ℕ+ → S), (E : Finset (ℕ+ → S)).card ≤ n → PrefixBlock S)
    (F : Finset (ℕ+ → S)) (k : ℕ+) (G : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S))
    (hGsub : ∀ i, (G i : Finset (ℕ+ → S)) ⊂ F)
    (hGcard : ∀ i, (G i : Finset (ℕ+ → S)).card ≤ n)
    (hstrict : StrictMono (fun i ↦ (G i : Finset (ℕ+ → S))))
    (f : Fin (k : ℕ) → (ℕ+ → S)) (hf : ∀ i, f i ∈ (G i : Finset (ℕ+ → S))) :
    PrevChain n prev F (G ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩)
      (finProd k (fun i ↦ evalWord (prev (G i) (hGcard i)) (f i))) := by
  induction k using PNat.recOn with
  | one =>
    rw [finProd_one]
    exact PrevChain.single (G ⟨0, (1 : ℕ+).pos⟩) (hGsub _) (hGcard _) (f _) (hf _)
  | succ k ih =>
    have hlen : ((k + 1 : ℕ+) : ℕ) = (k : ℕ) + 1 := PNat.add_coe k 1
    let G₁ : Fin (k : ℕ) → NonemptyFinset (ℕ+ → S) := fun i ↦ G (i.castSucc.cast hlen.symm)
    let f₁ : Fin (k : ℕ) → (ℕ+ → S) := fun i ↦ f (i.castSucc.cast hlen.symm)
    have hstrict₁ : StrictMono (fun i ↦ (G₁ i : Finset (ℕ+ → S))) := fun i j hij ↦
      hstrict (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hih := ih G₁ (fun i ↦ hGsub _) (fun i ↦ hGcard _) hstrict₁ f₁ (fun i ↦ hf _)
    have hlast_eq : (⟨((k + 1 : ℕ+) : ℕ) - 1, Nat.sub_lt (k + 1).pos Nat.one_pos⟩ :
        Fin ((k + 1 : ℕ+) : ℕ)) = (Fin.last (k : ℕ)).cast hlen.symm := Fin.ext (by simp [hlen])
    have hHE : (G₁ ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩ : Finset (ℕ+ → S)) ⊂
        (G ((Fin.last (k : ℕ)).cast hlen.symm) : Finset (ℕ+ → S)) := by
      refine hstrict (Fin.lt_def.mpr ?_)
      simp [Nat.sub_lt k.pos Nat.one_pos]
    rw [finProd_castSucc]
    have hstep := PrevChain.snoc (G₁ ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩)
      (G ((Fin.last (k : ℕ)).cast hlen.symm)) hHE (hGsub _) (hGcard _) (f _) (hf _) _ hih
    rwa [hlast_eq]

private noncomputable def nextStageInv {S : Type*} [Semigroup S] [DecidableEq S]
    [DecidableEq (ℕ+ → S)] {p : Ultrafilter S} (hpJ : p ∈ jSetUltrafilters S)
    {Astar : Set S} (hAstar_p : Astar ∈ p)
    (hAstar_step : ∀ ⦃x : S⦄, x ∈ Astar → (x * ·) ⁻¹' Astar ∈ p)
    (n : ℕ) (S_n : StageInv Astar n) :
    { S_next : StageInv Astar (n + 1) //
      ∀ (F : NonemptyFinset (ℕ+ → S)) (hF : (F : Finset (ℕ+ → S)).card ≤ n),
        S_next.data F (hF.trans (Nat.le_succ n)) = S_n.data F hF } := by
  let buildExact : ∀ F : NonemptyFinset (ℕ+ → S),
      (F : Finset (ℕ+ → S)).card = n + 1 →
      { b : PrefixBlock S //
        (∀ E : NonemptyFinset (ℕ+ → S), ∀ (hEn : (E : Finset (ℕ+ → S)).card ≤ n),
          (E : Finset (ℕ+ → S)) ⊂ (F : Finset (ℕ+ → S)) →
            (S_n.data E hEn).τ.last < b.τ.first) ∧
        (∀ f ∈ (F : Finset (ℕ+ → S)), evalWord b f ∈ Astar) ∧
        (∀ E : NonemptyFinset (ℕ+ → S), ∀ y : S,
          PrevChain n S_n.data (F : Finset (ℕ+ → S)) E y →
            ∀ f ∈ (F : Finset (ℕ+ → S)), y * evalWord b f ∈ Astar) } := fun F _ ↦ by
    let M_F : ℕ := ((F : Finset (ℕ+ → S)).ssubsets.attach).sup fun ⟨E, _⟩ ↦
      if hEn : E.Nonempty ∧ E.card ≤ n then ((S_n.data ⟨E, hEn.1⟩ hEn.2).τ.last : ℕ) else 0
    let Y_F : Finset S := (prevChainFinset n S_n.data (F : Finset (ℕ+ → S)) n).image Prod.snd
    let B_F : Set S := Astar ∩ ⋂ y ∈ Y_F, (y * ·) ⁻¹' Astar
    have hB_mem : B_F ∈ p := by
      refine Filter.inter_mem hAstar_p ((Filter.biInter_mem Y_F.finite_toSet).mpr fun y hy ↦ ?_)
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨⟨E, y'⟩, hmem, rfl⟩ := hy
      have hchain : PrevChain n S_n.data (F : Finset (ℕ+ → S)) E y' :=
        prevChain_of_mem_prevChainFinset n S_n.data (F : Finset (ℕ+ → S)) n hmem
      exact hAstar_step (prevChain_mem_Astar n S_n.data Astar S_n.prod_mem hchain)
    have hB_jset : IsJSet B_F := (mem_jSetUltrafilters_iff.mp hpJ) B_F hB_mem
    have h_ex := isJSet_exists_tail_shift hB_jset F M_F
    let m : ℕ+ := Classical.choose h_ex
    let a : Fin ((m : ℕ) + 1) → S := Classical.choose (Classical.choose_spec h_ex)
    let t : IncreasingTuple m :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec h_ex))
    have ht : M_F < (t.first : ℕ) ∧ ∀ f ∈ (F : Finset (ℕ+ → S)), combinatorialWord m a t f ∈ B_F :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h_ex))
    refine ⟨⟨m, a, t⟩, ?_, fun f hf ↦ (ht.2 f hf).1, fun E y hy f hf ↦ ?_⟩
    · intro E hEn hEF
      change ((S_n.data E hEn).τ.last : ℕ) < (t.first : ℕ)
      refine lt_of_le_of_lt ?_ ht.1
      have hsub : (E : Finset (ℕ+ → S)) ∈ (F : Finset (ℕ+ → S)).ssubsets :=
        Finset.mem_ssubsets.mpr hEF
      have hle : (if h : (E : Finset (ℕ+ → S)).Nonempty ∧ (E : Finset (ℕ+ → S)).card ≤ n then
          ((S_n.data ⟨(E : Finset (ℕ+ → S)), h.1⟩ h.2).τ.last : ℕ) else 0) ≤ M_F :=
        Finset.le_sup (f := fun x : { E' // E' ∈ (F : Finset (ℕ+ → S)).ssubsets } ↦
          if h : x.1.Nonempty ∧ x.1.card ≤ n then
            ((S_n.data ⟨x.1, h.1⟩ h.2).τ.last : ℕ) else 0) (Finset.mem_attach _ ⟨_, hsub⟩)
      rwa [dite_eq_left ⟨E.nonempty, hEn⟩] at hle
    · have hy_mem : (E, y) ∈ prevChainFinset n S_n.data (F : Finset (ℕ+ → S)) n :=
        prevChainFinset_mono n S_n.data (F : Finset (ℕ+ → S)) (prevChain_card_le hy)
          (mem_prevChainFinset_of_prevChain n S_n.data (F : Finset (ℕ+ → S)) hy)
      have hy_Y : y ∈ Y_F := Finset.mem_image.mpr ⟨(E, y), hy_mem, rfl⟩
      exact (Set.mem_iInter₂.mp (ht.2 f hf).2) y hy_Y
  let dataNext : ∀ F : NonemptyFinset (ℕ+ → S),
      (F : Finset (ℕ+ → S)).card ≤ n + 1 → PrefixBlock S := fun F hF ↦
    if hle : (F : Finset (ℕ+ → S)).card ≤ n then S_n.data F hle
    else (buildExact F (by omega)).1
  have hdataNext_le : ∀ (F : NonemptyFinset (ℕ+ → S)) (hF : (F : Finset (ℕ+ → S)).card ≤ n)
      (hF' : (F : Finset (ℕ+ → S)).card ≤ n + 1), dataNext F hF' = S_n.data F hF :=
    fun F hF _ ↦ dite_eq_left hF
  refine ⟨⟨dataNext, ?_, ?_⟩, fun F hF ↦ hdataNext_le F hF (hF.trans (Nat.le_succ n))⟩
  · intro F G hF hG hFG
    have hF_le : (F : Finset (ℕ+ → S)).card ≤ n := by
      have := Finset.card_lt_card hFG; omega
    dsimp only [dataNext]
    rw [dite_eq_left hF_le]
    by_cases hG_le : (G : Finset (ℕ+ → S)).card ≤ n
    · rw [dite_eq_left hG_le]; exact S_n.ord F G hF_le hG_le hFG
    · rw [dite_eq_right hG_le]; exact (buildExact G (by omega)).2.1 F hF_le hFG
  · intro k G hGcard hstrict f hf
    let lastIdx : Fin (k : ℕ) := ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩
    by_cases hlast_le : (G lastIdx : Finset (ℕ+ → S)).card ≤ n
    · have hle_all : ∀ i : Fin (k : ℕ), (G i : Finset (ℕ+ → S)).card ≤ n := fun i ↦
        (Finset.card_le_card (hstrict.monotone (Nat.le_pred_of_lt i.isLt))).trans hlast_le
      have heq : finProd k (fun i ↦ evalWord (dataNext (G i) (hGcard i)) (f i)) =
          finProd k (fun i ↦ evalWord (S_n.data (G i) (hle_all i)) (f i)) :=
        congrArg (finProd k) (funext fun i ↦
          congrArg (fun b ↦ evalWord b (f i)) (hdataNext_le (G i) (hle_all i) (hGcard i)))
      rw [heq]
      exact S_n.prod_mem k G hle_all hstrict f hf
    · have hF_eq : (G lastIdx : Finset (ℕ+ → S)).card = n + 1 := by
        have := hGcard lastIdx; omega
      cases k using PNat.recOn with
      | one =>
        rw [finProd_one]
        have hidx : (⟨0, (1 : ℕ+).pos⟩ : Fin ((1 : ℕ+) : ℕ)) = lastIdx := Fin.ext rfl
        have hnot : ¬ (G ⟨0, (1 : ℕ+).pos⟩ : Finset (ℕ+ → S)).card ≤ n := hidx ▸ hlast_le
        change evalWord (if h : _ then _ else _) _ ∈ Astar
        rw [dite_eq_right hnot]
        exact (buildExact (G ⟨0, (1 : ℕ+).pos⟩) (hidx ▸ hF_eq)).2.2.1 _ (hf _)
      | succ k' =>
        have hlen : ((k' + 1 : ℕ+) : ℕ) = (k' : ℕ) + 1 := PNat.add_coe k' 1
        have hlast_eq : lastIdx = (Fin.last (k' : ℕ)).cast hlen.symm :=
          Fin.ext (by simp [lastIdx, hlen])
        let G₁ : Fin (k' : ℕ) → NonemptyFinset (ℕ+ → S) := fun i ↦ G (i.castSucc.cast hlen.symm)
        let f₁ : Fin (k' : ℕ) → (ℕ+ → S) := fun i ↦ f (i.castSucc.cast hlen.symm)
        have hG₁sub : ∀ i : Fin (k' : ℕ),
            (G₁ i : Finset (ℕ+ → S)) ⊂ (G lastIdx : Finset (ℕ+ → S)) := fun i ↦ by
          refine hstrict (Fin.lt_def.mpr ?_)
          change (i : ℕ) < (lastIdx : ℕ)
          rw [hlast_eq]; simp [i.isLt]
        have hG₁card : ∀ i : Fin (k' : ℕ), (G₁ i : Finset (ℕ+ → S)).card ≤ n := fun i ↦ by
          have hlt := Finset.card_lt_card (hG₁sub i); omega
        have hstrict₁ : StrictMono (fun i ↦ (G₁ i : Finset (ℕ+ → S))) := fun i j hij ↦
          hstrict (Fin.castSucc_lt_castSucc_iff.mpr hij)
        have hy := finProd_prevChain n S_n.data (G lastIdx : Finset (ℕ+ → S)) k' G₁
          hG₁sub hG₁card hstrict₁ f₁ (fun i ↦ hf _)
        rw [finProd_castSucc]
        have hpref : finProd k' (fun i ↦
              evalWord (dataNext (G₁ i) (hGcard (i.castSucc.cast hlen.symm))) (f₁ i)) =
            finProd k' (fun i ↦ evalWord (S_n.data (G₁ i) (hG₁card i)) (f₁ i)) :=
          congrArg (finProd k') (funext fun i ↦
            congrArg (fun b ↦ evalWord b (f₁ i))
              (hdataNext_le (G₁ i) (hG₁card i) (hGcard (i.castSucc.cast hlen.symm))))
        have htail : evalWord (dataNext (G ((Fin.last (k' : ℕ)).cast hlen.symm))
              (hGcard ((Fin.last (k' : ℕ)).cast hlen.symm)))
              (f ((Fin.last (k' : ℕ)).cast hlen.symm)) =
            evalWord (buildExact (G lastIdx) hF_eq).1 (f lastIdx) := by
          have hnot : ¬ (G lastIdx : Finset (ℕ+ → S)).card ≤ n := hlast_le
          dsimp only [dataNext]
          rw [← hlast_eq, dite_eq_right hnot]
        rw [hpref, htail]
        exact (buildExact (G lastIdx) hF_eq).2.2.2 _ _ hy (f lastIdx) (hf lastIdx)

private noncomputable def buildStageInv {S : Type*} [Semigroup S] [DecidableEq S]
    [DecidableEq (ℕ+ → S)] {p : Ultrafilter S} (hpJ : p ∈ jSetUltrafilters S)
    {Astar : Set S} (hAstar_p : Astar ∈ p)
    (hAstar_step : ∀ ⦃x : S⦄, x ∈ Astar → (x * ·) ⁻¹' Astar ∈ p) :
    (n : ℕ) → StageInv Astar n
  | 0 =>
    { data := fun F hF ↦ absurd hF (not_le_of_gt F.nonempty.card_pos)
      ord := fun F _ hF _ _ ↦ absurd hF (not_le_of_gt F.nonempty.card_pos)
      prod_mem := fun k G hG _ _ _ ↦
        absurd (hG ⟨0, k.pos⟩) (not_le_of_gt (G ⟨0, k.pos⟩).nonempty.card_pos) }
  | n + 1 =>
    (nextStageInv hpJ hAstar_p hAstar_step n (buildStageInv hpJ hAstar_p hAstar_step n)).1

private lemma buildStageInv_data_eq_of_le {S : Type*} [Semigroup S] [DecidableEq S]
    [DecidableEq (ℕ+ → S)] {p : Ultrafilter S} (hpJ : p ∈ jSetUltrafilters S)
    {Astar : Set S} (hAstar_p : Astar ∈ p)
    (hAstar_step : ∀ ⦃x : S⦄, x ∈ Astar → (x * ·) ⁻¹' Astar ∈ p)
    {a b : ℕ} (hab : a ≤ b) (F : NonemptyFinset (ℕ+ → S))
    (hFa : (F : Finset (ℕ+ → S)).card ≤ a) (hFb : (F : Finset (ℕ+ → S)).card ≤ b) :
    (buildStageInv hpJ hAstar_p hAstar_step b).data F hFb =
      (buildStageInv hpJ hAstar_p hAstar_step a).data F hFa := by
  induction hab with
  | refl => rfl
  | @step m hm ih =>
    have hFm : (F : Finset (ℕ+ → S)).card ≤ m := hFa.trans hm
    have hstep :=
      (nextStageInv hpJ hAstar_p hAstar_step m (buildStageInv hpJ hAstar_p hAstar_step m)).2 F hFm
    exact hstep.trans (ih hFm)

private theorem exists_isCSet_of_isIdempotentElem_mem_jSetUltrafilters {S : Type*} [Semigroup S]
    {A : Set S} {p : Ultrafilter S} (hpJ : p ∈ jSetUltrafilters S)
    (hp_idem : IsIdempotentElem p) (hAp : A ∈ p) : IsCSet A := by
  classical
  let Astar : Set S := { x : S | x ∈ A ∧ (x * ·) ⁻¹' A ∈ p }
  have hAstar_sub : Astar ⊆ A := fun _ hx ↦ hx.1
  have hAstar_p : Astar ∈ p := by
    change { x : S | x ∈ A ∧ (x * ·) ⁻¹' A ∈ p } ∈ p
    have hpp : A ∈ p * p := hp_idem.eq.symm ▸ hAp
    exact Filter.inter_mem hAp (Ultrafilter.mem_mul_iff_preimage.mp hpp)
  have hAstar_step : ∀ ⦃x : S⦄, x ∈ Astar → (x * ·) ⁻¹' Astar ∈ p := by
    intro x ⟨_, hx⟩
    have hpre : (x * ·) ⁻¹' A ∈ p * p := hp_idem.eq.symm ▸ hx
    have hstep : { y : S | (y * ·) ⁻¹' ((x * ·) ⁻¹' A) ∈ p } ∈ p :=
      Ultrafilter.mem_mul_iff_preimage.mp hpre
    change { y : S | x * y ∈ A ∧ (x * y * ·) ⁻¹' A ∈ p } ∈ p
    refine Filter.mem_of_superset (Filter.inter_mem hx hstep) fun y ⟨hy1, hy2⟩ ↦ ⟨hy1, ?_⟩
    simpa only [Set.preimage_preimage, mul_assoc, Set.mem_ofPred_eq] using hy2
  let B := buildStageInv hpJ hAstar_p hAstar_step
  let m : NonemptyFinset (ℕ+ → S) → ℕ+ :=
    fun F ↦ ((B (F : Finset (ℕ+ → S)).card).data F le_rfl).m
  let α : ∀ F : NonemptyFinset (ℕ+ → S), Fin ((m F : ℕ) + 1) → S :=
    fun F ↦ ((B (F : Finset (ℕ+ → S)).card).data F le_rfl).α
  let τ : ∀ F : NonemptyFinset (ℕ+ → S), IncreasingTuple (m F) :=
    fun F ↦ ((B (F : Finset (ℕ+ → S)).card).data F le_rfl).τ
  refine isCSet_iff.mpr ⟨m, α, τ, ?_, ?_⟩
  · intro F G hFG
    have hF_le : (F : Finset (ℕ+ → S)).card ≤ (G : Finset (ℕ+ → S)).card :=
      (Finset.card_lt_card hFG).le
    have hFeq : (B (G : Finset (ℕ+ → S)).card).data F hF_le =
        (B (F : Finset (ℕ+ → S)).card).data F le_rfl :=
      buildStageInv_data_eq_of_le hpJ hAstar_p hAstar_step hF_le F le_rfl hF_le
    have hord := (B (G : Finset (ℕ+ → S)).card).ord F G hF_le le_rfl hFG
    rwa [hFeq] at hord
  · intro k G hG f hf
    let lastIdx : Fin (k : ℕ) := ⟨(k : ℕ) - 1, Nat.sub_lt k.pos Nat.one_pos⟩
    let n : ℕ := (G lastIdx : Finset (ℕ+ → S)).card
    have hG_le : ∀ i : Fin (k : ℕ), (G i : Finset (ℕ+ → S)).card ≤ n := fun i ↦
      Finset.card_le_card (hG.monotone (Nat.le_pred_of_lt i.isLt))
    have heq : finProd k (fun i ↦ combinatorialWord (m (G i)) (α (G i)) (τ (G i)) (f i)) =
        finProd k (fun i ↦ evalWord ((B n).data (G i) (hG_le i)) (f i)) :=
      congrArg (finProd k) (funext fun i ↦ by
        have hdeq : (B n).data (G i) (hG_le i) =
            (B (G i : Finset (ℕ+ → S)).card).data (G i) le_rfl :=
          buildStageInv_data_eq_of_le hpJ hAstar_p hAstar_step (hG_le i) (G i) le_rfl (hG_le i)
        change evalWord ((B (G i : Finset (ℕ+ → S)).card).data (G i) le_rfl) (f i) = _
        rw [← hdeq])
    rw [heq]
    exact hAstar_sub ((B n).prod_mem k G hG_le hG f hf)

/-- **Algebraic characterization of combinatorial $C$ sets**: in any nonempty semigroup `S`, a
subset `A ⊆ S` is a combinatorial $C$ set (`Semigroup.IsCSet A`) if and only if `A ∈ p` for some
idempotent ultrafilter `p ∈ Semigroup.jSetUltrafilters S`. -/
theorem isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters {S : Type*} [Semigroup S]
    [Nonempty S] {A : Set S} :
    IsCSet A ↔ ∃ p ∈ jSetUltrafilters S, IsIdempotentElem p ∧ A ∈ p :=
  ⟨exists_idempotent_mem_jSetUltrafilters_of_isCSet,
    fun ⟨_, hpJ, hp_idem, hAp⟩ ↦
      exists_isCSet_of_isIdempotentElem_mem_jSetUltrafilters hpJ hp_idem hAp⟩

end AlgebraicChar
end Semigroup

namespace AddSemigroup

/-- Additive algebraic characterization of combinatorial $C$ sets in `Multiplicative S`: for any
nonempty additive semigroup `S`, `Multiplicative.toAdd ⁻¹' A` is a $C$ set if and only if `A`
belongs to an additively idempotent ultrafilter `p + p = p` whose members all preimage to $J$
sets. -/
theorem isCSet_iff_exists_isIdempotent_add_jSet {S : Type*} [AddSemigroup S] [Nonempty S]
    {A : Set S} :
    Semigroup.IsCSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S)) ↔
      ∃ p : Ultrafilter S, p + p = p ∧
        (∀ B ∈ p, Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' B : Set (Multiplicative S))) ∧
        A ∈ p := by
  have _ : Nonempty (Multiplicative S) := ‹Nonempty S›.map Multiplicative.ofAdd
  rw [Semigroup.isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters]
  constructor
  · rintro ⟨q, hqJ, hq_idem, hAq⟩
    refine ⟨(Ultrafilter.multiplicativeHomeomorph S).symm q, ?_, fun B hB ↦ ?_, hAq⟩
    · rw [← Ultrafilter.multiplicativeHomeomorph_symm_mul, hq_idem.eq]
    · exact (Semigroup.mem_jSetUltrafilters_iff.mp hqJ) (Multiplicative.toAdd ⁻¹' B) hB
  · rintro ⟨p, hp_idem, hpJ, hAp⟩
    refine ⟨Ultrafilter.multiplicativeHomeomorph S p, ?_, ?_, hAp⟩
    · rw [Semigroup.mem_jSetUltrafilters_iff]
      intro C hCp
      have hC' : Multiplicative.ofAdd ⁻¹' C ∈ p := hCp
      have hpre : Multiplicative.toAdd ⁻¹' (Multiplicative.ofAdd ⁻¹' C) = C := by
        ext x; rfl
      rw [← hpre]
      exact hpJ _ hC'
    · rw [Ultrafilter.multiplicativeHomeomorph_apply]
      exact (Ultrafilter.isIdempotentElem_map_ofAdd_iff p).mpr hp_idem

/-- Ultrafilter characterization of `AddSemigroup.IsCommCSet` via `Semigroup.jSetUltrafilters` on
`Multiplicative S`. -/
theorem isCommCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters {S : Type*}
    [AddCommSemigroup S] [Nonempty S] {A : Set S} :
    IsCommCSet A ↔
      ∃ p ∈ Semigroup.jSetUltrafilters (Multiplicative S),
        IsIdempotentElem p ∧ Multiplicative.toAdd ⁻¹' A ∈ p := by
  have _ : Nonempty (Multiplicative S) := ‹Nonempty S›.map Multiplicative.ofAdd
  rw [isCommCSet_iff_isCSet, Semigroup.isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters]

/-- Ultrafilter characterization of `AddSemigroup.IsCommCSet` via additive idempotent ultrafilters
on `S`. -/
theorem isCommCSet_iff_exists_isIdempotent_add_jSet {S : Type*} [AddCommSemigroup S]
    [Nonempty S] {A : Set S} :
    IsCommCSet A ↔
      ∃ p : Ultrafilter S, p + p = p ∧
        (∀ B ∈ p, Semigroup.IsJSet (Multiplicative.toAdd ⁻¹' B : Set (Multiplicative S))) ∧
        A ∈ p := by
  rw [isCommCSet_iff_isCSet, isCSet_iff_exists_isIdempotent_add_jSet]

end AddSemigroup

/-! ### 2. The Central Sets Theorem -/

namespace Semigroup

/-- **General Central Sets Theorem (quasi-central case)**: every quasi-central subset of a
semigroup `S` is a combinatorial $C$ set. -/
theorem IsQuasiCentralSet.isCSet {S : Type*} [Semigroup S] {A : Set S}
    (hA : IsQuasiCentralSet A) : IsCSet A := by
  have _ : Nonempty S := let ⟨x, _⟩ := hA.nonempty; ⟨x⟩
  obtain ⟨p, hpcl, hp_idem, hAp⟩ := isQuasiCentralSet_iff.mp hA
  exact isCSet_iff_exists_isIdempotentElem_mem_jSetUltrafilters.mpr
    ⟨p, closure_smallestIdeal_subset_jSetUltrafilters hpcl, hp_idem, hAp⟩

/-- **General Central Sets Theorem**: every central subset (`PaperLib.Set.IsCentralSet`) of a
semigroup `S` is a combinatorial $C$ set. -/
theorem isCSet_of_isCentralSet {S : Type*} [Semigroup S] {A : Set S}
    (hA : PaperLib.Set.IsCentralSet A) :
    IsCSet A :=
  (Set.IsCentralSet.isQuasiCentralSet hA).isCSet

end Semigroup

namespace AddSemigroup

/-- Every additively quasi-central subset of an additive semigroup `S` is a $C$ set in
`Multiplicative S`. -/
theorem IsQuasiCentralSet.isCSet {S : Type*} [AddSemigroup S] {A : Set S}
    (hA : IsQuasiCentralSet A) :
    Semigroup.IsCSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S)) :=
  Semigroup.IsQuasiCentralSet.isCSet (isQuasiCentralSet_iff_multiplicative.mp hA)

/-- Every additively central subset (`PaperLib.Set.IsAddCentralSet`) of an additive semigroup `S`
is a $C$ set in `Multiplicative S`. -/
theorem isCSet_of_isAddCentralSet {S : Type*} [AddSemigroup S] {A : Set S}
    (hA : PaperLib.Set.IsAddCentralSet A) :
    Semigroup.IsCSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S)) :=
  (Set.IsAddCentralSet.isQuasiCentralSet hA).isCSet

/-- In any commutative additive semigroup `S`, every combinatorial $C$ set in `Multiplicative S`
satisfies `AddSemigroup.IsCommCSet`. -/
theorem IsCSet.isCommCSet {S : Type*} [AddCommSemigroup S] {A : Set S}
    (hA : Semigroup.IsCSet (Multiplicative.toAdd ⁻¹' A : Set (Multiplicative S))) :
    IsCommCSet A :=
  isCommCSet_iff_isCSet.mpr hA

/-- **Commutative Central Sets Theorem (quasi-central case)**: every additively quasi-central
subset of an `AddCommSemigroup S` satisfies `AddSemigroup.IsCommCSet`. -/
theorem IsQuasiCentralSet.isCommCSet {S : Type*} [AddCommSemigroup S] {A : Set S}
    (hA : IsQuasiCentralSet A) : IsCommCSet A :=
  IsCSet.isCommCSet hA.isCSet

/-- **Commutative Central Sets Theorem**: every additively central subset
(`PaperLib.Set.IsAddCentralSet`) of an `AddCommSemigroup S` satisfies `AddSemigroup.IsCommCSet`. -/
theorem isCommCSet_of_isAddCentralSet {S : Type*} [AddCommSemigroup S] {A : Set S}
    (hA : PaperLib.Set.IsAddCentralSet A) : IsCommCSet A :=
  (Set.IsAddCentralSet.isQuasiCentralSet hA).isCommCSet

end AddSemigroup

/-! ### 3. Concrete `[Nontrivial]` Parity Witnesses on `(ℕ, +)` -/

section Witnesses

namespace AddSemigroup

/-- Positive `[Nontrivial]` witness: the even natural numbers satisfy `AddSemigroup.IsCommCSet` in
`(ℕ, +)`. -/
theorem isCommCSet_even_nat : IsCommCSet { n : ℕ | Even n } :=
  isCommCSet_of_isAddCentralSet isCentralSet_even_nat

/-- Negative `[Nontrivial]` witness: the odd natural numbers do not satisfy
`AddSemigroup.IsCommCSet` in `(ℕ, +)`. -/
theorem not_isCommCSet_odd_nat : ¬ IsCommCSet { n : ℕ | Odd n } := by
  intro hC
  obtain ⟨p, hp_idem, _, hodd⟩ := isCommCSet_iff_exists_isIdempotent_add_jSet.mp hC
  obtain ⟨n, hn_even, hn_odd⟩ :=
    p.nonempty_of_mem (Filter.inter_mem (even_mem_of_isIdempotentElem_add hp_idem) hodd)
  exact (Nat.not_odd_iff_even.mpr hn_even) hn_odd

end AddSemigroup

end Witnesses

end
