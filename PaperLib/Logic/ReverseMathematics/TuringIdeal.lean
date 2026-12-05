module

public import TauCeti.Computability.Jump.Basic

import PaperLib.Computability.TuringDegree.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Turing Ideals, Coded Total Functions, and $\Pi^1_2$ $\omega$-Model Separation

This module develops the computability-theoretic $\omega$-model foundations of second-order
reverse mathematics: truth-table reducibility (`TruthTableReducible`) and its bridges to `≤₁`, `≤₀`,
and `≤ᵀ`; Turing ideals (`IsTuringIdeal`) and their reducibility, boolean, Cantor-section, and
intersection closures; the minimum Turing ideal $\mathsf{REC}$ (`computableOmegaModel`) and its
separation from `(∅ : Set ℕ).jump`, `∅`, and `{∅}`; Cantor-paired function graphs (`cantorGraph`),
coded total functions (`IsCodedFunction`), and `(cantorGraph f).oracle ≤ᵀ X.oracle ↔
ComputableIn {X.oracle} f`; and ascending-chain ideals (`chainOmegaModel`), principal ideals
(`principalTuringIdeal`), and Lerman--Solomon--Towsner $\Pi^1_2$ separation (`ModelsPi12Set`,
`ModelsPi12Fun`).

## Main declarations

- `TruthTableReducible`, `truthTableReducible_refl`, `TruthTableReducible.trans`,
  `ManyOneReducible.truthTableReducible`, `TruthTableReducible.turingReducible_oracle`,
  `truthTableReducible_compl`.
- `IsTuringIdeal`, `IsTuringIdeal.turingJoin_mem_iff`, `IsTuringIdeal.mem_of_computablePred`,
  `IsTuringIdeal.compl_mem`, `IsTuringIdeal.union_mem`, `IsTuringIdeal.inter_mem`,
  `IsTuringIdeal.diff_mem`, `IsTuringIdeal.symmDiff_mem`, `IsTuringIdeal.pair_section_mem`,
  `IsTuringIdeal.inter`, `isTuringIdeal_sInter`.
- `computableOmegaModel`, `isTuringIdeal_computableOmegaModel`, `computableOmegaModel_subset`,
  `sInter_isTuringIdeal_eq_computableOmegaModel`, `jump_empty_notMem_computableOmegaModel`.
- `cantorGraph`, `IsCodedFunction`, `turingReducible_cantorGraph_iff`,
  `isCodedFunction_computableOmegaModel_iff`,
  `IsTuringIdeal.isCodedFunction_iff_exists_computableIn`, `IsTuringIdeal.isCodedFunction_comp`,
  `IsTuringIdeal.mem_iff_isCodedFunction_indicator`.
- `chainOmegaModel`, `principalTuringIdeal`, `isTuringIdeal_chainOmegaModel`,
  `chainOmegaModel_eq_sInter`, `isTuringIdeal_principalTuringIdeal`, `ModelsPi12Set`,
  `ModelsPi12Fun`, `modelsPi12Fun_iff_modelsPi12Set`, `pi12_chain_separation_set_set`,
  `pi12_chain_separation_fun_set`, `pi12_chain_separation_fun_fun`,
  `computableOmegaModel_pi12_separation`.
-/

@[expose] public section

open scoped Computability

section TruthTableReducibility

private theorem computableIn_list_map_nat {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f : α → List ℕ} {g : α → ℕ → β}
    (hf : ComputableIn O f) (hg : ComputableIn₂ O g) :
    ComputableIn O (fun a ↦ (f a).map (g a)) := by
  have hstep : ComputableIn₂ O (fun a i ↦ g a ((f a).getD i 0)) :=
    hg.comp (ComputableIn.fst.pair ((Primrec.list_getD 0).computableIn.comp
      ((hf.comp ComputableIn.fst).pair ComputableIn.snd)))
  refine ((ComputableIn₂.list_range_map hstep).comp
    (ComputableIn.id.pair (Primrec.list_length.computableIn.comp hf))).of_eq fun a ↦ ?_
  refine congrArg Part.some (List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_)
  simp [List.getD_eq_getElem?_getD, show i < (f a).length by simpa using h₂]

private theorem computable_list_map_nat {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List ℕ} {g : α → ℕ → β} (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun a ↦ (f a).map (g a)) :=
  recursiveIn_empty_iff.1 (computableIn_list_map_nat (O := ∅) hf.computableIn hg.computableIn)

/-- Truth-table reducibility $A \le_{\mathrm{tt}} B$ via computable query lists and evaluator. -/
def TruthTableReducible (A B : Set ℕ) : Prop :=
  ∃ (q : ℕ → List ℕ) (e : ℕ → List Bool → Bool), Computable q ∧ Computable₂ e ∧
    ∀ n, n ∈ A ↔ e n ((q n).map (fun x ↦ @decide (x ∈ B) (Classical.propDecidable _))) = true

/-- Definitional unfolding of `TruthTableReducible`. -/
theorem truthTableReducible_def (A B : Set ℕ) :
    TruthTableReducible A B = ∃ (q : ℕ → List ℕ) (e : ℕ → List Bool → Bool),
      Computable q ∧ Computable₂ e ∧
        ∀ n, n ∈ A ↔ e n ((q n).map (fun x ↦ @decide (x ∈ B) (Classical.propDecidable _))) = true :=
  rfl

/-- Equivalence characterization of `TruthTableReducible`. -/
@[grind =] theorem truthTableReducible_iff {A B : Set ℕ} :
    TruthTableReducible A B ↔ ∃ (q : ℕ → List ℕ) (e : ℕ → List Bool → Bool),
      Computable q ∧ Computable₂ e ∧
        ∀ n, n ∈ A ↔ e n ((q n).map (fun x ↦ @decide (x ∈ B) (Classical.propDecidable _))) = true :=
  Iff.rfl

variable {A B C : Set ℕ}

/-- Every many-one reduction $(x \in A) \le_0 (x \in B)$ induces $A \le_{\mathrm{tt}} B$. -/
theorem ManyOneReducible.truthTableReducible (h : (· ∈ A) ≤₀ (· ∈ B)) :
    TruthTableReducible A B := by
  obtain ⟨f, hf, hAB⟩ := h
  refine ⟨fun n ↦ [f n], fun _ bs ↦ bs.getD 0 false,
    Computable.list_cons.comp hf (Computable.const []),
    ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)).to_comp.to₂, fun n ↦ ?_⟩
  simp [hAB n]

/-- Every one-one reduction $(x \in A) \le_1 (x \in B)$ induces $A \le_{\mathrm{tt}} B$. -/
theorem OneOneReducible.truthTableReducible (h : (· ∈ A) ≤₁ (· ∈ B)) : TruthTableReducible A B :=
  h.to_many_one.truthTableReducible

/-- Truth-table reducibility is reflexive on subsets of $\mathbb{N}$. -/
@[refl] theorem truthTableReducible_refl (A : Set ℕ) : TruthTableReducible A A :=
  (manyOneReducible_refl (· ∈ A)).truthTableReducible

namespace TruthTableReducible

/-- Reflexivity instance for `TruthTableReducible`. -/
instance instStdRefl : Std.Refl TruthTableReducible := ⟨truthTableReducible_refl⟩

end TruthTableReducible

/-- Truth-table reducibility is transitive via query flattening and blockwise answer decoding. -/
@[trans] theorem TruthTableReducible.trans
    (hAB : TruthTableReducible A B) (hBC : TruthTableReducible B C) : TruthTableReducible A C := by
  obtain ⟨q₁, e₁, hq₁, he₁, h₁⟩ := hAB; obtain ⟨q₂, e₂, hq₂, he₂, h₂⟩ := hBC
  let q₃ : ℕ → List ℕ := fun n ↦ ((q₁ n).map q₂).flatten
  have hq₃ : Computable q₃ :=
    Primrec.list_flatten.to_comp.comp (computable_list_map_nat hq₁ (hq₂.comp Computable.snd).to₂)
  let step : (ℕ × List Bool) → ℕ × (List Bool × List Bool) → List Bool × List Bool := fun p st ↦
    let x := (q₁ p.1).getD st.1 0
    (st.2.1 ++ [e₂ x (st.2.2.take (q₂ x).length)], st.2.2.drop (q₂ x).length)
  have hstep : Computable₂ step := by
    let W := (ℕ × List Bool) × (ℕ × (List Bool × List Bool))
    have hx : Computable (fun w : W ↦ (q₁ w.1.1).getD w.2.1 0) :=
      (Primrec.list_getD 0).to_comp.comp (hq₁.comp (Computable.fst.comp Computable.fst))
        (Computable.fst.comp Computable.snd)
    have hm : Computable (fun w : W ↦ (q₂ ((q₁ w.1.1).getD w.2.1 0)).length) :=
      Computable.list_length.comp (hq₂.comp hx)
    have hrem : Computable (fun w : W ↦ w.2.2.2) :=
      Computable.snd.comp (Computable.snd.comp Computable.snd)
    have hacc : Computable (fun w : W ↦ w.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    exact (Computable.pair
      (Computable.list_concat.comp hacc (he₂.comp hx (Primrec.list_take.to_comp.comp hm hrem)))
      (Primrec.list_drop.to_comp.comp hm hrem)).to₂
  let decodeRows : ℕ × List Bool → List Bool := fun p ↦
    (Nat.rec (motive := fun _ ↦ List Bool × List Bool) ([], p.2) (fun i st ↦ step p (i, st))
      (q₁ p.1).length).1
  have hdec : Computable decodeRows := Computable.fst.comp <|
    Computable.nat_rec (Computable.list_length.comp (hq₁.comp Computable.fst))
      ((Computable.const []).pair Computable.snd) hstep
  refine ⟨q₃, fun n bs ↦ e₁ n (decodeRows (n, bs)), hq₃, (he₁.comp Computable.fst hdec).to₂,
    fun n ↦ ?_⟩
  let χB : ℕ → Bool := fun x ↦ @decide (x ∈ B) (Classical.propDecidable _)
  let χC : ℕ → Bool := fun x ↦ @decide (x ∈ C) (Classical.propDecidable _)
  have hχ : ∀ x, e₂ x ((q₂ x).map χC) = χB x := fun x ↦ by
    by_cases hx : x ∈ B
    · simp only [χB, hx, decide_true]; exact (h₂ x).1 hx
    · simp only [χB, hx, decide_false, Bool.eq_false_iff]; exact mt (h₂ x).2 hx
  let initBs : List Bool := (((q₁ n).map q₂).flatten).map χC
  have hrec : ∀ k ≤ (q₁ n).length, ∀ rest : List Bool,
      Nat.rec (motive := fun _ ↦ List Bool × List Bool)
        ([], (((q₁ n).take k).map q₂).flatten.map χC ++ rest)
        (fun i st ↦ step (n, initBs) (i, st)) k = (((q₁ n).take k).map χB, rest) := by
    intro k hk
    induction k with
    | zero => intro rest; simp
    | succ k ih =>
      intro rest
      have hlt : k < (q₁ n).length := Nat.lt_of_succ_le hk
      rw [List.take_succ_eq_append_getElem hlt,
        show (q₁ n)[k] = (q₁ n).getD k 0 by simp [List.getD_eq_getElem?_getD, hlt]]
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
      have hih := ih (Nat.le_of_lt hlt) ((q₂ ((q₁ n).getD k 0)).map χC ++ rest)
      change step (n, initBs) (k, Nat.rec (motive := fun _ ↦ List Bool × List Bool)
        ([], (((q₁ n).take k).map q₂).flatten.map χC ++ ((q₂ ((q₁ n).getD k 0)).map χC ++ rest))
        (fun i st ↦ step (n, initBs) (i, st)) k) = _
      rw [hih]; dsimp only [step]
      have hlen_eq : ((q₂ ((q₁ n).getD k 0)).map χC).length = (q₂ ((q₁ n).getD k 0)).length :=
        List.length_map _
      rw [← hlen_eq, List.take_left, List.drop_left, hχ]
  have hfull : decodeRows (n, initBs) = (q₁ n).map χB := by
    simpa only [decodeRows, List.take_length, List.append_nil] using
      congrArg Prod.fst (hrec (q₁ n).length le_rfl [])
  change n ∈ A ↔ e₁ n (decodeRows (n, initBs)) = true
  rw [hfull]; exact h₁ n

namespace TruthTableReducible

/-- Transitivity instance for `TruthTableReducible`. -/
instance instIsTrans : IsTrans (Set ℕ) TruthTableReducible :=
  ⟨fun _ _ _ ↦ TruthTableReducible.trans⟩

end TruthTableReducible

/-- Every truth-table reduction $A \le_{\mathrm{tt}} B$ induces $A.\mathrm{oracle} \le_T
B.\mathrm{oracle}$. -/
theorem TruthTableReducible.turingReducible_oracle (h : TruthTableReducible A B) :
    A.oracle ≤ᵀ B.oracle := by
  obtain ⟨q, e, hq, he, hAB⟩ := h
  rw [Set.turingReducible_iff_computableIn_indicator]
  have hχB : ComputableIn {B.oracle} (fun x ↦ @decide (x ∈ B) (Classical.propDecidable _)) := by
    refine (Primrec.beq.computableIn.comp
      ((Set.computableIn_indicator B).pair (ComputableIn.const 1))).of_eq fun x ↦ ?_
    by_cases hx : x ∈ B <;> simp [hx]
  have hmap : ComputableIn {B.oracle}
      (fun n ↦ (q n).map (fun x ↦ @decide (x ∈ B) (Classical.propDecidable _))) :=
    computableIn_list_map_nat hq.computableIn (hχB.comp ComputableIn.snd)
  have heval : ComputableIn {B.oracle}
      (fun n ↦ e n ((q n).map (fun x ↦ @decide (x ∈ B) (Classical.propDecidable _)))) :=
    he.computableIn.comp (ComputableIn.id.pair hmap)
  refine ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
    heval).of_eq fun n ↦ ?_
  by_cases hn : n ∈ A
  · simp [hn, (hAB n).1 hn]
  · simp [hn, Bool.eq_false_iff.2 (mt (hAB n).2 hn)]

/-- The complement $A^c$ of any subset $A \subseteq \mathbb{N}$ is truth-table reducible to $A$. -/
theorem truthTableReducible_compl (A : Set ℕ) : TruthTableReducible Aᶜ A := by
  refine ⟨fun n ↦ [n], fun _ bs ↦ !(bs.getD 0 false),
    Computable.list_cons.comp Computable.id (Computable.const []),
    (Primrec.not.comp ((Primrec.list_getD false).comp Primrec.snd (Primrec.const 0))).to_comp.to₂,
    fun n ↦ ?_⟩
  by_cases hn : n ∈ A <;> simp [hn]

/-- Every computable set $A \subseteq \mathbb{N}$ is truth-table reducible to any $B$. -/
theorem truthTableReducible_of_computablePred (hA : ComputablePred (· ∈ A)) (B : Set ℕ) :
    TruthTableReducible A B := by
  classical
  have hdec : Computable (fun n ↦ (if n ∈ A then 1 else 0) == 1) :=
    Primrec.beq.to_comp.comp (hA.ite (Computable.const 1) (Computable.const 0)) (Computable.const 1)
  refine ⟨fun _ ↦ [], fun n _ ↦ (if n ∈ A then 1 else 0) == 1, Computable.const [],
    (hdec.comp Computable.fst).to₂, fun n ↦ ?_⟩
  by_cases hn : n ∈ A <;> simp [hn]

/-- For every $Z \subseteq \mathbb{N}$, its jump $Z'$ is not truth-table reducible to $Z$. -/
theorem not_jump_truthTableReducible (Z : Set ℕ) : ¬ TruthTableReducible Z.jump Z :=
  fun h ↦ Set.not_jump_turingReducible Z h.turingReducible_oracle

/-- Nontrivial positive witness: there exist $A \ne B$ with $A \le_{\mathrm{tt}} B$. -/
theorem exists_truthTableReducible : ∃ A B : Set ℕ, A ≠ B ∧ TruthTableReducible A B :=
  ⟨Set.univ, ∅, fun h ↦ by simpa using Set.ext_iff.1 h 0,
    by simpa using truthTableReducible_compl (∅ : Set ℕ)⟩

/-- Nontrivial negative witness: there exist $A, B$ with $\neg(A \le_{\mathrm{tt}} B)$. -/
theorem exists_not_truthTableReducible : ∃ A B : Set ℕ, ¬ TruthTableReducible A B :=
  ⟨(∅ : Set ℕ).jump, ∅, not_jump_truthTableReducible ∅⟩

end TruthTableReducibility

section TuringIdeals

/-- An $\omega$-model $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ is a *Turing ideal* if it is
nonempty, downward closed under `≤ᵀ`, and closed under `Set.turingJoin`. -/
def IsTuringIdeal (M : Set (Set ℕ)) : Prop :=
  M.Nonempty ∧ (∀ ⦃A B : Set ℕ⦄, B ∈ M → A.oracle ≤ᵀ B.oracle → A ∈ M) ∧
    ∀ ⦃A B : Set ℕ⦄, A ∈ M → B ∈ M → A.turingJoin B ∈ M

/-- Definitional unfolding of `IsTuringIdeal`. -/
theorem isTuringIdeal_def (M : Set (Set ℕ)) :
    IsTuringIdeal M = (M.Nonempty ∧ (∀ ⦃A B : Set ℕ⦄, B ∈ M → A.oracle ≤ᵀ B.oracle → A ∈ M) ∧
      ∀ ⦃A B : Set ℕ⦄, A ∈ M → B ∈ M → A.turingJoin B ∈ M) := rfl

/-- Equivalence characterization of `IsTuringIdeal`. -/
@[grind =] theorem isTuringIdeal_iff {M : Set (Set ℕ)} :
    IsTuringIdeal M ↔ M.Nonempty ∧ (∀ ⦃A B : Set ℕ⦄, B ∈ M → A.oracle ≤ᵀ B.oracle → A ∈ M) ∧
      ∀ ⦃A B : Set ℕ⦄, A ∈ M → B ∈ M → A.turingJoin B ∈ M := Iff.rfl

private theorem oneOneReducible_pair_mem (A : Set ℕ) (x : ℕ) :
    (fun y ↦ Nat.pair x y ∈ A) ≤₁ (· ∈ A) :=
  ⟨fun y ↦ Nat.pair x y, (Primrec₂.natPair.comp (Primrec.const x) Primrec.id).to_comp,
    fun _ _ h ↦ (Nat.pair_eq_pair.1 h).2, fun _ ↦ Iff.rfl⟩

namespace IsTuringIdeal

variable {M M₁ M₂ : Set (Set ℕ)} {A B : Set ℕ}

/-- Every Turing ideal is nonempty. -/
theorem nonempty (hM : IsTuringIdeal M) : M.Nonempty := hM.1

/-- Membership in a Turing ideal is downward closed under `≤ᵀ`. -/
theorem mem_of_turingReducible (hM : IsTuringIdeal M) (hB : B ∈ M) (hAB : A.oracle ≤ᵀ B.oracle) :
    A ∈ M := hM.2.1 hB hAB

/-- Every Turing ideal is closed under `Set.turingJoin`. -/
theorem turingJoin_mem (hM : IsTuringIdeal M) (hA : A ∈ M) (hB : B ∈ M) : A.turingJoin B ∈ M :=
  hM.2.2 hA hB

/-- Membership in a Turing ideal transfers across `TuringEquivalent` set oracles. -/
theorem mem_of_turingEquivalent (hM : IsTuringIdeal M) (hB : B ∈ M) (hAB : A.oracle ≡ᵀ B.oracle) :
    A ∈ M := hM.mem_of_turingReducible hB hAB.1

/-- Membership in a Turing ideal is invariant under `≡ᵀ`. -/
theorem mem_congr_turingEquivalent (hM : IsTuringIdeal M) (hAB : A.oracle ≡ᵀ B.oracle) :
    A ∈ M ↔ B ∈ M :=
  ⟨fun hA ↦ hM.mem_of_turingEquivalent hA hAB.symm, fun hB ↦ hM.mem_of_turingEquivalent hB hAB⟩

/-- Membership in a Turing ideal is downward closed under truth-table reducibility. -/
theorem mem_of_truthTableReducible (hM : IsTuringIdeal M) (hB : B ∈ M)
    (hAB : TruthTableReducible A B) : A ∈ M :=
  hM.mem_of_turingReducible hB hAB.turingReducible_oracle

/-- Membership in a Turing ideal is downward closed under many-one reducibility `≤₀`. -/
theorem mem_of_manyOneReducible (hM : IsTuringIdeal M) (hB : B ∈ M) (hAB : (· ∈ A) ≤₀ (· ∈ B)) :
    A ∈ M := hM.mem_of_turingReducible hB hAB.turingReducible_oracle

/-- Membership in a Turing ideal is downward closed under one-one reducibility `≤₁`. -/
theorem mem_of_oneOneReducible (hM : IsTuringIdeal M) (hB : B ∈ M) (hAB : (· ∈ A) ≤₁ (· ∈ B)) :
    A ∈ M := hM.mem_of_manyOneReducible hB hAB.to_many_one

/-- Parity join characterization: $A \oplus B \in \mathcal{M}$ iff $A, B \in \mathcal{M}$. -/
theorem turingJoin_mem_iff (hM : IsTuringIdeal M) : A.turingJoin B ∈ M ↔ A ∈ M ∧ B ∈ M :=
  ⟨fun h ↦ ⟨hM.mem_of_turingReducible h (Set.oracle_turingReducible_turingJoin_left A B),
      hM.mem_of_turingReducible h (Set.oracle_turingReducible_turingJoin_right A B)⟩,
    fun ⟨hA, hB⟩ ↦ hM.turingJoin_mem hA hB⟩

/-- Every computable subset $A \subseteq \mathbb{N}$ belongs to every Turing ideal. -/
theorem mem_of_computablePred (hM : IsTuringIdeal M) (hA : ComputablePred (· ∈ A)) : A ∈ M :=
  let ⟨_, hB₀⟩ := hM.nonempty
  hM.mem_of_turingReducible hB₀ (((Set.partrec_oracle_iff A).2 hA).turingReducible)

/-- Every Turing ideal contains $\emptyset \subseteq \mathbb{N}$. -/
theorem empty_mem (hM : IsTuringIdeal M) : (∅ : Set ℕ) ∈ M :=
  let ⟨B₀, hB₀⟩ := hM.nonempty; hM.mem_of_turingReducible hB₀ (Set.empty_turingReducible B₀.oracle)

/-- Every Turing ideal is closed under set complementation $A \mapsto A^c$. -/
theorem compl_mem (hM : IsTuringIdeal M) (hA : A ∈ M) : Aᶜ ∈ M :=
  hM.mem_of_truthTableReducible hA (truthTableReducible_compl A)

/-- In any Turing ideal $\mathcal{M}$, $A^c \in \mathcal{M} \iff A \in \mathcal{M}$. -/
theorem compl_mem_iff (hM : IsTuringIdeal M) : Aᶜ ∈ M ↔ A ∈ M :=
  ⟨fun h ↦ compl_compl A ▸ hM.compl_mem h, hM.compl_mem⟩

/-- Every Turing ideal contains $\mathbb{N}$. -/
theorem univ_mem (hM : IsTuringIdeal M) : (Set.univ : Set ℕ) ∈ M :=
  Set.compl_empty ▸ hM.compl_mem hM.empty_mem

/-- Every Turing ideal has at least two distinct elements ($\emptyset$ and $\mathbb{N}$). -/
theorem nontrivial (hM : IsTuringIdeal M) : M.Nontrivial :=
  ⟨∅, hM.empty_mem, Set.univ, hM.univ_mem, fun h ↦ by simpa using Set.ext_iff.1 h 0⟩

/-- Every Turing ideal is closed under binary union $A \cup B$. -/
theorem union_mem (hM : IsTuringIdeal M) (hA : A ∈ M) (hB : B ∈ M) : A ∪ B ∈ M :=
  hM.mem_of_turingReducible (hM.turingJoin_mem hA hB)
    (Set.union_turingReducible (Set.oracle_turingReducible_turingJoin_left A B)
      (Set.oracle_turingReducible_turingJoin_right A B))

/-- Every Turing ideal is closed under binary intersection $A \cap B$. -/
theorem inter_mem (hM : IsTuringIdeal M) (hA : A ∈ M) (hB : B ∈ M) : A ∩ B ∈ M := by
  simpa using hM.compl_mem (hM.union_mem (hM.compl_mem hA) (hM.compl_mem hB))

/-- Every Turing ideal is closed under set difference $A \setminus B$. -/
theorem diff_mem (hM : IsTuringIdeal M) (hA : A ∈ M) (hB : B ∈ M) : A \ B ∈ M := by
  rw [Set.sdiff_eq]; exact hM.inter_mem hA (hM.compl_mem hB)

/-- Every Turing ideal is closed under symmetric difference $A \triangle B$. -/
theorem symmDiff_mem (hM : IsTuringIdeal M) (hA : A ∈ M) (hB : B ∈ M) : symmDiff A B ∈ M :=
  Set.symmDiff_def A B ▸ hM.union_mem (hM.diff_mem hA hB) (hM.diff_mem hB hA)

/-- Every Turing ideal is closed under Cantor sections $\{y \mid \langle x, y \rangle \in A\}$. -/
theorem pair_section_mem (hM : IsTuringIdeal M) (hA : A ∈ M) (x : ℕ) :
    {y : ℕ | Nat.pair x y ∈ A} ∈ M :=
  hM.mem_of_oneOneReducible hA (oneOneReducible_pair_mem A x)

/-- Binary intersection of two Turing ideals is a Turing ideal. -/
theorem inter (h₁ : IsTuringIdeal M₁) (h₂ : IsTuringIdeal M₂) : IsTuringIdeal (M₁ ∩ M₂) :=
  ⟨⟨∅, h₁.empty_mem, h₂.empty_mem⟩,
    fun _ _ hB hAB ↦ ⟨h₁.mem_of_turingReducible hB.1 hAB, h₂.mem_of_turingReducible hB.2 hAB⟩,
    fun _ _ hA hB ↦ ⟨h₁.turingJoin_mem hA.1 hB.1, h₂.turingJoin_mem hA.2 hB.2⟩⟩

end IsTuringIdeal

/-- The full power set $\mathcal{P}(\mathbb{N})$ is a Turing ideal. -/
theorem isTuringIdeal_univ : IsTuringIdeal (Set.univ : Set (Set ℕ)) :=
  ⟨⟨∅, Set.mem_univ ∅⟩, fun _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ ↦ Set.mem_univ _⟩

/-- Arbitrary intersection $\bigcap \mathcal{S}$ of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_sInter {S : Set (Set (Set ℕ))} (hS : ∀ M ∈ S, IsTuringIdeal M) :
    IsTuringIdeal (⋂₀ S) :=
  ⟨⟨∅, fun M hM ↦ (hS M hM).empty_mem⟩,
    fun _ _ hB hAB M hM ↦ (hS M hM).mem_of_turingReducible (hB M hM) hAB,
    fun _ _ hA hB M hM ↦ (hS M hM).turingJoin_mem (hA M hM) (hB M hM)⟩

/-- Any indexed intersection $\bigcap_i \mathcal{M}_i$ of Turing ideals is a Turing ideal. -/
theorem isTuringIdeal_iInter {ι : Sort*} {M : ι → Set (Set ℕ)} (hM : ∀ i, IsTuringIdeal (M i)) :
    IsTuringIdeal (⋂ i, M i) := by
  rw [← Set.sInter_range]; exact isTuringIdeal_sInter (by rintro _ ⟨i, rfl⟩; exact hM i)

/-- The empty collection $\emptyset \subseteq \mathcal{P}(\mathbb{N})$ is not a Turing ideal. -/
theorem not_isTuringIdeal_empty : ¬ IsTuringIdeal (∅ : Set (Set ℕ)) :=
  fun h ↦ by obtain ⟨_, hx⟩ := h.nonempty; exact hx

/-- The singleton $\{\emptyset\} \subseteq \mathcal{P}(\mathbb{N})$ is not a Turing ideal. -/
theorem not_isTuringIdeal_singleton_empty : ¬ IsTuringIdeal ({(∅ : Set ℕ)} : Set (Set ℕ)) :=
  fun h ↦ by simpa using Set.ext_iff.1 (Set.mem_singleton_iff.1 h.univ_mem) 0

end TuringIdeals

section ComputableOmegaModel

/-- The *computable $\omega$-model* $\mathsf{REC}$ of computable subsets of $\mathbb{N}$. -/
def computableOmegaModel : Set (Set ℕ) := {A : Set ℕ | ComputablePred (· ∈ A)}

/-- Definitional unfolding of `computableOmegaModel`. -/
theorem computableOmegaModel_def : computableOmegaModel = {A : Set ℕ | ComputablePred (· ∈ A)} :=
  rfl

/-- Membership characterization of `computableOmegaModel`. -/
@[simp, grind =] theorem mem_computableOmegaModel_iff {A : Set ℕ} :
    A ∈ computableOmegaModel ↔ ComputablePred (· ∈ A) := Iff.rfl

/-- Membership in $\mathsf{REC}$ iff $A.\mathrm{oracle} \le_T \emptyset.\mathrm{oracle}$. -/
theorem mem_computableOmegaModel_iff_turingReducible_empty {A : Set ℕ} :
    A ∈ computableOmegaModel ↔ A.oracle ≤ᵀ (∅ : Set ℕ).oracle :=
  (Set.turingReducible_empty_iff A).symm

/-- Membership in $\mathsf{REC}$ is equivalent to `Partrec A.oracle`. -/
theorem mem_computableOmegaModel_iff_partrec_oracle {A : Set ℕ} :
    A ∈ computableOmegaModel ↔ Partrec A.oracle := (Set.partrec_oracle_iff A).symm

/-- The collection $\mathsf{REC}$ (`computableOmegaModel`) is a Turing ideal. -/
theorem isTuringIdeal_computableOmegaModel : IsTuringIdeal computableOmegaModel :=
  ⟨⟨∅, mem_computableOmegaModel_iff_turingReducible_empty.2 .rfl⟩,
    fun _ _ hB hAB ↦ mem_computableOmegaModel_iff_turingReducible_empty.2
      (hAB.trans (mem_computableOmegaModel_iff_turingReducible_empty.1 hB)),
    fun _ _ hA hB ↦ mem_computableOmegaModel_iff_turingReducible_empty.2
      (Set.oracle_turingJoin_turingReducible_iff.2
        ⟨mem_computableOmegaModel_iff_turingReducible_empty.1 hA,
          mem_computableOmegaModel_iff_turingReducible_empty.1 hB⟩)⟩

/-- Every Turing ideal $\mathcal{M}$ contains $\mathsf{REC}$. -/
theorem computableOmegaModel_subset {M : Set (Set ℕ)} (hM : IsTuringIdeal M) :
    computableOmegaModel ⊆ M := fun _ hA ↦ hM.mem_of_computablePred hA

/-- The computable $\omega$-model $\mathsf{REC}$ equals the intersection of all Turing ideals. -/
theorem sInter_isTuringIdeal_eq_computableOmegaModel :
    ⋂₀ {M : Set (Set ℕ) | IsTuringIdeal M} = computableOmegaModel :=
  Set.Subset.antisymm (fun _ hA ↦ hA computableOmegaModel isTuringIdeal_computableOmegaModel)
    (Set.subset_sInter fun _ hM ↦ computableOmegaModel_subset hM)

/-- The diagonal halting set $K = \emptyset'$ does not belong to $\mathsf{REC}$. -/
theorem jump_empty_notMem_computableOmegaModel : (∅ : Set ℕ).jump ∉ computableOmegaModel :=
  Set.not_computablePred_jump_empty

/-- The computable $\omega$-model $\mathsf{REC}$ is a proper subset of $\mathcal{P}(\mathbb{N})$. -/
theorem computableOmegaModel_ssubset_univ : computableOmegaModel ⊂ (Set.univ : Set (Set ℕ)) :=
  Set.ssubset_iff_subset_ne.2 ⟨Set.subset_univ _,
    fun h ↦ jump_empty_notMem_computableOmegaModel (h.symm ▸ Set.mem_univ _)⟩

/-- Nontrivial positive witness: $\mathsf{REC}$ is a proper nontrivial Turing ideal. -/
theorem exists_isTuringIdeal :
    ∃ M : Set (Set ℕ), M.Nontrivial ∧ M ≠ Set.univ ∧ IsTuringIdeal M :=
  ⟨computableOmegaModel, isTuringIdeal_computableOmegaModel.nontrivial,
    computableOmegaModel_ssubset_univ.ne, isTuringIdeal_computableOmegaModel⟩

/-- Nontrivial negative witness: $\{\emptyset\}$ is nonempty and not a Turing ideal. -/
theorem exists_not_isTuringIdeal : ∃ M : Set (Set ℕ), M.Nonempty ∧ ¬ IsTuringIdeal M :=
  ⟨{∅}, Set.singleton_nonempty ∅, not_isTuringIdeal_singleton_empty⟩

end ComputableOmegaModel

section CantorGraphsAndCodedFunctions

/-- The *Cantor-paired graph* $\Gamma_f = \{p \in \mathbb{N} \mid f(\pi_1(p)) = \pi_2(p)\}$. -/
def cantorGraph (f : ℕ → ℕ) : Set ℕ := {p : ℕ | f p.unpair.1 = p.unpair.2}

/-- Definitional unfolding of `cantorGraph`. -/
theorem cantorGraph_def (f : ℕ → ℕ) : cantorGraph f = {p : ℕ | f p.unpair.1 = p.unpair.2} := rfl

/-- Membership characterization of `cantorGraph f`. -/
@[grind =] theorem mem_cantorGraph_iff {f : ℕ → ℕ} {p : ℕ} :
    p ∈ cantorGraph f ↔ f p.unpair.1 = p.unpair.2 := Iff.rfl

/-- For all $n, y \in \mathbb{N}$, $\langle n, y \rangle \in \Gamma_f \iff f(n) = y$. -/
@[simp, grind =] theorem pair_mem_cantorGraph_iff {f : ℕ → ℕ} {n y : ℕ} :
    Nat.pair n y ∈ cantorGraph f ↔ f n = y := by simp [mem_cantorGraph_iff]

/-- Every pair $\langle n, f(n) \rangle$ belongs to $\Gamma_f$. -/
theorem pair_apply_mem_cantorGraph (f : ℕ → ℕ) (n : ℕ) : Nat.pair n (f n) ∈ cantorGraph f :=
  pair_mem_cantorGraph_iff.2 rfl

/-- Every Cantor-paired function graph $\Gamma_f$ is nonempty. -/
theorem cantorGraph_nonempty (f : ℕ → ℕ) : (cantorGraph f).Nonempty :=
  ⟨Nat.pair 0 (f 0), pair_apply_mem_cantorGraph f 0⟩

/-- No Cantor-paired function graph $\Gamma_f$ is empty. -/
theorem cantorGraph_ne_empty (f : ℕ → ℕ) : cantorGraph f ≠ ∅ := (cantorGraph_nonempty f).ne_empty

/-- The map $f \mapsto \Gamma_f$ (`cantorGraph`) is injective on $\mathbb{N} \to \mathbb{N}$. -/
theorem cantorGraph_injective : Function.Injective cantorGraph :=
  fun f g h ↦ funext fun n ↦
    (pair_mem_cantorGraph_iff (f := f)).1 (h ▸ pair_apply_mem_cantorGraph g n)

/-- Two functions $f, g : \mathbb{N} \to \mathbb{N}$ satisfy $\Gamma_f = \Gamma_g \iff f = g$. -/
@[simp] theorem cantorGraph_inj {f g : ℕ → ℕ} : cantorGraph f = cantorGraph g ↔ f = g :=
  cantorGraph_injective.eq_iff

/-- Relative computability: $(\Gamma_f).\mathrm{oracle} \le_T g$ iff $f$ is $\{g\}$-computable. -/
theorem turingReducible_cantorGraph_iff {f : ℕ → ℕ} {g : ℕ →. ℕ} :
    (cantorGraph f).oracle ≤ᵀ g ↔ ComputableIn {g} f := by
  constructor
  · intro h
    have hsub : Nat.Primrec (fun m : ℕ ↦ 1 - m) :=
      Primrec.nat_iff.1 (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id)
    have hsearch := ((RecursiveIn.iff_nat.1 h).map_primrec hsub).rfind
    refine RecursiveIn.iff_nat.2 (hsearch.of_eq_tot fun n ↦ Nat.mem_rfind.2 ⟨?_, fun {y} hy ↦ ?_⟩)
    · simp
    · simp [ne_of_gt hy]
  · intro hf
    rw [Set.turingReducible_iff_computableIn_indicator]
    have hfst : ComputableIn {g} (fun p : ℕ ↦ f p.unpair.1) :=
      hf.comp (Primrec.fst.comp Primrec.unpair).computableIn
    have hsnd : ComputableIn {g} (fun p : ℕ ↦ p.unpair.2) :=
      (Primrec.snd.comp Primrec.unpair).computableIn
    have hbeq : ComputableIn {g} (fun p : ℕ ↦ f p.unpair.1 == p.unpair.2) :=
      Primrec.beq.computableIn.comp (hfst.pair hsnd)
    refine ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
      hbeq).of_eq fun p ↦ ?_
    by_cases hp : f p.unpair.1 = p.unpair.2 <;> simp [mem_cantorGraph_iff, hp]

/-- Every $f : \mathbb{N} \to \mathbb{N}$ is computable in the oracle of $\Gamma_f$. -/
theorem computableIn_cantorGraph_self (f : ℕ → ℕ) : ComputableIn {(cantorGraph f).oracle} f :=
  turingReducible_cantorGraph_iff.1 .rfl

/-- Computability in `{(∅ : Set ℕ).oracle}` coincides with unrelativized `Computable`. -/
theorem computableIn_empty_oracle_iff {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β} :
    ComputableIn {(∅ : Set ℕ).oracle} f ↔ Computable f := by
  rw [Set.oracle_empty]; exact ⟨fun hf ↦ RecursiveIn.partrec_of_const hf, fun hf ↦ hf.computableIn⟩

/-- A function $f : \mathbb{N} \to \mathbb{N}$ is *coded in $\mathcal{M}$* if $\Gamma_f \in
\mathcal{M}$. -/
def IsCodedFunction (M : Set (Set ℕ)) (f : ℕ → ℕ) : Prop := cantorGraph f ∈ M

/-- Definitional unfolding of `IsCodedFunction`. -/
theorem isCodedFunction_def (M : Set (Set ℕ)) (f : ℕ → ℕ) :
    IsCodedFunction M f = (cantorGraph f ∈ M) := rfl

/-- Equivalence characterization of `IsCodedFunction`. -/
@[grind =] theorem isCodedFunction_iff {M : Set (Set ℕ)} {f : ℕ → ℕ} :
    IsCodedFunction M f ↔ cantorGraph f ∈ M := Iff.rfl

/-- A function $f : \mathbb{N} \to \mathbb{N}$ is coded in $\mathsf{REC}$ iff $f$ is computable. -/
theorem isCodedFunction_computableOmegaModel_iff {f : ℕ → ℕ} :
    IsCodedFunction computableOmegaModel f ↔ Computable f := by
  rw [isCodedFunction_iff, mem_computableOmegaModel_iff_turingReducible_empty,
    turingReducible_cantorGraph_iff, computableIn_empty_oracle_iff]

/-- Coding of total functions is monotone in $\mathcal{M}$. -/
theorem IsCodedFunction.mono {M₁ M₂ : Set (Set ℕ)} {f : ℕ → ℕ}
    (hsub : M₁ ⊆ M₂) (hf : IsCodedFunction M₁ f) : IsCodedFunction M₂ f := hsub hf

/-- Every total function $f : \mathbb{N} \to \mathbb{N}$ is coded in $\mathcal{P}(\mathbb{N})$. -/
theorem isCodedFunction_univ (f : ℕ → ℕ) : IsCodedFunction Set.univ f :=
  Set.mem_univ (cantorGraph f)

/-- No total function $f : \mathbb{N} \to \mathbb{N}$ is coded in $\emptyset$. -/
theorem not_isCodedFunction_empty (f : ℕ → ℕ) : ¬ IsCodedFunction ∅ f :=
  Set.notMem_empty (cantorGraph f)

/-- No total function $f : \mathbb{N} \to \mathbb{N}$ is coded in $\{\emptyset\}$. -/
theorem not_isCodedFunction_singleton_empty (f : ℕ → ℕ) : ¬ IsCodedFunction {∅} f :=
  fun h ↦ cantorGraph_ne_empty f (Set.mem_singleton_iff.1 h)

/-- Every $A \subseteq \mathbb{N}$ one-one reduces to $\Gamma_{A.\mathrm{indicator}\,1}$. -/
theorem oneOneReducible_mem_cantorGraph_indicator (A : Set ℕ) :
    (· ∈ A) ≤₁ (· ∈ cantorGraph (A.indicator 1 : ℕ → ℕ)) := by
  refine ⟨fun n ↦ Nat.pair n 1, (Primrec₂.natPair.comp Primrec.id (Primrec.const 1)).to_comp,
    fun _ _ h ↦ (Nat.pair_eq_pair.1 h).1, fun n ↦ ?_⟩
  by_cases hn : n ∈ A <;> simp [hn]

/-- Indicator equivalence: $(\Gamma_{A.\mathrm{indicator}\,1}).\mathrm{oracle} \equiv_T
A.\mathrm{oracle}$. -/
theorem turingEquivalent_cantorGraph_indicator (A : Set ℕ) :
    (cantorGraph (A.indicator 1 : ℕ → ℕ)).oracle ≡ᵀ A.oracle :=
  ⟨turingReducible_cantorGraph_iff.2 (Set.computableIn_indicator A),
    (oneOneReducible_mem_cantorGraph_indicator A).to_many_one.turingReducible_oracle⟩

namespace IsTuringIdeal

variable {M : Set (Set ℕ)} {A X : Set ℕ} {f g : ℕ → ℕ}

/-- In a Turing ideal $\mathcal{M}$, $f$ is coded iff computable in some $X \in \mathcal{M}$. -/
theorem isCodedFunction_iff_exists_computableIn (hM : IsTuringIdeal M) :
    IsCodedFunction M f ↔ ∃ X ∈ M, ComputableIn {X.oracle} f :=
  ⟨fun hf ↦ ⟨cantorGraph f, hf, computableIn_cantorGraph_self f⟩,
    fun ⟨_, hX, hf⟩ ↦ hM.mem_of_turingReducible hX (turingReducible_cantorGraph_iff.2 hf)⟩

/-- Functions computable in $X.\mathrm{oracle}$ ($X \in \mathcal{M}$) are coded in $\mathcal{M}$. -/
theorem isCodedFunction_of_computableIn (hM : IsTuringIdeal M) (hX : X ∈ M)
    (hf : ComputableIn {X.oracle} f) : IsCodedFunction M f :=
  hM.isCodedFunction_iff_exists_computableIn.2 ⟨X, hX, hf⟩

/-- Every computable function $f : \mathbb{N} \to \mathbb{N}$ is coded in every Turing ideal. -/
theorem isCodedFunction_of_computable (hM : IsTuringIdeal M) (hf : Computable f) :
    IsCodedFunction M f := hM.isCodedFunction_of_computableIn hM.empty_mem hf.computableIn

/-- Coded functions in a Turing ideal are closed under computability in $\Gamma_f$. -/
theorem isCodedFunction_of_computableIn_cantorGraph (hM : IsTuringIdeal M)
    (hf : IsCodedFunction M f) (hg : ComputableIn {(cantorGraph f).oracle} g) :
    IsCodedFunction M g := hM.isCodedFunction_of_computableIn hf hg

/-- Coded functions in a Turing ideal are closed under computability in $X \oplus \Gamma_f$. -/
theorem isCodedFunction_of_computableIn_turingJoin_cantorGraph (hM : IsTuringIdeal M) (hX : X ∈ M)
    (hf : IsCodedFunction M f) (hg : ComputableIn {(X.turingJoin (cantorGraph f)).oracle} g) :
    IsCodedFunction M g := hM.isCodedFunction_of_computableIn (hM.turingJoin_mem hX hf) hg

/-- Coded total functions in any Turing ideal $\mathcal{M}$ are closed under composition. -/
theorem isCodedFunction_comp (hM : IsTuringIdeal M) (hf : IsCodedFunction M f)
    (hg : IsCodedFunction M g) : IsCodedFunction M (f ∘ g) := by
  let J : Set ℕ := (cantorGraph f).turingJoin (cantorGraph g)
  have hfJ : ComputableIn {J.oracle} f :=
    turingReducible_cantorGraph_iff.1 (Set.oracle_turingReducible_turingJoin_left _ _)
  have hgJ : ComputableIn {J.oracle} g :=
    turingReducible_cantorGraph_iff.1 (Set.oracle_turingReducible_turingJoin_right _ _)
  exact hM.isCodedFunction_of_computableIn (hM.turingJoin_mem hf hg) (hfJ.comp hgJ)

/-- In a Turing ideal $\mathcal{M}$, $A \in \mathcal{M}$ iff $A.\mathrm{indicator}\,1$ is coded. -/
theorem mem_iff_isCodedFunction_indicator (hM : IsTuringIdeal M) :
    A ∈ M ↔ IsCodedFunction M (A.indicator 1 : ℕ → ℕ) :=
  (hM.mem_congr_turingEquivalent (turingEquivalent_cantorGraph_indicator A)).symm

end IsTuringIdeal

/-- The successor function $n \mapsto n + 1$ is coded in $\mathsf{REC}$. -/
theorem isCodedFunction_computableOmegaModel_succ :
    IsCodedFunction computableOmegaModel (· + 1) :=
  isCodedFunction_computableOmegaModel_iff.2 Computable.succ

/-- The $\{0, 1\}$-indicator of $K = \emptyset'$ is not coded in $\mathsf{REC}$. -/
theorem not_isCodedFunction_computableOmegaModel_jump_indicator :
    ¬ IsCodedFunction computableOmegaModel ((∅ : Set ℕ).jump.indicator 1) :=
  fun h ↦ jump_empty_notMem_computableOmegaModel
    (isTuringIdeal_computableOmegaModel.mem_iff_isCodedFunction_indicator.2 h)

/-- Nontrivial positive witness for `IsCodedFunction` on the proper Turing ideal $\mathsf{REC}$. -/
theorem exists_isCodedFunction :
    ∃ (M : Set (Set ℕ)) (f : ℕ → ℕ), IsTuringIdeal M ∧ M ≠ Set.univ ∧ IsCodedFunction M f :=
  ⟨computableOmegaModel, (· + 1), isTuringIdeal_computableOmegaModel,
    computableOmegaModel_ssubset_univ.ne, isCodedFunction_computableOmegaModel_succ⟩

/-- Nontrivial negative witness for `IsCodedFunction` on the Turing ideal $\mathsf{REC}$. -/
theorem exists_not_isCodedFunction :
    ∃ (M : Set (Set ℕ)) (f : ℕ → ℕ), IsTuringIdeal M ∧ ¬ IsCodedFunction M f :=
  ⟨computableOmegaModel, (∅ : Set ℕ).jump.indicator 1, isTuringIdeal_computableOmegaModel,
    not_isCodedFunction_computableOmegaModel_jump_indicator⟩

end CantorGraphsAndCodedFunctions

section ChainAndPrincipalIdeals

/-- Chain-generated $\omega$-model $\mathcal{I}(X_\bullet)$ along $X : \mathbb{N} \to
\mathcal{P}(\mathbb{N})$. -/
def chainOmegaModel (X : ℕ → Set ℕ) : Set (Set ℕ) := {Y : Set ℕ | ∃ i : ℕ, Y.oracle ≤ᵀ (X i).oracle}

/-- Definitional unfolding of `chainOmegaModel`. -/
theorem chainOmegaModel_def (X : ℕ → Set ℕ) :
    chainOmegaModel X = {Y : Set ℕ | ∃ i : ℕ, Y.oracle ≤ᵀ (X i).oracle} := rfl

/-- Membership characterization of `chainOmegaModel X`. -/
@[simp, grind =] theorem mem_chainOmegaModel_iff {X : ℕ → Set ℕ} {Y : Set ℕ} :
    Y ∈ chainOmegaModel X ↔ ∃ i : ℕ, Y.oracle ≤ᵀ (X i).oracle := Iff.rfl

/-- Principal Turing ideal $\mathcal{I}(A) = \{Y \subseteq \mathbb{N} \mid Y \le_T A\}$. -/
def principalTuringIdeal (A : Set ℕ) : Set (Set ℕ) := {Y : Set ℕ | Y.oracle ≤ᵀ A.oracle}

/-- Definitional unfolding of `principalTuringIdeal`. -/
theorem principalTuringIdeal_def (A : Set ℕ) :
    principalTuringIdeal A = {Y : Set ℕ | Y.oracle ≤ᵀ A.oracle} := rfl

/-- Membership characterization of `principalTuringIdeal A`. -/
@[simp, grind =] theorem mem_principalTuringIdeal_iff {A Y : Set ℕ} :
    Y ∈ principalTuringIdeal A ↔ Y.oracle ≤ᵀ A.oracle := Iff.rfl

variable {X : ℕ → Set ℕ} {M : Set (Set ℕ)} {A B : Set ℕ} {f : ℕ → ℕ}

/-- The principal ideal $\mathcal{I}(A)$ equals $\mathcal{I}(X_\bullet)$ for $X_i = A$. -/
theorem principalTuringIdeal_eq_chainOmegaModel_const (A : Set ℕ) :
    principalTuringIdeal A = chainOmegaModel (fun _ ↦ A) := by ext; simp

/-- Every term $X_i$ belongs to $\mathcal{I}(X_\bullet)$. -/
theorem mem_chainOmegaModel_self (X : ℕ → Set ℕ) (i : ℕ) : X i ∈ chainOmegaModel X := ⟨i, .rfl⟩

/-- For every sequence $X$, $\mathcal{I}(X_\bullet)$ is nonempty. -/
theorem chainOmegaModel_nonempty (X : ℕ → Set ℕ) : (chainOmegaModel X).Nonempty :=
  ⟨X 0, mem_chainOmegaModel_self X 0⟩

/-- Membership in $\mathcal{I}(X_\bullet)$ is downward closed under `≤ᵀ`. -/
theorem mem_chainOmegaModel_of_turingReducible
    (hB : B ∈ chainOmegaModel X) (hAB : A.oracle ≤ᵀ B.oracle) : A ∈ chainOmegaModel X :=
  let ⟨i, hi⟩ := hB; ⟨i, hAB.trans hi⟩

/-- Every $\mathcal{I}(X_\bullet)$ contains $\mathsf{REC}$. -/
theorem computableOmegaModel_subset_chainOmegaModel (X : ℕ → Set ℕ) :
    computableOmegaModel ⊆ chainOmegaModel X :=
  fun A hA ↦ ⟨0, ((Set.partrec_oracle_iff A).2 hA).turingReducible⟩

/-- Every Turing ideal $\mathcal{M}$ containing all $X_i$ contains $\mathcal{I}(X_\bullet)$. -/
theorem chainOmegaModel_subset_of_forall_mem (hM : IsTuringIdeal M) (hX : ∀ i, X i ∈ M) :
    chainOmegaModel X ⊆ M := fun _ ⟨i, hi⟩ ↦ hM.mem_of_turingReducible (hX i) hi

/-- Least-upper-bound property of $\mathcal{I}(X_\bullet)$ among Turing ideals. -/
theorem chainOmegaModel_subset_iff (hM : IsTuringIdeal M) :
    chainOmegaModel X ⊆ M ↔ ∀ i, X i ∈ M :=
  ⟨fun hsub i ↦ hsub (mem_chainOmegaModel_self X i), chainOmegaModel_subset_of_forall_mem hM⟩

/-- A function $f$ is coded in $\mathcal{I}(X_\bullet)$ iff $f$ is computable in some $X_i$. -/
theorem isCodedFunction_chainOmegaModel_iff :
    IsCodedFunction (chainOmegaModel X) f ↔ ∃ i : ℕ, ComputableIn {(X i).oracle} f := by
  simp only [isCodedFunction_iff, mem_chainOmegaModel_iff, turingReducible_cantorGraph_iff]

/-- Along a Turing-ascending chain, $i \le j$ implies $X_i \le_T X_j$. -/
theorem turingReducible_of_le (hchain : ∀ i, (X i).oracle ≤ᵀ (X (i + 1)).oracle) {i j : ℕ}
    (hij : i ≤ j) : (X i).oracle ≤ᵀ (X j).oracle :=
  Nat.le_induction (.refl _) (fun k _ ih ↦ ih.trans (hchain k)) j hij

/-- Along any Turing-ascending chain, $\mathcal{I}(X_\bullet)$ is a Turing ideal. -/
theorem isTuringIdeal_chainOmegaModel (hchain : ∀ i, (X i).oracle ≤ᵀ (X (i + 1)).oracle) :
    IsTuringIdeal (chainOmegaModel X) :=
  ⟨chainOmegaModel_nonempty X, fun _ _ hB hAB ↦ mem_chainOmegaModel_of_turingReducible hB hAB,
    fun _ _ ⟨i, hA⟩ ⟨j, hB⟩ ↦ ⟨max i j, Set.oracle_turingJoin_turingReducible_iff.2
      ⟨hA.trans (turingReducible_of_le hchain (le_max_left i j)),
        hB.trans (turingReducible_of_le hchain (le_max_right i j))⟩⟩⟩

/-- Along a Turing-ascending chain, $\mathcal{I}(X_\bullet)$ is the intersection of all Turing
ideals containing every $X_i$. -/
theorem chainOmegaModel_eq_sInter (hchain : ∀ i, (X i).oracle ≤ᵀ (X (i + 1)).oracle) :
    chainOmegaModel X = ⋂₀ {M : Set (Set ℕ) | IsTuringIdeal M ∧ ∀ i, X i ∈ M} :=
  Set.Subset.antisymm
    (Set.subset_sInter fun _ ⟨hM, hX⟩ ↦ chainOmegaModel_subset_of_forall_mem hM hX)
    (fun _ hY ↦ hY (chainOmegaModel X)
      ⟨isTuringIdeal_chainOmegaModel hchain, mem_chainOmegaModel_self X⟩)

/-- Every principal collection $\mathcal{I}(A)$ is a Turing ideal. -/
theorem isTuringIdeal_principalTuringIdeal (A : Set ℕ) : IsTuringIdeal (principalTuringIdeal A) :=
  principalTuringIdeal_eq_chainOmegaModel_const A ▸ isTuringIdeal_chainOmegaModel (fun _ ↦ .rfl)

/-- Every $A \subseteq \mathbb{N}$ belongs to its principal Turing ideal $\mathcal{I}(A)$. -/
theorem self_mem_principalTuringIdeal (A : Set ℕ) : A ∈ principalTuringIdeal A := .rfl

/-- For any Turing ideal $\mathcal{M}$, $\mathcal{I}(A) \subseteq \mathcal{M}$ iff $A \in
\mathcal{M}$. -/
theorem principalTuringIdeal_subset_iff (hM : IsTuringIdeal M) :
    principalTuringIdeal A ⊆ M ↔ A ∈ M :=
  ⟨fun h ↦ h (self_mem_principalTuringIdeal A), fun hA _ hY ↦ hM.mem_of_turingReducible hA hY⟩

/-- The principal Turing ideal generated by $\emptyset$ equals $\mathsf{REC}$. -/
theorem principalTuringIdeal_empty_eq_computableOmegaModel :
    principalTuringIdeal ∅ = computableOmegaModel := by
  ext Y; exact mem_computableOmegaModel_iff_turingReducible_empty.symm

/-- The ideal $\mathsf{REC}$ is a proper subset of $\mathcal{I}(K)$ for $K = \emptyset'$. -/
theorem computableOmegaModel_ssubset_principalTuringIdeal_jump_empty :
    computableOmegaModel ⊂ principalTuringIdeal (∅ : Set ℕ).jump :=
  Set.ssubset_iff_subset_ne.2 ⟨computableOmegaModel_subset (isTuringIdeal_principalTuringIdeal _),
    fun h ↦ jump_empty_notMem_computableOmegaModel (h ▸ self_mem_principalTuringIdeal _)⟩

end ChainAndPrincipalIdeals

section Pi12Separation

/-- Set-solution $\Pi^1_2$ satisfaction on an $\omega$-model $\mathcal{M}$. -/
def ModelsPi12Set (M : Set (Set ℕ)) (Φ : Set ℕ → Prop) (Ψ : Set ℕ → Set ℕ → Prop) : Prop :=
  ∀ X ∈ M, Φ X → ∃ Y ∈ M, Ψ X Y

/-- Definitional unfolding of `ModelsPi12Set`. -/
theorem modelsPi12Set_def (M : Set (Set ℕ)) (Φ : Set ℕ → Prop) (Ψ : Set ℕ → Set ℕ → Prop) :
    ModelsPi12Set M Φ Ψ = (∀ X ∈ M, Φ X → ∃ Y ∈ M, Ψ X Y) := rfl

/-- Equivalence characterization of `ModelsPi12Set`. -/
@[grind =] theorem modelsPi12Set_iff {M : Set (Set ℕ)} {Φ : Set ℕ → Prop}
    {Ψ : Set ℕ → Set ℕ → Prop} : ModelsPi12Set M Φ Ψ ↔ ∀ X ∈ M, Φ X → ∃ Y ∈ M, Ψ X Y := Iff.rfl

/-- Function-solution $\Pi^1_2$ satisfaction on an $\omega$-model $\mathcal{M}$. -/
def ModelsPi12Fun (M : Set (Set ℕ)) (Φ : Set ℕ → Prop) (Ψ : Set ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ X ∈ M, Φ X → ∃ f : ℕ → ℕ, IsCodedFunction M f ∧ Ψ X f

/-- Definitional unfolding of `ModelsPi12Fun`. -/
theorem modelsPi12Fun_def (M : Set (Set ℕ)) (Φ : Set ℕ → Prop) (Ψ : Set ℕ → (ℕ → ℕ) → Prop) :
    ModelsPi12Fun M Φ Ψ = (∀ X ∈ M, Φ X → ∃ f : ℕ → ℕ, IsCodedFunction M f ∧ Ψ X f) := rfl

/-- Equivalence characterization of `ModelsPi12Fun`. -/
@[grind =] theorem modelsPi12Fun_iff {M : Set (Set ℕ)} {Φ : Set ℕ → Prop}
    {Ψ : Set ℕ → (ℕ → ℕ) → Prop} :
    ModelsPi12Fun M Φ Ψ ↔ ∀ X ∈ M, Φ X → ∃ f : ℕ → ℕ, IsCodedFunction M f ∧ Ψ X f := Iff.rfl

variable {M : Set (Set ℕ)} {X : ℕ → Set ℕ} {I₀ : Set ℕ}

/-- Monotonicity of `ModelsPi12Set` on active instances in $\mathcal{M}$. -/
theorem ModelsPi12Set.mono {Φ₁ Φ₂ : Set ℕ → Prop} {Ψ₁ Ψ₂ : Set ℕ → Set ℕ → Prop}
    (hM : ModelsPi12Set M Φ₁ Ψ₁) (hΦ : ∀ X ∈ M, Φ₂ X → Φ₁ X)
    (hΨ : ∀ X ∈ M, Φ₂ X → ∀ Y ∈ M, Ψ₁ X Y → Ψ₂ X Y) : ModelsPi12Set M Φ₂ Ψ₂ := fun X hX hΦ₂ ↦
  let ⟨Y, hY, hΨ₁⟩ := hM X hX (hΦ X hX hΦ₂); ⟨Y, hY, hΨ X hX hΦ₂ Y hY hΨ₁⟩

/-- Monotonicity of `ModelsPi12Fun` on active instances and coded functions in $\mathcal{M}$. -/
theorem ModelsPi12Fun.mono {Φ₁ Φ₂ : Set ℕ → Prop} {Ψ₁ Ψ₂ : Set ℕ → (ℕ → ℕ) → Prop}
    (hM : ModelsPi12Fun M Φ₁ Ψ₁) (hΦ : ∀ X ∈ M, Φ₂ X → Φ₁ X)
    (hΨ : ∀ X ∈ M, Φ₂ X → ∀ f : ℕ → ℕ, IsCodedFunction M f → Ψ₁ X f → Ψ₂ X f) :
    ModelsPi12Fun M Φ₂ Ψ₂ := fun X hX hΦ₂ ↦
  let ⟨f, hf, hΨ₁⟩ := hM X hX (hΦ X hX hΦ₂); ⟨f, hf, hΨ X hX hΦ₂ f hf hΨ₁⟩

/-- Function-to-set reduction for $\Pi^1_2$ principles via Cantor-paired graphs. -/
theorem modelsPi12Fun_iff_modelsPi12Set {Φ : Set ℕ → Prop} {Ψ : Set ℕ → (ℕ → ℕ) → Prop} :
    ModelsPi12Fun M Φ Ψ ↔
      ModelsPi12Set M Φ (fun X Y ↦ ∃ f : ℕ → ℕ, Y = cantorGraph f ∧ Ψ X f) :=
  ⟨fun h X hX hΦ ↦ let ⟨f, hf, hΨ⟩ := h X hX hΦ; ⟨cantorGraph f, hf, f, rfl, hΨ⟩,
    fun h X hX hΦ ↦
      let ⟨_, hY, f, hYf, hΨ⟩ := h X hX hΦ; ⟨f, isCodedFunction_iff.2 (hYf ▸ hY), hΨ⟩⟩

/-- Chain satisfaction (set solutions) from stagewise witness provision. -/
theorem modelsPi12Set_chainOmegaModel {Φ : Set ℕ → Prop} {Ψ : Set ℕ → Set ℕ → Prop}
    (hstep : ∀ (i : ℕ) (J : Set ℕ), J.oracle ≤ᵀ (X i).oracle → Φ J →
      ∃ (j : ℕ) (G : Set ℕ), G.oracle ≤ᵀ (X j).oracle ∧ Ψ J G) :
    ModelsPi12Set (chainOmegaModel X) Φ Ψ := fun J ⟨i, hJ⟩ hΦ ↦
  let ⟨j, G, hG, hΨ⟩ := hstep i J hJ hΦ; ⟨G, ⟨j, hG⟩, hΨ⟩

/-- Chain satisfaction (function solutions) from stagewise $X_j$-computable witnesses. -/
theorem modelsPi12Fun_chainOmegaModel {Φ : Set ℕ → Prop} {Ψ : Set ℕ → (ℕ → ℕ) → Prop}
    (hstep : ∀ (i : ℕ) (J : Set ℕ), J.oracle ≤ᵀ (X i).oracle → Φ J →
      ∃ (j : ℕ) (f : ℕ → ℕ), ComputableIn {(X j).oracle} f ∧ Ψ J f) :
    ModelsPi12Fun (chainOmegaModel X) Φ Ψ := fun J ⟨i, hJ⟩ hΦ ↦
  let ⟨j, f, hf, hΨ⟩ := hstep i J hJ hΦ; ⟨f, isCodedFunction_chainOmegaModel_iff.2 ⟨j, hf⟩, hΨ⟩

/-- Chain refutation (set solutions) from avoidance at $I_0 \in \mathcal{I}(X_\bullet)$. -/
theorem not_modelsPi12Set_chainOmegaModel {Φ : Set ℕ → Prop} {Ψ : Set ℕ → Set ℕ → Prop}
    (hI₀ : I₀ ∈ chainOmegaModel X) (hΦ : Φ I₀)
    (havoid : ∀ (i : ℕ) (Y : Set ℕ), Y.oracle ≤ᵀ (X i).oracle → ¬ Ψ I₀ Y) :
    ¬ ModelsPi12Set (chainOmegaModel X) Φ Ψ :=
  fun hM ↦ let ⟨Y, ⟨i, hY⟩, hΨ⟩ := hM I₀ hI₀ hΦ; havoid i Y hY hΨ

/-- Chain refutation (set solutions) at an instance $I_0 \le_T X_0$. -/
theorem not_modelsPi12Set_chainOmegaModel_of_turingReducible_zero {Φ : Set ℕ → Prop}
    {Ψ : Set ℕ → Set ℕ → Prop} (hI₀ : I₀.oracle ≤ᵀ (X 0).oracle) (hΦ : Φ I₀)
    (havoid : ∀ (i : ℕ) (Y : Set ℕ), Y.oracle ≤ᵀ (X i).oracle → ¬ Ψ I₀ Y) :
    ¬ ModelsPi12Set (chainOmegaModel X) Φ Ψ :=
  not_modelsPi12Set_chainOmegaModel ⟨0, hI₀⟩ hΦ havoid

/-- Chain refutation (function solutions) from avoidance at $I_0 \in \mathcal{I}(X_\bullet)$. -/
theorem not_modelsPi12Fun_chainOmegaModel {Φ : Set ℕ → Prop} {Ψ : Set ℕ → (ℕ → ℕ) → Prop}
    (hI₀ : I₀ ∈ chainOmegaModel X) (hΦ : Φ I₀)
    (havoid : ∀ (i : ℕ) (f : ℕ → ℕ), ComputableIn {(X i).oracle} f → ¬ Ψ I₀ f) :
    ¬ ModelsPi12Fun (chainOmegaModel X) Φ Ψ := fun hM ↦
  let ⟨f, hf, hΨ⟩ := hM I₀ hI₀ hΦ
  let ⟨i, hfi⟩ := isCodedFunction_chainOmegaModel_iff.1 hf
  havoid i f hfi hΨ

/-- Chain refutation (function solutions) at an instance $I_0 \le_T X_0$. -/
theorem not_modelsPi12Fun_chainOmegaModel_of_turingReducible_zero {Φ : Set ℕ → Prop}
    {Ψ : Set ℕ → (ℕ → ℕ) → Prop} (hI₀ : I₀.oracle ≤ᵀ (X 0).oracle) (hΦ : Φ I₀)
    (havoid : ∀ (i : ℕ) (f : ℕ → ℕ), ComputableIn {(X i).oracle} f → ¬ Ψ I₀ f) :
    ¬ ModelsPi12Fun (chainOmegaModel X) Φ Ψ :=
  not_modelsPi12Fun_chainOmegaModel ⟨0, hI₀⟩ hΦ havoid

/-- **Lerman--Solomon--Towsner $\Pi^1_2$ chain separation (set vs. set)**. -/
theorem pi12_chain_separation_set_set {ΦP ΦQ : Set ℕ → Prop} {ΨP ΨQ : Set ℕ → Set ℕ → Prop}
    (hchain : ∀ i, (X i).oracle ≤ᵀ (X (i + 1)).oracle)
    (hstep : ∀ (i : ℕ) (J : Set ℕ), J.oracle ≤ᵀ (X i).oracle → ΦP J →
      ∃ (j : ℕ) (G : Set ℕ), G.oracle ≤ᵀ (X j).oracle ∧ ΨP J G)
    (hI₀ : I₀.oracle ≤ᵀ (X 0).oracle) (hΦQ : ΦQ I₀)
    (havoid : ∀ (i : ℕ) (Y : Set ℕ), Y.oracle ≤ᵀ (X i).oracle → ¬ ΨQ I₀ Y) :
    IsTuringIdeal (chainOmegaModel X) ∧ ModelsPi12Set (chainOmegaModel X) ΦP ΨP ∧
      ¬ ModelsPi12Set (chainOmegaModel X) ΦQ ΨQ :=
  ⟨isTuringIdeal_chainOmegaModel hchain, modelsPi12Set_chainOmegaModel hstep,
    not_modelsPi12Set_chainOmegaModel_of_turingReducible_zero hI₀ hΦQ havoid⟩

/-- **Lerman--Solomon--Towsner $\Pi^1_2$ chain separation (function vs. set)**. -/
theorem pi12_chain_separation_fun_set {ΦP ΦQ : Set ℕ → Prop} {ΨP : Set ℕ → (ℕ → ℕ) → Prop}
    {ΨQ : Set ℕ → Set ℕ → Prop} (hchain : ∀ i, (X i).oracle ≤ᵀ (X (i + 1)).oracle)
    (hstep : ∀ (i : ℕ) (J : Set ℕ), J.oracle ≤ᵀ (X i).oracle → ΦP J →
      ∃ (j : ℕ) (f : ℕ → ℕ), ComputableIn {(X j).oracle} f ∧ ΨP J f)
    (hI₀ : I₀.oracle ≤ᵀ (X 0).oracle) (hΦQ : ΦQ I₀)
    (havoid : ∀ (i : ℕ) (Y : Set ℕ), Y.oracle ≤ᵀ (X i).oracle → ¬ ΨQ I₀ Y) :
    IsTuringIdeal (chainOmegaModel X) ∧ ModelsPi12Fun (chainOmegaModel X) ΦP ΨP ∧
      ¬ ModelsPi12Set (chainOmegaModel X) ΦQ ΨQ :=
  ⟨isTuringIdeal_chainOmegaModel hchain, modelsPi12Fun_chainOmegaModel hstep,
    not_modelsPi12Set_chainOmegaModel_of_turingReducible_zero hI₀ hΦQ havoid⟩

/-- **Lerman--Solomon--Towsner $\Pi^1_2$ chain separation (function vs. function)**. -/
theorem pi12_chain_separation_fun_fun {ΦP ΦQ : Set ℕ → Prop} {ΨP ΨQ : Set ℕ → (ℕ → ℕ) → Prop}
    (hchain : ∀ i, (X i).oracle ≤ᵀ (X (i + 1)).oracle)
    (hstep : ∀ (i : ℕ) (J : Set ℕ), J.oracle ≤ᵀ (X i).oracle → ΦP J →
      ∃ (j : ℕ) (f : ℕ → ℕ), ComputableIn {(X j).oracle} f ∧ ΨP J f)
    (hI₀ : I₀.oracle ≤ᵀ (X 0).oracle) (hΦQ : ΦQ I₀)
    (havoid : ∀ (i : ℕ) (f : ℕ → ℕ), ComputableIn {(X i).oracle} f → ¬ ΨQ I₀ f) :
    IsTuringIdeal (chainOmegaModel X) ∧ ModelsPi12Fun (chainOmegaModel X) ΦP ΨP ∧
      ¬ ModelsPi12Fun (chainOmegaModel X) ΦQ ΨQ :=
  ⟨isTuringIdeal_chainOmegaModel hchain, modelsPi12Fun_chainOmegaModel hstep,
    not_modelsPi12Fun_chainOmegaModel_of_turingReducible_zero hI₀ hΦQ havoid⟩

/-- The computable $\omega$-model $\mathsf{REC}$ models complement existence on nonempty sets. -/
theorem modelsPi12Set_computableOmegaModel_compl :
    ModelsPi12Set computableOmegaModel Set.Nonempty (fun A B ↦ B = Aᶜ) :=
  fun A hA _ ↦ ⟨Aᶜ, isTuringIdeal_computableOmegaModel.compl_mem hA, rfl⟩

/-- The ideal $\mathsf{REC}$ models complement-indicator existence on nonempty sets. -/
theorem modelsPi12Fun_computableOmegaModel_compl_indicator :
    ModelsPi12Fun computableOmegaModel Set.Nonempty (fun A f ↦ f = Aᶜ.indicator 1) :=
  fun A hA _ ↦ ⟨Aᶜ.indicator 1,
    isTuringIdeal_computableOmegaModel.mem_iff_isCodedFunction_indicator.1
      (isTuringIdeal_computableOmegaModel.compl_mem hA), rfl⟩

/-- The ideal $\mathsf{REC}$ refutes existence of $K = \emptyset'$ over $\emptyset$. -/
theorem not_modelsPi12Set_computableOmegaModel_jump :
    ¬ ModelsPi12Set computableOmegaModel (fun X ↦ X = ∅) (fun _ Y ↦ Y = (∅ : Set ℕ).jump) :=
  fun hM ↦ let ⟨_, hY, hYK⟩ := hM ∅ isTuringIdeal_computableOmegaModel.empty_mem rfl
    jump_empty_notMem_computableOmegaModel (hYK ▸ hY)

/-- The ideal $\mathsf{REC}$ refutes coded-indicator existence for $K = \emptyset'$ over
$\emptyset$. -/
theorem not_modelsPi12Fun_computableOmegaModel_jump_indicator :
    ¬ ModelsPi12Fun computableOmegaModel (fun X ↦ X = ∅)
        (fun _ f ↦ f = (∅ : Set ℕ).jump.indicator 1) :=
  fun hM ↦ let ⟨_, hf, hfK⟩ := hM ∅ isTuringIdeal_computableOmegaModel.empty_mem rfl
    not_isCodedFunction_computableOmegaModel_jump_indicator (hfK ▸ hf)

/-- Concrete $\Pi^1_2$ separation on $\mathsf{REC}$ realized via `pi12_chain_separation_set_set`
and `pi12_chain_separation_fun_fun` on the constant chain $i \mapsto \emptyset$. -/
theorem computableOmegaModel_pi12_separation :
    IsTuringIdeal computableOmegaModel ∧
      ModelsPi12Set computableOmegaModel Set.Nonempty (fun A B ↦ B = Aᶜ) ∧
      ModelsPi12Fun computableOmegaModel Set.Nonempty (fun A f ↦ f = Aᶜ.indicator 1) ∧
      ¬ ModelsPi12Set computableOmegaModel (fun X ↦ X = ∅) (fun _ Y ↦ Y = (∅ : Set ℕ).jump) ∧
      ¬ ModelsPi12Fun computableOmegaModel (fun X ↦ X = ∅)
          (fun _ f ↦ f = (∅ : Set ℕ).jump.indicator 1) := by
  have hset := pi12_chain_separation_set_set (X := fun _ ↦ (∅ : Set ℕ))
    (ΦP := Set.Nonempty) (ΨP := fun A B ↦ B = Aᶜ)
    (ΦQ := fun X ↦ X = ∅) (ΨQ := fun _ Y ↦ Y = (∅ : Set ℕ).jump) (I₀ := ∅) (fun _ ↦ .rfl)
    (fun _ J hJ _ ↦ ⟨0, Jᶜ, (truthTableReducible_compl J).turingReducible_oracle.trans hJ, rfl⟩)
    .rfl rfl (fun _ _ hY h ↦ Set.not_jump_turingReducible ∅ (h ▸ hY))
  have hfun := pi12_chain_separation_fun_fun (X := fun _ ↦ (∅ : Set ℕ))
    (ΦP := Set.Nonempty) (ΨP := fun A f ↦ f = Aᶜ.indicator 1)
    (ΦQ := fun X ↦ X = ∅) (ΨQ := fun _ f ↦ f = (∅ : Set ℕ).jump.indicator 1) (I₀ := ∅)
    (fun _ ↦ .rfl) (fun _ J hJ _ ↦ ⟨0, Jᶜ.indicator 1,
      (Set.turingReducible_iff_computableIn_indicator _ _).1
        ((truthTableReducible_compl J).turingReducible_oracle.trans hJ), rfl⟩)
    .rfl rfl (fun _ _ hf h ↦ Set.not_jump_turingReducible ∅
      ((Set.turingReducible_iff_computableIn_indicator _ _).2 (h ▸ hf)))
  rw [← principalTuringIdeal_eq_chainOmegaModel_const,
    principalTuringIdeal_empty_eq_computableOmegaModel] at hset hfun
  exact ⟨hset.1, hset.2.1, hfun.2.1, hset.2.2, hfun.2.2⟩

end Pi12Separation
