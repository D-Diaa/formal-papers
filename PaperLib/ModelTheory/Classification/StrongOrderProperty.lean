module

public import PaperLib.ModelTheory.Classification.Stability
public import PaperLib.ModelTheory.LinearOrder.QuantifierElimination
public import PaperLib.ModelTheory.LinearOrder.StrictOrder

import PaperLib.SetTheory.Cardinal.PartitionCalculus
import Mathlib.ModelTheory.Skolem

/-!
# Shelah's $n$-Strong Order Property ($\mathrm{SOP}_n$) and 4-Cycle Amalgamation

This module formalizes Shelah's $n$-strong order property hierarchy ($\mathrm{SOP}_n$ and
$\mathrm{NSOP}_n$ for $n \ge 3$), its standard Lean axioms implication to the order property and
stability,
and Shelah's 4-cycle amalgamation criterion for $\mathrm{NSOP}_4$ (`[Sh:500, Claim 2.5]`):

1. **Cyclic chains, $\mathrm{SOP}_n$, and $\mathrm{NSOP}_n$**: `Formula.HasCyclicChainIn`, the
   first-order cyclic-chain sentence `Formula.cyclicChainSentence`, `Formula.HasSOPIn`,
   universe-independent `Formula.HasSOP` via downward Löwenheim–Skolem (`HasSOPIn.hasSOP`), and
   `Theory.HasSOP` / `Theory.IsNSOP`.
2. **Relation to stability**: `Formula.HasSOPIn.hasOrderPropertyIn`,
   `Formula.HasSOP.hasOrderProperty`, `Theory.HasSOP.hasOrderProperty`,
   and `Theory.IsStable.isNSOP`.
3. **4-cycle amalgamation criterion for $\mathrm{NSOP}_4$**: `Theory.HasFourCycleAmalgamation` and
   `Theory.isNSOP_four_of_hasFourCycleAmalgamation` over finite relational languages with quantifier
   elimination, proved via Infinite Ramsey extraction of an equality-homogeneous core and
   completeness transfer.
4. **Concrete separation and non-vacuity witnesses**: `Theory.hasSOP_strictDLO` and
   `Theory.hasSOP_dlo` witnessing $\mathrm{SOP}_n$ for every $n \ge 3$, `Theory.isNSOP_empty_int`
   witnessing $\mathrm{NSOP}_n$ for every $n$ via stability in `Language.empty`, and a joint
   non-vacuity witness `exists_nontrivial_isNSOP_four_of_hasFourCycleAmalgamation` satisfying all
   hypotheses of the 4-cycle amalgamation criterion.

## Main declarations

- `FirstOrder.Language.Formula.HasCyclicChainIn`,
  `FirstOrder.Language.Formula.cyclicChainSentence`,
  `FirstOrder.Language.Formula.realize_cyclicChainSentence_iff`: cyclic `n`-chains and their
  first-order sentence encoding.
- `FirstOrder.Language.Formula.HasSOPIn`, `FirstOrder.Language.Formula.HasSOP`,
  `FirstOrder.Language.Formula.HasSOPIn.hasSOP`, `FirstOrder.Language.Theory.HasSOP`,
  `FirstOrder.Language.Theory.IsNSOP`: $n$-strong order property and its negation.
- `FirstOrder.Language.Formula.HasSOPIn.hasOrderPropertyIn`,
  `FirstOrder.Language.Theory.HasSOP.hasOrderProperty`,
  `FirstOrder.Language.Theory.IsStable.isNSOP`: standard Lean axioms implication from
  $\mathrm{SOP}_n$
  ($n \ge 3$) to the order property and instability.
- `FirstOrder.Language.Theory.HasFourCycleAmalgamation`,
  `FirstOrder.Language.Theory.isNSOP_four_of_hasFourCycleAmalgamation`: Shelah's 4-cycle
  amalgamation criterion for $\mathrm{NSOP}_4$.
- `FirstOrder.Language.Theory.hasSOP_strictDLO`, `FirstOrder.Language.Theory.hasSOP_dlo`,
  `FirstOrder.Language.Theory.isNSOP_empty_int`,
  `FirstOrder.Language.exists_nontrivial_isNSOP_four_of_hasFourCycleAmalgamation`: concrete
  $\mathrm{SOP}_n$, $\mathrm{NSOP}_n$, and joint criterion witnesses.
-/

@[expose] public section

universe u v w w' u₁

namespace FirstOrder.Language

open FirstOrder Structure

/-! ### 1. Cyclic Chains, $\mathrm{SOP}_n$, $\mathrm{NSOP}_n$, and Stability -/

namespace Formula

section CyclicChain

variable {L : Language.{u, v}} {α : Type u₁}

/-- A partitioned formula `φ(x; y)` admits a cyclic `n`-chain in `M` (`n ≥ 1`) if there exists a
tuple sequence `a : Fin n → α → M` such that `M ⊨ φ(aᵢ; a_{(i+1) mod n})` for every
`i : Fin n`. -/
def HasCyclicChainIn (φ : L.Formula (α ⊕ α)) (M : Type w) [L.Structure M] (n : ℕ) : Prop :=
  ∃ (h : 0 < n) (a : Fin n → α → M),
    ∀ i : Fin n, φ.Realize (Sum.elim (a i) (a ⟨(i.1 + 1) % n, Nat.mod_lt _ h⟩))

/-- Definitional equality for `Formula.HasCyclicChainIn`. -/
theorem hasCyclicChainIn_def (φ : L.Formula (α ⊕ α)) (M : Type w) [L.Structure M] (n : ℕ) :
    φ.HasCyclicChainIn M n =
      ∃ (h : 0 < n) (a : Fin n → α → M),
        ∀ i : Fin n, φ.Realize (Sum.elim (a i) (a ⟨(i.1 + 1) % n, Nat.mod_lt _ h⟩)) :=
  rfl

/-- Unfolding equivalence for `Formula.HasCyclicChainIn`. -/
@[simp, grind =]
theorem hasCyclicChainIn_iff {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M] {n : ℕ} :
    φ.HasCyclicChainIn M n ↔
      ∃ (h : 0 < n) (a : Fin n → α → M),
        ∀ i : Fin n, φ.Realize (Sum.elim (a i) (a ⟨(i.1 + 1) % n, Nat.mod_lt _ h⟩)) :=
  Iff.rfl

/-- No formula admits a cyclic `0`-chain in `M`. -/
theorem hasCyclicChainIn_zero (φ : L.Formula (α ⊕ α)) (M : Type w) [L.Structure M] :
    ¬ φ.HasCyclicChainIn M 0 := by
  rintro ⟨h, _⟩
  exact Nat.lt_irrefl 0 h

/-- Explicit `4`-cycle characterization of `Formula.HasCyclicChainIn φ M 4`. -/
theorem hasCyclicChainIn_four_iff {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M] :
    φ.HasCyclicChainIn M 4 ↔
      ∃ a₀ a₁ a₂ a₃ : α → M,
        φ.Realize (Sum.elim a₀ a₁) ∧ φ.Realize (Sum.elim a₁ a₂) ∧
        φ.Realize (Sum.elim a₂ a₃) ∧ φ.Realize (Sum.elim a₃ a₀) := by
  constructor
  · rintro ⟨_, a, ha⟩
    exact ⟨a 0, a 1, a 2, a 3, ha 0, ha 1, ha 2, ha 3⟩
  · rintro ⟨a₀, a₁, a₂, a₃, h₀₁, h₁₂, h₂₃, h₃₀⟩
    refine ⟨by decide, ![a₀, a₁, a₂, a₃], fun i ↦ ?_⟩
    fin_cases i
    · simpa using h₀₁
    · simpa using h₁₂
    · simpa using h₂₃
    · simpa using h₃₀

/-- Elementary embeddings preserve cyclic `n`-chains forward. -/
theorem HasCyclicChainIn.map {φ : L.Formula (α ⊕ α)} {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] {n : ℕ} (f : M ↪ₑ[L] N) (h : φ.HasCyclicChainIn M n) :
    φ.HasCyclicChainIn N n := by
  rcases h with ⟨hn, a, ha⟩
  refine ⟨hn, fun i x ↦ f (a i x), fun i ↦ ?_⟩
  have hsum :
      Sum.elim (fun x ↦ f (a i x)) (fun x ↦ f (a ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ x)) =
        f ∘ Sum.elim (a i) (a ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩) := by
    ext (x | x) <;> rfl
  rw [hsum, f.map_formula]
  exact ha i

/-- Any `L`-embedding preserves cyclic `n`-chains of quantifier-free formulas forward. -/
theorem HasCyclicChainIn.map_of_isQF {φ : L.Formula (α ⊕ α)} (hφ : φ.IsQF)
    {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N] {n : ℕ}
    (f : M ↪[L] N) (h : φ.HasCyclicChainIn M n) : φ.HasCyclicChainIn N n := by
  rcases h with ⟨hn, a, ha⟩
  refine ⟨hn, fun i x ↦ f (a i x), fun i ↦ ?_⟩
  have hsum :
      Sum.elim (fun x ↦ f (a i x)) (fun x ↦ f (a ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ x)) =
        f ∘ Sum.elim (a i) (a ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩) := by
    ext (x | x) <;> rfl
  rw [hsum]
  change BoundedFormula.Realize φ _ (default : Fin 0 → N)
  rw [← Subsingleton.elim (f ∘ (default : Fin 0 → M)) default]
  exact (hφ.realize_embedding f).mpr (ha i)

/-- The first-order `L`-sentence asserting that `φ` admits a cyclic `n`-chain (`0 < n`) for a
finite variable index type `α`. -/
noncomputable def cyclicChainSentence [Finite α] (φ : L.Formula (α ⊕ α)) (n : ℕ) (hn : 0 < n) :
    L.Sentence :=
  Formula.iExs (Fin n × α)
    (Formula.iInf fun i : Fin n ↦
      φ.relabel (Sum.elim (fun x ↦ Sum.inr (i, x))
        (fun x ↦ Sum.inr (⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩, x))))

/-- Definitional equality for `Formula.cyclicChainSentence`. -/
theorem cyclicChainSentence_def [Finite α] (φ : L.Formula (α ⊕ α)) (n : ℕ) (hn : 0 < n) :
    φ.cyclicChainSentence n hn =
      Formula.iExs (Fin n × α)
        (Formula.iInf fun i : Fin n ↦
          φ.relabel (Sum.elim (fun x ↦ Sum.inr (i, x))
            (fun x ↦ Sum.inr (⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩, x)))) :=
  rfl

/-- An `L`-structure `M` satisfies `φ.cyclicChainSentence n hn` if and only if `φ` has a cyclic
`n`-chain in `M`. -/
@[simp, grind =]
theorem realize_cyclicChainSentence_iff [Finite α] {φ : L.Formula (α ⊕ α)} {M : Type w}
    [L.Structure M] {n : ℕ} (hn : 0 < n) :
    M ⊨ φ.cyclicChainSentence n hn ↔ φ.HasCyclicChainIn M n := by
  simp only [cyclicChainSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_iInf,
    Formula.realize_relabel]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨hn, fun i x ↦ a (i, x), fun i ↦ ?_⟩
    convert ha i using 2
    ext (x | x) <;> rfl
  · rintro ⟨_, a, ha⟩
    refine ⟨fun p ↦ a p.1 p.2, fun i ↦ ?_⟩
    convert ha i using 2
    ext (x | x) <;> rfl

end CyclicChain

section StrongOrderProperty

variable {L : Language.{u, v}} {α : Type u₁}

/-- A partitioned formula `φ(x; y)` has the `n`-strong order property (`SOPₙ`) in `M` when `3 ≤ n`,
there exists an infinite `φ`-chain `(aᵢ)_{i ∈ ℕ}` (`M ⊨ φ(aᵢ; aⱼ)` for all `i < j`), and `φ`
admits no cyclic `n`-chain in `M`. -/
def HasSOPIn (φ : L.Formula (α ⊕ α)) (M : Type w) [L.Structure M] (n : ℕ) : Prop :=
  3 ≤ n ∧ (∃ a : ℕ → α → M, ∀ i j : ℕ, i < j → φ.Realize (Sum.elim (a i) (a j))) ∧
    ¬ φ.HasCyclicChainIn M n

/-- Definitional equality for `Formula.HasSOPIn`. -/
theorem hasSOPIn_def (φ : L.Formula (α ⊕ α)) (M : Type w) [L.Structure M] (n : ℕ) :
    φ.HasSOPIn M n =
      (3 ≤ n ∧ (∃ a : ℕ → α → M, ∀ i j : ℕ, i < j → φ.Realize (Sum.elim (a i) (a j))) ∧
        ¬ φ.HasCyclicChainIn M n) :=
  rfl

/-- Unfolding equivalence for `Formula.HasSOPIn`. -/
@[simp, grind =]
theorem hasSOPIn_iff {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M] {n : ℕ} :
    φ.HasSOPIn M n ↔
      3 ≤ n ∧ (∃ a : ℕ → α → M, ∀ i j : ℕ, i < j → φ.Realize (Sum.elim (a i) (a j))) ∧
        ¬ φ.HasCyclicChainIn M n :=
  Iff.rfl

/-- A partitioned formula `φ(x; y)` has `SOPₙ` over a theory `T` if `T` has a nonempty model in
the canonical Löwenheim–Skolem universe `max u v` in which `φ` has `SOPₙ`. -/
def HasSOP (T : L.Theory) (φ : L.Formula (α ⊕ α)) (n : ℕ) : Prop :=
  ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M), M ⊨ T ∧ φ.HasSOPIn M n

/-- Definitional equality for `Formula.HasSOP`. -/
theorem hasSOP_def (T : L.Theory) (φ : L.Formula (α ⊕ α)) (n : ℕ) :
    φ.HasSOP T n =
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M), M ⊨ T ∧ φ.HasSOPIn M n :=
  rfl

/-- Unfolding equivalence for `Formula.HasSOP`. -/
@[simp, grind =]
theorem hasSOP_iff {T : L.Theory} {φ : L.Formula (α ⊕ α)} {n : ℕ} :
    φ.HasSOP T n ↔
      ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M), M ⊨ T ∧ φ.HasSOPIn M n :=
  Iff.rfl

private lemma realize_iff_of_eqOn_freeVarFinset {γ : Type*} [DecidableEq γ]
    {M : Type w} [L.Structure M] {θ : L.Formula γ} {v₁ v₂ : γ → M}
    (h : ∀ x ∈ θ.freeVarFinset, v₁ x = v₂ x) :
    θ.Realize v₁ ↔ θ.Realize v₂ := by
  have h₁ : Formula.Realize (θ.restrictFreeVar id) (v₁ ∘ Subtype.val) ↔ θ.Realize v₁ :=
    BoundedFormula.realize_restrictFreeVar v₁ (fun _ ↦ rfl)
  have h₂ : Formula.Realize (θ.restrictFreeVar id) (v₂ ∘ Subtype.val) ↔ θ.Realize v₂ :=
    BoundedFormula.realize_restrictFreeVar v₂ (fun _ ↦ rfl)
  have heq : (v₁ ∘ Subtype.val : ↥θ.freeVarFinset → M) = v₂ ∘ Subtype.val :=
    funext fun x ↦ h x.1 x.2
  rw [← h₁, ← h₂, heq]

/-- Universe-polymorphic introduction rule via downward Löwenheim–Skolem: if `φ` has `SOPₙ` in
any nonempty model `M : Type w` of `T`, then `φ.HasSOP T n` holds. -/
theorem HasSOPIn.hasSOP {T : L.Theory} {φ : L.Formula (α ⊕ α)} {n : ℕ}
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] (h : φ.HasSOPIn M n) :
    φ.HasSOP T n := by
  classical
  rcases h with ⟨hn, ⟨a, ha⟩, hncyc⟩
  let S₀ : Finset α :=
    φ.freeVarFinset.biUnion (Sum.elim (fun x ↦ {x}) (fun x ↦ {x}))
  let s : Set M :=
    insert (Classical.arbitrary M) (Set.range fun p : ℕ × S₀ ↦ a p.1 p.2.1)
  have hs_cnt : s.Countable := (Set.countable_range _).insert _
  have _ : Countable s := hs_cnt.to_subtype
  have _ : Small.{max u v} s := Countable.toSmall s
  let S : L.ElementarySubstructure M :=
    Substructure.elementarySkolem₁Reduct (Substructure.closure (L.sum L.skolem₁) s)
  have _ : Small.{max u v} S := by
    rw [Substructure.coeSort_elementarySkolem₁Reduct]
    exact Substructure.small_closure
  have hs_sub : s ⊆ S := Substructure.subset_closure
  have _ : Nonempty S := ⟨⟨Classical.arbitrary M, hs_sub (Set.mem_insert _ _)⟩⟩
  let N : Type (max u v) := Shrink.{max u v} S
  let e : S ≃ N := equivShrink S
  let _ : L.Structure N := e.inducedStructure
  let eEquiv : S ≃[L] N := e.inducedStructureEquiv
  let emb : N ↪ₑ[L] M := S.subtype.comp eEquiv.symm.toElementaryEmbedding
  have _ : Nonempty N := ⟨e (Classical.arbitrary S)⟩
  have hNT : N ⊨ T := StrongHomClass.theory_model eEquiv
  let a' : ℕ → α → N := fun i x ↦
    if hx : x ∈ S₀ then
      e ⟨a i x, hs_sub (Set.mem_insert_of_mem _ ⟨(i, ⟨x, hx⟩), rfl⟩)⟩
    else Classical.arbitrary N
  refine ⟨N, inferInstance, inferInstance, hNT, hn, ⟨a', fun i j hij ↦ ?_⟩, fun hcyc ↦ ?_⟩
  · rw [← emb.map_formula]
    have hfree : ∀ z ∈ φ.freeVarFinset,
        (emb ∘ Sum.elim (a' i) (a' j)) z = Sum.elim (a i) (a j) z := by
      intro z hz
      cases z with
      | inl x =>
        have hx : x ∈ S₀ := Finset.mem_biUnion.mpr ⟨Sum.inl x, hz, Finset.mem_singleton_self x⟩
        simp only [Function.comp_apply, Sum.elim_inl, a', hx, ↓reduceDIte]
        have hsymm : eEquiv.symm (e ⟨a i x,
            hs_sub (Set.mem_insert_of_mem _ ⟨(i, ⟨x, hx⟩), rfl⟩)⟩) =
            ⟨a i x, hs_sub (Set.mem_insert_of_mem _ ⟨(i, ⟨x, hx⟩), rfl⟩)⟩ := by
          simp [eEquiv, Equiv.toFun_inducedStructureEquiv_Symm]
        simp [emb, hsymm]
      | inr x =>
        have hx : x ∈ S₀ := Finset.mem_biUnion.mpr ⟨Sum.inr x, hz, Finset.mem_singleton_self x⟩
        simp only [Function.comp_apply, Sum.elim_inr, a', hx, ↓reduceDIte]
        have hsymm : eEquiv.symm (e ⟨a j x,
            hs_sub (Set.mem_insert_of_mem _ ⟨(j, ⟨x, hx⟩), rfl⟩)⟩) =
            ⟨a j x, hs_sub (Set.mem_insert_of_mem _ ⟨(j, ⟨x, hx⟩), rfl⟩)⟩ := by
          simp [eEquiv, Equiv.toFun_inducedStructureEquiv_Symm]
        simp [emb, hsymm]
    exact (realize_iff_of_eqOn_freeVarFinset hfree).mpr (ha i j hij)
  · exact hncyc (hcyc.map emb)

/-- **standard Lean axioms Implication from $\mathrm{SOP}_n$ ($n \ge 3$) to the Order Property**: if
  `φ` has
`SOPₙ` in `M` with `3 ≤ n`, then the `n`-step subsequence `b m := a (m * n)` witnesses
`φ.HasOrderPropertyIn M`. -/
theorem HasSOPIn.hasOrderPropertyIn {φ : L.Formula (α ⊕ α)} {M : Type w} [L.Structure M]
    {n : ℕ} (h : φ.HasSOPIn M n) : φ.HasOrderPropertyIn M := by
  rcases h with ⟨hn, ⟨a, ha⟩, hncyc⟩
  have hpos : 0 < n := by omega
  refine ⟨fun m ↦ a (m * n), fun m ↦ a (m * n), fun i j ↦ ?_⟩
  constructor
  · intro hφ
    by_contra hij
    have hji : j ≤ i := Nat.le_of_not_lt hij
    rcases eq_or_lt_of_le hji with hEq | hlt
    · rw [hEq] at hφ
      exact hncyc ⟨hpos, fun _ ↦ a (i * n), fun _ ↦ hφ⟩
    · let c : Fin n → α → M := fun k ↦ if k.1 < n - 1 then a (j * n + k.1) else a (i * n)
      refine hncyc ⟨hpos, c, fun k ↦ ?_⟩
      by_cases hk : k.1 < n - 1
      · by_cases hk1 : k.1 + 1 < n - 1
        · have hmod : (k.1 + 1) % n = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [c, hk, ↓reduceIte, hmod, hk1]
          exact ha _ _ (by omega)
        · have hk1_eq : k.1 + 1 = n - 1 := by omega
          have hmod : (k.1 + 1) % n = n - 1 := by rw [hk1_eq]; exact Nat.mod_eq_of_lt (by omega)
          have hnlt : ¬ (n - 1 < n - 1) := lt_irrefl _
          simp only [c, hk, ↓reduceIte, hmod, hnlt]
          have hji_mul : (j + 1) * n ≤ i * n := Nat.mul_le_mul_right n hlt
          have hadd : j * n + k.1 < i * n := by
            have : j * n + k.1 < (j + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
            omega
          exact ha _ _ hadd
      · have hk_eq : k.1 = n - 1 := by omega
        have hmod : (k.1 + 1) % n = 0 := by
          rw [hk_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
        have h0 : 0 < n - 1 := by omega
        simp only [c, hk, ↓reduceIte, hmod, h0, Nat.add_zero]
        exact hφ
  · intro hij
    exact ha (i * n) (j * n) (Nat.mul_lt_mul_of_pos_right hij hpos)

/-- If `φ` has `SOPₙ` over `T`, then `φ` has the order property over `T`. -/
theorem HasSOP.hasOrderProperty {T : L.Theory} {φ : L.Formula (α ⊕ α)} {n : ℕ}
    (h : φ.HasSOP T n) : T.HasOrderProperty φ := by
  rcases h with ⟨M, hStr, hNe, hMod, hSOP⟩
  let _ : L.Structure M := hStr
  have _ : Nonempty M := hNe
  have _ : M ⊨ T := hMod
  exact Theory.HasOrderProperty.of_model hSOP.hasOrderPropertyIn

end StrongOrderProperty

end Formula

section TheorySOP

variable {L : Language.{u, v}}

/-- A first-order theory `T` has the `n`-strong order property (`SOPₙ`) if some formula
`φ : L.Formula (Fin k ⊕ Fin k)` in finitely many free variables has `SOPₙ` over `T`. -/
def Theory.HasSOP (T : L.Theory) (n : ℕ) : Prop :=
  ∃ (k : ℕ) (φ : L.Formula (Fin k ⊕ Fin k)), φ.HasSOP T n

/-- Definitional equality for `Theory.HasSOP`. -/
theorem Theory.hasSOP_def (T : L.Theory) (n : ℕ) :
    T.HasSOP n = ∃ (k : ℕ) (φ : L.Formula (Fin k ⊕ Fin k)), φ.HasSOP T n :=
  rfl

/-- Unfolding equivalence for `Theory.HasSOP`. -/
@[simp, grind =]
theorem Theory.hasSOP_iff {T : L.Theory} {n : ℕ} :
    T.HasSOP n ↔ ∃ (k : ℕ) (φ : L.Formula (Fin k ⊕ Fin k)), φ.HasSOP T n :=
  Iff.rfl

/-- If any formula `φ : L.Formula (α ⊕ α)` over an arbitrary variable type `α` has `SOPₙ` over
`T`, then `T.HasSOP n` holds. -/
theorem Formula.HasSOP.theory_hasSOP {T : L.Theory} {α : Type u₁} {φ : L.Formula (α ⊕ α)}
    {n : ℕ} (h : φ.HasSOP T n) : T.HasSOP n := by
  classical
  rcases h with ⟨M, hStr, hNe, hMod, hn, ⟨a, ha⟩, hncyc⟩
  let _ : L.Structure M := hStr
  have _ : Nonempty M := hNe
  let S₀ : Finset α :=
    φ.freeVarFinset.biUnion (Sum.elim (fun x ↦ {x}) (fun x ↦ {x}))
  let e : S₀ ≃ Fin S₀.card := S₀.equivFin
  let f : φ.freeVarFinset → Fin S₀.card ⊕ Fin S₀.card := fun z ↦
    match z with
    | ⟨Sum.inl x, hx⟩ =>
      Sum.inl (e ⟨x, Finset.mem_biUnion.mpr ⟨Sum.inl x, hx, Finset.mem_singleton_self x⟩⟩)
    | ⟨Sum.inr x, hx⟩ =>
      Sum.inr (e ⟨x, Finset.mem_biUnion.mpr ⟨Sum.inr x, hx, Finset.mem_singleton_self x⟩⟩)
  let ψ : L.Formula (Fin S₀.card ⊕ Fin S₀.card) := φ.restrictFreeVar f
  have hreal : ∀ u v : α → M,
      ψ.Realize (Sum.elim (fun i ↦ u (e.symm i).1) (fun i ↦ v (e.symm i).1)) ↔
        φ.Realize (Sum.elim u v) := by
    intro u v
    refine BoundedFormula.realize_restrictFreeVar (Sum.elim u v) fun z ↦ ?_
    rcases z with ⟨x | x, hx⟩ <;> simp [f]
  refine ⟨S₀.card, ψ, M, hStr, hNe, hMod, hn,
    ⟨fun i k ↦ a i (e.symm k).1, fun i j hij ↦ (hreal (a i) (a j)).mpr (ha i j hij)⟩,
    fun hcyc ↦ ?_⟩
  rcases hcyc with ⟨hpos, c, hc⟩
  refine hncyc ⟨hpos, fun i x ↦
    if hx : x ∈ S₀ then c i (e ⟨x, hx⟩) else Classical.arbitrary M, fun i ↦ ?_⟩
  let u₀ : α → M := fun x ↦ if hx : x ∈ S₀ then c i (e ⟨x, hx⟩) else Classical.arbitrary M
  let u₁ : α → M := fun x ↦
    if hx : x ∈ S₀ then c ⟨(i.1 + 1) % n, Nat.mod_lt _ hpos⟩ (e ⟨x, hx⟩)
    else Classical.arbitrary M
  have hs : Sum.elim (fun k ↦ u₀ (e.symm k).1) (fun k ↦ u₁ (e.symm k).1) =
      Sum.elim (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ hpos⟩) := by
    funext x
    rcases x with k | k
    · simp [u₀]
    · simp [u₁]
  rw [← hreal u₀ u₁, hs]
  exact hc i

/-- A first-order theory `T` has `NSOPₙ` if it does not have `SOPₙ`. -/
def Theory.IsNSOP (T : L.Theory) (n : ℕ) : Prop := ¬ T.HasSOP n

/-- Definitional equality for `Theory.IsNSOP`. -/
theorem Theory.isNSOP_def (T : L.Theory) (n : ℕ) : T.IsNSOP n = ¬ T.HasSOP n :=
  rfl

/-- Unfolding equivalence for `Theory.IsNSOP`. -/
@[simp, grind =]
theorem Theory.isNSOP_iff {T : L.Theory} {n : ℕ} : T.IsNSOP n ↔ ¬ T.HasSOP n :=
  Iff.rfl

/-- If `T.HasSOP n`, then some finite-variable partitioned formula has the order property over
`T`. -/
theorem Theory.HasSOP.hasOrderProperty {T : L.Theory} {n : ℕ} (h : T.HasSOP n) :
    ∃ (k : ℕ) (φ : L.Formula (Fin k ⊕ Fin k)), T.HasOrderProperty φ := by
  rcases h with ⟨k, φ, hφ⟩
  exact ⟨k, φ, hφ.hasOrderProperty⟩

/-- Every stable theory satisfies `T.IsNSOP n` for every `n : ℕ`. -/
theorem Theory.IsStable.isNSOP {T : L.Theory} (h : T.IsStable) (n : ℕ) : T.IsNSOP n := by
  intro hsop
  rcases hsop.hasOrderProperty with ⟨k, φ, hord⟩
  exact h k k φ hord

end TheorySOP

/-! ### 2. Shelah's 4-Cycle Amalgamation Criterion for $\mathrm{NSOP}_4$ -/

section FourCycleAmalgamation

variable {L : Language.{u, v}}

/-- A theory `T₀ : L.Theory` has *4-cycle amalgamation* (`[Sh:500, Claim 2.5]`) if any pair of
embeddings `f₀, f₁ : B ↪[L] P` of finite `L`-structures agreeing on and intersecting solely along
a common substructure `eD : D ↪[L] B` (with `P` nonempty and `P ⊨ T₀`) can be amalgamated in
a 4-cycle inside a nonempty model `N ⊨ T₀`. -/
def Theory.HasFourCycleAmalgamation (T₀ : L.Theory) : Prop :=
  ∀ (D B P : Type (max u v)) [L.Structure D] [L.Structure B] [L.Structure P]
    [Finite D] [Finite B] [Finite P] [Nonempty P], P ⊨ T₀ →
    ∀ (eD : D ↪[L] B) (f₀ f₁ : B ↪[L] P),
      f₀.comp eD = f₁.comp eD →
      Set.range f₀ ∩ Set.range f₁ = Set.range (f₀.comp eD) →
      ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N), N ⊨ T₀ ∧
        ∃ (g : Fin 4 → (B ↪[L] N)) (h : Fin 4 → (P ↪[L] N)),
          ∀ i : Fin 4, (h i).comp f₀ = g i ∧ (h i).comp f₁ = g (i + 1)

/-- Definitional equality for `Theory.HasFourCycleAmalgamation`. -/
theorem Theory.hasFourCycleAmalgamation_def (T₀ : L.Theory) :
    T₀.HasFourCycleAmalgamation =
      (∀ (D B P : Type (max u v)) [L.Structure D] [L.Structure B] [L.Structure P]
        [Finite D] [Finite B] [Finite P] [Nonempty P], P ⊨ T₀ →
        ∀ (eD : D ↪[L] B) (f₀ f₁ : B ↪[L] P),
          f₀.comp eD = f₁.comp eD →
          Set.range f₀ ∩ Set.range f₁ = Set.range (f₀.comp eD) →
          ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N), N ⊨ T₀ ∧
            ∃ (g : Fin 4 → (B ↪[L] N)) (h : Fin 4 → (P ↪[L] N)),
              ∀ i : Fin 4, (h i).comp f₀ = g i ∧ (h i).comp f₁ = g (i + 1)) :=
  rfl

/-- Unfolding equivalence for `Theory.HasFourCycleAmalgamation`. -/
@[simp, grind =]
theorem Theory.hasFourCycleAmalgamation_iff {T₀ : L.Theory} :
    T₀.HasFourCycleAmalgamation ↔
      ∀ (D B P : Type (max u v)) [L.Structure D] [L.Structure B] [L.Structure P]
        [Finite D] [Finite B] [Finite P] [Nonempty P], P ⊨ T₀ →
        ∀ (eD : D ↪[L] B) (f₀ f₁ : B ↪[L] P),
          f₀.comp eD = f₁.comp eD →
          Set.range f₀ ∩ Set.range f₁ = Set.range (f₀.comp eD) →
          ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N), N ⊨ T₀ ∧
            ∃ (g : Fin 4 → (B ↪[L] N)) (h : Fin 4 → (P ↪[L] N)),
              ∀ i : Fin 4, (h i).comp f₀ = g i ∧ (h i).comp f₁ = g (i + 1) :=
  Iff.rfl

private abbrev RelationalAtomicColor (L : Language.{u, v}) (β : Type) : Type v :=
  (β × β → Bool) × ((R : Σ l, L.Relations l) → (Fin R.1 → β) → Bool)

private noncomputable def relationalAtomicColor {β : Type} {M : Type w} [L.Structure M]
    (u : β → M) : RelationalAtomicColor L β :=
  let _ := Classical.propDecidable
  (fun p ↦ decide (u p.1 = u p.2), fun R f ↦ decide (RelMap R.2 (u ∘ f)))

private lemma relationalAtomicColor_eq_iff {β : Type} {M : Type w} [L.Structure M]
    {u₁ u₂ : β → M} (h : relationalAtomicColor (L := L) u₁ = relationalAtomicColor (L := L) u₂)
    (x y : β) : u₁ x = u₁ y ↔ u₂ x = u₂ y := by
  classical
  have h1 := congrFun (congrArg Prod.fst h) (x, y)
  simpa [relationalAtomicColor, decide_eq_decide] using h1

private lemma relationalAtomicColor_rel_iff {β : Type} {M : Type w} [L.Structure M]
    {u₁ u₂ : β → M} (h : relationalAtomicColor (L := L) u₁ = relationalAtomicColor (L := L) u₂)
    {l : ℕ} (R : L.Relations l) (f : Fin l → β) :
    RelMap R (u₁ ∘ f) ↔ RelMap R (u₂ ∘ f) := by
  classical
  have h2 := congrFun (congrFun (congrArg Prod.snd h) ⟨l, R⟩) f
  simpa [relationalAtomicColor, decide_eq_decide] using h2

private lemma strictMono_three {i₀ i₁ i₂ : ℕ} (h₀₁ : i₀ < i₁) (h₁₂ : i₁ < i₂) :
    StrictMono ![i₀, i₁, i₂] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals simp at hab
  · exact h₀₁
  · exact h₀₁.trans h₁₂
  · exact h₁₂

/-- **Shelah's 4-Cycle Amalgamation Criterion (`[Sh:500, Claim 2.5]`)**: over a finite relational
language `L`, if `T₀` is universal, `T` is complete with quantifier elimination, every nonempty
model of `T` in `Type (max u v)` models `T₀`, every nonempty model of `T₀` in `Type (max u v)`
embeds into a nonempty model of `T`, and `T₀` has 4-cycle amalgamation, then `T.IsNSOP 4`. -/
theorem Theory.isNSOP_four_of_hasFourCycleAmalgamation [L.IsRelational]
    [Finite (Σ n, L.Relations n)] {T₀ T : L.Theory} [T₀.IsUniversal]
    (hT_comp : T.IsComplete) (hT_qe : T.HasQuantifierElimination)
    (hsub : ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M], M ⊨ T → M ⊨ T₀)
    (hemb : ∀ (N₀ : Type (max u v)) [L.Structure N₀] [Nonempty N₀], N₀ ⊨ T₀ →
      ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N),
        N ⊨ T ∧ Nonempty (N₀ ↪[L] N))
    (hamal : T₀.HasFourCycleAmalgamation) :
    T.IsNSOP 4 := by
  classical
  rintro ⟨k, φ, M, hStr, hNe, hMod, _, ⟨a, ha⟩, hncyc⟩
  let _ : L.Structure M := hStr
  have _ : Nonempty M := hNe
  have _ : M ⊨ T := hMod
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine hncyc ⟨by decide, fun _ ↦ a 0, fun _ ↦ ?_⟩
    have h01 : Sum.elim (a 0) (a 0) = Sum.elim (a 0) (a 1) := by
      ext (x | x) <;> exact x.elim0
    rw [h01]
    exact ha 0 1 (by decide)
  · obtain ⟨ψ, hψQF, hφψ⟩ := hT_qe (Fin k ⊕ Fin k) 0 φ
    have hM_iff : ∀ u v : Fin k → M,
        φ.Realize (Sum.elim u v) ↔ Formula.Realize ψ (Sum.elim u v) := fun u v ↦
      BoundedFormula.realize_iff.mp
        (@Theory.ModelsBoundedFormula.realize_boundedFormula L T _ _ _ hφψ M _ _ _
          (Sum.elim u v) default)
    let color : (Fin 3 → ℕ) → RelationalAtomicColor L (Fin 3 × Fin k) := fun v ↦
      relationalAtomicColor (fun p : Fin 3 × Fin k ↦ a (v p.1) p.2)
    have _ : Finite (RelationalAtomicColor L (Fin 3 × Fin k)) := inferInstance
    obtain ⟨c₀, g₀, hg₀, hmono⟩ := Set.exists_strictMono_tuple_color color
    let a' : ℕ → Fin k → M := fun i ↦ a (g₀ i)
    have h3_eq : ∀ {i₀ i₁ i₂ j₀ j₁ j₂ : ℕ},
        i₀ < i₁ → i₁ < i₂ → j₀ < j₁ → j₁ < j₂ →
        relationalAtomicColor (L := L) (fun p : Fin 3 × Fin k ↦ a' (![i₀, i₁, i₂] p.1) p.2) =
          relationalAtomicColor (L := L) (fun p : Fin 3 × Fin k ↦ a' (![j₀, j₁, j₂] p.1) p.2) :=
      fun h₀₁ h₁₂ h₀₁' h₁₂' ↦
        (hmono _ (strictMono_three h₀₁ h₁₂)).trans (hmono _ (strictMono_three h₀₁' h₁₂')).symm
    have h012_123 := h3_eq (by decide : 0 < 1) (by decide : 1 < 2)
      (by decide : 1 < 2) (by decide : 2 < 3)
    have h012_023 := h3_eq (by decide : 0 < 1) (by decide : 1 < 2)
      (by decide : 0 < 2) (by decide : 2 < 3)
    have h0_eq_1 : ∀ x y : Fin k, a' 0 x = a' 0 y ↔ a' 1 x = a' 1 y := fun x y ↦
      relationalAtomicColor_eq_iff h012_123 (0, x) (0, y)
    have h0_rel_1 : ∀ {l : ℕ} (R : L.Relations l) (f : Fin l → Fin k),
        RelMap R (fun r ↦ a' 0 (f r)) ↔ RelMap R (fun r ↦ a' 1 (f r)) := fun R f ↦
      relationalAtomicColor_rel_iff h012_123 R (fun r ↦ (0, f r))
    have hcore : ∀ x y : Fin k, a' 0 x = a' 1 y → a' 0 y = a' 1 y := by
      intro x y hxy
      have h02 : a' 0 x = a' 2 y :=
        (relationalAtomicColor_eq_iff h012_023 (0, x) (1, y)).mp hxy
      have h12 : a' 1 y = a' 2 y := hxy.symm.trans h02
      exact (relationalAtomicColor_eq_iff h012_123 (0, y) (1, y)).mpr h12
    let Bset : Finset M := Finset.univ.image (a' 0)
    let Pset : Finset M := Finset.univ.image (a' 0) ∪ Finset.univ.image (a' 1)
    let Dset : Finset M := Finset.univ.image (a' 0) ∩ Finset.univ.image (a' 1)
    let D : L.Substructure M := { carrier := Dset, fun_mem := fun {n} f ↦ isEmptyElim f }
    let B : L.Substructure M := { carrier := Bset, fun_mem := fun {n} f ↦ isEmptyElim f }
    let P : L.Substructure M := { carrier := Pset, fun_mem := fun {n} f ↦ isEmptyElim f }
    have _ : Finite D := Dset.finite_toSet.to_subtype
    have _ : Finite B := Bset.finite_toSet.to_subtype
    have _ : Finite P := Pset.finite_toSet.to_subtype
    have _ : Nonempty P := ⟨⟨a' 0 ⟨0, hk⟩,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩⟩
    have _ : M ⊨ T₀ := hsub M hMod
    have hPT₀ : P ⊨ T₀ := Substructure.models_of_isUniversal P T₀
    let eD : D ↪[L] B := Substructure.inclusion fun x hx ↦ (Finset.mem_inter.mp hx).1
    let f₀ : B ↪[L] P := Substructure.inclusion fun x hx ↦ Finset.mem_union_left _ hx
    let idx : B → Fin k := fun b ↦ Classical.choose (Finset.mem_image.mp b.2)
    have hidx : ∀ b : B, a' 0 (idx b) = b.1 :=
      fun b ↦ (Classical.choose_spec (Finset.mem_image.mp b.2)).2
    let f₁ : B ↪[L] P :=
      { toFun := fun b ↦ ⟨a' 1 (idx b),
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
        inj' := fun b₁ b₂ hEq ↦ by
          have h1 : a' 1 (idx b₁) = a' 1 (idx b₂) := congrArg Subtype.val hEq
          have h0 : a' 0 (idx b₁) = a' 0 (idx b₂) := (h0_eq_1 (idx b₁) (idx b₂)).mpr h1
          exact Subtype.ext ((hidx b₁).symm.trans (h0.trans (hidx b₂)))
        map_fun' := fun {n} fn ↦ isEmptyElim fn
        map_rel' := fun {l} R x ↦ by
          change RelMap R (fun r ↦ a' 1 (idx (x r))) ↔ RelMap R (fun r ↦ (x r).1)
          have hseq : (fun r ↦ (x r).1) = (fun r ↦ a' 0 (idx (x r))) :=
            funext fun r ↦ (hidx (x r)).symm
          rw [hseq, h0_rel_1 R (fun r ↦ idx (x r))] }
    have hcomp : f₀.comp eD = f₁.comp eD := by
      ext d
      have hdD : d.1 ∈ Dset := d.2
      obtain ⟨hx0, hx1⟩ := Finset.mem_inter.mp hdD
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hx0
      obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hx1
      have h01 : a' 0 y = a' 1 y := hcore x y (hx.trans hy.symm)
      have hidx_eq : a' 0 (idx (eD d)) = a' 0 y := by
        calc a' 0 (idx (eD d)) = (eD d).1 := hidx (eD d)
          _ = d.1 := rfl
          _ = a' 1 y := hy.symm
          _ = a' 0 y := h01.symm
      exact ((h0_eq_1 (idx (eD d)) y).mp hidx_eq).trans hy |>.symm
    have hinter : Set.range f₀ ∩ Set.range f₁ = Set.range (f₀.comp eD) := by
      ext p
      constructor
      · rintro ⟨⟨b₀, hb₀⟩, ⟨b₁, hb₁⟩⟩
        have hp₀ : p.1 ∈ Bset := by rw [← hb₀]; exact b₀.2
        have hp₁ : p.1 ∈ Finset.univ.image (a' 1) := by
          rw [← hb₁]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        refine ⟨⟨p.1, Finset.mem_inter.mpr ⟨hp₀, hp₁⟩⟩, ?_⟩
        exact Subtype.ext rfl
      · rintro ⟨d, rfl⟩
        exact ⟨⟨eD d, rfl⟩, ⟨eD d, congrArg (fun k ↦ k d) hcomp.symm⟩⟩
    obtain ⟨N₀, hN₀Str, hN₀Ne, hN₀T₀, g, h, hgh⟩ :=
      hamal D B P hPT₀ eD f₀ f₁ hcomp hinter
    let _ : L.Structure N₀ := hN₀Str
    have _ : Nonempty N₀ := hN₀Ne
    obtain ⟨N, hNStr, hNNe, hNT, ⟨emb⟩⟩ := hemb N₀ hN₀T₀
    let _ : L.Structure N := hNStr
    have _ : Nonempty N := hNNe
    let bP : Fin k → B := fun x ↦ ⟨a' 0 x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
    have hP_psi : Formula.Realize ψ (Sum.elim (fun x ↦ f₀ (bP x)) (fun x ↦ f₁ (bP x))) := by
      have hP_sub : P.subtype ∘ Sum.elim (fun x ↦ f₀ (bP x)) (fun x ↦ f₁ (bP x)) =
          Sum.elim (a' 0) (a' 1) := by
        ext (x | x)
        · rfl
        · change a' 1 (idx (bP x)) = a' 1 x
          exact (h0_eq_1 (idx (bP x)) x).mp (hidx (bP x))
      have hM_psi : Formula.Realize ψ (Sum.elim (a' 0) (a' 1)) :=
        (hM_iff (a' 0) (a' 1)).mp (ha (g₀ 0) (g₀ 1) (hg₀ (by decide : 0 < 1)))
      rw [← hP_sub] at hM_psi
      change BoundedFormula.Realize ψ (P.subtype ∘ _) (default : Fin 0 → M) at hM_psi
      change BoundedFormula.Realize ψ _ (default : Fin 0 → P)
      rw [← Subsingleton.elim (P.subtype ∘ (default : Fin 0 → P)) default] at hM_psi
      exact (hψQF.realize_embedding P.subtype).mp hM_psi
    let c : Fin 4 → Fin k → N := fun i x ↦ emb (g i (bP x))
    have hc : ∀ i : Fin 4,
        φ.Realize (Sum.elim (c i) (c ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩)) := by
      intro i
      have hN_iff : ∀ u v : Fin k → N,
          φ.Realize (Sum.elim u v) ↔ Formula.Realize ψ (Sum.elim u v) := fun u v ↦
        BoundedFormula.realize_iff.mp
          (@Theory.ModelsBoundedFormula.realize_boundedFormula L T _ _ _ hφψ N _ _ _
            (Sum.elim u v) default)
      rw [hN_iff]
      let emb_i : P ↪[L] N := emb.comp (h i)
      have hsum : Sum.elim (c i) (c ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩) =
          emb_i ∘ Sum.elim (fun x ↦ f₀ (bP x)) (fun x ↦ f₁ (bP x)) := by
        ext (x | x)
        · change emb (g i (bP x)) = emb (h i (f₀ (bP x)))
          exact congrArg emb (congrArg (fun k ↦ k (bP x)) (hgh i).1).symm
        · have hsucc : (⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = i + 1 := by
            fin_cases i <;> rfl
          rw [hsucc]
          change emb (g (i + 1) (bP x)) = emb (h i (f₁ (bP x)))
          exact congrArg emb (congrArg (fun k ↦ k (bP x)) (hgh i).2).symm
      rw [hsum]
      change BoundedFormula.Realize ψ (emb_i ∘ _) (default : Fin 0 → N)
      rw [← Subsingleton.elim (emb_i ∘ (default : Fin 0 → P)) default]
      exact (hψQF.realize_embedding emb_i).mpr hP_psi
    have hN_sent : N ⊨ φ.cyclicChainSentence 4 (by decide) :=
      (Formula.realize_cyclicChainSentence_iff (by decide)).mpr ⟨by decide, c, hc⟩
    have hM_sent : M ⊨ φ.cyclicChainSentence 4 (by decide) :=
      (hT_comp.realize_sentence_iff (φ.cyclicChainSentence 4 (by decide)) M).mpr
        ((hT_comp.realize_sentence_iff (φ.cyclicChainSentence 4 (by decide)) N).mp hN_sent)
    exact hncyc ((Formula.realize_cyclicChainSentence_iff (by decide)).mp hM_sent)

end FourCycleAmalgamation

/-! ### 3. Concrete $\mathrm{SOP}_n$, $\mathrm{NSOP}_n$, and 4-Cycle Amalgamation Witnesses -/

section Witnesses

/-- The canonical partitioned strict-order formula `x < y` in
`Language.strictOrder.Formula (Fin 1 ⊕ Fin 1)`. -/
def strictOrderLtFormula : Language.strictOrder.Formula (Fin 1 ⊕ Fin 1) :=
  Term.bdLt (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0)))

/-- Definitional equality for `strictOrderLtFormula`. -/
theorem strictOrderLtFormula_def :
    strictOrderLtFormula =
      Term.bdLt (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0))) :=
  rfl

/-- Realization of `strictOrderLtFormula` in `(ℚ, <)` tests strict inequality `<`. -/
@[simp, grind =]
theorem realize_strictOrderLtFormula_rat (v : Fin 1 ⊕ Fin 1 → ℚ) :
    @Formula.Realize Language.strictOrder ℚ (strictOrderStructure ℚ) (Fin 1 ⊕ Fin 1)
      strictOrderLtFormula v ↔ v (Sum.inl 0) < v (Sum.inr 0) := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  have _ := strictOrderedStructure_strictOrderStructure ℚ
  exact Term.realize_bdLt
    (t₁ := Term.var (Sum.inl (Sum.inl 0))) (t₂ := Term.var (Sum.inl (Sum.inr 0)))

private lemma not_cyclicChainIn_rat_lt {L : Language.{u, v}} [L.Structure ℚ]
    {φ : L.Formula (Fin 1 ⊕ Fin 1)}
    (hreal : ∀ v : Fin 1 ⊕ Fin 1 → ℚ, φ.Realize v ↔ v (Sum.inl 0) < v (Sum.inr 0))
    {n : ℕ} : ¬ φ.HasCyclicChainIn ℚ n := by
  rintro ⟨hpos, c, hc⟩
  have _ : NeZero n := ⟨by omega⟩
  have hstep : ∀ m : ℕ, 1 ≤ m → c 0 0 < c ⟨m % n, Nat.mod_lt _ hpos⟩ 0 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using (hreal _).mp (hc 0)
    | succ m hm ih =>
      have hcur := (hreal _).mp (hc ⟨m % n, Nat.mod_lt _ hpos⟩)
      have hmod : ((m % n + 1) % n) = (m + 1) % n := by simp [Nat.add_mod]
      simp only [Sum.elim_inl, Sum.elim_inr] at hcur
      have hlt : c ⟨m % n, Nat.mod_lt _ hpos⟩ 0 < c ⟨(m + 1) % n, Nat.mod_lt _ hpos⟩ 0 := by
        convert hcur using 2
        exact Fin.ext hmod.symm
      exact ih.trans hlt
  have hloop := hstep n hpos
  simp only [Nat.mod_self] at hloop
  exact lt_irrefl _ hloop

/-- In `(ℚ, <)`, the strict-order formula `x < y` has `SOPₙ` for every `n ≥ 3`. -/
theorem hasSOPIn_strictOrderLtFormula_rat {n : ℕ} (hn : 3 ≤ n) :
    @Formula.HasSOPIn Language.strictOrder (Fin 1) strictOrderLtFormula ℚ
      (strictOrderStructure ℚ) n := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  exact ⟨hn, ⟨fun i _ ↦ (i : ℚ), fun _ _ hij ↦
    (realize_strictOrderLtFormula_rat _).mpr (Nat.cast_lt.mpr hij)⟩,
    not_cyclicChainIn_rat_lt realize_strictOrderLtFormula_rat⟩

/-- The theory `strictDLO Language.strictOrder` of dense linear orders without endpoints in
`{<}` has `SOPₙ` for every `n ≥ 3`. -/
theorem Theory.hasSOP_strictDLO {n : ℕ} (hn : 3 ≤ n) :
    (strictDLO Language.strictOrder).HasSOP n := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  have _ : ℚ ⊨ strictDLO Language.strictOrder := model_strictDLO
  exact ⟨1, strictOrderLtFormula, (hasSOPIn_strictOrderLtFormula_rat hn).hasSOP⟩

/-- The complete theory `Th(ℚ, <)` in `Language.strictOrder` has `SOPₙ` for every `n ≥ 3`. -/
theorem Theory.hasSOP_completeTheory_strictOrder_rat {n : ℕ} (hn : 3 ≤ n) :
    (@Language.completeTheory Language.strictOrder ℚ (strictOrderStructure ℚ)).HasSOP n := by
  let _ : Language.strictOrder.Structure ℚ := strictOrderStructure ℚ
  exact ⟨1, strictOrderLtFormula, (hasSOPIn_strictOrderLtFormula_rat hn).hasSOP⟩

/-- The canonical partitioned strict-order formula `x < y` in
`Language.order.Formula (Fin 1 ⊕ Fin 1)`. -/
def orderLtFormula : Language.order.Formula (Fin 1 ⊕ Fin 1) :=
  Term.lt (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0)))

/-- Definitional equality for `orderLtFormula`. -/
theorem orderLtFormula_def :
    orderLtFormula = Term.lt (Term.var (Sum.inl (Sum.inl 0))) (Term.var (Sum.inl (Sum.inr 0))) :=
  rfl

/-- Realization of `orderLtFormula` in `(ℚ, ≤)` tests strict inequality `<`. -/
@[simp, grind =]
theorem realize_orderLtFormula_rat (v : Fin 1 ⊕ Fin 1 → ℚ) :
    @Formula.Realize Language.order ℚ (orderStructure ℚ) (Fin 1 ⊕ Fin 1)
      orderLtFormula v ↔ v (Sum.inl 0) < v (Sum.inr 0) := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  simp only [orderLtFormula, Formula.Realize, Term.lt, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, Term.realize_le, Term.realize_var, Sum.elim_inl]
  exact lt_iff_le_not_ge.symm

/-- The theory `Language.order.dlo` of dense linear orders without endpoints in `{≤}` has `SOPₙ`
for every `n ≥ 3`. -/
theorem Theory.hasSOP_dlo {n : ℕ} (hn : 3 ≤ n) : Language.order.dlo.HasSOP n := by
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  have _ : ℚ ⊨ Language.order.dlo := inferInstance
  exact ⟨1, orderLtFormula, Formula.HasSOPIn.hasSOP (M := ℚ)
    ⟨hn, ⟨fun i _ ↦ (i : ℚ), fun _ _ hij ↦
      (realize_orderLtFormula_rat _).mpr (Nat.cast_lt.mpr hij)⟩,
      not_cyclicChainIn_rat_lt realize_orderLtFormula_rat⟩⟩

private theorem exists_empty_equiv_of_eq_iff {M : Type w} [Language.empty.Structure M] :
    ∀ {k : ℕ} (u v : Fin k → M),
      (∀ i j : Fin k, u i = u j ↔ v i = v j) → ∃ σ : M ≃[Language.empty] M, σ ∘ u = v
  | 0, _, _, _ => ⟨Equiv.refl _ M, funext finZeroElim⟩
  | k + 1, u, v, huv => by
    classical
    obtain ⟨σ₀, hσ₀⟩ := exists_empty_equiv_of_eq_iff (u ∘ Fin.castSucc) (v ∘ Fin.castSucc)
      fun i j ↦ huv i.castSucc j.castSucc
    have hprev : ∀ j : Fin k, σ₀ (u j.castSucc) = v j.castSucc := congrFun hσ₀
    by_cases hex : ∃ j : Fin k, u (Fin.last k) = u j.castSucc
    · rcases hex with ⟨j, hj⟩
      refine ⟨σ₀, funext (Fin.lastCases ?_ hprev)⟩
      simp only [Function.comp_apply, hj, hprev j, (huv (Fin.last k) j.castSucc).mp hj]
    · push Not at hex
      let τ : M ≃ M := σ₀.toEquiv.trans (_root_.Equiv.swap (σ₀ (u (Fin.last k))) (v (Fin.last k)))
      refine ⟨{ toEquiv := τ, map_fun' := fun f ↦ Empty.elim f, map_rel' := fun r ↦ Empty.elim r },
        funext (Fin.lastCases (_root_.Equiv.swap_apply_left _ _) fun j ↦ ?_)⟩
      have hne₁ : v j.castSucc ≠ σ₀ (u (Fin.last k)) :=
        hprev j ▸ fun h ↦ hex j (σ₀.injective h).symm
      have hne₂ : v j.castSucc ≠ v (Fin.last k) :=
        fun h ↦ hex j ((huv (Fin.last k) j.castSucc).mpr h.symm)
      exact (congrArg (_root_.Equiv.swap _ _) (hprev j)).trans
        (_root_.Equiv.swap_apply_of_ne_of_ne hne₁ hne₂)

/-- Every partitioned formula `φ : Language.empty.Formula (Fin m ⊕ Fin n)` in finite variable
index sets over `Language.empty` is stable in every `Language.empty`-structure `M`. -/
theorem Formula.isStableIn_empty {M : Type w} [Language.empty.Structure M] {m n : ℕ}
    (φ : Language.empty.Formula (Fin m ⊕ Fin n)) : φ.IsStableIn M := by
  classical
  rintro ⟨a, b, hab⟩
  let color : (Fin 3 → ℕ) → RelationalAtomicColor Language.empty (Fin 3 × (Fin m ⊕ Fin n)) :=
    fun v ↦ relationalAtomicColor fun p ↦ Sum.elim (a (v p.1)) (b (v p.1)) p.2
  have _ : Finite (RelationalAtomicColor Language.empty (Fin 3 × (Fin m ⊕ Fin n))) :=
    inferInstance
  obtain ⟨c₀, g₀, hg₀, hmono⟩ := Set.exists_strictMono_tuple_color color
  let a' : ℕ → Fin m → M := fun i ↦ a (g₀ i)
  let b' : ℕ → Fin n → M := fun i ↦ b (g₀ i)
  have h3 : ∀ {i₀ i₁ i₂ j₀ j₁ j₂ : ℕ},
      i₀ < i₁ → i₁ < i₂ → j₀ < j₁ → j₁ < j₂ →
      relationalAtomicColor (L := Language.empty)
          (fun p : Fin 3 × (Fin m ⊕ Fin n) ↦
            Sum.elim (a' (![i₀, i₁, i₂] p.1)) (b' (![i₀, i₁, i₂] p.1)) p.2) =
        relationalAtomicColor (L := Language.empty)
          (fun p : Fin 3 × (Fin m ⊕ Fin n) ↦
            Sum.elim (a' (![j₀, j₁, j₂] p.1)) (b' (![j₀, j₁, j₂] p.1)) p.2) :=
    fun h₀₁ h₁₂ h₀₁' h₁₂' ↦
      (hmono _ (strictMono_three h₀₁ h₁₂)).trans (hmono _ (strictMono_three h₀₁' h₁₂')).symm
  have h012_123 := h3 (by decide : 0 < 1) (by decide : 1 < 2)
    (by decide : 1 < 2) (by decide : 2 < 3)
  have h012_023 := h3 (by decide : 0 < 1) (by decide : 1 < 2)
    (by decide : 0 < 2) (by decide : 2 < 3)
  let u₁ : Fin (m + n) → M := Sum.elim (a' 1) (b' 0) ∘ finSumFinEquiv.symm
  let u₂ : Fin (m + n) → M := Sum.elim (a' 0) (b' 1) ∘ finSumFinEquiv.symm
  have heq : ∀ p q : Fin (m + n), u₁ p = u₁ q ↔ u₂ p = u₂ q := by
    suffices hsum : ∀ x y : Fin m ⊕ Fin n,
        Sum.elim (a' 1) (b' 0) x = Sum.elim (a' 1) (b' 0) y ↔
          Sum.elim (a' 0) (b' 1) x = Sum.elim (a' 0) (b' 1) y by
      intro p q
      simpa [u₁, u₂] using hsum (finSumFinEquiv.symm p) (finSumFinEquiv.symm q)
    have hxy : ∀ (x : Fin m) (y : Fin n), a' 1 x = b' 0 y ↔ a' 0 x = b' 1 y := by
      intro x y
      constructor
      · intro h10
        have ha12 : a' 1 x = a' 2 x :=
          h10.trans
            ((relationalAtomicColor_eq_iff h012_023 (1, Sum.inl x) (0, Sum.inr y)).mp h10).symm
        have ha01 : a' 0 x = a' 1 x :=
          (relationalAtomicColor_eq_iff h012_123 (0, Sum.inl x) (1, Sum.inl x)).mpr ha12
        have hb12 : a' 2 x = b' 1 y :=
          (relationalAtomicColor_eq_iff h012_123 (1, Sum.inl x) (0, Sum.inr y)).mp h10
        exact ha01.trans (ha12.trans hb12)
      · intro h01
        have hb12 : b' 1 y = b' 2 y :=
          h01.symm.trans
            ((relationalAtomicColor_eq_iff h012_023 (0, Sum.inl x) (1, Sum.inr y)).mp h01)
        have hb01 : b' 0 y = b' 1 y :=
          (relationalAtomicColor_eq_iff h012_123 (0, Sum.inr y) (1, Sum.inr y)).mpr hb12
        have ha12 : a' 1 x = b' 2 y :=
          (relationalAtomicColor_eq_iff h012_123 (0, Sum.inl x) (1, Sum.inr y)).mp h01
        exact (ha12.trans hb12.symm).trans hb01.symm
    intro x y
    rcases x with x | x <;> rcases y with y | y
    · exact (relationalAtomicColor_eq_iff h012_123 (0, Sum.inl x) (0, Sum.inl y)).symm
    · exact hxy x y
    · simpa [eq_comm] using hxy y x
    · exact relationalAtomicColor_eq_iff h012_123 (0, Sum.inr x) (0, Sum.inr y)
  obtain ⟨σ, hσ⟩ := exists_empty_equiv_of_eq_iff u₁ u₂ heq
  have hcomp : Sum.elim (a' 0) (b' 1) = σ ∘ Sum.elim (a' 1) (b' 0) := by
    ext x
    have hx := congrFun hσ (finSumFinEquiv x)
    simpa [u₁, u₂] using hx.symm
  have hreal : φ.Realize (Sum.elim (a' 1) (b' 0)) ↔ φ.Realize (Sum.elim (a' 0) (b' 1)) := by
    rw [hcomp, StrongHomClass.realize_formula]
  have h10 : ¬ φ.Realize (Sum.elim (a' 1) (b' 0)) := by
    rw [hab (g₀ 1) (g₀ 0)]
    exact not_lt.mpr (le_of_lt (hg₀ (by decide : 0 < 1)))
  have h01 : φ.Realize (Sum.elim (a' 0) (b' 1)) :=
    (hab (g₀ 0) (g₀ 1)).mpr (hg₀ (by decide : 0 < 1))
  exact h10 (hreal.mpr h01)

/-- Every theory over `Language.empty` is stable. -/
theorem Theory.isStable_of_empty (T : Language.empty.Theory) : T.IsStable := by
  intro m n φ ⟨M, hStr, _, _, hIn⟩
  let _ : Language.empty.Structure M := hStr
  exact Formula.isStableIn_empty φ hIn

/-- Every theory over `Language.empty` is `NSOPₙ` for every `n : ℕ`. -/
theorem Theory.isNSOP_of_empty (T : Language.empty.Theory) (n : ℕ) : T.IsNSOP n :=
  (Theory.isStable_of_empty T).isNSOP n

/-- The complete `Language.empty`-theory of `ℤ` is `NSOPₙ` for every `n : ℕ`. -/
theorem Theory.isNSOP_empty_int (n : ℕ) :
    (@Language.completeTheory Language.empty ℤ Language.emptyStructure).IsNSOP n :=
  Theory.isNSOP_of_empty _ n

/-- Over `Language.empty`, the empty theory `∅` satisfies 4-cycle amalgamation. -/
theorem hasFourCycleAmalgamation_empty : (∅ : Language.empty.Theory).HasFourCycleAmalgamation := by
  classical
  intro D B P _ _ _ _ _ _ _ _ eD f₀ f₁ hcomp hinter
  let B' := { b : B // b ∉ Set.range eD }
  let P' := { p : P // p ∉ Set.range f₀ ∧ p ∉ Set.range f₁ }
  let N : Type 0 := D ⊕ (Fin 4 × B') ⊕ (Fin 4 × P')
  let _ : Language.empty.Structure N := Language.emptyStructure
  let gFun : Fin 4 → B → N := fun i b ↦
    if hb : ∃ d : D, eD d = b then Sum.inl (Classical.choose hb)
    else Sum.inr (Sum.inl (i, ⟨b, hb⟩))
  have hg_inj : ∀ i : Fin 4, Function.Injective (gFun i) := by
    intro i b₁ b₂ hEq
    by_cases h₁ : ∃ d : D, eD d = b₁ <;> by_cases h₂ : ∃ d : D, eD d = b₂
    · simp only [gFun, h₁, h₂, ↓reduceDIte] at hEq
      exact (Classical.choose_spec h₁).symm.trans
        ((congrArg eD (Sum.inl.inj hEq)).trans (Classical.choose_spec h₂))
    · simp only [gFun, h₁, h₂, ↓reduceDIte] at hEq; cases hEq
    · simp only [gFun, h₁, h₂, ↓reduceDIte] at hEq; cases hEq
    · simp only [gFun, h₁, h₂, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).2
  let g : Fin 4 → (B ↪[Language.empty] N) := fun i ↦
    { toFun := gFun i
      inj' := hg_inj i
      map_fun' := fun fn ↦ Empty.elim fn
      map_rel' := fun r ↦ Empty.elim r }
  let hFun : Fin 4 → P → N := fun i p ↦
    if hp₀ : ∃ b : B, f₀ b = p then gFun i (Classical.choose hp₀)
    else if hp₁ : ∃ b : B, f₁ b = p then gFun (i + 1) (Classical.choose hp₁)
    else Sum.inr (Sum.inr (i, ⟨p, hp₀, hp₁⟩))
  have hg_ne_succ : ∀ {i : Fin 4} {b₁ b₂ : B}, gFun i b₁ = gFun (i + 1) b₂ →
      ∃ d : D, eD d = b₁ ∧ eD d = b₂ := by
    intro i b₁ b₂ hEq
    by_cases h₁ : ∃ d : D, eD d = b₁ <;> by_cases h₂ : ∃ d : D, eD d = b₂
    · simp only [gFun, h₁, h₂, ↓reduceDIte] at hEq
      refine ⟨Classical.choose h₁, Classical.choose_spec h₁, ?_⟩
      rw [Sum.inl.inj hEq]
      exact Classical.choose_spec h₂
    · simp only [gFun, h₁, h₂, ↓reduceDIte] at hEq; cases hEq
    · simp only [gFun, h₁, h₂, ↓reduceDIte] at hEq; cases hEq
    · simp only [gFun, h₁, h₂, ↓reduceDIte] at hEq
      have hi : i = i + 1 := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj hEq))).1
      fin_cases i <;> cases hi
  have hg_not_inr_inr : ∀ {i : Fin 4} {b : B} {x : Fin 4 × P'},
      gFun i b ≠ Sum.inr (Sum.inr x) := by
    intro i b x hEq
    by_cases hb : ∃ d : D, eD d = b <;>
      simp only [gFun, hb, ↓reduceDIte] at hEq <;> cases hEq
  have hh_inj : ∀ i : Fin 4, Function.Injective (hFun i) := by
    intro i p₁ p₂ hEq
    have hf : ∀ d : D, f₀ (eD d) = f₁ (eD d) := fun d ↦ congrArg (fun k ↦ k d) hcomp
    by_cases h1₀ : ∃ b : B, f₀ b = p₁ <;> by_cases h2₀ : ∃ b : B, f₀ b = p₂
    · simp only [hFun, h1₀, h2₀, ↓reduceDIte] at hEq
      exact (Classical.choose_spec h1₀).symm.trans
        ((congrArg f₀ (hg_inj i hEq)).trans (Classical.choose_spec h2₀))
    · by_cases h2₁ : ∃ b : B, f₁ b = p₂
      · simp only [hFun, h1₀, h2₀, h2₁, ↓reduceDIte] at hEq
        obtain ⟨d, hd₁, hd₂⟩ := hg_ne_succ hEq
        exact (Classical.choose_spec h1₀).symm.trans
          (by rw [← hd₁, hf d, hd₂]; exact Classical.choose_spec h2₁)
      · simp only [hFun, h1₀, h2₀, h2₁, ↓reduceDIte] at hEq
        exact absurd hEq hg_not_inr_inr
    · by_cases h1₁ : ∃ b : B, f₁ b = p₁
      · simp only [hFun, h1₀, h1₁, h2₀, ↓reduceDIte] at hEq
        obtain ⟨d, hd₁, hd₂⟩ := hg_ne_succ hEq.symm
        exact (Classical.choose_spec h1₁).symm.trans
          (by rw [← hd₂, ← hf d, hd₁]; exact Classical.choose_spec h2₀)
      · simp only [hFun, h1₀, h1₁, h2₀, ↓reduceDIte] at hEq
        exact absurd hEq.symm hg_not_inr_inr
    · by_cases h1₁ : ∃ b : B, f₁ b = p₁ <;> by_cases h2₁ : ∃ b : B, f₁ b = p₂
      · simp only [hFun, h1₀, h1₁, h2₀, h2₁, ↓reduceDIte] at hEq
        exact (Classical.choose_spec h1₁).symm.trans
          ((congrArg f₁ (hg_inj (i + 1) hEq)).trans (Classical.choose_spec h2₁))
      · simp only [hFun, h1₀, h1₁, h2₀, h2₁, ↓reduceDIte] at hEq
        exact absurd hEq hg_not_inr_inr
      · simp only [hFun, h1₀, h1₁, h2₀, h2₁, ↓reduceDIte] at hEq
        exact absurd hEq.symm hg_not_inr_inr
      · simp only [hFun, h1₀, h1₁, h2₀, h2₁, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hEq))).2
  let h : Fin 4 → (P ↪[Language.empty] N) := fun i ↦
    { toFun := hFun i
      inj' := hh_inj i
      map_fun' := fun fn ↦ Empty.elim fn
      map_rel' := fun r ↦ Empty.elim r }
  refine ⟨N, inferInstance, ⟨h 0 (Classical.arbitrary P)⟩, ⟨fun _ hf ↦ False.elim hf⟩, g, h,
    fun i ↦ ⟨?_, ?_⟩⟩
  · ext b
    change hFun i (f₀ b) = gFun i b
    have hp₀ : ∃ b' : B, f₀ b' = f₀ b := ⟨b, rfl⟩
    simp only [hFun, hp₀, ↓reduceDIte]
    exact congrArg (gFun i) (f₀.injective (Classical.choose_spec hp₀))
  · ext b
    change hFun i (f₁ b) = gFun (i + 1) b
    by_cases hp₀ : ∃ b₀ : B, f₀ b₀ = f₁ b
    · simp only [hFun, hp₀, ↓reduceDIte]
      have hmem : f₁ b ∈ Set.range f₀ ∩ Set.range f₁ := ⟨hp₀, ⟨b, rfl⟩⟩
      rw [hinter] at hmem
      rcases hmem with ⟨d, hd⟩
      have hd₁ : eD d = b := f₁.injective
        ((congrArg (fun k ↦ k d) hcomp).symm.trans hd)
      have hd₀ : eD d = Classical.choose hp₀ :=
        f₀.injective (hd.trans (Classical.choose_spec hp₀).symm)
      have hex₀ : ∃ d₀ : D, eD d₀ = Classical.choose hp₀ := ⟨d, hd₀⟩
      have hex₁ : ∃ d₁ : D, eD d₁ = b := ⟨d, hd₁⟩
      simp only [gFun, hex₀, hex₁, ↓reduceDIte]
      congr 1
      exact (eD.injective ((Classical.choose_spec hex₀).trans hd₀.symm)).trans
        (eD.injective ((Classical.choose_spec hex₁).trans hd₁.symm)).symm
    · have hp₁ : ∃ b' : B, f₁ b' = f₁ b := ⟨b, rfl⟩
      simp only [hFun, hp₀, hp₁, ↓reduceDIte]
      exact congrArg (gFun (i + 1)) (f₁.injective (Classical.choose_spec hp₁))

private lemma empty_all_step_imp {M N : Type*}
    [Language.empty.Structure M] [Language.empty.Structure N] [Infinite M]
    {k m : ℕ} {ψ : Language.empty.BoundedFormula (Fin k) (m + 1)}
    (ih : ∀ (v₁ : Fin k → M) (v₂ : Fin k → N) (xs₁ : Fin (m + 1) → M) (xs₂ : Fin (m + 1) → N),
      (∀ i j : Fin k, v₁ i = v₁ j ↔ v₂ i = v₂ j) →
      (∀ (i : Fin k) (j : Fin (m + 1)), v₁ i = xs₁ j ↔ v₂ i = xs₂ j) →
      (∀ i j : Fin (m + 1), xs₁ i = xs₁ j ↔ xs₂ i = xs₂ j) →
      (ψ.Realize v₁ xs₁ → ψ.Realize v₂ xs₂))
    {v₁ : Fin k → M} {v₂ : Fin k → N} {xs₁ : Fin m → M} {xs₂ : Fin m → N}
    (hvv : ∀ i j : Fin k, v₁ i = v₁ j ↔ v₂ i = v₂ j)
    (hvx : ∀ (i : Fin k) (j : Fin m), v₁ i = xs₁ j ↔ v₂ i = xs₂ j)
    (hxx : ∀ i j : Fin m, xs₁ i = xs₁ j ↔ xs₂ i = xs₂ j)
    (h : ∀ a : M, ψ.Realize v₁ (Fin.snoc xs₁ a)) :
    ∀ b : N, ψ.Realize v₂ (Fin.snoc xs₂ b) := by
  classical
  intro b
  by_cases hexv : ∃ i : Fin k, v₂ i = b
  · rcases hexv with ⟨i, rfl⟩
    refine ih v₁ v₂ (Fin.snoc xs₁ (v₁ i)) (Fin.snoc xs₂ (v₂ i)) hvv ?_ ?_ (h (v₁ i))
    · intro i' j'
      refine Fin.lastCases (by simpa using hvv i' i) (fun j₀ ↦ by simpa using hvx i' j₀) j'
    · intro i' j'
      refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i' <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j'
      · simp
      · simpa [eq_comm] using hvx i j₀
      · simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [eq_comm (a := xs₁ i₀), eq_comm (a := xs₂ i₀)]
        exact hvx i i₀
      · simpa using hxx i₀ j₀
  · by_cases hexx : ∃ j : Fin m, xs₂ j = b
    · rcases hexx with ⟨j, rfl⟩
      refine ih v₁ v₂ (Fin.snoc xs₁ (xs₁ j)) (Fin.snoc xs₂ (xs₂ j)) hvv ?_ ?_ (h (xs₁ j))
      · intro i' j'
        refine Fin.lastCases (by simpa using hvx i' j) (fun j₀ ↦ by simpa using hvx i' j₀) j'
      · intro i' j'
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i' <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j'
        · simp
        · simpa [eq_comm] using hxx j₀ j
        · simpa using hxx i₀ j
        · simpa using hxx i₀ j₀
    · push Not at hexv hexx
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
        (Finset.univ.image v₁ ∪ Finset.univ.image xs₁)
      have hav : ∀ i : Fin k, v₁ i ≠ a := fun i hEq ↦
        ha (hEq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have hax : ∀ j : Fin m, xs₁ j ≠ a := fun j hEq ↦
        ha (hEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      refine ih v₁ v₂ (Fin.snoc xs₁ a) (Fin.snoc xs₂ b) hvv ?_ ?_ (h a)
      · intro i' j'
        refine Fin.lastCases (by simp [hav i', hexv i'])
          (fun j₀ ↦ by simpa using hvx i' j₀) j'
      · intro i' j'
        refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i' <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j'
        · simp
        · simp [(hax j₀).symm, (hexx j₀).symm]
        · simp [hax i₀, hexx i₀]
        · simpa using hxx i₀ j₀

private lemma empty_realize_iff_of_infinite {M N : Type*}
    [Language.empty.Structure M] [Language.empty.Structure N]
    [Infinite M] [Infinite N] :
    ∀ {k m : ℕ} (φ : Language.empty.BoundedFormula (Fin k) m)
      (v₁ : Fin k → M) (v₂ : Fin k → N) (xs₁ : Fin m → M) (xs₂ : Fin m → N),
      (∀ i j : Fin k, v₁ i = v₁ j ↔ v₂ i = v₂ j) →
      (∀ (i : Fin k) (j : Fin m), v₁ i = xs₁ j ↔ v₂ i = xs₂ j) →
      (∀ i j : Fin m, xs₁ i = xs₁ j ↔ xs₂ i = xs₂ j) →
      (φ.Realize v₁ xs₁ ↔ φ.Realize v₂ xs₂) := by
  intro k m φ
  induction φ with
  | falsum => intro _ _ _ _ _ _ _; exact Iff.rfl
  | @equal m t₁ t₂ =>
    intro v₁ v₂ xs₁ xs₂ hvv hvx hxx
    simp only [BoundedFormula.Realize]
    cases t₁ with
    | func f _ => exact Empty.elim f
    | var a₁ =>
      cases t₂ with
      | func f _ => exact Empty.elim f
      | var a₂ =>
        rcases a₁ with i₁ | j₁ <;> rcases a₂ with i₂ | j₂
        · exact hvv i₁ i₂
        · exact hvx i₁ j₂
        · simpa [eq_comm] using hvx i₂ j₁
        · exact hxx j₁ j₂
  | rel R _ => exact Empty.elim R
  | imp _ _ ih₁ ih₂ =>
    intro v₁ v₂ xs₁ xs₂ hvv hvx hxx
    simp only [BoundedFormula.Realize]
    exact imp_congr (ih₁ v₁ v₂ xs₁ xs₂ hvv hvx hxx) (ih₂ v₁ v₂ xs₁ xs₂ hvv hvx hxx)
  | @all m ψ ih =>
    intro v₁ v₂ xs₁ xs₂ hvv hvx hxx
    simp only [BoundedFormula.Realize]
    exact ⟨empty_all_step_imp (fun u₁ u₂ ys₁ ys₂ a b c ↦ (ih u₁ u₂ ys₁ ys₂ a b c).mp)
        hvv hvx hxx,
      empty_all_step_imp (fun u₁ u₂ ys₁ ys₂ a b c ↦ (ih u₂ u₁ ys₂ ys₁
        (fun i j ↦ (a i j).symm) (fun i j ↦ (b i j).symm) (fun i j ↦ (c i j).symm)).mpr)
        (fun i j ↦ (hvv i j).symm) (fun i j ↦ (hvx i j).symm) (fun i j ↦ (hxx i j).symm)⟩

private noncomputable def emptyDistinctSentence (m : ℕ) : Language.empty.Sentence :=
  Formula.iExs (Fin m)
    (Formula.iInf fun p : { p : Fin m × Fin m // p.1 ≠ p.2 } ↦
      ∼((Term.var (Sum.inr p.1.1)).equal (Term.var (Sum.inr p.1.2))))

private lemma realize_emptyDistinctSentence_iff {M : Type*} [Language.empty.Structure M] (m : ℕ) :
    M ⊨ emptyDistinctSentence m ↔ ∃ f : Fin m → M, Function.Injective f := by
  simp only [emptyDistinctSentence, Sentence.Realize, Formula.realize_iExs, Formula.realize_iInf,
    Formula.realize_not, Formula.realize_equal, Term.realize_var, Sum.elim_inr]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun i j hij ↦ by_contra fun hne ↦ hf ⟨(i, j), hne⟩ hij⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, fun p hEq ↦ p.2 (hf hEq)⟩⟩

private lemma infinite_of_model_completeTheory_empty_int {M : Type*}
    [Language.empty.Structure M]
    [M ⊨ @Language.completeTheory Language.empty ℤ Language.emptyStructure] :
    Infinite M := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  rw [← not_finite_iff_infinite]
  intro hFin
  let hF : Fintype M := Fintype.ofFinite M
  let m : ℕ := hF.card + 1
  have hZ : ℤ ⊨ emptyDistinctSentence m :=
    (realize_emptyDistinctSentence_iff m).mpr
      ⟨fun i ↦ (i : ℤ), fun _ _ h ↦ Fin.ext (Int.ofNat.inj h)⟩
  have hM : M ⊨ emptyDistinctSentence m :=
    Theory.realize_sentence_of_mem _ ((Language.mem_completeTheory).mpr hZ)
  obtain ⟨f, hf⟩ := (realize_emptyDistinctSentence_iff m).mp hM
  have hle := @Fintype.card_le_of_injective (Fin m) M _ hF f hf
  rw [Fintype.card_fin] at hle
  omega

/-- Joint non-vacuity witness for `Theory.isNSOP_four_of_hasFourCycleAmalgamation`: over
`Language.empty`, the pair `T₀ = ∅` and `T = Th(ℤ)` simultaneously satisfies every hypothesis of
Shelah's 4-cycle amalgamation criterion (`T₀.IsUniversal`, `T.IsComplete`,
`T.HasQuantifierElimination`, model inclusion, model embedding, and 4-cycle amalgamation) on a
`[Nontrivial]` carrier `ℤ`, yielding `T.IsNSOP 4`. -/
theorem exists_nontrivial_isNSOP_four_of_hasFourCycleAmalgamation :
    ∃ (L : Language.{0, 0}) (_ : L.IsRelational) (_ : Finite (Σ n, L.Relations n))
      (T₀ T : L.Theory) (_ : T₀.IsUniversal) (M : Type) (_ : L.Structure M) (_ : Nontrivial M),
      M ⊨ T ∧ T.IsComplete ∧ T.HasQuantifierElimination ∧
      (∀ (N : Type) [L.Structure N] [Nonempty N], N ⊨ T → N ⊨ T₀) ∧
      (∀ (N₀ : Type) [L.Structure N₀] [Nonempty N₀], N₀ ⊨ T₀ →
        ∃ (N : Type) (_ : L.Structure N) (_ : Nonempty N), N ⊨ T ∧ Nonempty (N₀ ↪[L] N)) ∧
      T₀.HasFourCycleAmalgamation ∧ T.IsNSOP 4 := by
  let _ : Language.empty.Structure ℤ := Language.emptyStructure
  let T₀ : Language.empty.Theory := ∅
  let T : Language.empty.Theory := Language.empty.completeTheory ℤ
  have hT₀ : T₀.IsUniversal := ⟨fun _ h ↦ False.elim h⟩
  have hcomp : T.IsComplete := completeTheory.isComplete Language.empty ℤ
  have hQE : T.HasQuantifierElimination := by
    rw [← Structure.hasQuantifierElimination_iff_completeTheory Language.empty ℤ,
      Structure.hasQuantifierElimination_iff_fin]
    intro k n φ
    classical
    let m : ℕ := k + n
    let e : Fin k ⊕ Fin n ≃ Fin m := finSumFinEquiv
    let φ₀ : Language.empty.Formula (Fin m) := φ.toFormula.relabel e
    let partClause : (Fin m → Fin m) → Language.empty.Formula (Fin m) := fun p ↦
      BoundedFormula.listInf ((Finset.univ : Finset (Fin m × Fin m)).toList.map fun q ↦
        if p q.1 = p q.2 then
          Term.bdEqual (Term.var (Sum.inl q.1)) (Term.var (Sum.inl q.2))
        else
          (Term.bdEqual (Term.var (Sum.inl q.1)) (Term.var (Sum.inl q.2))).not)
    have hpart_qf : ∀ p, (partClause p).IsQF := fun p ↦
      BoundedFormula.IsQF.listInf fun θ hθ ↦ by
        simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hθ
        rcases hθ with ⟨q, rfl⟩
        split_ifs
        · exact (BoundedFormula.IsAtomic.equal _ _).isQF
        · exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
    have hpart_real : ∀ (p : Fin m → Fin m) (w : Fin m → ℤ),
        (partClause p).Realize w ↔ ∀ i j : Fin m, w i = w j ↔ p i = p j := by
      intro p w
      simp only [partClause, Formula.Realize, BoundedFormula.realize_listInf, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index, Prod.forall]
      constructor
      · intro h i j
        have hij := h _ i j rfl
        split_ifs at hij with hp
        · simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl] at hij
          exact ⟨fun _ ↦ hp, fun _ ↦ hij⟩
        · simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
            Term.realize_var, Sum.elim_inl] at hij
          exact ⟨fun hw ↦ absurd hw hij, fun hp' ↦ absurd hp' hp⟩
      · rintro h _ i j rfl
        split_ifs with hp
        · simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl]
          exact (h i j).mpr hp
        · simp only [BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
            Term.realize_var, Sum.elim_inl]
          intro hw
          exact hp ((h i j).mp hw)
    let partOf : (Fin m → ℤ) → (Fin m → Fin m) := fun w i ↦
      (Finset.univ.filter fun j ↦ w j = w i).min' ⟨i, by simp⟩
    have hpartOf_spec : ∀ w : Fin m → ℤ, (partClause (partOf w)).Realize w := by
      intro w
      rw [hpart_real]
      intro i j
      have hset : (w i = w j) ↔
          (Finset.univ.filter fun r ↦ w r = w i) = (Finset.univ.filter fun r ↦ w r = w j) := by
        refine ⟨fun hij ↦ ?_, fun hEq ↦ ?_⟩
        · ext r; simp [hij]
        · have hi : i ∈ Finset.univ.filter fun r ↦ w r = w j := hEq ▸ (by simp)
          exact (Finset.mem_filter.mp hi).2
      refine ⟨fun hij ↦ ?_, fun hmin ↦ ?_⟩
      · simp only [partOf]
        congr 1
        exact hset.mp hij
      · have hmem : partOf w i ∈ Finset.univ.filter fun r ↦ w r = w i :=
          Finset.min'_mem _ _
        have hmem' : partOf w j ∈ Finset.univ.filter fun r ↦ w r = w j :=
          Finset.min'_mem _ _
        rw [hmin] at hmem
        exact ((Finset.mem_filter.mp hmem).2.symm).trans (Finset.mem_filter.mp hmem').2
    let S : Finset (Fin m → Fin m) :=
      Finset.univ.filter fun p ↦ ∃ w : Fin m → ℤ, (partClause p).Realize w ∧ φ₀.Realize w
    let ψ₀ : Language.empty.Formula (Fin m) :=
      BoundedFormula.listSup (S.toList.map partClause)
    let ψ₁ : Language.empty.Formula (Fin k ⊕ Fin n) := ψ₀.relabel e.symm
    let ψ : Language.empty.BoundedFormula (Fin k) n :=
      (BoundedFormula.relabel (id : Fin k ⊕ Fin n → Fin k ⊕ Fin n) ψ₁).castLE (Nat.add_zero n).le
    have hψ₀_qf : ψ₀.IsQF := BoundedFormula.IsQF.listSup fun θ hθ ↦ by
      simp only [List.mem_map] at hθ
      rcases hθ with ⟨p, _, rfl⟩
      exact hpart_qf p
    refine ⟨ψ, BoundedFormula.IsQF.castLE
      (BoundedFormula.IsQF.relabel
        (BoundedFormula.IsQF.relabel hψ₀_qf (Sum.inl ∘ e.symm))
        (id : Fin k ⊕ Fin n → Fin k ⊕ Fin n)), fun v xs ↦ ?_⟩
    have hφ_iff : φ.Realize v xs ↔ φ₀.Realize (Sum.elim v xs ∘ e.symm) := by
      dsimp only [φ₀]
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      have hcomp : (Sum.elim v xs ∘ e.symm) ∘ e = Sum.elim v xs := by
        ext q; simp
      rw [hcomp, Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hψ_iff : ψ.Realize v xs ↔ ψ₀.Realize (Sum.elim v xs ∘ e.symm) := by
      dsimp only [ψ, ψ₁]
      rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero n), BoundedFormula.realize_relabel,
        Formula.relabel, BoundedFormula.realize_relabel, Formula.Realize]
      have hv : (Sum.elim (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ id)
          (((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) ∘ Fin.castAdd 0) ∘
          Sum.inl ∘ e.symm) = Sum.elim v xs ∘ e.symm := by
        ext q
        simp [Fin.castAdd]
      have hxs : (((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.natAdd n) ∘ Fin.natAdd 0) =
          (default : Fin 0 → ℤ) := Subsingleton.elim _ _
      rw [hv, hxs]
      exact iff_of_eq (congrArg (BoundedFormula.Realize ψ₀ (Sum.elim v xs ∘ e.symm))
        (Subsingleton.elim _ _))
    rw [hφ_iff, hψ_iff]
    let w : Fin m → ℤ := Sum.elim v xs ∘ e.symm
    change φ₀.Realize w ↔ ψ₀.Realize w
    simp only [ψ₀, Formula.Realize, BoundedFormula.realize_listSup, List.mem_map,
      Finset.mem_toList]
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, exists_exists_and_eq_and]
    constructor
    · intro hφw
      exact ⟨partOf w, ⟨w, hpartOf_spec w, hφw⟩, hpartOf_spec w⟩
    · rintro ⟨p, ⟨w', hw', hφw'⟩, hw⟩
      have heq_ij : ∀ i j : Fin m, w' i = w' j ↔ w i = w j := fun i j ↦
        ((hpart_real p w').mp hw' i j).trans ((hpart_real p w).mp hw i j).symm
      change BoundedFormula.Realize φ₀ w' _ at hφw'
      convert (empty_realize_iff_of_infinite φ₀ w' w default default
        heq_ij (fun _ j ↦ j.elim0) (fun i _ ↦ i.elim0)).mp
        (Subsingleton.elim _ (default : Fin 0 → ℤ) ▸ hφw')
  have hsub : ∀ (N : Type) [Language.empty.Structure N] [Nonempty N], N ⊨ T → N ⊨ T₀ :=
    fun _ _ _ _ ↦ ⟨fun _ hf ↦ False.elim hf⟩
  have hemb : ∀ (N₀ : Type) [Language.empty.Structure N₀] [Nonempty N₀], N₀ ⊨ T₀ →
      ∃ (N : Type) (_ : Language.empty.Structure N) (_ : Nonempty N),
        N ⊨ T ∧ Nonempty (N₀ ↪[Language.empty] N) := by
    intro N₀ _ _ _
    let N : Type := N₀ ⊕ ℕ
    let _ : Language.empty.Structure N := Language.emptyStructure
    have _ : Infinite N := Infinite.of_injective Sum.inr Sum.inr_injective
    have hNT : N ⊨ T := by
      rw [Theory.model_iff]
      intro σ hσ
      rw [Language.mem_completeTheory] at hσ
      rw [Sentence.Realize] at hσ ⊢
      have hZ : BoundedFormula.Realize (Formula.relabel (Empty.elim : Empty → Fin 0) σ)
          (Fin.elim0 : Fin 0 → ℤ) Fin.elim0 := by
        have hZ0 : Formula.Realize (M := ℤ)
            (Formula.relabel (Empty.elim : Empty → Fin 0) σ) Fin.elim0 := by
          rw [Formula.realize_relabel]
          exact (Subsingleton.elim _ (Fin.elim0 ∘ Empty.elim : Empty → ℤ) ▸ hσ)
        exact (Subsingleton.elim (Fin.elim0 : Fin 0 → ℤ) _ ▸ hZ0)
      have hN := (empty_realize_iff_of_infinite (M := ℤ) (N := N)
        (Formula.relabel (Empty.elim : Empty → Fin 0) σ)
        Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0
        (fun i _ ↦ i.elim0) (fun i _ ↦ i.elim0) (fun i _ ↦ i.elim0)).mp hZ
      have hN' : Formula.Realize (M := N)
          (Formula.relabel (Empty.elim : Empty → Fin 0) σ) Fin.elim0 :=
        Subsingleton.elim (Fin.elim0 : Fin 0 → N) _ ▸ hN
      rw [Formula.realize_relabel] at hN'
      exact (congrArg (Formula.Realize (M := N) σ) (Subsingleton.elim _ _)).mp hN'
    let emb : N₀ ↪[Language.empty] N :=
      { toFun := Sum.inl
        inj' := Sum.inl_injective
        map_fun' := fun fn ↦ Empty.elim fn
        map_rel' := fun r ↦ Empty.elim r }
    exact ⟨N, inferInstance, ⟨Sum.inr 0⟩, hNT, ⟨emb⟩⟩
  refine ⟨Language.empty, inferInstance, inferInstance, T₀, T, hT₀, ℤ, Language.emptyStructure,
    inferInstance, inferInstance, hcomp, hQE, hsub, hemb, hasFourCycleAmalgamation_empty,
    Theory.isNSOP_four_of_hasFourCycleAmalgamation hcomp hQE hsub hemb
      hasFourCycleAmalgamation_empty⟩

end Witnesses

end FirstOrder.Language
