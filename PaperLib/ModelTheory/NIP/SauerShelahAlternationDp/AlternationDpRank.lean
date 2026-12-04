module

public import PaperLib.ModelTheory.NIP.SauerShelahAlternationDp.SauerShelahDensity
public import Mathlib.ModelTheory.Order

import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
import PaperLib.ModelTheory.LinearOrder.DenseOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# `ict`-Patterns, Mutual Indiscernibility, `dp`-Rank, and `dp`-Minimality of DLO

Builds the `ict`-pattern and theory-level `dp`-rank framework on top of
`PaperLib.ModelTheory.NIP.SauerShelahAlternationDp.SauerShelahDensity`:
1. Finite and infinite `ict`-patterns (`HasICTPatternIn`, `HasInfICTPatternIn`,
   `HasTheoryICTPattern`), `dpRank`, and `IsDpMinimal`.
2. Hypergraph-Ramsey mutual indiscernible extraction
   (`exists_mutuallyIndiscernible_ictPattern_of_hasTheoryICTPattern`), single-formula `ict`
   characterization of NIP (`isNIPFormula_iff_bounded_singleFormulaICTPattern`), and
   `isNIPFormula_of_dpRank_lt_top`.
3. Constant-expansion invariance (`dpRank_withConstants_eq`), rank-zero additivity
   (`dpRank_add_eq_of_dpRank_zero`), interval-complexity upper bounds on `ict`-patterns
   (`not_hasICTPattern_two_of_ordConnected`), and exact `dp`-minimality
   `dpRank Language.order Language.order.dlo 1 = 1` (`ictPattern_dpRank_subadditivity_minimality`).

## Main definitions

- `PaperLib.ModelTheory.NIPSimpleImaginaries.HasICTPatternIn`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.HasInfICTPatternIn`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.HasTheoryICTPattern`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.dpRank`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.IsDpMinimal`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.IsMutuallyIndiscernibleSeq`

## Main results

- `exists_mutuallyIndiscernible_ictPattern_of_hasTheoryICTPattern` in
  `PaperLib.ModelTheory.NIPSimpleImaginaries`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.isNIPFormula_iff_bounded_singleFormulaICTPattern`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.isNIPFormula_of_dpRank_lt_top`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.dpRank_withConstants_eq`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.dpRank_add_eq_of_dpRank_zero`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.not_hasICTPattern_two_of_ordConnected`
- `PaperLib.ModelTheory.NIPSimpleImaginaries.ictPattern_dpRank_subadditivity_minimality`

## References

- P. Simon, *A Guide to NIP Theories*, Lecture Notes in Logic 44, Cambridge Univ. Press, 2015.
- A. Onshuus and A. Usvyatsov, *On dp-minimality, strong dependence and weight*, J. Symbolic Logic
  76 (2011), 737–758.
- I. Kaplan, A. Onshuus, and A. Usvyatsov, *Additivity of the dp-rank*, Trans. Amer. Math. Soc.
  365 (2013), 5783–5804.
-/

public section

universe u v u₁ u₂ u₃ w

namespace PaperLib.ModelTheory.NIPSimpleImaginaries

open FirstOrder FirstOrder.Language ModelTheory.TypesNIPSimple

/-! ### 1. `ict`-Patterns, `dp`-Rank, and Basic Monotonicity -/

section ICTAndDpRank

/-- A finite `n × m` `ict`-pattern (independent contradictory array of depth `n` and width `m`)
for `α`-tuples in `M`: formulas `φᵢ(x; yᵢ)` and parameters `b_{i, j}` such that every
selector `η : Fin n → Fin m` is realized by some `a : α → M`. -/
@[expose] def HasICTPatternIn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Type u₁) (n m : ℕ) : Prop :=
  ∃ (ds : Fin n → ℕ) (φ : ∀ i : Fin n, L.Formula (α ⊕ Fin (ds i)))
    (b : ∀ i : Fin n, Fin m → Fin (ds i) → M),
    ∀ η : Fin n → Fin m, ∃ a : α → M, ∀ (i : Fin n) (j : Fin m),
      (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i

/-- Unfolding equivalence for `HasICTPatternIn`. -/
theorem hasICTPatternIn_iff (L : Language.{u, v}) {M : Type w} [L.Structure M]
    {α : Type u₁} {n m : ℕ} : HasICTPatternIn L M α n m ↔
      ∃ (ds : Fin n → ℕ) (φ : ∀ i : Fin n, L.Formula (α ⊕ Fin (ds i)))
        (b : ∀ i : Fin n, Fin m → Fin (ds i) → M),
        ∀ η : Fin n → Fin m, ∃ a : α → M, ∀ (i : Fin n) (j : Fin m),
          (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i := Iff.rfl

/-- Downward monotonicity of `HasICTPatternIn` in depth `n`. -/
theorem HasICTPatternIn.mono_depth {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    {α : Type u₁} {n₁ n₂ m : ℕ} (hn : n₁ ≤ n₂) (h : HasICTPatternIn L M α n₂ m) :
    HasICTPatternIn L M α n₁ m := by
  obtain ⟨ds, φ, b, hη⟩ := h
  let emb : Fin n₁ → Fin n₂ := Fin.castLE hn
  refine ⟨fun i ↦ ds (emb i), fun i ↦ φ (emb i), fun i ↦ b (emb i), fun η ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ ↦ Classical.arbitrary M, fun _ j ↦ Fin.elim0 j⟩
  · let η' : Fin n₂ → Fin m := fun j ↦ if hj : j.val < n₁ then η ⟨j.val, hj⟩ else ⟨0, hm⟩
    obtain ⟨a, ha⟩ := hη η'
    refine ⟨a, fun i j ↦ (ha (emb i) j).trans ?_⟩
    simp [η', emb, i.isLt]

/-- Downward monotonicity of `HasICTPatternIn` in width `m`. -/
theorem HasICTPatternIn.mono_width {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type u₁} {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (h : HasICTPatternIn L M α n m₂) :
    HasICTPatternIn L M α n m₁ := by
  obtain ⟨ds, φ, b, hη⟩ := h
  let emb : Fin m₁ → Fin m₂ := Fin.castLE hm
  refine ⟨ds, φ, fun i j ↦ b i (emb j), fun η ↦ ?_⟩
  obtain ⟨a, ha⟩ := hη fun i ↦ emb (η i)
  refine ⟨a, fun i j ↦ (ha i (emb j)).trans ?_⟩
  exact ⟨fun heq ↦ Fin.ext (by simpa [emb] using congrArg Fin.val heq),
    fun heq ↦ congrArg emb heq⟩

/-- Reindexing object variables along an injection `f : α → α'` in a nonempty structure
transports `HasICTPatternIn` forward. -/
theorem HasICTPatternIn.of_inj_vars {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]
    {α : Type u₁} {α' : Type u₂} {f : α → α'} (hf : Function.Injective f) {n m : ℕ}
    (h : HasICTPatternIn L M α n m) : HasICTPatternIn L M α' n m := by
  classical
  obtain ⟨ds, φ, b, hη⟩ := h
  refine ⟨ds, fun i ↦ (φ i).relabel (Sum.map f id), b, fun η ↦ ?_⟩
  obtain ⟨a, ha⟩ := hη η
  let a' : α' → M := fun y ↦
    if hy : ∃ x, f x = y then a (Classical.choose hy) else Classical.arbitrary M
  have ha'_comp : a' ∘ f = a := funext fun x ↦ by
    have hx : ∃ x₀, f x₀ = f x := ⟨x, rfl⟩
    simp only [Function.comp_apply, a', hx, ↓reduceDIte]
    exact congrArg a (hf (Classical.choose_spec hx))
  refine ⟨a', fun i j ↦ ?_⟩
  rw [Formula.realize_relabel,
    show Sum.elim a' (b i j) ∘ Sum.map f id = Sum.elim a (b i j) from
      funext fun z ↦ by cases z with | inl x => exact congrFun ha'_comp x | inr _ => rfl]
  exact ha i j

/-- An infinite-width `ict`-pattern of depth `n` in `M` with fixed formulas `φᵢ` (`i : Fin n`)
and `ℕ`-indexed rows `b i k`. -/
@[expose] def HasInfICTPatternIn (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (α : Type u₁) (n : ℕ) : Prop :=
  ∃ (ds : Fin n → ℕ) (φ : ∀ i : Fin n, L.Formula (α ⊕ Fin (ds i)))
    (b : ∀ i : Fin n, ℕ → Fin (ds i) → M),
    ∀ η : Fin n → ℕ, ∃ a : α → M, ∀ (i : Fin n) (k : ℕ),
      (φ i).Realize (Sum.elim a (b i k)) ↔ k = η i

/-- Restricting an infinite-width `ict`-pattern to `Fin m` yields `HasICTPatternIn L M α n m`. -/
theorem HasInfICTPatternIn.hasICTPatternIn {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {α : Type u₁} {n : ℕ} (h : HasInfICTPatternIn L M α n) (m : ℕ) :
    HasICTPatternIn L M α n m := by
  obtain ⟨ds, φ, b, hη⟩ := h
  refine ⟨ds, φ, fun i j ↦ b i j.val, fun η ↦ ?_⟩
  obtain ⟨a, ha⟩ := hη fun i ↦ (η i).val
  exact ⟨a, fun i j ↦ (ha i j.val).trans Fin.ext_iff.symm⟩

/-- Theory-level `ict`-pattern of depth `n` in `m` object variables: there exist `n` formulas
`φᵢ` realizing arbitrarily wide finite `ict`-patterns in nonempty models of `T`. -/
@[expose] def HasTheoryICTPattern (L : Language.{u, v}) (T : L.Theory) (m n : ℕ) : Prop :=
  ∃ (ds : Fin n → ℕ) (φ : ∀ i : Fin n, L.Formula (Fin m ⊕ Fin (ds i))),
    ∀ w : ℕ, ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
      (b : ∀ i : Fin n, Fin w → Fin (ds i) → M),
      ∀ η : Fin n → Fin w, ∃ a : Fin m → M, ∀ (i : Fin n) (j : Fin w),
        (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i

/-- Unfolding equivalence for `HasTheoryICTPattern`. -/
theorem hasTheoryICTPattern_iff (L : Language.{u, v}) {T : L.Theory} {m n : ℕ} :
    HasTheoryICTPattern L T m n ↔
      ∃ (ds : Fin n → ℕ) (φ : ∀ i : Fin n, L.Formula (Fin m ⊕ Fin (ds i))),
        ∀ w : ℕ, ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M) (_ : M ⊨ T)
          (b : ∀ i : Fin n, Fin w → Fin (ds i) → M),
          ∀ η : Fin n → Fin w, ∃ a : Fin m → M, ∀ (i : Fin n) (j : Fin w),
            (φ i).Realize (Sum.elim a (b i j)) ↔ j = η i := Iff.rfl

/-- Downward monotonicity of `HasTheoryICTPattern` in depth `n`. -/
theorem HasTheoryICTPattern.mono_depth {L : Language.{u, v}} {T : L.Theory} {m n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) (h : HasTheoryICTPattern L T m n₂) : HasTheoryICTPattern L T m n₁ := by
  obtain ⟨ds, φ, hw⟩ := h
  let emb : Fin n₁ → Fin n₂ := Fin.castLE hn
  refine ⟨fun i ↦ ds (emb i), fun i ↦ φ (emb i), fun w ↦ ?_⟩
  obtain ⟨M, hStr, hNe, hMod, b, hη⟩ := hw w
  refine ⟨M, hStr, hNe, hMod, fun i ↦ b (emb i), fun η ↦ ?_⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw'
  · have _ := hNe; exact ⟨fun _ ↦ Classical.arbitrary M, fun _ j ↦ Fin.elim0 j⟩
  · let η' : Fin n₂ → Fin w := fun j ↦ if hj : j.val < n₁ then η ⟨j.val, hj⟩ else ⟨0, hw'⟩
    obtain ⟨a, ha⟩ := hη η'
    refine ⟨a, fun i j ↦ (ha (emb i) j).trans ?_⟩
    simp [η', emb, i.isLt]

/-- Monotonicity of `HasTheoryICTPattern` in the number of object variables `m`. -/
theorem HasTheoryICTPattern.mono_vars {L : Language.{u, v}} {T : L.Theory} {m₁ m₂ n : ℕ}
    (hm : m₁ ≤ m₂) (h : HasTheoryICTPattern L T m₁ n) : HasTheoryICTPattern L T m₂ n := by
  obtain ⟨ds, φ, hw⟩ := h
  let emb : Fin m₁ → Fin m₂ := Fin.castLE hm
  refine ⟨ds, fun i ↦ (φ i).relabel (Sum.map emb id), fun w ↦ ?_⟩
  obtain ⟨M, hStr, hNe, hMod, b, hη⟩ := hw w
  let _ : L.Structure M := hStr; have _ : Nonempty M := hNe
  refine ⟨M, hStr, hNe, hMod, b, fun η ↦ ?_⟩
  obtain ⟨a, ha⟩ := hη η
  let a' : Fin m₂ → M := fun j ↦
    if hj : j.val < m₁ then a ⟨j.val, hj⟩ else Classical.arbitrary M
  refine ⟨a', fun i j ↦ ?_⟩
  rw [Formula.realize_relabel,
    show Sum.elim a' (b i j) ∘ Sum.map emb id = Sum.elim a (b i j) from
      funext fun z ↦ by cases z with | inl x => simp [a', emb, x.isLt] | inr _ => rfl]
  exact ha i j

/-- **dp-Rank** of a theory `T` in `m` object variables: supremum of depths `n` of
`HasTheoryICTPattern L T m n`. -/
@[expose] noncomputable def dpRank (L : Language.{u, v}) (T : L.Theory) (m : ℕ) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : HasTheoryICTPattern L T m n), (n : ℕ∞)

/-- `T` is **dp-minimal** if `dpRank L T 1 ≤ 1`. -/
@[expose] def IsDpMinimal (L : Language.{u, v}) (T : L.Theory) : Prop :=
  dpRank L T 1 ≤ 1

/-- Characterization of `dpRank L T m ≤ d`. -/
theorem dpRank_le_coe_iff (L : Language.{u, v}) {T : L.Theory} {m d : ℕ} :
    dpRank L T m ≤ (d : ℕ∞) ↔ ¬ HasTheoryICTPattern L T m (d + 1) := by
  refine ⟨fun hle hict ↦ ?_, fun hno ↦ ?_⟩
  · have h2 : ((d + 1 : ℕ) : ℕ∞) ≤ (d : ℕ∞) := (le_iSup₂_of_le (d + 1) hict le_rfl).trans hle
    exact absurd (ENat.natCast_le_natCast.mp h2) (Nat.not_succ_le_self d)
  · refine iSup₂_le fun n hn ↦ ENat.natCast_le_natCast.mpr ?_
    by_contra hgt
    exact hno (hn.mono_depth (by omega))

/-- Lower bound on `dpRank` from a theory `ict`-pattern witness. -/
theorem coe_le_dpRank (L : Language.{u, v}) {T : L.Theory} {m n : ℕ}
    (h : HasTheoryICTPattern L T m n) : (n : ℕ∞) ≤ dpRank L T m :=
  le_iSup₂_of_le n h le_rfl

/-- `dpRank` is monotone in the variable count `m`. -/
@[gcongr] theorem dpRank_mono_vars (L : Language.{u, v}) (T : L.Theory) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) : dpRank L T m₁ ≤ dpRank L T m₂ :=
  iSup₂_le fun _ hn ↦ coe_le_dpRank L (hn.mono_vars hm)

/-- In `0` object variables, `dpRank L T 0 = 0`. -/
@[simp] theorem dpRank_zero_vars (L : Language.{u, v}) (T : L.Theory) : dpRank L T 0 = 0 := by
  rw [← ENat.natCast_zero, le_antisymm_iff]
  refine ⟨(dpRank_le_coe_iff L).mpr ?_, bot_le⟩
  rintro ⟨ds, φ, hw⟩
  obtain ⟨M, hStr, _, _, b, hη⟩ := hw 2
  let _ : L.Structure M := hStr
  obtain ⟨a₀, ha₀⟩ := hη (fun _ ↦ 0)
  obtain ⟨a₁, ha₁⟩ := hη (fun _ ↦ 1)
  have haeq : a₀ = a₁ := funext fun i ↦ Fin.elim0 i
  have h1 := (ha₁ 0 0).mp (haeq ▸ (ha₀ 0 0).mpr rfl)
  exact absurd (Fin.ext_iff.mp h1) (by decide)

/-! ### 2. Mutual Indiscernibility Extraction & Single-Formula `ict` Characterization -/

/-- **Mutual Order-Indiscernibility** for an `n`-row array `I : ∀ i : Fin n, ℕ → Fin (ds i) → M`
over a parameter set `A : Set M`. -/
@[expose] def IsMutuallyIndiscernibleSeq (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (A : Set M) {n : ℕ} {ds : Fin n → ℕ} (I : ∀ i : Fin n, ℕ → Fin (ds i) → M) : Prop :=
  ∀ (k : Fin n → ℕ) (f g : ∀ i : Fin n, Fin (k i) → ℕ),
    (∀ i, StrictMono (f i)) → (∀ i, StrictMono (g i)) →
    ∀ ψ : L[[A]].Formula (Σ i : Fin n, Fin (k i) × Fin (ds i)),
      ψ.Realize (fun p ↦ I p.1 (f p.1 p.2.1) p.2.2) ↔
        ψ.Realize (fun p ↦ I p.1 (g p.1 p.2.1) p.2.2)

private lemma isMutuallyIndiscernibleSeq_of_empty_constants {L : Language.{u, v}}
    {M : Type w} [L.Structure M] {n : ℕ} {ds : Fin n → ℕ}
    {I : ∀ i : Fin n, ℕ → Fin (ds i) → M}
    (h : ∀ (k : Fin n → ℕ) (f g : ∀ i : Fin n, Fin (k i) → ℕ),
      (∀ i, StrictMono (f i)) → (∀ i, StrictMono (g i)) →
      ∀ ψ : L.Formula (Σ i : Fin n, Fin (k i) × Fin (ds i)),
        ψ.Realize (fun p ↦ I p.1 (f p.1 p.2.1) p.2.2) ↔
          ψ.Realize (fun p ↦ I p.1 (g p.1 p.2.1) p.2.2)) :
    IsMutuallyIndiscernibleSeq L (∅ : Set M) I := by
  intro k f g hf hg ψ
  have hterm : ∀ {m : ℕ} (t : L[[(∅ : Set M)]].Term
      ((Σ i : Fin n, Fin (k i) × Fin (ds i)) ⊕ Fin m)),
      ∃ t₀ : L.Term ((Σ i : Fin n, Fin (k i) × Fin (ds i)) ⊕ Fin m),
        ∀ (v : (Σ i : Fin n, Fin (k i) × Fin (ds i)) → M) (xs : Fin m → M),
          t.realize (Sum.elim v xs) = t₀.realize (Sum.elim v xs) := by
    intro m t
    induction t with
    | var x => exact ⟨Term.var x, fun _ _ ↦ rfl⟩
    | @func l fn ts ih =>
      rcases fn with fn₀ | c
      · choose ts₀ hts₀ using ih
        exact ⟨Term.func fn₀ ts₀,
          fun v xs ↦ congrArg (Structure.funMap fn₀) (funext fun i ↦ hts₀ i v xs)⟩
      · cases l with
        | zero => exact (Set.notMem_empty c.1 c.2).elim
        | succ _ => exact c.elim
  have hbf : ∀ {m : ℕ} (χ : L[[(∅ : Set M)]].BoundedFormula
      (Σ i : Fin n, Fin (k i) × Fin (ds i)) m),
      ∃ χ₀ : L.BoundedFormula (Σ i : Fin n, Fin (k i) × Fin (ds i)) m,
        ∀ (v : (Σ i : Fin n, Fin (k i) × Fin (ds i)) → M) (xs : Fin m → M),
          χ.Realize v xs ↔ χ₀.Realize v xs := by
    intro m χ
    induction χ with
    | falsum => exact ⟨⊥, fun _ _ ↦ Iff.rfl⟩
    | equal t₁ t₂ =>
      obtain ⟨t₁₀, ht₁⟩ := hterm t₁; obtain ⟨t₂₀, ht₂⟩ := hterm t₂
      exact ⟨t₁₀.bdEqual t₂₀, fun v xs ↦ by simp [BoundedFormula.Realize, ht₁, ht₂]⟩
    | rel R ts =>
      rcases R with R₀ | r
      · choose ts₀ hts₀ using fun i ↦ hterm (ts i)
        exact ⟨Relations.boundedFormula R₀ ts₀,
          fun v xs ↦ iff_of_eq (congrArg (Structure.RelMap R₀) (funext fun i ↦ hts₀ i v xs))⟩
      · exact r.elim
    | imp _ _ ih₁ ih₂ =>
      obtain ⟨χ₁, h₁⟩ := ih₁; obtain ⟨χ₂, h₂⟩ := ih₂
      exact ⟨χ₁.imp χ₂, fun v xs ↦ by simp [BoundedFormula.realize_imp, h₁, h₂]⟩
    | all _ ih =>
      obtain ⟨χ₀, h₀⟩ := ih
      exact ⟨χ₀.all, fun v xs ↦ forall_congr' fun a ↦ h₀ v (Fin.snoc xs a)⟩
  obtain ⟨ψ₀, hψ₀⟩ := hbf ψ
  have hl := hψ₀ (fun p ↦ I p.1 (f p.1 p.2.1) p.2.2) default
  have hr := hψ₀ (fun p ↦ I p.1 (g p.1 p.2.1) p.2.2) default
  exact hl.trans ((h k f g hf hg ψ₀).trans hr.symm)

private lemma exists_single_row_ramsey {L : Language.{u, v}} {n : ℕ} {ds : Fin n → ℕ}
    (i₀ : Fin n) (k : Fin n → ℕ) (ψ : L.Formula (Σ i : Fin n, Fin (k i) × Fin (ds i)))
    (target : Fin n → ℕ) :
    ∃ R : ℕ, ∀ (M : Type w) [L.Structure M]
      (c₀ : Fin R → Fin (ds i₀) → M)
      (cRest : ∀ i : Fin n, i ≠ i₀ → Fin (target i) → Fin (ds i) → M),
      ∃ e : Fin (target i₀) → Fin R, StrictMono e ∧
        ∀ (f₀ g₀ : Fin (k i₀) → Fin (target i₀))
          (rest : ∀ i : Fin n, i ≠ i₀ → Fin (k i) → Fin (target i)),
          StrictMono f₀ → StrictMono g₀ →
          (ψ.Realize (fun p ↦ if h : p.1 = i₀ then
              c₀ (e (f₀ (Fin.cast (congrArg k h) p.2.1))) (Fin.cast (congrArg ds h) p.2.2)
            else cRest p.1 h (rest p.1 h p.2.1) p.2.2) ↔
           ψ.Realize (fun p ↦ if h : p.1 = i₀ then
              c₀ (e (g₀ (Fin.cast (congrArg k h) p.2.1))) (Fin.cast (congrArg ds h) p.2.2)
            else cRest p.1 h (rest p.1 h p.2.1) p.2.2)) := by
  classical
  let Rest := (i : {i : Fin n // i ≠ i₀}) → (Fin (k i.1) → Fin (target i.1))
  let κ := Rest → Bool
  obtain ⟨R, hR⟩ := Finset.exists_isHypergraphRamsey (k i₀) (fun _ : κ ↦ target i₀)
  refine ⟨R, fun M _ c₀ cRest ↦ ?_⟩
  let col : {s : Finset (Fin R) // s.card = k i₀} → κ := fun s rest ↦
    decide (ψ.Realize (fun p ↦ if h : p.1 = i₀ then
      c₀ (s.1.orderEmbOfFin s.2 (Fin.cast (congrArg k h) p.2.1))
        (Fin.cast (congrArg ds h) p.2.2)
    else cRest p.1 h (rest ⟨p.1, h⟩ p.2.1) p.2.2))
  obtain ⟨col0, H, hHcard, hHmono⟩ := Finset.isHypergraphRamsey_iff.mp hR col
  let e : Fin (target i₀) → Fin R := H.orderEmbOfFin hHcard
  refine ⟨e, (H.orderEmbOfFin hHcard).strictMono, fun f₀ g₀ rest hf₀ hg₀ ↦ ?_⟩
  have heval (h₀ : Fin (k i₀) → Fin (target i₀)) (hh₀ : StrictMono h₀) :
      (decide (ψ.Realize (fun p ↦ if h : p.1 = i₀ then
        c₀ (e (h₀ (Fin.cast (congrArg k h) p.2.1))) (Fin.cast (congrArg ds h) p.2.2)
      else cRest p.1 h (rest p.1 h p.2.1) p.2.2))) = col0 (fun i ↦ rest i.1 i.2) := by
    let sh : Finset (Fin R) := Finset.univ.image (e ∘ h₀)
    have hsh_card : sh.card = k i₀ := by
      rw [Finset.card_image_of_injective _ ((H.orderEmbOfFin hHcard).strictMono.comp hh₀).injective,
        Finset.card_fin]
    have hcol_h := congrFun (Finset.isUniformMono_iff.mp hHmono sh hsh_card fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩
      exact Finset.orderEmbOfFin_mem H hHcard (h₀ j)) (fun i ↦ rest i.1 i.2)
    have hpt (j : Fin (k i₀)) : sh.orderEmbOfFin hsh_card j = e (h₀ j) :=
      (congrArg (fun u : Fin (k i₀) ↪o Fin R ↦ u j) (Finset.orderEmbOfFin_unique' hsh_card
        (f := OrderEmbedding.ofStrictMono (e ∘ h₀)
          ((H.orderEmbOfFin hHcard).strictMono.comp hh₀))
        fun t ↦ Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)).symm
    have heq_fn : (fun p : Σ i : Fin n, Fin (k i) × Fin (ds i) ↦
        if h : p.1 = i₀ then
          c₀ (sh.orderEmbOfFin hsh_card (Fin.cast (congrArg k h) p.2.1))
            (Fin.cast (congrArg ds h) p.2.2)
        else cRest p.1 h (rest p.1 h p.2.1) p.2.2) =
        (fun p : Σ i : Fin n, Fin (k i) × Fin (ds i) ↦
        if h : p.1 = i₀ then
          c₀ (e (h₀ (Fin.cast (congrArg k h) p.2.1))) (Fin.cast (congrArg ds h) p.2.2)
        else cRest p.1 h (rest p.1 h p.2.1) p.2.2) := funext fun p ↦ by
      by_cases h : p.1 = i₀
      · simp only [h, ↓reduceDIte, hpt]
      · simp only [h, ↓reduceDIte]
    simpa [col, heq_fn] using hcol_h
  exact decide_eq_decide.mp ((heval f₀ hf₀).trans (heval g₀ hg₀).symm)

private lemma exists_mutually_ramsey_one_formula {L : Language.{u, v}} {n : ℕ} {ds : Fin n → ℕ}
    (k : Fin n → ℕ) (ψ : L.Formula (Σ i : Fin n, Fin (k i) × Fin (ds i))) :
    ∀ (s : ℕ), s ≤ n → ∀ (target : Fin n → ℕ),
      ∃ R : Fin n → ℕ, (∀ i : Fin n, i.val ≥ s → R i = target i) ∧
        ∀ (M : Type w) [L.Structure M] (c : ∀ i : Fin n, Fin (R i) → Fin (ds i) → M),
          ∃ e : ∀ i : Fin n, Fin (target i) → Fin (R i), (∀ i, StrictMono (e i)) ∧
            ∀ (f g : ∀ i : Fin n, Fin (k i) → Fin (target i)),
              (∀ i, StrictMono (f i)) → (∀ i, StrictMono (g i)) →
              (∀ i : Fin n, i.val ≥ s → f i = g i) →
              (ψ.Realize (fun p ↦ c p.1 (e p.1 (f p.1 p.2.1)) p.2.2) ↔
               ψ.Realize (fun p ↦ c p.1 (e p.1 (g p.1 p.2.1)) p.2.2)) := by
  classical
  intro s
  induction s with
  | zero =>
    intro _ target
    refine ⟨target, fun _ _ ↦ rfl, fun M _ c ↦ ⟨fun _ ↦ id, fun _ ↦ strictMono_id, ?_⟩⟩
    intro f g _ _ hfg
    have : f = g := funext fun i ↦ hfg i (Nat.zero_le i.val)
    subst this; rfl
  | succ s ih =>
    intro hs target
    let i₀ : Fin n := ⟨s, hs⟩
    obtain ⟨R₀, hR₀⟩ := exists_single_row_ramsey i₀ k ψ target
    let target' : Fin n → ℕ := fun i ↦ if i = i₀ then R₀ else target i
    have htar_eq : target' i₀ = R₀ := by simp [target']
    have htar_ne {i : Fin n} (h : i ≠ i₀) : target' i = target i := by simp [target', h]
    obtain ⟨Rprev, hRprev_ge, hRprev⟩ := ih (Nat.le_of_lt hs) target'
    refine ⟨Rprev, fun i hi ↦ ?_, fun M _ c ↦ ?_⟩
    · have hi' : i.val ≥ s := Nat.le_of_succ_le hi
      have hne : i ≠ i₀ := fun heq ↦ by
        have := congrArg Fin.val heq; dsimp [i₀] at this; omega
      rw [hRprev_ge i hi', htar_ne hne]
    · obtain ⟨ep, hep_mono, hep_hom⟩ := hRprev M c
      let c₀ : Fin R₀ → Fin (ds i₀) → M := fun j ↦ c i₀ (ep i₀ (Fin.cast htar_eq.symm j))
      let cRest : ∀ i : Fin n, i ≠ i₀ → Fin (target i) → Fin (ds i) → M :=
        fun i h j ↦ c i (ep i (Fin.cast (htar_ne h).symm j))
      obtain ⟨e₀, he₀_mono, he₀_hom⟩ := hR₀ M c₀ cRest
      let e : ∀ i : Fin n, Fin (target i) → Fin (Rprev i) := fun i ↦
        if h : i = i₀ then
          fun j ↦ ep i (Fin.cast (by rw [h, htar_eq]) (e₀ (Fin.cast (congrArg target h) j)))
        else fun j ↦ ep i (Fin.cast (htar_ne h).symm j)
      have he_mono (i : Fin n) : StrictMono (e i) := by
        by_cases h : i = i₀
        · subst h; intro a b hab; simp only [e, ↓reduceDIte]
          exact hep_mono i₀ (Fin.lt_def.mpr (he₀_mono hab))
        · intro a b hab; simp only [e, h, ↓reduceDIte]
          exact hep_mono i (Fin.lt_def.mpr hab)
      refine ⟨e, he_mono, fun f g hf hg hfg ↦ ?_⟩
      let f' : ∀ i : Fin n, Fin (k i) → Fin (target' i) := fun i x ↦
        if h : i = i₀ then
          Fin.cast (by rw [h, htar_eq]) (e₀ (Fin.cast (congrArg target h) (f i x)))
        else Fin.cast (htar_ne h).symm (f i x)
      let g' : ∀ i : Fin n, Fin (k i) → Fin (target' i) := fun i x ↦
        if h : i = i₀ then
          Fin.cast (by rw [h, htar_eq]) (e₀ (Fin.cast (congrArg target h) (g i x)))
        else Fin.cast (htar_ne h).symm (g i x)
      let fmid : ∀ i : Fin n, Fin (k i) → Fin (target' i) := fun i x ↦
        if i = i₀ then f' i x else g' i x
      have hf'_mono (i : Fin n) : StrictMono (f' i) := by
        by_cases h : i = i₀
        · subst h; intro a b hab; simp only [f', ↓reduceDIte]
          exact Fin.lt_def.mpr (he₀_mono (hf i₀ hab))
        · intro a b hab; simp only [f', h, ↓reduceDIte]
          exact Fin.lt_def.mpr (hf i hab)
      have hg'_mono (i : Fin n) : StrictMono (g' i) := by
        by_cases h : i = i₀
        · subst h; intro a b hab; simp only [g', ↓reduceDIte]
          exact Fin.lt_def.mpr (he₀_mono (hg i₀ hab))
        · intro a b hab; simp only [g', h, ↓reduceDIte]
          exact Fin.lt_def.mpr (hg i hab)
      have hfmid_mono (i : Fin n) : StrictMono (fmid i) := by
        by_cases h : i = i₀ <;> simp [fmid, h, hf'_mono, hg'_mono]
      have h1 : ψ.Realize (fun p ↦ c p.1 (e p.1 (f p.1 p.2.1)) p.2.2) ↔
          ψ.Realize (fun p ↦ c p.1 (ep p.1 (f' p.1 p.2.1)) p.2.2) := by
        refine iff_of_eq (congrArg ψ.Realize (funext fun p ↦ ?_))
        by_cases h : p.1 = i₀ <;> simp [e, f', h]
      have h2 : ψ.Realize (fun p ↦ c p.1 (ep p.1 (f' p.1 p.2.1)) p.2.2) ↔
          ψ.Realize (fun p ↦ c p.1 (ep p.1 (fmid p.1 p.2.1)) p.2.2) := by
        refine hep_hom f' fmid hf'_mono hfmid_mono fun i hi ↦ ?_
        by_cases h : i = i₀
        · simp [fmid, h]
        · have hi_ge : i.val ≥ s + 1 := by
            have hne : i.val ≠ s := fun hv ↦ h (Fin.ext hv); omega
          simp [fmid, f', g', h, hfg i hi_ge]
      have h3 : ψ.Realize (fun p ↦ c p.1 (ep p.1 (fmid p.1 p.2.1)) p.2.2) ↔
          ψ.Realize (fun p ↦ c p.1 (ep p.1 (g' p.1 p.2.1)) p.2.2) := by
        have hrow := he₀_hom (f i₀) (g i₀) (fun i _ x ↦ g i x) (hf i₀) (hg i₀)
        have hl : (fun p : Σ i : Fin n, Fin (k i) × Fin (ds i) ↦
            if h : p.1 = i₀ then
              c₀ (e₀ (f i₀ (Fin.cast (congrArg k h) p.2.1))) (Fin.cast (congrArg ds h) p.2.2)
            else cRest p.1 h (g p.1 p.2.1) p.2.2) =
            (fun p ↦ c p.1 (ep p.1 (fmid p.1 p.2.1)) p.2.2) := funext fun p ↦ by
          by_cases h : p.1 = i₀
          · rcases p with ⟨i, x, y⟩; dsimp only at h ⊢; subst h
            simp [c₀, fmid, f']
          · simp [cRest, fmid, g', h]
        have hr : (fun p : Σ i : Fin n, Fin (k i) × Fin (ds i) ↦
            if h : p.1 = i₀ then
              c₀ (e₀ (g i₀ (Fin.cast (congrArg k h) p.2.1))) (Fin.cast (congrArg ds h) p.2.2)
            else cRest p.1 h (g p.1 p.2.1) p.2.2) =
            (fun p ↦ c p.1 (ep p.1 (g' p.1 p.2.1)) p.2.2) := funext fun p ↦ by
          by_cases h : p.1 = i₀
          · rcases p with ⟨i, x, y⟩; dsimp only at h ⊢; subst h
            simp [c₀, g']
          · simp [cRest, g', h]
        rwa [hl, hr] at hrow
      have h4 : ψ.Realize (fun p ↦ c p.1 (ep p.1 (g' p.1 p.2.1)) p.2.2) ↔
          ψ.Realize (fun p ↦ c p.1 (e p.1 (g p.1 p.2.1)) p.2.2) := by
        refine iff_of_eq (congrArg ψ.Realize (funext fun p ↦ ?_))
        by_cases h : p.1 = i₀ <;> simp [e, g', h]
      exact h1.trans (h2.trans (h3.trans h4))

private lemma exists_mutually_ramsey_list {L : Language.{u, v}} {n : ℕ} {ds : Fin n → ℕ}
    (Ψ : List (Σ k : Fin n → ℕ, L.Formula (Σ i : Fin n, Fin (k i) × Fin (ds i)))) (m : ℕ) :
    ∃ R : Fin n → ℕ, ∀ (M : Type w) [L.Structure M]
      (c : ∀ i : Fin n, Fin (R i) → Fin (ds i) → M),
      ∃ e : ∀ i : Fin n, Fin m → Fin (R i), (∀ i, StrictMono (e i)) ∧
        ∀ p ∈ Ψ, ∀ f g : ∀ i : Fin n, Fin (p.1 i) → Fin m,
          (∀ i, StrictMono (f i)) → (∀ i, StrictMono (g i)) →
          (p.2.Realize (fun q ↦ c q.1 (e q.1 (f q.1 q.2.1)) q.2.2) ↔
           p.2.Realize (fun q ↦ c q.1 (e q.1 (g q.1 q.2.1)) q.2.2)) := by
  induction Ψ with
  | nil =>
    exact ⟨fun _ ↦ m, fun _ _ _ ↦ ⟨fun _ ↦ id, fun _ ↦ strictMono_id,
      fun _ hp ↦ (List.not_mem_nil hp).elim⟩⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, ψ⟩
    obtain ⟨target, htarget⟩ := ih
    obtain ⟨R, -, hR⟩ := exists_mutually_ramsey_one_formula k ψ n le_rfl target
    refine ⟨R, fun M _ c ↦ ?_⟩
    obtain ⟨e₁, he₁_mono, he₁_hom⟩ := hR M c
    obtain ⟨e₂, he₂_mono, he₂_hom⟩ := htarget M fun i j y ↦ c i (e₁ i j) y
    refine ⟨fun i ↦ e₁ i ∘ e₂ i, fun i ↦ (he₁_mono i).comp (he₂_mono i),
      fun p hp f g hf hg ↦ ?_⟩
    rcases List.mem_cons.mp hp with rfl | hptl
    · exact he₁_hom (fun i ↦ e₂ i ∘ f i) (fun i ↦ e₂ i ∘ g i)
        (fun i ↦ (he₂_mono i).comp (hf i)) (fun i ↦ (he₂_mono i).comp (hg i))
        fun i hi ↦ absurd hi (Nat.not_le_of_lt i.isLt)
    · exact he₂_hom p hptl f g hf hg

private lemma realize_subst_con_gen {L : Language.{u, v}} {γ C : Type*} {K : Type*}
    {sK : L.Structure K} [sC : L[[C]].Structure K]
    [@LHom.IsExpansionOn _ _ (L.lhomWithConstants C) K sK sC]
    (ψ : L.Formula γ) (f : γ → C) :
    K ⊨ ((L.lhomWithConstants C).onFormula ψ).subst (fun z ↦ (L.con (f z)).term) ↔
      @Formula.Realize L K sK γ ψ (fun z ↦ (L.con (f z) : K)) := by
  let _ : L.Structure K := sK
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst, LHom.onFormula,
    LHom.realize_onBoundedFormula]
  exact iff_of_eq (congrArg (fun v ↦ BoundedFormula.Realize ψ v default) (funext fun _ ↦ by simp))

/-- **Mutual Indiscernible Extraction**: every `HasTheoryICTPattern L T m n` yields a single
model `N ⊨ T` carrying `n` mutually order-indiscernible `ℕ`-sequences realizing an infinite-width
`ict`-pattern. -/
theorem exists_mutuallyIndiscernible_ictPattern_of_hasTheoryICTPattern
    (L : Language.{u, v}) {T : L.Theory} {m n : ℕ} (h : HasTheoryICTPattern L T m n) :
    ∃ (N : Type (max u v)) (_ : L.Structure N) (_ : Nonempty N) (_ : N ⊨ T)
      (ds : Fin n → ℕ) (φ : ∀ i : Fin n, L.Formula (Fin m ⊕ Fin (ds i)))
      (I : ∀ i : Fin n, ℕ → Fin (ds i) → N),
      IsMutuallyIndiscernibleSeq L (∅ : Set N) I ∧
        ∀ η : Fin n → ℕ, ∃ a : Fin m → N, ∀ (i : Fin n) (k : ℕ),
          (φ i).Realize (Sum.elim a (I i k)) ↔ k = η i := by
  classical
  obtain ⟨ds, φ, hw⟩ := h
  let Const := (Σ i : Fin n, ℕ × Fin (ds i)) ⊕ ((Fin n → ℕ) × Fin m)
  let ictAtom (η : Fin n → ℕ) (i : Fin n) (k : ℕ) : L[[Const]].Sentence :=
    ((L.lhomWithConstants Const).onFormula (φ i)).subst
      (fun z ↦ (L.con (Sum.elim (fun x : Fin m ↦ (Sum.inr (η, x) : Const))
        (fun y : Fin (ds i) ↦ (Sum.inl ⟨i, k, y⟩ : Const)) z)).term)
  let ictSent (p : (Fin n → ℕ) × Fin n × ℕ) : L[[Const]].Sentence :=
    if p.2.2 = p.1 p.2.1 then ictAtom p.1 p.2.1 p.2.2 else ∼(ictAtom p.1 p.2.1 p.2.2)
  let evalAt (k : Fin n → ℕ) (ψ : L.Formula (Σ i : Fin n, Fin (k i) × Fin (ds i)))
      (f : ∀ i : Fin n, Fin (k i) → ℕ) : L[[Const]].Sentence :=
    ((L.lhomWithConstants Const).onFormula ψ).subst
      (fun q ↦ (L.con (Sum.inl ⟨q.1, f q.1 q.2.1, q.2.2⟩ : Const)).term)
  let IndIdx := Σ (k : Fin n → ℕ), L.Formula (Σ i : Fin n, Fin (k i) × Fin (ds i)) ×
    (∀ i : Fin n, {f : Fin (k i) → ℕ // StrictMono f}) ×
    (∀ i : Fin n, {g : Fin (k i) → ℕ // StrictMono g})
  let indiscSent (p : IndIdx) : L[[Const]].Sentence :=
    (evalAt p.1 p.2.1 (fun i ↦ (p.2.2.1 i).1)) ⇔ (evalAt p.1 p.2.1 (fun i ↦ (p.2.2.2 i).1))
  let T_ict : L[[Const]].Theory :=
    (L.lhomWithConstants Const).onTheory T ∪ Set.range ictSent ∪ Set.range indiscSent
  have hreal_ict : ∀ {K : Type (max u v)} [L.Structure K] [L[[Const]].Structure K]
      [(L.lhomWithConstants Const).IsExpansionOn K] (η : Fin n → ℕ) (i : Fin n) (k : ℕ),
      K ⊨ ictSent (η, i, k) ↔
        ((φ i).Realize (Sum.elim (fun x ↦ (L.con (Sum.inr (η, x) : Const) : K))
          (fun y ↦ (L.con (Sum.inl ⟨i, k, y⟩ : Const) : K))) ↔ k = η i) := by
    intro K _ _ _ η i k
    have hatom : K ⊨ ictAtom η i k ↔
        (φ i).Realize (Sum.elim (fun x ↦ (L.con (Sum.inr (η, x) : Const) : K))
          (fun y ↦ (L.con (Sum.inl ⟨i, k, y⟩ : Const) : K))) :=
      (realize_subst_con_gen (φ i) _).trans
        (iff_of_eq (congrArg (φ i).Realize (funext fun z ↦ by cases z <;> rfl)))
    dsimp only [ictSent]; split_ifs with hk
    · exact hatom.trans ⟨fun h ↦ ⟨fun _ ↦ hk, fun _ ↦ h⟩, fun h ↦ h.mpr hk⟩
    · rw [Sentence.Realize, Formula.realize_not]
      exact (not_congr hatom).trans ⟨fun h ↦ ⟨fun hp ↦ absurd hp h, fun heq ↦ absurd heq hk⟩,
        fun h hp ↦ hk (h.mp hp)⟩
  have hsat : T_ict.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro Δ hΔ
    let pickIct (σ : L[[Const]].Sentence) : Option ((Fin n → ℕ) × Fin n × ℕ) :=
      if h : σ ∈ Set.range ictSent then some (Classical.choose h) else none
    let pickInd (σ : L[[Const]].Sentence) : Option IndIdx :=
      if h : σ ∈ Set.range indiscSent then some (Classical.choose h) else none
    let ictList := Δ.toList.filterMap pickIct
    let indList := Δ.toList.filterMap pickInd
    let maxIct (p : (Fin n → ℕ) × Fin n × ℕ) : ℕ := max p.2.2 (Finset.univ.sup p.1)
    let maxInd (p : IndIdx) : ℕ :=
      Finset.univ.sup fun i : Fin n ↦
        max (Finset.univ.sup (p.2.2.1 i).1) (Finset.univ.sup (p.2.2.2 i).1)
    let w : ℕ := max ((ictList.map maxIct).foldr max 0) ((indList.map maxInd).foldr max 0) + 1
    let Ψ : List (Σ k : Fin n → ℕ, L.Formula (Σ i : Fin n, Fin (k i) × Fin (ds i))) :=
      indList.map fun p ↦ ⟨p.1, p.2.1⟩
    obtain ⟨R, hR⟩ := exists_mutually_ramsey_list Ψ w
    let Rsup : ℕ := Finset.univ.sup R + 1
    obtain ⟨M, hStr, hNe, hMod, b, hη⟩ := hw Rsup
    let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
    let c : ∀ i : Fin n, Fin (R i) → Fin (ds i) → M := fun i j ↦
      b i ⟨j.val, j.isLt.trans_le ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))⟩
    obtain ⟨e, he_mono, he_hom⟩ := hR M c
    let bDef (i : Fin n) (k : ℕ) (y : Fin (ds i)) : M :=
      if hk : k < w then c i (e i ⟨k, hk⟩) y else Classical.arbitrary M
    let aDef (η : Fin n → ℕ) (x : Fin m) : M :=
      let ηw : Fin n → Fin Rsup := fun i ↦
        if hi : η i < w then
          ⟨(e i ⟨η i, hi⟩).val, (e i ⟨η i, hi⟩).isLt.trans_le
            ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))⟩
        else ⟨0, Nat.succ_pos _⟩
      Classical.choose (hη ηw) x
    have haDef_spec (η : Fin n → ℕ) (hη_lt : ∀ i, η i < w) (i : Fin n) {k : ℕ} (hk : k < w) :
        (φ i).Realize (Sum.elim (aDef η) (bDef i k)) ↔ k = η i := by
      let ηw : Fin n → Fin Rsup := fun r ↦
        ⟨(e r ⟨η r, hη_lt r⟩).val, (e r ⟨η r, hη_lt r⟩).isLt.trans_le
          ((Finset.le_sup (Finset.mem_univ r)).trans (Nat.le_succ _))⟩
      have hspec := Classical.choose_spec (hη ηw) i
        ⟨(e i ⟨k, hk⟩).val, (e i ⟨k, hk⟩).isLt.trans_le
          ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))⟩
      have ha_eq : aDef η = Classical.choose (hη ηw) := funext fun x ↦
        congrArg (fun u ↦ Classical.choose (hη u) x) (funext fun r ↦ by simp [ηw, hη_lt r])
      have hb_eq : bDef i k = b i ⟨(e i ⟨k, hk⟩).val, (e i ⟨k, hk⟩).isLt.trans_le
          ((Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _))⟩ :=
        funext fun y ↦ by simp [bDef, hk, c]
      rw [ha_eq, hb_eq, hspec]
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have hval : (e i ⟨k, hk⟩).val = (e i ⟨η i, hη_lt i⟩).val := by
          simpa [ηw] using congrArg Fin.val heq
        exact congrArg Fin.val ((he_mono i).injective (Fin.ext hval))
      · subst heq; simp [ηw]
    let constVal : Const → M := Sum.elim (fun ⟨i, k, y⟩ ↦ bDef i k y) (fun ⟨η, x⟩ ↦ aDef η x)
    let _ : (constantsOn Const).Structure M := constantsOn.structure constVal
    have hfold : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := fun l ↦ by
      induction l with
      | nil => intro _ hx; exact (List.not_mem_nil hx).elim
      | cons _ _ ih =>
        intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact (ih x hx').trans (le_max_right _ _)
    have _ : M ⊨ (Δ : L[[Const]].Theory) := by
      rw [Theory.model_iff]; intro σ hσ
      rcases hΔ (Finset.mem_coe.mpr hσ) with (hTσ | hIctσ) | hIndσ
      · exact ((LHom.onTheory_model _ T).mpr hMod).realize_of_mem _ hTσ
      · let p := Classical.choose hIctσ
        have hp_mem : p ∈ ictList := List.mem_filterMap.mpr
          ⟨σ, Finset.mem_toList.mpr hσ, by simp only [pickIct, hIctσ, ↓reduceDIte]; rfl⟩
        have hp_max : maxIct p < w := ((hfold _ _ (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)).trans
          (le_max_left _ _)).trans_lt (Nat.lt_succ_self _)
        have hk_lt : p.2.2 < w := (le_max_left _ _).trans_lt hp_max
        have hη_lt : ∀ i, p.1 i < w := fun i ↦
          ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)).trans_lt hp_max
        rw [← Classical.choose_spec hIctσ, hreal_ict p.1 p.2.1 p.2.2]
        exact haDef_spec p.1 hη_lt p.2.1 hk_lt
      · let p := Classical.choose hIndσ
        have hp_mem : p ∈ indList := List.mem_filterMap.mpr
          ⟨σ, Finset.mem_toList.mpr hσ, by simp only [pickInd, hIndσ, ↓reduceDIte]; rfl⟩
        have hp_max : maxInd p < w := ((hfold _ _ (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)).trans
          (le_max_right _ _)).trans_lt (Nat.lt_succ_self _)
        have hf_lt (i : Fin n) (x : Fin (p.1 i)) : (p.2.2.1 i).1 x < w :=
          (((Finset.le_sup (Finset.mem_univ x)).trans (le_max_left _ _)).trans
            (Finset.le_sup (Finset.mem_univ i))).trans_lt hp_max
        have hg_lt (i : Fin n) (x : Fin (p.1 i)) : (p.2.2.2 i).1 x < w :=
          (((Finset.le_sup (Finset.mem_univ x)).trans (le_max_right _ _)).trans
            (Finset.le_sup (Finset.mem_univ i))).trans_lt hp_max
        let f' : ∀ i : Fin n, Fin (p.1 i) → Fin w := fun i x ↦ ⟨(p.2.2.1 i).1 x, hf_lt i x⟩
        let g' : ∀ i : Fin n, Fin (p.1 i) → Fin w := fun i x ↦ ⟨(p.2.2.2 i).1 x, hg_lt i x⟩
        have hhom := he_hom ⟨p.1, p.2.1⟩ (List.mem_map.mpr ⟨p, hp_mem, rfl⟩) f' g'
          (fun i _ _ h ↦ (p.2.2.1 i).2 h) (fun i _ _ h ↦ (p.2.2.2 i).2 h)
        rw [← Classical.choose_spec hIndσ]
        simp only [indiscSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff]
        change (M ⊨ evalAt p.1 p.2.1 (fun i ↦ (p.2.2.1 i).1)) ↔
          (M ⊨ evalAt p.1 p.2.1 (fun i ↦ (p.2.2.2 i).1))
        rw [realize_subst_con_gen, realize_subst_con_gen]
        have hfeq : (fun q : Σ i : Fin n, Fin (p.1 i) × Fin (ds i) ↦
            (L.con (Sum.inl ⟨q.1, (p.2.2.1 q.1).1 q.2.1, q.2.2⟩ : Const) : M)) =
            (fun q ↦ c q.1 (e q.1 (f' q.1 q.2.1)) q.2.2) := funext fun q ↦ by
          change bDef q.1 ((p.2.2.1 q.1).1 q.2.1) q.2.2 = c q.1 (e q.1 (f' q.1 q.2.1)) q.2.2
          simp [bDef, hf_lt q.1 q.2.1, f']
        have hgeq : (fun q : Σ i : Fin n, Fin (p.1 i) × Fin (ds i) ↦
            (L.con (Sum.inl ⟨q.1, (p.2.2.2 q.1).1 q.2.1, q.2.2⟩ : Const) : M)) =
            (fun q ↦ c q.1 (e q.1 (g' q.1 q.2.1)) q.2.2) := funext fun q ↦ by
          change bDef q.1 ((p.2.2.2 q.1).1 q.2.1) q.2.2 = c q.1 (e q.1 (g' q.1 q.2.1)) q.2.2
          simp [bDef, hg_lt q.1 q.2.1, g']
        rwa [hfeq, hgeq]
    exact Theory.Model.isSatisfiable (T := (Δ : L[[Const]].Theory)) M
  obtain ⟨N⟩ := hsat
  let _ : L.Structure N := (L.lhomWithConstants Const).reduct N
  have hTN : (N : Type (max u v)) ⊨ T := (LHom.onTheory_model _ T).mp
    (N.is_model.mono (Set.subset_union_left.trans Set.subset_union_left))
  have _ : (N : Type (max u v)) ⊨ Set.range ictSent :=
    N.is_model.mono (Set.subset_union_right.trans Set.subset_union_left)
  have _ : (N : Type (max u v)) ⊨ Set.range indiscSent := N.is_model.mono Set.subset_union_right
  let I : ∀ i : Fin n, ℕ → Fin (ds i) → N := fun i k y ↦ (L.con (Sum.inl ⟨i, k, y⟩ : Const) : N)
  refine ⟨N, inferInstance, inferInstance, hTN, ds, φ, I,
    isMutuallyIndiscernibleSeq_of_empty_constants fun k f g hf hg ψ ↦ ?_, fun η ↦ ?_⟩
  · have hmem := Theory.realize_sentence_of_mem (M := N) (Set.range indiscSent)
      ⟨⟨k, ψ, fun i ↦ ⟨f i, hf i⟩, fun i ↦ ⟨g i, hg i⟩⟩, rfl⟩
    simp only [indiscSent, Sentence.Realize, Formula.Realize, BoundedFormula.realize_iff] at hmem
    change (N ⊨ evalAt k ψ f) ↔ (N ⊨ evalAt k ψ g) at hmem
    exact (realize_subst_con_gen ψ _).symm.trans (hmem.trans (realize_subst_con_gen ψ _))
  · refine ⟨fun x ↦ (L.con (Sum.inr (η, x) : Const) : N), fun i k ↦ ?_⟩
    exact (hreal_ict η i k).mp
      (Theory.realize_sentence_of_mem (M := N) (Set.range ictSent) ⟨(η, i, k), rfl⟩)

/-- **Single-Formula `ict`-Pattern Characterization of NIP**: `φ(x; y)` is NIP in `T` iff there
is a finite depth `n` beyond which no model of `T` has a width-`2` `ict`-pattern using `φ` at
every row. -/
theorem isNIPFormula_iff_bounded_singleFormulaICTPattern (L : Language.{u, v}) (T : L.Theory)
    {m d : ℕ} (φ : L.Formula (Fin m ⊕ Fin d)) :
    IsNIPFormula T φ ↔
      ∃ n : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
        (b : Fin n → Fin 2 → Fin d → M),
        ¬ (∀ η : Fin n → Fin 2, ∃ a : Fin m → M, ∀ (i : Fin n) (j : Fin 2),
          φ.Realize (Sum.elim a (b i j)) ↔ j = η i) := by
  classical
  refine ⟨fun hnip ↦ ?_, fun ⟨n, hn⟩ hip ↦ ?_⟩
  · have hdual : ¬ Theory.HasIP T (φ.relabel Sum.swap) :=
      Theory.isNIPFormula_opp_iff.mpr hnip
    rw [Theory.hasIP_iff, not_forall] at hdual
    obtain ⟨n, hn⟩ := hdual
    refine ⟨n + 1, fun M _ _ _ b hict ↦ ?_⟩
    have hshat : HasShatteredFinsetOfCard M (φ.relabel Sum.swap) (n + 1) := by
      let p (i : Fin (n + 1)) : Fin d → M := b i 0
      have hp_inj : Function.Injective p := by
        intro i₁ i₂ heq
        by_contra hne
        let η : Fin (n + 1) → Fin 2 := fun i ↦ if i = i₁ then 0 else 1
        obtain ⟨a, ha⟩ := hict η
        have htrue : φ.Realize (Sum.elim a (p i₁)) := (ha i₁ 0).mpr (by simp [η])
        have hfalse : ¬ φ.Realize (Sum.elim a (p i₂)) := by
          rw [ha i₂ 0]; simp [η, Ne.symm hne]
        exact hfalse (heq ▸ htrue)
      refine ⟨Finset.univ.image p, by rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin],
        formulaShatters_iff.mpr fun U _ ↦ ?_⟩
      let η : Fin (n + 1) → Fin 2 := fun i ↦ if p i ∈ U then 0 else 1
      obtain ⟨a, ha⟩ := hict η
      refine ⟨a, fun x hx ↦ ?_⟩
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      rw [Formula.realize_relabel, show Sum.elim (p i) a ∘ Sum.swap = Sum.elim a (p i) from
        funext fun z ↦ by cases z <;> rfl]
      rw [ha i 0]
      by_cases hmem : p i ∈ U <;> simp [η, hmem]
    exact hn ⟨M, inferInstance, inferInstance, inferInstance,
      Formula.HasShatteredSetOfCard.mono (Nat.le_succ n) hshat⟩
  · obtain ⟨M, hStr, hNe, hMod, B, hBcard, hBshat⟩ := by
      have hip_opp : HasIndependenceProperty T (φ.relabel Sum.swap) :=
        fun k ↦ by
          by_contra hno
          have : ¬ HasIndependenceProperty T (φ.relabel Sum.swap) := fun h ↦ hno (h k)
          exact (Theory.isNIPFormula_opp_iff.mp this) hip
      exact hip_opp (2 * n)
    let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
    let eB : Fin (2 * n) ≃ ↥B := (B.equivFinOfCardEq hBcard).symm
    let b : Fin n → Fin 2 → Fin d → M := fun i j ↦ (eB ⟨2 * i.val + j.val, by omega⟩).1
    refine hn M b fun η ↦ ?_
    let U : Finset (Fin d → M) := Finset.univ.image fun i : Fin n ↦ b i (η i)
    obtain ⟨a, ha⟩ := (formulaShatters_iff.mp hBshat) U fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact (eB ⟨2 * i.val + (η i).val, by omega⟩).2
    refine ⟨a, fun i j ↦ ?_⟩
    have hmem : b i j ∈ B := (eB ⟨2 * i.val + j.val, by omega⟩).2
    have h1 := ha (b i j) hmem
    rw [Formula.realize_relabel, show Sum.elim (b i j) a ∘ Sum.swap = Sum.elim a (b i j) from
      funext fun z ↦ by cases z <;> rfl] at h1
    rw [h1]
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i', hi'⟩ ↦ ?_, fun heq ↦ ⟨i, by rw [heq]⟩⟩
    have hval : (2 * i'.val + (η i').val) = 2 * i.val + j.val :=
      congrArg Fin.val (eB.injective (Subtype.ext hi'))
    have hi_eq : i' = i := Fin.ext (by omega)
    subst hi_eq
    exact Fin.ext (by omega)

/-- Any theory with finite `dpRank` in `m` object variables is NIP for all formulas of object
arity `m` (`dpRank L T m < ⊤ → IsNIPFormula T φ`). -/
theorem isNIPFormula_of_dpRank_lt_top (L : Language.{u, v}) {T : L.Theory} {m d : ℕ}
    (hrk : dpRank L T m < ⊤) (φ : L.Formula (Fin m ⊕ Fin d)) : IsNIPFormula T φ := by
  classical
  by_contra hnot
  have hip : HasIndependenceProperty T φ := not_not.mp hnot
  have hict : ∀ n : ℕ, HasTheoryICTPattern L T m n := fun n ↦ by
    refine ⟨fun _ ↦ d, fun _ ↦ φ, fun w ↦ ?_⟩
    obtain ⟨M, hStr, hNe, hMod, S, hScard, hSshat⟩ := hip (w ^ n)
    let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
    let e : (Fin n → Fin w) ≃ ↥S :=
      (Fintype.equivFinOfCardEq (by simp)).trans (S.equivFinOfCardEq hScard).symm
    have hU : ∀ (i : Fin n) (j : Fin w), ∃ bij : Fin d → M, ∀ a ∈ S,
        φ.Realize (Sum.elim a bij) ↔ a ∈ S.filter (fun x ↦ ∃ hx : x ∈ S, e.symm ⟨x, hx⟩ i = j) :=
      fun i j ↦ (formulaShatters_iff.mp hSshat) _ (Finset.filter_subset _ _)
    choose b hb using hU
    refine ⟨M, hStr, hNe, hMod, b, fun η ↦ ⟨(e η).1, fun i j ↦ ?_⟩⟩
    rw [hb i j (e η).1 (e η).2, Finset.mem_filter]
    have hs : e.symm ⟨(e η).1, (e η).2⟩ = η := e.symm_apply_apply η
    refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun h ↦ ⟨(e η).2, (e η).2, ?_⟩⟩
    · rw [hs] at h; exact h.symm
    · rw [hs]; exact h.symm
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp hrk.ne
  have hle : ((N + 1 : ℕ) : ℕ∞) ≤ dpRank L T m := coe_le_dpRank L (hict (N + 1))
  rw [← hN] at hle
  exact absurd (ENat.natCast_le_natCast.mp hle) (Nat.not_succ_le_self N)

/-! ### 3. Constant-Expansion Invariance, Rank-Zero Additivity, and DLO `dp`-Minimality -/

private lemma realize_ulift_term {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [sU : L.Structure (ULift.{u₁} M)]
    (hfun : ∀ {n} (f : L.Functions n) (x : Fin n → ULift.{u₁} M),
      @Structure.funMap L (ULift.{u₁} M) sU n f x = ⟨Structure.funMap f fun i ↦ (x i).down⟩)
    {γ : Type*} (t : L.Term γ) (v : γ → ULift.{u₁} M) :
    (t.realize v).down = t.realize (fun z ↦ (v z).down) := by
  induction t with
  | var _ => rfl
  | func f ts ih =>
    simp only [Term.realize_func, hfun]
    exact congrArg (Structure.funMap f) (funext ih)

private lemma realize_ulift_bf {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [sU : L.Structure (ULift.{u₁} M)]
    (hfun : ∀ {n} (f : L.Functions n) (x : Fin n → ULift.{u₁} M),
      @Structure.funMap L (ULift.{u₁} M) sU n f x = ⟨Structure.funMap f fun i ↦ (x i).down⟩)
    (hrel : ∀ {n} (R : L.Relations n) (x : Fin n → ULift.{u₁} M),
      @Structure.RelMap L (ULift.{u₁} M) sU n R x ↔ Structure.RelMap R fun i ↦ (x i).down) :
    ∀ {n : ℕ} {γ : Type*} (χ : L.BoundedFormula γ n) (v : γ → ULift.{u₁} M)
      (xs : Fin n → ULift.{u₁} M),
    χ.Realize v xs ↔ χ.Realize (fun z ↦ (v z).down) (fun i ↦ (xs i).down) := by
  intro n γ χ
  induction χ with
  | falsum => intro _ _; rfl
  | equal t₁ t₂ =>
    intro v xs
    have h1 := realize_ulift_term hfun t₁ (Sum.elim v xs)
    have h2 := realize_ulift_term hfun t₂ (Sum.elim v xs)
    have hcomp : (fun z ↦ (Sum.elim v xs z).down) =
        Sum.elim (fun z ↦ (v z).down) (fun i ↦ (xs i).down) :=
      funext fun z ↦ by cases z <;> rfl
    rw [hcomp] at h1 h2
    change (t₁.realize (Sum.elim v xs) = t₂.realize (Sum.elim v xs)) ↔ _
    exact ⟨fun h ↦ h1.symm.trans ((congrArg ULift.down h).trans h2),
      fun h ↦ ULift.ext (h1.trans (h.trans h2.symm))⟩
  | rel R ts =>
    intro v xs
    change (@Structure.RelMap L (ULift.{u₁} M) sU _ R fun i ↦ (ts i).realize (Sum.elim v xs)) ↔ _
    rw [hrel]
    refine iff_of_eq (congrArg (Structure.RelMap R) (funext fun i ↦ ?_))
    have hi := realize_ulift_term hfun (ts i) (Sum.elim v xs)
    have hcomp : (fun z ↦ (Sum.elim v xs z).down) =
        Sum.elim (fun z ↦ (v z).down) (fun i ↦ (xs i).down) :=
      funext fun z ↦ by cases z <;> rfl
    rwa [hcomp] at hi
  | imp _ _ ih₁ ih₂ =>
    intro v xs; simp only [BoundedFormula.realize_imp, ih₁ v xs, ih₂ v xs]
  | all _ ih =>
    intro v xs
    simp only [BoundedFormula.realize_all]
    refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
    · have hsnoc : (fun i ↦ (Fin.snoc (α := fun _ ↦ ULift.{u₁} M) xs ⟨a⟩ i).down) =
          Fin.snoc (fun i ↦ (xs i).down) a :=
        funext (Fin.lastCases (by simp) (fun j ↦ by simp))
      exact (hsnoc ▸ (ih v (Fin.snoc xs ⟨a⟩)).mp (h ⟨a⟩))
    · have hsnoc : (fun i ↦ (Fin.snoc (α := fun _ ↦ ULift.{u₁} M) xs a i).down) =
          Fin.snoc (fun i ↦ (xs i).down) a.down :=
        funext (Fin.lastCases (by simp) (fun j ↦ by simp))
      exact (ih v (Fin.snoc xs a)).mpr (hsnoc.symm ▸ h a.down)

/-- **Constant-Expansion Invariance of `dpRank`**: freely adjoining a type of constants `C`
to `L` (expanding `T` to `(L.lhomWithConstants C).onTheory T`) preserves `dpRank`. -/
theorem dpRank_withConstants_eq (L : Language.{u, v}) (T : L.Theory) (C : Type u₁) (m : ℕ) :
    dpRank (L[[C]]) ((L.lhomWithConstants C).onTheory T) m = dpRank L T m := by
  classical
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun n ⟨ds, φ, hw⟩ ↦ ?_
    let ψ : ∀ i : Fin n, L.Formula (C ⊕ (Fin m ⊕ Fin (ds i))) :=
      fun i ↦ BoundedFormula.constantsVarsEquiv (φ i)
    let CFin (i : Fin n) := {c : C // Sum.inl c ∈ (ψ i).freeVarFinset}
    have hFin : ∀ i : Fin n, Finite (CFin i) := fun i ↦ Finite.of_injective
      (fun c : CFin i ↦ (⟨Sum.inl c.1, c.2⟩ : ↥(ψ i).freeVarFinset))
      fun _ _ h ↦ Subtype.ext (Sum.inl.inj (congrArg Subtype.val h))
    let k (i : Fin n) : ℕ := @Fintype.card (CFin i) (Fintype.ofFinite (CFin i))
    let eC (i : Fin n) : Fin (k i) ≃ CFin i :=
      (@Fintype.equivFin (CFin i) (Fintype.ofFinite (CFin i))).symm
    let fMap (i : Fin n) : ↥(ψ i).freeVarFinset → Fin m ⊕ Fin (ds i + k i) := fun z ↦
      match z with
      | ⟨Sum.inl c, hc⟩ => Sum.inr (Fin.natAdd (ds i) ((eC i).symm ⟨c, hc⟩))
      | ⟨Sum.inr (Sum.inl x), _⟩ => Sum.inl x
      | ⟨Sum.inr (Sum.inr y), _⟩ => Sum.inr (Fin.castAdd (k i) y)
    let φ₀ (i : Fin n) : L.Formula (Fin m ⊕ Fin (ds i + k i)) := (ψ i).restrictFreeVar (fMap i)
    refine coe_le_dpRank L ⟨fun i ↦ ds i + k i, φ₀, fun w ↦ ?_⟩
    let Const := (Σ i : Fin n, Fin w × Fin (ds i + k i)) ⊕ ((Fin n → Fin w) × Fin m)
    let ictAtom (η : Fin n → Fin w) (i : Fin n) (j : Fin w) : L[[Const]].Sentence :=
      ((L.lhomWithConstants Const).onFormula (φ₀ i)).subst
        (fun z ↦ (L.con (Sum.elim (fun x : Fin m ↦ (Sum.inr (η, x) : Const))
          (fun y : Fin (ds i + k i) ↦ (Sum.inl ⟨i, j, y⟩ : Const)) z)).term)
    let ictSent (p : (Fin n → Fin w) × Fin n × Fin w) : L[[Const]].Sentence :=
      if p.2.2 = p.1 p.2.1 then ictAtom p.1 p.2.1 p.2.2 else ∼(ictAtom p.1 p.2.1 p.2.2)
    let T_fin : L[[Const]].Theory := (L.lhomWithConstants Const).onTheory T ∪ Set.range ictSent
    have hsat : T_fin.IsSatisfiable := by
      obtain ⟨M, hStr, hNe, hMod, b, hη⟩ := hw w
      let _ : L[[C]].Structure M := hStr
      let _ : L.Structure M := (L.lhomWithConstants C).reduct M
      have hMT : M ⊨ T := (LHom.onTheory_model _ T).mp hMod
      have hreal₀ : ∀ (i : Fin n) (a : Fin m → M) (bi : Fin (ds i) → M),
          (φ i).Realize (Sum.elim a bi) ↔
          (φ₀ i).Realize (Sum.elim a (Fin.addCases bi (fun r ↦ (L.con (eC i r).1 : M)))) := by
        intro i a bi
        rw [Formula.Realize, ← BoundedFormula.realize_constantsVarsEquiv]
        change BoundedFormula.Realize (ψ i) (Sum.elim (fun c ↦ (L.con c : M)) (Sum.elim a bi))
          default ↔ ((ψ i).restrictFreeVar (fMap i)).Realize _ default
        refine (BoundedFormula.realize_restrictFreeVar (φ := ψ i) _ fun z ↦ ?_).symm
        rcases z with ⟨c | (x | y), hz⟩
        · simp [fMap, Fin.addCases_right]
        · rfl
        · simp [fMap, Fin.addCases_left]
      let b' (i : Fin n) (j : Fin w) : Fin (ds i + k i) → M :=
        Fin.addCases (b i j) (fun r ↦ (L.con (eC i r).1 : M))
      let a' (η : Fin n → Fin w) : Fin m → M := Classical.choose (hη η)
      let constVal : Const → M := Sum.elim (fun ⟨i, j, y⟩ ↦ b' i j y) (fun ⟨η, x⟩ ↦ a' η x)
      let _ : (constantsOn Const).Structure M := constantsOn.structure constVal
      have hM_fin : M ⊨ T_fin := by
        rw [Theory.model_iff]; intro σ hσ
        rcases hσ with hTσ | ⟨⟨η, i, j⟩, rfl⟩
        · exact ((LHom.onTheory_model _ T).mpr hMT).realize_of_mem _ hTσ
        · have hatom : M ⊨ ictAtom η i j ↔ (φ₀ i).Realize (Sum.elim (a' η) (b' i j)) :=
            (realize_subst_con_gen (φ₀ i) _).trans
              (iff_of_eq (congrArg (φ₀ i).Realize (funext fun z ↦ by cases z <;> rfl)))
          have hspec : (φ₀ i).Realize (Sum.elim (a' η) (b' i j)) ↔ j = η i :=
            (hreal₀ i (a' η) (b i j)).symm.trans (Classical.choose_spec (hη η) i j)
          dsimp only [ictSent]; split_ifs with hj
          · exact (hatom.trans hspec).mpr hj
          · exact fun h ↦ hj ((hatom.trans hspec).mp h)
      rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
      intro Δ hΔ
      have _ : M ⊨ (Δ : L[[Const]].Theory) := hM_fin.mono hΔ
      exact Theory.Model.isSatisfiable (T := (Δ : L[[Const]].Theory)) M
    obtain ⟨K⟩ := hsat
    let _ : L.Structure K := (L.lhomWithConstants Const).reduct K
    have hKT : (K : Type (max u v)) ⊨ T :=
      (LHom.onTheory_model _ T).mp (K.is_model.mono Set.subset_union_left)
    have hKict : (K : Type (max u v)) ⊨ Set.range ictSent :=
      K.is_model.mono Set.subset_union_right
    refine ⟨K, inferInstance, inferInstance, hKT,
      fun i j y ↦ (L.con (Sum.inl ⟨i, j, y⟩ : Const) : K), fun η ↦
      ⟨fun x ↦ (L.con (Sum.inr (η, x) : Const) : K), fun i j ↦ ?_⟩⟩
    have hmem := Theory.realize_sentence_of_mem (M := K) (Set.range ictSent) ⟨(η, i, j), rfl⟩
    have hatom : K ⊨ ictAtom η i j ↔
        (φ₀ i).Realize (Sum.elim (fun x ↦ (L.con (Sum.inr (η, x) : Const) : K))
          (fun y ↦ (L.con (Sum.inl ⟨i, j, y⟩ : Const) : K))) :=
      (realize_subst_con_gen (φ₀ i) _).trans
        (iff_of_eq (congrArg (φ₀ i).Realize (funext fun z ↦ by cases z <;> rfl)))
    dsimp only [ictSent] at hmem; split_ifs at hmem with hj <;> simp_all
  · refine iSup₂_le fun n ⟨ds, φ, hw⟩ ↦ coe_le_dpRank (L[[C]])
      ⟨ds, fun i ↦ (L.lhomWithConstants C).onFormula (φ i), fun w ↦ ?_⟩
    obtain ⟨M, hStr, hNe, hMod, b, hη⟩ := hw w
    let _ : L.Structure M := hStr; have _ : Nonempty M := hNe
    let _ : L.Structure (ULift.{u₁} M) := {
      funMap := fun f x ↦ ⟨Structure.funMap f (fun i ↦ (x i).down)⟩
      RelMap := fun R x ↦ Structure.RelMap R (fun i ↦ (x i).down) }
    let _ : (constantsOn C).Structure (ULift.{u₁} M) :=
      constantsOn.structure fun _ ↦ ⟨Classical.arbitrary M⟩
    have hfun : ∀ {k} (f : L.Functions k) (x : Fin k → ULift.{u₁} M),
        Structure.funMap f x = ⟨Structure.funMap f fun i ↦ (x i).down⟩ := fun _ _ ↦ rfl
    have hrel : ∀ {k} (R : L.Relations k) (x : Fin k → ULift.{u₁} M),
        Structure.RelMap R x ↔ Structure.RelMap R fun i ↦ (x i).down := fun _ _ ↦ Iff.rfl
    have hUM : ULift.{u₁} M ⊨ T := by
      rw [Theory.model_iff]; intro σ hσ
      rw [Sentence.Realize, Formula.Realize, realize_ulift_bf (M := M) hfun hrel σ]
      have h0 : (fun z : Empty ↦ ((default : Empty → ULift.{u₁} M) z).down) = default :=
        Subsingleton.elim _ _
      have h1 : (fun i : Fin 0 ↦ ((default : Fin 0 → ULift.{u₁} M) i).down) = default :=
        Subsingleton.elim _ _
      rw [h0, h1]
      exact hMod.realize_of_mem σ hσ
    have hUMod : ULift.{u₁} M ⊨ (L.lhomWithConstants C).onTheory T :=
      (LHom.onTheory_model (L.lhomWithConstants C) T).mpr hUM
    refine ⟨ULift.{u₁} M, inferInstance, ⟨⟨Classical.arbitrary M⟩⟩, hUMod,
      fun i j y ↦ ⟨b i j y⟩, fun η ↦ ?_⟩
    obtain ⟨a, ha⟩ := hη η
    refine ⟨fun x ↦ ⟨a x⟩, fun i j ↦ ?_⟩
    change ((L.lhomWithConstants C).onBoundedFormula (φ i)).Realize _ default ↔ _
    rw [LHom.realize_onBoundedFormula, realize_ulift_bf (M := M) hfun hrel (φ i)]
    have h1 : (fun k : Fin 0 ↦ ((default : Fin 0 → ULift.{u₁} M) k).down) = default :=
      Subsingleton.elim _ _
    rw [h1]
    simpa [show (fun z ↦ (Sum.elim (fun x ↦ (⟨a x⟩ : ULift.{u₁} M))
      (fun y ↦ (⟨b i j y⟩ : ULift.{u₁} M)) z).down) = Sum.elim a (b i j) from
      funext fun z ↦ by cases z <;> rfl] using
        show BoundedFormula.Realize (φ i) (Sum.elim a (b i j)) default ↔ j = η i from ha i j

/-- If `dpRank L T m₁ = 0`, then `dpRank L T (m₁ + m₂) = dpRank L T m₂` (since `m₁ ≥ 1` forces
a uniform finite bound on all models of `T`, making `dpRank` zero in every arity). -/
theorem dpRank_add_eq_of_dpRank_zero (L : Language.{u, v}) (T : L.Theory) {m₁ m₂ : ℕ}
    (h0 : dpRank L T m₁ = 0) : dpRank L T (m₁ + m₂) = dpRank L T m₂ := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · simp
  · have h1 : dpRank L T 1 ≤ ((0 : ℕ) : ℕ∞) := (dpRank_mono_vars L T hm₁).trans h0.le
    rw [dpRank_le_coe_iff] at h1
    have hbound : ∃ W : ℕ, ∀ (M : Type (max u v)) [L.Structure M] [Nonempty M] [M ⊨ T]
        (f : Fin W → M), ¬ Function.Injective f := by
      by_contra hnot
      push Not at hnot
      refine h1 ⟨(fun _ ↦ 1 : Fin 1 → ℕ),
        fun _ ↦ (Term.var (Sum.inl (Sum.inl (0 : Fin 1)))).bdEqual
          (Term.var (Sum.inl (Sum.inr (0 : Fin 1)))),
        fun w ↦ ?_⟩
      obtain ⟨M, hStr, hNe, hMod, f, hf⟩ := hnot w
      refine ⟨M, hStr, hNe, hMod, fun _ j _ ↦ f j, fun η ↦ ⟨![f (η 0)], fun i j ↦ ?_⟩⟩
      have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi0]
      simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_fin_one]
      exact ⟨fun h ↦ (hf h).symm, fun h ↦ congrArg f h.symm⟩
    obtain ⟨W, hW⟩ := hbound
    have hzero : ∀ k : ℕ, dpRank L T k = 0 := fun k ↦ by
      rw [← ENat.natCast_zero, le_antisymm_iff]
      refine ⟨(dpRank_le_coe_iff L).mpr ?_, bot_le⟩
      rintro ⟨ds, φ, hw⟩
      obtain ⟨M, hStr, hNe, hMod, b, hη⟩ := hw (W ^ ds 0 + 1)
      let _ : L.Structure M := hStr; have _ : Nonempty M := hNe; have _ : M ⊨ T := hMod
      have hM_fin : Finite M := by
        by_contra hinf
        have : Infinite M := not_finite_iff_infinite.mp hinf
        exact hW M (fun i : Fin W ↦ Infinite.natEmbedding M i.val)
          (fun _ _ h ↦ Fin.ext ((Infinite.natEmbedding M).injective h))
      let _ := Fintype.ofFinite M
      have hcard_lt : Fintype.card M < W := by
        by_contra hge
        have ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin W) (β := M)
          (by simpa using not_lt.mp hge)
        exact hW M e e.injective
      have hb_not_inj : ¬ Function.Injective (b 0) := by
        intro hinj
        have hle := Fintype.card_le_of_injective (b 0) hinj
        simp only [Fintype.card_fin, Fintype.card_fun] at hle
        have hpow : Fintype.card M ^ ds 0 ≤ W ^ ds 0 := Nat.pow_le_pow_left hcard_lt.le _
        omega
      obtain ⟨j₁, j₂, hbeq, hjne⟩ := Function.not_injective_iff.mp hb_not_inj
      obtain ⟨a, ha⟩ := hη (fun _ ↦ j₁)
      have h1' := (ha 0 j₁).mpr rfl
      have h2' := (ha 0 j₂).mp (hbeq ▸ h1')
      exact hjne h2'.symm
    rw [hzero (m₁ + m₂), hzero m₂]

private theorem not_hasICTPattern_two_of_ordConnected {L : Language.{u, v}} {M : Type w}
    [LinearOrder M] [L.Structure M] {d₀ d₁ K : ℕ}
    (φ₀ : L.Formula (Fin 1 ⊕ Fin d₀)) (φ₁ : L.Formula (Fin 1 ⊕ Fin d₁))
    (hord₀ : ∀ b : Fin d₀ → M, ∃ I : Fin K → Set M,
      (∀ c, (I c).OrdConnected) ∧ {x : M | φ₀.Realize (Sum.elim ![x] b)} = ⋃ c, I c)
    (hord₁ : ∀ b : Fin d₁ → M, ∃ I : Fin K → Set M,
      (∀ c, (I c).OrdConnected) ∧ {x : M | φ₁.Realize (Sum.elim ![x] b)} = ⋃ c, I c)
    {w₀ : ℕ} (hw₀ : 2 * K + 3 ≤ w₀)
    (b₀ : Fin w₀ → Fin d₀ → M) (b₁ : Fin w₀ → Fin d₁ → M) :
    ¬ (∀ η : Fin 2 → Fin w₀, ∃ a : Fin 1 → M,
      (∀ j, φ₀.Realize (Sum.elim a (b₀ j)) ↔ j = η 0) ∧
      (∀ j, φ₁.Realize (Sum.elim a (b₁ j)) ↔ j = η 1)) := by
  classical
  intro hη
  have hx_exists : ∀ pq : Fin w₀ × Fin w₀, ∃ x : M,
      (∀ j, φ₀.Realize (Sum.elim ![x] (b₀ j)) ↔ j = pq.1) ∧
      (∀ j, φ₁.Realize (Sum.elim ![x] (b₁ j)) ↔ j = pq.2) := by
    intro ⟨p, q⟩
    obtain ⟨a, ha₀, ha₁⟩ := hη (fun i ↦ if i = 0 then p else q)
    have ha_eq : ![a 0] = a := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    exact ⟨a 0, by simpa [ha_eq] using ha₀, by simpa [ha_eq] using ha₁⟩
  choose x hx₀ hx₁ using hx_exists
  have hx_inj : Function.Injective x := by
    intro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ heq
    have h2 := (hx₀ (p₂, q₂) p₁).mp (heq ▸ (hx₀ (p₁, q₁) p₁).mpr rfl)
    have h4 := (hx₁ (p₂, q₂) q₁).mp (heq ▸ (hx₁ (p₁, q₁) q₁).mpr rfl)
    exact Prod.ext h2 h4
  let S : Finset M := Finset.univ.image x
  have hScard : S.card = w₀ * w₀ := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin]
  let z : Fin (w₀ * w₀) ↪o M := S.orderEmbOfFin hScard
  have hz_mem (r : Fin (w₀ * w₀)) : z r ∈ S := Finset.orderEmbOfFin_mem S hScard r
  let invIdx (r : Fin (w₀ * w₀)) : Fin w₀ × Fin w₀ :=
    Classical.choose (Finset.mem_image.mp (hz_mem r))
  have hinv_eq (r : Fin (w₀ * w₀)) : x (invIdx r) = z r :=
    (Classical.choose_spec (Finset.mem_image.mp (hz_mem r))).2
  let I₀ : Fin w₀ → Fin K → Set M := fun p ↦ Classical.choose (hord₀ (b₀ p))
  let I₁ : Fin w₀ → Fin K → Set M := fun q ↦ Classical.choose (hord₁ (b₁ q))
  have hI₀_spec (p : Fin w₀) := Classical.choose_spec (hord₀ (b₀ p))
  have hI₁_spec (q : Fin w₀) := Classical.choose_spec (hord₁ (b₁ q))
  have hpick₀ (r : Fin (w₀ * w₀)) : ∃ c : Fin K, z r ∈ I₀ (invIdx r).1 c := by
    have hreal : φ₀.Realize (Sum.elim ![z r] (b₀ (invIdx r).1)) := by
      rw [← hinv_eq r]; exact (hx₀ (invIdx r) (invIdx r).1).mpr rfl
    simpa [Set.mem_iUnion] using (by rw [← (hI₀_spec (invIdx r).1).2]; exact hreal :
      z r ∈ ⋃ c, I₀ (invIdx r).1 c)
  have hpick₁ (r : Fin (w₀ * w₀)) : ∃ c : Fin K, z r ∈ I₁ (invIdx r).2 c := by
    have hreal : φ₁.Realize (Sum.elim ![z r] (b₁ (invIdx r).2)) := by
      rw [← hinv_eq r]; exact (hx₁ (invIdx r) (invIdx r).2).mpr rfl
    simpa [Set.mem_iUnion] using (by rw [← (hI₁_spec (invIdx r).2).2]; exact hreal :
      z r ∈ ⋃ c, I₁ (invIdx r).2 c)
  let r₀ (r : Fin (w₀ * w₀ - 1)) : Fin (w₀ * w₀) := ⟨r.val, by omega⟩
  let r₁ (r : Fin (w₀ * w₀ - 1)) : Fin (w₀ * w₀) := ⟨r.val + 1, by omega⟩
  let Tag := (Fin w₀ × Fin K) ⊕ (Fin w₀ × Fin K)
  let tag : Fin (w₀ * w₀ - 1) → Tag := fun r ↦
    if (invIdx (r₀ r)).1 ≠ (invIdx (r₁ r)).1 then
      Sum.inl ((invIdx (r₀ r)).1, Classical.choose (hpick₀ (r₀ r)))
    else
      Sum.inr ((invIdx (r₀ r)).2, Classical.choose (hpick₁ (r₀ r)))
  have htag_lt : ∀ a b : Fin (w₀ * w₀ - 1), a.val < b.val → tag a = tag b → False := by
    intro a b hlt heq
    let r₁₀ : Fin (w₀ * w₀) := r₀ a
    let r₁₁ : Fin (w₀ * w₀) := r₁ a
    let r₂₀ : Fin (w₀ * w₀) := r₀ b
    let r₂₁ : Fin (w₀ * w₀) := r₁ b
    by_cases hp₁ : (invIdx r₁₀).1 ≠ (invIdx r₁₁).1 <;>
      by_cases hp₂ : (invIdx r₂₀).1 ≠ (invIdx r₂₁).1
    · have ht₁ : tag a = Sum.inl ((invIdx r₁₀).1, Classical.choose (hpick₀ r₁₀)) := by
        dsimp only [tag]; split_ifs with hc
        · rfl
        · exact absurd hp₁ hc
      have ht₂ : tag b = Sum.inl ((invIdx r₂₀).1, Classical.choose (hpick₀ r₂₀)) := by
        dsimp only [tag]; split_ifs with hc
        · rfl
        · exact absurd hp₂ hc
      rw [ht₁, ht₂, Sum.inl.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨hp_eq, hc_eq⟩
      let c := Classical.choose (hpick₀ r₁₀)
      have hI₁_mem : z r₁₀ ∈ I₀ (invIdx r₁₀).1 c := Classical.choose_spec (hpick₀ r₁₀)
      have hI₂_mem : z r₂₀ ∈ I₀ (invIdx r₁₀).1 c := by
        have h1' : (invIdx r₂₀).1 = (invIdx r₁₀).1 := hp_eq.symm
        have h2' : Classical.choose (hpick₀ r₂₀) = c := hc_eq.symm
        rw [← h1', ← h2']
        exact Classical.choose_spec (hpick₀ r₂₀)
      have hz_between : z r₁₁ ∈ I₀ (invIdx r₁₀).1 c :=
        ((hI₀_spec (invIdx r₁₀).1).1 c).out hI₁_mem hI₂_mem
          ⟨(z.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.val))).le,
           z.monotone (Fin.mk_le_mk.mpr hlt)⟩
      have hsub : I₀ (invIdx r₁₀).1 c ⊆
          {y : M | φ₀.Realize (Sum.elim ![y] (b₀ (invIdx r₁₀).1))} := by
        rw [(hI₀_spec (invIdx r₁₀).1).2]; exact Set.subset_iUnion _ c
      have hreal_mid : φ₀.Realize (Sum.elim ![z r₁₁] (b₀ (invIdx r₁₀).1)) := hsub hz_between
      rw [← hinv_eq r₁₁] at hreal_mid
      exact hp₁ ((hx₀ (invIdx r₁₁) (invIdx r₁₀).1).mp hreal_mid)
    · have ht₁ : tag a = Sum.inl ((invIdx r₁₀).1, Classical.choose (hpick₀ r₁₀)) := by
        dsimp only [tag]; split_ifs with hc
        · rfl
        · exact absurd hp₁ hc
      have ht₂ : tag b = Sum.inr ((invIdx r₂₀).2, Classical.choose (hpick₁ r₂₀)) := by
        dsimp only [tag]; split_ifs with hc
        · exact absurd hc hp₂
        · rfl
      rw [ht₁, ht₂] at heq; cases heq
    · have ht₁ : tag a = Sum.inr ((invIdx r₁₀).2, Classical.choose (hpick₁ r₁₀)) := by
        dsimp only [tag]; split_ifs with hc
        · exact absurd hc hp₁
        · rfl
      have ht₂ : tag b = Sum.inl ((invIdx r₂₀).1, Classical.choose (hpick₀ r₂₀)) := by
        dsimp only [tag]; split_ifs with hc
        · rfl
        · exact absurd hp₂ hc
      rw [ht₁, ht₂] at heq; cases heq
    · have ht₁ : tag a = Sum.inr ((invIdx r₁₀).2, Classical.choose (hpick₁ r₁₀)) := by
        dsimp only [tag]; split_ifs with hc
        · exact absurd hc hp₁
        · rfl
      have ht₂ : tag b = Sum.inr ((invIdx r₂₀).2, Classical.choose (hpick₁ r₂₀)) := by
        dsimp only [tag]; split_ifs with hc
        · exact absurd hc hp₂
        · rfl
      rw [ht₁, ht₂, Sum.inr.injEq, Prod.mk.injEq] at heq
      have hq₁ : (invIdx r₁₀).2 ≠ (invIdx r₁₁).2 := by
        intro hq
        have hinv_eq' : invIdx r₁₀ = invIdx r₁₁ := Prod.ext (not_not.mp hp₁) hq
        have hz_eq : z r₁₀ = z r₁₁ := by rw [← hinv_eq r₁₀, ← hinv_eq r₁₁, hinv_eq']
        exact (z.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.val))).ne hz_eq
      rcases heq with ⟨hq_eq, hc_eq⟩
      let c := Classical.choose (hpick₁ r₁₀)
      have hI₁_mem : z r₁₀ ∈ I₁ (invIdx r₁₀).2 c := Classical.choose_spec (hpick₁ r₁₀)
      have hI₂_mem : z r₂₀ ∈ I₁ (invIdx r₁₀).2 c := by
        have h1' : (invIdx r₂₀).2 = (invIdx r₁₀).2 := hq_eq.symm
        have h2' : Classical.choose (hpick₁ r₂₀) = c := hc_eq.symm
        rw [← h1', ← h2']
        exact Classical.choose_spec (hpick₁ r₂₀)
      have hz_between : z r₁₁ ∈ I₁ (invIdx r₁₀).2 c :=
        ((hI₁_spec (invIdx r₁₀).2).1 c).out hI₁_mem hI₂_mem
          ⟨(z.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self a.val))).le,
           z.monotone (Fin.mk_le_mk.mpr hlt)⟩
      have hsub : I₁ (invIdx r₁₀).2 c ⊆
          {y : M | φ₁.Realize (Sum.elim ![y] (b₁ (invIdx r₁₀).2))} := by
        rw [(hI₁_spec (invIdx r₁₀).2).2]; exact Set.subset_iUnion _ c
      have hreal_mid : φ₁.Realize (Sum.elim ![z r₁₁] (b₁ (invIdx r₁₀).2)) := hsub hz_between
      rw [← hinv_eq r₁₁] at hreal_mid
      exact hq₁ ((hx₁ (invIdx r₁₁) (invIdx r₁₀).2).mp hreal_mid)
  have htag_inj : Function.Injective tag := fun r₁ r₂ heq ↦ by
    rcases lt_trichotomy r₁.val r₂.val with hlt | hval | hgt
    · exact False.elim (htag_lt r₁ r₂ hlt heq)
    · exact Fin.ext hval
    · exact False.elim (htag_lt r₂ r₁ hgt heq.symm)
  have hcard_le : Fintype.card (Fin (w₀ * w₀ - 1)) ≤ Fintype.card Tag :=
    Fintype.card_le_of_injective tag htag_inj
  have htag_card : Fintype.card Tag = 2 * w₀ * K := by
    simp only [Tag, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  rw [Fintype.card_fin, htag_card] at hcard_le
  have hw1 : 1 ≤ w₀ * w₀ := by nlinarith
  zify [hw1] at hcard_le
  nlinarith

/-- Public interval-complexity upper bound on depth-`2` `ict`-patterns in linearly ordered
structures. -/
theorem not_hasICTPattern_two_of_ordConnected_sets {L : Language.{u, v}} {M : Type w}
    [LinearOrder M] [L.Structure M] {d₀ d₁ K : ℕ}
    (φ₀ : L.Formula (Fin 1 ⊕ Fin d₀)) (φ₁ : L.Formula (Fin 1 ⊕ Fin d₁))
    (hord₀ : ∀ b : Fin d₀ → M, ∃ I : Fin K → Set M,
      (∀ c, (I c).OrdConnected) ∧ {x : M | φ₀.Realize (Sum.elim ![x] b)} = ⋃ c, I c)
    (hord₁ : ∀ b : Fin d₁ → M, ∃ I : Fin K → Set M,
      (∀ c, (I c).OrdConnected) ∧ {x : M | φ₁.Realize (Sum.elim ![x] b)} = ⋃ c, I c)
    {w₀ : ℕ} (hw₀ : 2 * K + 3 ≤ w₀)
    (b₀ : Fin w₀ → Fin d₀ → M) (b₁ : Fin w₀ → Fin d₁ → M) :
    ¬ (∀ η : Fin 2 → Fin w₀, ∃ a : Fin 1 → M,
      (∀ j, φ₀.Realize (Sum.elim a (b₀ j)) ↔ j = η 0) ∧
      (∀ j, φ₁.Realize (Sum.elim a (b₁ j)) ↔ j = η 1)) :=
  not_hasICTPattern_two_of_ordConnected φ₀ φ₁ hord₀ hord₁ hw₀ b₀ b₁

private lemma ordConnected_compl_pair {M : Type w} [LinearOrder M] {I : Set M}
    (hI : I.OrdConnected) :
    ∃ J₁ J₂ : Set M, J₁.OrdConnected ∧ J₂.OrdConnected ∧ Iᶜ = J₁ ∪ J₂ := by
  refine ⟨{x : M | ∀ y ∈ I, x < y}, {x : M | ∀ y ∈ I, y < x}, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ _ hx₃ _ hx₂ y hy ↦ hx₂.2.trans_lt (hx₃ y hy)⟩
  · exact ⟨fun _ hx₁ _ _ _ hx₂ y hy ↦ (hx₁ y hy).trans_le hx₂.1⟩
  · ext x
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun hx hxI ↦ ?_⟩
    · by_contra hnot
      push Not at hnot
      obtain ⟨⟨y₁, hy₁, hyx⟩, ⟨y₂, hy₂, hxy⟩⟩ := hnot
      exact hx (hI.out hy₁ hy₂ ⟨hyx, hxy⟩)
    · rcases hx with h | h <;> exact (h x hxI).false

private lemma ordConnected_fin_compl {M : Type w} [LinearOrder M] {k : ℕ}
    (I : Fin k → Set M) (hI : ∀ c, (I c).OrdConnected) :
    ∃ J : Fin (2 ^ k) → Set M, (∀ c, (J c).OrdConnected) ∧ (⋃ c, I c)ᶜ = ⋃ c, J c := by
  classical
  have hpair := fun c ↦ ordConnected_compl_pair (hI c)
  choose J₁ J₂ hJ₁ hJ₂ hJeq using hpair
  let e : Fin (2 ^ k) ≃ (Fin k → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun idx ↦ ⋂ c : Fin k, if e idx c then J₁ c else J₂ c, fun idx ↦ ?_, ?_⟩
  · refine Set.ordConnected_iInter fun c ↦ ?_
    by_cases hc : e idx c <;> simp [hc, hJ₁ c, hJ₂ c]
  · ext x
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, Set.mem_iInter]
    refine ⟨fun hx ↦ ?_, fun ⟨idx, hidx⟩ c hcI ↦ ?_⟩
    · have hmem : ∀ c : Fin k, x ∈ J₁ c ∨ x ∈ J₂ c := fun c ↦ by
        have hxc : x ∈ (I c)ᶜ := hx c; rwa [hJeq c] at hxc
      let f : Fin k → Bool := fun c ↦ decide (x ∈ J₁ c)
      refine ⟨e.symm f, fun c ↦ ?_⟩
      simp only [Equiv.apply_symm_apply, f]
      by_cases hc1 : x ∈ J₁ c
      · simp [hc1]
      · simp [hc1, (hmem c).resolve_left hc1]
    · have h1 := hidx c
      have hxc : x ∈ J₁ c ∪ J₂ c := by
        by_cases hc : e idx c
        · exact Or.inl (by simpa [hc] using h1)
        · exact Or.inr (by simpa [hc] using h1)
      rw [← hJeq c] at hxc
      exact hxc hcI

private lemma isQF_order_ordConnected {d : ℕ} (ψ : Language.order.BoundedFormula (Fin 1 ⊕ Fin d) 0)
    (hψ : ψ.IsQF) :
    ∃ K : ℕ, ∀ (M : Type w) [LinearOrder M] [Language.order.Structure M]
      [Language.order.OrderedStructure M] (b : Fin d → M),
      ∃ I : Fin K → Set M, (∀ c, (I c).OrdConnected) ∧
        {x : M | ψ.Realize (Sum.elim ![x] b) default} = ⋃ c, I c := by
  induction hψ with
  | falsum =>
    exact ⟨0, fun _ _ _ _ _ ↦ ⟨Fin.elim0, fun c ↦ Fin.elim0 c,
      by ext x; simp [BoundedFormula.Realize]⟩⟩
  | @of_isAtomic φ hAt =>
    have hvar : ∀ (t : Language.order.Term ((Fin 1 ⊕ Fin d) ⊕ Fin 0)),
        ∃ z : Fin 1 ⊕ Fin d, t = Term.var (Sum.inl z) := fun t ↦ match t with
      | .var (Sum.inl z) => ⟨z, rfl⟩
      | .var (Sum.inr i) => Fin.elim0 i
      | .func f _ => f.elim
    refine ⟨1, fun M _ _ _ b ↦ ?_⟩
    cases hAt with
    | equal t₁ t₂ =>
      obtain ⟨z₁, hz₁⟩ := hvar t₁; obtain ⟨z₂, hz₂⟩ := hvar t₂
      rw [hz₁, hz₂]
      rcases z₁ with i₁ | j₁ <;> rcases z₂ with i₂ | j₂
      · rw [Subsingleton.elim i₁ 0, Subsingleton.elim i₂ 0]
        exact ⟨fun _ ↦ Set.univ, fun _ ↦ Set.ordConnected_univ,
          by ext x; simp [BoundedFormula.realize_bdEqual]⟩
      · rw [Subsingleton.elim i₁ 0]
        exact ⟨fun _ ↦ {b j₂}, fun _ ↦ Set.ordConnected_singleton,
          by ext x; simp [BoundedFormula.realize_bdEqual]⟩
      · rw [Subsingleton.elim i₂ 0]
        exact ⟨fun _ ↦ {b j₁}, fun _ ↦ Set.ordConnected_singleton,
          by ext x; simp [BoundedFormula.realize_bdEqual, eq_comm]⟩
      · exact ⟨fun _ ↦ {x : M | b j₁ = b j₂}, fun _ ↦ by
          by_cases h : b j₁ = b j₂ <;> simp [h, Set.ordConnected_univ, Set.ordConnected_empty],
          by ext x; simp [BoundedFormula.realize_bdEqual]⟩
    | @rel k R ts =>
      cases R with
      | le =>
        obtain ⟨z₁, hz₁⟩ := hvar (ts 0); obtain ⟨z₂, hz₂⟩ := hvar (ts 1)
        have hts : ∀ (x : M), (Relations.boundedFormula (leSymb : Language.order.Relations 2)
            ts).Realize (Sum.elim ![x] b) (default : Fin 0 → M) ↔
            Sum.elim (Sum.elim ![x] b) (default : Fin 0 → M) (Sum.inl z₁) ≤
            Sum.elim (Sum.elim ![x] b) (default : Fin 0 → M) (Sum.inl z₂) := fun x ↦ by
          rw [BoundedFormula.realize_rel, OrderedStructure.relMap_leSymb,
            show ts 0 = Term.var (Sum.inl z₁) from hz₁,
            show ts 1 = Term.var (Sum.inl z₂) from hz₂]
          simp [Term.realize_var]
        rcases z₁ with i₁ | j₁ <;> rcases z₂ with i₂ | j₂
        · rw [Subsingleton.elim i₁ 0, Subsingleton.elim i₂ 0] at hts
          exact ⟨fun _ ↦ Set.univ, fun _ ↦ Set.ordConnected_univ,
            by ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ, exists_const]
               exact ⟨fun _ ↦ trivial, fun _ ↦ (hts x).mpr le_rfl⟩⟩
        · rw [Subsingleton.elim i₁ 0] at hts
          exact ⟨fun _ ↦ Set.Iic (b j₂), fun _ ↦ Set.ordConnected_Iic,
            by ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_const, Set.mem_Iic]
               exact hts x⟩
        · rw [Subsingleton.elim i₂ 0] at hts
          exact ⟨fun _ ↦ Set.Ici (b j₁), fun _ ↦ Set.ordConnected_Ici,
            by ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_const, Set.mem_Ici]
               exact hts x⟩
        · exact ⟨fun _ ↦ {x : M | b j₁ ≤ b j₂}, fun _ ↦ by
            by_cases h : b j₁ ≤ b j₂ <;> simp [h, Set.ordConnected_univ, Set.ordConnected_empty],
            by ext x; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_const]
               exact hts x⟩
  | @imp φ₁ φ₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨K₁, hK₁⟩ := ih₁; obtain ⟨K₂, hK₂⟩ := ih₂
    refine ⟨2 ^ K₁ + K₂, fun M _ _ _ b ↦ ?_⟩
    obtain ⟨I₁, hI₁, hEq₁⟩ := hK₁ M b
    obtain ⟨I₂, hI₂, hEq₂⟩ := hK₂ M b
    obtain ⟨J, hJ, hJeq⟩ := ordConnected_fin_compl I₁ hI₁
    refine ⟨fun idx ↦ if h : idx.val < 2 ^ K₁ then J ⟨idx.val, h⟩
      else I₂ ⟨idx.val - 2 ^ K₁, by omega⟩, fun idx ↦ by
        by_cases h : idx.val < 2 ^ K₁ <;> simp [h, hJ, hI₂], ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, BoundedFormula.realize_imp, Set.mem_iUnion]
    have hx₁ : x ∈ (⋃ c, I₁ c)ᶜ ↔ ¬ φ₁.Realize (Sum.elim ![x] b) default := by rw [← hEq₁]; rfl
    have hx₂ : x ∈ ⋃ c, I₂ c ↔ φ₂.Realize (Sum.elim ![x] b) default := by rw [← hEq₂]; rfl
    rw [imp_iff_not_or, ← hx₁, hJeq, ← hx₂]
    simp only [Set.mem_iUnion]
    refine ⟨fun hx ↦ hx.elim
      (fun ⟨c, hc⟩ ↦ ⟨⟨c.val, c.isLt.trans_le (Nat.le_add_right _ _)⟩, by simp [c.isLt, hc]⟩)
      (fun ⟨c, hc⟩ ↦ ⟨⟨2 ^ K₁ + c.val, by omega⟩, by
        have hnot : ¬ (2 ^ K₁ + c.val < 2 ^ K₁) := by omega
        simp [hnot, hc]⟩),
      fun ⟨idx, hidx⟩ ↦ by
        by_cases h : idx.val < 2 ^ K₁
        · simp only [h, ↓reduceDIte] at hidx; exact Or.inl ⟨⟨idx.val, h⟩, hidx⟩
        · simp only [h, ↓reduceDIte] at hidx; exact Or.inr ⟨⟨idx.val - 2 ^ K₁, by omega⟩, hidx⟩⟩

/-- **Subadditivity and `dp`-Minimality Package**: base-zero rank, monotonicity of `dpRank`,
rank-zero additivity, and exact evaluation `dpRank Language.order dlo 1 = 1`
(showing `IsDpMinimal Language.order Language.order.dlo`). -/
theorem ictPattern_dpRank_subadditivity_minimality :
    (∀ (L : Language.{u, v}) (T : L.Theory), dpRank L T 0 = 0) ∧
    (∀ (L : Language.{u, v}) (T : L.Theory) {m₁ m₂ : ℕ},
      m₁ ≤ m₂ → dpRank L T m₁ ≤ dpRank L T m₂) ∧
    (∀ (L : Language.{u, v}) (T : L.Theory) {m₁ m₂ : ℕ},
      dpRank L T m₁ = 0 → dpRank L T (m₁ + m₂) = dpRank L T m₂) ∧
    (dpRank Language.order Language.order.dlo 1 = 1 ∧
      IsDpMinimal Language.order Language.order.dlo) := by
  refine ⟨dpRank_zero_vars, fun L T _ _ hm ↦ dpRank_mono_vars L T hm,
    fun L T _ _ h0 ↦ dpRank_add_eq_of_dpRank_zero L T h0, ?_⟩
  have hlower : (1 : ℕ∞) ≤ dpRank Language.order Language.order.dlo 1 := by
    refine coe_le_dpRank Language.order ⟨fun _ ↦ 2, fun _ ↦ ?_, fun w ↦ ?_⟩
    · exact ((Term.le (Term.var (Sum.inl (Sum.inr (0 : Fin 2))))
          (Term.var (Sum.inl (Sum.inl (0 : Fin 1))))) ⊓
        ∼((Term.var (Sum.inl (Sum.inr (0 : Fin 2)))).bdEqual
          (Term.var (Sum.inl (Sum.inl (0 : Fin 1)))))) ⊓
        ((Term.le (Term.var (Sum.inl (Sum.inl (0 : Fin 1))))
          (Term.var (Sum.inl (Sum.inr (1 : Fin 2))))) ⊓
        ∼((Term.var (Sum.inl (Sum.inl (0 : Fin 1)))).bdEqual
          (Term.var (Sum.inl (Sum.inr (1 : Fin 2))))))
    · refine ⟨ℚ, Language.orderStructure ℚ, inferInstance, Rat.model_dlo_order,
        fun _ j ↦ ![((2 * j.val : ℕ) : ℚ), ((2 * j.val + 2 : ℕ) : ℚ)], fun η ↦ ?_⟩
      refine ⟨![((2 * (η 0).val + 1 : ℕ) : ℚ)], fun i j ↦ ?_⟩
      rw [Subsingleton.elim i 0]
      simp only [Formula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_not,
        BoundedFormula.realize_bdEqual, Term.realize_le, Term.realize_var, Sum.elim_inl,
        Sum.elim_inr, Matrix.cons_val_fin_one]
      have hlt_iff : ∀ a b c : ℕ, (((![(a : ℚ), (c : ℚ)] : Fin 2 → ℚ) 0 ≤ (b : ℚ) ∧
          (![(a : ℚ), (c : ℚ)] : Fin 2 → ℚ) 0 ≠ (b : ℚ)) ∧
          ((b : ℚ) ≤ (![(a : ℚ), (c : ℚ)] : Fin 2 → ℚ) 1 ∧
          (b : ℚ) ≠ (![(a : ℚ), (c : ℚ)] : Fin 2 → ℚ) 1)) ↔ a < b ∧ b < c := by
        intro a b c
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, lt_iff_le_and_ne, Nat.cast_le,
          ne_eq, Nat.cast_inj]
      rw [hlt_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by omega), fun h ↦ by subst h; omega⟩
  have hupper : dpRank Language.order Language.order.dlo 1 ≤ 1 := by
    classical
    rw [← ENat.natCast_one, dpRank_le_coe_iff]
    rintro ⟨ds, φ, hw⟩
    obtain ⟨ψ₀, hψ₀_qf, hψ₀_iff⟩ :=
      Language.dlo.hasQuantifierElimination (Fin 1 ⊕ Fin (ds 0)) 0 (φ 0)
    obtain ⟨ψ₁, hψ₁_qf, hψ₁_iff⟩ :=
      Language.dlo.hasQuantifierElimination (Fin 1 ⊕ Fin (ds 1)) 0 (φ 1)
    obtain ⟨K₀, hK₀⟩ := isQF_order_ordConnected ψ₀ hψ₀_qf
    obtain ⟨K₁, hK₁⟩ := isQF_order_ordConnected ψ₁ hψ₁_qf
    let K := max K₀ K₁
    obtain ⟨M, hStr, hNe, hMod, b, hη⟩ := hw (2 * K + 3)
    let _ : Language.order.Structure M := hStr
    have _ : Nonempty M := hNe
    have _ : M ⊨ Language.order.dlo := hMod
    have _ : M ⊨ Language.order.linearOrderTheory := inferInstance
    let _ : LinearOrder M := Language.order.linearOrderOfModels M
    have _ : Language.order.OrderedStructure M := ⟨fun x ↦ by
      rw [show x = ![x 0, x 1] from funext fun i ↦ by fin_cases i <;> rfl]; rfl⟩
    have hpad₀ : ∀ p : Fin (ds 0) → M, ∃ I : Fin K → Set M, (∀ c, (I c).OrdConnected) ∧
        {x : M | (φ 0).Realize (Sum.elim ![x] p)} = ⋃ c, I c := fun p ↦ by
      obtain ⟨I₀, hI₀, hEq₀⟩ := hK₀ M p
      refine ⟨fun c ↦ if hc : c.val < K₀ then I₀ ⟨c.val, hc⟩ else ∅, fun c ↦ by
        by_cases hc : c.val < K₀ <;> simp [hc, hI₀, Set.ordConnected_empty], ?_⟩
      ext x
      have hqe : (φ 0).Realize (Sum.elim ![x] p) ↔ ψ₀.Realize (Sum.elim ![x] p) default :=
        hψ₀_iff.realize_iff
      simp only [Set.mem_ofPred_eq, hqe, Set.mem_iUnion]
      have hx_mem : x ∈ ⋃ c, I₀ c ↔ ψ₀.Realize (Sum.elim ![x] p) default := by rw [← hEq₀]; rfl
      rw [← hx_mem, Set.mem_iUnion]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨⟨c.val, c.isLt.trans_le (le_max_left _ _)⟩, by simp [c.isLt, hc]⟩,
        fun ⟨c, hc⟩ ↦ by
          by_cases hlt : c.val < K₀
          · exact ⟨⟨c.val, hlt⟩, by simpa [hlt] using hc⟩
          · simp [hlt] at hc⟩
    have hpad₁ : ∀ p : Fin (ds 1) → M, ∃ I : Fin K → Set M, (∀ c, (I c).OrdConnected) ∧
        {x : M | (φ 1).Realize (Sum.elim ![x] p)} = ⋃ c, I c := fun p ↦ by
      obtain ⟨I₁, hI₁, hEq₁⟩ := hK₁ M p
      refine ⟨fun c ↦ if hc : c.val < K₁ then I₁ ⟨c.val, hc⟩ else ∅, fun c ↦ by
        by_cases hc : c.val < K₁ <;> simp [hc, hI₁, Set.ordConnected_empty], ?_⟩
      ext x
      have hqe : (φ 1).Realize (Sum.elim ![x] p) ↔ ψ₁.Realize (Sum.elim ![x] p) default :=
        hψ₁_iff.realize_iff
      simp only [Set.mem_ofPred_eq, hqe, Set.mem_iUnion]
      have hx_mem : x ∈ ⋃ c, I₁ c ↔ ψ₁.Realize (Sum.elim ![x] p) default := by rw [← hEq₁]; rfl
      rw [← hx_mem, Set.mem_iUnion]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨⟨c.val, c.isLt.trans_le (le_max_right _ _)⟩, by simp [c.isLt, hc]⟩,
        fun ⟨c, hc⟩ ↦ by
          by_cases hlt : c.val < K₁
          · exact ⟨⟨c.val, hlt⟩, by simpa [hlt] using hc⟩
          · simp [hlt] at hc⟩
    exact not_hasICTPattern_two_of_ordConnected (φ 0) (φ 1) hpad₀ hpad₁ le_rfl (b 0) (b 1)
      fun η ↦ let ⟨a, ha⟩ := hη η; ⟨a, ha 0, ha 1⟩
  have heq : dpRank Language.order Language.order.dlo 1 = 1 := le_antisymm hupper hlower
  exact ⟨heq, heq.le⟩

/- Non-vacuity and sharpness witnesses for `AlternationDpRank`. -/

example : IsDpMinimal Language.order Language.order.dlo :=
  ictPattern_dpRank_subadditivity_minimality.{0, 0}.2.2.2.2

example : let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
    HasICTPatternIn Language.order ℚ (Fin 1) 1 3 := by
  let _ : Language.order.Structure ℚ := Language.orderStructure ℚ
  refine ⟨(fun _ ↦ 1 : Fin 1 → ℕ),
    fun _ ↦ (Term.var (Sum.inl (Sum.inl (0 : Fin 1)))).bdEqual
      (Term.var (Sum.inl (Sum.inr (0 : Fin 1)))),
    fun _ j _ ↦ (j.val : ℚ), fun η ↦ ⟨![((η 0).val : ℚ)], fun i j ↦ ?_⟩⟩
  rw [Subsingleton.elim i 0]
  simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, Matrix.cons_val_fin_one, Nat.cast_inj]
  exact Fin.ext_iff.symm.trans eq_comm

end ICTAndDpRank

end PaperLib.ModelTheory.NIPSimpleImaginaries
