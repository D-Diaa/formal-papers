module

public import PaperLib.Logic.ReverseMathematics.Defs
public import PaperLib.Logic.ReverseMathematics.OperatorStage
public import PaperLib.SetTheory.Ordinal.KleeneBrouwer.Basic
public import PaperLib.SetTheory.Ordinal.KleeneBrouwer.WellFounded
public import Mathlib.Algebra.Notation.Indicator

/-!
# Unsecured Sequence Trees, Minimal-Branch Prefixes, and Simpson Normal Forms

This module builds directly on `PaperLib.SetTheory.Ordinal.KleeneBrouwer` — which provides
universe-polymorphic unsecured sequence trees `List.unsecuredSeqTree` ($T_{\theta, x}$), sequence
trees `List.IsSeqTree`, infinite branches `List.HasInfiniteBranch`, the Kleene–Brouwer ordering
`List.kleeneBrouwerLT` / `List.KleeneBrouwer`, and **Simpson's Unsecured Sequence Tree Theorem**
(`List.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree`,
`List.KleeneBrouwer.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree`) — and develops the
Reverse-Mathematics Suslin-functional, minimal-branch, and model-relativized Simpson normal-form
infrastructure:
- supplementary APIs for `List.unsecuredSeqTree` (root membership, emptiness iff $\theta(x, [])$,
  prefix closure under `<+:` and `List.take`, antitonicity in $\theta$, extreme evaluations at
  $\bot$ and $\top$, nontrivial proper sequence-tree witness, and infinite-branch characterization
  `List.hasInfiniteBranch_unsecuredSeqTree_iff`) together with Suslin-functional bridges for
  `IsSuslinFunctional` and `suslinFunctional`;
- minimal-branch prefixes `IsMinimalBranchPrefix` for sequence-code sets $V \subseteq \mathbb{N}$
  decoded via `Denumerable.ofNat (List ℕ)`, uniqueness at each length, prefix closure, concrete
  positive and negative witnesses, root and one-step unique extension under absence of
  $<_{\mathrm{KB}}$-minimal decoded elements, and canonical branch extraction `minimalBranch`;
- the coded unsecured-tree Kleene–Brouwer relation `codedUnsecuredKBRel`, its strict-order laws,
  concrete evaluations at $\bot$ and $\top$, and the downward, upward, and two-way model-relativized
  Simpson normal-form theorems over any $\mathcal{M} \subseteq \mathcal{P}(\mathbb{N})$ (together
  with unconditional equivalences over `Set.univ` and `WellFounded`).

## Main declarations

- `List.nil_mem_unsecuredSeqTree_iff`, `List.unsecuredSeqTree_eq_empty_of_nil`,
  `List.unsecuredSeqTree_eq_empty_iff`, `List.mem_unsecuredSeqTree_of_isPrefix`,
  `List.unsecuredSeqTree_take_mem`, `List.unsecuredSeqTree_anti`, `List.unsecuredSeqTree_false`,
  `List.unsecuredSeqTree_true`, `List.exists_nontrivial_unsecuredSeqTree`,
  `List.hasInfiniteBranch_unsecuredSeqTree_iff`,
  `IsSuslinFunctional.apply_eq_one_iff_wellFoundedOn_unsecuredSeqTree`,
  `IsSuslinFunctional.apply_indicator_eq_one_iff_wellFoundedOn_unsecuredSeqTree`,
  `suslinFunctional_eq_one_iff_wellFoundedOn_unsecuredSeqTree`,
  `suslinFunctional_indicator_eq_one_iff_wellFoundedOn_unsecuredSeqTree`: supplementary unsecured
  sequence tree APIs and Suslin functional characterizations.
- `List.kleeneBrouwerLT_of_not_isPrefix_of_isPrefix`, `IsMinimalBranchPrefix`,
  `IsMinimalBranchPrefix.eq_of_length_eq`, `IsMinimalBranchPrefix.of_isPrefix`,
  `isMinimalBranchPrefix_nil_of_no_kb_min`,
  `IsMinimalBranchPrefix.existsUnique_append_singleton_of_no_kb_min`,
  `IsMinimalBranchPrefix.exists_append_singleton_of_no_kb_min`, `minimalBranch`,
  `isMinimalBranchPrefix_ofFn_minimalBranch`, `minimalBranch_eq_iff_of_no_kb_min`: minimal-branch
  prefixes, unique one-step extension, and leftmost branch extraction.
- `codedUnsecuredKBRel`, `codedUnsecuredKBRel_irrefl`, `codedUnsecuredKBRel_trans`,
  `exists_prefix_of_isRelWellFounded_codedUnsecuredKBRel`,
  `isRelWellFounded_codedUnsecuredKBRel_of_minimalBranch_mem`,
  `forall_mem_exists_prefix_iff_isRelWellFounded_codedUnsecuredKBRel`,
  `isRelWellFounded_univ_codedUnsecuredKBRel_iff`, `wellFounded_codedUnsecuredKBRel_iff`: coded
  unsecured-tree Kleene–Brouwer relation and model-relativized Simpson normal-form engine.
-/

@[expose] public section

namespace List

section UnsecuredSeqTreeExtras

universe u v

/-- The empty sequence $[]$ belongs to `List.unsecuredSeqTree θ x` if and only if
$\neg \theta(x, [])$. -/
@[grind =]
theorem nil_mem_unsecuredSeqTree_iff {α : Type u} {β : Type v} {θ : β → List α → Prop} {x : β} :
    [] ∈ unsecuredSeqTree θ x ↔ ¬ θ x [] := by simp

/-- If $\theta(x, [])$ holds, then `List.unsecuredSeqTree θ x` is empty. -/
theorem unsecuredSeqTree_eq_empty_of_nil {α : Type u} {β : Type v} {θ : β → List α → Prop}
    {x : β} (h : θ x []) : unsecuredSeqTree θ x = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hσ ↦ hσ 0 (Nat.zero_le _) h

/-- `List.unsecuredSeqTree θ x` is empty if and only if $\theta(x, [])$ holds. -/
theorem unsecuredSeqTree_eq_empty_iff {α : Type u} {β : Type v} {θ : β → List α → Prop} {x : β} :
    unsecuredSeqTree θ x = ∅ ↔ θ x [] := by
  refine ⟨fun hempty ↦ ?_, unsecuredSeqTree_eq_empty_of_nil⟩
  by_contra hnil
  exact Set.notMem_empty [] (hempty ▸ nil_mem_unsecuredSeqTree_iff.mpr hnil)

/-- Prefix-closure of `List.unsecuredSeqTree θ x` under `List.IsPrefix` (`<+:`). -/
theorem mem_unsecuredSeqTree_of_isPrefix {α : Type u} {β : Type v} {θ : β → List α → Prop}
    {x : β} {σ τ : List α} (hpref : σ <+: τ) (hτ : τ ∈ unsecuredSeqTree θ x) :
    σ ∈ unsecuredSeqTree θ x := by
  rcases hpref with ⟨w, rfl⟩
  exact mem_unsecuredSeqTree_of_append_mem hτ

/-- Truncating $\sigma \in \mathrm{List.unsecuredSeqTree}\;\theta\;x$ to length $n$ stays in
`List.unsecuredSeqTree θ x`. -/
theorem unsecuredSeqTree_take_mem {α : Type u} {β : Type v} {θ : β → List α → Prop}
    {x : β} {σ : List α} (hσ : σ ∈ unsecuredSeqTree θ x) (n : ℕ) :
    σ.take n ∈ unsecuredSeqTree θ x :=
  mem_unsecuredSeqTree_of_isPrefix (σ.take_prefix n) hσ

/-- Antitonicity of `List.unsecuredSeqTree` in the securing relation $\theta$. -/
theorem unsecuredSeqTree_anti {α : Type u} {β : Type v} {θ₁ θ₂ : β → List α → Prop} {x : β}
    (h : ∀ σ : List α, θ₁ x σ → θ₂ x σ) : unsecuredSeqTree θ₂ x ⊆ unsecuredSeqTree θ₁ x :=
  fun σ hσ n hn h₁ ↦ hσ n hn (h (σ.take n) h₁)

/-- For the identically false predicate $\bot$, `List.unsecuredSeqTree` equals `Set.univ`. -/
@[simp]
theorem unsecuredSeqTree_false {α : Type u} {β : Type v} (x : β) :
    unsecuredSeqTree (fun (_ : β) (_ : List α) ↦ False) x = Set.univ := by
  ext σ; simp

/-- For the identically true predicate $\top$, `List.unsecuredSeqTree` equals $\emptyset$. -/
@[simp]
theorem unsecuredSeqTree_true {α : Type u} {β : Type v} (x : β) :
    unsecuredSeqTree (fun (_ : β) (_ : List α) ↦ True) x = ∅ :=
  unsecuredSeqTree_eq_empty_of_nil trivial

/-- Over any nonempty alphabet `α`, securing at length $\ge 2$ yields a nontrivial proper sequence
tree `List.unsecuredSeqTree θ x` containing $[]$ and $[a]$ while omitting $[a, a]$. -/
theorem exists_nontrivial_unsecuredSeqTree (α : Type u) {β : Type v} [Nonempty α] (x : β) :
    ∃ θ : β → List α → Prop,
      (unsecuredSeqTree θ x).Nontrivial ∧ unsecuredSeqTree θ x ≠ Set.univ ∧
        IsSeqTree (unsecuredSeqTree θ x) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine ⟨fun _ σ ↦ 2 ≤ σ.length, ?_, ?_, by simp⟩
  · refine ⟨[], by simp, [a], ?_, (List.cons_ne_nil a []).symm⟩
    rw [mem_unsecuredSeqTree_iff]
    intro n hn
    have hlen : (([a] : List α).take n).length ≤ 1 := by simp
    omega
  · intro huniv
    have hmem : ([a, a] : List α) ∈ unsecuredSeqTree (fun _ σ ↦ 2 ≤ σ.length) x :=
      huniv ▸ Set.mem_univ [a, a]
    exact (mem_unsecuredSeqTree_iff.mp hmem) 2 (by simp) (by simp)

/-- `List.unsecuredSeqTree θ x` admits an infinite branch if and only if some sequence
$f : \mathbb{N} \to \alpha$ avoids $\theta(x, -)$ at all finite prefix lengths. -/
@[grind =]
theorem hasInfiniteBranch_unsecuredSeqTree_iff {α : Type u} {β : Type v}
    {θ : β → List α → Prop} {x : β} :
    HasInfiniteBranch (unsecuredSeqTree θ x) ↔
      ∃ f : ℕ → α, ∀ n : ℕ, ¬ θ x (List.ofFn (fun i : Fin n ↦ f i)) := by
  rw [hasInfiniteBranch_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun n ↦ ?_⟩, fun ⟨f, hf⟩ ↦ ⟨f, fun m ↦ ?_⟩⟩
  · have hn := (mem_unsecuredSeqTree_iff.mp (hf n)) n (by simp)
    rwa [take_ofFn_of_le f le_rfl] at hn
  · rw [mem_unsecuredSeqTree_iff]
    intro n hn
    rw [List.length_ofFn] at hn
    rw [take_ofFn_of_le f hn]
    exact hf n

/-- If $u <_{\mathrm{KB}} \tau$ and $\tau$ is not a prefix of $u$, then $u <_{\mathrm{KB}} \sigma$
for every extension $\sigma$ with $\tau <+: \sigma$. -/
theorem kleeneBrouwerLT_of_not_isPrefix_of_isPrefix {α : Type u} [LT α] {u τ σ : List α}
    (hlt : kleeneBrouwerLT u τ) (hnot : ¬ τ <+: u) (hpref : τ <+: σ) :
    kleeneBrouwerLT u σ := by
  induction τ generalizing u σ with
  | nil => exact False.elim (hnot List.nil_prefix)
  | cons b τ ih =>
    rcases hpref with ⟨w, rfl⟩
    cases u with
    | nil => exact False.elim hlt
    | cons a u =>
      rw [List.cons_append, kleeneBrouwerLT_cons_cons]
      rw [kleeneBrouwerLT_cons_cons] at hlt
      rcases hlt with hab | ⟨rfl, hlt'⟩
      · exact Or.inl hab
      · exact Or.inr ⟨rfl,
          ih hlt' (fun hp ↦ hnot (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)) ⟨w, rfl⟩⟩

end UnsecuredSeqTreeExtras

end List

section SuslinFunctionalBridges

/-- Suslin functional bridge: for any functional $S$ satisfying `IsSuslinFunctional` and any
$g : \mathbb{N} \to \mathbb{N}$, $S(g) = 1$ holds if and only if `List.kleeneBrouwerLT` is
well-founded on `List.unsecuredSeqTree (fun _ (σ : List ℕ) ↦ g (Encodable.encode σ) ≠ 0) 0`. -/
theorem IsSuslinFunctional.apply_eq_one_iff_wellFoundedOn_unsecuredSeqTree
    {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S) (g : ℕ → ℕ) :
    S g = 1 ↔
      (List.unsecuredSeqTree (fun _ (σ : List ℕ) ↦ g (Encodable.encode σ) ≠ 0) 0).WellFoundedOn
        List.kleeneBrouwerLT := by
  rw [hS.apply_eq_one_iff g, ← List.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree]
  exact forall_congr' fun h ↦ exists_congr fun n ↦ by rw [← encodeNatPrefix_def]

/-- Indicator Suslin functional bridge: for any $S$ satisfying `IsSuslinFunctional` and any
$A \subseteq \mathbb{N}$, $S(\mathbf{1}_A) = 1$ holds if and only if `List.kleeneBrouwerLT` is
well-founded on `List.unsecuredSeqTree (fun _ (σ : List ℕ) ↦ Encodable.encode σ ∈ A) 0`. -/
theorem IsSuslinFunctional.apply_indicator_eq_one_iff_wellFoundedOn_unsecuredSeqTree
    {S : (ℕ → ℕ) → ℕ} (hS : IsSuslinFunctional S) (A : Set ℕ) :
    S (A.indicator 1) = 1 ↔
      (List.unsecuredSeqTree (fun _ (σ : List ℕ) ↦ Encodable.encode σ ∈ A) 0).WellFoundedOn
        List.kleeneBrouwerLT := by
  rw [hS.apply_eq_one_iff_wellFoundedOn_unsecuredSeqTree]
  have htree :
      List.unsecuredSeqTree
          (fun _ (σ : List ℕ) ↦ A.indicator (1 : ℕ → ℕ) (Encodable.encode σ) ≠ 0) 0 =
        List.unsecuredSeqTree (fun _ (σ : List ℕ) ↦ Encodable.encode σ ∈ A) 0 := by
    ext σ
    simp
  rw [htree]

/-- Canonical `suslinFunctional` characterization via unsecured-tree well-foundedness. -/
theorem suslinFunctional_eq_one_iff_wellFoundedOn_unsecuredSeqTree (g : ℕ → ℕ) :
    suslinFunctional g = 1 ↔
      (List.unsecuredSeqTree (fun _ (σ : List ℕ) ↦ g (Encodable.encode σ) ≠ 0) 0).WellFoundedOn
        List.kleeneBrouwerLT :=
  isSuslinFunctional_suslinFunctional.apply_eq_one_iff_wellFoundedOn_unsecuredSeqTree g

/-- Canonical `suslinFunctional` indicator characterization via unsecured-tree well-foundedness. -/
theorem suslinFunctional_indicator_eq_one_iff_wellFoundedOn_unsecuredSeqTree (A : Set ℕ) :
    suslinFunctional (A.indicator 1) = 1 ↔
      (List.unsecuredSeqTree (fun _ (σ : List ℕ) ↦ Encodable.encode σ ∈ A) 0).WellFoundedOn
        List.kleeneBrouwerLT :=
  isSuslinFunctional_suslinFunctional.apply_indicator_eq_one_iff_wellFoundedOn_unsecuredSeqTree A

end SuslinFunctionalBridges

section MinimalBranchPrefixes

private lemma ofFn_nat_succ_eq (f : ℕ → ℕ) (n : ℕ) :
    List.ofFn (fun i : Fin (n + 1) ↦ f i) = List.ofFn (fun i : Fin n ↦ f i) ++ [f n] := by
  rw [List.ofFn_succ_last]
  simp only [Fin.val_castSucc, Fin.val_last]

/-- A finite sequence $\sigma \in \mathrm{List}\;\mathbb{N}$ is a minimal-branch prefix for a code
set $V \subseteq \mathbb{N}$ if some $s \in V$ decodes to a proper extension of $\sigma$ and every
$s \in V$ decoding strictly below $\sigma$ under `List.kleeneBrouwerLT` extends $\sigma$. -/
def IsMinimalBranchPrefix (V : Set ℕ) (σ : List ℕ) : Prop :=
  (∃ s ∈ V, σ <+: Denumerable.ofNat (List ℕ) s ∧ Denumerable.ofNat (List ℕ) s ≠ σ) ∧
    ∀ s ∈ V, List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) s) σ →
      σ <+: Denumerable.ofNat (List ℕ) s

/-- Definitional unfolding of `IsMinimalBranchPrefix`. -/
theorem isMinimalBranchPrefix_def (V : Set ℕ) (σ : List ℕ) :
    IsMinimalBranchPrefix V σ =
      ((∃ s ∈ V, σ <+: Denumerable.ofNat (List ℕ) s ∧ Denumerable.ofNat (List ℕ) s ≠ σ) ∧
        ∀ s ∈ V, List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) s) σ →
          σ <+: Denumerable.ofNat (List ℕ) s) := rfl

/-- Logical characterization of `IsMinimalBranchPrefix`. -/
@[simp, grind =]
theorem isMinimalBranchPrefix_iff {V : Set ℕ} {σ : List ℕ} :
    IsMinimalBranchPrefix V σ ↔
      (∃ s ∈ V, σ <+: Denumerable.ofNat (List ℕ) s ∧ Denumerable.ofNat (List ℕ) s ≠ σ) ∧
        ∀ s ∈ V, List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) s) σ →
          σ <+: Denumerable.ofNat (List ℕ) s := Iff.rfl

namespace IsMinimalBranchPrefix

/-- Extracts a code $s \in V$ whose decoded sequence properly extends $\sigma$. -/
theorem exists_proper_prefix {V : Set ℕ} {σ : List ℕ} (h : IsMinimalBranchPrefix V σ) :
    ∃ s ∈ V, σ <+: Denumerable.ofNat (List ℕ) s ∧ Denumerable.ofNat (List ℕ) s ≠ σ := h.1

/-- Any $s \in V$ decoding strictly `<_KB`-below $\sigma$ extends $\sigma$. -/
theorem isPrefix_of_kleeneBrouwerLT {V : Set ℕ} {σ : List ℕ} (h : IsMinimalBranchPrefix V σ)
    {s : ℕ} (hs : s ∈ V) (hlt : List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) s) σ) :
    σ <+: Denumerable.ofNat (List ℕ) s := h.2 s hs hlt

/-- Minimal-branch prefixes for $V$ are unique at each length: $|\sigma_1| = |\sigma_2|$ implies
$\sigma_1 = \sigma_2$. -/
theorem eq_of_length_eq {V : Set ℕ} {σ₁ σ₂ : List ℕ}
    (h₁ : IsMinimalBranchPrefix V σ₁) (h₂ : IsMinimalBranchPrefix V σ₂)
    (hlen : σ₁.length = σ₂.length) : σ₁ = σ₂ := by
  rcases List.kleeneBrouwerLT_trichotomous σ₁ σ₂ with hlt | heq | hgt
  · obtain ⟨s, hsV, hpref₁, _⟩ := h₁.exists_proper_prefix
    have hpref₂ := h₂.isPrefix_of_kleeneBrouwerLT hsV
      (List.kleeneBrouwerLT_of_isPrefix_of_length_eq hpref₁ hlt hlen)
    exact (List.prefix_or_prefix_of_prefix hpref₁ hpref₂).elim (fun h ↦ h.eq_of_length hlen)
      (fun h ↦ (h.eq_of_length hlen.symm).symm)
  · exact heq
  · obtain ⟨s, hsV, hpref₂, _⟩ := h₂.exists_proper_prefix
    have hpref₁ := h₁.isPrefix_of_kleeneBrouwerLT hsV
      (List.kleeneBrouwerLT_of_isPrefix_of_length_eq hpref₂ hgt hlen.symm)
    exact (List.prefix_or_prefix_of_prefix hpref₁ hpref₂).elim (fun h ↦ h.eq_of_length hlen)
      (fun h ↦ (h.eq_of_length hlen.symm).symm)

/-- Prefix-closure of `IsMinimalBranchPrefix`: if $\tau <+: \sigma$ and $\sigma$ is a minimal-branch
prefix for $V$, then $\tau$ is a minimal-branch prefix for $V$. -/
theorem of_isPrefix {V : Set ℕ} {τ σ : List ℕ} (hσ : IsMinimalBranchPrefix V σ)
    (hτ : τ <+: σ) : IsMinimalBranchPrefix V τ := by
  obtain ⟨s₀, hs₀V, hpref₀, hne₀⟩ := hσ.exists_proper_prefix
  refine ⟨⟨s₀, hs₀V, hτ.trans hpref₀, fun heq ↦ ?_⟩, fun s hsV hlt ↦ ?_⟩
  · rw [heq] at hpref₀ hne₀
    exact hne₀ (hτ.eq_of_length (le_antisymm hτ.length_le hpref₀.length_le))
  · by_contra hnot
    exact hnot (hτ.trans (hσ.isPrefix_of_kleeneBrouwerLT hsV
      (List.kleeneBrouwerLT_of_not_isPrefix_of_isPrefix hlt hnot hτ)))

/-- If $\sigma \mathbin{+\!+} [a]$ is a minimal-branch prefix for $V$, then $\sigma$ is a
minimal-branch prefix for $V$. -/
theorem of_append_singleton {V : Set ℕ} {σ : List ℕ} {a : ℕ}
    (h : IsMinimalBranchPrefix V (σ ++ [a])) : IsMinimalBranchPrefix V σ :=
  h.of_isPrefix ⟨[a], rfl⟩

end IsMinimalBranchPrefix

/-- Concrete witness: $[]$ is a minimal-branch prefix for `Set.univ`. -/
theorem isMinimalBranchPrefix_univ_nil : IsMinimalBranchPrefix Set.univ [] :=
  ⟨⟨Encodable.encode ([0] : List ℕ), Set.mem_univ _, List.nil_prefix, by simp⟩,
    fun _ _ _ ↦ List.nil_prefix⟩

/-- Concrete witness: $[0]$ is a minimal-branch prefix for
$\{\ulcorner [0, 0] \urcorner, \ulcorner [1] \urcorner\}$. -/
theorem isMinimalBranchPrefix_pair_singleton_zero :
    IsMinimalBranchPrefix {Encodable.encode ([0, 0] : List ℕ), Encodable.encode ([1] : List ℕ)}
      [0] := by
  refine ⟨⟨Encodable.encode ([0, 0] : List ℕ), Set.mem_insert _ _,
    ⟨[0], by simp⟩, by simp⟩, fun s hs hlt ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hs with rfl | hs₁
  · exact ⟨[0], by simp⟩
  · rw [Set.mem_singleton_iff.mp hs₁, Denumerable.ofNat_encode] at hlt
    simp at hlt

/-- No finite sequence $\sigma$ is a minimal-branch prefix for $\emptyset$. -/
theorem not_isMinimalBranchPrefix_empty (σ : List ℕ) : ¬ IsMinimalBranchPrefix ∅ σ :=
  fun ⟨⟨_, hs, _⟩, _⟩ ↦ hs

/-- No finite sequence $\sigma$ is a minimal-branch prefix for $\{0\}$, since code $0$ decodes to
$[]$. -/
theorem not_isMinimalBranchPrefix_singleton_zero (σ : List ℕ) : ¬ IsMinimalBranchPrefix {0} σ := by
  rintro ⟨⟨s, hs, hpref, hne⟩, _⟩
  rw [Set.mem_singleton_iff.mp hs, Denumerable.list_ofNat_zero] at hpref hne
  exact hne (List.prefix_nil.mp hpref).symm

/-- Nontrivial positive witness for `IsMinimalBranchPrefix`. -/
theorem exists_nontrivial_isMinimalBranchPrefix :
    ∃ (V : Set ℕ) (σ : List ℕ), V.Nontrivial ∧ σ ≠ [] ∧ IsMinimalBranchPrefix V σ :=
  ⟨{Encodable.encode ([0, 0] : List ℕ), Encodable.encode ([1] : List ℕ)}, [0],
    ⟨_, Set.mem_insert _ _, _, Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩,
    List.cons_ne_nil 0 [], isMinimalBranchPrefix_pair_singleton_zero⟩

/-- Nontrivial negative witness for `IsMinimalBranchPrefix`. -/
theorem exists_nontrivial_not_isMinimalBranchPrefix :
    ∃ (V : Set ℕ) (σ : List ℕ), V.Nontrivial ∧ ¬ IsMinimalBranchPrefix V σ := by
  refine ⟨{Encodable.encode ([0, 0] : List ℕ), Encodable.encode ([1] : List ℕ)}, [1],
    ⟨_, Set.mem_insert _ _, _, Set.mem_insert_of_mem _ (Set.mem_singleton _), by simp⟩, ?_⟩
  rintro ⟨⟨s, hs, hpref, hne⟩, _⟩
  rcases Set.mem_insert_iff.mp hs with rfl | hs₁
  · rw [Denumerable.ofNat_encode] at hpref; simp at hpref
  · rw [Set.mem_singleton_iff.mp hs₁, Denumerable.ofNat_encode] at hne; exact hne rfl

/-- If $V \subseteq \mathbb{N}$ is nonempty and has no `<_KB`-minimal decoded sequence, then $[]$ is
a minimal-branch prefix for $V$. -/
theorem isMinimalBranchPrefix_nil_of_no_kb_min {V : Set ℕ} (hV : V.Nonempty)
    (hno_min : ∀ s ∈ V, ∃ t ∈ V,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s)) :
    IsMinimalBranchPrefix V [] := by
  obtain ⟨s₀, hs₀⟩ := hV
  obtain ⟨s₁, hs₁, hlt⟩ := hno_min s₀ hs₀
  refine ⟨⟨s₁, hs₁, List.nil_prefix, fun hnil ↦ ?_⟩, fun _ _ _ ↦ List.nil_prefix⟩
  rw [hnil] at hlt
  exact List.not_kleeneBrouwerLT_nil _ hlt

namespace IsMinimalBranchPrefix

/-- Under absence of `<_KB`-minimal decoded sequences in $V$, if $\sigma \mathbin{+\!+} [a]$ is a
prefix of some decoded element of $V$, then some $b \le a$ makes $\sigma \mathbin{+\!+} [b]$ a
proper prefix of a decoded element of $V$. -/
theorem exists_le_proper_prefix_of_no_kb_min {V : Set ℕ} {σ : List ℕ}
    (hσ : IsMinimalBranchPrefix V σ)
    (hno_min : ∀ s ∈ V, ∃ t ∈ V,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s))
    {a : ℕ} {s : ℕ} (hsV : s ∈ V) (hpref : σ ++ [a] <+: Denumerable.ofNat (List ℕ) s) :
    ∃ b ≤ a, ∃ t ∈ V,
      σ ++ [b] <+: Denumerable.ofNat (List ℕ) t ∧ Denumerable.ofNat (List ℕ) t ≠ σ ++ [b] := by
  induction a using Nat.strong_induction_on generalizing s with
  | ind a ih =>
    by_cases hne : Denumerable.ofNat (List ℕ) s ≠ σ ++ [a]
    · exact ⟨a, le_rfl, s, hsV, hpref, hne⟩
    · push Not at hne
      obtain ⟨t, htV, hlt⟩ := hno_min s hsV
      rw [hne] at hlt
      have ht_pref : σ <+: Denumerable.ofNat (List ℕ) t :=
        hσ.isPrefix_of_kleeneBrouwerLT htV
          (List.kleeneBrouwerLT_trans hlt (List.kleeneBrouwerLT_append_singleton σ a))
      rcases ht_pref with ⟨u, hu⟩
      rw [← hu, List.kleeneBrouwerLT_append_left_iff] at hlt
      cases u with
      | nil => exact False.elim hlt
      | cons d u' =>
        rw [List.kleeneBrouwerLT_cons_cons] at hlt
        have hd_pref : σ ++ [d] <+: Denumerable.ofNat (List ℕ) t :=
          ⟨u', by rw [← hu, List.append_assoc]; rfl⟩
        rcases hlt with hda | ⟨rfl, hu'⟩
        · obtain ⟨b, hbd, t', ht'V, hp', hne'⟩ := ih d hda htV hd_pref
          exact ⟨b, hbd.trans hda.le, t', ht'V, hp', hne'⟩
        · refine ⟨d, le_rfl, t, htV, hd_pref, fun heq ↦ ?_⟩
          rw [← hu] at heq
          have hu'_nil : u' = [] := by
            have hcons : d :: u' = [d] := List.append_cancel_left heq
            simpa using hcons
          exact List.kleeneBrouwerLT_nil_right_iff.mp hu' hu'_nil

/-- One-step unique extension: if $V$ has no `<_KB`-minimal decoded sequence and $\sigma$ is a
minimal-branch prefix for $V$, there exists a unique $a \in \mathbb{N}$ such that
$\sigma \mathbin{+\!+} [a]$ is a minimal-branch prefix for $V$. -/
theorem existsUnique_append_singleton_of_no_kb_min {V : Set ℕ} {σ : List ℕ}
    (hσ : IsMinimalBranchPrefix V σ)
    (hno_min : ∀ s ∈ V, ∃ t ∈ V,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s)) :
    ∃! a : ℕ, IsMinimalBranchPrefix V (σ ++ [a]) := by
  classical
  obtain ⟨s₀, hs₀V, ⟨u₀, hu₀⟩, hne₀⟩ := hσ.exists_proper_prefix
  cases u₀ with
  | nil => exact False.elim (hne₀ (by simpa using hu₀.symm))
  | cons c w =>
    have hc_pref : σ ++ [c] <+: Denumerable.ofNat (List ℕ) s₀ :=
      ⟨w, by rw [← hu₀, List.append_assoc]; rfl⟩
    have hex_prop : ∃ a : ℕ, ∃ t ∈ V,
        σ ++ [a] <+: Denumerable.ofNat (List ℕ) t ∧ Denumerable.ofNat (List ℕ) t ≠ σ ++ [a] := by
      obtain ⟨b, _, t, htV, hp, hne⟩ := hσ.exists_le_proper_prefix_of_no_kb_min hno_min hs₀V hc_pref
      exact ⟨b, t, htV, hp, hne⟩
    let a₀ := Nat.find hex_prop
    have ha₀_min : IsMinimalBranchPrefix V (σ ++ [a₀]) := by
      refine ⟨Nat.find_spec hex_prop, fun s hsV hlt ↦ ?_⟩
      have hs_pref : σ <+: Denumerable.ofNat (List ℕ) s :=
        hσ.isPrefix_of_kleeneBrouwerLT hsV
          (List.kleeneBrouwerLT_trans hlt (List.kleeneBrouwerLT_append_singleton σ a₀))
      rcases hs_pref with ⟨u, hu⟩
      rw [← hu, List.kleeneBrouwerLT_append_left_iff] at hlt
      cases u with
      | nil => exact False.elim hlt
      | cons b u' =>
        rw [List.kleeneBrouwerLT_cons_cons] at hlt
        have hb_pref : σ ++ [b] <+: Denumerable.ofNat (List ℕ) s :=
          ⟨u', by rw [← hu, List.append_assoc]; rfl⟩
        rcases hlt with hba₀ | ⟨rfl, _⟩
        · obtain ⟨b', hb'b, t, htV, hp, hne⟩ :=
            hσ.exists_le_proper_prefix_of_no_kb_min hno_min hsV hb_pref
          exact False.elim (Nat.find_min hex_prop (lt_of_le_of_lt hb'b hba₀) ⟨t, htV, hp, hne⟩)
        · exact hb_pref
    refine ⟨a₀, ha₀_min, fun a₁ ha₁ ↦ ?_⟩
    have heq := ha₁.eq_of_length_eq ha₀_min (by simp)
    simpa using List.append_inj_right' heq rfl

/-- One-step existence: if $V$ has no `<_KB`-minimal decoded sequence and $\sigma$ is a
minimal-branch prefix for $V$, some $a \in \mathbb{N}$ makes $\sigma \mathbin{+\!+} [a]$ a
minimal-branch prefix for $V$. -/
theorem exists_append_singleton_of_no_kb_min {V : Set ℕ} {σ : List ℕ}
    (hσ : IsMinimalBranchPrefix V σ)
    (hno_min : ∀ s ∈ V, ∃ t ∈ V,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s)) :
    ∃ a : ℕ, IsMinimalBranchPrefix V (σ ++ [a]) :=
  (hσ.existsUnique_append_singleton_of_no_kb_min hno_min).exists

end IsMinimalBranchPrefix

/-- The canonical leftmost infinite branch extracted from minimal-branch prefixes of $V \subseteq
\mathbb{N}$, sending $n$ to the unique entry $a$ with `IsMinimalBranchPrefix V (τ ++ [a])` at
$|\tau| = n$ when one exists and to $0$ otherwise. -/
noncomputable def minimalBranch (V : Set ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ a : ℕ, ∃ τ : List ℕ, τ.length = n ∧ IsMinimalBranchPrefix V (τ ++ [a]) then
    Classical.choose h
  else 0

/-- Definitional unfolding of `minimalBranch`. -/
theorem minimalBranch_def (V : Set ℕ) (n : ℕ) :
    minimalBranch V n =
      @dite ℕ (∃ a : ℕ, ∃ τ : List ℕ, τ.length = n ∧ IsMinimalBranchPrefix V (τ ++ [a]))
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0) := rfl

/-- If $|\tau| = n$ and $\tau \mathbin{+\!+} [a]$ is a minimal-branch prefix for $V$, then
`minimalBranch V n = a`. -/
theorem minimalBranch_eq_of_isMinimalBranchPrefix {V : Set ℕ} {τ : List ℕ} {n a : ℕ}
    (hlen : τ.length = n) (h : IsMinimalBranchPrefix V (τ ++ [a])) :
    minimalBranch V n = a := by
  have hex : ∃ a' : ℕ, ∃ τ' : List ℕ, τ'.length = n ∧ IsMinimalBranchPrefix V (τ' ++ [a']) :=
    ⟨a, τ, hlen, h⟩
  rw [minimalBranch_def, dite_eq_left hex]
  obtain ⟨τ', hlen', h'⟩ := Classical.choose_spec hex
  have heq := h'.eq_of_length_eq h (by simp [hlen, hlen'])
  simpa using List.append_inj_right' heq rfl

/-- If $V$ is nonempty and has no `<_KB`-minimal decoded sequence, every finite prefix of
`minimalBranch V` is a minimal-branch prefix for $V$. -/
theorem isMinimalBranchPrefix_ofFn_minimalBranch {V : Set ℕ} (hV : V.Nonempty)
    (hno_min : ∀ s ∈ V, ∃ t ∈ V,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s))
    (n : ℕ) : IsMinimalBranchPrefix V (List.ofFn (fun i : Fin n ↦ minimalBranch V i)) := by
  induction n with
  | zero => exact isMinimalBranchPrefix_nil_of_no_kb_min hV hno_min
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih.exists_append_singleton_of_no_kb_min hno_min
    have hmn : minimalBranch V n = a :=
      minimalBranch_eq_of_isMinimalBranchPrefix (List.length_ofFn (f := fun i : Fin n ↦ _)) ha
    rw [ofFn_nat_succ_eq, hmn]
    exact ha

/-- Graph characterization of `minimalBranch V` when $V$ is nonempty with no `<_KB`-minimal decoded
sequence: `minimalBranch V n = a` iff some length-$n$ list $\tau$ makes $\tau \mathbin{+\!+} [a]$ a
minimal-branch prefix for $V$. -/
theorem minimalBranch_eq_iff_of_no_kb_min {V : Set ℕ} (hV : V.Nonempty)
    (hno_min : ∀ s ∈ V, ∃ t ∈ V,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s))
    {n a : ℕ} :
    minimalBranch V n = a ↔
      ∃ τ : List ℕ, τ.length = n ∧ IsMinimalBranchPrefix V (τ ++ [a]) := by
  constructor
  · rintro rfl
    refine ⟨List.ofFn (fun i : Fin n ↦ minimalBranch V i), List.length_ofFn, ?_⟩
    rw [← ofFn_nat_succ_eq]
    exact isMinimalBranchPrefix_ofFn_minimalBranch hV hno_min (n + 1)
  · rintro ⟨τ, hlen, h⟩
    exact minimalBranch_eq_of_isMinimalBranchPrefix hlen h

/-- When $V$ is nonempty and has no `<_KB`-minimal decoded sequence, every finite prefix of
`minimalBranch V` properly extends to the decoded sequence of some $s \in V$. -/
theorem exists_mem_isPrefix_ofFn_minimalBranch {V : Set ℕ} (hV : V.Nonempty)
    (hno_min : ∀ s ∈ V, ∃ t ∈ V,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s))
    (n : ℕ) :
    ∃ s ∈ V, List.ofFn (fun i : Fin n ↦ minimalBranch V i) <+: Denumerable.ofNat (List ℕ) s ∧
      Denumerable.ofNat (List ℕ) s ≠ List.ofFn (fun i : Fin n ↦ minimalBranch V i) :=
  (isMinimalBranchPrefix_ofFn_minimalBranch hV hno_min n).exists_proper_prefix

end MinimalBranchPrefixes

section CodedUnsecuredKBRel

/-- The coded unsecured-tree Kleene–Brouwer binary relation on $\mathbb{N}$:
$s \prec_{\mathrm{KB}}^{\theta, x} t$ holds when both decoded sequences lie in
`List.unsecuredSeqTree θ x` and $\mathrm{dec}(s) <_{\mathrm{KB}} \mathrm{dec}(t)$. -/
def codedUnsecuredKBRel (θ : ℕ → List ℕ → Prop) (x : ℕ) (s t : ℕ) : Prop :=
  Denumerable.ofNat (List ℕ) s ∈ List.unsecuredSeqTree θ x ∧
    Denumerable.ofNat (List ℕ) t ∈ List.unsecuredSeqTree θ x ∧
    List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) s) (Denumerable.ofNat (List ℕ) t)

/-- Definitional unfolding of `codedUnsecuredKBRel`. -/
theorem codedUnsecuredKBRel_def (θ : ℕ → List ℕ → Prop) (x s t : ℕ) :
    codedUnsecuredKBRel θ x s t =
      (Denumerable.ofNat (List ℕ) s ∈ List.unsecuredSeqTree θ x ∧
        Denumerable.ofNat (List ℕ) t ∈ List.unsecuredSeqTree θ x ∧
        List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) s) (Denumerable.ofNat (List ℕ) t)) := rfl

/-- Logical characterization of `codedUnsecuredKBRel`. -/
@[simp, grind =]
theorem codedUnsecuredKBRel_iff {θ : ℕ → List ℕ → Prop} {x s t : ℕ} :
    codedUnsecuredKBRel θ x s t ↔
      Denumerable.ofNat (List ℕ) s ∈ List.unsecuredSeqTree θ x ∧
        Denumerable.ofNat (List ℕ) t ∈ List.unsecuredSeqTree θ x ∧
        List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) s) (Denumerable.ofNat (List ℕ) t) :=
  Iff.rfl

/-- Irreflexivity of `codedUnsecuredKBRel θ x`. -/
theorem codedUnsecuredKBRel_irrefl (θ : ℕ → List ℕ → Prop) (x s : ℕ) :
    ¬ codedUnsecuredKBRel θ x s s :=
  fun h ↦ List.kleeneBrouwerLT_irrefl _ h.2.2

/-- Transitivity of `codedUnsecuredKBRel θ x`. -/
theorem codedUnsecuredKBRel_trans {θ : ℕ → List ℕ → Prop} {x r s t : ℕ}
    (h₁ : codedUnsecuredKBRel θ x r s) (h₂ : codedUnsecuredKBRel θ x s t) :
    codedUnsecuredKBRel θ x r t :=
  ⟨h₁.1, h₂.2.1, List.kleeneBrouwerLT_trans h₁.2.2 h₂.2.2⟩

/-- Asymmetry of `codedUnsecuredKBRel θ x`. -/
theorem codedUnsecuredKBRel_asymm {θ : ℕ → List ℕ → Prop} {x s t : ℕ}
    (h : codedUnsecuredKBRel θ x s t) : ¬ codedUnsecuredKBRel θ x t s :=
  fun h' ↦ codedUnsecuredKBRel_irrefl θ x s (codedUnsecuredKBRel_trans h h')

/-- Antitonicity of `codedUnsecuredKBRel` in the securing relation $\theta$. -/
theorem codedUnsecuredKBRel_anti {θ₁ θ₂ : ℕ → List ℕ → Prop} {x s t : ℕ}
    (h : ∀ σ : List ℕ, θ₁ x σ → θ₂ x σ) (hst : codedUnsecuredKBRel θ₂ x s t) :
    codedUnsecuredKBRel θ₁ x s t :=
  ⟨List.unsecuredSeqTree_anti h hst.1, List.unsecuredSeqTree_anti h hst.2.1, hst.2.2⟩

/-- If $f : \mathbb{N} \to \mathbb{N}$ avoids $\theta(x, -)$ along all prefixes, then
$\overline{f}(n + 1)$ precedes $\overline{f}n$ under `codedUnsecuredKBRel θ x` for every $n$. -/
theorem codedUnsecuredKBRel_encodeNatPrefix_succ {θ : ℕ → List ℕ → Prop} {x : ℕ} {f : ℕ → ℕ}
    (hf : ∀ m : ℕ, ¬ θ x (List.ofFn (fun i : Fin m ↦ f i))) (n : ℕ) :
    codedUnsecuredKBRel θ x (encodeNatPrefix f (n + 1)) (encodeNatPrefix f n) := by
  have hmem : ∀ k : ℕ, List.ofFn (fun i : Fin k ↦ f i) ∈ List.unsecuredSeqTree θ x := by
    intro k
    rw [List.mem_unsecuredSeqTree_iff]
    intro m hm
    rw [List.length_ofFn] at hm
    rw [List.take_ofFn_of_le f hm]
    exact hf m
  rw [codedUnsecuredKBRel_iff, ofNat_encodeNatPrefix, ofNat_encodeNatPrefix]
  refine ⟨hmem (n + 1), hmem n, ?_⟩
  rw [List.ofFn_succ_last]
  simp only [Fin.val_castSucc, Fin.val_last]
  exact List.kleeneBrouwerLT_append_singleton _ (f n)

/-- At $\theta = \bot$, `codedUnsecuredKBRel` holds on $(\overline{f}(n + 1), \overline{f}n)$ for
all $x$, $f$, and $n$. -/
theorem codedUnsecuredKBRel_false_encodeNatPrefix_succ (x : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    codedUnsecuredKBRel (fun _ _ ↦ False) x (encodeNatPrefix f (n + 1)) (encodeNatPrefix f n) :=
  codedUnsecuredKBRel_encodeNatPrefix_succ (fun _ h ↦ h) n

/-- At $\theta = \top$, `codedUnsecuredKBRel` never holds. -/
theorem not_codedUnsecuredKBRel_true (x s t : ℕ) :
    ¬ codedUnsecuredKBRel (fun _ _ ↦ True) x s t := by
  intro h
  have hs := h.1
  rw [List.unsecuredSeqTree_true] at hs
  exact hs

/-- Downward model-relativized Simpson normal form: if `codedUnsecuredKBRel θ x` is well-founded
relative to $\mathcal{M}$ and the prefix-code range of $f : \mathbb{N} \to \mathbb{N}$ belongs to
$\mathcal{M}$, then $\exists n : \mathbb{N},\; \theta(x, f \upharpoonright n)$. -/
theorem exists_prefix_of_isRelWellFounded_codedUnsecuredKBRel {M : Set (Set ℕ)}
    {θ : ℕ → List ℕ → Prop} {x : ℕ}
    (hwf : IsRelWellFounded M (codedUnsecuredKBRel θ x)) {f : ℕ → ℕ}
    (hrange : Set.range (encodeNatPrefix f) ∈ M) :
    ∃ n : ℕ, θ x (List.ofFn (fun i : Fin n ↦ f i)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ :=
    hwf.exists_minimal hrange ⟨encodeNatPrefix f 0, 0, rfl⟩
  exact hmin (encodeNatPrefix f (n + 1)) ⟨n + 1, rfl⟩
    (codedUnsecuredKBRel_encodeNatPrefix_succ hnot n)

/-- Upward model-relativized Simpson normal form: if `minimalBranch V` lies in $C$ for every
nonempty $V \in \mathcal{M}$ without a `<_KB`-minimal decoded sequence, and if every $f \in C$ hits
$\theta(x, -)$ at some prefix length, then `codedUnsecuredKBRel θ x` is well-founded relative to
$\mathcal{M}$. -/
theorem isRelWellFounded_codedUnsecuredKBRel_of_minimalBranch_mem {M : Set (Set ℕ)}
    {C : Set (ℕ → ℕ)} {θ : ℕ → List ℕ → Prop} {x : ℕ}
    (hbranch : ∀ V ∈ M, V.Nonempty →
      (∀ s ∈ V, ∃ t ∈ V,
        List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s)) →
      minimalBranch V ∈ C)
    (hsec : ∀ f ∈ C, ∃ n : ℕ, θ x (List.ofFn (fun i : Fin n ↦ f i))) :
    IsRelWellFounded M (codedUnsecuredKBRel θ x) := by
  rw [isRelWellFounded_iff]
  intro U hUM hU
  by_contra hno_min
  push Not at hno_min
  have hU_unsec : ∀ s ∈ U, Denumerable.ofNat (List ℕ) s ∈ List.unsecuredSeqTree θ x := fun s hs ↦
    let ⟨_, _, hts⟩ := hno_min s hs; hts.2.1
  have hU_kb : ∀ s ∈ U, ∃ t ∈ U,
      List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s) :=
    fun s hs ↦ let ⟨t, htU, hts⟩ := hno_min s hs; ⟨t, htU, hts.2.2⟩
  obtain ⟨n, hn⟩ := hsec (minimalBranch U) (hbranch U hUM hU hU_kb)
  obtain ⟨s, hsU, hpref, _⟩ := exists_mem_isPrefix_ofFn_minimalBranch hU hU_kb n
  have hmem := List.mem_unsecuredSeqTree_of_isPrefix hpref (hU_unsec s hsU)
  have hnot := (List.mem_unsecuredSeqTree_iff.mp hmem) n (by simp)
  rw [List.take_ofFn_of_le _ le_rfl] at hnot
  exact hnot hn

/-- Two-way model-relativized Simpson normal-form theorem over a class $C \subseteq
\mathbb{N}^{\mathbb{N}}$ closed under prefix-code ranges in $\mathcal{M}$ and `minimalBranch` of
ill-founded sets in $\mathcal{M}$. -/
theorem forall_mem_exists_prefix_iff_isRelWellFounded_codedUnsecuredKBRel {M : Set (Set ℕ)}
    {C : Set (ℕ → ℕ)} {θ : ℕ → List ℕ → Prop} {x : ℕ}
    (hrange : ∀ f ∈ C, Set.range (encodeNatPrefix f) ∈ M)
    (hbranch : ∀ V ∈ M, V.Nonempty →
      (∀ s ∈ V, ∃ t ∈ V,
        List.kleeneBrouwerLT (Denumerable.ofNat (List ℕ) t) (Denumerable.ofNat (List ℕ) s)) →
      minimalBranch V ∈ C) :
    (∀ f ∈ C, ∃ n : ℕ, θ x (List.ofFn (fun i : Fin n ↦ f i))) ↔
      IsRelWellFounded M (codedUnsecuredKBRel θ x) :=
  ⟨isRelWellFounded_codedUnsecuredKBRel_of_minimalBranch_mem hbranch,
    fun hwf f hfC ↦ exists_prefix_of_isRelWellFounded_codedUnsecuredKBRel hwf (hrange f hfC)⟩

/-- Over `Set.univ`, relative well-foundedness of `codedUnsecuredKBRel θ x` is equivalent to
$\forall f : \mathbb{N} \to \mathbb{N},\; \exists n,\; \theta(x, f \upharpoonright n)$. -/
theorem isRelWellFounded_univ_codedUnsecuredKBRel_iff {θ : ℕ → List ℕ → Prop} {x : ℕ} :
    IsRelWellFounded Set.univ (codedUnsecuredKBRel θ x) ↔
      ∀ f : ℕ → ℕ, ∃ n : ℕ, θ x (List.ofFn (fun i : Fin n ↦ f i)) := by
  simpa using (forall_mem_exists_prefix_iff_isRelWellFounded_codedUnsecuredKBRel
    (M := Set.univ) (C := Set.univ) (θ := θ) (x := x)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ _ _ ↦ Set.mem_univ _)).symm

/-- Standard `WellFounded`ness of `codedUnsecuredKBRel θ x` is equivalent to
$\forall f : \mathbb{N} \to \mathbb{N},\; \exists n,\; \theta(x, f \upharpoonright n)$. -/
theorem wellFounded_codedUnsecuredKBRel_iff {θ : ℕ → List ℕ → Prop} {x : ℕ} :
    WellFounded (codedUnsecuredKBRel θ x) ↔
      ∀ f : ℕ → ℕ, ∃ n : ℕ, θ x (List.ofFn (fun i : Fin n ↦ f i)) :=
  isRelWellFounded_univ_iff_wellFounded.symm.trans isRelWellFounded_univ_codedUnsecuredKBRel_iff

end CodedUnsecuredKBRel
