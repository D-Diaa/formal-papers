module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Cryptography.LinearHashSmoothing.Distances
public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Non-Linear Function Computation Broadcast and Modified Rook's Graph

This module defines the rook's graph `SimpleGraph.rookGraph`, the $f_1 f_2$-modified rook's graph
`SimpleGraph.modifiedRookGraph`, pairwise and $K$-user function compatibility
(`InformationTheory.AreCompatiblePair` and `InformationTheory.AreCompatibleDemands`), and the
Non-Linear Function Computation Broadcast (NFCB) model (`InformationTheory.NFCBNetwork`), block
coding schemes (`InformationTheory.NFCBCode`), finite-blocklength optimal rates
$R_{n,\varepsilon}^*$ and $R_{n,0}^*$, and asymptotic optimal rates $R^*$ and $R_0^*$, together
with exact characterizations of $R^*$ and $R_0^*$ in terms of $R_{n,\varepsilon}^*$ and
$R_{n,0}^*$.

## Main declarations

- `SimpleGraph.rookGraph`, `SimpleGraph.rookGraph_def`, `SimpleGraph.rookGraph_adj`: rook's graph
  on a product $X_1 \times X_2$.
- `SimpleGraph.modifiedRookGraph`, `SimpleGraph.modifiedRookGraph_def`,
  `SimpleGraph.modifiedRookGraph_adj`, `SimpleGraph.modifiedRookGraph_le_rookGraph`: the
  $f_1 f_2$-modified rook's graph on $X_1 \times X_2$.
- `InformationTheory.AreCompatiblePair`, `InformationTheory.areCompatiblePair_def`,
  `InformationTheory.areCompatiblePair_iff`,
  `InformationTheory.areCompatiblePair_iff_exists_codomain`,
  `InformationTheory.areCompatiblePair_iff_pointwise`, `InformationTheory.areCompatiblePair_self`:
  two-receiver function compatibility.
- `InformationTheory.AreCompatibleDemands`, `InformationTheory.areCompatibleDemands_def`,
  `InformationTheory.areCompatibleDemands_iff`,
  `InformationTheory.areCompatibleDemands_two_iff_areCompatiblePair`: general $K$-receiver
  compatibility and its equivalence with `AreCompatiblePair` for $K = 2$.
- `InformationTheory.NFCBNetwork`, `InformationTheory.NFCBNetwork.sideInfo`,
  `InformationTheory.NFCBNetwork.blockSourcePMF`, `InformationTheory.NFCBNetwork.blockSideInfo`,
  `InformationTheory.NFCBNetwork.blockDemand`: the $K$-receiver, $N$-source NFCB model.
- `InformationTheory.NFCBCode`, `InformationTheory.NFCBCode.estimate`,
  `InformationTheory.NFCBCode.errorEvent`, `InformationTheory.NFCBCode.blockErrorProb`,
  `InformationTheory.NFCBCode.IsEpsScheme`, `InformationTheory.NFCBCode.IsZeroError`,
  `InformationTheory.NFCBCode.codeRate`, `InformationTheory.NFCBCode.identity`,
  `InformationTheory.NFCBCode.canonicalize`: block codes, error probability, base-$q$ rate,
  identity code, and canonical message-space reduction.
- `InformationTheory.NFCBNetwork.minBlockRate`,
  `InformationTheory.NFCBNetwork.minZeroErrorBlockRate`,
  `InformationTheory.NFCBNetwork.IsAchievableRate`, `InformationTheory.NFCBNetwork.optimalRate`,
  `InformationTheory.NFCBNetwork.IsZeroErrorAchievableRate`,
  `InformationTheory.NFCBNetwork.optimalZeroErrorRate`: finite-blocklength and asymptotic optimal
  computation broadcast rates.
- `InformationTheory.NFCBNetwork.optimalRate_eq_sSup_limsup_minBlockRate`,
  `InformationTheory.NFCBNetwork.optimalZeroErrorRate_eq_limsup_minZeroErrorBlockRate`: exact
  asymptotic characterizations of $R^*$ and $R_0^*$ via $R_{n,\varepsilon}^*$ and $R_{n,0}^*$.
- `InformationTheory.xorBroadcastNetwork`, `InformationTheory.xorBroadcastCode`,
  `InformationTheory.exists_xorBroadcast_witness`: concrete binary XOR broadcast witness.
-/

public section

open scoped BigOperators ENNReal NNReal
open PaperLib.InformationTheory (mutualInfoRVBase mutualInfoRVBase_def)
open MeasureTheory ProbabilityTheory Set Filter

/-! ### Rook's graph and modified rook's graph -/

namespace SimpleGraph

universe u v w₁ w₂

/-- The rook's graph on a product `X₁ × X₂`: two distinct pairs are adjacent iff they share a
first or second coordinate. -/
def rookGraph (X₁ : Type u) (X₂ : Type v) : SimpleGraph (X₁ × X₂) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `rookGraph`. -/
theorem rookGraph_def (X₁ : Type u) (X₂ : Type v) :
    rookGraph X₁ X₂ =
      { Adj := fun p q ↦ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `rookGraph`. -/
@[simp] theorem rookGraph_adj {X₁ : Type u} {X₂ : Type v} {p q : X₁ × X₂} :
    (rookGraph X₁ X₂).Adj p q ↔ p ≠ q ∧ (p.1 = q.1 ∨ p.2 = q.2) := by rfl

/-- The `(f₁, f₂)`-modified rook's graph on `X₁ × X₂`: two pairs are adjacent iff they agree in
the first coordinate while differing under `f₁`, or agree in the second coordinate while differing
under `f₂`. -/
def modifiedRookGraph {X₁ : Type u} {X₂ : Type v} {Y₁ : Type w₁} {Y₂ : Type w₂}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) : SimpleGraph (X₁ × X₂) where
  Adj p q := (p.1 = q.1 ∧ f₁ p ≠ f₁ q) ∨ (p.2 = q.2 ∧ f₂ p ≠ f₂ q)
  symm := ⟨fun _ _ h ↦ h.imp (fun h₁ ↦ ⟨h₁.1.symm, h₁.2.symm⟩) (fun h₂ ↦ ⟨h₂.1.symm, h₂.2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h₁ ↦ h₁.2 rfl) (fun h₂ ↦ h₂.2 rfl)⟩

/-- Definitional unfolding of `modifiedRookGraph`. -/
theorem modifiedRookGraph_def {X₁ : Type u} {X₂ : Type v} {Y₁ : Type w₁} {Y₂ : Type w₂}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) :
    modifiedRookGraph f₁ f₂ =
      { Adj := fun p q ↦ (p.1 = q.1 ∧ f₁ p ≠ f₁ q) ∨ (p.2 = q.2 ∧ f₂ p ≠ f₂ q)
        symm := ⟨fun _ _ h ↦
          h.imp (fun h₁ ↦ ⟨h₁.1.symm, h₁.2.symm⟩) (fun h₂ ↦ ⟨h₂.1.symm, h₂.2.symm⟩)⟩
        loopless := ⟨fun _ h ↦ h.elim (fun h₁ ↦ h₁.2 rfl) (fun h₂ ↦ h₂.2 rfl)⟩ } := by rfl

/-- Adjacency characterization for `modifiedRookGraph`. -/
@[simp] theorem modifiedRookGraph_adj {X₁ : Type u} {X₂ : Type v} {Y₁ : Type w₁} {Y₂ : Type w₂}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) {p q : X₁ × X₂} :
    (modifiedRookGraph f₁ f₂).Adj p q ↔
      (p.1 = q.1 ∧ f₁ p ≠ f₁ q) ∨ (p.2 = q.2 ∧ f₂ p ≠ f₂ q) := by rfl

/-- Every modified rook's graph is a spanning subgraph of the rook's graph. -/
theorem modifiedRookGraph_le_rookGraph {X₁ : Type u} {X₂ : Type v} {Y₁ : Type w₁} {Y₂ : Type w₂}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) :
    modifiedRookGraph f₁ f₂ ≤ rookGraph X₁ X₂ := by
  intro p q h
  rcases h with ⟨h₁, hf₁⟩ | ⟨h₂, hf₂⟩
  · exact ⟨fun hpq ↦ hf₁ (congrArg f₁ hpq), Or.inl h₁⟩
  · exact ⟨fun hpq ↦ hf₂ (congrArg f₂ hpq), Or.inr h₂⟩

end SimpleGraph

/-! ### Pairwise and multi-user compatible functions -/

namespace InformationTheory

universe u v w

private lemma choose_mem_range_congr {X : Type*} {Y : Type*} (f : X → Y) {x₁ x₂ : X}
    (h : f x₁ = f x₂) :
    Classical.choose (Set.mem_range_self (f := f) x₁) =
      Classical.choose (Set.mem_range_self (f := f) x₂) := by
  have heq : (⟨f x₁, Set.mem_range_self x₁⟩ : Set.range f) =
      ⟨f x₂, Set.mem_range_self x₂⟩ := Subtype.ext h
  exact congrArg (fun z : Set.range f ↦ Classical.choose z.2) heq

private lemma choose_mem_range_iff {X : Type*} {Y : Type*} (f : X → Y) (x₁ x₂ : X) :
    Classical.choose (Set.mem_range_self (f := f) x₁) =
      Classical.choose (Set.mem_range_self (f := f) x₂) ↔ f x₁ = f x₂ := by
  constructor
  · intro h
    have h₁ := Classical.choose_spec (Set.mem_range_self (f := f) x₁)
    have h₂ := Classical.choose_spec (Set.mem_range_self (f := f) x₂)
    rw [← h₁, ← h₂, h]
  · exact choose_mem_range_congr f

/-- Two functions `f₁ : X₁ × X₂ → Y₁` and `f₂ : X₁ × X₂ → Y₂` are compatible if their modified
rook's graph equals the modified rook's graph of a single function `f : X₁ × X₂ → X₁ × X₂`. -/
def AreCompatiblePair {X₁ : Type u} {X₂ : Type v} {Y₁ Y₂ : Type*}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) : Prop :=
  ∃ f : X₁ × X₂ → X₁ × X₂,
    SimpleGraph.modifiedRookGraph f f = SimpleGraph.modifiedRookGraph f₁ f₂

/-- Definitional unfolding of `AreCompatiblePair`. -/
theorem areCompatiblePair_def {X₁ : Type u} {X₂ : Type v} {Y₁ Y₂ : Type*}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) :
    AreCompatiblePair f₁ f₂ =
      ∃ f : X₁ × X₂ → X₁ × X₂,
        SimpleGraph.modifiedRookGraph f f = SimpleGraph.modifiedRookGraph f₁ f₂ := by rfl

/-- Iff unfolding of `AreCompatiblePair`. -/
theorem areCompatiblePair_iff {X₁ : Type u} {X₂ : Type v} {Y₁ Y₂ : Type*}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) :
    AreCompatiblePair f₁ f₂ ↔
      ∃ f : X₁ × X₂ → X₁ × X₂,
        SimpleGraph.modifiedRookGraph f f = SimpleGraph.modifiedRookGraph f₁ f₂ := by rfl

/-- Any witnessing function `f : X₁ × X₂ → Y` in an arbitrary codomain universe `Y` implies
`AreCompatiblePair f₁ f₂`. -/
theorem areCompatiblePair_of_exists_codomain {X₁ : Type u} {X₂ : Type v} {Y₁ Y₂ Y : Type*}
    {f₁ : X₁ × X₂ → Y₁} {f₂ : X₁ × X₂ → Y₂} (f : X₁ × X₂ → Y)
    (hf : SimpleGraph.modifiedRookGraph f f = SimpleGraph.modifiedRookGraph f₁ f₂) :
    AreCompatiblePair f₁ f₂ := by
  refine ⟨fun p ↦ Classical.choose (Set.mem_range_self (f := f) p), ?_⟩
  ext p q
  simp only [SimpleGraph.modifiedRookGraph_adj, ne_eq, choose_mem_range_iff]
  simpa only [SimpleGraph.modifiedRookGraph_adj, ne_eq] using
    iff_of_eq (congrArg (fun G ↦ G.Adj p q) hf)

/-- `AreCompatiblePair f₁ f₂` is equivalent to the existence of a codomain `Y : Type (max u v)`
and a function `f : X₁ × X₂ → Y` realizing the same modified rook's graph. -/
theorem areCompatiblePair_iff_exists_codomain {X₁ : Type u} {X₂ : Type v} {Y₁ Y₂ : Type*}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) :
    AreCompatiblePair f₁ f₂ ↔
      ∃ (Y : Type max u v) (f : X₁ × X₂ → Y),
        SimpleGraph.modifiedRookGraph f f = SimpleGraph.modifiedRookGraph f₁ f₂ :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨X₁ × X₂, f, hf⟩, fun ⟨_, f, hf⟩ ↦ areCompatiblePair_of_exists_codomain f hf⟩

/-- Pointwise fiber characterization of `AreCompatiblePair`. -/
theorem areCompatiblePair_iff_pointwise {X₁ : Type u} {X₂ : Type v} {Y₁ Y₂ : Type*}
    (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) :
    AreCompatiblePair f₁ f₂ ↔
      ∃ f : X₁ × X₂ → X₁ × X₂,
        (∀ p q : X₁ × X₂, p.1 = q.1 → (f p = f q ↔ f₁ p = f₁ q)) ∧
        (∀ p q : X₁ × X₂, p.2 = q.2 → (f p = f q ↔ f₂ p = f₂ q)) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun p q hp1 ↦ ?_, fun p q hp2 ↦ ?_⟩
    · by_cases hp2 : p.2 = q.2
      · simp [Prod.ext hp1 hp2]
      · have hadj : (SimpleGraph.modifiedRookGraph f f).Adj p q ↔
            (SimpleGraph.modifiedRookGraph f₁ f₂).Adj p q := by rw [hf]
        simp only [SimpleGraph.modifiedRookGraph_adj, hp1, hp2, true_and, false_and, or_false]
          at hadj
        exact not_iff_not.mp hadj
    · by_cases hp1 : p.1 = q.1
      · simp [Prod.ext hp1 hp2]
      · have hadj : (SimpleGraph.modifiedRookGraph f f).Adj p q ↔
            (SimpleGraph.modifiedRookGraph f₁ f₂).Adj p q := by rw [hf]
        simp only [SimpleGraph.modifiedRookGraph_adj, hp1, hp2, true_and, false_and, false_or]
          at hadj
        exact not_iff_not.mp hadj
  · rintro ⟨f, h₁, h₂⟩
    refine ⟨f, ?_⟩
    ext p q
    simp only [SimpleGraph.modifiedRookGraph_adj]
    constructor
    · rintro (⟨hp1, hne⟩ | ⟨hp2, hne⟩)
      · exact Or.inl ⟨hp1, fun heq ↦ hne ((h₁ p q hp1).2 heq)⟩
      · exact Or.inr ⟨hp2, fun heq ↦ hne ((h₂ p q hp2).2 heq)⟩
    · rintro (⟨hp1, hne⟩ | ⟨hp2, hne⟩)
      · exact Or.inl ⟨hp1, fun heq ↦ hne ((h₁ p q hp1).1 heq)⟩
      · exact Or.inr ⟨hp2, fun heq ↦ hne ((h₂ p q hp2).1 heq)⟩

/-- Any function `f : X₁ × X₂ → Y` is compatible with itself. -/
theorem areCompatiblePair_self {X₁ : Type u} {X₂ : Type v} {Y : Type*} (f : X₁ × X₂ → Y) :
    AreCompatiblePair f f :=
  areCompatiblePair_of_exists_codomain f rfl

/-- General $K$-user demand compatibility: there exists a common function `g : X → X` whose
fibers match those of each receiver's demand `f i` on every level set of that receiver's side
information `side i`. -/
def AreCompatibleDemands {K : ℕ} {X : Type*} {S Y : Fin K → Type*}
    (side : ∀ i, X → S i) (f : ∀ i, X → Y i) : Prop :=
  ∃ g : X → X, ∀ (i : Fin K) (x y : X), side i x = side i y → (g x = g y ↔ f i x = f i y)

/-- Definitional unfolding of `AreCompatibleDemands`. -/
theorem areCompatibleDemands_def {K : ℕ} {X : Type*} {S Y : Fin K → Type*}
    (side : ∀ i, X → S i) (f : ∀ i, X → Y i) :
    AreCompatibleDemands side f =
      ∃ g : X → X, ∀ (i : Fin K) (x y : X),
        side i x = side i y → (g x = g y ↔ f i x = f i y) := by rfl

/-- Iff unfolding of `AreCompatibleDemands`. -/
theorem areCompatibleDemands_iff {K : ℕ} {X : Type*} {S Y : Fin K → Type*}
    (side : ∀ i, X → S i) (f : ∀ i, X → Y i) :
    AreCompatibleDemands side f ↔
      ∃ g : X → X, ∀ (i : Fin K) (x y : X),
        side i x = side i y → (g x = g y ↔ f i x = f i y) := by rfl

/-- For two receivers with coordinate-projection side information `Prod.fst` and `Prod.snd`,
`AreCompatibleDemands` is equivalent to `AreCompatiblePair`. -/
theorem areCompatibleDemands_two_iff_areCompatiblePair
    {X₁ X₂ : Type u} {Y₁ Y₂ : Type v} (f₁ : X₁ × X₂ → Y₁) (f₂ : X₁ × X₂ → Y₂) :
    AreCompatibleDemands (K := 2)
      (S := fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => X₁ | ⟨1, _⟩ => X₂)
      (Y := fun i : Fin 2 ↦ match i with | ⟨0, _⟩ => Y₁ | ⟨1, _⟩ => Y₂)
      (fun i ↦ match i with | ⟨0, _⟩ => Prod.fst | ⟨1, _⟩ => Prod.snd)
      (fun i ↦ match i with | ⟨0, _⟩ => f₁ | ⟨1, _⟩ => f₂) ↔
      AreCompatiblePair f₁ f₂ := by
  rw [areCompatibleDemands_iff, areCompatiblePair_iff_pointwise]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg ⟨0, by omega⟩, hg ⟨1, by omega⟩⟩
  · rintro ⟨g, h₁, h₂⟩
    refine ⟨g, fun i ↦ ?_⟩
    fin_cases i
    · exact h₁
    · exact h₂

/-! ### Non-linear function computation broadcast model and block codes -/

/-- A $K$-receiver, $N$-source Non-Linear Function Computation Broadcast (NFCB) model over a finite
alphabet `α`. -/
structure NFCBNetwork (K N : ℕ) (α : Type u) [Fintype α] where
  /-- Joint distribution of the $N$ memoryless source symbols at each time slot. -/
  sourcePMF : PMF (Fin N → α)
  /-- Subset of source indices observed as side information by receiver `i`. -/
  sideInfoIdx : Fin K → Finset (Fin N)
  /-- Single-letter function demanded by receiver `i`. -/
  demand : Fin K → (Fin N → α) → α

namespace NFCBNetwork

variable {K N : ℕ} {α : Type u} [Fintype α]

/-- Single-letter side information observed by receiver `i` from a source tuple `x`. -/
def sideInfo (M : NFCBNetwork K N α) (i : Fin K) (x : Fin N → α) : M.sideInfoIdx i → α :=
  fun j ↦ x j.1

/-- Definitional unfolding of `NFCBNetwork.sideInfo`. -/
theorem sideInfo_def (M : NFCBNetwork K N α) (i : Fin K) (x : Fin N → α) :
    M.sideInfo i x = fun j ↦ x j.1 := by rfl

/-- Evaluation of `NFCBNetwork.sideInfo` at a side-information index. -/
@[simp] theorem sideInfo_apply (M : NFCBNetwork K N α) (i : Fin K) (x : Fin N → α)
    (j : M.sideInfoIdx i) : M.sideInfo i x j = x j.1 := by rfl

/-- The i.i.d. length-`n` block source distribution. -/
noncomputable def blockSourcePMF (M : NFCBNetwork K N α) (n : ℕ) : PMF (Fin n → Fin N → α) :=
  PMF.pi (fun _ : Fin n ↦ M.sourcePMF)

/-- Definitional unfolding of `NFCBNetwork.blockSourcePMF`. -/
theorem blockSourcePMF_def (M : NFCBNetwork K N α) (n : ℕ) :
    M.blockSourcePMF n = PMF.pi (fun _ : Fin n ↦ M.sourcePMF) := by rfl

/-- Pointwise probability mass of `NFCBNetwork.blockSourcePMF`. -/
@[simp] theorem blockSourcePMF_apply (M : NFCBNetwork K N α) (n : ℕ) (x : Fin n → Fin N → α) :
    M.blockSourcePMF n x = ∏ t : Fin n, M.sourcePMF (x t) := by
  rw [blockSourcePMF_def, PMF.pi_apply]

/-- Length-`n` block side information observed by receiver `i`. -/
def blockSideInfo (M : NFCBNetwork K N α) (n : ℕ) (i : Fin K) (x : Fin n → Fin N → α) :
    Fin n → M.sideInfoIdx i → α :=
  fun t ↦ M.sideInfo i (x t)

/-- Definitional unfolding of `NFCBNetwork.blockSideInfo`. -/
theorem blockSideInfo_def (M : NFCBNetwork K N α) (n : ℕ) (i : Fin K) (x : Fin n → Fin N → α) :
    M.blockSideInfo n i x = fun t ↦ M.sideInfo i (x t) := by rfl

/-- Evaluation of `NFCBNetwork.blockSideInfo` at a time slot `t`. -/
@[simp] theorem blockSideInfo_apply (M : NFCBNetwork K N α) (n : ℕ) (i : Fin K)
    (x : Fin n → Fin N → α) (t : Fin n) :
    M.blockSideInfo n i x t = M.sideInfo i (x t) := by rfl

/-- Length-`n` block demand vector of receiver `i`. -/
def blockDemand (M : NFCBNetwork K N α) (n : ℕ) (i : Fin K) (x : Fin n → Fin N → α) : Fin n → α :=
  fun t ↦ M.demand i (x t)

/-- Definitional unfolding of `NFCBNetwork.blockDemand`. -/
theorem blockDemand_def (M : NFCBNetwork K N α) (n : ℕ) (i : Fin K) (x : Fin n → Fin N → α) :
    M.blockDemand n i x = fun t ↦ M.demand i (x t) := by rfl

/-- Evaluation of `NFCBNetwork.blockDemand` at a time slot `t`. -/
@[simp] theorem blockDemand_apply (M : NFCBNetwork K N α) (n : ℕ) (i : Fin K)
    (x : Fin n → Fin N → α) (t : Fin n) :
    M.blockDemand n i x t = M.demand i (x t) := by rfl

end NFCBNetwork

/-- A deterministic blocklength-`n` coding scheme for an NFCB model `M` with broadcast message
space `Msg`. -/
structure NFCBCode {K N : ℕ} {α : Type u} [Fintype α] (M : NFCBNetwork K N α) (n : ℕ)
    (Msg : Type v) where
  /-- Broadcast encoder mapping a block of `n` source tuples to a message in `Msg`. -/
  enc : (Fin n → Fin N → α) → Msg
  /-- Decoder for receiver `i`, mapping the broadcast message and its block side information to a
  length-`n` estimate. -/
  dec : ∀ i : Fin K, Msg → (Fin n → M.sideInfoIdx i → α) → (Fin n → α)

namespace NFCBCode

variable {K N n : ℕ} {α : Type u} [Fintype α] {M : NFCBNetwork K N α} {Msg : Type v}

/-- Estimate produced by receiver `i` under code `C` on source block `x`. -/
def estimate (C : NFCBCode M n Msg) (i : Fin K) (x : Fin n → Fin N → α) : Fin n → α :=
  C.dec i (C.enc x) (M.blockSideInfo n i x)

/-- Definitional unfolding of `NFCBCode.estimate`. -/
theorem estimate_def (C : NFCBCode M n Msg) (i : Fin K) (x : Fin n → Fin N → α) :
    C.estimate i x = C.dec i (C.enc x) (M.blockSideInfo n i x) := by rfl

/-- Evaluation of `NFCBCode.estimate` at a time slot `t`. -/
@[simp] theorem estimate_apply (C : NFCBCode M n Msg) (i : Fin K) (x : Fin n → Fin N → α)
    (t : Fin n) :
    C.estimate i x t = C.dec i (C.enc x) (M.blockSideInfo n i x) t := by rfl

/-- Joint block error event: the set of source blocks on which at least one receiver errs. -/
def errorEvent (C : NFCBCode M n Msg) : Set (Fin n → Fin N → α) :=
  { x | ∃ i : Fin K, C.estimate i x ≠ M.blockDemand n i x }

/-- Definitional unfolding of `NFCBCode.errorEvent`. -/
theorem errorEvent_def (C : NFCBCode M n Msg) :
    C.errorEvent = { x | ∃ i : Fin K, C.estimate i x ≠ M.blockDemand n i x } := by rfl

/-- Membership characterization for `NFCBCode.errorEvent`. -/
@[simp] theorem mem_errorEvent_iff (C : NFCBCode M n Msg) (x : Fin n → Fin N → α) :
    x ∈ C.errorEvent ↔ ∃ i : Fin K, C.estimate i x ≠ M.blockDemand n i x := by rfl

/-- Joint block error probability of code `C` under the i.i.d. block source distribution. -/
noncomputable def blockErrorProb (C : NFCBCode M n Msg) : ℝ := by
  classical
  exact ∑ x : Fin n → Fin N → α, if x ∈ C.errorEvent then (M.blockSourcePMF n x).toReal else 0

/-- Definitional unfolding of `NFCBCode.blockErrorProb`. -/
theorem blockErrorProb_def (C : NFCBCode M n Msg) :
    C.blockErrorProb = by
      classical
      exact ∑ x : Fin n → Fin N → α,
        if x ∈ C.errorEvent then (M.blockSourcePMF n x).toReal else 0 := by rfl

/-- The block error probability is nonnegative. -/
theorem blockErrorProb_nonneg (C : NFCBCode M n Msg) : 0 ≤ C.blockErrorProb := by
  classical
  rw [blockErrorProb_def]
  exact Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- The block error probability is at most `1`. -/
theorem blockErrorProb_le_one (C : NFCBCode M n Msg) : C.blockErrorProb ≤ 1 := by
  classical
  rw [blockErrorProb_def]
  have htsum : ∑ x : Fin n → Fin N → α, M.blockSourcePMF n x = 1 := by
    simpa [tsum_fintype] using (M.blockSourcePMF n).tsum_coe
  calc
    ∑ x : Fin n → Fin N → α, (if x ∈ C.errorEvent then (M.blockSourcePMF n x).toReal else 0)
      ≤ ∑ x : Fin n → Fin N → α, (M.blockSourcePMF n x).toReal :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = (∑ x : Fin n → Fin N → α, M.blockSourcePMF n x).toReal := by
        rw [ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top _ x]
    _ = 1 := by rw [htsum, ENNReal.toReal_one]

/-- A code has zero block error probability iff every receiver decodes without error on the
support of the block source distribution. -/
theorem blockErrorProb_eq_zero_iff (C : NFCBCode M n Msg) :
    C.blockErrorProb = 0 ↔
      ∀ x ∈ (M.blockSourcePMF n).support, ∀ i : Fin K, C.estimate i x = M.blockDemand n i x := by
  classical
  rw [blockErrorProb_def, Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h x hx i
      have hx0 := h x (Finset.mem_univ x)
      by_contra hne
      have herr : x ∈ C.errorEvent := ⟨i, hne⟩
      simp only [herr, ↓reduceIte] at hx0
      have hpos : (M.blockSourcePMF n x).toReal ≠ 0 := by
        rw [ENNReal.toReal_ne_zero]
        exact ⟨((M.blockSourcePMF n).mem_support_iff x).1 hx, PMF.apply_ne_top _ x⟩
      exact hpos hx0
    · intro h x _
      by_cases hx : x ∈ C.errorEvent
      · rcases hx with ⟨i, hi⟩
        have hnot : x ∉ (M.blockSourcePMF n).support := fun hsupp ↦ hi (h x hsupp i)
        have hzero : M.blockSourcePMF n x = 0 := by simpa [PMF.mem_support_iff] using hnot
        simp [hzero]
      · simp [hx]
  · intro x _
    split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- `C` is an `(n, ε)`-coding scheme if its block error probability is strictly less than `ε`. -/
def IsEpsScheme (C : NFCBCode M n Msg) (ε : ℝ) : Prop :=
  C.blockErrorProb < ε

/-- Definitional unfolding of `NFCBCode.IsEpsScheme`. -/
theorem isEpsScheme_def (C : NFCBCode M n Msg) (ε : ℝ) :
    C.IsEpsScheme ε = (C.blockErrorProb < ε) := by rfl

/-- Iff unfolding of `NFCBCode.IsEpsScheme`. -/
@[simp] theorem isEpsScheme_iff (C : NFCBCode M n Msg) (ε : ℝ) :
    C.IsEpsScheme ε ↔ C.blockErrorProb < ε := by rfl

/-- `C` is a zero-error code if its block error probability vanishes. -/
def IsZeroError (C : NFCBCode M n Msg) : Prop :=
  C.blockErrorProb = 0

/-- Definitional unfolding of `NFCBCode.IsZeroError`. -/
theorem isZeroError_def (C : NFCBCode M n Msg) :
    C.IsZeroError = (C.blockErrorProb = 0) := by rfl

/-- Iff unfolding of `NFCBCode.IsZeroError`. -/
@[simp] theorem isZeroError_iff (C : NFCBCode M n Msg) :
    C.IsZeroError ↔ C.blockErrorProb = 0 := by rfl

/-- Base-`q` per-letter broadcast rate $H_q(C.\mathrm{enc}(X^n)) / n$ of a block code `C`. -/
noncomputable def codeRate [Fintype Msg] (q : ℕ) (C : NFCBCode M n Msg) : ℝ :=
  pmfEntropyBase q ((M.blockSourcePMF n).map C.enc) / (n : ℝ)

/-- Definitional unfolding of `NFCBCode.codeRate`. -/
theorem codeRate_def [Fintype Msg] (q : ℕ) (C : NFCBCode M n Msg) :
    C.codeRate q = pmfEntropyBase q ((M.blockSourcePMF n).map C.enc) / (n : ℝ) := by rfl

/-- The base-`q` code rate is nonnegative. -/
theorem codeRate_nonneg [Fintype Msg] (q : ℕ) (C : NFCBCode M n Msg) : 0 ≤ C.codeRate q :=
  div_nonneg (pmfEntropyBase_nonneg q _) (Nat.cast_nonneg n)

private lemma pmfEntropyBase_eq_shannon_div {X : Type*} [Fintype X] (q : ℕ) (p : PMF X) :
    pmfEntropyBase q p = pmfShannonEntropyReal p / Real.log (q : ℝ) := by
  rw [pmfEntropyBase_def, pmfShannonEntropyReal_def]

/-- For blocklength `n ≥ 1`, the base-`q` rate of any code is bounded above by the single-letter
source entropy `pmfEntropyBase q M.sourcePMF`. -/
theorem codeRate_le_sourceEntropy [Fintype Msg] (q : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (C : NFCBCode M n Msg) : C.codeRate q ≤ pmfEntropyBase q M.sourcePMF := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmap : pmfEntropyBase q ((M.blockSourcePMF n).map C.enc) ≤
      pmfEntropyBase q (M.blockSourcePMF n) := by
    rw [pmfEntropyBase_eq_shannon_div, pmfEntropyBase_eq_shannon_div]
    rcases eq_or_ne q 0 with rfl | _
    · simp
    · exact div_le_div_of_nonneg_right
        (pmfShannonEntropyReal_map_le (M.blockSourcePMF n) C.enc)
        (Real.log_natCast_nonneg q)
  rw [codeRate_def]
  calc
    pmfEntropyBase q ((M.blockSourcePMF n).map C.enc) / (n : ℝ)
      ≤ pmfEntropyBase q (M.blockSourcePMF n) / (n : ℝ) :=
        div_le_div_of_nonneg_right hmap hn_pos.le
    _ = ((n : ℝ) * pmfEntropyBase q M.sourcePMF) / (n : ℝ) := by
        rw [NFCBNetwork.blockSourcePMF_def, pmfEntropyBase_pi_const]
    _ = pmfEntropyBase q M.sourcePMF := mul_div_cancel_left₀ _ hn_pos.ne'

/-- For any deterministic encoder, the base-`q` code rate equals the normalized base-`q` mutual
information $I_q(X^n; C.\mathrm{enc}(X^n)) / n$ between the source block and the message. -/
theorem codeRate_eq_mutualInfoRVBase [Fintype Msg] (q : ℕ)
    [MeasurableSpace Msg] [MeasurableSingletonClass Msg]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (C : NFCBCode M n Msg) :
    C.codeRate q =
      mutualInfoRVBase (q : ℝ) id C.enc (M.blockSourcePMF n).toMeasure / (n : ℝ) := by
  have hdisc : DiscreteMeasurableSpace (Fin n → Fin N → α) :=
    ⟨fun s ↦ s.toFinite.measurableSet⟩
  have hmeas_id : Measurable (id : (Fin n → Fin N → α) → (Fin n → Fin N → α)) := measurable_id
  have hmeas_enc : Measurable C.enc := fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  have hmi : (mutualInfoRV id C.enc (M.blockSourcePMF n).toMeasure).toReal =
      pmfShannonEntropyReal ((M.blockSourcePMF n).map C.enc) := by
    rw [mutualInfoRV_comm hmeas_id.aemeasurable hmeas_enc.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal hmeas_enc.aemeasurable hmeas_id.aemeasurable]
    have hcond : condEntropyRVReal C.enc id (M.blockSourcePMF n).toMeasure = 0 := by
      simpa using condEntropyRVReal_comp_self (g := C.enc) (V := id)
        (P := (M.blockSourcePMF n).toMeasure) hmeas_enc hmeas_id.aemeasurable
    rw [hcond, sub_zero, shannonEntropyRVReal_def, PMF.toMeasure_map C.enc _ hmeas_enc,
      shannonEntropyReal_toMeasure]
  rw [codeRate_def, pmfEntropyBase_eq_shannon_div, mutualInfoRVBase_def, hmi]

/-- The trivial identity code broadcasting the entire source block `x` and letting each receiver
compute its demand directly. -/
def identity (M : NFCBNetwork K N α) (n : ℕ) : NFCBCode M n (Fin n → Fin N → α) where
  enc := id
  dec i x _ := M.blockDemand n i x

/-- Definitional unfolding of `NFCBCode.identity`. -/
theorem identity_def (M : NFCBNetwork K N α) (n : ℕ) :
    identity M n = { enc := id, dec := fun i x _ ↦ M.blockDemand n i x } := by rfl

/-- The encoder of `NFCBCode.identity` is the identity map. -/
@[simp] theorem identity_enc (M : NFCBNetwork K N α) (n : ℕ) :
    (identity M n).enc = id := by rfl

/-- The decoder of `NFCBCode.identity` returns the block demand directly. -/
@[simp] theorem identity_dec (M : NFCBNetwork K N α) (n : ℕ) (i : Fin K)
    (x : Fin n → Fin N → α) (s : Fin n → M.sideInfoIdx i → α) :
    (identity M n).dec i x s = M.blockDemand n i x := by rfl

/-- The identity code is zero-error for every blocklength `n`. -/
theorem isZeroError_identity (M : NFCBNetwork K N α) (n : ℕ) :
    (identity M n).IsZeroError := by
  rw [isZeroError_iff, blockErrorProb_eq_zero_iff]
  intro x _ i
  simp [estimate_def]

/-- For blocklength `n ≥ 1`, the identity code achieves rate equal to the single-letter source
entropy `pmfEntropyBase q M.sourcePMF`. -/
theorem codeRate_identity (M : NFCBNetwork K N α) (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (identity M n).codeRate q = pmfEntropyBase q M.sourcePMF := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [codeRate_def, identity_enc, PMF.map_id, NFCBNetwork.blockSourcePMF_def,
    pmfEntropyBase_pi_const, mul_div_cancel_left₀ _ hn_pos.ne']

/-- Canonical message-space reduction replacing an arbitrary message type `Msg` with canonical
representatives in `Fin n → Fin N → α`, preserving estimates, error probability, and code rate. -/
noncomputable def canonicalize (C : NFCBCode M n Msg) : NFCBCode M n (Fin n → Fin N → α) where
  enc x := Classical.choose (Set.mem_range_self (f := C.enc) x)
  dec i x' s := C.dec i (C.enc x') s

/-- Definitional unfolding of `NFCBCode.canonicalize`. -/
theorem canonicalize_def (C : NFCBCode M n Msg) :
    C.canonicalize =
      { enc := fun x ↦ Classical.choose (Set.mem_range_self (f := C.enc) x)
        dec := fun i x' s ↦ C.dec i (C.enc x') s } := by rfl

private lemma canonicalize_enc_comp (C : NFCBCode M n Msg) (x : Fin n → Fin N → α) :
    C.enc (C.canonicalize.enc x) = C.enc x :=
  Classical.choose_spec (Set.mem_range_self (f := C.enc) x)

/-- Canonicalization preserves every receiver's decoded estimate. -/
@[simp] theorem canonicalize_estimate (C : NFCBCode M n Msg) (i : Fin K)
    (x : Fin n → Fin N → α) :
    C.canonicalize.estimate i x = C.estimate i x := by
  rw [estimate_def, estimate_def]
  exact congrArg (fun m ↦ C.dec i m (M.blockSideInfo n i x)) (canonicalize_enc_comp C x)

/-- Canonicalization preserves the block error probability. -/
@[simp] theorem canonicalize_blockErrorProb (C : NFCBCode M n Msg) :
    C.canonicalize.blockErrorProb = C.blockErrorProb := by
  have hev : C.canonicalize.errorEvent = C.errorEvent := by
    ext x
    simp [mem_errorEvent_iff]
  rw [blockErrorProb_def, blockErrorProb_def, hev]

/-- Canonicalization preserves the base-`q` code rate for any finite message type `Msg`. -/
@[simp] theorem canonicalize_codeRate [Fintype Msg] (q : ℕ) (C : NFCBCode M n Msg) :
    C.canonicalize.codeRate q = C.codeRate q := by
  have hcomp : C.enc ∘ C.canonicalize.enc = C.enc := funext (canonicalize_enc_comp C)
  have hinj : Set.InjOn C.enc ((M.blockSourcePMF n).map C.canonicalize.enc).support := by
    intro y₁ hy₁ y₂ hy₂ heq
    obtain ⟨x₁, _, rfl⟩ :=
      (PMF.mem_support_map_iff C.canonicalize.enc (M.blockSourcePMF n) y₁).1 hy₁
    obtain ⟨x₂, _, rfl⟩ :=
      (PMF.mem_support_map_iff C.canonicalize.enc (M.blockSourcePMF n) y₂).1 hy₂
    rw [canonicalize_enc_comp, canonicalize_enc_comp] at heq
    exact choose_mem_range_congr C.enc heq
  have hent : pmfShannonEntropyReal ((M.blockSourcePMF n).map C.enc) =
      pmfShannonEntropyReal ((M.blockSourcePMF n).map C.canonicalize.enc) := by
    calc
      pmfShannonEntropyReal ((M.blockSourcePMF n).map C.enc)
        = pmfShannonEntropyReal (((M.blockSourcePMF n).map C.canonicalize.enc).map C.enc) := by
          rw [PMF.map_comp, hcomp]
      _ = pmfShannonEntropyReal ((M.blockSourcePMF n).map C.canonicalize.enc) :=
          (pmfShannonEntropyReal_map_eq_iff _ C.enc).2 hinj
  rw [codeRate_def, codeRate_def, pmfEntropyBase_eq_shannon_div, pmfEntropyBase_eq_shannon_div,
    hent]

end NFCBCode

/-! ### Finite-blocklength and asymptotic optimal rates -/

namespace NFCBNetwork

variable {K N : ℕ} {α : Type u} [Fintype α]

/-- Minimum base-`q` broadcast rate $R_{n,\varepsilon}^*$ at blocklength `n` and error tolerance
`ε`. -/
noncomputable def minBlockRate (M : NFCBNetwork K N α) (q n : ℕ) (ε : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ C : NFCBCode M n (Fin n → Fin N → α),
    C.blockErrorProb ≤ ε ∧ C.codeRate q = r }

/-- Definitional unfolding of `NFCBNetwork.minBlockRate`. -/
theorem minBlockRate_def (M : NFCBNetwork K N α) (q n : ℕ) (ε : ℝ) :
    M.minBlockRate q n ε =
      sInf { r : ℝ | ∃ C : NFCBCode M n (Fin n → Fin N → α),
        C.blockErrorProb ≤ ε ∧ C.codeRate q = r } := by rfl

/-- Minimum zero-error base-`q` broadcast rate $R_{n,0}^*$ at blocklength `n`. -/
noncomputable def minZeroErrorBlockRate (M : NFCBNetwork K N α) (q n : ℕ) : ℝ :=
  M.minBlockRate q n 0

/-- Definitional unfolding of `NFCBNetwork.minZeroErrorBlockRate`. -/
theorem minZeroErrorBlockRate_def (M : NFCBNetwork K N α) (q n : ℕ) :
    M.minZeroErrorBlockRate q n = M.minBlockRate q n 0 := by rfl

private lemma bddBelow_blockRateSet (M : NFCBNetwork K N α) (q n : ℕ) (ε : ℝ) :
    BddBelow { r : ℝ | ∃ C : NFCBCode M n (Fin n → Fin N → α),
      C.blockErrorProb ≤ ε ∧ C.codeRate q = r } :=
  ⟨0, fun _ ⟨C, _, hr⟩ ↦ hr ▸ C.codeRate_nonneg q⟩

private lemma nonempty_blockRateSet (M : NFCBNetwork K N α) (q n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    { r : ℝ | ∃ C : NFCBCode M n (Fin n → Fin N → α),
      C.blockErrorProb ≤ ε ∧ C.codeRate q = r }.Nonempty :=
  ⟨(NFCBCode.identity M n).codeRate q, NFCBCode.identity M n,
    (NFCBCode.isZeroError_iff _).1 (NFCBCode.isZeroError_identity M n) ▸ hε, rfl⟩

/-- Any block code (with arbitrary finite message space `Msg` in any universe) satisfying
`C.blockErrorProb ≤ ε` has rate at least `M.minBlockRate q n ε`. -/
theorem minBlockRate_le_codeRate {Msg : Type v} [Fintype Msg] (M : NFCBNetwork K N α)
    (q n : ℕ) {ε : ℝ} (C : NFCBCode M n Msg) (hε : C.blockErrorProb ≤ ε) :
    M.minBlockRate q n ε ≤ C.codeRate q := by
  rw [minBlockRate_def]
  refine csInf_le (bddBelow_blockRateSet M q n ε) ⟨C.canonicalize, ?_, C.canonicalize_codeRate q⟩
  simpa only [NFCBCode.canonicalize_blockErrorProb] using hε

/-- The finite-blocklength optimal rate `M.minBlockRate q n ε` is nonnegative. -/
theorem minBlockRate_nonneg (M : NFCBNetwork K N α) (q n : ℕ) (ε : ℝ) :
    0 ≤ M.minBlockRate q n ε := by
  rw [minBlockRate_def]
  exact Real.sInf_nonneg fun _ ⟨C, _, hr⟩ ↦ hr ▸ C.codeRate_nonneg q

/-- `M.minBlockRate q n ε` is antitone in the error tolerance `ε ≥ 0`. -/
theorem minBlockRate_anti (M : NFCBNetwork K N α) (q n : ℕ) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 ≤ ε₁) (h : ε₁ ≤ ε₂) :
    M.minBlockRate q n ε₂ ≤ M.minBlockRate q n ε₁ := by
  rw [minBlockRate_def, minBlockRate_def]
  exact csInf_le_csInf (bddBelow_blockRateSet M q n ε₂) (nonempty_blockRateSet M q n hε₁)
    fun _ ⟨C, hC, hr⟩ ↦ ⟨C, hC.trans h, hr⟩

/-- For any `ε ≥ 0`, `M.minBlockRate q n ε ≤ M.minZeroErrorBlockRate q n`. -/
theorem minBlockRate_le_minZeroErrorBlockRate (M : NFCBNetwork K N α) (q n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) : M.minBlockRate q n ε ≤ M.minZeroErrorBlockRate q n := by
  rw [minZeroErrorBlockRate_def]
  exact minBlockRate_anti M q n le_rfl hε

private lemma codeRate_le_sourceEntropy_all {Msg : Type v} [Fintype Msg] (M : NFCBNetwork K N α)
    (q n : ℕ) (C : NFCBCode M n Msg) : C.codeRate q ≤ pmfEntropyBase q M.sourcePMF := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [NFCBCode.codeRate_def]
    simp [pmfEntropyBase_nonneg]
  · exact C.codeRate_le_sourceEntropy q hn

private lemma minBlockRate_le_sourceEntropy_all (M : NFCBNetwork K N α) (q n : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) : M.minBlockRate q n ε ≤ pmfEntropyBase q M.sourcePMF :=
  (minBlockRate_le_codeRate M q n (NFCBCode.identity M n)
    ((NFCBCode.isZeroError_iff _).1 (NFCBCode.isZeroError_identity M n) ▸ hε)).trans
    (codeRate_le_sourceEntropy_all M q n _)

/-- For `ε ≥ 0`, `M.minBlockRate q n ε` is bounded above by the single-letter source entropy. -/
theorem minBlockRate_le_sourceEntropy (M : NFCBNetwork K N α) (q n : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) : M.minBlockRate q n ε ≤ pmfEntropyBase q M.sourcePMF :=
  minBlockRate_le_sourceEntropy_all M q n hε

/-- A rate `R` is asymptotically achievable (in base `q`) if there exists a sequence of block
codes with vanishing block error probability and asymptotic `limsup` rate at most `R`. -/
def IsAchievableRate (M : NFCBNetwork K N α) (q : ℕ) (R : ℝ) : Prop :=
  ∃ C : ∀ n : ℕ, NFCBCode M n (Fin n → Fin N → α),
    Tendsto (fun n ↦ (C n).blockErrorProb) atTop (nhds 0) ∧
    limsup (fun n ↦ (C n).codeRate q) atTop ≤ R

/-- Definitional unfolding of `NFCBNetwork.IsAchievableRate`. -/
theorem isAchievableRate_def (M : NFCBNetwork K N α) (q : ℕ) (R : ℝ) :
    M.IsAchievableRate q R =
      ∃ C : ∀ n : ℕ, NFCBCode M n (Fin n → Fin N → α),
        Tendsto (fun n ↦ (C n).blockErrorProb) atTop (nhds 0) ∧
        limsup (fun n ↦ (C n).codeRate q) atTop ≤ R := by rfl

/-- Iff unfolding of `NFCBNetwork.IsAchievableRate`. -/
theorem isAchievableRate_iff (M : NFCBNetwork K N α) (q : ℕ) (R : ℝ) :
    M.IsAchievableRate q R ↔
      ∃ C : ∀ n : ℕ, NFCBCode M n (Fin n → Fin N → α),
        Tendsto (fun n ↦ (C n).blockErrorProb) atTop (nhds 0) ∧
        limsup (fun n ↦ (C n).codeRate q) atTop ≤ R := by rfl

/-- Achievability from a sequence of codes with arbitrary finite message spaces `Msg n`. -/
theorem isAchievableRate_of_codes {Msg : ℕ → Type v} [∀ n, Fintype (Msg n)]
    (M : NFCBNetwork K N α) (q : ℕ) {R : ℝ} (C : ∀ n : ℕ, NFCBCode M n (Msg n))
    (herr : Tendsto (fun n ↦ (C n).blockErrorProb) atTop (nhds 0))
    (hrate : limsup (fun n ↦ (C n).codeRate q) atTop ≤ R) :
    M.IsAchievableRate q R :=
  ⟨fun n ↦ (C n).canonicalize,
    by simpa only [NFCBCode.canonicalize_blockErrorProb] using herr,
    by simpa only [NFCBCode.canonicalize_codeRate] using hrate⟩

private lemma isBoundedUnder_le_codeRate {Msg : ℕ → Type v} [∀ n, Fintype (Msg n)]
    (M : NFCBNetwork K N α) (q : ℕ) (C : ∀ n : ℕ, NFCBCode M n (Msg n)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (C n).codeRate q) :=
  ⟨pmfEntropyBase q M.sourcePMF,
    eventually_atTop.2 ⟨0, fun n _ ↦ codeRate_le_sourceEntropy_all M q n (C n)⟩⟩

private lemma isCoboundedUnder_le_codeRate {Msg : ℕ → Type v} [∀ n, Fintype (Msg n)]
    (M : NFCBNetwork K N α) (q : ℕ) (C : ∀ n : ℕ, NFCBCode M n (Msg n)) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ (C n).codeRate q) :=
  isCoboundedUnder_le_of_le atTop fun n ↦ (C n).codeRate_nonneg q

private lemma isBoundedUnder_le_minBlockRate (M : NFCBNetwork K N α) (q : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ M.minBlockRate q n ε) :=
  ⟨pmfEntropyBase q M.sourcePMF,
    eventually_atTop.2 ⟨0, fun n _ ↦ minBlockRate_le_sourceEntropy_all M q n hε⟩⟩

private lemma isCoboundedUnder_le_minBlockRate (M : NFCBNetwork K N α) (q : ℕ) (ε : ℝ) :
    IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ M.minBlockRate q n ε) :=
  isCoboundedUnder_le_of_le atTop fun n ↦ M.minBlockRate_nonneg q n ε

/-- The single-letter source entropy `pmfEntropyBase q M.sourcePMF` is always achievable. -/
theorem isAchievableRate_sourceEntropy (M : NFCBNetwork K N α) (q : ℕ) :
    M.IsAchievableRate q (pmfEntropyBase q M.sourcePMF) := by
  refine ⟨fun n ↦ NFCBCode.identity M n, ?_, ?_⟩
  · have hzero : (fun n ↦ (NFCBCode.identity M n).blockErrorProb) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ (NFCBCode.isZeroError_iff _).1 (NFCBCode.isZeroError_identity M n)
    rw [hzero]
    exact tendsto_const_nhds
  · exact limsup_le_of_le (isCoboundedUnder_le_codeRate M q _)
      (Eventually.of_forall fun n ↦ codeRate_le_sourceEntropy_all M q n _)

/-- The optimal asymptotically lossless computation broadcast rate $R^*$. -/
noncomputable def optimalRate (M : NFCBNetwork K N α) (q : ℕ) : ℝ :=
  sInf { R : ℝ | M.IsAchievableRate q R }

/-- Definitional unfolding of `NFCBNetwork.optimalRate`. -/
theorem optimalRate_def (M : NFCBNetwork K N α) (q : ℕ) :
    M.optimalRate q = sInf { R : ℝ | M.IsAchievableRate q R } := by rfl

/-- A rate `R₀` is zero-error achievable (in base `q`) if there exists a sequence of block codes
that are zero-error for all `n ≥ 1` and have asymptotic `limsup` rate at most `R₀`. -/
def IsZeroErrorAchievableRate (M : NFCBNetwork K N α) (q : ℕ) (R₀ : ℝ) : Prop :=
  ∃ C : ∀ n : ℕ, NFCBCode M n (Fin n → Fin N → α),
    (∀ n : ℕ, 1 ≤ n → (C n).IsZeroError) ∧
    limsup (fun n ↦ (C n).codeRate q) atTop ≤ R₀

/-- Definitional unfolding of `NFCBNetwork.IsZeroErrorAchievableRate`. -/
theorem isZeroErrorAchievableRate_def (M : NFCBNetwork K N α) (q : ℕ) (R₀ : ℝ) :
    M.IsZeroErrorAchievableRate q R₀ =
      ∃ C : ∀ n : ℕ, NFCBCode M n (Fin n → Fin N → α),
        (∀ n : ℕ, 1 ≤ n → (C n).IsZeroError) ∧
        limsup (fun n ↦ (C n).codeRate q) atTop ≤ R₀ := by rfl

/-- Iff unfolding of `NFCBNetwork.IsZeroErrorAchievableRate`. -/
theorem isZeroErrorAchievableRate_iff (M : NFCBNetwork K N α) (q : ℕ) (R₀ : ℝ) :
    M.IsZeroErrorAchievableRate q R₀ ↔
      ∃ C : ∀ n : ℕ, NFCBCode M n (Fin n → Fin N → α),
        (∀ n : ℕ, 1 ≤ n → (C n).IsZeroError) ∧
        limsup (fun n ↦ (C n).codeRate q) atTop ≤ R₀ := by rfl

/-- Zero-error achievability from a sequence of codes with arbitrary finite message spaces
`Msg n`. -/
theorem isZeroErrorAchievableRate_of_codes {Msg : ℕ → Type v} [∀ n, Fintype (Msg n)]
    (M : NFCBNetwork K N α) (q : ℕ) {R₀ : ℝ} (C : ∀ n : ℕ, NFCBCode M n (Msg n))
    (hzero : ∀ n : ℕ, 1 ≤ n → (C n).IsZeroError)
    (hrate : limsup (fun n ↦ (C n).codeRate q) atTop ≤ R₀) :
    M.IsZeroErrorAchievableRate q R₀ := by
  refine ⟨fun n ↦ (C n).canonicalize, ?_, ?_⟩
  · intro n hn
    rw [NFCBCode.isZeroError_iff, NFCBCode.canonicalize_blockErrorProb]
    exact (NFCBCode.isZeroError_iff _).1 (hzero n hn)
  · simpa only [NFCBCode.canonicalize_codeRate] using hrate

/-- The single-letter source entropy `pmfEntropyBase q M.sourcePMF` is zero-error achievable. -/
theorem isZeroErrorAchievableRate_sourceEntropy (M : NFCBNetwork K N α) (q : ℕ) :
    M.IsZeroErrorAchievableRate q (pmfEntropyBase q M.sourcePMF) :=
  ⟨fun n ↦ NFCBCode.identity M n, fun n _ ↦ NFCBCode.isZeroError_identity M n,
    limsup_le_of_le (isCoboundedUnder_le_codeRate M q _)
      (Eventually.of_forall fun n ↦ codeRate_le_sourceEntropy_all M q n _)⟩

/-- Every zero-error achievable rate is asymptotically achievable. -/
theorem IsZeroErrorAchievableRate.isAchievableRate {M : NFCBNetwork K N α} {q : ℕ} {R₀ : ℝ}
    (h : M.IsZeroErrorAchievableRate q R₀) : M.IsAchievableRate q R₀ := by
  rcases h with ⟨C, hzero, hrate⟩
  refine ⟨C, ?_, hrate⟩
  have hev : (fun n ↦ (C n).blockErrorProb) =ᶠ[atTop] fun _ ↦ (0 : ℝ) :=
    eventually_atTop.2 ⟨1, fun n hn ↦ (NFCBCode.isZeroError_iff _).1 (hzero n hn)⟩
  exact tendsto_const_nhds.congr' hev.symm

/-- The optimal zero-error computation broadcast rate $R_0^*$. -/
noncomputable def optimalZeroErrorRate (M : NFCBNetwork K N α) (q : ℕ) : ℝ :=
  sInf { R₀ : ℝ | M.IsZeroErrorAchievableRate q R₀ }

/-- Definitional unfolding of `NFCBNetwork.optimalZeroErrorRate`. -/
theorem optimalZeroErrorRate_def (M : NFCBNetwork K N α) (q : ℕ) :
    M.optimalZeroErrorRate q = sInf { R₀ : ℝ | M.IsZeroErrorAchievableRate q R₀ } := by rfl

private lemma achievableRate_nonneg {M : NFCBNetwork K N α} {q : ℕ} {R : ℝ}
    (hR : M.IsAchievableRate q R) : 0 ≤ R := by
  rcases hR with ⟨C, _, hrate⟩
  have h0 : (0 : ℝ) ≤ limsup (fun n ↦ (C n).codeRate q) atTop := by
    rw [← limsup_const (f := (atTop : Filter ℕ)) (0 : ℝ)]
    exact limsup_le_limsup (Eventually.of_forall fun n ↦ (C n).codeRate_nonneg q)
      (isCoboundedUnder_le_of_le atTop fun _ ↦ le_rfl)
      (isBoundedUnder_le_codeRate M q C)
  exact h0.trans hrate

private lemma bddBelow_achievableRateSet (M : NFCBNetwork K N α) (q : ℕ) :
    BddBelow { R : ℝ | M.IsAchievableRate q R } :=
  ⟨0, fun _ hR ↦ achievableRate_nonneg hR⟩

private lemma bddBelow_zeroErrorAchievableRateSet (M : NFCBNetwork K N α) (q : ℕ) :
    BddBelow { R₀ : ℝ | M.IsZeroErrorAchievableRate q R₀ } :=
  ⟨0, fun _ hR ↦ achievableRate_nonneg hR.isAchievableRate⟩

/-- The optimal asymptotically lossless rate is nonnegative. -/
theorem optimalRate_nonneg (M : NFCBNetwork K N α) (q : ℕ) : 0 ≤ M.optimalRate q := by
  rw [optimalRate_def]
  exact Real.sInf_nonneg fun _ hR ↦ achievableRate_nonneg hR

/-- The optimal zero-error rate is nonnegative. -/
theorem optimalZeroErrorRate_nonneg (M : NFCBNetwork K N α) (q : ℕ) :
    0 ≤ M.optimalZeroErrorRate q := by
  rw [optimalZeroErrorRate_def]
  exact Real.sInf_nonneg fun _ hR ↦ achievableRate_nonneg hR.isAchievableRate

/-- Every achievable rate upper-bounds `M.optimalRate q`. -/
theorem optimalRate_le (M : NFCBNetwork K N α) (q : ℕ) {R : ℝ} (hR : M.IsAchievableRate q R) :
    M.optimalRate q ≤ R := by
  rw [optimalRate_def]
  exact csInf_le (bddBelow_achievableRateSet M q) hR

/-- Every zero-error achievable rate upper-bounds `M.optimalZeroErrorRate q`. -/
theorem optimalZeroErrorRate_le (M : NFCBNetwork K N α) (q : ℕ) {R₀ : ℝ}
    (hR : M.IsZeroErrorAchievableRate q R₀) : M.optimalZeroErrorRate q ≤ R₀ := by
  rw [optimalZeroErrorRate_def]
  exact csInf_le (bddBelow_zeroErrorAchievableRateSet M q) hR

/-- The optimal asymptotically lossless rate is at most the optimal zero-error rate. -/
theorem optimalRate_le_optimalZeroErrorRate (M : NFCBNetwork K N α) (q : ℕ) :
    M.optimalRate q ≤ M.optimalZeroErrorRate q := by
  rw [optimalRate_def, optimalZeroErrorRate_def]
  exact csInf_le_csInf (bddBelow_achievableRateSet M q)
    ⟨pmfEntropyBase q M.sourcePMF, M.isZeroErrorAchievableRate_sourceEntropy q⟩
    fun _ hR ↦ hR.isAchievableRate

/-- The optimal zero-error rate is at most the single-letter source entropy. -/
theorem optimalZeroErrorRate_le_sourceEntropy (M : NFCBNetwork K N α) (q : ℕ) :
    M.optimalZeroErrorRate q ≤ pmfEntropyBase q M.sourcePMF :=
  M.optimalZeroErrorRate_le q (M.isZeroErrorAchievableRate_sourceEntropy q)

/-- For every `ε > 0`, the asymptotic `limsup` of `M.minBlockRate q n ε` is at most
`M.optimalRate q`. -/
theorem limsup_minBlockRate_le_optimalRate (M : NFCBNetwork K N α) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun n ↦ M.minBlockRate q n ε) atTop ≤ M.optimalRate q := by
  rw [optimalRate_def]
  refine le_csInf ⟨pmfEntropyBase q M.sourcePMF, M.isAchievableRate_sourceEntropy q⟩ ?_
  rintro R ⟨C, herr, hrate⟩
  have hev_err : ∀ᶠ n in atTop, (C n).blockErrorProb ≤ ε :=
    (herr.eventually (gt_mem_nhds hε)).mono fun _ h ↦ h.le
  have hev_rate : ∀ᶠ n in atTop, M.minBlockRate q n ε ≤ (C n).codeRate q :=
    hev_err.mono fun n hn ↦ M.minBlockRate_le_codeRate q n (C n) hn
  exact (limsup_le_limsup hev_rate (isCoboundedUnder_le_minBlockRate M q ε)
    (isBoundedUnder_le_codeRate M q C)).trans hrate

private def diagonalIndex (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => N 0
  | k + 1 => max (diagonalIndex N k + 1) (N (k + 1))

private lemma strictMono_diagonalIndex (N : ℕ → ℕ) : StrictMono (diagonalIndex N) :=
  strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (diagonalIndex N k)) (le_max_left _ _)

private lemma le_diagonalIndex (N : ℕ → ℕ) (k : ℕ) : N k ≤ diagonalIndex N k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

/-- Exact characterization of the optimal asymptotically lossless rate $R^*$ as the supremum over
`ε > 0` of $\limsup_{n \to \infty} R_{n,\varepsilon}^*$. -/
theorem optimalRate_eq_sSup_limsup_minBlockRate (M : NFCBNetwork K N α) (q : ℕ) :
    M.optimalRate q =
      sSup { r : ℝ | ∃ ε : ℝ, 0 < ε ∧ r = limsup (fun n ↦ M.minBlockRate q n ε) atTop } := by
  classical
  set S : Set ℝ := { r : ℝ | ∃ ε : ℝ, 0 < ε ∧ r = limsup (fun n ↦ M.minBlockRate q n ε) atTop }
  set s : ℝ := sSup S
  have hS_ne : S.Nonempty := ⟨limsup (fun n ↦ M.minBlockRate q n 1) atTop, 1, zero_lt_one, rfl⟩
  have hs_le : s ≤ M.optimalRate q :=
    csSup_le hS_ne fun _ ⟨ε, hε, hr⟩ ↦ hr ▸ M.limsup_minBlockRate_le_optimalRate q hε
  have hS_bdd : BddAbove S :=
    ⟨M.optimalRate q, fun _ ⟨ε, hε, hr⟩ ↦ hr ▸ M.limsup_minBlockRate_le_optimalRate q hε⟩
  refine le_antisymm ?_ hs_le
  have hstep : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      M.minBlockRate q n ((1 : ℝ) / ((k : ℝ) + 1)) < s + (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    have hεk : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    have hlt : limsup (fun n ↦ M.minBlockRate q n ((1 : ℝ) / ((k : ℝ) + 1))) atTop <
        s + (1 : ℝ) / ((k : ℝ) + 1) :=
      lt_of_le_of_lt (le_csSup hS_bdd ⟨_, hεk, rfl⟩) (lt_add_of_pos_right s hεk)
    exact eventually_atTop.1
      (eventually_lt_of_limsup_lt hlt (isBoundedUnder_le_minBlockRate M q hεk.le))
  choose N₀ hN₀ using hstep
  let B := diagonalIndex N₀
  have hB_mono : StrictMono B := strictMono_diagonalIndex N₀
  have hex_gt : ∀ n : ℕ, ∃ j : ℕ, n < B j := fun n ↦
    ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hB_mono.id_le (n + 1))⟩
  let idx : ℕ → ℕ := fun n ↦ Nat.find (hex_gt n)
  have hidx_spec : ∀ n : ℕ, n < B (idx n) := fun n ↦ Nat.find_spec (hex_gt n)
  have hidx_min : ∀ n j : ℕ, j < idx n → B j ≤ n := fun n j hj ↦
    Nat.le_of_not_lt (Nat.find_min (hex_gt n) hj)
  have hpick : ∀ n : ℕ, ∃ C : NFCBCode M n (Fin n → Fin N → α),
      ∀ k : ℕ, idx n = k + 1 →
        C.blockErrorProb ≤ (1 : ℝ) / ((k : ℝ) + 1) ∧
        C.codeRate q < s + (1 : ℝ) / ((k : ℝ) + 1) := by
    intro n
    cases h : idx n with
    | zero => exact ⟨NFCBCode.identity M n, fun k hk ↦ by simp at hk⟩
    | succ k =>
      have hεk : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
      have hlt : M.minBlockRate q n ((1 : ℝ) / ((k : ℝ) + 1)) < s + (1 : ℝ) / ((k : ℝ) + 1) :=
        hN₀ k n ((le_diagonalIndex N₀ k).trans (hidx_min n k (by omega)))
      rw [minBlockRate_def] at hlt
      obtain ⟨r, ⟨C, hCerr, rfl⟩, hrlt⟩ :=
        exists_lt_of_csInf_lt (nonempty_blockRateSet M q n hεk.le) hlt
      exact ⟨C, fun k' hk' ↦ by
        obtain rfl : k' = k := by omega
        exact ⟨hCerr, hrlt⟩⟩
  choose C hC using hpick
  have hbound_ge : ∀ K n : ℕ, B K ≤ n →
      (C n).blockErrorProb ≤ (1 : ℝ) / ((K : ℝ) + 1) ∧
      (C n).codeRate q < s + (1 : ℝ) / ((K : ℝ) + 1) := by
    intro K n hn
    have hK_lt : K < idx n := by
      by_contra hle
      have hlt : n < B K := (hidx_spec n).trans_le (hB_mono.monotone (Nat.le_of_not_lt hle))
      omega
    obtain ⟨k, hk⟩ : ∃ k : ℕ, idx n = k + 1 := ⟨idx n - 1, by omega⟩
    have hKk : K ≤ k := by omega
    have hb := hC n k hk
    have hdiv : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / ((K : ℝ) + 1) := by gcongr
    exact ⟨hb.1.trans hdiv, by linarith [hb.2]⟩
  refine M.optimalRate_le q ⟨C, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
    refine ⟨B K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (C n).blockErrorProb_nonneg]
    exact (hbound_ge K n hn).1.trans_lt hK
  · refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
    refine limsup_le_of_le (isCoboundedUnder_le_codeRate M q C) ?_
    exact eventually_atTop.2 ⟨B K, fun n hn ↦ by linarith [(hbound_ge K n hn).2]⟩

/-- Exact characterization of the optimal zero-error rate $R_0^*$ as
$\limsup_{n \to \infty} R_{n,0}^*$. -/
theorem optimalZeroErrorRate_eq_limsup_minZeroErrorBlockRate (M : NFCBNetwork K N α) (q : ℕ) :
    M.optimalZeroErrorRate q = limsup (fun n ↦ M.minZeroErrorBlockRate q n) atTop := by
  classical
  set L₀ : ℝ := limsup (fun n ↦ M.minZeroErrorBlockRate q n) atTop
  have hle : L₀ ≤ M.optimalZeroErrorRate q := by
    rw [optimalZeroErrorRate_def]
    refine le_csInf ⟨pmfEntropyBase q M.sourcePMF, M.isZeroErrorAchievableRate_sourceEntropy q⟩ ?_
    rintro R₀ ⟨C, hzero, hrate⟩
    have hev : ∀ᶠ n in atTop, M.minZeroErrorBlockRate q n ≤ (C n).codeRate q := by
      refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
      rw [minZeroErrorBlockRate_def]
      exact M.minBlockRate_le_codeRate q n (C n)
        ((NFCBCode.isZeroError_iff _).1 (hzero n hn) ▸ le_rfl)
    exact (limsup_le_limsup hev (isCoboundedUnder_le_minBlockRate M q 0)
      (isBoundedUnder_le_codeRate M q C)).trans hrate
  refine le_antisymm ?_ hle
  have hpick : ∀ n : ℕ, ∃ C : NFCBCode M n (Fin n → Fin N → α),
      C.IsZeroError ∧ C.codeRate q < M.minZeroErrorBlockRate q n + (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hlt : M.minBlockRate q n 0 < M.minZeroErrorBlockRate q n + (1 : ℝ) / ((n : ℝ) + 1) := by
      rw [minZeroErrorBlockRate_def]
      exact lt_add_of_pos_right _ hpos
    rw [minBlockRate_def] at hlt
    obtain ⟨r, ⟨C, hCerr, rfl⟩, hrlt⟩ :=
      exists_lt_of_csInf_lt (nonempty_blockRateSet M q n le_rfl) hlt
    exact ⟨C, (NFCBCode.isZeroError_iff _).2 (le_antisymm hCerr C.blockErrorProb_nonneg), hrlt⟩
  choose C hC using hpick
  refine M.optimalZeroErrorRate_le q ⟨C, fun n _ ↦ (hC n).1, ?_⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hη2 : 0 < η / 2 := half_pos hη
  have hev₁ : ∀ᶠ n : ℕ in atTop, M.minZeroErrorBlockRate q n < L₀ + η / 2 :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right L₀ hη2)
      (isBoundedUnder_le_minBlockRate M q le_rfl)
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη2
  have hev₂ : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < η / 2 :=
    eventually_atTop.2 ⟨K, fun n hn ↦
      (show (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((K : ℝ) + 1) by gcongr).trans_lt hK⟩
  refine limsup_le_of_le (isCoboundedUnder_le_codeRate M q C) ?_
  filter_upwards [hev₁, hev₂] with n h₁ h₂
  linarith [(hC n).2]

end NFCBNetwork

/-! ### Concrete binary XOR broadcast non-vacuity witness -/

/-- Concrete two-receiver, two-source binary NFCB model with uniform `Bool` sources where
receiver `0` observes bit `0`, receiver `1` observes bit `1`, and both demand `xor (x 0) (x 1)`. -/
noncomputable def xorBroadcastNetwork : NFCBNetwork 2 2 Bool where
  sourcePMF := PMF.uniformFintype (Fin 2 → Bool)
  sideInfoIdx i := match i with
    | ⟨0, _⟩ => {0}
    | ⟨1, _⟩ => {1}
  demand _ x := xor (x 0) (x 1)

/-- Definitional unfolding of `xorBroadcastNetwork`. -/
theorem xorBroadcastNetwork_def :
    xorBroadcastNetwork =
      { sourcePMF := PMF.uniformFintype (Fin 2 → Bool)
        sideInfoIdx := fun i ↦ match i with | ⟨0, _⟩ => {0} | ⟨1, _⟩ => {1}
        demand := fun _ x ↦ xor (x 0) (x 1) } := by rfl

/-- Zero-error 1-bit-per-letter block code for `xorBroadcastNetwork` broadcasting the coordinatewise
XOR vector. -/
def xorBroadcastCode (n : ℕ) : NFCBCode xorBroadcastNetwork n (Fin n → Bool) where
  enc x t := xor (x t 0) (x t 1)
  dec _ m _ := m

/-- Definitional unfolding of `xorBroadcastCode`. -/
theorem xorBroadcastCode_def (n : ℕ) :
    xorBroadcastCode n =
      { enc := fun x t ↦ xor (x t 0) (x t 1)
        dec := fun _ m _ ↦ m } := by rfl

private lemma pmfEntropyBase_uniformFintype_two_bool :
    pmfEntropyBase 2 (PMF.uniformFintype Bool) = 1 := by
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hent : pmfShannonEntropyReal (PMF.uniformFintype Bool) = Real.log (Fintype.card Bool) :=
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, hent]
  norm_num [div_self hlog]

private lemma pmfEntropyBase_uniformFintype_fin2_bool :
    pmfEntropyBase 2 (PMF.uniformFintype (Fin 2 → Bool)) = 2 := by
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have hent : pmfShannonEntropyReal (PMF.uniformFintype (Fin 2 → Bool)) =
      Real.log (Fintype.card (Fin 2 → Bool)) :=
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin 2 → Bool))).2 rfl
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, hent]
  have hcard : (Fintype.card (Fin 2 → Bool) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
  rw [hcard, Real.log_pow]
  field_simp [hlog]
  push_cast
  ring

private lemma map_xor_uniformFintype_fin2_bool :
    (PMF.uniformFintype (Fin 2 → Bool)).map (fun x : Fin 2 → Bool ↦ xor (x 0) (x 1)) =
      PMF.uniformFintype Bool := by
  ext b
  rw [PMF.map_apply, tsum_fintype, PMF.uniformFintype_apply]
  simp only [PMF.uniformFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have htwo : (2 : ℝ≥0∞)⁻¹ = (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := by
    rw [← two_mul]
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
  cases b
  · simp [e, htwo]; ring
  · simp [e, htwo]

private lemma map_xorBroadcastCode_enc (n : ℕ) :
    (xorBroadcastNetwork.blockSourcePMF n).map (xorBroadcastCode n).enc =
      PMF.pi (fun _ : Fin n ↦ PMF.uniformFintype Bool) := by
  ext m
  have hsrc : xorBroadcastNetwork.sourcePMF = PMF.uniformFintype (Fin 2 → Bool) := by
    rw [xorBroadcastNetwork_def]
  have henc : (xorBroadcastCode n).enc = fun x t ↦ xor (x t 0) (x t 1) := by
    rw [xorBroadcastCode_def]
  rw [NFCBNetwork.blockSourcePMF_def, hsrc, henc, PMF.map_apply, tsum_fintype, PMF.pi_apply]
  have hprod :
      ∏ t : Fin n, PMF.uniformFintype Bool (m t) =
        ∏ t : Fin n, ∑ x : Fin 2 → Bool,
          (if m t = xor (x 0) (x 1) then PMF.uniformFintype (Fin 2 → Bool) x else 0) := by
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hm := congrArg (fun p : PMF Bool ↦ p (m t)) map_xor_uniformFintype_fin2_bool
    rw [PMF.map_apply, tsum_fintype] at hm
    rw [← hm]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> rfl
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PMF.pi_apply]
  by_cases h : m = fun t ↦ xor (x t 0) (x t 1)
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hex : ∃ t : Fin n, m t ≠ xor (x t 0) (x t 1) := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨t₀, ht₀⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).symm

/-- Non-vacuity witness on the binary two-receiver XOR broadcast model: the demands are compatible,
`xorBroadcastCode n` is zero-error with rate `1` for every `n ≥ 1` (strictly below the source
entropy `2`), and both `optimalZeroErrorRate` and `optimalRate` are at most `1`. -/
theorem exists_xorBroadcast_witness :
    AreCompatiblePair (fun p : Bool × Bool ↦ xor p.1 p.2) (fun p : Bool × Bool ↦ xor p.1 p.2) ∧
    AreCompatibleDemands xorBroadcastNetwork.sideInfo xorBroadcastNetwork.demand ∧
    (∀ n : ℕ, (xorBroadcastCode n).IsZeroError) ∧
    (∀ n : ℕ, 1 ≤ n → (xorBroadcastCode n).codeRate 2 = 1) ∧
    xorBroadcastNetwork.optimalZeroErrorRate 2 ≤ 1 ∧
    xorBroadcastNetwork.optimalRate 2 ≤ 1 ∧
    pmfEntropyBase 2 xorBroadcastNetwork.sourcePMF = 2 := by
  have hzero : ∀ n : ℕ, (xorBroadcastCode n).IsZeroError := by
    intro n
    rw [NFCBCode.isZeroError_iff, NFCBCode.blockErrorProb_eq_zero_iff]
    intro x _ i
    ext t
    simp [xorBroadcastCode_def, xorBroadcastNetwork_def]
  have hrate : ∀ n : ℕ, 1 ≤ n → (xorBroadcastCode n).codeRate 2 = 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [NFCBCode.codeRate_def, map_xorBroadcastCode_enc, pmfEntropyBase_pi_const,
      pmfEntropyBase_uniformFintype_two_bool, mul_one, div_self hn_pos.ne']
  have hach0 : xorBroadcastNetwork.IsZeroErrorAchievableRate 2 1 := by
    refine xorBroadcastNetwork.isZeroErrorAchievableRate_of_codes 2 xorBroadcastCode
      (fun n _ ↦ hzero n) ?_
    refine limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun n ↦ (xorBroadcastCode n).codeRate_nonneg 2) ?_
    exact eventually_atTop.2 ⟨1, fun n hn ↦ (hrate n hn).le⟩
  have hopt0 : xorBroadcastNetwork.optimalZeroErrorRate 2 ≤ 1 :=
    xorBroadcastNetwork.optimalZeroErrorRate_le 2 hach0
  have hcompat_demands :
      AreCompatibleDemands xorBroadcastNetwork.sideInfo xorBroadcastNetwork.demand := by
    refine ⟨fun x _ ↦ xor (x 0) (x 1), fun i x y _ ↦ ?_⟩
    simp only [xorBroadcastNetwork_def]
    exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  exact ⟨areCompatiblePair_self _, hcompat_demands, hzero, hrate, hopt0,
    (xorBroadcastNetwork.optimalRate_le_optimalZeroErrorRate 2).trans hopt0,
    pmfEntropyBase_uniformFintype_fin2_bool⟩

end InformationTheory
