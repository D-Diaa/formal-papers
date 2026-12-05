module

public import PaperLib.Logic.ReverseMathematics.ArithmeticalFormula
public import PaperLib.Logic.ReverseMathematics.Basic

/-!
# Relativized Henkin Type Hierarchies, Higher-Order Subsystems, and Leftmost-Branch $\mathsf{WKL}_0$

This module formalizes seven-sorted relativized Henkin type hierarchies ($\mathcal{L}_\omega$),
set-code projections, modular higher-order subsystems from $\mathsf{RCA}_0^\omega$ through
$\mathsf{Z}_2^\Omega$, leftmost-branch $\mathsf{WKL}_0$ in $\mathsf{ACA}_0^\omega$, carrier
completeness under $\mathsf{Z}_2^\Omega$, and separating counterhierarchies.

## Main declarations

- `encodeSeqNatPair`, `decodePairNat`, `decodePairSeq`, `bddMin`, `unbddMin`, `IsCodedBinaryTree`,
  `IsInfiniteCodedTree`, `IsBinaryBranch`, `allZeroTree`, `HenkinHierarchy`,
  `HenkinHierarchy.instCompleteLattice`, `HenkinHierarchy.RepresentsRealSet`,
  `HenkinHierarchy.HasOpenSetCode`, `HenkinHierarchy.HasClosedSetCode`,
  `HenkinHierarchy.RepresentsNatSet`, `HenkinHierarchy.omegaModel`.
- `HenkinHierarchy.IsRCA0Omega`, `HenkinHierarchy.ModelsExists2`, `HenkinHierarchy.HasArithClosure`,
  `HenkinHierarchy.IsACA0Omega`, `HenkinHierarchy.ModelsWKL0`, `HenkinHierarchy.ModelsSuslin2`,
  `HenkinHierarchy.IsZ2Omega`, `HenkinHierarchy.IsZ2BigOmega`, `HenkinHierarchy.ModelsQFAC01`,
  `HenkinHierarchy.ModelsSigmaInd`, `HenkinHierarchy.IsACA0Omega.modelsWKL0`,
  `HenkinHierarchy.IsZ2BigOmega.omegaModel_eq_univ`, `HenkinHierarchy.IsZ2BigOmega.seqs_eq_univ`,
  `HenkinHierarchy.IsZ2BigOmega.reals_eq_univ`, `HenkinHierarchy.IsZ2BigOmega.isZ2Omega`,
  `HenkinHierarchy.not_modelsWKL0_allZeroTreeHierarchy`,
  `HenkinHierarchy.not_modelsSigmaInd_spikeHierarchy`,
  `HenkinHierarchy.not_modelsQFAC01_spikeHierarchy`.
-/

@[expose] public section

section CombinatorsAndBinaryTrees

/-- $\{0, 1\}$-valued pair encoding $\mathrm{enc}(f, n) : \mathbb{N} \to \mathbb{N}$ placing
$\mathbf{1}_{j = n}$ on fiber $0$ and $\mathbf{1}_{j = f(k)}$ on fiber $k + 1$. -/
def encodeSeqNatPair (f : ℕ → ℕ) (n p : ℕ) : ℕ :=
  if p.unpair.1 = 0 then (if p.unpair.2 = n then 1 else 0)
  else (if p.unpair.2 = f (p.unpair.1 - 1) then 1 else 0)

/-- Definitional unfolding of `encodeSeqNatPair`. -/
theorem encodeSeqNatPair_def (f : ℕ → ℕ) (n p : ℕ) : encodeSeqNatPair f n p =
    if p.unpair.1 = 0 then (if p.unpair.2 = n then 1 else 0)
    else (if p.unpair.2 = f (p.unpair.1 - 1) then 1 else 0) := rfl

/-- Every value of `encodeSeqNatPair` is at most $1$. -/
theorem encodeSeqNatPair_le_one (f : ℕ → ℕ) (n p : ℕ) : encodeSeqNatPair f n p ≤ 1 := by
  rw [encodeSeqNatPair_def]; split_ifs <;> omega

/-- On fiber $0$, `encodeSeqNatPair f n` equals the indicator of $j = n$. -/
@[simp, grind =] theorem encodeSeqNatPair_pair_zero (f : ℕ → ℕ) (n j : ℕ) :
    encodeSeqNatPair f n (Nat.pair 0 j) = if j = n then 1 else 0 := by simp [encodeSeqNatPair_def]

/-- On fiber $k + 1$, `encodeSeqNatPair f n` equals the indicator of $j = f(k)$. -/
@[simp, grind =] theorem encodeSeqNatPair_pair_succ (f : ℕ → ℕ) (n k j : ℕ) :
    encodeSeqNatPair f n (Nat.pair (k + 1) j) = if j = f k then 1 else 0 := by
  simp [encodeSeqNatPair_def]

/-- Bounded minimization $\mu_{<b}(h)(n)$, returning the least $m < b(n)$ with
$h(\langle n, m \rangle) = 0$ or $b(n)$ if none exists. -/
def bddMin (b h : ℕ → ℕ) (n : ℕ) : ℕ :=
  if hex : ∃ m < b n, h (Nat.pair n m) = 0 then Nat.find hex else b n

/-- Definitional unfolding of `bddMin`. -/
theorem bddMin_def (b h : ℕ → ℕ) (n : ℕ) :
    bddMin b h n = if hex : ∃ m < b n, h (Nat.pair n m) = 0 then Nat.find hex else b n := rfl

/-- Bounded minimization never exceeds the bound $b(n)$. -/
theorem bddMin_le (b h : ℕ → ℕ) (n : ℕ) : bddMin b h n ≤ b n := by
  rw [bddMin_def]; split_ifs with hex; exacts [(Nat.find_spec hex).1.le, le_rfl]

/-- `bddMin b h n < b n` iff some $m < b(n)$ satisfies $h(\langle n, m \rangle) = 0$. -/
@[simp, grind =] theorem bddMin_lt_iff {b h : ℕ → ℕ} {n : ℕ} :
    bddMin b h n < b n ↔ ∃ m < b n, h (Nat.pair n m) = 0 := by
  rw [bddMin_def]; split_ifs with hex
  · exact ⟨fun _ ↦ hex, fun _ ↦ (Nat.find_spec hex).1⟩
  · exact ⟨fun hlt ↦ False.elim ((lt_irrefl _) hlt), fun h ↦ False.elim (hex h)⟩

/-- Specification of `bddMin b h n` when a witness below $b(n)$ exists. -/
theorem bddMin_spec {b h : ℕ → ℕ} {n : ℕ} (hex : ∃ m < b n, h (Nat.pair n m) = 0) :
    bddMin b h n < b n ∧ h (Nat.pair n (bddMin b h n)) = 0 ∧
      ∀ m < bddMin b h n, h (Nat.pair n m) ≠ 0 := by
  rw [bddMin_def, dite_eq_left hex]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun m hm h0 ↦ Nat.find_min hex hm ⟨hm.trans (Nat.find_spec hex).1, h0⟩⟩

/-- When no $m < b(n)$ satisfies $h(\langle n, m \rangle) = 0$, `bddMin b h n` equals $b(n)$. -/
theorem bddMin_eq_of_forall_ne_zero {b h : ℕ → ℕ} {n : ℕ}
    (hall : ∀ m < b n, h (Nat.pair n m) ≠ 0) : bddMin b h n = b n := by
  rw [bddMin_def, dite_eq_right fun ⟨m, hm, h0⟩ ↦ hall m hm h0]

/-- Unbounded minimization $\mu(h)(n)$, returning the least $m \in \mathbb{N}$ with
$h(\langle n, m \rangle) = 0$ or $0$ if none exists. -/
noncomputable def unbddMin (h : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical exact if hex : ∃ m : ℕ, h (Nat.pair n m) = 0 then Nat.find hex else 0

/-- Definitional unfolding of `unbddMin`. -/
theorem unbddMin_def (h : ℕ → ℕ) (n : ℕ) :
    unbddMin h n = @dite ℕ (∃ m : ℕ, h (Nat.pair n m) = 0) (Classical.propDecidable _)
      (fun hex ↦ Nat.find hex) (fun _ ↦ 0) := rfl

/-- Specification of `unbddMin h n` when some $m$ satisfies $h(\langle n, m \rangle) = 0$. -/
theorem unbddMin_spec {h : ℕ → ℕ} {n : ℕ} (hex : ∃ m : ℕ, h (Nat.pair n m) = 0) :
    h (Nat.pair n (unbddMin h n)) = 0 := by
  rw [unbddMin_def, dite_eq_left hex]; exact Nat.find_spec hex

/-- Minimality of `unbddMin h n`: every $m$ with $h(\langle n, m \rangle) = 0$ bounds it above. -/
theorem unbddMin_le {h : ℕ → ℕ} {n m : ℕ} (hm : h (Nat.pair n m) = 0) : unbddMin h n ≤ m := by
  have hex : ∃ k : ℕ, h (Nat.pair n k) = 0 := ⟨m, hm⟩
  rw [unbddMin_def, dite_eq_left hex]; exact Nat.find_min' hex hm

/-- Every $m < \mathrm{unbddMin}\;h\;n$ satisfies $h(\langle n, m \rangle) \ne 0$. -/
theorem unbddMin_lt_imp_ne_zero {h : ℕ → ℕ} {n m : ℕ} (hlt : m < unbddMin h n) :
    h (Nat.pair n m) ≠ 0 := fun hm ↦ not_le_of_gt hlt (unbddMin_le hm)

/-- When no $m$ satisfies $h(\langle n, m \rangle) = 0$, `unbddMin h n` defaults to $0$. -/
theorem unbddMin_eq_zero_of_forall_ne_zero {h : ℕ → ℕ} {n : ℕ}
    (hall : ∀ m : ℕ, h (Nat.pair n m) ≠ 0) : unbddMin h n = 0 := by
  rw [unbddMin_def, dite_eq_right (not_exists.mpr hall)]

/-- Left-inverse number decoder recovering $n$ from $\alpha = \mathrm{enc}(f, n)$ on fiber $0$. -/
noncomputable def decodePairNat (α : ℕ → ℕ) : ℕ :=
  unbddMin (fun p ↦ 1 - α (Nat.pair 0 p.unpair.2)) 0

/-- Definitional unfolding of `decodePairNat`. -/
theorem decodePairNat_def (α : ℕ → ℕ) :
    decodePairNat α = unbddMin (fun p ↦ 1 - α (Nat.pair 0 p.unpair.2)) 0 := rfl

/-- Left-inverse sequence decoder recovering $f$ from $\alpha = \mathrm{enc}(f, n)$. -/
noncomputable def decodePairSeq (α : ℕ → ℕ) (k : ℕ) : ℕ :=
  unbddMin (fun p ↦ 1 - α (Nat.pair (p.unpair.1 + 1) p.unpair.2)) k

/-- Definitional unfolding of `decodePairSeq`. -/
theorem decodePairSeq_def (α : ℕ → ℕ) (k : ℕ) :
    decodePairSeq α k = unbddMin (fun p ↦ 1 - α (Nat.pair (p.unpair.1 + 1) p.unpair.2)) k := rfl

/-- `decodePairNat` recovers $n$ from `encodeSeqNatPair f n`. -/
@[simp, grind =] theorem decodePairNat_encodeSeqNatPair (f : ℕ → ℕ) (n : ℕ) :
    decodePairNat (encodeSeqNatPair f n) = n := by
  let g : ℕ → ℕ := fun p ↦ 1 - encodeSeqNatPair f n (Nat.pair 0 p.unpair.2)
  change unbddMin g 0 = n; by_contra hne
  have hspec : 1 - encodeSeqNatPair f n (Nat.pair 0 (Nat.pair 0 (unbddMin g 0)).unpair.2) = 0 :=
    unbddMin_spec (h := g) (n := 0) ⟨n, by simp [g]⟩
  rw [Nat.unpair_pair, encodeSeqNatPair_pair_zero, ite_eq_right hne] at hspec
  exact Nat.one_ne_zero hspec

/-- Pointwise recovery of $f(k)$ by `decodePairSeq` on `encodeSeqNatPair f n`. -/
@[simp, grind =] theorem decodePairSeq_encodeSeqNatPair_apply (f : ℕ → ℕ) (n k : ℕ) :
    decodePairSeq (encodeSeqNatPair f n) k = f k := by
  let g : ℕ → ℕ := fun p ↦ 1 - encodeSeqNatPair f n (Nat.pair (p.unpair.1 + 1) p.unpair.2)
  change unbddMin g k = f k; by_contra hne
  have hspec : 1 - encodeSeqNatPair f n
      (Nat.pair ((Nat.pair k (unbddMin g k)).unpair.1 + 1)
        (Nat.pair k (unbddMin g k)).unpair.2) = 0 :=
    unbddMin_spec (h := g) (n := k) ⟨f k, by simp [g]⟩
  rw [Nat.unpair_pair, encodeSeqNatPair_pair_succ, ite_eq_right hne] at hspec
  exact Nat.one_ne_zero hspec

/-- `decodePairSeq` recovers $f$ from `encodeSeqNatPair f n`. -/
@[simp, grind =] theorem decodePairSeq_encodeSeqNatPair (f : ℕ → ℕ) (n : ℕ) :
    decodePairSeq (encodeSeqNatPair f n) = f := funext (decodePairSeq_encodeSeqNatPair_apply f n)

/-- Injectivity equivalence for `encodeSeqNatPair`. -/
@[simp, grind =] theorem encodeSeqNatPair_inj {f₁ f₂ : ℕ → ℕ} {n₁ n₂ : ℕ} :
    encodeSeqNatPair f₁ n₁ = encodeSeqNatPair f₂ n₂ ↔ f₁ = f₂ ∧ n₁ = n₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  · rw [← decodePairSeq_encodeSeqNatPair f₁ n₁, ← decodePairSeq_encodeSeqNatPair f₂ n₂, h]
  · rw [← decodePairNat_encodeSeqNatPair f₁ n₁, ← decodePairNat_encodeSeqNatPair f₂ n₂, h]

/-- Uncurried `encodeSeqNatPair` is injective on $(\mathbb{N} \to \mathbb{N}) \times \mathbb{N}$. -/
theorem injective_uncurry_encodeSeqNatPair :
    Function.Injective (Function.uncurry encodeSeqNatPair) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (encodeSeqNatPair_inj.mp h).1 (encodeSeqNatPair_inj.mp h).2

/-- $T : \mathbb{N} \to \mathbb{N}$ codes a binary tree ($\le 1$ entries, prefix-closed). -/
def IsCodedBinaryTree (T : ℕ → ℕ) : Prop := ∀ σ : List ℕ, T (encodeSeq σ) = 1 →
    (∀ x ∈ σ, x ≤ 1) ∧ ∀ τ : List ℕ, τ <+: σ → T (encodeSeq τ) = 1

/-- Definitional unfolding of `IsCodedBinaryTree`. -/
theorem isCodedBinaryTree_def (T : ℕ → ℕ) : IsCodedBinaryTree T =
    (∀ σ : List ℕ, T (encodeSeq σ) = 1 →
      (∀ x ∈ σ, x ≤ 1) ∧ ∀ τ : List ℕ, τ <+: σ → T (encodeSeq τ) = 1) := rfl

/-- Equivalence characterization of `IsCodedBinaryTree`. -/
@[simp, grind =] theorem isCodedBinaryTree_iff {T : ℕ → ℕ} : IsCodedBinaryTree T ↔
    ∀ σ : List ℕ, T (encodeSeq σ) = 1 →
      (∀ x ∈ σ, x ≤ 1) ∧ ∀ τ : List ℕ, τ <+: σ → T (encodeSeq τ) = 1 := Iff.rfl

/-- $T : \mathbb{N} \to \mathbb{N}$ is an infinite coded tree (a node of every length $n$). -/
def IsInfiniteCodedTree (T : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ σ : List ℕ, σ.length = n ∧ T (encodeSeq σ) = 1

/-- Definitional unfolding of `IsInfiniteCodedTree`. -/
theorem isInfiniteCodedTree_def (T : ℕ → ℕ) :
    IsInfiniteCodedTree T = (∀ n : ℕ, ∃ σ : List ℕ, σ.length = n ∧ T (encodeSeq σ) = 1) := rfl

/-- Equivalence characterization of `IsInfiniteCodedTree`. -/
@[simp, grind =] theorem isInfiniteCodedTree_iff {T : ℕ → ℕ} :
    IsInfiniteCodedTree T ↔ ∀ n : ℕ, ∃ σ : List ℕ, σ.length = n ∧ T (encodeSeq σ) = 1 := Iff.rfl

/-- $f : \mathbb{N} \to \mathbb{N}$ is an infinite binary branch of $T$. -/
def IsBinaryBranch (T f : ℕ → ℕ) : Prop := (∀ n : ℕ, f n ≤ 1) ∧ ∀ n : ℕ, T (encodeNatPrefix f n) = 1

/-- Definitional unfolding of `IsBinaryBranch`. -/
theorem isBinaryBranch_def (T f : ℕ → ℕ) :
    IsBinaryBranch T f = ((∀ n : ℕ, f n ≤ 1) ∧ ∀ n : ℕ, T (encodeNatPrefix f n) = 1) := rfl

/-- Equivalence characterization of `IsBinaryBranch`. -/
@[simp, grind =] theorem isBinaryBranch_iff {T f : ℕ → ℕ} :
    IsBinaryBranch T f ↔ (∀ n : ℕ, f n ≤ 1) ∧ ∀ n : ℕ, T (encodeNatPrefix f n) = 1 := Iff.rfl

/-- The constant-$1$ sequence does not code a binary tree, since $[2]$ has entry $2 > 1$. -/
theorem not_isCodedBinaryTree_const_one : ¬ IsCodedBinaryTree (fun _ ↦ 1) := by
  intro h; have h2 := (h [2] rfl).1 2 List.mem_cons_self; omega

/-- The constant-$0$ sequence vacuously codes the empty binary tree. -/
theorem isCodedBinaryTree_const_zero : IsCodedBinaryTree (fun _ ↦ 0) := by rintro _ ⟨⟩

/-- The constant-$0$ sequence is not an infinite coded tree. -/
theorem not_isInfiniteCodedTree_const_zero : ¬ IsInfiniteCodedTree (fun _ ↦ 0) := by
  intro h; obtain ⟨_, _, ⟨⟩⟩ := h 0

/-- Canonical all-zeros binary tree $T_0 : \mathbb{N} \to \mathbb{N}$. -/
def allZeroTree (s : ℕ) : ℕ := if ∀ x ∈ decodeSeq s, x = 0 then 1 else 0

/-- Definitional unfolding of `allZeroTree`. -/
theorem allZeroTree_def (s : ℕ) : allZeroTree s = if ∀ x ∈ decodeSeq s, x = 0 then 1 else 0 := rfl

/-- The empty sequence code $0$ belongs to `allZeroTree`. -/
@[simp, grind =] theorem allZeroTree_zero : allZeroTree 0 = 1 := by simp [allZeroTree_def]

/-- `allZeroTree (encodeSeq σ) = 1` iff every entry of $\sigma$ is $0$. -/
@[simp, grind =] theorem allZeroTree_encodeSeq_eq_one_iff {σ : List ℕ} :
    allZeroTree (encodeSeq σ) = 1 ↔ ∀ x ∈ σ, x = 0 := by
  by_cases h : ∀ x ∈ σ, x = 0 <;> simp [allZeroTree_def, h]

/-- `allZeroTree` codes a binary tree. -/
theorem isCodedBinaryTree_allZeroTree : IsCodedBinaryTree allZeroTree := by
  intro σ hσ; rw [allZeroTree_encodeSeq_eq_one_iff] at hσ
  exact ⟨fun x hx ↦ by rw [hσ x hx]; omega, fun τ ⟨w, hw⟩ ↦ allZeroTree_encodeSeq_eq_one_iff.mpr
    fun x hx ↦ hσ x (hw ▸ List.mem_append_left w hx)⟩

/-- `allZeroTree` is an infinite coded tree, witnessed by `List.replicate n 0`. -/
theorem isInfiniteCodedTree_allZeroTree : IsInfiniteCodedTree allZeroTree :=
  fun n ↦ ⟨List.replicate n 0, List.length_replicate,
    allZeroTree_encodeSeq_eq_one_iff.mpr fun _ hx ↦ List.eq_of_mem_replicate hx⟩

/-- The constant-$0$ sequence is an infinite binary branch of `allZeroTree`. -/
theorem isBinaryBranch_allZeroTree_const_zero : IsBinaryBranch allZeroTree (fun _ ↦ 0) := by
  refine ⟨fun _ ↦ Nat.zero_le 1, fun n ↦ ?_⟩
  rw [← encodeSeq_ofFn_eq_encodeNatPrefix, allZeroTree_encodeSeq_eq_one_iff]; simp

/-- `allZeroTree` is not an infinite binary branch of itself since `allZeroTree 0 = 1`. -/
theorem not_isBinaryBranch_allZeroTree_self : ¬ IsBinaryBranch allZeroTree allZeroTree := by
  rintro ⟨_, hbr⟩; have h1 := hbr 1
  rw [← encodeSeq_ofFn_eq_encodeNatPrefix, allZeroTree_encodeSeq_eq_one_iff] at h1
  have h0 : allZeroTree 0 = 0 := h1 (allZeroTree 0) (by simp)
  rw [allZeroTree_zero] at h0; exact Nat.one_ne_zero h0

end CombinatorsAndBinaryTrees

section HierarchyLatticeAndSetCodes

/-- Seven-sorted relativized Henkin type hierarchy $\mathcal{M}$ in $\mathcal{L}_\omega$. -/
@[ext]
structure HenkinHierarchy where
  /-- Number-sequence carrier $\mathcal{S} \subseteq \mathbb{N}^{\mathbb{N}}$. -/
  seqs : Set (ℕ → ℕ)
  /-- Real-number carrier $\mathcal{R} \subseteq \mathbb{R}$. -/
  reals : Set ℝ
  /-- Real-sequence carrier $\mathcal{R}^{\mathbb{N}} \subseteq \mathbb{R}^{\mathbb{N}}$. -/
  realSeqs : Set (ℕ → ℝ)
  /-- Real-function carrier $\mathcal{F} \subseteq \mathbb{R}^{\mathbb{R}}$. -/
  realFuns : Set (ℝ → ℝ)
  /-- Type-2 functional carrier $\mathcal{B}_1 \subseteq \mathbb{N}^{\mathbb{N}} \to \mathbb{N}$. -/
  baireFuns1 : Set ((ℕ → ℕ) → ℕ)
  /-- Parameterized type-2 functional carrier $\mathcal{B}_2$. -/
  baireFuns2 : Set ((ℕ → ℕ) → ℕ → ℕ)
  /-- Type-3 functional carrier $\mathcal{T}_3$. -/
  type3Funs : Set (((ℕ → ℕ) → ℕ) → ℕ)

namespace HenkinHierarchy

/-- Simultaneous carrier-inclusion ordering on `HenkinHierarchy`. -/
instance instLE : LE HenkinHierarchy where
  le M₁ M₂ := M₁.seqs ⊆ M₂.seqs ∧ M₁.reals ⊆ M₂.reals ∧ M₁.realSeqs ⊆ M₂.realSeqs ∧
    M₁.realFuns ⊆ M₂.realFuns ∧ M₁.baireFuns1 ⊆ M₂.baireFuns1 ∧
    M₁.baireFuns2 ⊆ M₂.baireFuns2 ∧ M₁.type3Funs ⊆ M₂.type3Funs

/-- Order characterization on `HenkinHierarchy` by componentwise carrier inclusion. -/
theorem le_iff {M₁ M₂ : HenkinHierarchy} : M₁ ≤ M₂ ↔
    M₁.seqs ⊆ M₂.seqs ∧ M₁.reals ⊆ M₂.reals ∧ M₁.realSeqs ⊆ M₂.realSeqs ∧
      M₁.realFuns ⊆ M₂.realFuns ∧ M₁.baireFuns1 ⊆ M₂.baireFuns1 ∧
      M₁.baireFuns2 ⊆ M₂.baireFuns2 ∧ M₁.type3Funs ⊆ M₂.type3Funs := Iff.rfl

/-- Full classical Henkin hierarchy $\mathcal{V}_\omega$ (`⊤`). -/
instance instTop : Top HenkinHierarchy := ⟨⟨.univ, .univ, .univ, .univ, .univ, .univ, .univ⟩⟩

/-- Empty Henkin hierarchy $\mathcal{M}_\emptyset$ (`⊥`). -/
instance instBot : Bot HenkinHierarchy := ⟨⟨∅, ∅, ∅, ∅, ∅, ∅, ∅⟩⟩

/-- Componentwise binary union on `HenkinHierarchy`. -/
instance instMax : Max HenkinHierarchy where
  max M₁ M₂ := ⟨M₁.seqs ∪ M₂.seqs, M₁.reals ∪ M₂.reals, M₁.realSeqs ∪ M₂.realSeqs,
    M₁.realFuns ∪ M₂.realFuns, M₁.baireFuns1 ∪ M₂.baireFuns1,
    M₁.baireFuns2 ∪ M₂.baireFuns2, M₁.type3Funs ∪ M₂.type3Funs⟩

/-- Componentwise binary intersection on `HenkinHierarchy`. -/
instance instMin : Min HenkinHierarchy where
  min M₁ M₂ := ⟨M₁.seqs ∩ M₂.seqs, M₁.reals ∩ M₂.reals, M₁.realSeqs ∩ M₂.realSeqs,
    M₁.realFuns ∩ M₂.realFuns, M₁.baireFuns1 ∩ M₂.baireFuns1,
    M₁.baireFuns2 ∩ M₂.baireFuns2, M₁.type3Funs ∩ M₂.type3Funs⟩

/-- Componentwise arbitrary union on `HenkinHierarchy`. -/
instance instSupSet : SupSet HenkinHierarchy where
  sSup S := ⟨⋃ M ∈ S, M.seqs, ⋃ M ∈ S, M.reals, ⋃ M ∈ S, M.realSeqs,
    ⋃ M ∈ S, M.realFuns, ⋃ M ∈ S, M.baireFuns1, ⋃ M ∈ S, M.baireFuns2, ⋃ M ∈ S, M.type3Funs⟩

/-- Componentwise arbitrary intersection on `HenkinHierarchy`. -/
instance instInfSet : InfSet HenkinHierarchy where
  sInf S := ⟨⋂ M ∈ S, M.seqs, ⋂ M ∈ S, M.reals, ⋂ M ∈ S, M.realSeqs,
    ⋂ M ∈ S, M.realFuns, ⋂ M ∈ S, M.baireFuns1, ⋂ M ∈ S, M.baireFuns2, ⋂ M ∈ S, M.type3Funs⟩

/-- Sequence carrier of `⊤`. -/
@[simp] theorem top_seqs : (⊤ : HenkinHierarchy).seqs = Set.univ := rfl

/-- Real carrier of `⊤`. -/
@[simp] theorem top_reals : (⊤ : HenkinHierarchy).reals = Set.univ := rfl

/-- Real-sequence carrier of `⊤`. -/
@[simp] theorem top_realSeqs : (⊤ : HenkinHierarchy).realSeqs = Set.univ := rfl

/-- Real-function carrier of `⊤`. -/
@[simp] theorem top_realFuns : (⊤ : HenkinHierarchy).realFuns = Set.univ := rfl

/-- Type-2 functional carrier of `⊤`. -/
@[simp] theorem top_baireFuns1 : (⊤ : HenkinHierarchy).baireFuns1 = Set.univ := rfl

/-- Parameterized type-2 functional carrier of `⊤`. -/
@[simp] theorem top_baireFuns2 : (⊤ : HenkinHierarchy).baireFuns2 = Set.univ := rfl

/-- Type-3 functional carrier of `⊤`. -/
@[simp] theorem top_type3Funs : (⊤ : HenkinHierarchy).type3Funs = Set.univ := rfl

/-- Sequence carrier of `⊥`. -/
@[simp] theorem bot_seqs : (⊥ : HenkinHierarchy).seqs = ∅ := rfl

/-- Real carrier of `⊥`. -/
@[simp] theorem bot_reals : (⊥ : HenkinHierarchy).reals = ∅ := rfl

/-- Real-sequence carrier of `⊥`. -/
@[simp] theorem bot_realSeqs : (⊥ : HenkinHierarchy).realSeqs = ∅ := rfl

/-- Real-function carrier of `⊥`. -/
@[simp] theorem bot_realFuns : (⊥ : HenkinHierarchy).realFuns = ∅ := rfl

/-- Type-2 functional carrier of `⊥`. -/
@[simp] theorem bot_baireFuns1 : (⊥ : HenkinHierarchy).baireFuns1 = ∅ := rfl

/-- Parameterized type-2 functional carrier of `⊥`. -/
@[simp] theorem bot_baireFuns2 : (⊥ : HenkinHierarchy).baireFuns2 = ∅ := rfl

/-- Type-3 functional carrier of `⊥`. -/
@[simp] theorem bot_type3Funs : (⊥ : HenkinHierarchy).type3Funs = ∅ := rfl

/-- Partial order on `HenkinHierarchy` by simultaneous carrier inclusion. -/
instance instPartialOrder : PartialOrder HenkinHierarchy where
  le_refl _ := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
    h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.1.trans h₂.2.2.2.2.1,
    h₁.2.2.2.2.2.1.trans h₂.2.2.2.2.2.1, h₁.2.2.2.2.2.2.trans h₂.2.2.2.2.2.2⟩
  le_antisymm _ _ h₁ h₂ := HenkinHierarchy.ext (h₁.1.antisymm h₂.1) (h₁.2.1.antisymm h₂.2.1)
    (h₁.2.2.1.antisymm h₂.2.2.1) (h₁.2.2.2.1.antisymm h₂.2.2.2.1)
    (h₁.2.2.2.2.1.antisymm h₂.2.2.2.2.1) (h₁.2.2.2.2.2.1.antisymm h₂.2.2.2.2.2.1)
    (h₁.2.2.2.2.2.2.antisymm h₂.2.2.2.2.2.2)

/-- Complete lattice structure on `HenkinHierarchy` ordered by simultaneous carrier inclusion. -/
instance instCompleteLattice : CompleteLattice HenkinHierarchy := Function.Injective.completeLattice
    (fun M ↦ (M.seqs, M.reals, M.realSeqs, M.realFuns, M.baireFuns1, M.baireFuns2, M.type3Funs))
    (fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ h ↦ by cases h; rfl)
    (fun {_ _} ↦ by simp [le_iff])
    (fun {_ _} ↦ by simp [lt_iff_le_not_ge, le_iff, and_assoc])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by ext <;> simp [sSup, Prod.fst_iSup, Prod.snd_iSup])
    (fun _ ↦ by ext <;> simp [sInf, Prod.fst_iInf, Prod.snd_iInf]) rfl rfl

/-- Sequence carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_seqs (M₁ M₂ : HenkinHierarchy) : (M₁ ⊔ M₂).seqs = M₁.seqs ∪ M₂.seqs := rfl

/-- Real carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_reals (M₁ M₂ : HenkinHierarchy) : (M₁ ⊔ M₂).reals = M₁.reals ∪ M₂.reals := rfl

/-- Real-sequence carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_realSeqs (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).realSeqs = M₁.realSeqs ∪ M₂.realSeqs := rfl

/-- Real-function carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_realFuns (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).realFuns = M₁.realFuns ∪ M₂.realFuns := rfl

/-- Type-2 functional carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_baireFuns1 (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).baireFuns1 = M₁.baireFuns1 ∪ M₂.baireFuns1 := rfl

/-- Parameterized type-2 functional carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_baireFuns2 (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).baireFuns2 = M₁.baireFuns2 ∪ M₂.baireFuns2 := rfl

/-- Type-3 functional carrier of binary join `M₁ ⊔ M₂`. -/
@[simp] theorem sup_type3Funs (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊔ M₂).type3Funs = M₁.type3Funs ∪ M₂.type3Funs := rfl

/-- Sequence carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_seqs (M₁ M₂ : HenkinHierarchy) : (M₁ ⊓ M₂).seqs = M₁.seqs ∩ M₂.seqs := rfl

/-- Real carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_reals (M₁ M₂ : HenkinHierarchy) : (M₁ ⊓ M₂).reals = M₁.reals ∩ M₂.reals := rfl

/-- Real-sequence carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_realSeqs (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).realSeqs = M₁.realSeqs ∩ M₂.realSeqs := rfl

/-- Real-function carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_realFuns (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).realFuns = M₁.realFuns ∩ M₂.realFuns := rfl

/-- Type-2 functional carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_baireFuns1 (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).baireFuns1 = M₁.baireFuns1 ∩ M₂.baireFuns1 := rfl

/-- Parameterized type-2 functional carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_baireFuns2 (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).baireFuns2 = M₁.baireFuns2 ∩ M₂.baireFuns2 := rfl

/-- Type-3 functional carrier of binary meet `M₁ ⊓ M₂`. -/
@[simp] theorem inf_type3Funs (M₁ M₂ : HenkinHierarchy) :
    (M₁ ⊓ M₂).type3Funs = M₁.type3Funs ∩ M₂.type3Funs := rfl

/-- Sequence carrier of supremum `sSup S`. -/
@[simp] theorem sSup_seqs (S : Set HenkinHierarchy) : (sSup S).seqs = ⋃ M ∈ S, M.seqs := rfl

/-- Real carrier of supremum `sSup S`. -/
@[simp] theorem sSup_reals (S : Set HenkinHierarchy) : (sSup S).reals = ⋃ M ∈ S, M.reals := rfl

/-- Real-sequence carrier of supremum `sSup S`. -/
@[simp] theorem sSup_realSeqs (S : Set HenkinHierarchy) :
    (sSup S).realSeqs = ⋃ M ∈ S, M.realSeqs := rfl

/-- Real-function carrier of supremum `sSup S`. -/
@[simp] theorem sSup_realFuns (S : Set HenkinHierarchy) :
    (sSup S).realFuns = ⋃ M ∈ S, M.realFuns := rfl

/-- Type-2 functional carrier of supremum `sSup S`. -/
@[simp] theorem sSup_baireFuns1 (S : Set HenkinHierarchy) :
    (sSup S).baireFuns1 = ⋃ M ∈ S, M.baireFuns1 := rfl

/-- Parameterized type-2 functional carrier of supremum `sSup S`. -/
@[simp] theorem sSup_baireFuns2 (S : Set HenkinHierarchy) :
    (sSup S).baireFuns2 = ⋃ M ∈ S, M.baireFuns2 := rfl

/-- Type-3 functional carrier of supremum `sSup S`. -/
@[simp] theorem sSup_type3Funs (S : Set HenkinHierarchy) :
    (sSup S).type3Funs = ⋃ M ∈ S, M.type3Funs := rfl

/-- Sequence carrier of infimum `sInf S`. -/
@[simp] theorem sInf_seqs (S : Set HenkinHierarchy) : (sInf S).seqs = ⋂ M ∈ S, M.seqs := rfl

/-- Real carrier of infimum `sInf S`. -/
@[simp] theorem sInf_reals (S : Set HenkinHierarchy) : (sInf S).reals = ⋂ M ∈ S, M.reals := rfl

/-- Real-sequence carrier of infimum `sInf S`. -/
@[simp] theorem sInf_realSeqs (S : Set HenkinHierarchy) :
    (sInf S).realSeqs = ⋂ M ∈ S, M.realSeqs := rfl

/-- Real-function carrier of infimum `sInf S`. -/
@[simp] theorem sInf_realFuns (S : Set HenkinHierarchy) :
    (sInf S).realFuns = ⋂ M ∈ S, M.realFuns := rfl

/-- Type-2 functional carrier of infimum `sInf S`. -/
@[simp] theorem sInf_baireFuns1 (S : Set HenkinHierarchy) :
    (sInf S).baireFuns1 = ⋂ M ∈ S, M.baireFuns1 := rfl

/-- Parameterized type-2 functional carrier of infimum `sInf S`. -/
@[simp] theorem sInf_baireFuns2 (S : Set HenkinHierarchy) :
    (sInf S).baireFuns2 = ⋂ M ∈ S, M.baireFuns2 := rfl

/-- Type-3 functional carrier of infimum `sInf S`. -/
@[simp] theorem sInf_type3Funs (S : Set HenkinHierarchy) :
    (sInf S).type3Funs = ⋂ M ∈ S, M.type3Funs := rfl

/-- Default element `⊤` of `HenkinHierarchy`. -/
instance instInhabited : Inhabited HenkinHierarchy := ⟨⊤⟩

/-- `HenkinHierarchy` is nontrivial (`⊥ ≠ ⊤`), witnessed by $0 \in \mathcal{R}_\top$. -/
instance instNontrivial : Nontrivial HenkinHierarchy := ⟨⟨⊥, ⊤, fun h ↦ by
    have h0 : (0 : ℝ) ∈ (⊥ : HenkinHierarchy).reals := h.symm ▸ Set.mem_univ 0; exact h0⟩⟩

/-- $A \subseteq \mathbb{R}$ is represented by some nonnegative $F \in \mathcal{F}$. -/
def RepresentsRealSet (M : HenkinHierarchy) (A : Set ℝ) : Prop :=
  ∃ F ∈ M.realFuns, ∀ x : ℝ, 0 ≤ F x ∧ (x ∈ A ↔ 0 < F x)

/-- Equivalence characterization of `HenkinHierarchy.RepresentsRealSet`. -/
@[simp, grind =] theorem representsRealSet_iff {M : HenkinHierarchy} {A : Set ℝ} :
    M.RepresentsRealSet A ↔ ∃ F ∈ M.realFuns, ∀ x : ℝ, 0 ≤ F x ∧ (x ∈ A ↔ 0 < F x) := Iff.rfl

/-- $O \subseteq \mathbb{R}$ has an open-set code $O = \bigcup_n (a_n, b_n)$ in $\mathcal{M}$. -/
def HasOpenSetCode (M : HenkinHierarchy) (O : Set ℝ) : Prop :=
  ∃ a ∈ M.realSeqs, ∃ b ∈ M.realSeqs, O = ⋃ n : ℕ, Set.Ioo (a n) (b n)

/-- Equivalence characterization of `HenkinHierarchy.HasOpenSetCode`. -/
@[simp, grind =] theorem hasOpenSetCode_iff {M : HenkinHierarchy} {O : Set ℝ} :
    M.HasOpenSetCode O ↔ ∃ a ∈ M.realSeqs, ∃ b ∈ M.realSeqs, O = ⋃ n, Set.Ioo (a n) (b n) := Iff.rfl

/-- $C \subseteq \mathbb{R}$ has a closed-set code if $C^{\mathrm{c}}$ has an open-set code. -/
def HasClosedSetCode (M : HenkinHierarchy) (C : Set ℝ) : Prop := M.HasOpenSetCode Cᶜ

/-- Equivalence characterization of `HenkinHierarchy.HasClosedSetCode`. -/
@[grind =] theorem hasClosedSetCode_iff {M : HenkinHierarchy} {C : Set ℝ} :
    M.HasClosedSetCode C ↔ M.HasOpenSetCode Cᶜ := Iff.rfl

/-- Complement equivalence between `HasClosedSetCode` and `HasOpenSetCode`. -/
@[simp, grind =] theorem hasClosedSetCode_compl_iff {M : HenkinHierarchy} {O : Set ℝ} :
    M.HasClosedSetCode Oᶜ ↔ M.HasOpenSetCode O := by rw [hasClosedSetCode_iff, compl_compl]

/-- Every open-coded subset of $\mathbb{R}$ in $\mathcal{M}$ is Euclidean open. -/
theorem HasOpenSetCode.isOpen {M : HenkinHierarchy} {O : Set ℝ} (hO : M.HasOpenSetCode O) :
    IsOpen O := by rcases hO with ⟨_, _, _, _, rfl⟩; exact isOpen_iUnion fun _ ↦ isOpen_Ioo

/-- Every closed-coded subset of $\mathbb{R}$ in $\mathcal{M}$ is Euclidean closed. -/
theorem HasClosedSetCode.isClosed {M : HenkinHierarchy} {C : Set ℝ} (hC : M.HasClosedSetCode C) :
    IsClosed C := isOpen_compl_iff.mp hC.isOpen

/-- $X \subseteq \mathbb{N}$ is represented in $\mathcal{M}$ by some $\chi \in \mathcal{S}$. -/
def RepresentsNatSet (M : HenkinHierarchy) (X : Set ℕ) : Prop :=
  ∃ χ ∈ M.seqs, ∀ n : ℕ, n ∈ X ↔ χ n = 1

/-- Equivalence characterization of `HenkinHierarchy.RepresentsNatSet`. -/
@[simp, grind =] theorem representsNatSet_iff {M : HenkinHierarchy} {X : Set ℕ} :
    M.RepresentsNatSet X ↔ ∃ χ ∈ M.seqs, ∀ n : ℕ, n ∈ X ↔ χ n = 1 := Iff.rfl

/-- Second-order $\omega$-model projection $\mathcal{M}_2(\mathcal{M})$. -/
def omegaModel (M : HenkinHierarchy) : Set (Set ℕ) := {X : Set ℕ | M.RepresentsNatSet X}

/-- Definitional unfolding of `HenkinHierarchy.omegaModel`. -/
theorem omegaModel_def (M : HenkinHierarchy) :
    M.omegaModel = {X : Set ℕ | M.RepresentsNatSet X} := rfl

/-- Membership characterization of `M.omegaModel`. -/
@[simp, grind =] theorem mem_omegaModel_iff {M : HenkinHierarchy} {X : Set ℕ} :
    X ∈ M.omegaModel ↔ M.RepresentsNatSet X := Iff.rfl

end HenkinHierarchy

end HierarchyLatticeAndSetCodes

section SubsystemsAndClosures

namespace HenkinHierarchy

/-- Clause (i) of $\mathsf{RCA}_0^\omega$: natural and real constant sequences. -/
def HasConstClosure (M : HenkinHierarchy) : Prop :=
  (∀ c : ℕ, (fun _ : ℕ ↦ c) ∈ M.seqs) ∧ ∀ r ∈ M.reals, (fun _ : ℕ ↦ r) ∈ M.realSeqs

/-- Equivalence characterization of `HenkinHierarchy.HasConstClosure`. -/
@[simp, grind =] theorem hasConstClosure_iff {M : HenkinHierarchy} : M.HasConstClosure ↔
    (∀ c : ℕ, (fun _ : ℕ ↦ c) ∈ M.seqs) ∧ ∀ r ∈ M.reals, (fun _ : ℕ ↦ r) ∈ M.realSeqs := Iff.rfl

/-- Clause (ii) of $\mathsf{RCA}_0^\omega$: basic arithmetic and pairing on $\mathcal{S}$. -/
def HasSeqArithClosure (M : HenkinHierarchy) : Prop :=
  (id : ℕ → ℕ) ∈ M.seqs ∧ (fun n : ℕ ↦ n.unpair.1) ∈ M.seqs ∧ (fun n : ℕ ↦ n.unpair.2) ∈ M.seqs ∧
    ∀ f ∈ M.seqs, ∀ g ∈ M.seqs, (fun n ↦ f n + g n) ∈ M.seqs ∧ (fun n ↦ f n - g n) ∈ M.seqs ∧
      (fun n ↦ f n * g n) ∈ M.seqs ∧ (fun n ↦ min (f n) (g n)) ∈ M.seqs ∧ (f ∘ g) ∈ M.seqs ∧
      (fun n ↦ Nat.pair (f n) (g n)) ∈ M.seqs ∧ (fun n ↦ if f n = g n then 1 else 0) ∈ M.seqs

/-- Equivalence characterization of `HenkinHierarchy.HasSeqArithClosure`. -/
@[simp, grind =] theorem hasSeqArithClosure_iff {M : HenkinHierarchy} : M.HasSeqArithClosure ↔
    (id : ℕ → ℕ) ∈ M.seqs ∧ (fun n : ℕ ↦ n.unpair.1) ∈ M.seqs ∧
      (fun n : ℕ ↦ n.unpair.2) ∈ M.seqs ∧ ∀ f ∈ M.seqs, ∀ g ∈ M.seqs,
        (fun n ↦ f n + g n) ∈ M.seqs ∧ (fun n ↦ f n - g n) ∈ M.seqs ∧
          (fun n ↦ f n * g n) ∈ M.seqs ∧ (fun n ↦ min (f n) (g n)) ∈ M.seqs ∧ (f ∘ g) ∈ M.seqs ∧
          (fun n ↦ Nat.pair (f n) (g n)) ∈ M.seqs ∧
          (fun n ↦ if f n = g n then 1 else 0) ∈ M.seqs := Iff.rfl

/-- Clause (iii) of $\mathsf{RCA}_0^\omega$: projections and section evaluation. -/
def HasBaireEvalClosure (M : HenkinHierarchy) : Prop :=
  (∀ k : ℕ, (fun f : ℕ → ℕ ↦ f k) ∈ M.baireFuns1) ∧
    (fun (f : ℕ → ℕ) (n : ℕ) ↦ f n) ∈ M.baireFuns2 ∧ ∀ Y ∈ M.baireFuns2, ∀ f ∈ M.seqs, Y f ∈ M.seqs

/-- Equivalence characterization of `HenkinHierarchy.HasBaireEvalClosure`. -/
@[simp, grind =] theorem hasBaireEvalClosure_iff {M : HenkinHierarchy} : M.HasBaireEvalClosure ↔
    (∀ k : ℕ, (fun f : ℕ → ℕ ↦ f k) ∈ M.baireFuns1) ∧
      (fun (f : ℕ → ℕ) (n : ℕ) ↦ f n) ∈ M.baireFuns2 ∧
      ∀ Y ∈ M.baireFuns2, ∀ f ∈ M.seqs, Y f ∈ M.seqs := Iff.rfl

/-- Clause (iv) of $\mathsf{RCA}_0^\omega$: rationals and ring operations on $\mathcal{R}$. -/
def HasRealRingClosure (M : HenkinHierarchy) : Prop := (∀ q : ℚ, (q : ℝ) ∈ M.reals) ∧
    ∀ a ∈ M.reals, ∀ b ∈ M.reals, a + b ∈ M.reals ∧ a - b ∈ M.reals ∧ a * b ∈ M.reals

/-- Equivalence characterization of `HenkinHierarchy.HasRealRingClosure`. -/
@[simp, grind =] theorem hasRealRingClosure_iff {M : HenkinHierarchy} : M.HasRealRingClosure ↔
    (∀ q : ℚ, (q : ℝ) ∈ M.reals) ∧
      ∀ a ∈ M.reals, ∀ b ∈ M.reals, a + b ∈ M.reals ∧ a - b ∈ M.reals ∧ a * b ∈ M.reals := Iff.rfl

/-- Clause (v) of $\mathsf{RCA}_0^\omega$: real-sequence evaluation and reindexing. -/
def HasRealSeqEvalClosure (M : HenkinHierarchy) : Prop :=
  (∀ u ∈ M.realSeqs, ∀ n : ℕ, u n ∈ M.reals) ∧ ∀ u ∈ M.realSeqs, ∀ i ∈ M.seqs, (u ∘ i) ∈ M.realSeqs

/-- Equivalence characterization of `HenkinHierarchy.HasRealSeqEvalClosure`. -/
@[simp, grind =] theorem hasRealSeqEvalClosure_iff {M : HenkinHierarchy} :
    M.HasRealSeqEvalClosure ↔ (∀ u ∈ M.realSeqs, ∀ n : ℕ, u n ∈ M.reals) ∧
      ∀ u ∈ M.realSeqs, ∀ i ∈ M.seqs, (u ∘ i) ∈ M.realSeqs := Iff.rfl

/-- Clause (vi) of $\mathsf{RCA}_0^\omega$: evaluation, composition, tents, and distances. -/
def HasRealFunClosure (M : HenkinHierarchy) : Prop :=
  (∀ F ∈ M.realFuns, ∀ x ∈ M.reals, F x ∈ M.reals) ∧
    (∀ F ∈ M.realFuns, ∀ u ∈ M.realSeqs, (F ∘ u) ∈ M.realSeqs) ∧
    (∀ a ∈ M.reals, ∀ b ∈ M.reals, (fun x : ℝ ↦ max 0 (min (x - a) (b - x))) ∈ M.realFuns) ∧
    ∀ c ∈ M.reals, (fun x : ℝ ↦ |x - c|) ∈ M.realFuns

/-- Equivalence characterization of `HenkinHierarchy.HasRealFunClosure`. -/
@[simp, grind =] theorem hasRealFunClosure_iff {M : HenkinHierarchy} : M.HasRealFunClosure ↔
    (∀ F ∈ M.realFuns, ∀ x ∈ M.reals, F x ∈ M.reals) ∧
      (∀ F ∈ M.realFuns, ∀ u ∈ M.realSeqs, (F ∘ u) ∈ M.realSeqs) ∧
      (∀ a ∈ M.reals, ∀ b ∈ M.reals, (fun x : ℝ ↦ max 0 (min (x - a) (b - x))) ∈ M.realFuns) ∧
      ∀ c ∈ M.reals, (fun x : ℝ ↦ |x - c|) ∈ M.realFuns := Iff.rfl

/-- Clause (vii) of $\mathsf{RCA}_0^\omega$: Cantor evaluations and binary-digit extraction. -/
def HasCantorBinaryClosure (M : HenkinHierarchy) : Prop := (∀ f ∈ M.seqs,
      MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ M.reals ∧
        cantorToIcc (seqToCantor f) ∈ M.reals) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals, cantorToSeq (MeasureTheory.realToCantor x) ∈ M.seqs) ∧
    ∀ u ∈ M.realSeqs,
      (fun m : ℕ ↦ cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) ∈ M.seqs

/-- Equivalence characterization of `HenkinHierarchy.HasCantorBinaryClosure`. -/
@[simp, grind =] theorem hasCantorBinaryClosure_iff {M : HenkinHierarchy} :
    M.HasCantorBinaryClosure ↔ (∀ f ∈ M.seqs,
          MeasureTheory.binaryCantorToReal (seqToCantor f) ∈ M.reals ∧
            cantorToIcc (seqToCantor f) ∈ M.reals) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals,
          cantorToSeq (MeasureTheory.realToCantor x) ∈ M.seqs) ∧
        ∀ u ∈ M.realSeqs,
          (fun m : ℕ ↦ cantorToSeq (MeasureTheory.realToCantor (u m.unpair.1)) m.unpair.2) ∈
            M.seqs := Iff.rfl

/-- Clause (viii) of $\mathsf{RCA}_0^\omega$: updates, paired primitive recursion, and `bddMin`. -/
def HasPrimRecMuClosure (M : HenkinHierarchy) : Prop :=
  (∀ f ∈ M.seqs, ∀ k v : ℕ, Function.update f k v ∈ M.seqs) ∧ (∀ a : ℕ, ∀ step ∈ M.seqs,
      (fun n : ℕ ↦ Nat.rec a (fun k y ↦ step (Nat.pair k y)) n) ∈ M.seqs) ∧
    (∀ b ∈ M.seqs, ∀ h ∈ M.seqs, bddMin b h ∈ M.seqs) ∧
    (∀ f ∈ M.seqs, (fun n : ℕ ↦ (f n : ℝ)) ∈ M.realSeqs) ∧
    ∀ u ∈ M.realSeqs, ∀ k : ℕ, ∀ r ∈ M.reals, Function.update u k r ∈ M.realSeqs

/-- Equivalence characterization of `HenkinHierarchy.HasPrimRecMuClosure`. -/
@[simp, grind =] theorem hasPrimRecMuClosure_iff {M : HenkinHierarchy} : M.HasPrimRecMuClosure ↔
    (∀ f ∈ M.seqs, ∀ k v : ℕ, Function.update f k v ∈ M.seqs) ∧ (∀ a : ℕ, ∀ step ∈ M.seqs,
        (fun n : ℕ ↦ Nat.rec a (fun k y ↦ step (Nat.pair k y)) n) ∈ M.seqs) ∧
      (∀ b ∈ M.seqs, ∀ h ∈ M.seqs, bddMin b h ∈ M.seqs) ∧
      (∀ f ∈ M.seqs, (fun n : ℕ ↦ (f n : ℝ)) ∈ M.realSeqs) ∧
      ∀ u ∈ M.realSeqs, ∀ k : ℕ, ∀ r ∈ M.reals, Function.update u k r ∈ M.realSeqs := Iff.rfl

/-- Higher-order base subsystem $\mathsf{RCA}_0^\omega$ on $\mathcal{M}$. -/
def IsRCA0Omega (M : HenkinHierarchy) : Prop :=
  M.HasConstClosure ∧ M.HasSeqArithClosure ∧ M.HasBaireEvalClosure ∧ M.HasRealRingClosure ∧
    M.HasRealSeqEvalClosure ∧ M.HasRealFunClosure ∧ M.HasCantorBinaryClosure ∧ M.HasPrimRecMuClosure

/-- Equivalence characterization of `HenkinHierarchy.IsRCA0Omega`. -/
@[simp, grind =] theorem isRCA0Omega_iff {M : HenkinHierarchy} : M.IsRCA0Omega ↔
    M.HasConstClosure ∧ M.HasSeqArithClosure ∧ M.HasBaireEvalClosure ∧ M.HasRealRingClosure ∧
      M.HasRealSeqEvalClosure ∧ M.HasRealFunClosure ∧ M.HasCantorBinaryClosure ∧
      M.HasPrimRecMuClosure := Iff.rfl

namespace IsRCA0Omega

/-- Extracts `HasConstClosure` from `IsRCA0Omega`. -/
theorem hasConstClosure {M} (h : IsRCA0Omega M) : M.HasConstClosure := h.1

/-- Extracts `HasSeqArithClosure` from `IsRCA0Omega`. -/
theorem hasSeqArithClosure {M} (h : IsRCA0Omega M) : M.HasSeqArithClosure := h.2.1

/-- Extracts `HasBaireEvalClosure` from `IsRCA0Omega`. -/
theorem hasBaireEvalClosure {M} (h : IsRCA0Omega M) : M.HasBaireEvalClosure := h.2.2.1

/-- Extracts `HasRealRingClosure` from `IsRCA0Omega`. -/
theorem hasRealRingClosure {M} (h : IsRCA0Omega M) : M.HasRealRingClosure := h.2.2.2.1

/-- Extracts `HasRealSeqEvalClosure` from `IsRCA0Omega`. -/
theorem hasRealSeqEvalClosure {M} (h : IsRCA0Omega M) : M.HasRealSeqEvalClosure := h.2.2.2.2.1

/-- Extracts `HasRealFunClosure` from `IsRCA0Omega`. -/
theorem hasRealFunClosure {M} (h : IsRCA0Omega M) : M.HasRealFunClosure := h.2.2.2.2.2.1

/-- Extracts `HasCantorBinaryClosure` from `IsRCA0Omega`. -/
theorem hasCantorBinaryClosure {M} (h : IsRCA0Omega M) : M.HasCantorBinaryClosure := h.2.2.2.2.2.2.1

/-- Extracts `HasPrimRecMuClosure` from `IsRCA0Omega`. -/
theorem hasPrimRecMuClosure {M} (h : IsRCA0Omega M) : M.HasPrimRecMuClosure := h.2.2.2.2.2.2.2

/-- Over $\mathsf{RCA}_0^\omega$, `encodeSeqNatPair f n ∈ M.seqs` for `f ∈ M.seqs`. -/
theorem encodeSeqNatPair_mem {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {f : ℕ → ℕ}
    (hf : f ∈ M.seqs) (n : ℕ) : encodeSeqNatPair f n ∈ M.seqs := by
  rcases hM.hasSeqArithClosure with ⟨_, hu1, hu2, harith⟩; have hc := hM.hasConstClosure.1
  have hz := (harith _ hu1 _ (hc 0)).2.2.2.2.2.2
  have hfk := (harith _ hf _ ((harith _ hu1 _ (hc 1)).2.1)).2.2.2.2.1
  have heqFk := (harith _ hu2 _ hfk).2.2.2.2.2.2
  have hsum := (harith _ ((harith _ hz _ ((harith _ hu2 _ (hc n)).2.2.2.2.2.2)).2.2.1) _
    ((harith _ ((harith _ (hc 1) _ hz).2.1) _ heqFk).2.2.1)).1
  have heq : (fun p ↦ (if p.unpair.1 = 0 then 1 else 0) * (if p.unpair.2 = n then 1 else 0) +
      (1 - if p.unpair.1 = 0 then 1 else 0) * (if p.unpair.2 = f (p.unpair.1 - 1) then 1 else 0)) =
      encodeSeqNatPair f n := by
    ext p; rw [encodeSeqNatPair_def]; by_cases hp : p.unpair.1 = 0 <;> simp [hp]
  exact heq ▸ hsum

private lemma divModPair_mem {M : HenkinHierarchy} (hM : M.IsRCA0Omega) (d : ℕ) :
    (fun m : ℕ ↦ Nat.pair (m / (d + 1)) (m % (d + 1))) ∈ M.seqs := by
  rcases hM.hasSeqArithClosure with ⟨_, hu1, hu2, harith⟩; have hc := hM.hasConstClosure.1
  have hq := (harith _ hu1 _ hu2).2.2.2.2.1; have hr := (harith _ hu2 _ hu2).2.2.2.2.1
  have heqD := (harith _ hr _ (hc d)).2.2.2.2.2.2
  have hstep := (harith _ ((harith _ hq _ heqD).1) _
    ((harith _ ((harith _ (hc 1) _ heqD).2.1) _ ((harith _ hr _ (hc 1)).1)).2.2.1)).2.2.2.2.2.1
  have hrec := hM.hasPrimRecMuClosure.2.1 0 _ hstep
  have hrec_eq : (fun m : ℕ ↦ Nat.rec 0
      (fun k y ↦ Nat.pair ((Nat.pair k y).unpair.2.unpair.1 +
          if (Nat.pair k y).unpair.2.unpair.2 = d then 1 else 0)
        ((1 - if (Nat.pair k y).unpair.2.unpair.2 = d then 1 else 0) *
          ((Nat.pair k y).unpair.2.unpair.2 + 1))) m) =
      fun m : ℕ ↦ Nat.pair (m / (d + 1)) (m % (d + 1)) := by
    ext m; induction m with
    | zero => simp [Nat.pair]
    | succ m ih =>
      dsimp only; rw [ih]; simp only [Nat.unpair_pair]
      have hmod_lt : m % (d + 1) < d + 1 := Nat.mod_lt m (Nat.succ_pos d)
      have hdiv_mod := Nat.div_add_mod m (d + 1)
      by_cases hmd : m % (d + 1) = d
      · simp only [hmd, ↓reduceIte, Nat.sub_self, zero_mul]
        have hm1 : m + 1 = (d + 1) * (m / (d + 1) + 1) := by
          calc m + 1 = (d + 1) * (m / (d + 1)) + m % (d + 1) + 1 := by rw [hdiv_mod]
            _ = (d + 1) * (m / (d + 1) + 1) := by rw [hmd]; ring
        rw [hm1, Nat.mul_div_right _ (Nat.succ_pos d), Nat.mul_mod_right]
      · have hlt : m % (d + 1) + 1 < d + 1 := by omega
        simp only [hmd, ↓reduceIte, Nat.sub_zero, one_mul, Nat.add_zero]
        have hm1 : m + 1 = (m % (d + 1) + 1) + (d + 1) * (m / (d + 1)) := by omega
        rw [hm1, Nat.add_mul_div_left _ _ (Nat.succ_pos d), Nat.div_eq_of_lt hlt, zero_add,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  exact hrec_eq ▸ hrec

/-- Over $\mathsf{RCA}_0^\omega$, $(m \mapsto \lfloor m / (d + 1) \rfloor) \in \mathcal{S}$. -/
theorem div_const_succ_mem {M : HenkinHierarchy} (hM : M.IsRCA0Omega) (d : ℕ) :
    (fun m : ℕ ↦ m / (d + 1)) ∈ M.seqs := by
  rcases hM.hasSeqArithClosure with ⟨_, hu1, _, harith⟩
  simpa [Function.comp_def] using (harith _ hu1 _ (hM.divModPair_mem d)).2.2.2.2.1

/-- Over $\mathsf{RCA}_0^\omega$, $(m \mapsto m \bmod (d + 1)) \in \mathcal{S}$. -/
theorem mod_const_succ_mem {M : HenkinHierarchy} (hM : M.IsRCA0Omega) (d : ℕ) :
    (fun m : ℕ ↦ m % (d + 1)) ∈ M.seqs := by
  rcases hM.hasSeqArithClosure with ⟨_, _, hu2, harith⟩
  simpa [Function.comp_def] using (harith _ hu2 _ (hM.divModPair_mem d)).2.2.2.2.1

end IsRCA0Omega

/-- Under `HasRealRingClosure`, every integer cast lies in $\mathcal{R}$. -/
theorem HasRealRingClosure.intCast_mem {M : HenkinHierarchy} (hR : M.HasRealRingClosure) (z : ℤ) :
    (z : ℝ) ∈ M.reals := by simpa using hR.1 (z : ℚ)

/-- Under `HasRealRingClosure`, $x \in \mathcal{R}$ implies $\{x\} \in [0, 1] \cap \mathcal{R}$. -/
theorem HasRealRingClosure.fract_mem {M : HenkinHierarchy} (hR : M.HasRealRingClosure) {x : ℝ}
    (hx : x ∈ M.reals) : Int.fract x ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals :=
  ⟨⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩,
    (Int.self_sub_floor x) ▸ (hR.2 x hx (⌊x⌋ : ℝ) (hR.intCast_mem ⌊x⌋)).2.1⟩

/-- Under `HasRealRingClosure`, $[0, 1] \subseteq \mathcal{R}$ yields $\mathcal{R} = \mathbb{R}$. -/
theorem HasRealRingClosure.reals_eq_univ_of_Icc_subset {M : HenkinHierarchy}
    (hR : M.HasRealRingClosure) (hIcc : Set.Icc (0 : ℝ) 1 ⊆ M.reals) : M.reals = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  have hfr : Int.fract x ∈ M.reals := hIcc ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  simpa [Int.floor_add_fract] using (hR.2 (⌊x⌋ : ℝ) (hR.intCast_mem ⌊x⌋) (Int.fract x) hfr).1

/-- Under `HasCantorBinaryClosure`, $x \in [0, 1] \cap \mathcal{R}$ has a code in $\mathcal{S}$. -/
theorem HasCantorBinaryClosure.exists_seq_mem_binaryCantorToReal_eq {M : HenkinHierarchy}
    (hC : M.HasCantorBinaryClosure) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1 ∩ M.reals) :
    ∃ f ∈ M.seqs, MeasureTheory.binaryCantorToReal (seqToCantor f) = x :=
  ⟨cantorToSeq (MeasureTheory.realToCantor x), hC.2.1 x hx,
    by rw [seqToCantor_cantorToSeq, MeasureTheory.binaryCantorToReal_realToCantor hx.1]⟩

/-- Over `HasCantorBinaryClosure`, `M.seqs = Set.univ` implies `Set.Icc 0 1 ⊆ M.reals`. -/
theorem HasCantorBinaryClosure.Icc_subset_reals_of_seqs_eq_univ {M : HenkinHierarchy}
    (hC : M.HasCantorBinaryClosure) (hS : M.seqs = Set.univ) : Set.Icc (0 : ℝ) 1 ⊆ M.reals := by
  intro x hx
  have hmem := (hC.1 (cantorToSeq (MeasureTheory.realToCantor x)) (hS ▸ Set.mem_univ _)).1
  rwa [seqToCantor_cantorToSeq, MeasureTheory.binaryCantorToReal_realToCantor hx] at hmem

namespace IsRCA0Omega

/-- Over $\mathsf{RCA}_0^\omega$, $(a, b)$ is represented for $a, b \in \mathcal{R}$. -/
theorem representsRealSet_Ioo {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {a b : ℝ}
    (ha : a ∈ M.reals) (hb : b ∈ M.reals) : M.RepresentsRealSet (Set.Ioo a b) :=
  ⟨fun x ↦ max 0 (min (x - a) (b - x)), hM.hasRealFunClosure.2.2.1 a ha b hb, fun _ ↦
    ⟨le_max_left 0 _, by simp [lt_max_iff, lt_min_iff, sub_pos]⟩⟩

/-- Over $\mathsf{RCA}_0^\omega$, $(0, 1)$ is represented in $\mathcal{M}$. -/
theorem representsRealSet_Ioo_zero_one {M : HenkinHierarchy} (hM : M.IsRCA0Omega) :
    M.RepresentsRealSet (Set.Ioo (0 : ℝ) 1) :=
  hM.representsRealSet_Ioo (by simpa using hM.hasRealRingClosure.1 0)
    (by simpa using hM.hasRealRingClosure.1 1)

/-- Over $\mathsf{RCA}_0^\omega$, $\{c\}^{\mathrm{c}}$ is represented for $c \in \mathcal{R}$. -/
theorem representsRealSet_compl_singleton {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {c : ℝ}
    (hc : c ∈ M.reals) : M.RepresentsRealSet ({c} : Set ℝ)ᶜ :=
  ⟨fun x ↦ |x - c|, hM.hasRealFunClosure.2.2.2 c hc,
    fun _ ↦ ⟨abs_nonneg _, by simp [abs_pos, sub_ne_zero]⟩⟩

/-- Over $\mathsf{RCA}_0^\omega$, $(a, b)$ has an open-set code for $a, b \in \mathcal{R}$. -/
theorem hasOpenSetCode_Ioo {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {a b : ℝ}
    (ha : a ∈ M.reals) (hb : b ∈ M.reals) : M.HasOpenSetCode (Set.Ioo a b) :=
  ⟨fun _ ↦ a, hM.hasConstClosure.2 a ha, fun _ ↦ b, hM.hasConstClosure.2 b hb,
    (Set.iUnion_const _).symm⟩

/-- Over `IsRCA0Omega`, `(Set.Ioo a b)ᶜ` has a closed-set code for `a, b ∈ M.reals`. -/
theorem hasClosedSetCode_compl_Ioo {M : HenkinHierarchy} (hM : M.IsRCA0Omega) {a b : ℝ}
    (ha : a ∈ M.reals) (hb : b ∈ M.reals) : M.HasClosedSetCode (Set.Ioo a b)ᶜ :=
  hasClosedSetCode_compl_iff.mpr (hM.hasOpenSetCode_Ioo ha hb)

end IsRCA0Omega

/-- $\mathcal{M}$ models $(\exists^2)$ if $\mathcal{B}_1$ contains an `IsKleeneExists2` witness. -/
def ModelsExists2 (M : HenkinHierarchy) : Prop := ∃ E ∈ M.baireFuns1, IsKleeneExists2 E

/-- Equivalence characterization of `HenkinHierarchy.ModelsExists2`. -/
@[simp, grind =] theorem modelsExists2_iff {M : HenkinHierarchy} :
    M.ModelsExists2 ↔ ∃ E ∈ M.baireFuns1, IsKleeneExists2 E := Iff.rfl

/-- Arithmetical closure: `IsACA0Model M.omegaModel`, `ModelsExists2`, and total `unbddMin`. -/
def HasArithClosure (M : HenkinHierarchy) : Prop := IsACA0Model M.omegaModel ∧ M.ModelsExists2 ∧
    ∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs

/-- Equivalence characterization of `HenkinHierarchy.HasArithClosure`. -/
@[simp, grind =] theorem hasArithClosure_iff {M : HenkinHierarchy} : M.HasArithClosure ↔
    IsACA0Model M.omegaModel ∧ M.ModelsExists2 ∧
      ∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs := Iff.rfl

/-- Higher-order arithmetical comprehension subsystem $\mathsf{ACA}_0^\omega$. -/
def IsACA0Omega (M : HenkinHierarchy) : Prop := M.IsRCA0Omega ∧ M.HasArithClosure

/-- Equivalence characterization of `HenkinHierarchy.IsACA0Omega`. -/
@[simp, grind =] theorem isACA0Omega_iff {M : HenkinHierarchy} :
    M.IsACA0Omega ↔ M.IsRCA0Omega ∧ M.HasArithClosure := Iff.rfl

/-- Weak König's Lemma $\mathsf{WKL}_0$ on $\mathcal{M}$. -/
def ModelsWKL0 (M : HenkinHierarchy) : Prop :=
  ∀ T ∈ M.seqs, IsCodedBinaryTree T → IsInfiniteCodedTree T → ∃ f ∈ M.seqs, IsBinaryBranch T f

/-- Equivalence characterization of `HenkinHierarchy.ModelsWKL0`. -/
@[simp, grind =] theorem modelsWKL0_iff {M : HenkinHierarchy} : M.ModelsWKL0 ↔
    ∀ T ∈ M.seqs, IsCodedBinaryTree T → IsInfiniteCodedTree T →
      ∃ f ∈ M.seqs, IsBinaryBranch T f := Iff.rfl

/-- $\mathcal{M}$ models $(\mathcal{S}^2)$ if $\mathcal{B}_1$ contains a Suslin functional. -/
def ModelsSuslin2 (M : HenkinHierarchy) : Prop := ∃ S ∈ M.baireFuns1, IsSuslinFunctional S

/-- Equivalence characterization of `HenkinHierarchy.ModelsSuslin2`. -/
@[simp, grind =] theorem modelsSuslin2_iff {M : HenkinHierarchy} :
    M.ModelsSuslin2 ↔ ∃ S ∈ M.baireFuns1, IsSuslinFunctional S := Iff.rfl

/-- Predicative higher-order analysis subsystem $\mathsf{Z}_2^\omega$. -/
def IsZ2Omega (M : HenkinHierarchy) : Prop := M.IsACA0Omega ∧ M.ModelsSuslin2

/-- Equivalence characterization of `HenkinHierarchy.IsZ2Omega`. -/
@[simp, grind =] theorem isZ2Omega_iff {M : HenkinHierarchy} :
    M.IsZ2Omega ↔ M.IsACA0Omega ∧ M.ModelsSuslin2 := Iff.rfl

/-- Full third-order comprehension subsystem $\mathsf{Z}_2^\Omega$ with $(\exists^3)$. -/
def IsZ2BigOmega (M : HenkinHierarchy) : Prop := M.IsRCA0Omega ∧
    (∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs) ∧
    (∃ E₃ ∈ M.type3Funs, IsKleeneExists3 E₃) ∧
    (∀ E₃ ∈ M.type3Funs, ∀ Ψ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ, (fun f ↦ E₃ (Ψ f)) ∈ M.baireFuns1) ∧
    ∀ E₃ ∈ M.type3Funs, ∀ Ψ : (ℕ → ℕ) → ℕ → (ℕ → ℕ) → ℕ, (fun f n ↦ E₃ (Ψ f n)) ∈ M.baireFuns2

/-- Equivalence characterization of `HenkinHierarchy.IsZ2BigOmega`. -/
@[simp, grind =] theorem isZ2BigOmega_iff {M : HenkinHierarchy} : M.IsZ2BigOmega ↔ M.IsRCA0Omega ∧
      (∀ h ∈ M.seqs, (∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0) → unbddMin h ∈ M.seqs) ∧
      (∃ E₃ ∈ M.type3Funs, IsKleeneExists3 E₃) ∧
      (∀ E₃ ∈ M.type3Funs, ∀ Ψ : (ℕ → ℕ) → (ℕ → ℕ) → ℕ, (fun f ↦ E₃ (Ψ f)) ∈ M.baireFuns1) ∧
      ∀ E₃ ∈ M.type3Funs, ∀ Ψ : (ℕ → ℕ) → ℕ → (ℕ → ℕ) → ℕ,
        (fun f n ↦ E₃ (Ψ f n)) ∈ M.baireFuns2 := Iff.rfl

/-- Quantifier-free axiom of choice $\mathsf{QF\text{-}AC}^{0, 1}$ on $\mathcal{M}$. -/
def ModelsQFAC01 (M : HenkinHierarchy) : Prop :=
  ∀ Y ∈ M.baireFuns2, (∀ n : ℕ, ∃ f ∈ M.seqs, Y f n = 0) →
    ∃ Φ : ℕ → (ℕ → ℕ), (∀ n : ℕ, Φ n ∈ M.seqs) ∧
      (fun p : ℕ ↦ Φ p.unpair.1 p.unpair.2) ∈ M.seqs ∧ ∀ n : ℕ, Y (Φ n) n = 0

/-- Equivalence characterization of `HenkinHierarchy.ModelsQFAC01`. -/
@[simp, grind =] theorem modelsQFAC01_iff {M : HenkinHierarchy} : M.ModelsQFAC01 ↔
    ∀ Y ∈ M.baireFuns2, (∀ n : ℕ, ∃ f ∈ M.seqs, Y f n = 0) →
      ∃ Φ : ℕ → (ℕ → ℕ), (∀ n : ℕ, Φ n ∈ M.seqs) ∧
        (fun p : ℕ ↦ Φ p.unpair.1 p.unpair.2) ∈ M.seqs ∧ ∀ n : ℕ, Y (Φ n) n = 0 := Iff.rfl

/-- Bounded existential sequence-induction principle $\Sigma\text{-}\mathsf{IND}$. -/
def ModelsSigmaInd (M : HenkinHierarchy) : Prop := ∀ Y ∈ M.baireFuns2, (∃ f₀ ∈ M.seqs, Y f₀ 0 = 0) →
    (∀ n : ℕ, (∃ f ∈ M.seqs, Y f n = 0) → ∃ g ∈ M.seqs, Y g (n + 1) = 0) →
    ∀ N : ℕ, ∃ Φ : ℕ → (ℕ → ℕ), (∀ n ≤ N, Φ n ∈ M.seqs) ∧
      (fun p : ℕ ↦ if p.unpair.1 ≤ N then Φ p.unpair.1 p.unpair.2 else 0) ∈ M.seqs ∧
      ∀ n ≤ N, Y (Φ n) n = 0

/-- Equivalence characterization of `HenkinHierarchy.ModelsSigmaInd`. -/
@[simp, grind =] theorem modelsSigmaInd_iff {M : HenkinHierarchy} : M.ModelsSigmaInd ↔
    ∀ Y ∈ M.baireFuns2, (∃ f₀ ∈ M.seqs, Y f₀ 0 = 0) →
      (∀ n : ℕ, (∃ f ∈ M.seqs, Y f n = 0) → ∃ g ∈ M.seqs, Y g (n + 1) = 0) →
      ∀ N : ℕ, ∃ Φ : ℕ → (ℕ → ℕ), (∀ n ≤ N, Φ n ∈ M.seqs) ∧
        (fun p : ℕ ↦ if p.unpair.1 ≤ N then Φ p.unpair.1 p.unpair.2 else 0) ∈ M.seqs ∧
        ∀ n ≤ N, Y (Φ n) n = 0 := Iff.rfl

end HenkinHierarchy

end SubsystemsAndClosures

section SubsystemImplicationsAndCountermodels

namespace HenkinHierarchy

/-- Kohlenbach discontinuity bridge at $x \in \mathbb{R}$ to `ModelsExists2`. -/
theorem modelsExists2_of_not_continuousAt {M : HenkinHierarchy} {F : ℝ → ℝ} {x : ℝ}
    (hF : ¬ ContinuousAt F x)
    (hmem : ∀ (u : ℕ → ℝ) (ε : ℝ), Filter.Tendsto u Filter.atTop (nhds x) → 0 < ε →
      (∀ k : ℕ, ε ≤ |F (u k) - F x|) →
      kohlenbachExists2FromDiscontinuous F x u ε ∈ M.baireFuns1) : M.ModelsExists2 := by
  obtain ⟨u, ε, hu, hε, hj, hE⟩ := exists_kohlenbachExists2FromDiscontinuous_of_not_continuousAt hF
  exact ⟨kohlenbachExists2FromDiscontinuous F x u ε, hmem u ε hu hε hj, hE⟩

/-- Global Kohlenbach discontinuity bridge from `¬ Continuous F` to `ModelsExists2`. -/
theorem modelsExists2_of_not_continuous {M : HenkinHierarchy} {F : ℝ → ℝ} (hF : ¬ Continuous F)
    (hmem : ∀ (x : ℝ) (u : ℕ → ℝ) (ε : ℝ), Filter.Tendsto u Filter.atTop (nhds x) → 0 < ε →
      (∀ k : ℕ, ε ≤ |F (u k) - F x|) →
      kohlenbachExists2FromDiscontinuous F x u ε ∈ M.baireFuns1) : M.ModelsExists2 := by
  obtain ⟨x, u, ε, hu, hε, hj, hE⟩ := exists_kohlenbachExists2FromDiscontinuous_of_not_continuous hF
  exact ⟨kohlenbachExists2FromDiscontinuous F x u ε, hmem x u ε hu hε hj, hE⟩

/-- **Leftmost-branch $\mathsf{WKL}_0$**: `IsACA0Omega` implies `ModelsWKL0`. -/
theorem IsACA0Omega.modelsWKL0 {M : HenkinHierarchy} (hACA : M.IsACA0Omega) : M.ModelsWKL0 := by
  intro T hTM hT_bin hT_inf
  rcases hACA.1.hasSeqArithClosure with ⟨hid, hu1, hu2, harith⟩; have hc := hACA.1.hasConstClosure.1
  let T_ones : Set ℕ := {u : ℕ | T u = 1}
  have hT_ones_mem : T_ones ∈ M.omegaModel :=
    ⟨fun u ↦ if T u = 1 then 1 else 0, (harith _ hTM _ (hc 1)).2.2.2.2.2.2, fun u ↦ by
      simp only [T_ones, Set.mem_ofPred_eq]; split_ifs with h <;> simp [h]⟩
  let W_rev : Set ℕ := {r : ℕ | ∀ m : ℕ, ∃ u : ℕ,
    m ≤ seqLength u ∧ u ∈ T_ones ∧ (decodeSeq r).reverse <+: decodeSeq u}
  let φ : ArithFormula 1 1 :=
    .all (.ex (.and (.le (.var 1) (.seqLength (.var 0))) (.and (.mem 0 (.var 0))
      (.and (.le (.seqLength (.var 2)) (.seqLength (.var 0)))
        (.ball (.seqLength (.var 2)) (.eq (.seqGet (.var 1) (.var 0))
          (.seqGet (.var 3) (.sub (.sub (.seqLength (.var 3)) (.const 1)) (.var 0)))))))))
  have hW_mem : W_rev ∈ M.omegaModel := by
    refine hACA.2.1.mem_of_arith1 hT_ones_mem φ fun r ↦ ?_
    simp only [W_rev, φ, Set.mem_ofPred_eq, ArithFormula.holds_all, ArithFormula.holds_ex,
      ArithFormula.holds_and, ArithFormula.holds_le, ArithFormula.holds_mem,
      ArithFormula.holds_ball, ArithFormula.holds_eq, ArithTerm.eval_var, ArithTerm.eval_seqLength,
      ArithTerm.eval_seqGet, ArithTerm.eval_sub, ArithTerm.eval_const, Fin.cons_zero,
      Matrix.cons_val_zero]
    exact forall_congr' fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ reverse_isPrefix_iff_seqGet
  obtain ⟨χ, hχM, hχ_spec⟩ := hW_mem
  have h0_W : 0 ∈ W_rev := fun m ↦ by
    obtain ⟨σ, hlen, hTσ⟩ := hT_inf m; exact ⟨encodeSeq σ, by simp [hlen], hTσ, by simp⟩
  have hext_W : ∀ r ∈ W_rev, seqCons 0 r ∈ W_rev ∨ seqCons 1 r ∈ W_rev := by
    intro r hr; by_contra! hnot; rcases hnot with ⟨h0, h1⟩
    simp only [W_rev, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at h0 h1
    obtain ⟨m₀, hm₀⟩ := h0; obtain ⟨m₁, hm₁⟩ := h1
    let L := max m₀ (max m₁ ((decodeSeq r).length + 1)); obtain ⟨u, hLu, huT, ⟨w, hw⟩⟩ := hr L
    have hlen_u : (decodeSeq r).length + 1 ≤ (decodeSeq u).length :=
      le_trans (le_trans (le_max_right m₁ _) (le_max_right m₀ _)) hLu
    cases w with
    | nil => have hlen_eq := congrArg List.length hw; simp at hlen_eq; omega
    | cons b w' =>
      have hu_enc : T (encodeSeq (decodeSeq u)) = 1 := by rwa [encodeSeq_decodeSeq]
      have hb_le : b ≤ 1 := (hT_bin (decodeSeq u) hu_enc).1 b (by rw [← hw]; simp)
      have hcons_pref : (decodeSeq (seqCons b r)).reverse <+: decodeSeq u := by
        rw [decodeSeq_seqCons, List.reverse_cons, ← hw]; exact ⟨w', by simp⟩
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · exact hm₀ u (le_trans (le_max_left _ _) hLu) huT hcons_pref
      · exact hm₁ u (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLu) huT hcons_pref
  have hr0 := (harith _ ((harith _ (hc 0) _ hu2).2.2.2.2.2.1) _ (hc 1)).1
  have hr1 := (harith _ ((harith _ (hc 1) _ hu2).2.2.2.2.2.1) _ (hc 1)).1
  have hc0 := (harith _ ((harith _ hχM _ hr0).2.2.2.2.1) _ (hc 1)).2.2.2.2.2.2
  let stepFn : ℕ → ℕ := fun p ↦
    (if (χ ∘ fun n ↦ Nat.pair 0 n.unpair.2 + 1) p = 1 then 1 else 0) * (Nat.pair 0 p.unpair.2 + 1) +
      (1 - if (χ ∘ fun n ↦ Nat.pair 0 n.unpair.2 + 1) p = 1 then 1 else 0) *
        (Nat.pair 1 p.unpair.2 + 1)
  have hstep : stepFn ∈ M.seqs := (harith _ ((harith _ hc0 _ hr0).2.2.1) _
    ((harith _ ((harith _ (hc 1) _ hc0).2.1) _ hr1).2.2.1)).1
  let bitOf : ℕ → ℕ := fun r ↦ if χ (seqCons 0 r) = 1 then 0 else 1
  let revSeq : ℕ → ℕ := fun n ↦ Nat.rec 0 (fun _ r ↦ seqCons (bitOf r) r) n
  have hrev_mem : revSeq ∈ M.seqs := by
    have hrec := hACA.1.hasPrimRecMuClosure.2.1 0 stepFn hstep
    have heq : (fun n : ℕ ↦ Nat.rec 0 (fun k y ↦ stepFn (Nat.pair k y)) n) = revSeq := by
      ext n; induction n with
      | zero => rfl
      | succ n ih =>
        change stepFn (Nat.pair n _) = seqCons (bitOf (revSeq n)) (revSeq n)
        rw [ih]; dsimp only [stepFn, bitOf, Function.comp_def]
        simp only [Nat.unpair_pair, seqCons_def]
        by_cases h : χ (Nat.pair 0 (revSeq n) + 1) = 1 <;> simp [h]
    exact heq ▸ hrec
  let f : ℕ → ℕ := fun n ↦ (revSeq (n + 1) - 1).unpair.1
  have hf_mem : f ∈ M.seqs :=
    (harith _ hu1 _ ((harith _ ((harith _ hrev_mem _ ((harith _ hid _ (hc 1)).1)).2.2.2.2.1) _
      (hc 1)).2.1)).2.2.2.2.1
  have hf_eq : ∀ n : ℕ, f n = bitOf (revSeq n) := fun n ↦ by simp [f, revSeq, seqCons_def]
  have hrev_W : ∀ n : ℕ, revSeq n ∈ W_rev := fun n ↦ by
    induction n with
    | zero => exact h0_W
    | succ n ih =>
      dsimp [revSeq, bitOf]; split_ifs with h0
      · exact (hχ_spec _).mpr h0
      · exact (hext_W _ ih).resolve_left fun h0W ↦ h0 ((hχ_spec _).mp h0W)
  have hrev_dec : ∀ n : ℕ, (decodeSeq (revSeq n)).reverse = List.ofFn (fun i : Fin n ↦ f i) := by
    intro n; induction n with
    | zero => simp [revSeq]
    | succ n ih =>
      rw [List.ofFn_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih, hf_eq]; simp [revSeq]
  refine ⟨f, hf_mem, fun n ↦ by rw [hf_eq]; dsimp [bitOf]; split_ifs <;> omega, fun n ↦ ?_⟩
  obtain ⟨u, _, huT, hpref⟩ := hrev_W n n; rw [hrev_dec] at hpref
  have hu_enc : T (encodeSeq (decodeSeq u)) = 1 := by rwa [encodeSeq_decodeSeq]
  have hpref_T := (hT_bin (decodeSeq u) hu_enc).2 _ hpref
  rwa [encodeSeq_ofFn_eq_encodeNatPrefix] at hpref_T

namespace IsZ2BigOmega

/-- `IsZ2BigOmega` implies $\mathcal{M}_2(\mathcal{M}) = \mathcal{P}(\mathbb{N})$. -/
theorem omegaModel_eq_univ {M} (hZ : IsZ2BigOmega M) : M.omegaModel = Set.univ := by
  classical
  obtain ⟨E₃, hE₃M, hE₃⟩ := hZ.2.2.1; refine Set.eq_univ_of_forall fun X ↦ ?_
  let Ψ : (ℕ → ℕ) → ℕ → (ℕ → ℕ) → ℕ := fun _ n _ ↦ if n ∈ X then 1 else 0
  have hY : (fun f n ↦ E₃ (Ψ f n)) ∈ M.baireFuns2 := hZ.2.2.2.2 E₃ hE₃M Ψ
  have hχ := hZ.1.hasBaireEvalClosure.2.2 _ hY _ (hZ.1.hasConstClosure.1 0)
  refine ⟨_, hχ, fun n ↦ ?_⟩
  rw [hE₃.apply_eq_one_iff]; by_cases hn : n ∈ X <;> simp [Ψ, hn]

/-- Every hierarchy modeling `IsZ2BigOmega` has $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$. -/
theorem seqs_eq_univ {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) : M.seqs = Set.univ := by
  refine Set.eq_univ_of_forall fun g ↦ ?_
  have hA : {p : ℕ | p.unpair.2 ≠ g p.unpair.1} ∈ M.omegaModel :=
    hZ.omegaModel_eq_univ ▸ Set.mem_univ _
  obtain ⟨χ, hχM, hχ⟩ := hA; let h : ℕ → ℕ := fun p ↦ if χ p = 1 then 1 else 0
  have hh : h ∈ M.seqs :=
    (hZ.1.hasSeqArithClosure.2.2.2 _ hχM _ (hZ.1.hasConstClosure.1 1)).2.2.2.2.2.2
  have htot : ∀ n : ℕ, ∃ m : ℕ, h (Nat.pair n m) = 0 := fun n ↦
    ⟨g n, by have h0 := (hχ (Nat.pair n (g n))).not; simpa [h] using h0⟩
  have hmu := hZ.2.1 h hh htot
  have heq : unbddMin h = g := by
    ext n
    have hspec : (if χ (Nat.pair n (unbddMin h n)) = 1 then 1 else 0) = 0 :=
      unbddMin_spec (h := h) (n := n) (htot n)
    have hc : χ (Nat.pair n (unbddMin h n)) ≠ 1 := fun h1 ↦ by
      rw [ite_eq_left h1] at hspec; cases hspec
    have hnot : ¬ Nat.pair n (unbddMin h n) ∈ {p : ℕ | p.unpair.2 ≠ g p.unpair.1} := mt (hχ _).mp hc
    simpa using hnot
  exact heq ▸ hmu

/-- Every hierarchy modeling `IsZ2BigOmega` has $\mathcal{R} = \mathbb{R}$. -/
theorem reals_eq_univ {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) : M.reals = Set.univ :=
  hZ.1.hasRealRingClosure.reals_eq_univ_of_Icc_subset
    (hZ.1.hasCantorBinaryClosure.Icc_subset_reals_of_seqs_eq_univ hZ.seqs_eq_univ)

/-- Every hierarchy modeling `IsZ2BigOmega` models $(\exists^2)$. -/
theorem modelsExists2 {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) : M.ModelsExists2 := by
  obtain ⟨E₃, hE₃M, hE₃⟩ := hZ.2.2.1
  exact ⟨_, hZ.2.2.2.1 E₃ hE₃M (fun f g ↦ f (g 0)), hE₃.isKleeneExists2_comp⟩

/-- Every hierarchy modeling `IsZ2BigOmega` models $(\mathcal{S}^2)$. -/
theorem modelsSuslin2 {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) : M.ModelsSuslin2 := by
  obtain ⟨E₃, hE₃M, hE₃⟩ := hZ.2.2.1
  exact ⟨_, hZ.2.2.2.1 E₃ hE₃M
    (fun f g ↦ 1 - E₃ (fun h ↦ 1 - min (f (encodeNatPrefix g (h 0))) 1)),
    hE₃.isSuslinFunctional_comp⟩

/-- Every hierarchy modeling `IsZ2BigOmega` satisfies `HasArithClosure`. -/
theorem hasArithClosure {M : HenkinHierarchy} (hZ : M.IsZ2BigOmega) : M.HasArithClosure :=
  ⟨hZ.omegaModel_eq_univ ▸ isACA0Model_univ, hZ.modelsExists2, hZ.2.1⟩

/-- `IsZ2BigOmega` implies `IsACA0Omega`. -/
theorem isACA0Omega {M} (hZ : IsZ2BigOmega M) : M.IsACA0Omega := ⟨hZ.1, hZ.hasArithClosure⟩

/-- `IsZ2BigOmega` implies `IsZ2Omega`. -/
theorem isZ2Omega {M} (hZ : IsZ2BigOmega M) : M.IsZ2Omega := ⟨hZ.isACA0Omega, hZ.modelsSuslin2⟩

/-- `IsZ2BigOmega` implies `ModelsWKL0`. -/
theorem modelsWKL0 {M} (hZ : IsZ2BigOmega M) : M.ModelsWKL0 := hZ.isACA0Omega.modelsWKL0

end IsZ2BigOmega

/-- If `M.realFuns = Set.univ`, every $A \subseteq \mathbb{R}$ is represented in $\mathcal{M}$. -/
theorem representsRealSet_of_realFuns_eq_univ {M : HenkinHierarchy} (hF : M.realFuns = Set.univ)
    (A : Set ℝ) : M.RepresentsRealSet A := by
  classical
  refine ⟨fun x ↦ if x ∈ A then 1 else 0, hF ▸ Set.mem_univ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ A <;> simp [hx]

/-- If `M.seqs = Set.univ`, then `M.omegaModel = Set.univ`. -/
theorem omegaModel_eq_univ_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    M.omegaModel = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun X ↦ ⟨fun n ↦ if n ∈ X then 1 else 0, hS ▸ Set.mem_univ _,
    fun n ↦ by by_cases hn : n ∈ X <;> simp [hn]⟩

/-- If $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$, then $\mathcal{M}$ satisfies `ModelsQFAC01`. -/
theorem modelsQFAC01_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    M.ModelsQFAC01 := by
  classical
  intro Y _ hall; choose Φ _ hΦ using hall
  exact ⟨Φ, fun _ ↦ hS ▸ Set.mem_univ _, hS ▸ Set.mem_univ _, hΦ⟩

/-- If $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$, then $\mathcal{M}$ satisfies `ModelsSigmaInd`. -/
theorem modelsSigmaInd_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    M.ModelsSigmaInd := by
  classical
  intro Y _ h0 hstep N
  have hall : ∀ n : ℕ, ∃ f ∈ M.seqs, Y f n = 0 := fun n ↦ Nat.rec h0 hstep n
  choose Φ _ hΦ using hall
  exact ⟨Φ, fun _ _ ↦ hS ▸ Set.mem_univ _, hS ▸ Set.mem_univ _, fun n _ ↦ hΦ n⟩

/-- If `M.seqs = Set.univ` and `M.baireFuns1 = Set.univ`, then `M.HasArithClosure`. -/
theorem hasArithClosure_of_seqs_baireFuns1_eq_univ {M : HenkinHierarchy}
    (hS : M.seqs = Set.univ) (hB₁ : M.baireFuns1 = Set.univ) : M.HasArithClosure :=
  ⟨omegaModel_eq_univ_of_seqs_eq_univ hS ▸ isACA0Model_univ,
    ⟨kleeneExists2, hB₁ ▸ Set.mem_univ _, isKleeneExists2_kleeneExists2⟩,
    fun _ _ _ ↦ hS ▸ Set.mem_univ _⟩

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `IsRCA0Omega`. -/
theorem isRCA0Omega_top : (⊤ : HenkinHierarchy).IsRCA0Omega := by simp

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `IsZ2BigOmega`. -/
theorem isZ2BigOmega_top : (⊤ : HenkinHierarchy).IsZ2BigOmega :=
  ⟨isRCA0Omega_top, fun _ _ _ ↦ trivial, ⟨kleeneExists3, trivial, isKleeneExists3_kleeneExists3⟩,
    fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `IsACA0Omega`. -/
theorem isACA0Omega_top : (⊤ : HenkinHierarchy).IsACA0Omega := isZ2BigOmega_top.isACA0Omega

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `IsZ2Omega`. -/
theorem isZ2Omega_top : (⊤ : HenkinHierarchy).IsZ2Omega := isZ2BigOmega_top.isZ2Omega

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `ModelsWKL0`. -/
theorem modelsWKL0_top : (⊤ : HenkinHierarchy).ModelsWKL0 := isZ2BigOmega_top.modelsWKL0

/-- If $\mathcal{S} = \mathbb{N}^{\mathbb{N}}$, then $\mathcal{M}$ satisfies `ModelsWKL0`. -/
theorem modelsWKL0_of_seqs_eq_univ {M : HenkinHierarchy} (hS : M.seqs = Set.univ) :
    M.ModelsWKL0 := by rw [modelsWKL0_iff, hS]; exact modelsWKL0_top

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `ModelsQFAC01`. -/
theorem modelsQFAC01_top : (⊤ : HenkinHierarchy).ModelsQFAC01 := modelsQFAC01_of_seqs_eq_univ rfl

/-- The full hierarchy `⊤` ($\mathcal{V}_\omega$) satisfies `ModelsSigmaInd`. -/
theorem modelsSigmaInd_top : (⊤ : HenkinHierarchy).ModelsSigmaInd :=
  modelsSigmaInd_of_seqs_eq_univ rfl

/-- `⊥` refutes `HasConstClosure`. -/
theorem not_hasConstClosure_bot : ¬ (⊥ : HenkinHierarchy).HasConstClosure := fun h ↦ h.1 0

/-- `⊥` refutes `HasSeqArithClosure`. -/
theorem not_hasSeqArithClosure_bot : ¬ (⊥ : HenkinHierarchy).HasSeqArithClosure := fun h ↦ h.1

/-- `⊥` refutes `HasBaireEvalClosure`. -/
theorem not_hasBaireEvalClosure_bot : ¬ (⊥ : HenkinHierarchy).HasBaireEvalClosure := fun h ↦ h.1 0

/-- `⊥` refutes `HasRealRingClosure`. -/
theorem not_hasRealRingClosure_bot : ¬ (⊥ : HenkinHierarchy).HasRealRingClosure := fun h ↦ h.1 0

/-- `⊥` ($\mathcal{M}_\emptyset$) refutes `IsRCA0Omega` and all comprehension subsystems. -/
theorem not_isRCA0Omega_bot : ¬ (⊥ : HenkinHierarchy).IsRCA0Omega := fun h ↦ h.1.1 0

/-- `⊥` refutes `ModelsExists2`. -/
theorem not_modelsExists2_bot : ¬ (⊥ : HenkinHierarchy).ModelsExists2 := fun ⟨_, h, _⟩ ↦ h

/-- `⊥` refutes `HasArithClosure`. -/
theorem not_hasArithClosure_bot : ¬ (⊥ : HenkinHierarchy).HasArithClosure :=
  fun h ↦ not_modelsExists2_bot h.2.1

/-- `⊥` refutes `IsACA0Omega`. -/
theorem not_isACA0Omega_bot : ¬ (⊥ : HenkinHierarchy).IsACA0Omega := fun h ↦ not_isRCA0Omega_bot h.1

/-- `⊥` refutes `ModelsSuslin2`. -/
theorem not_modelsSuslin2_bot : ¬ (⊥ : HenkinHierarchy).ModelsSuslin2 := fun ⟨_, h, _⟩ ↦ h

/-- `⊥` refutes `IsZ2Omega`. -/
theorem not_isZ2Omega_bot : ¬ (⊥ : HenkinHierarchy).IsZ2Omega := fun h ↦ not_isACA0Omega_bot h.1

/-- `⊥` refutes `IsZ2BigOmega`. -/
theorem not_isZ2BigOmega_bot : ¬ (⊥ : HenkinHierarchy).IsZ2BigOmega := fun h ↦ h.1.1.1 0

/-- Single-carrier modification of `⊥` refuting `HasRealSeqEvalClosure`. -/
theorem exists_not_hasRealSeqEvalClosure : ∃ M : HenkinHierarchy, ¬ M.HasRealSeqEvalClosure :=
  ⟨⟨∅, ∅, {fun _ ↦ 0}, ∅, ∅, ∅, ∅⟩, fun h ↦ h.1 (fun _ ↦ 0) (Set.mem_singleton _) 0⟩

/-- Single-carrier modification of `⊥` refuting `HasRealFunClosure`. -/
theorem exists_not_hasRealFunClosure : ∃ M : HenkinHierarchy, ¬ M.HasRealFunClosure :=
  ⟨⟨∅, {0}, ∅, ∅, ∅, ∅, ∅⟩, fun h ↦ h.2.2.2 0 (Set.mem_singleton 0)⟩

/-- Single-carrier modification of `⊥` refuting `HasCantorBinaryClosure`. -/
theorem exists_not_hasCantorBinaryClosure : ∃ M : HenkinHierarchy, ¬ M.HasCantorBinaryClosure :=
  ⟨⟨{fun _ ↦ 0}, ∅, ∅, ∅, ∅, ∅, ∅⟩, fun h ↦ (h.1 (fun _ ↦ 0) (Set.mem_singleton _)).1⟩

/-- Single-carrier modification of `⊥` refuting `HasPrimRecMuClosure`. -/
theorem exists_not_hasPrimRecMuClosure : ∃ M : HenkinHierarchy, ¬ M.HasPrimRecMuClosure :=
  ⟨⟨{fun _ ↦ 0}, ∅, ∅, ∅, ∅, ∅, ∅⟩, fun h ↦ h.2.2.2.1 (fun _ ↦ 0) (Set.mem_singleton _)⟩

/-- Counterhierarchy with singleton sequence carrier `{allZeroTree}` refuting `ModelsWKL0`. -/
def allZeroTreeHierarchy : HenkinHierarchy := ⟨{allZeroTree}, ∅, ∅, ∅, ∅, ∅, ∅⟩

/-- `allZeroTreeHierarchy` refutes `ModelsWKL0`. -/
theorem not_modelsWKL0_allZeroTreeHierarchy : ¬ allZeroTreeHierarchy.ModelsWKL0 := by
  intro h
  obtain ⟨f, hf, hbr⟩ := h allZeroTree (Set.mem_singleton _) isCodedBinaryTree_allZeroTree
    isInfiniteCodedTree_allZeroTree
  rw [Set.mem_singleton_iff.mp hf] at hbr; exact not_isBinaryBranch_allZeroTree_self hbr

end HenkinHierarchy

/-- The $n$-th unit spike sequence $\mathbf{e}_n : \mathbb{N} \to \mathbb{N}$. -/
def spikeSeq (n k : ℕ) : ℕ := if k = n then 1 else 0

/-- Evaluating `spikeSeq n` at $n$ returns $1$. -/
@[simp, grind =] theorem spikeSeq_self (n : ℕ) : spikeSeq n n = 1 := by simp [spikeSeq]

/-- Evaluating `spikeSeq n` at $k \ne n$ returns $0$. -/
theorem spikeSeq_eq_zero_of_ne {n k : ℕ} (h : k ≠ n) : spikeSeq n k = 0 := by simp [spikeSeq, h]

namespace HenkinHierarchy

/-- Spike-sequence counterhierarchy refuting `ModelsSigmaInd` and `ModelsQFAC01`. -/
def spikeHierarchy : HenkinHierarchy := ⟨Set.range spikeSeq, ∅, ∅, ∅, ∅, {fun f n ↦ 1 - f n}, ∅⟩

private lemma spikeSeq_pair_contradiction {m : ℕ} {Φ : ℕ → ℕ → ℕ}
    (hm0 : spikeSeq m (Nat.pair 0 0) = Φ 0 0) (hm1 : spikeSeq m (Nat.pair 1 1) = Φ 1 1)
    (h0 : 1 - Φ 0 0 = 0) (h1 : 1 - Φ 1 1 = 0) : False := by
  have heq0 : Nat.pair 0 0 = m := by
    by_contra hne; have h := spikeSeq_eq_zero_of_ne hne; omega
  have heq1 : Nat.pair 1 1 = m := by
    by_contra hne; have h := spikeSeq_eq_zero_of_ne hne; omega
  have heq : Nat.pair 0 0 = Nat.pair 1 1 := heq0.trans heq1.symm
  simp at heq

/-- `spikeHierarchy` refutes `ModelsSigmaInd`. -/
theorem not_modelsSigmaInd_spikeHierarchy : ¬ spikeHierarchy.ModelsSigmaInd := by
  intro hInd
  obtain ⟨Φ, _, ⟨m, hm⟩, hY⟩ := hInd (fun f n ↦ 1 - f n) (Set.mem_singleton _)
    ⟨spikeSeq 0, ⟨0, rfl⟩, by simp⟩ (fun n _ ↦ ⟨spikeSeq (n + 1), ⟨n + 1, rfl⟩, by simp⟩) 1
  exact spikeSeq_pair_contradiction
    (by simpa [Nat.unpair_pair] using congrFun hm (Nat.pair 0 0))
    (by simpa [Nat.unpair_pair] using congrFun hm (Nat.pair 1 1))
    (hY 0 (Nat.zero_le 1)) (hY 1 le_rfl)

/-- `spikeHierarchy` refutes `ModelsQFAC01`. -/
theorem not_modelsQFAC01_spikeHierarchy : ¬ spikeHierarchy.ModelsQFAC01 := by
  intro hAC
  obtain ⟨Φ, _, ⟨m, hm⟩, hY⟩ := hAC (fun f n ↦ 1 - f n) (Set.mem_singleton _)
    fun n ↦ ⟨spikeSeq n, ⟨n, rfl⟩, by simp⟩
  exact spikeSeq_pair_contradiction
    (by simpa [Nat.unpair_pair] using congrFun hm (Nat.pair 0 0))
    (by simpa [Nat.unpair_pair] using congrFun hm (Nat.pair 1 1))
    (hY 0) (hY 1)

end HenkinHierarchy

end SubsystemImplicationsAndCountermodels
