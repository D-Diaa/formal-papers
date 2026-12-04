module

public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.GreenBounds

/-!
# Non-Stationary Laakso–Vicsek Graphs for Prescribed Volume and Walk Exponents

This module constructs an elementary family of non-stationary Laakso–Vicsek hierarchical graphs
parameterized by an integer branching factor `M ≥ 1` and a level-by-level replacement schedule
`op : ℕ → StepKind`. Each refinement step replaces every edge of a finite cell by one of three
edge-disjoint subcell configurations:

* `.series`: `2` copies in series (`E ↦ 2 E`, `R ↦ 2 R`, `b ↦ b`, `E R ↦ 4 E R`),
* `.parallel`: `M` parallel chains of `2` copies glued at a shared midpoint (`E ↦ 2 M E`,
  `R ↦ (2 / M) R`, `b ↦ M b`, `E R ↦ 4 E R`),
* `.branch`: `2` copies in series plus `2 M - 2` hanging copies attached at the midpoint
  (`E ↦ 2 M E`, `R ↦ 2 R`, `b ↦ b`, `E R ↦ 4 M E R`).

All declarations in this module are proved unconditionally under standard Lean axioms.

## Main results

* `lvEdgeCount_pos`, `lvCellRes_pos`, `four_mul_lvEdgeCount_mul_lvCellRes_le`: positivity and
  scale monotonicity of cell edge counts and effective resistances.
* `lvSum_succ`, `lvDeg_bdy_eq_one`, `lvDeg_bounds`: exact edge-sum decomposition and uniform
  degree bounds `1 ≤ deg(u) ≤ 2 M` (with boundary degree `1`) on every level-`n` cell.
* `lvFlip_adj`, `lvFold_lvEmb`, `lvFold_adj`: boundary-swapping involution and 1-Lipschitz
  folding retraction from level `n + 1` onto the left-zero level-`n` copy.
* `lvHarm_bounds`, `lvHarm_lip`, `lvGraph_walk_left_right_ge`: harmonic potential with Lipschitz
  constant `2 ^ (-n)` and boundary walk-length lower bound `≥ 2 ^ n`.

## References

* M. T. Barlow, *Which values of the volume growth and escape time exponent are possible for a
  graph?*, Rev. Mat. Iberoam. **20** (2004), no. 1, 1–31, Theorem 2, `doi:10.4171/RMI/378`.
* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*, Trans. Amer. Math.
  Soc. **356** (2004), no. 4, 1501–1533, `doi:10.1090/S0002-9947-03-03414-7`.
* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, LMS Lecture Note Ser. **438**,
  Cambridge Univ. Press, Cambridge, 2017, `doi:10.1017/9781107415690`.

## Tags

weighted graph, Laakso graph, Vicsek graph, volume growth, walk dimension, sub-Gaussian
-/

public section

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Replacement Operations and Greedy Exponent Schedule -/

section Schedule

/-- The three hierarchical replacement operations at each scale of a Laakso–Vicsek graph. -/
inductive StepKind : Type
  | series
  | parallel
  | branch
  deriving DecidableEq, Repr

/-- Number of level-`n` copies combined in one level-`(n + 1)` cell. -/
@[expose] def stepCopyCount (M : ℕ) : StepKind → ℕ
  | .series => 2
  | .parallel => 2 * M
  | .branch => 2 * M

/-- Multiplicative boundary-size factor of a replacement operation. -/
@[expose] def stepBdyMult (M : ℕ) : StepKind → ℕ
  | .series => 1
  | .parallel => M
  | .branch => 1

/-- Next boundary size after one replacement step (definitionally `b` for `.series`/`.branch`). -/
abbrev stepNextBdy (M b : ℕ) : StepKind → ℕ
  | .series => b
  | .parallel => M * b
  | .branch => b

/-- Multiplicative effective-resistance factor of a replacement operation. -/
@[expose] noncomputable def stepResMult (M : ℕ) : StepKind → ℝ
  | .series => 2
  | .parallel => 2 / (M : ℝ)
  | .branch => 2

/-- Size of each outer boundary (left `A_n` and right `B_n`) of the level-`n` cell. -/
@[expose] def lvBdySize (M : ℕ) (op : ℕ → StepKind) : ℕ → ℕ
  | 0 => 1
  | n + 1 => stepNextBdy M (lvBdySize M op n) (op n)

/-- Number of undirected edges `E_n` in the level-`n` cell. -/
@[expose] def lvEdgeCount (M : ℕ) (op : ℕ → StepKind) : ℕ → ℕ
  | 0 => 1
  | n + 1 => stepCopyCount M (op n) * lvEdgeCount M op n

/-- Effective resistance `R_n` between left and right boundaries of the level-`n` cell. -/
@[expose] noncomputable def lvCellRes (M : ℕ) (op : ℕ → StepKind) : ℕ → ℝ
  | 0 => 1
  | n + 1 => stepResMult M (op n) * lvCellRes M op n

@[simp] theorem stepCopyCount_series (M : ℕ) : stepCopyCount M .series = 2 := by rfl

@[simp] theorem stepCopyCount_parallel (M : ℕ) : stepCopyCount M .parallel = 2 * M := by rfl

@[simp] theorem stepCopyCount_branch (M : ℕ) : stepCopyCount M .branch = 2 * M := by rfl

@[simp] theorem stepResMult_series (M : ℕ) : stepResMult M .series = 2 := by rfl

@[simp] theorem stepResMult_parallel (M : ℕ) : stepResMult M .parallel = 2 / (M : ℝ) := by rfl

@[simp] theorem stepResMult_branch (M : ℕ) : stepResMult M .branch = 2 := by rfl

@[simp] theorem lvEdgeCount_zero (M : ℕ) (op : ℕ → StepKind) : lvEdgeCount M op 0 = 1 := by rfl

@[simp] theorem lvEdgeCount_succ (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    lvEdgeCount M op (n + 1) = stepCopyCount M (op n) * lvEdgeCount M op n := by rfl

@[simp] theorem lvCellRes_zero (M : ℕ) (op : ℕ → StepKind) : lvCellRes M op 0 = 1 := by rfl

@[simp] theorem lvCellRes_succ (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    lvCellRes M op (n + 1) = stepResMult M (op n) * lvCellRes M op n := by rfl

lemma stepNextBdy_eq_mul (M b : ℕ) (k : StepKind) :
    stepNextBdy M b k = stepBdyMult M k * b := by
  cases k <;> simp [stepNextBdy, stepBdyMult]

/-- Positivity of the boundary size `lvBdySize M op n` whenever `1 ≤ M`. -/
theorem lvBdySize_pos {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    0 < lvBdySize M op n := by
  induction n with
  | zero => simp [lvBdySize]
  | succ n ih =>
    rw [lvBdySize]
    cases op n <;> simp only [stepNextBdy] <;> positivity

/-- Positivity of the edge count `lvEdgeCount M op n` whenever `1 ≤ M`. -/
theorem lvEdgeCount_pos {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    0 < lvEdgeCount M op n := by
  induction n with
  | zero => simp [lvEdgeCount]
  | succ n ih =>
    rw [lvEdgeCount]
    cases op n <;> simp only [stepCopyCount] <;> positivity

/-- Every level-`n` cell has at least `2 ^ n` undirected edges. -/
theorem two_pow_le_lvEdgeCount {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    2 ^ n ≤ lvEdgeCount M op n := by
  induction n with
  | zero => simp [lvEdgeCount]
  | succ n ih =>
    rw [pow_succ', lvEdgeCount]
    have h2 : 2 ≤ stepCopyCount M (op n) := by
      cases op n <;> simp only [stepCopyCount] <;> omega
    exact Nat.mul_le_mul h2 ih

/-- Positivity of the effective resistance `lvCellRes M op n` whenever `1 ≤ M`. -/
theorem lvCellRes_pos {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    0 < lvCellRes M op n := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  induction n with
  | zero => simp [lvCellRes]
  | succ n ih =>
    rw [lvCellRes]
    cases op n <;> simp only [stepResMult] <;> positivity

/-- At every scale, `4 * E_n * R_n ≤ E_{n+1} * R_{n+1}` (monotonicity of walk time scale). -/
theorem four_mul_lvEdgeCount_mul_lvCellRes_le {M : ℕ} (hM : 1 ≤ M)
    (op : ℕ → StepKind) (n : ℕ) :
    4 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) ≤
      (lvEdgeCount M op (n + 1) : ℝ) * lvCellRes M op (n + 1) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hEn : (0 : ℝ) < (lvEdgeCount M op n : ℝ) := by exact_mod_cast lvEdgeCount_pos hM op n
  have hRn : 0 < lvCellRes M op n := lvCellRes_pos hM op n
  rw [lvEdgeCount, lvCellRes, Nat.cast_mul]
  cases op n
  · simp only [stepCopyCount, stepResMult, Nat.cast_ofNat]
    linarith
  · simp only [stepCopyCount, stepResMult, Nat.cast_mul, Nat.cast_ofNat]
    have hEq : 2 * (M : ℝ) * (lvEdgeCount M op n : ℝ) * (2 / (M : ℝ) * lvCellRes M op n) =
        4 * ((lvEdgeCount M op n : ℝ) * lvCellRes M op n) := by
      field_simp [hMpos.ne']
      ring
    linarith
  · simp only [stepCopyCount, stepResMult, Nat.cast_mul, Nat.cast_ofNat]
    have hprod : 0 < (lvEdgeCount M op n : ℝ) * lvCellRes M op n := mul_pos hEn hRn
    nlinarith

end Schedule

/-! ### Section 2: Step-Parametric Quotient-Free Finite Cells and Edge-Sum Splitting -/

section FiniteCells

/-- Index type of subcell copies inside a single replacement step `k`. -/
abbrev CopyIdx (M : ℕ) : StepKind → Type
  | .series => Bool
  | .parallel => Bool × Fin M
  | .branch => Bool ⊕ Fin (2 * M - 2)

instance instDecidableEqCopyIdx (M : ℕ) : (k : StepKind) → DecidableEq (CopyIdx M k)
  | .series => inferInstanceAs (DecidableEq Bool)
  | .parallel => inferInstanceAs (DecidableEq (Bool × Fin M))
  | .branch => inferInstanceAs (DecidableEq (Bool ⊕ Fin (2 * M - 2)))

instance instFintypeCopyIdx (M : ℕ) : (k : StepKind) → Fintype (CopyIdx M k)
  | .series => inferInstanceAs (Fintype Bool)
  | .parallel => inferInstanceAs (Fintype (Bool × Fin M))
  | .branch => inferInstanceAs (Fintype (Bool ⊕ Fin (2 * M - 2)))

/-- The cardinality of `CopyIdx M k` equals `stepCopyCount M k` whenever `1 ≤ M`. -/
theorem card_copyIdx {M : ℕ} (hM : 1 ≤ M) (k : StepKind) :
    Fintype.card (CopyIdx M k) = stepCopyCount M k := by
  cases k with
  | series => simp [stepCopyCount]
  | parallel => simp [stepCopyCount]
  | branch => simp [stepCopyCount]; omega

/-- Sum expansion over `CopyIdx M .series`. -/
theorem sum_copyIdx_series {M : ℕ} {α : Type*} [AddCommMonoid α]
    (f : CopyIdx M .series → α) :
    ∑ i : CopyIdx M .series, f i = f false + f true := by
  rw [Fintype.sum_bool, add_comm]

/-- Sum expansion over `CopyIdx M .parallel`. -/
theorem sum_copyIdx_parallel {M : ℕ} {α : Type*} [AddCommMonoid α]
    (f : CopyIdx M .parallel → α) :
    ∑ i : CopyIdx M .parallel, f i =
      (∑ j : Fin M, f (false, j)) + ∑ j : Fin M, f (true, j) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- Sum expansion over `CopyIdx M .branch`. -/
theorem sum_copyIdx_branch {M : ℕ} {α : Type*} [AddCommMonoid α]
    (f : CopyIdx M .branch → α) :
    ∑ i : CopyIdx M .branch, f i =
      f (Sum.inl false) + f (Sum.inl true) + ∑ j : Fin (2 * M - 2), f (Sum.inr j) := by
  rw [Fintype.sum_sum_type, Fintype.sum_bool, add_comm (f (Sum.inl true))]

/-- Distinguished left-zero subcell index used for the canonical level embedding `lvEmb`. -/
@[expose] def leftZeroCopy (M : ℕ) (hM : 1 ≤ M) : (k : StepKind) → CopyIdx M k
  | .series => false
  | .parallel => (false, ⟨0, hM⟩)
  | .branch => Sum.inl false

/-- Generic cell vertex type: left boundary `Fin b`, right boundary `Fin b`, and interior `I`. -/
abbrev StepVert (b : ℕ) (I : Type) : Type := Fin b ⊕ Fin b ⊕ I

/-- Left-boundary vertex constructor. -/
abbrev lvLeft {b : ℕ} {I : Type} (w : Fin b) : StepVert b I := Sum.inl w

/-- Right-boundary vertex constructor. -/
abbrev lvRight {b : ℕ} {I : Type} (w : Fin b) : StepVert b I := Sum.inr (Sum.inl w)

/-- Interior vertex constructor. -/
abbrev lvInt {b : ℕ} {I : Type} (x : I) : StepVert b I := Sum.inr (Sum.inr x)

/-- Left (`s = false`) or right (`s = true`) boundary vertex of a cell. -/
abbrev sideVert {b : ℕ} {I : Type} (s : Bool) (w : Fin b) : StepVert b I :=
  if s then lvRight w else lvLeft w

/-- Left boundary evaluation `sideVert false w = lvLeft w`. -/
@[simp] theorem sideVert_false {b : ℕ} {I : Type} (w : Fin b) :
    sideVert (I := I) false w = lvLeft w := rfl

/-- Right boundary evaluation `sideVert true w = lvRight w`. -/
@[simp] theorem sideVert_true {b : ℕ} {I : Type} (w : Fin b) :
    sideVert (I := I) true w = lvRight w := rfl

/-- Left and right boundary vertices are always distinct. -/
@[simp] theorem lvLeft_ne_lvRight {b : ℕ} {I : Type} (w₁ w₂ : Fin b) :
    (lvLeft w₁ : StepVert b I) ≠ lvRight w₂ := by
  simp

/-- One-step interior vertex type produced from boundary size `b` and interior `I` by step `k`. -/
abbrev StepIntV (M b : ℕ) (I : Type) : StepKind → Type
  | .series => Fin b ⊕ (Bool × I)
  | .parallel => Fin b ⊕ ((Bool × Fin M) × I)
  | .branch => Fin b ⊕ ((Bool ⊕ Fin (2 * M - 2)) × I) ⊕ (Fin (2 * M - 2) × Fin b)

instance instDecidableEqStepIntV (M b : ℕ) (I : Type) [DecidableEq I] :
    (k : StepKind) → DecidableEq (StepIntV M b I k)
  | .series => inferInstanceAs (DecidableEq (Fin b ⊕ (Bool × I)))
  | .parallel => inferInstanceAs (DecidableEq (Fin b ⊕ ((Bool × Fin M) × I)))
  | .branch =>
      inferInstanceAs (DecidableEq (Fin b ⊕ ((Bool ⊕ Fin (2 * M - 2)) × I) ⊕
        (Fin (2 * M - 2) × Fin b)))

instance instFintypeStepIntV (M b : ℕ) (I : Type) [Fintype I] :
    (k : StepKind) → Fintype (StepIntV M b I k)
  | .series => inferInstanceAs (Fintype (Fin b ⊕ (Bool × I)))
  | .parallel => inferInstanceAs (Fintype (Fin b ⊕ ((Bool × Fin M) × I)))
  | .branch =>
      inferInstanceAs (Fintype (Fin b ⊕ ((Bool ⊕ Fin (2 * M - 2)) × I) ⊕
        (Fin (2 * M - 2) × Fin b)))

/-- Midpoint interior vertex constructor for a single replacement step `k`. -/
@[expose] def stepMid {M b : ℕ} {I : Type} : (k : StepKind) → Fin b → StepIntV M b I k
  | .series, w => Sum.inl w
  | .parallel, w => Sum.inl w
  | .branch, w => Sum.inl w

/-- One-step embedding of copy `i : CopyIdx M k` into the refined cell `StepVert`. -/
@[expose] def stepEmbedCopy (M b : ℕ) (I : Type) :
    (k : StepKind) → CopyIdx M k → StepVert b I → StepVert (stepNextBdy M b k) (StepIntV M b I k)
  | .series, false, Sum.inl w => lvLeft w
  | .series, false, Sum.inr (Sum.inl w) => lvInt (Sum.inl w)
  | .series, false, Sum.inr (Sum.inr x) => lvInt (Sum.inr (false, x))
  | .series, true, Sum.inl w => lvInt (Sum.inl w)
  | .series, true, Sum.inr (Sum.inl w) => lvRight w
  | .series, true, Sum.inr (Sum.inr x) => lvInt (Sum.inr (true, x))
  | .parallel, (false, j), Sum.inl w => lvLeft (finProdFinEquiv (j, w))
  | .parallel, (false, _), Sum.inr (Sum.inl w) => lvInt (Sum.inl w)
  | .parallel, (false, j), Sum.inr (Sum.inr x) => lvInt (Sum.inr ((false, j), x))
  | .parallel, (true, _), Sum.inl w => lvInt (Sum.inl w)
  | .parallel, (true, j), Sum.inr (Sum.inl w) => lvRight (finProdFinEquiv (j, w))
  | .parallel, (true, j), Sum.inr (Sum.inr x) => lvInt (Sum.inr ((true, j), x))
  | .branch, Sum.inl false, Sum.inl w => lvLeft w
  | .branch, Sum.inl false, Sum.inr (Sum.inl w) => lvInt (Sum.inl w)
  | .branch, Sum.inl false, Sum.inr (Sum.inr x) => lvInt (Sum.inr (Sum.inl (Sum.inl false, x)))
  | .branch, Sum.inl true, Sum.inl w => lvInt (Sum.inl w)
  | .branch, Sum.inl true, Sum.inr (Sum.inl w) => lvRight w
  | .branch, Sum.inl true, Sum.inr (Sum.inr x) => lvInt (Sum.inr (Sum.inl (Sum.inl true, x)))
  | .branch, Sum.inr _, Sum.inl w => lvInt (Sum.inl w)
  | .branch, Sum.inr j, Sum.inr (Sum.inl w) => lvInt (Sum.inr (Sum.inr (j, w)))
  | .branch, Sum.inr j, Sum.inr (Sum.inr x) => lvInt (Sum.inr (Sum.inl (Sum.inr j, x)))

/-- Injectivity of `stepEmbedCopy` for every step `k` and copy index `i`. -/
theorem stepEmbedCopy_injective (M b : ℕ) (I : Type) (k : StepKind) (i : CopyIdx M k) :
    Function.Injective (stepEmbedCopy M b I k i) := by
  intro u v h
  cases k with
  | series =>
    cases i <;> rcases u with w | w | x <;> rcases v with w' | w' | x' <;>
      simp_all [stepEmbedCopy]
  | parallel =>
    rcases i with ⟨t, j⟩
    cases t <;> rcases u with w | w | x <;> rcases v with w' | w' | x' <;>
      simp_all [stepEmbedCopy]
  | branch =>
    rcases i with t | j
    · cases t <;> rcases u with w | w | x <;> rcases v with w' | w' | x' <;>
        simp_all [stepEmbedCopy]
    · rcases u with w | w | x <;> rcases v with w' | w' | x' <;>
        simp_all [stepEmbedCopy]

/-- Distinct copies in one replacement step can meet ONLY at the shared midpoint `stepMid k w`,
and only via boundary vertices of the two copies. -/
theorem stepEmbedCopy_eq_of_ne {M b : ℕ} {I : Type} {k : StepKind} {i₁ i₂ : CopyIdx M k}
    (hne : i₁ ≠ i₂) {u₁ u₂ : StepVert b I}
    (heq : stepEmbedCopy M b I k i₁ u₁ = stepEmbedCopy M b I k i₂ u₂) :
    (∃ w : Fin b, u₁ = lvLeft w ∨ u₁ = lvRight w) ∧
    (∃ w : Fin b, u₂ = lvLeft w ∨ u₂ = lvRight w) ∧
    (∃ w : Fin b, stepEmbedCopy M b I k i₁ u₁ = lvInt (stepMid k w)) := by
  cases k with
  | series =>
    cases i₁ <;> cases i₂
    · exact absurd rfl hne
    · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp [stepEmbedCopy] at heq
      exact ⟨⟨w, Or.inr rfl⟩, ⟨w', Or.inl rfl⟩, ⟨w, rfl⟩⟩
    · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp [stepEmbedCopy] at heq
      exact ⟨⟨w, Or.inl rfl⟩, ⟨w', Or.inr rfl⟩, ⟨w, rfl⟩⟩
    · exact absurd rfl hne
  | parallel =>
    rcases i₁ with ⟨t₁, j₁⟩; rcases i₂ with ⟨t₂, j₂⟩
    cases t₁ <;> cases t₂
    · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp only [stepEmbedCopy, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
          EmbeddingLike.apply_eq_iff_eq] at heq
      · exact (hne (congrArg (Prod.mk false) heq.1)).elim
      · exact ⟨⟨w, Or.inr rfl⟩, ⟨w', Or.inr rfl⟩, ⟨w, rfl⟩⟩
      · exact (hne (congrArg (Prod.mk false) heq.1.2)).elim
    · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp only [stepEmbedCopy, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
          false_and] at heq
      exact ⟨⟨w, Or.inr rfl⟩, ⟨w', Or.inl rfl⟩, ⟨w, rfl⟩⟩
    · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp only [stepEmbedCopy, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
          false_and] at heq
      exact ⟨⟨w, Or.inl rfl⟩, ⟨w', Or.inr rfl⟩, ⟨w, rfl⟩⟩
    · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp only [stepEmbedCopy, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
          EmbeddingLike.apply_eq_iff_eq] at heq
      · exact ⟨⟨w, Or.inl rfl⟩, ⟨w', Or.inl rfl⟩, ⟨w, rfl⟩⟩
      · exact (hne (congrArg (Prod.mk true) heq.1)).elim
      · exact (hne (congrArg (Prod.mk true) heq.1.2)).elim
  | branch =>
    rcases i₁ with t₁ | j₁ <;> rcases i₂ with t₂ | j₂
    · cases t₁ <;> cases t₂
      · exact absurd rfl hne
      · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
          simp [stepEmbedCopy] at heq
        exact ⟨⟨w, Or.inr rfl⟩, ⟨w', Or.inl rfl⟩, ⟨w, rfl⟩⟩
      · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
          simp [stepEmbedCopy] at heq
        exact ⟨⟨w, Or.inl rfl⟩, ⟨w', Or.inr rfl⟩, ⟨w, rfl⟩⟩
      · exact absurd rfl hne
    · cases t₁ <;> rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp [stepEmbedCopy] at heq
      · exact ⟨⟨w, Or.inr rfl⟩, ⟨w', Or.inl rfl⟩, ⟨w, rfl⟩⟩
      · exact ⟨⟨w, Or.inl rfl⟩, ⟨w', Or.inl rfl⟩, ⟨w, rfl⟩⟩
    · cases t₂ <;> rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp [stepEmbedCopy] at heq
      · exact ⟨⟨w, Or.inl rfl⟩, ⟨w', Or.inr rfl⟩, ⟨w, rfl⟩⟩
      · exact ⟨⟨w, Or.inl rfl⟩, ⟨w', Or.inl rfl⟩, ⟨w, rfl⟩⟩
    · rcases u₁ with w | w | x <;> rcases u₂ with w' | w' | x' <;>
        simp only [stepEmbedCopy, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at heq
      · exact ⟨⟨w, Or.inl rfl⟩, ⟨w', Or.inl rfl⟩, ⟨w, rfl⟩⟩
      · exact absurd (congrArg Sum.inr heq.1) hne
      · exact absurd (congrArg Sum.inr heq.1) hne

/-- Two distinct copies in a single replacement step can intersect only along matching entire
boundary faces `sideVert t₁` and `sideVert t₂`. -/
theorem stepEmbedCopy_ne_sideVert {M b : ℕ} {I : Type} {k : StepKind}
    {i₁ i₂ : CopyIdx M k} (hne : i₁ ≠ i₂) {v₁ v₂ : StepVert b I}
    (heq : stepEmbedCopy M b I k i₁ v₁ = stepEmbedCopy M b I k i₂ v₂) :
    ∃ (t₁ t₂ : Bool) (W : Fin b),
      v₁ = sideVert t₁ W ∧ v₂ = sideVert t₂ W ∧
      ∀ W' : Fin b,
        stepEmbedCopy M b I k i₁ (sideVert t₁ W') =
          stepEmbedCopy M b I k i₂ (sideVert t₂ W') := by
  cases k with
  | series =>
    cases i₁ <;> cases i₂
    · exact (hne rfl).elim
    · rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvLeft, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq, false_and] at heq
      subst heq; exact ⟨true, false, w₁, rfl, rfl, fun _ ↦ rfl⟩
    · rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvLeft, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, Bool.true_eq_false, reduceCtorEq, false_and] at heq
      subst heq; exact ⟨false, true, w₁, rfl, rfl, fun _ ↦ rfl⟩
    · exact (hne rfl).elim
  | parallel =>
    rcases i₁ with ⟨t₁, j₁⟩; rcases i₂ with ⟨t₂, j₂⟩
    cases t₁ <;> cases t₂
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
      rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvLeft, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at heq
      · exact (hj heq.1).elim
      · subst heq; exact ⟨true, true, w₁, rfl, rfl, fun _ ↦ rfl⟩
      · exact (hj heq.1.2).elim
    · rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvLeft, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq, false_and] at heq
      subst heq; exact ⟨true, false, w₁, rfl, rfl, fun _ ↦ rfl⟩
    · rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvLeft, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, Bool.true_eq_false, reduceCtorEq, false_and] at heq
      subst heq; exact ⟨false, true, w₁, rfl, rfl, fun _ ↦ rfl⟩
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
      rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at heq
      · subst heq; exact ⟨false, false, w₁, rfl, rfl, fun _ ↦ rfl⟩
      · exact (hj heq.1).elim
      · exact (hj heq.1.2).elim
  | branch =>
    rcases i₁ with t₁ | j₁ <;> rcases i₂ with t₂ | j₂
    · cases t₁ <;> cases t₂
      · exact (hne rfl).elim
      · rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
          simp only [stepEmbedCopy, lvLeft, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
            Prod.mk.injEq, Bool.false_eq_true, reduceCtorEq, false_and] at heq
        subst heq; exact ⟨true, false, w₁, rfl, rfl, fun _ ↦ rfl⟩
      · rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
          simp only [stepEmbedCopy, lvLeft, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
            Prod.mk.injEq, Bool.true_eq_false, reduceCtorEq, false_and] at heq
        subst heq; exact ⟨false, true, w₁, rfl, rfl, fun _ ↦ rfl⟩
      · exact (hne rfl).elim
    · cases t₁ <;> rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvLeft, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, reduceCtorEq, false_and] at heq
      · subst heq; exact ⟨true, false, w₁, rfl, rfl, fun _ ↦ rfl⟩
      · subst heq; exact ⟨false, false, w₁, rfl, rfl, fun _ ↦ rfl⟩
    · cases t₂ <;> rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvLeft, lvRight, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          Prod.mk.injEq, reduceCtorEq, false_and] at heq
      · subst heq; exact ⟨false, true, w₁, rfl, rfl, fun _ ↦ rfl⟩
      · subst heq; exact ⟨false, false, w₁, rfl, rfl, fun _ ↦ rfl⟩
    · have hj : j₁ ≠ j₂ := fun h ↦ hne (by subst h; rfl)
      rcases v₁ with w₁ | w₁ | x₁ <;> rcases v₂ with w₂ | w₂ | x₂ <;>
        simp only [stepEmbedCopy, lvInt, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, Prod.mk.injEq] at heq
      · subst heq; exact ⟨false, false, w₁, rfl, rfl, fun _ ↦ rfl⟩
      · exact (hj heq.1).elim
      · exact (hj heq.1).elim

/-- Outer-boundary preimage characterization for a `.series` step. -/
theorem stepEmbedCopy_series_eq_sideVert {M b : ℕ} {I : Type} {i' : CopyIdx M .series}
    {v : StepVert b I} {t : Bool} {W' : Fin b}
    (h : stepEmbedCopy M b I .series i' v = sideVert t W') :
    v = sideVert t W' ∧
      ∀ w' : Fin b, stepEmbedCopy M b I .series i' (sideVert t w') = sideVert t w' := by
  cases i' <;> cases t <;> rcases v with w | w | x <;>
    simp only [stepEmbedCopy, sideVert, Bool.false_eq_true, ↓reduceIte, lvLeft, lvRight, lvInt,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · subst h; exact ⟨rfl, fun _ ↦ rfl⟩
  · subst h; exact ⟨rfl, fun _ ↦ rfl⟩

/-- Outer-boundary preimage characterization for a `.branch` step. -/
theorem stepEmbedCopy_branch_eq_sideVert {M b : ℕ} {I : Type} {i' : CopyIdx M .branch}
    {v : StepVert b I} {t : Bool} {W' : Fin b}
    (h : stepEmbedCopy M b I .branch i' v = sideVert t W') :
    v = sideVert t W' ∧
      ∀ w' : Fin b, stepEmbedCopy M b I .branch i' (sideVert t w') = sideVert t w' := by
  rcases i' with t' | j
  · cases t' <;> cases t <;> rcases v with w | w | x <;>
      simp only [stepEmbedCopy, sideVert, Bool.false_eq_true, ↓reduceIte, lvLeft, lvRight, lvInt,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · subst h; exact ⟨rfl, fun _ ↦ rfl⟩
    · subst h; exact ⟨rfl, fun _ ↦ rfl⟩
  · cases t <;> rcases v with w | w | x <;>
      simp only [stepEmbedCopy, sideVert, Bool.false_eq_true, ↓reduceIte, lvLeft, lvRight, lvInt,
        Sum.inr.injEq, reduceCtorEq] at h

/-- Outer-boundary preimage characterization for a `.parallel` step. -/
theorem stepEmbedCopy_parallel_eq_sideVert {M b : ℕ} {I : Type} {i' : CopyIdx M .parallel}
    {v : StepVert b I} {t : Bool} {W' : Fin (M * b)}
    (h : stepEmbedCopy M b I .parallel i' v = sideVert t W') :
    ∃ (j : Fin M) (w : Fin b), W' = finProdFinEquiv (j, w) ∧ v = sideVert t w ∧
      ∀ w' : Fin b,
        stepEmbedCopy M b I .parallel i' (sideVert t w') =
          sideVert t (finProdFinEquiv (j, w')) := by
  rcases i' with ⟨t', j⟩
  cases t' <;> cases t <;> rcases v with w | w | x <;>
    simp only [stepEmbedCopy, sideVert, Bool.false_eq_true, ↓reduceIte, lvLeft, lvRight, lvInt,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · exact ⟨j, w, h.symm, rfl, fun _ ↦ rfl⟩
  · exact ⟨j, w, h.symm, rfl, fun _ ↦ rfl⟩

/-- Every vertex of a refined cell lies in the image of at least one subcell copy. -/
theorem stepEmbedCopy_surj {M b : ℕ} (hM : 1 ≤ M) {I : Type} (k : StepKind)
    (u : StepVert (stepNextBdy M b k) (StepIntV M b I k)) :
    ∃ (i : CopyIdx M k) (u' : StepVert b I), stepEmbedCopy M b I k i u' = u := by
  cases k with
  | series =>
    rcases u with w | w | (w | ⟨t, x⟩)
    · exact ⟨false, lvLeft w, rfl⟩
    · exact ⟨true, lvRight w, rfl⟩
    · exact ⟨false, lvRight w, rfl⟩
    · exact ⟨t, lvInt x, by cases t <;> rfl⟩
  | parallel =>
    rcases u with w | w | (w | ⟨⟨t, j⟩, x⟩)
    · refine ⟨(false, (finProdFinEquiv.symm w).1), lvLeft (finProdFinEquiv.symm w).2, ?_⟩
      dsimp only [stepEmbedCopy]
      rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
    · refine ⟨(true, (finProdFinEquiv.symm w).1), lvRight (finProdFinEquiv.symm w).2, ?_⟩
      dsimp only [stepEmbedCopy]
      rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
    · exact ⟨(false, ⟨0, hM⟩), lvRight w, rfl⟩
    · exact ⟨(t, j), lvInt x, by cases t <;> rfl⟩
  | branch =>
    rcases u with w | w | (w | ⟨i, x⟩ | ⟨j, w⟩)
    · exact ⟨Sum.inl false, lvLeft w, rfl⟩
    · exact ⟨Sum.inl true, lvRight w, rfl⟩
    · exact ⟨Sum.inl false, lvRight w, rfl⟩
    · refine ⟨i, lvInt x, ?_⟩
      rcases i with t | j
      · cases t <;> rfl
      · rfl
    · exact ⟨Sum.inr j, lvRight w, rfl⟩

/-- Interior vertex type of the level-`n` Laakso–Vicsek cell. -/
@[expose] def LVIntV (M : ℕ) (op : ℕ → StepKind) : ℕ → Type
  | 0 => Empty
  | n + 1 => StepIntV M (lvBdySize M op n) (LVIntV M op n) (op n)

instance instDecidableEqLVIntV (M : ℕ) (op : ℕ → StepKind) :
    (n : ℕ) → DecidableEq (LVIntV M op n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n + 1 =>
    let _ : DecidableEq (LVIntV M op n) := instDecidableEqLVIntV M op n
    instDecidableEqStepIntV M (lvBdySize M op n) (LVIntV M op n) (op n)

instance instFintypeLVIntV (M : ℕ) (op : ℕ → StepKind) :
    (n : ℕ) → Fintype (LVIntV M op n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 =>
    let _ : Fintype (LVIntV M op n) := instFintypeLVIntV M op n
    instFintypeStepIntV M (lvBdySize M op n) (LVIntV M op n) (op n)

/-- Vertex set of the level-`n` Laakso–Vicsek cell. -/
abbrev LVVert (M : ℕ) (op : ℕ → StepKind) (n : ℕ) : Type :=
  StepVert (lvBdySize M op n) (LVIntV M op n)

/-- Shared midpoint interior vertex `w` in `LVIntV M op (n + 1)`. -/
@[expose] def lvMid {M : ℕ} {op : ℕ → StepKind} {n : ℕ} (w : Fin (lvBdySize M op n)) :
    LVIntV M op (n + 1) :=
  stepMid (op n) w

/-- Embedding of copy `i : CopyIdx M (op n)` of the level-`n` cell into level `n + 1`. -/
@[expose] def lvEmbedCopy (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    CopyIdx M (op n) → LVVert M op n → LVVert M op (n + 1) :=
  stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) (op n)

/-- Definitional formula for `lvEmbedCopy`. -/
lemma lvEmbedCopy_def (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (i : CopyIdx M (op n))
    (u : LVVert M op n) :
    lvEmbedCopy M op n i u =
      stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) (op n) i u := by rfl

/-- Injectivity of `lvEmbedCopy`. -/
theorem lvEmbedCopy_injective (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (i : CopyIdx M (op n)) :
    Function.Injective (lvEmbedCopy M op n i) :=
  stepEmbedCopy_injective M (lvBdySize M op n) (LVIntV M op n) (op n) i

/-- Canonical left-zero embedding `LVVert M op n → LVVert M op (n + 1)`. -/
@[expose] def lvEmb (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    LVVert M op n → LVVert M op (n + 1) :=
  lvEmbedCopy M op n (leftZeroCopy M hM (op n))

/-- Injectivity of `lvEmb`. -/
theorem lvEmb_injective (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    Function.Injective (lvEmb M hM op n) :=
  lvEmbedCopy_injective M op n _

/-- The canonical embedding `lvEmb` never lands on a right-boundary vertex. -/
theorem lvEmb_ne_lvRight (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ)
    (u : LVVert M op n) (W : Fin (lvBdySize M op (n + 1))) :
    lvEmb M hM op n u ≠ lvRight W := by
  have hstep : ∀ (hk : StepKind) (W' : Fin (stepNextBdy M (lvBdySize M op n) hk)),
      stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) hk (leftZeroCopy M hM hk) u ≠
        lvRight W' := fun hk W' ↦ by
    cases hk <;> rcases u with w | w | x <;>
      simp [stepEmbedCopy, leftZeroCopy, lvLeft, lvRight, lvInt]
  exact hstep (op n) W

/-- `lvEmb u` hits the shared midpoint `lvInt (lvMid w)` if and only if `u = lvRight w`. -/
theorem lvEmb_eq_lvMid_iff {M : ℕ} (hM : 1 ≤ M) {op : ℕ → StepKind} {n : ℕ}
    {u : LVVert M op n} {w : Fin (lvBdySize M op n)} :
    lvEmb M hM op n u = lvInt (lvMid w) ↔ u = lvRight w := by
  have hstep : ∀ (hk : StepKind),
      stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) hk (leftZeroCopy M hM hk) u =
        lvInt (stepMid hk w) ↔ u = lvRight w := fun hk ↦ by
    cases hk <;> rcases u with w' | w' | x <;>
      simp [stepEmbedCopy, leftZeroCopy, stepMid, lvLeft, lvRight, lvInt]
  exact hstep (op n)

/-- Distinct subcell copies in level `n + 1` can intersect ONLY at `lvInt (lvMid w)`. -/
theorem lvEmbedCopy_eq_of_ne {M : ℕ} {op : ℕ → StepKind} {n : ℕ}
    {i₁ i₂ : CopyIdx M (op n)} (hne : i₁ ≠ i₂) {u₁ u₂ : LVVert M op n}
    (heq : lvEmbedCopy M op n i₁ u₁ = lvEmbedCopy M op n i₂ u₂) :
    (∃ w : Fin (lvBdySize M op n), u₁ = lvLeft w ∨ u₁ = lvRight w) ∧
    (∃ w : Fin (lvBdySize M op n), u₂ = lvLeft w ∨ u₂ = lvRight w) ∧
    (∃ w : Fin (lvBdySize M op n), lvEmbedCopy M op n i₁ u₁ = lvInt (lvMid w)) :=
  stepEmbedCopy_eq_of_ne hne heq

/-- Adjacency relation on `LVVert M op n`: at level `0` a single edge connects the unique left
and right boundary vertices; at level `n + 1` edges are the disjoint union of subcell edges. -/
@[expose] def lvAdj (M : ℕ) (op : ℕ → StepKind) :
    (n : ℕ) → LVVert M op n → LVVert M op n → Prop
  | 0, u, v =>
      (u = lvLeft ⟨0, zero_lt_one⟩ ∧ v = lvRight ⟨0, zero_lt_one⟩) ∨
      (u = lvRight ⟨0, zero_lt_one⟩ ∧ v = lvLeft ⟨0, zero_lt_one⟩)
  | n + 1, u, v =>
      ∃ i : CopyIdx M (op n), ∃ u' v' : LVVert M op n,
        lvAdj M op n u' v' ∧ u = lvEmbedCopy M op n i u' ∧ v = lvEmbedCopy M op n i v'

instance instDecidableRelLVAdj (M : ℕ) (op : ℕ → StepKind) :
    (n : ℕ) → DecidableRel (lvAdj M op n)
  | 0 => fun u v ↦ by
      dsimp only [lvAdj]
      exact @instDecidableOr _ _
        (@instDecidableAnd _ _ ((inferInstance : DecidableEq (Fin 1 ⊕ Fin 1 ⊕ Empty)) u _)
          ((inferInstance : DecidableEq (Fin 1 ⊕ Fin 1 ⊕ Empty)) v _))
        (@instDecidableAnd _ _ ((inferInstance : DecidableEq (Fin 1 ⊕ Fin 1 ⊕ Empty)) u _)
          ((inferInstance : DecidableEq (Fin 1 ⊕ Fin 1 ⊕ Empty)) v _))
  | n + 1 =>
    let _ : DecidableRel (lvAdj M op n) := instDecidableRelLVAdj M op n
    fun u v ↦ by
      dsimp only [lvAdj]
      exact inferInstance

/-- Symmetry of `lvAdj`. -/
theorem lvAdj_symm {M : ℕ} {op : ℕ → StepKind} :
    ∀ {n : ℕ} {u v : LVVert M op n}, lvAdj M op n u v → lvAdj M op n v u
  | 0, _, _, Or.inl ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩
  | 0, _, _, Or.inr ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩
  | _ + 1, _, _, ⟨i, u', v', hadj, rfl, rfl⟩ => ⟨i, v', u', lvAdj_symm hadj, rfl, rfl⟩

/-- Irreflexivity of `lvAdj`. -/
theorem lvAdj_irrefl {M : ℕ} {op : ℕ → StepKind} :
    ∀ {n : ℕ} (u : LVVert M op n), ¬ lvAdj M op n u u
  | 0, _, Or.inl ⟨h1, h2⟩ => by simpa using h1.symm.trans h2
  | 0, _, Or.inr ⟨h1, h2⟩ => by simpa using h1.symm.trans h2
  | n + 1, _, ⟨i, u', v', hadj, h1, h2⟩ => by
    have huv : u' = v' := lvEmbedCopy_injective M op n i (h1.symm.trans h2)
    subst huv
    exact lvAdj_irrefl u' hadj

/-- The finite level-`n` Laakso–Vicsek cell as a `SimpleGraph`. -/
@[expose] def lvGraph (M : ℕ) (op : ℕ → StepKind) (n : ℕ) : SimpleGraph (LVVert M op n) where
  Adj := lvAdj M op n
  symm := ⟨fun _ _ h ↦ lvAdj_symm h⟩
  loopless := ⟨lvAdj_irrefl⟩

/-- No edge in a level-`n` cell connects two vertices in the same boundary side (left-left or
right-right). -/
theorem lvAdj_not_same_bdy {M : ℕ} {op : ℕ → StepKind} :
    ∀ {n : ℕ} {w₁ w₂ : Fin (lvBdySize M op n)},
      ¬ lvAdj M op n (lvLeft w₁) (lvLeft w₂) ∧ ¬ lvAdj M op n (lvRight w₁) (lvRight w₂)
  | 0, _, _ =>
    ⟨fun h ↦ by rcases h with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h,
     fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ <;> simp at h⟩
  | n + 1, w₁, w₂ => by
    have ih := fun a b ↦ lvAdj_not_same_bdy (M := M) (op := op) (n := n) (w₁ := a) (w₂ := b)
    have hstep : ∀ (k : StepKind) (w₁ w₂ : Fin (stepNextBdy M (lvBdySize M op n) k)),
        (∀ (i : CopyIdx M k) (u' v' : LVVert M op n),
          lvAdj M op n u' v' →
          stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u' = lvLeft w₁ →
          stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i v' = lvLeft w₂ → False) ∧
        (∀ (i : CopyIdx M k) (u' v' : LVVert M op n),
          lvAdj M op n u' v' →
          stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u' = lvRight w₁ →
          stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i v' = lvRight w₂ → False) := by
      intro k w₁ w₂
      cases k with
      | series =>
        constructor
        · intro i u' v' hadj h1 h2
          cases i <;> rcases u' with a | a | x <;> rcases v' with b | b | y <;>
            simp [stepEmbedCopy] at h1 h2
          exact (ih a b).1 hadj
        · intro i u' v' hadj h1 h2
          cases i <;> rcases u' with a | a | x <;> rcases v' with b | b | y <;>
            simp [stepEmbedCopy] at h1 h2
          exact (ih a b).2 hadj
      | parallel =>
        constructor
        · intro ⟨t, j⟩ u' v' hadj h1 h2
          cases t <;> rcases u' with a | a | x <;> rcases v' with b | b | y <;>
            simp [stepEmbedCopy] at h1 h2
          exact (ih a b).1 hadj
        · intro ⟨t, j⟩ u' v' hadj h1 h2
          cases t <;> rcases u' with a | a | x <;> rcases v' with b | b | y <;>
            simp [stepEmbedCopy] at h1 h2
          exact (ih a b).2 hadj
      | branch =>
        constructor
        · intro i u' v' hadj h1 h2
          rcases i with t | j
          · cases t <;> rcases u' with a | a | x <;> rcases v' with b | b | y <;>
              simp [stepEmbedCopy] at h1 h2
            exact (ih a b).1 hadj
          · rcases u' with a | a | x <;> rcases v' with b | b | y <;>
              simp [stepEmbedCopy] at h1 h2
        · intro i u' v' hadj h1 h2
          rcases i with t | j
          · cases t <;> rcases u' with a | a | x <;> rcases v' with b | b | y <;>
              simp [stepEmbedCopy] at h1 h2
            exact (ih a b).2 hadj
          · rcases u' with a | a | x <;> rcases v' with b | b | y <;>
              simp [stepEmbedCopy] at h1 h2
    exact ⟨fun h ↦ by
        dsimp only [lvAdj] at h
        rcases h with ⟨i, u', v', hadj, h1, h2⟩
        exact (hstep (op n) w₁ w₂).1 i u' v' hadj h1.symm h2.symm,
      fun h ↦ by
        dsimp only [lvAdj] at h
        rcases h with ⟨i, u', v', hadj, h1, h2⟩
        exact (hstep (op n) w₁ w₂).2 i u' v' hadj h1.symm h2.symm⟩

private lemma stepEmbedCopy_not_both_mid {M b : ℕ} {I : Type} (k : StepKind) (i : CopyIdx M k)
    (w₁ w₂ m₁ m₂ : Fin b) :
    ¬ (stepEmbedCopy M b I k i (lvLeft w₁) = lvInt (stepMid k m₁) ∧
       stepEmbedCopy M b I k i (lvRight w₂) = lvInt (stepMid k m₂)) := by
  cases k with
  | series => cases i <;> simp [stepEmbedCopy, stepMid]
  | parallel =>
    rcases i with ⟨t, j⟩
    cases t <;> simp [stepEmbedCopy, stepMid]
  | branch =>
    rcases i with t | j
    · cases t <;> simp [stepEmbedCopy, stepMid]
    · simp [stepEmbedCopy, stepMid]

/-- Edge-disjointness of subcell copies: if an edge `(u, v)` in level `n + 1` arises from both
`(i₁, u₁, v₁)` and `(i₂, u₂, v₂)`, then `i₁ = i₂`, `u₁ = u₂`, and `v₁ = v₂`. -/
theorem lvAdj_unique_copy {M : ℕ} {op : ℕ → StepKind} {n : ℕ}
    {i₁ i₂ : CopyIdx M (op n)} {u₁ v₁ u₂ v₂ : LVVert M op n}
    (h1 : lvAdj M op n u₁ v₁)
    (hu : lvEmbedCopy M op n i₁ u₁ = lvEmbedCopy M op n i₂ u₂)
    (hv : lvEmbedCopy M op n i₁ v₁ = lvEmbedCopy M op n i₂ v₂) :
    i₁ = i₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    obtain ⟨⟨w₁, hw₁⟩, _, ⟨m₁, hm₁⟩⟩ := lvEmbedCopy_eq_of_ne hne hu
    obtain ⟨⟨w₂, hw₂⟩, _, ⟨m₂, hm₂⟩⟩ := lvEmbedCopy_eq_of_ne hne hv
    have hsame : (∃ a b, u₁ = lvLeft a ∧ v₁ = lvLeft b) ∨
        (∃ a b, u₁ = lvRight a ∧ v₁ = lvRight b) := by
      rcases hw₁ with rfl | rfl <;> rcases hw₂ with rfl | rfl
      · exact Or.inl ⟨w₁, w₂, rfl, rfl⟩
      · exact absurd ⟨hm₁, hm₂⟩ (stepEmbedCopy_not_both_mid (op n) i₁ w₁ w₂ m₁ m₂)
      · exact absurd ⟨hm₂, hm₁⟩ (stepEmbedCopy_not_both_mid (op n) i₁ w₂ w₁ m₂ m₁)
      · exact Or.inr ⟨w₁, w₂, rfl, rfl⟩
    rcases hsame with ⟨a, b, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩
    · exact (lvAdj_not_same_bdy (M := M) (op := op) (n := n) (w₁ := a) (w₂ := b)).1 h1
    · exact (lvAdj_not_same_bdy (M := M) (op := op) (n := n) (w₁ := a) (w₂ := b)).2 h1
  subst hi
  exact ⟨rfl, lvEmbedCopy_injective M op n i₁ hu, lvEmbedCopy_injective M op n i₁ hv⟩

/-- Exact edge-sum splitting across subcell copies at level `n + 1`. -/
theorem lvSum_succ (M : ℕ) (op : ℕ → StepKind) (n : ℕ)
    (F : LVVert M op (n + 1) → LVVert M op (n + 1) → ℝ) :
    ∑ u : LVVert M op (n + 1), ∑ v : LVVert M op (n + 1),
        (if lvAdj M op (n + 1) u v then F u v else 0) =
      ∑ i : CopyIdx M (op n), ∑ u' : LVVert M op n, ∑ v' : LVVert M op n,
        (if lvAdj M op n u' v' then
          F (lvEmbedCopy M op n i u') (lvEmbedCopy M op n i v') else 0) := by
  let S₁ : Finset (LVVert M op (n + 1) × LVVert M op (n + 1)) :=
    Finset.univ.filter (fun p ↦ lvAdj M op (n + 1) p.1 p.2)
  let S₂ : Finset (CopyIdx M (op n) × LVVert M op n × LVVert M op n) :=
    Finset.univ.filter (fun q ↦ lvAdj M op n q.2.1 q.2.2)
  have hlhs : ∑ u : LVVert M op (n + 1), ∑ v : LVVert M op (n + 1),
        (if lvAdj M op (n + 1) u v then F u v else 0) =
      ∑ p ∈ S₁, F p.1 p.2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
  have hrhs : ∑ i : CopyIdx M (op n), ∑ u' : LVVert M op n, ∑ v' : LVVert M op n,
        (if lvAdj M op n u' v' then
          F (lvEmbedCopy M op n i u') (lvEmbedCopy M op n i v') else 0) =
      ∑ q ∈ S₂, F (lvEmbedCopy M op n q.1 q.2.1) (lvEmbedCopy M op n q.1 q.2.2) := by
    simp only [← Fintype.sum_prod_type']
    exact (Finset.sum_filter _ _).symm
  rw [hlhs, hrhs]
  symm
  refine Finset.sum_nbij (fun q ↦ (lvEmbedCopy M op n q.1 q.2.1, lvEmbedCopy M op n q.1 q.2.2))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨Finset.mem_univ _, ⟨q.1, q.2.1, q.2.2, hq.2, rfl, rfl⟩⟩
  · intro q₁ hq₁ q₂ _ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hq₁
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    obtain ⟨hi, hu, hv⟩ := lvAdj_unique_copy hq₁.2 h1 h2
    exact Prod.ext hi (Prod.ext hu hv)
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_filter] at hp
    rcases hp.2 with ⟨i, u', v', hadj, h1, h2⟩
    refine ⟨(i, u', v'), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hadj⟩
    · exact Prod.ext h1.symm h2.symm

/-- Graph degree of a vertex `u` in the level-`n` cell (as a real number). -/
@[expose] noncomputable def lvDeg (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (u : LVVert M op n) : ℝ :=
  ∑ v : LVVert M op n, if lvAdj M op n u v then (1 : ℝ) else 0

/-- Definitional expansion of `lvDeg` as a sum over adjacent vertices. -/
theorem lvDeg_def (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (u : LVVert M op n) :
    lvDeg M op n u = ∑ v : LVVert M op n, if lvAdj M op n u v then (1 : ℝ) else 0 := rfl

/-- Vertex-wise degree decomposition across subcell copies: the degree of `u` at level `n + 1` is
the sum of degrees of all preimages of `u` across copies `i`. -/
theorem lvDeg_succ (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (u : LVVert M op (n + 1)) :
    lvDeg M op (n + 1) u =
      ∑ i : CopyIdx M (op n), ∑ u' : LVVert M op n,
        if lvEmbedCopy M op n i u' = u then lvDeg M op n u' else 0 := by
  have h1 : lvDeg M op (n + 1) u =
      ∑ x : LVVert M op (n + 1), ∑ y : LVVert M op (n + 1),
        if lvAdj M op (n + 1) x y then (if x = u then (1 : ℝ) else 0) else 0 := by
    rw [lvDeg]
    symm
    calc ∑ x : LVVert M op (n + 1), ∑ y : LVVert M op (n + 1),
            (if lvAdj M op (n + 1) x y then (if x = u then (1 : ℝ) else 0) else 0)
        = ∑ x : LVVert M op (n + 1), if x = u then
            ∑ y : LVVert M op (n + 1), (if lvAdj M op (n + 1) x y then (1 : ℝ) else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : x = u <;> simp [hx]
      _ = ∑ y : LVVert M op (n + 1), if lvAdj M op (n + 1) u y then (1 : ℝ) else 0 := by
          simp
  rw [h1, lvSum_succ]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
  by_cases h : lvEmbedCopy M op n i u' = u <;> simp [h, lvDeg]

/-- Degree-weighted vertex sum splits cleanly across subcell copies. -/
theorem lvDeg_sum_succ (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (G : LVVert M op (n + 1) → ℝ) :
    ∑ u : LVVert M op (n + 1), G u * lvDeg M op (n + 1) u =
      ∑ i : CopyIdx M (op n), ∑ u' : LVVert M op n,
        G (lvEmbedCopy M op n i u') * lvDeg M op n u' := by
  have hlhs : ∑ u : LVVert M op (n + 1), G u * lvDeg M op (n + 1) u =
      ∑ u : LVVert M op (n + 1), ∑ v : LVVert M op (n + 1),
        (if lvAdj M op (n + 1) u v then G u else 0) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [lvDeg, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [hlhs, lvSum_succ]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u' _ ↦ ?_
  simp only [lvDeg, Finset.mul_sum, mul_ite, mul_one, mul_zero]

private lemma lvDeg_zero_left (M : ℕ) (op : ℕ → StepKind) :
    lvDeg M op 0 (lvLeft ⟨0, zero_lt_one⟩) = 1 := by
  rw [lvDeg, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ w : Fin 1,
      (if lvAdj M op 0 (lvLeft ⟨0, zero_lt_one⟩) (lvLeft w) then (1 : ℝ) else 0) = 0 := by
    simp [lvAdj]
  have h2 : ∑ w : Fin 1,
      (if lvAdj M op 0 (lvLeft ⟨0, zero_lt_one⟩) (lvRight w) then (1 : ℝ) else 0) = 1 := by
    rw [Fin.sum_univ_one]; exact ite_eq_left (Or.inl ⟨rfl, rfl⟩)
  have h3 : ∑ x : Empty,
      (if lvAdj M op 0 (lvLeft ⟨0, zero_lt_one⟩) (lvInt x) then (1 : ℝ) else 0) = 0 := by simp
  change (∑ w : Fin 1, _) + ((∑ w : Fin 1, _) + ∑ x : Empty, _) = 1
  rw [h1, h2, h3]; norm_num

private lemma lvDeg_zero_right (M : ℕ) (op : ℕ → StepKind) :
    lvDeg M op 0 (lvRight ⟨0, zero_lt_one⟩) = 1 := by
  rw [lvDeg, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∑ w : Fin 1,
      (if lvAdj M op 0 (lvRight ⟨0, zero_lt_one⟩) (lvLeft w) then (1 : ℝ) else 0) = 1 := by
    rw [Fin.sum_univ_one]; exact ite_eq_left (Or.inr ⟨rfl, rfl⟩)
  have h2 : ∑ w : Fin 1,
      (if lvAdj M op 0 (lvRight ⟨0, zero_lt_one⟩) (lvRight w) then (1 : ℝ) else 0) = 0 := by
    simp [lvAdj]
  have h3 : ∑ x : Empty,
      (if lvAdj M op 0 (lvRight ⟨0, zero_lt_one⟩) (lvInt x) then (1 : ℝ) else 0) = 0 := by simp
  change (∑ w : Fin 1, _) + ((∑ w : Fin 1, _) + ∑ x : Empty, _) = 1
  rw [h1, h2, h3]; norm_num

/-- Handshaking lemma on the level-`n` cell: `∑ u, lvDeg M op n u = 2 * lvEdgeCount M op n`. -/
theorem lvDeg_sum_eq_two_mul_edgeCount {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) :
    ∑ u : LVVert M op n, lvDeg M op n u = 2 * (lvEdgeCount M op n : ℝ) := by
  induction n with
  | zero =>
    simp only [lvEdgeCount, Nat.cast_one, mul_one]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hE : ∑ x : Empty, lvDeg M op 0 (lvInt x) = 0 := by simp
    have hL : ∑ w : Fin 1, lvDeg M op 0 (lvLeft w) = 1 := by
      rw [Fin.sum_univ_one]; exact lvDeg_zero_left M op
    have hR : ∑ w : Fin 1, lvDeg M op 0 (lvRight w) = 1 := by
      rw [Fin.sum_univ_one]; exact lvDeg_zero_right M op
    change (∑ w : Fin 1, _) + ((∑ w : Fin 1, _) + ∑ x : Empty, _) = 2
    rw [hE, hL, hR]; norm_num
  | succ n ih =>
    have h := lvDeg_sum_succ M op n (fun _ ↦ 1)
    simp only [one_mul] at h
    rw [h, Finset.sum_const, Finset.card_univ, card_copyIdx hM, nsmul_eq_mul, ih,
      lvEdgeCount, Nat.cast_mul]
    ring

/-- Every outer boundary vertex (left or right) has degree exactly `1`. -/
theorem lvDeg_bdy_eq_one (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    (∀ w : Fin (lvBdySize M op n), lvDeg M op n (lvLeft w) = 1) ∧
    (∀ w : Fin (lvBdySize M op n), lvDeg M op n (lvRight w) = 1) := by
  induction n with
  | zero =>
    exact ⟨fun w ↦ by fin_cases w; exact lvDeg_zero_left M op,
      fun w ↦ by fin_cases w; exact lvDeg_zero_right M op⟩
  | succ n ih =>
    rcases ih with ⟨ihL, ihR⟩
    have hstep : ∀ (k : StepKind),
        (∀ w : Fin (stepNextBdy M (lvBdySize M op n) k),
          ∑ i : CopyIdx M k, ∑ u' : LVVert M op n,
            (if stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u' = lvLeft w then
              lvDeg M op n u' else 0) = 1) ∧
        (∀ w : Fin (stepNextBdy M (lvBdySize M op n) k),
          ∑ i : CopyIdx M k, ∑ u' : LVVert M op n,
            (if stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u' = lvRight w then
              lvDeg M op n u' else 0) = 1) := by
      intro k
      cases k with
      | series =>
        constructor <;> intro w <;>
          rw [sum_copyIdx_series] <;>
          simp [stepEmbedCopy, Fintype.sum_sum_type, ihL, ihR]
      | parallel =>
        constructor <;> intro w <;>
          (rcases hp : finProdFinEquiv.symm w with ⟨j₀, w₀⟩
           have hw : w = finProdFinEquiv (j₀, w₀) := by rw [← hp, finProdFinEquiv.apply_symm_apply]
           rw [hw, sum_copyIdx_parallel]
           simp [stepEmbedCopy, Fintype.sum_sum_type, ite_and, ihL, ihR])
      | branch =>
        constructor <;> intro w <;>
          rw [sum_copyIdx_branch] <;>
          simp [stepEmbedCopy, Fintype.sum_sum_type, ihL, ihR]
    exact ⟨fun w ↦ by rw [lvDeg_succ]; exact (hstep (op n)).1 w,
      fun w ↦ by rw [lvDeg_succ]; exact (hstep (op n)).2 w⟩

/-- Uniform degree bounds `1 ≤ lvDeg M op n u ≤ 2 * M` for every vertex `u` in every level `n`. -/
theorem lvDeg_bounds {M : ℕ} (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) (u : LVVert M op n) :
    1 ≤ lvDeg M op n u ∧ lvDeg M op n u ≤ 2 * (M : ℝ) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  induction n with
  | zero =>
    rcases u with w | w | x
    · rw [(lvDeg_bdy_eq_one M op 0).1 w]; exact ⟨le_rfl, by linarith⟩
    · rw [(lvDeg_bdy_eq_one M op 0).2 w]; exact ⟨le_rfl, by linarith⟩
    · exact x.elim
  | succ n ih =>
    have hbdy := lvDeg_bdy_eq_one M op n
    have hstep : ∀ (k : StepKind)
        (u : StepVert (stepNextBdy M (lvBdySize M op n) k)
          (StepIntV M (lvBdySize M op n) (LVIntV M op n) k)),
        let d := ∑ i : CopyIdx M k, ∑ u' : LVVert M op n,
          if stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u' = u then
            lvDeg M op n u' else 0
        1 ≤ d ∧ d ≤ 2 * (M : ℝ) := by
      intro k u
      set d := ∑ i : CopyIdx M k, ∑ u' : LVVert M op n,
        if stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u' = u then
          lvDeg M op n u' else 0
      cases k with
      | series =>
        rcases u with w | w | (w | ⟨t, x⟩)
        · have hd : d = 1 := by
            dsimp only [d]; rw [sum_copyIdx_series]
            simp [stepEmbedCopy, Fintype.sum_sum_type, hbdy.1]
          rw [hd]; exact ⟨le_rfl, by linarith⟩
        · have hd : d = 1 := by
            dsimp only [d]; rw [sum_copyIdx_series]
            simp [stepEmbedCopy, Fintype.sum_sum_type, hbdy.2]
          rw [hd]; exact ⟨le_rfl, by linarith⟩
        · have hd : d = 2 := by
            dsimp only [d]; rw [sum_copyIdx_series]
            simp [stepEmbedCopy, Fintype.sum_sum_type, hbdy.1, hbdy.2]; norm_num
          rw [hd]; exact ⟨by norm_num, by linarith⟩
        · have hd : d = lvDeg M op n (lvInt x) := by
            dsimp only [d]; rw [sum_copyIdx_series]
            cases t <;> simp [stepEmbedCopy, Fintype.sum_sum_type]
          rw [hd]; exact ih (lvInt x)
      | parallel =>
        rcases u with w | w | (w | ⟨⟨t, j⟩, x⟩)
        · rcases hp : finProdFinEquiv.symm w with ⟨j₀, w₀⟩
          have hw : w = finProdFinEquiv (j₀, w₀) := by rw [← hp, finProdFinEquiv.apply_symm_apply]
          have hd : d = 1 := by
            dsimp only [d]; rw [hw, sum_copyIdx_parallel]
            simp [stepEmbedCopy, Fintype.sum_sum_type, ite_and, hbdy.1]
          rw [hd]; exact ⟨le_rfl, by linarith⟩
        · rcases hp : finProdFinEquiv.symm w with ⟨j₀, w₀⟩
          have hw : w = finProdFinEquiv (j₀, w₀) := by rw [← hp, finProdFinEquiv.apply_symm_apply]
          have hd : d = 1 := by
            dsimp only [d]; rw [hw, sum_copyIdx_parallel]
            simp [stepEmbedCopy, Fintype.sum_sum_type, ite_and, hbdy.2]
          rw [hd]; exact ⟨le_rfl, by linarith⟩
        · have hd : d = 2 * (M : ℝ) := by
            dsimp only [d]; rw [sum_copyIdx_parallel]
            simp [stepEmbedCopy, Fintype.sum_sum_type, hbdy.1, hbdy.2]; ring
          rw [hd]; exact ⟨by linarith, le_rfl⟩
        · have hd : d = lvDeg M op n (lvInt x) := by
            dsimp only [d]; rw [sum_copyIdx_parallel]
            cases t <;> simp [stepEmbedCopy, Fintype.sum_sum_type, ite_and]
          rw [hd]; exact ih (lvInt x)
      | branch =>
        rcases u with w | w | (w | ⟨i, x⟩ | ⟨j, w⟩)
        · have hd : d = 1 := by
            dsimp only [d]; rw [sum_copyIdx_branch]
            simp [stepEmbedCopy, Fintype.sum_sum_type, hbdy.1]
          rw [hd]; exact ⟨le_rfl, by linarith⟩
        · have hd : d = 1 := by
            dsimp only [d]; rw [sum_copyIdx_branch]
            simp [stepEmbedCopy, Fintype.sum_sum_type, hbdy.2]
          rw [hd]; exact ⟨le_rfl, by linarith⟩
        · have hd : d = 2 * (M : ℝ) := by
            have h1 : d = (1 : ℝ) + 1 + ((2 * M - 2 : ℕ) : ℝ) := by
              dsimp only [d]; rw [sum_copyIdx_branch]
              simp [stepEmbedCopy, Fintype.sum_sum_type, hbdy.1, hbdy.2]
            rw [h1, Nat.cast_sub (by omega)]; push_cast; ring
          rw [hd]; exact ⟨by linarith, le_rfl⟩
        · have hd : d = lvDeg M op n (lvInt x) := by
            dsimp only [d]; rw [sum_copyIdx_branch]
            rcases i with t | j
            · cases t <;> simp [stepEmbedCopy, Fintype.sum_sum_type]
            · simp [stepEmbedCopy, Fintype.sum_sum_type, ite_and]
          rw [hd]; exact ih (lvInt x)
        · have hd : d = 1 := by
            dsimp only [d]; rw [sum_copyIdx_branch]
            simp [stepEmbedCopy, Fintype.sum_sum_type, ite_and, hbdy.2]
          rw [hd]; exact ⟨le_rfl, by linarith⟩
    rw [lvDeg_succ]
    exact hstep (op n) u

end FiniteCells

/-! ### Section 3: Boundary-Swapping Involution, Folding Retraction, and Metric Bounds -/

section MetricAndHarmonic

/-- One-step interior boundary-swapping involution lifted from `flInt`. -/
@[expose] def stepFlipInt {M b : ℕ} {I : Type} (flInt : I → I) :
    (k : StepKind) → StepIntV M b I k → StepIntV M b I k
  | .series, Sum.inl w => Sum.inl w
  | .series, Sum.inr (t, x) => Sum.inr (!t, flInt x)
  | .parallel, Sum.inl w => Sum.inl w
  | .parallel, Sum.inr ((t, j), x) => Sum.inr ((!t, j), flInt x)
  | .branch, Sum.inl w => Sum.inl w
  | .branch, Sum.inr (Sum.inl (Sum.inl t, x)) => Sum.inr (Sum.inl (Sum.inl (!t), flInt x))
  | .branch, Sum.inr (Sum.inl (Sum.inr j, x)) => Sum.inr (Sum.inl (Sum.inr j, x))
  | .branch, Sum.inr (Sum.inr (j, w)) => Sum.inr (Sum.inr (j, w))

/-- One-step boundary-swapping involution lifted from an interior involution `flInt`. -/
@[expose] def stepFlip {M b : ℕ} {I : Type} (flInt : I → I) (k : StepKind) :
    StepVert (stepNextBdy M b k) (StepIntV M b I k) →
    StepVert (stepNextBdy M b k) (StepIntV M b I k)
  | Sum.inl w => lvRight w
  | Sum.inr (Sum.inl w) => lvLeft w
  | Sum.inr (Sum.inr x) => lvInt (stepFlipInt flInt k x)

/-- Interior part of the level-`n` boundary-swapping involution. -/
@[expose] def lvFlipInt (M : ℕ) (op : ℕ → StepKind) : (n : ℕ) → LVIntV M op n → LVIntV M op n
  | 0, x => x.elim
  | n + 1, x => stepFlipInt (lvFlipInt M op n) (op n) x

/-- Boundary-swapping graph automorphism `lvFlip M op n` on `LVVert M op n`. -/
@[expose] def lvFlip (M : ℕ) (op : ℕ → StepKind) (n : ℕ) : LVVert M op n → LVVert M op n
  | Sum.inl w => lvRight w
  | Sum.inr (Sum.inl w) => lvLeft w
  | Sum.inr (Sum.inr x) => lvInt (lvFlipInt M op n x)

lemma lvFlip_succ_eq_stepFlip (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (u : LVVert M op (n + 1)) :
    lvFlip M op (n + 1) u = stepFlip (lvFlipInt M op n) (op n) u := by
  rcases u with w | w | x <;> rfl

/-- `lvFlip` swaps left and right boundary vertices. -/
theorem lvFlip_left_right (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (w : Fin (lvBdySize M op n)) :
    lvFlip M op n (lvLeft w) = lvRight w ∧ lvFlip M op n (lvRight w) = lvLeft w :=
  ⟨rfl, rfl⟩

/-- `lvFlip` preserves adjacency in `lvGraph M op n`. -/
theorem lvFlip_adj {M : ℕ} {op : ℕ → StepKind} :
    ∀ {n : ℕ} {u v : LVVert M op n},
      lvAdj M op n u v → lvAdj M op n (lvFlip M op n u) (lvFlip M op n v)
  | 0, u, v, hadj => by
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  | n + 1, u, v, hadj => by
    dsimp only [lvAdj] at hadj
    rcases hadj with ⟨i, u', v', hadj, rfl, rfl⟩
    have ih := lvFlip_adj (M := M) (op := op) (n := n) hadj
    rw [lvFlip_succ_eq_stepFlip, lvFlip_succ_eq_stepFlip]
    have hstep : ∀ (k : StepKind) (i : CopyIdx M k),
        let emb := stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k
        let fl := stepFlip (lvFlipInt M op n) k
        ∃ i' : CopyIdx M k,
          (fl (emb i u') = emb i' (lvFlip M op n u') ∧
           fl (emb i v') = emb i' (lvFlip M op n v')) ∨
          (fl (emb i u') = emb i' u' ∧ fl (emb i v') = emb i' v') := by
      intro k i
      cases k with
      | series =>
        refine ⟨!i, Or.inl ⟨?_, ?_⟩⟩
        · cases i <;> rcases u' with w | w | x <;> rfl
        · cases i <;> rcases v' with w | w | x <;> rfl
      | parallel =>
        rcases i with ⟨t, j⟩
        refine ⟨(!t, j), Or.inl ⟨?_, ?_⟩⟩
        · cases t <;> rcases u' with w | w | x <;> rfl
        · cases t <;> rcases v' with w | w | x <;> rfl
      | branch =>
        rcases i with t | j
        · refine ⟨Sum.inl (!t), Or.inl ⟨?_, ?_⟩⟩
          · cases t <;> rcases u' with w | w | x <;> rfl
          · cases t <;> rcases v' with w | w | x <;> rfl
        · refine ⟨Sum.inr j, Or.inr ⟨?_, ?_⟩⟩
          · rcases u' with w | w | x <;> rfl
          · rcases v' with w | w | x <;> rfl
    obtain ⟨i', hfl | hid⟩ := hstep (op n) i
    · exact ⟨i', lvFlip M op n u', lvFlip M op n v', ih, hfl.1, hfl.2⟩
    · exact ⟨i', u', v', hadj, hid.1, hid.2⟩

/-- One-step folding retraction onto `StepVert b I` using `flInt : I → I`. -/
@[expose] def stepFold {M b : ℕ} {I : Type} (flInt : I → I) :
    (k : StepKind) → StepVert (stepNextBdy M b k) (StepIntV M b I k) → StepVert b I
  | .series, Sum.inl w => lvLeft w
  | .series, Sum.inr (Sum.inl w) => lvLeft w
  | .series, Sum.inr (Sum.inr (Sum.inl w)) => lvRight w
  | .series, Sum.inr (Sum.inr (Sum.inr (false, x))) => lvInt x
  | .series, Sum.inr (Sum.inr (Sum.inr (true, x))) => lvInt (flInt x)
  | .parallel, Sum.inl w => lvLeft (finProdFinEquiv.symm w).2
  | .parallel, Sum.inr (Sum.inl w) => lvLeft (finProdFinEquiv.symm w).2
  | .parallel, Sum.inr (Sum.inr (Sum.inl w)) => lvRight w
  | .parallel, Sum.inr (Sum.inr (Sum.inr ((false, _), x))) => lvInt x
  | .parallel, Sum.inr (Sum.inr (Sum.inr ((true, _), x))) => lvInt (flInt x)
  | .branch, Sum.inl w => lvLeft w
  | .branch, Sum.inr (Sum.inl w) => lvLeft w
  | .branch, Sum.inr (Sum.inr (Sum.inl w)) => lvRight w
  | .branch, Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl false, x)))) => lvInt x
  | .branch, Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl true, x)))) => lvInt (flInt x)
  | .branch, Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr _, x)))) => lvInt (flInt x)
  | .branch, Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, w)))) => lvLeft w

/-- Folding retraction `LVVert M op (n + 1) → LVVert M op n` onto the canonical left-zero copy. -/
@[expose] def lvFold (M : ℕ) (op : ℕ → StepKind) (n : ℕ) :
    LVVert M op (n + 1) → LVVert M op n :=
  stepFold (lvFlipInt M op n) (op n)

/-- `lvFold` is a left inverse to the canonical embedding `lvEmb`. -/
theorem lvFold_lvEmb (M : ℕ) (hM : 1 ≤ M) (op : ℕ → StepKind) (n : ℕ) (u : LVVert M op n) :
    lvFold M op n (lvEmb M hM op n u) = u := by
  have hstep : ∀ (k : StepKind),
      stepFold (lvFlipInt M op n) k
        (stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k (leftZeroCopy M hM k) u) = u := by
    intro k
    cases k with
    | series => rcases u with w | w | x <;> rfl
    | parallel => rcases u with w | w | x <;> simp [stepFold, stepEmbedCopy, leftZeroCopy]
    | branch => rcases u with w | w | x <;> rfl
  exact hstep (op n)

/-- `lvFold` preserves adjacency (hence is a graph homomorphism and 1-Lipschitz). -/
theorem lvFold_adj {M : ℕ} {op : ℕ → StepKind} {n : ℕ} {u v : LVVert M op (n + 1)}
    (hadj : lvAdj M op (n + 1) u v) :
    lvAdj M op n (lvFold M op n u) (lvFold M op n v) := by
  dsimp only [lvAdj] at hadj
  rcases hadj with ⟨i, u', v', h', rfl, rfl⟩
  have hstep : ∀ (k : StepKind) (i : CopyIdx M k),
      let emb := stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k
      let fd := stepFold (lvFlipInt M op n) k
      (fd (emb i u') = u' ∧ fd (emb i v') = v') ∨
      (fd (emb i u') = lvFlip M op n u' ∧ fd (emb i v') = lvFlip M op n v') := by
    intro k i
    cases k with
    | series =>
      cases i
      · exact Or.inl ⟨by rcases u' with w | w | x <;> rfl, by rcases v' with w | w | x <;> rfl⟩
      · exact Or.inr ⟨by rcases u' with w | w | x <;> rfl, by rcases v' with w | w | x <;> rfl⟩
    | parallel =>
      rcases i with ⟨t, j⟩
      cases t
      · exact Or.inl ⟨by rcases u' with w | w | x <;> simp [stepFold, stepEmbedCopy],
          by rcases v' with w | w | x <;> simp [stepFold, stepEmbedCopy]⟩
      · exact Or.inr ⟨by rcases u' with w | w | x <;> simp [stepFold, stepEmbedCopy, lvFlip],
          by rcases v' with w | w | x <;> simp [stepFold, stepEmbedCopy, lvFlip]⟩
    | branch =>
      rcases i with t | j
      · cases t
        · exact Or.inl ⟨by rcases u' with w | w | x <;> rfl, by rcases v' with w | w | x <;> rfl⟩
        · exact Or.inr ⟨by rcases u' with w | w | x <;> rfl, by rcases v' with w | w | x <;> rfl⟩
      · exact Or.inr ⟨by rcases u' with w | w | x <;> rfl, by rcases v' with w | w | x <;> rfl⟩
  rcases hstep (op n) i with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · dsimp only [lvFold, lvEmbedCopy]; rw [hu, hv]; exact h'
  · dsimp only [lvFold, lvEmbedCopy]; rw [hu, hv]; exact lvFlip_adj h'

/-- One-step harmonic potential lifted from a level-`n` harmonic potential `hInt : I → ℝ`. -/
@[expose] noncomputable def stepHarm {M b : ℕ} {I : Type} (hInt : I → ℝ) :
    (k : StepKind) → StepVert (stepNextBdy M b k) (StepIntV M b I k) → ℝ
  | .series, Sum.inl _ => 0
  | .series, Sum.inr (Sum.inl _) => 1
  | .series, Sum.inr (Sum.inr (Sum.inl _)) => 1 / 2
  | .series, Sum.inr (Sum.inr (Sum.inr (false, x))) => hInt x / 2
  | .series, Sum.inr (Sum.inr (Sum.inr (true, x))) => (1 + hInt x) / 2
  | .parallel, Sum.inl _ => 0
  | .parallel, Sum.inr (Sum.inl _) => 1
  | .parallel, Sum.inr (Sum.inr (Sum.inl _)) => 1 / 2
  | .parallel, Sum.inr (Sum.inr (Sum.inr ((false, _), x))) => hInt x / 2
  | .parallel, Sum.inr (Sum.inr (Sum.inr ((true, _), x))) => (1 + hInt x) / 2
  | .branch, Sum.inl _ => 0
  | .branch, Sum.inr (Sum.inl _) => 1
  | .branch, Sum.inr (Sum.inr (Sum.inl _)) => 1 / 2
  | .branch, Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl false, x)))) => hInt x / 2
  | .branch, Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl true, x)))) => (1 + hInt x) / 2
  | .branch, Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr _, _)))) => 1 / 2
  | .branch, Sum.inr (Sum.inr (Sum.inr (Sum.inr (_, _)))) => 1 / 2

/-- Harmonic potential on the level-`n` cell, equal to `0` on the left boundary, `1` on the right
boundary, and constant `1 / 2` on hanging branches. -/
@[expose] noncomputable def lvHarm (M : ℕ) (op : ℕ → StepKind) : (n : ℕ) → LVVert M op n → ℝ
  | 0, Sum.inl _ => 0
  | 0, Sum.inr (Sum.inl _) => 1
  | 0, Sum.inr (Sum.inr x) => x.elim
  | n + 1, u => stepHarm (fun x ↦ lvHarm M op n (lvInt x)) (op n) u

/-- Boundary values of `lvHarm`: `0` on `lvLeft` and `1` on `lvRight`. -/
theorem lvHarm_bdy (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (w : Fin (lvBdySize M op n)) :
    lvHarm M op n (lvLeft w) = 0 ∧ lvHarm M op n (lvRight w) = 1 := by
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n =>
    have hstep : ∀ (k : StepKind) (w : Fin (stepNextBdy M (lvBdySize M op n) k)),
        stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k (lvLeft w) = 0 ∧
        stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k (lvRight w) = 1 := by
      intro k w; cases k <;> exact ⟨rfl, rfl⟩
    exact hstep (op n) w

/-- Left boundary value `lvHarm M op n (lvLeft w) = 0`. -/
@[simp] theorem lvHarm_left (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (w : Fin (lvBdySize M op n)) :
    lvHarm M op n (lvLeft w) = 0 := (lvHarm_bdy M op n w).1

/-- Right boundary value `lvHarm M op n (lvRight w) = 1`. -/
@[simp] theorem lvHarm_right (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (w : Fin (lvBdySize M op n)) :
    lvHarm M op n (lvRight w) = 1 := (lvHarm_bdy M op n w).2

/-- Recursive transformation of `lvHarm` along every one-step subcell copy embedding. -/
theorem lvHarm_stepEmbedCopy (M : ℕ) (op : ℕ → StepKind) (n : ℕ)
    (k : StepKind) (i : CopyIdx M k) (z : LVVert M op n) :
    stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k
      (stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i z) =
    match k, i with
    | .series, false => lvHarm M op n z / 2
    | .series, true => (1 + lvHarm M op n z) / 2
    | .parallel, (false, _) => lvHarm M op n z / 2
    | .parallel, (true, _) => (1 + lvHarm M op n z) / 2
    | .branch, Sum.inl false => lvHarm M op n z / 2
    | .branch, Sum.inl true => (1 + lvHarm M op n z) / 2
    | .branch, Sum.inr _ => 1 / 2 := by
  have hb := lvHarm_bdy M op n
  cases k with
  | series =>
    cases i <;> rcases z with w | w | x <;>
      simp [stepHarm, stepEmbedCopy, (hb _).1, (hb _).2]
  | parallel =>
    rcases i with ⟨t, j⟩
    cases t <;> rcases z with w | w | x <;>
      simp [stepHarm, stepEmbedCopy, (hb _).1, (hb _).2]
  | branch =>
    rcases i with t | j
    · cases t <;> rcases z with w | w | x <;>
        simp [stepHarm, stepEmbedCopy, (hb _).1, (hb _).2]
    · rcases z with w | w | x <;> simp [stepHarm, stepEmbedCopy]

/-- Range bounds `0 ≤ lvHarm M op n u ≤ 1` for every vertex `u`. -/
theorem lvHarm_bounds (M : ℕ) (op : ℕ → StepKind) (n : ℕ) (u : LVVert M op n) :
    0 ≤ lvHarm M op n u ∧ lvHarm M op n u ≤ 1 := by
  induction n with
  | zero =>
    rcases u with _ | _ | x
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact x.elim
  | succ n ih =>
    have hstep : ∀ (k : StepKind)
        (u : StepVert (stepNextBdy M (lvBdySize M op n) k)
          (StepIntV M (lvBdySize M op n) (LVIntV M op n) k)),
        0 ≤ stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k u ∧
        stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k u ≤ 1 := by
      intro k u
      cases k with
      | series =>
        rcases u with _ | _ | (_ | ⟨t, x⟩)
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
        · norm_num [stepHarm]
        · have hx := ih (lvInt x)
          cases t <;> dsimp only [stepHarm] <;> constructor <;> linarith
      | parallel =>
        rcases u with _ | _ | (_ | ⟨⟨t, _⟩, x⟩)
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
        · norm_num [stepHarm]
        · have hx := ih (lvInt x)
          cases t <;> dsimp only [stepHarm] <;> constructor <;> linarith
      | branch =>
        rcases u with _ | _ | (_ | ⟨i, x⟩ | _)
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨zero_le_one, le_rfl⟩
        · norm_num [stepHarm]
        · rcases i with t | _
          · have hx := ih (lvInt x)
            cases t <;> dsimp only [stepHarm] <;> constructor <;> linarith
          · norm_num [stepHarm]
        · norm_num [stepHarm]
    exact hstep (op n) u

/-- `lvHarm M op n` is `1 / 2 ^ n`-Lipschitz on every edge of `lvGraph M op n`. -/
theorem lvHarm_lip {M : ℕ} {op : ℕ → StepKind} :
    ∀ {n : ℕ} {u v : LVVert M op n},
      lvAdj M op n u v → |lvHarm M op n u - lvHarm M op n v| ≤ 1 / (2 : ℝ) ^ n
  | 0, u, v, hadj => by
    rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [lvHarm]
  | n + 1, u, v, hadj => by
    dsimp only [lvAdj] at hadj
    rcases hadj with ⟨i, u', v', hadj, rfl, rfl⟩
    have ih := lvHarm_lip (M := M) (op := op) (n := n) hadj
    have hstep : ∀ (k : StepKind) (i : CopyIdx M k),
        |stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k
            (stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i u') -
          stepHarm (fun x ↦ lvHarm M op n (lvInt x)) k
            (stepEmbedCopy M (lvBdySize M op n) (LVIntV M op n) k i v')| ≤
          |lvHarm M op n u' - lvHarm M op n v'| / 2 := by
      intro k i
      rw [lvHarm_stepEmbedCopy M op n k i u', lvHarm_stepEmbedCopy M op n k i v']
      cases k with
      | series =>
        cases i
        · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        · rw [show (1 + lvHarm M op n u') / 2 - (1 + lvHarm M op n v') / 2 =
              (lvHarm M op n u' - lvHarm M op n v') / 2 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      | parallel =>
        rcases i with ⟨t, j⟩
        cases t
        · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        · rw [show (1 + lvHarm M op n u') / 2 - (1 + lvHarm M op n v') / 2 =
              (lvHarm M op n u' - lvHarm M op n v') / 2 by ring,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      | branch =>
        rcases i with t | j
        · cases t
          · rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          · rw [show (1 + lvHarm M op n u') / 2 - (1 + lvHarm M op n v') / 2 =
                (lvHarm M op n u' - lvHarm M op n v') / 2 by ring,
              abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        · simp only [sub_self, abs_zero]
          exact div_nonneg (abs_nonneg _) (by norm_num)
    calc |lvHarm M op (n + 1) (lvEmbedCopy M op n i u') -
            lvHarm M op (n + 1) (lvEmbedCopy M op n i v')|
        ≤ |lvHarm M op n u' - lvHarm M op n v'| / 2 := hstep (op n) i
      _ ≤ (1 / (2 : ℝ) ^ n) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = 1 / (2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring

/-- Any walk in `lvGraph M op n` from a left-boundary vertex to a right-boundary vertex has
length at least `2 ^ n`. -/
theorem lvGraph_walk_left_right_ge {M : ℕ} {op : ℕ → StepKind} {n : ℕ}
    {a b : Fin (lvBdySize M op n)}
    (p : (lvGraph M op n).Walk (lvLeft a) (lvRight b)) :
    2 ^ n ≤ p.length := by
  have hlip : ∀ {x y : LVVert M op n} (q : (lvGraph M op n).Walk x y),
      |lvHarm M op n x - lvHarm M op n y| ≤ (q.length : ℝ) / (2 : ℝ) ^ n := by
    intro x y q
    induction q with
    | nil => simp
    | @cons x y z hxy q ih =>
      have h1 : |lvHarm M op n x - lvHarm M op n y| ≤ 1 / (2 : ℝ) ^ n := lvHarm_lip hxy
      calc |lvHarm M op n x - lvHarm M op n z|
          = |(lvHarm M op n x - lvHarm M op n y) +
              (lvHarm M op n y - lvHarm M op n z)| := by ring_nf
        _ ≤ |lvHarm M op n x - lvHarm M op n y| + |lvHarm M op n y - lvHarm M op n z| :=
            abs_add_le _ _
        _ ≤ 1 / (2 : ℝ) ^ n + (q.length : ℝ) / (2 : ℝ) ^ n := add_le_add h1 ih
        _ = ((q.length + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n := by push_cast; ring
  have h := hlip p
  rw [(lvHarm_bdy M op n a).1, (lvHarm_bdy M op n b).2] at h
  norm_num at h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [one_le_div hpos] at h
  exact_mod_cast h

end MetricAndHarmonic

end PaperLib.ProbabilityTheory.WeightedGraphWalk
