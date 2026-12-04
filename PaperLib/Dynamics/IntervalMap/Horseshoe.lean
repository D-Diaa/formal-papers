module

public import PaperLib.Dynamics.IntervalMap.MarkovPartition

/-!
# Full-Branch Interval Maps, Topological Horseshoe Pairs, and Symbolic Coding

This module develops topological, strictly monotone increasing, and strictly monotone decreasing
full branches on compact real intervals, semi-horseshoe and topological horseshoe pairs
$([a_0, b_0], [a_1, b_1])$, full binary shift realization over $\mathbb{N} \to \mathrm{Fin}\,2$,
the forward-invariant repeller $\Lambda$, the surjective shift-equivariant binary itinerary coding
map $\iota : \Lambda \to (\mathbb{N} \to \mathrm{Fin}\,2)$, exponential injection of length-$n$
binary words into $n$-periodic points, and realization of periodic points of every positive minimal
period $n \ge 1$.

## Main declarations

- `Dynamics.IsTopologicalFullBranch`, `Dynamics.IsStrictMonoFullBranch`,
  `Dynamics.IsStrictAntiFullBranch`: topological, strictly monotone increasing, and strictly
  monotone decreasing full branches from $[a, b]$ over $[c, d]$.
- `Dynamics.IsSemiHorseshoePair`, `Dynamics.IsHorseshoePair`: semi-horseshoe covering pairs and
  disjoint topological horseshoe pairs $([a_0, b_0], [a_1, b_1])$.
- `Dynamics.horseshoeLeftEnd`, `Dynamics.horseshoeRightEnd`, `Dynamics.horseshoePiece`,
  `Dynamics.horseshoeRepeller`, `Dynamics.horseshoeCoding`: binary endpoint indexing on `Fin 2`,
  horseshoe interval pieces, the forward-invariant repeller $\Lambda$, and the binary itinerary
  coding map.
- `Dynamics.IsSemiHorseshoePair.exists_hasInfiniteItinerary`,
  `Dynamics.IsHorseshoePair.exists_hasInfiniteItinerary`: full binary shift realization for every
  sequence $\omega : \mathbb{N} \to \mathrm{Fin}\,2$.
- `Dynamics.mapsTo_horseshoeRepeller`,
  `Dynamics.hasInfiniteItinerary_horseshoeCoding_of_mem_horseshoeRepeller`,
  `Dynamics.horseshoeCoding_apply_eq_oneSidedShift`,
  `Dynamics.IsHorseshoePair.surjOn_horseshoeCoding`: forward invariance of $\Lambda$, unique binary
  itinerary characterization, shift semiconjugacy, and surjectivity onto
  $\mathbb{N} \to \mathrm{Fin}\,2$.
- `Dynamics.IsHorseshoePair.exists_isPeriodicPt_for_word`,
  `Dynamics.isPairwiseDisjointIntervalFamily_horseshoe`,
  `Dynamics.mem_horseshoeRepeller_of_hasInfiniteItinerary`,
  `Dynamics.IsHorseshoePair.periodicWordEmbedding`,
  `Dynamics.IsHorseshoePair.periodicWordEmbedding_mem_piece`,
  `Dynamics.IsHorseshoePair.exists_minimalPeriod_eq`: word-prescribed $n$-periodic orbits,
  injection $(\mathrm{Fin}\,n \to \mathrm{Fin}\,2) \hookrightarrow \{x \in I_0 \cup I_1 \mid
  f^n(x) = x\}$, and periodic points of every minimal period $n \ge 1$.
-/

@[expose] public section

namespace Dynamics

open Set Function

section FullBranches

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is a topological full branch from $[a, b]$ over $[c, d]$
if $a \le b$, $c \le d$, $f$ is continuous on $[a, b]$, and $[a, b] \xrightarrow{f} [c, d]$. -/
def IsTopologicalFullBranch (f : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ CoversInterval f (Icc a b) (Icc c d)

/-- Definitional equality for `Dynamics.IsTopologicalFullBranch`. -/
theorem isTopologicalFullBranch_def (f : ℝ → ℝ) (a b c d : ℝ) :
    IsTopologicalFullBranch f a b c d =
      (a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ CoversInterval f (Icc a b) (Icc c d)) := rfl

/-- Logical characterization of `Dynamics.IsTopologicalFullBranch`. -/
@[simp, grind =]
theorem isTopologicalFullBranch_iff {f : ℝ → ℝ} {a b c d : ℝ} :
    IsTopologicalFullBranch f a b c d ↔
      a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ CoversInterval f (Icc a b) (Icc c d) := Iff.rfl

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is a strictly monotone increasing full branch from
$[a, b]$ onto $[c, d]$ if $a \le b$, $c \le d$, $f$ is continuous and strictly monotone on
$[a, b]$, $f(a) = c$, and $f(b) = d$. -/
def IsStrictMonoFullBranch (f : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧ f a = c ∧ f b = d

/-- Definitional equality for `Dynamics.IsStrictMonoFullBranch`. -/
theorem isStrictMonoFullBranch_def (f : ℝ → ℝ) (a b c d : ℝ) :
    IsStrictMonoFullBranch f a b c d =
      (a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
        f a = c ∧ f b = d) := rfl

/-- Logical characterization of `Dynamics.IsStrictMonoFullBranch`. -/
@[simp, grind =]
theorem isStrictMonoFullBranch_iff {f : ℝ → ℝ} {a b c d : ℝ} :
    IsStrictMonoFullBranch f a b c d ↔
      a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ StrictMonoOn f (Icc a b) ∧
        f a = c ∧ f b = d := Iff.rfl

/-- A map $f : \mathbb{R} \to \mathbb{R}$ is a strictly monotone decreasing full branch from
$[a, b]$ onto $[c, d]$ if $a \le b$, $c \le d$, $f$ is continuous and strictly antitone on
$[a, b]$, $f(a) = d$, and $f(b) = c$. -/
def IsStrictAntiFullBranch (f : ℝ → ℝ) (a b c d : ℝ) : Prop :=
  a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ StrictAntiOn f (Icc a b) ∧ f a = d ∧ f b = c

/-- Definitional equality for `Dynamics.IsStrictAntiFullBranch`. -/
theorem isStrictAntiFullBranch_def (f : ℝ → ℝ) (a b c d : ℝ) :
    IsStrictAntiFullBranch f a b c d =
      (a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ StrictAntiOn f (Icc a b) ∧
        f a = d ∧ f b = c) := rfl

/-- Logical characterization of `Dynamics.IsStrictAntiFullBranch`. -/
@[simp, grind =]
theorem isStrictAntiFullBranch_iff {f : ℝ → ℝ} {a b c d : ℝ} :
    IsStrictAntiFullBranch f a b c d ↔
      a ≤ b ∧ c ≤ d ∧ ContinuousOn f (Icc a b) ∧ StrictAntiOn f (Icc a b) ∧
        f a = d ∧ f b = c := Iff.rfl

/-- Every strictly monotone increasing full branch from $[a, b]$ onto $[c, d]$ is a topological
full branch. -/
theorem IsStrictMonoFullBranch.isTopologicalFullBranch {f : ℝ → ℝ} {a b c d : ℝ}
    (h : IsStrictMonoFullBranch f a b c d) : IsTopologicalFullBranch f a b c d := by
  rcases h with ⟨hab, hcd, hf, _, hfa, hfb⟩
  exact ⟨hab, hcd, hf, coversInterval_Icc_of_le_of_le hab hf hfa.le hfb.ge⟩

/-- Every strictly monotone decreasing full branch from $[a, b]$ onto $[c, d]$ is a topological
full branch. -/
theorem IsStrictAntiFullBranch.isTopologicalFullBranch {f : ℝ → ℝ} {a b c d : ℝ}
    (h : IsStrictAntiFullBranch f a b c d) : IsTopologicalFullBranch f a b c d := by
  rcases h with ⟨hab, hcd, hf, _, hfa, hfb⟩
  exact ⟨hab, hcd, hf, coversInterval_Icc_of_ge_of_le hab hf hfb.le hfa.ge⟩

/-- A strictly monotone increasing full branch maps $[a, b]$ onto $[c, d]$ with exact image
$f([a, b]) = [c, d]$. -/
theorem IsStrictMonoFullBranch.image_eq {f : ℝ → ℝ} {a b c d : ℝ}
    (h : IsStrictMonoFullBranch f a b c d) : f '' Icc a b = Icc c d := by
  have hcov := h.isTopologicalFullBranch.2.2.2
  rcases h with ⟨hab, _, _, hmono, hfa, hfb⟩
  refine Subset.antisymm ?_ (coversInterval_iff_surjOn.mp hcov)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hfa ▸ hmono.monotoneOn (left_mem_Icc.mpr hab) hx hx.1,
    hfb ▸ hmono.monotoneOn hx (right_mem_Icc.mpr hab) hx.2⟩

/-- A strictly monotone decreasing full branch maps $[a, b]$ onto $[c, d]$ with exact image
$f([a, b]) = [c, d]$. -/
theorem IsStrictAntiFullBranch.image_eq {f : ℝ → ℝ} {a b c d : ℝ}
    (h : IsStrictAntiFullBranch f a b c d) : f '' Icc a b = Icc c d := by
  have hcov := h.isTopologicalFullBranch.2.2.2
  rcases h with ⟨hab, _, _, hanti, hfa, hfb⟩
  refine Subset.antisymm ?_ (coversInterval_iff_surjOn.mp hcov)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨hfb ▸ hanti.antitoneOn hx (right_mem_Icc.mpr hab) hx.2,
    hfa ▸ hanti.antitoneOn (left_mem_Icc.mpr hab) hx hx.1⟩

end FullBranches

section HorseshoeCodingAndPeriods

/-- Two compact real intervals $([a_0, b_0], [a_1, b_1])$ form a semi-horseshoe covering pair for
$f : \mathbb{R} \to \mathbb{R}$ if $a_0 \le b_0$, $a_1 \le b_1$, and each interval $f$-covers both
$[a_0, b_0]$ and $[a_1, b_1]$. -/
def IsSemiHorseshoePair (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) : Prop :=
  a₀ ≤ b₀ ∧ a₁ ≤ b₁ ∧
    CoversInterval f (Icc a₀ b₀) (Icc a₀ b₀) ∧
    CoversInterval f (Icc a₀ b₀) (Icc a₁ b₁) ∧
    CoversInterval f (Icc a₁ b₁) (Icc a₀ b₀) ∧
    CoversInterval f (Icc a₁ b₁) (Icc a₁ b₁)

/-- Definitional equality for `Dynamics.IsSemiHorseshoePair`. -/
theorem isSemiHorseshoePair_def (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) :
    IsSemiHorseshoePair f a₀ b₀ a₁ b₁ =
      (a₀ ≤ b₀ ∧ a₁ ≤ b₁ ∧
        CoversInterval f (Icc a₀ b₀) (Icc a₀ b₀) ∧
        CoversInterval f (Icc a₀ b₀) (Icc a₁ b₁) ∧
        CoversInterval f (Icc a₁ b₁) (Icc a₀ b₀) ∧
        CoversInterval f (Icc a₁ b₁) (Icc a₁ b₁)) := rfl

/-- Logical characterization of `Dynamics.IsSemiHorseshoePair`. -/
@[simp, grind =]
theorem isSemiHorseshoePair_iff {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ} :
    IsSemiHorseshoePair f a₀ b₀ a₁ b₁ ↔
      a₀ ≤ b₀ ∧ a₁ ≤ b₁ ∧
        CoversInterval f (Icc a₀ b₀) (Icc a₀ b₀) ∧
        CoversInterval f (Icc a₀ b₀) (Icc a₁ b₁) ∧
        CoversInterval f (Icc a₁ b₁) (Icc a₀ b₀) ∧
        CoversInterval f (Icc a₁ b₁) (Icc a₁ b₁) := Iff.rfl

/-- Two compact real intervals $([a_0, b_0], [a_1, b_1])$ form a topological horseshoe pair for
$f : \mathbb{R} \to \mathbb{R}$ if they form a semi-horseshoe covering pair and
$[a_0, b_0] \cap [a_1, b_1] = \emptyset$. -/
def IsHorseshoePair (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) : Prop :=
  IsSemiHorseshoePair f a₀ b₀ a₁ b₁ ∧ Disjoint (Icc a₀ b₀) (Icc a₁ b₁)

/-- Definitional equality for `Dynamics.IsHorseshoePair`. -/
theorem isHorseshoePair_def (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) :
    IsHorseshoePair f a₀ b₀ a₁ b₁ =
      (IsSemiHorseshoePair f a₀ b₀ a₁ b₁ ∧ Disjoint (Icc a₀ b₀) (Icc a₁ b₁)) := rfl

/-- Logical characterization of `Dynamics.IsHorseshoePair`. -/
@[simp, grind =]
theorem isHorseshoePair_iff {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ} :
    IsHorseshoePair f a₀ b₀ a₁ b₁ ↔
      IsSemiHorseshoePair f a₀ b₀ a₁ b₁ ∧ Disjoint (Icc a₀ b₀) (Icc a₁ b₁) := Iff.rfl

/-- Every topological horseshoe pair is a semi-horseshoe covering pair. -/
theorem IsHorseshoePair.isSemiHorseshoePair {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsHorseshoePair f a₀ b₀ a₁ b₁) : IsSemiHorseshoePair f a₀ b₀ a₁ b₁ :=
  h.1

/-- Left endpoint selector for a binary interval pair $([a_0, b_0], [a_1, b_1])$ indexed by
`Fin 2`. -/
def horseshoeLeftEnd (a₀ a₁ : ℝ) (s : Fin 2) : ℝ :=
  if s = 0 then a₀ else a₁

/-- Definitional equality for `Dynamics.horseshoeLeftEnd`. -/
theorem horseshoeLeftEnd_def (a₀ a₁ : ℝ) (s : Fin 2) :
    horseshoeLeftEnd a₀ a₁ s = (if s = 0 then a₀ else a₁) := rfl

/-- Evaluation of `Dynamics.horseshoeLeftEnd` at index `0`. -/
@[simp, grind =]
theorem horseshoeLeftEnd_zero (a₀ a₁ : ℝ) :
    horseshoeLeftEnd a₀ a₁ 0 = a₀ := rfl

/-- Evaluation of `Dynamics.horseshoeLeftEnd` at index `1`. -/
@[simp, grind =]
theorem horseshoeLeftEnd_one (a₀ a₁ : ℝ) :
    horseshoeLeftEnd a₀ a₁ 1 = a₁ := rfl

/-- Right endpoint selector for a binary interval pair $([a_0, b_0], [a_1, b_1])$ indexed by
`Fin 2`. -/
def horseshoeRightEnd (b₀ b₁ : ℝ) (s : Fin 2) : ℝ :=
  if s = 0 then b₀ else b₁

/-- Definitional equality for `Dynamics.horseshoeRightEnd`. -/
theorem horseshoeRightEnd_def (b₀ b₁ : ℝ) (s : Fin 2) :
    horseshoeRightEnd b₀ b₁ s = (if s = 0 then b₀ else b₁) := rfl

/-- Evaluation of `Dynamics.horseshoeRightEnd` at index `0`. -/
@[simp, grind =]
theorem horseshoeRightEnd_zero (b₀ b₁ : ℝ) :
    horseshoeRightEnd b₀ b₁ 0 = b₀ := rfl

/-- Evaluation of `Dynamics.horseshoeRightEnd` at index `1`. -/
@[simp, grind =]
theorem horseshoeRightEnd_one (b₀ b₁ : ℝ) :
    horseshoeRightEnd b₀ b₁ 1 = b₁ := rfl

/-- The $s$-th compact interval piece $I_s = [a_s, b_s]$ ($s \in \mathrm{Fin}\,2$) of a binary
horseshoe pair. -/
def horseshoePiece (a₀ b₀ a₁ b₁ : ℝ) (s : Fin 2) : Set ℝ :=
  Icc (horseshoeLeftEnd a₀ a₁ s) (horseshoeRightEnd b₀ b₁ s)

/-- Definitional equality for `Dynamics.horseshoePiece`. -/
theorem horseshoePiece_def (a₀ b₀ a₁ b₁ : ℝ) (s : Fin 2) :
    horseshoePiece a₀ b₀ a₁ b₁ s =
      Icc (horseshoeLeftEnd a₀ a₁ s) (horseshoeRightEnd b₀ b₁ s) := rfl

/-- Evaluation of `Dynamics.horseshoePiece` at index `0`, giving $[a_0, b_0]$. -/
@[simp, grind =]
theorem horseshoePiece_zero (a₀ b₀ a₁ b₁ : ℝ) :
    horseshoePiece a₀ b₀ a₁ b₁ 0 = Icc a₀ b₀ := rfl

/-- Evaluation of `Dynamics.horseshoePiece` at index `1`, giving $[a_1, b_1]$. -/
@[simp, grind =]
theorem horseshoePiece_one (a₀ b₀ a₁ b₁ : ℝ) :
    horseshoePiece a₀ b₀ a₁ b₁ 1 = Icc a₁ b₁ := rfl

/-- The forward-invariant repeller $\Lambda = \{x \in I_0 \cup I_1 \mid \forall k \in \mathbb{N},\;
f^k(x) \in I_0 \cup I_1\}$ consisting of all points whose forward orbit under $f$ remains inside
$[a_0, b_0] \cup [a_1, b_1]$. -/
def horseshoeRepeller (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) : Set ℝ :=
  {x ∈ Icc a₀ b₀ ∪ Icc a₁ b₁ | ∀ k : ℕ, (f^[k]) x ∈ Icc a₀ b₀ ∪ Icc a₁ b₁}

/-- Definitional equality for `Dynamics.horseshoeRepeller`. -/
theorem horseshoeRepeller_def (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) :
    horseshoeRepeller f a₀ b₀ a₁ b₁ =
      {x ∈ Icc a₀ b₀ ∪ Icc a₁ b₁ | ∀ k : ℕ, (f^[k]) x ∈ Icc a₀ b₀ ∪ Icc a₁ b₁} := rfl

/-- Membership characterization of `Dynamics.horseshoeRepeller`: $x \in \Lambda$ if and only if
$f^k(x) \in [a_0, b_0] \cup [a_1, b_1]$ for every $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem mem_horseshoeRepeller_iff {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ x : ℝ} :
    x ∈ horseshoeRepeller f a₀ b₀ a₁ b₁ ↔
      ∀ k : ℕ, (f^[k]) x ∈ Icc a₀ b₀ ∪ Icc a₁ b₁ := by
  simp only [horseshoeRepeller, mem_ofPred_eq, and_iff_right_iff_imp]
  exact fun h ↦ h 0

/-- Every point of `Dynamics.horseshoeRepeller` belongs to $[a_0, b_0] \cup [a_1, b_1]$. -/
theorem horseshoeRepeller_subset_union (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) :
    horseshoeRepeller f a₀ b₀ a₁ b₁ ⊆ Icc a₀ b₀ ∪ Icc a₁ b₁ :=
  fun _ hx ↦ hx.1

/-- The repeller $\Lambda$ is forward-invariant under $f$: $f(\Lambda) \subseteq \Lambda$. -/
theorem mapsTo_horseshoeRepeller (f : ℝ → ℝ) (a₀ b₀ a₁ b₁ : ℝ) :
    MapsTo f (horseshoeRepeller f a₀ b₀ a₁ b₁) (horseshoeRepeller f a₀ b₀ a₁ b₁) := by
  intro x hx
  rw [mem_horseshoeRepeller_iff] at hx ⊢
  intro k
  rw [← iterate_succ_apply]
  exact hx (k + 1)

/-- The binary itinerary coding map $\iota : \mathbb{R} \to (\mathbb{N} \to \mathrm{Fin}\,2)$
recording at step $k$ whether $f^k(x) \in [a_1, b_1]$ (digit `1`) or not (digit `0`). -/
noncomputable def horseshoeCoding (f : ℝ → ℝ) (a₁ b₁ : ℝ) (x : ℝ) : ℕ → Fin 2 := by
  classical
  exact fun k ↦ if (f^[k]) x ∈ Icc a₁ b₁ then 1 else 0

/-- Definitional unfolding of `Dynamics.horseshoeCoding`. -/
theorem horseshoeCoding_def (f : ℝ → ℝ) (a₁ b₁ : ℝ) (x : ℝ) :
    horseshoeCoding f a₁ b₁ x =
      have := Classical.propDecidable
      fun k ↦ if (f^[k]) x ∈ Icc a₁ b₁ then 1 else 0 := by
  funext k
  unfold horseshoeCoding
  by_cases hk : (f^[k]) x ∈ Icc a₁ b₁ <;> simp [hk]

/-- Pointwise evaluation of `Dynamics.horseshoeCoding` at step $k$: returns `1` if
$f^k(x) \in [a_1, b_1]$ and `0` otherwise. -/
@[simp, grind =]
theorem horseshoeCoding_apply (f : ℝ → ℝ) (a₁ b₁ : ℝ) (x : ℝ) (k : ℕ)
    [Decidable ((f^[k]) x ∈ Icc a₁ b₁)] :
    horseshoeCoding f a₁ b₁ x k = (if (f^[k]) x ∈ Icc a₁ b₁ then 1 else 0) := by
  unfold horseshoeCoding
  by_cases hk : (f^[k]) x ∈ Icc a₁ b₁ <;> simp [hk]

/-- **Shift semiconjugacy of binary coding**: applying `Dynamics.horseshoeCoding` after $f$ equals
applying `Dynamics.oneSidedShift` to the code of $x$. -/
@[simp]
theorem horseshoeCoding_apply_eq_oneSidedShift (f : ℝ → ℝ) (a₁ b₁ : ℝ) (x : ℝ) :
    horseshoeCoding f a₁ b₁ (f x) = oneSidedShift (horseshoeCoding f a₁ b₁ x) := by
  classical
  funext k
  rw [oneSidedShift_apply, horseshoeCoding_apply, horseshoeCoding_apply, iterate_succ_apply]

/-- `Dynamics.horseshoeCoding` is a global semiconjugacy from $f$ to `Dynamics.oneSidedShift`. -/
theorem semiconj_horseshoeCoding (f : ℝ → ℝ) (a₁ b₁ : ℝ) :
    Semiconj (horseshoeCoding f a₁ b₁) f oneSidedShift :=
  horseshoeCoding_apply_eq_oneSidedShift f a₁ b₁

/-- A semi-horseshoe pair defines a non-degenerate binary interval family on `Fin 2`. -/
theorem IsSemiHorseshoePair.isNondegenerateIntervalFamily {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsSemiHorseshoePair f a₀ b₀ a₁ b₁) :
    IsNondegenerateIntervalFamily (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁) := by
  rw [isNondegenerateIntervalFamily_iff]
  intro s
  by_cases hs : s = 0
  · rw [hs, horseshoeLeftEnd_zero, horseshoeRightEnd_zero]
    exact h.1
  · have hs1 : s = 1 := by omega
    rw [hs1, horseshoeLeftEnd_one, horseshoeRightEnd_one]
    exact h.2.1

/-- For a semi-horseshoe pair, the complete binary transition relation `fun _ _ ↦ True` on `Fin 2`
is an $f$-covering transition relation. -/
theorem IsSemiHorseshoePair.isMarkovCoveringRel_top {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsSemiHorseshoePair f a₀ b₀ a₁ b₁) :
    IsMarkovCoveringRel f (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁)
      (fun _ _ ↦ True) := by
  rw [isMarkovCoveringRel_iff]
  rcases h with ⟨_, _, h00, h01, h10, h11⟩
  intro s t _
  by_cases hs : s = 0 <;> by_cases ht : t = 0
  · rw [hs, ht, horseshoeLeftEnd_zero, horseshoeRightEnd_zero]
    exact h00
  · have ht1 : t = 1 := by omega
    rw [hs, ht1, horseshoeLeftEnd_zero, horseshoeRightEnd_zero,
      horseshoeLeftEnd_one, horseshoeRightEnd_one]
    exact h01
  · have hs1 : s = 1 := by omega
    rw [hs1, ht, horseshoeLeftEnd_one, horseshoeRightEnd_one,
      horseshoeLeftEnd_zero, horseshoeRightEnd_zero]
    exact h10
  · have hs1 : s = 1 := by omega
    have ht1 : t = 1 := by omega
    rw [hs1, ht1, horseshoeLeftEnd_one, horseshoeRightEnd_one]
    exact h11

/-- Pairwise disjointness of `Dynamics.horseshoeLeftEnd` and `Dynamics.horseshoeRightEnd` when
$[a_0, b_0]$ and $[a_1, b_1]$ are disjoint. -/
theorem isPairwiseDisjointIntervalFamily_horseshoe {a₀ b₀ a₁ b₁ : ℝ}
    (hdisj : Disjoint (Icc a₀ b₀) (Icc a₁ b₁)) :
    IsPairwiseDisjointIntervalFamily (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁) := by
  rw [isPairwiseDisjointIntervalFamily_iff]
  intro s t hst
  by_cases hs : s = 0 <;> by_cases ht : t = 0
  · exact absurd (hs.trans ht.symm) hst
  · have ht1 : t = 1 := by omega
    rw [hs, ht1, horseshoeLeftEnd_zero, horseshoeRightEnd_zero,
      horseshoeLeftEnd_one, horseshoeRightEnd_one]
    exact hdisj
  · have hs1 : s = 1 := by omega
    rw [hs1, ht, horseshoeLeftEnd_one, horseshoeRightEnd_one,
      horseshoeLeftEnd_zero, horseshoeRightEnd_zero]
    exact hdisj.symm
  · have hs1 : s = 1 := by omega
    have ht1 : t = 1 := by omega
    exact absurd (hs1.trans ht1.symm) hst

/-- A topological horseshoe pair defines a pairwise disjoint binary interval family on `Fin 2`. -/
theorem IsHorseshoePair.isPairwiseDisjointIntervalFamily {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsHorseshoePair f a₀ b₀ a₁ b₁) :
    IsPairwiseDisjointIntervalFamily (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁) :=
  isPairwiseDisjointIntervalFamily_horseshoe h.2

/-- Every point realizing an infinite binary itinerary relative to $([a_0, b_0], [a_1, b_1])$ lies
in `Dynamics.horseshoeRepeller`. -/
theorem mem_horseshoeRepeller_of_hasInfiniteItinerary {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    {ω : ℕ → Fin 2} {x : ℝ}
    (hx : HasInfiniteItinerary f (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁) ω x) :
    x ∈ horseshoeRepeller f a₀ b₀ a₁ b₁ := by
  rw [mem_horseshoeRepeller_iff]
  intro k
  have hxk := hasInfiniteItinerary_iff.mp hx k
  rcases Fin.eq_zero_or_eq_succ (ω k) with h0 | ⟨j, hj⟩
  · rw [h0] at hxk
    exact Or.inl hxk
  · obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [hj] at hxk
    exact Or.inr hxk

/-- **Full binary shift realization for semi-horseshoe pairs**: for every continuous map
$f : \mathbb{R} \to \mathbb{R}$ and every binary sequence $\omega : \mathbb{N} \to \mathrm{Fin}\,2$,
there exists $x \in I_{\omega_0}$ with infinite binary itinerary $\omega$. -/
theorem IsSemiHorseshoePair.exists_hasInfiniteItinerary {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsSemiHorseshoePair f a₀ b₀ a₁ b₁) (hf : Continuous f) (ω : ℕ → Fin 2) :
    ∃ x ∈ horseshoePiece a₀ b₀ a₁ b₁ (ω 0),
      HasInfiniteItinerary f (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁) ω x := by
  obtain ⟨x, hx⟩ := nonempty_itineraryCylinder_of_isMarkovAdmissible
    h.isNondegenerateIntervalFamily hf h.isMarkovCoveringRel_top
    (isMarkovAdmissible_iff.mpr fun _ ↦ trivial) (ω := ω)
  have hx_itin := mem_itineraryCylinder_iff.mp hx
  exact ⟨x, hasInfiniteItinerary_iff.mp hx_itin 0, hx_itin⟩

/-- **Full binary shift realization for topological horseshoe pairs**: for every continuous map
$f : \mathbb{R} \to \mathbb{R}$ and every binary sequence $\omega : \mathbb{N} \to \mathrm{Fin}\,2$,
there exists $x \in I_{\omega_0}$ (hence $x \in \Lambda$) with infinite binary itinerary
$\omega$. -/
theorem IsHorseshoePair.exists_hasInfiniteItinerary {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsHorseshoePair f a₀ b₀ a₁ b₁) (hf : Continuous f) (ω : ℕ → Fin 2) :
    ∃ x ∈ horseshoePiece a₀ b₀ a₁ b₁ (ω 0),
      HasInfiniteItinerary f (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁) ω x :=
  h.isSemiHorseshoePair.exists_hasInfiniteItinerary hf ω

/-- Every point $x \in \Lambda$ follows its own binary code `Dynamics.horseshoeCoding` as an
infinite itinerary relative to $([a_0, b_0], [a_1, b_1])$. -/
theorem hasInfiniteItinerary_horseshoeCoding_of_mem_horseshoeRepeller
    {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ x : ℝ}
    (hx : x ∈ horseshoeRepeller f a₀ b₀ a₁ b₁) :
    HasInfiniteItinerary f (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁)
      (horseshoeCoding f a₁ b₁ x) x := by
  classical
  rw [hasInfiniteItinerary_iff]
  intro k
  by_cases hk1 : (f^[k]) x ∈ Icc a₁ b₁
  · rw [horseshoeCoding_apply, ite_eq_left hk1, horseshoeLeftEnd_one, horseshoeRightEnd_one]
    exact hk1
  · have hk0 : (f^[k]) x ∈ Icc a₀ b₀ :=
      (mem_horseshoeRepeller_iff.mp hx k).resolve_right hk1
    rw [horseshoeCoding_apply, ite_eq_right hk1, horseshoeLeftEnd_zero, horseshoeRightEnd_zero]
    exact hk0

/-- When $[a_0, b_0]$ and $[a_1, b_1]$ are disjoint, any infinite binary itinerary of $x$ equals
`Dynamics.horseshoeCoding`. -/
theorem eq_horseshoeCoding_of_hasInfiniteItinerary
    {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ x : ℝ}
    (hdisj : Disjoint (Icc a₀ b₀) (Icc a₁ b₁))
    {ω : ℕ → Fin 2}
    (hx : HasInfiniteItinerary f (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁) ω x) :
    ω = horseshoeCoding f a₁ b₁ x := by
  exact hx.eq_of_isPairwiseDisjointIntervalFamily
    (isPairwiseDisjointIntervalFamily_horseshoe hdisj)
    (hasInfiniteItinerary_horseshoeCoding_of_mem_horseshoeRepeller
      (mem_horseshoeRepeller_of_hasInfiniteItinerary hx))

/-- **Unique binary itinerary characterization on the repeller**: when $[a_0, b_0]$ and
$[a_1, b_1]$ are disjoint and $x \in \Lambda$, $x$ has infinite itinerary $\omega$ if and only if
$\omega = \iota(x)$. -/
theorem hasInfiniteItinerary_iff_horseshoeCoding_eq_of_mem_horseshoeRepeller
    {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ x : ℝ}
    (hdisj : Disjoint (Icc a₀ b₀) (Icc a₁ b₁))
    (hx : x ∈ horseshoeRepeller f a₀ b₀ a₁ b₁) {ω : ℕ → Fin 2} :
    HasInfiniteItinerary f (horseshoeLeftEnd a₀ a₁) (horseshoeRightEnd b₀ b₁) ω x ↔
      ω = horseshoeCoding f a₁ b₁ x :=
  ⟨fun h ↦ eq_horseshoeCoding_of_hasInfiniteItinerary hdisj h,
    fun h ↦ h ▸ hasInfiniteItinerary_horseshoeCoding_of_mem_horseshoeRepeller hx⟩

/-- **Surjectivity of binary horseshoe coding**: for a continuous map $f : \mathbb{R} \to
\mathbb{R}$ and a topological horseshoe pair $([a_0, b_0], [a_1, b_1])$, the coding map
`Dynamics.horseshoeCoding` maps the invariant repeller $\Lambda$ onto the full binary shift space
$\mathbb{N} \to \mathrm{Fin}\,2$. -/
theorem IsHorseshoePair.surjOn_horseshoeCoding {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsHorseshoePair f a₀ b₀ a₁ b₁) (hf : Continuous f) :
    SurjOn (horseshoeCoding f a₁ b₁) (horseshoeRepeller f a₀ b₀ a₁ b₁) univ := by
  intro ω _
  obtain ⟨x, _, hx_itin⟩ := h.exists_hasInfiniteItinerary hf ω
  exact ⟨x, mem_horseshoeRepeller_of_hasInfiniteItinerary hx_itin,
    (eq_horseshoeCoding_of_hasInfiniteItinerary h.2 hx_itin).symm⟩

private def extendBinaryWord {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 2) : ℕ → Fin 2 :=
  fun k ↦ w ⟨k % n, Nat.mod_lt k hn⟩

private lemma isPeriodicPt_extendBinaryWord {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 2) :
    IsPeriodicPt oneSidedShift n (extendBinaryWord hn w) := by
  rw [isPeriodicPt_oneSidedShift_iff]
  intro k
  simp [extendBinaryWord, Nat.add_mod_right]

private lemma extendBinaryWord_apply_fin {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 2) (k : Fin n) :
    extendBinaryWord hn w k.val = w k := by
  simp [extendBinaryWord, Nat.mod_eq_of_lt k.isLt]

/-- **Periodic orbit realization for finite binary words (semi-horseshoe case)**: for every
$n \ge 1$ and every word $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$, there exists an $n$-periodic
point $x \in \Lambda$ such that $f^k(x) \in I_{w_k}$ for all $k : \mathrm{Fin}\,n$. -/
theorem IsSemiHorseshoePair.exists_isPeriodicPt_for_word {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsSemiHorseshoePair f a₀ b₀ a₁ b₁) (hf : Continuous f)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 2) :
    ∃ x ∈ horseshoeRepeller f a₀ b₀ a₁ b₁,
      IsPeriodicPt f n x ∧ ∀ k : Fin n, (f^[k.val]) x ∈ horseshoePiece a₀ b₀ a₁ b₁ (w k) := by
  obtain ⟨x, _, hx_per, hx_itin⟩ :=
    exists_isPeriodicPt_and_hasInfiniteItinerary_of_isMarkovAdmissible
      hn h.isNondegenerateIntervalFamily hf h.isMarkovCoveringRel_top
      (isMarkovAdmissible_iff.mpr fun _ ↦ trivial)
      (isPeriodicPt_extendBinaryWord hn w)
  refine ⟨x, mem_horseshoeRepeller_of_hasInfiniteItinerary hx_itin, hx_per, fun k ↦ ?_⟩
  have hxk := hasInfiniteItinerary_iff.mp hx_itin k.val
  rw [extendBinaryWord_apply_fin hn w k] at hxk
  rwa [horseshoePiece_def]

/-- **Periodic orbit realization for finite binary words (topological horseshoe case)**: for every
$n \ge 1$ and every word $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$, there exists an $n$-periodic
point $x \in \Lambda$ such that $f^k(x) \in I_{w_k}$ for all $k : \mathrm{Fin}\,n$. -/
theorem IsHorseshoePair.exists_isPeriodicPt_for_word {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsHorseshoePair f a₀ b₀ a₁ b₁) (hf : Continuous f)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 2) :
    ∃ x ∈ horseshoeRepeller f a₀ b₀ a₁ b₁,
      IsPeriodicPt f n x ∧ ∀ k : Fin n, (f^[k.val]) x ∈ horseshoePiece a₀ b₀ a₁ b₁ (w k) :=
  h.isSemiHorseshoePair.exists_isPeriodicPt_for_word hf hn w

/-- **Exponential periodic-word embedding**: for a continuous map $f : \mathbb{R} \to \mathbb{R}$,
a topological horseshoe pair $([a_0, b_0], [a_1, b_1])$, and any $n \ge 1$, there is an injection
from $\mathrm{Fin}\,n \to \mathrm{Fin}\,2$ into the subtype of $n$-periodic points of $f$ in
$[a_0, b_0] \cup [a_1, b_1]$. -/
noncomputable def IsHorseshoePair.periodicWordEmbedding {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsHorseshoePair f a₀ b₀ a₁ b₁) (hf : Continuous f) {n : ℕ} (hn : 1 ≤ n) :
    (Fin n → Fin 2) ↪ {x : ℝ // x ∈ Icc a₀ b₀ ∪ Icc a₁ b₁ ∧ IsPeriodicPt f n x} where
  toFun w :=
    let hw := h.exists_isPeriodicPt_for_word hf hn w
    ⟨Classical.choose hw,
      horseshoeRepeller_subset_union f a₀ b₀ a₁ b₁ (Classical.choose_spec hw).1,
      (Classical.choose_spec hw).2.1⟩
  inj' w₁ w₂ h_eq := by
    have hx_eq :
        Classical.choose (h.exists_isPeriodicPt_for_word hf hn w₁) =
          Classical.choose (h.exists_isPeriodicPt_for_word hf hn w₂) :=
      congr_arg Subtype.val h_eq
    funext k
    have hk₁ := (Classical.choose_spec (h.exists_isPeriodicPt_for_word hf hn w₁)).2.2 k
    have hk₂ := (Classical.choose_spec (h.exists_isPeriodicPt_for_word hf hn w₂)).2.2 k
    rw [← hx_eq] at hk₂
    by_contra hne
    have hdisj_k : Disjoint (horseshoePiece a₀ b₀ a₁ b₁ (w₁ k))
        (horseshoePiece a₀ b₀ a₁ b₁ (w₂ k)) := by
      rw [horseshoePiece_def, horseshoePiece_def]
      exact isPairwiseDisjointIntervalFamily_iff.mp h.isPairwiseDisjointIntervalFamily hne
    exact Set.disjoint_left.mp hdisj_k hk₁ hk₂

/-- For every word $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$, the embedded $n$-periodic point
`(h.periodicWordEmbedding hf hn w).val` belongs to `Dynamics.horseshoeRepeller` and visits
$I_{w_k}$ at each step $k : \mathrm{Fin}\,n$. -/
theorem IsHorseshoePair.periodicWordEmbedding_mem_piece {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsHorseshoePair f a₀ b₀ a₁ b₁) (hf : Continuous f) {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → Fin 2) :
    (h.periodicWordEmbedding hf hn w).val ∈ horseshoeRepeller f a₀ b₀ a₁ b₁ ∧
      ∀ k : Fin n,
        (f^[k.val]) (h.periodicWordEmbedding hf hn w).val ∈
          horseshoePiece a₀ b₀ a₁ b₁ (w k) := by
  have hspec := Classical.choose_spec (h.exists_isPeriodicPt_for_word hf hn w)
  exact ⟨hspec.1, hspec.2.2⟩

private def minimalPeriodBinaryWord (n : ℕ) : ℕ → Fin 2 :=
  fun k ↦ if k % n = 0 then 0 else 1

private lemma minimalPeriod_minimalPeriodBinaryWord {n : ℕ} (hn : 1 ≤ n) :
    minimalPeriod oneSidedShift (minimalPeriodBinaryWord n) = n := by
  have hper : IsPeriodicPt oneSidedShift n (minimalPeriodBinaryWord n) := by
    rw [isPeriodicPt_oneSidedShift_iff]
    intro k
    simp [minimalPeriodBinaryWord, Nat.add_mod_right]
  refine Nat.le_antisymm (hper.minimalPeriod_le hn) ?_
  by_contra! hlt
  have hpos : 0 < minimalPeriod oneSidedShift (minimalPeriodBinaryWord n) :=
    hper.minimalPeriod_pos hn
  have hper_m := isPeriodicPt_minimalPeriod oneSidedShift (minimalPeriodBinaryWord n)
  have hm0 := isPeriodicPt_oneSidedShift_iff.mp hper_m 0
  simp only [zero_add, minimalPeriodBinaryWord] at hm0
  have hmod : minimalPeriod oneSidedShift (minimalPeriodBinaryWord n) % n ≠ 0 := by
    rw [Nat.mod_eq_of_lt hlt]
    exact hpos.ne'
  simp [hmod] at hm0

/-- **All positive minimal periods for topological horseshoes**: for a continuous map
$f : \mathbb{R} \to \mathbb{R}$ and a topological horseshoe pair $([a_0, b_0], [a_1, b_1])$, $f$
possesses a periodic point $z \in [a_0, b_0] \cup [a_1, b_1]$ of minimal period $n$ for every
integer $n \ge 1$. -/
theorem IsHorseshoePair.exists_minimalPeriod_eq {f : ℝ → ℝ} {a₀ b₀ a₁ b₁ : ℝ}
    (h : IsHorseshoePair f a₀ b₀ a₁ b₁) (hf : Continuous f) {n : ℕ} (hn : 1 ≤ n) :
    ∃ z ∈ Icc a₀ b₀ ∪ Icc a₁ b₁, minimalPeriod f z = n := by
  obtain ⟨z, _, hz_min, hz_itin⟩ :=
    exists_minimalPeriod_and_hasInfiniteItinerary_of_isMarkovAdmissible
      hn h.isSemiHorseshoePair.isNondegenerateIntervalFamily
      h.isPairwiseDisjointIntervalFamily hf h.isSemiHorseshoePair.isMarkovCoveringRel_top
      (isMarkovAdmissible_iff.mpr fun _ ↦ trivial)
      (minimalPeriod_minimalPeriodBinaryWord hn)
  exact ⟨z, horseshoeRepeller_subset_union f a₀ b₀ a₁ b₁
    (mem_horseshoeRepeller_of_hasInfiniteItinerary hz_itin), hz_min⟩

end HorseshoeCodingAndPeriods

section Witnesses

private noncomputable def horseshoeWitnessMap (x : ℝ) : ℝ := 9 / 2 - 3 * |x - 3 / 2|

private lemma continuous_horseshoeWitnessMap : Continuous horseshoeWitnessMap := by
  unfold horseshoeWitnessMap
  fun_prop

private lemma strictMonoOn_horseshoeWitnessMap_left :
    StrictMonoOn horseshoeWitnessMap (Icc 0 1) := by
  rintro x ⟨_, hx1⟩ y ⟨_, hy1⟩ hxy
  have hx_abs : |x - 3 / 2| = -(x - 3 / 2) := abs_of_nonpos (by linarith)
  have hy_abs : |y - 3 / 2| = -(y - 3 / 2) := abs_of_nonpos (by linarith)
  simp only [horseshoeWitnessMap, hx_abs, hy_abs]
  linarith

private lemma strictAntiOn_horseshoeWitnessMap_right :
    StrictAntiOn horseshoeWitnessMap (Icc 2 3) := by
  rintro x ⟨hx2, _⟩ y ⟨hy2, _⟩ hxy
  have hx_abs : |x - 3 / 2| = x - 3 / 2 := abs_of_nonneg (by linarith)
  have hy_abs : |y - 3 / 2| = y - 3 / 2 := abs_of_nonneg (by linarith)
  simp only [horseshoeWitnessMap, hx_abs, hy_abs]
  linarith

private lemma isStrictMonoFullBranch_horseshoeWitnessMap :
    IsStrictMonoFullBranch horseshoeWitnessMap 0 1 0 3 :=
  ⟨by norm_num, by norm_num, continuous_horseshoeWitnessMap.continuousOn,
    strictMonoOn_horseshoeWitnessMap_left,
    by norm_num [horseshoeWitnessMap], by norm_num [horseshoeWitnessMap]⟩

private lemma isStrictAntiFullBranch_horseshoeWitnessMap :
    IsStrictAntiFullBranch horseshoeWitnessMap 2 3 0 3 :=
  ⟨by norm_num, by norm_num, continuous_horseshoeWitnessMap.continuousOn,
    strictAntiOn_horseshoeWitnessMap_right,
    by norm_num [horseshoeWitnessMap], by norm_num [horseshoeWitnessMap]⟩

/-- Non-vacuity and separation witnesses on $\mathbb{R}$ for strictly monotone increasing, strictly
monotone decreasing, and topological full branches. -/
theorem exists_fullBranch_witnesses_real :
    (∃ f : ℝ → ℝ, IsStrictMonoFullBranch f 0 1 0 3 ∧ IsStrictAntiFullBranch f 2 3 0 3) ∧
    (∃ f : ℝ → ℝ, IsTopologicalFullBranch f 0 3 0 3 ∧
      ¬ IsStrictMonoFullBranch f 0 3 0 3 ∧ ¬ IsStrictAntiFullBranch f 0 3 0 3) ∧
    (∃ g : ℝ → ℝ, ¬ IsTopologicalFullBranch g 0 1 0 3) := by
  refine ⟨⟨horseshoeWitnessMap, isStrictMonoFullBranch_horseshoeWitnessMap,
      isStrictAntiFullBranch_horseshoeWitnessMap⟩,
    ⟨horseshoeWitnessMap, ?_, ?_, ?_⟩,
    ⟨fun _ ↦ 0, ?_⟩⟩
  · refine ⟨by norm_num, by norm_num, continuous_horseshoeWitnessMap.continuousOn, ?_⟩
    exact (isStrictMonoFullBranch_horseshoeWitnessMap.isTopologicalFullBranch.2.2.2).mono
      (Icc_subset_Icc (by norm_num) (by norm_num)) Subset.rfl
  · intro h
    have hfb := h.2.2.2.2.2
    norm_num [horseshoeWitnessMap] at hfb
  · intro h
    have hfa := h.2.2.2.2.1
    norm_num [horseshoeWitnessMap] at hfa
  · intro h
    obtain ⟨x, _, hgx⟩ := coversInterval_iff.mp h.2.2.2 3 (by norm_num)
    linarith

/-- Non-vacuity and separation witnesses on $\mathbb{R}$ for topological horseshoe pairs,
semi-horseshoe covering pairs, and invariant repellers. -/
theorem exists_horseshoePair_and_not_horseshoePair_real :
    (∃ f : ℝ → ℝ, Continuous f ∧ IsHorseshoePair f 0 1 2 3 ∧
      (horseshoeRepeller f 0 1 2 3).Nonempty) ∧
    (∃ f : ℝ → ℝ, Continuous f ∧ IsSemiHorseshoePair f 0 (3 / 2) (3 / 2) 3 ∧
      ¬ IsHorseshoePair f 0 (3 / 2) (3 / 2) 3) ∧
    (∃ g : ℝ → ℝ, ¬ IsSemiHorseshoePair g 0 1 2 3) := by
  have hcov0 : CoversInterval horseshoeWitnessMap (Icc 0 1) (Icc 0 3) :=
    isStrictMonoFullBranch_horseshoeWitnessMap.isTopologicalFullBranch.2.2.2
  have hcov1 : CoversInterval horseshoeWitnessMap (Icc 2 3) (Icc 0 3) :=
    isStrictAntiFullBranch_horseshoeWitnessMap.isTopologicalFullBranch.2.2.2
  have hsemi0123 : IsSemiHorseshoePair horseshoeWitnessMap 0 1 2 3 :=
    ⟨by norm_num, by norm_num,
      hcov0.mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num)),
      hcov0.mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num)),
      hcov1.mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num)),
      hcov1.mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))⟩
  have hdisj0123 : Disjoint (Icc (0 : ℝ) 1) (Icc 2 3) := by
    rw [Set.disjoint_left]
    intro x hx0 hx1
    linarith [hx0.2, hx1.1]
  have hhorse : IsHorseshoePair horseshoeWitnessMap 0 1 2 3 := ⟨hsemi0123, hdisj0123⟩
  refine ⟨⟨horseshoeWitnessMap, continuous_horseshoeWitnessMap, hhorse, ?_⟩,
    ⟨horseshoeWitnessMap, continuous_horseshoeWitnessMap, ?_, ?_⟩,
    ⟨fun _ ↦ 0, ?_⟩⟩
  · obtain ⟨x, _, hx_itin⟩ := hhorse.exists_hasInfiniteItinerary
      continuous_horseshoeWitnessMap (fun _ ↦ 0)
    exact ⟨x, mem_horseshoeRepeller_of_hasInfiniteItinerary hx_itin⟩
  · have hcovL : CoversInterval horseshoeWitnessMap (Icc 0 (3 / 2)) (Icc 0 (9 / 2)) :=
      coversInterval_Icc_of_le_of_le (by norm_num)
        continuous_horseshoeWitnessMap.continuousOn
        (by norm_num [horseshoeWitnessMap]) (by norm_num [horseshoeWitnessMap])
    have hcovR : CoversInterval horseshoeWitnessMap (Icc (3 / 2) 3) (Icc 0 (9 / 2)) :=
      coversInterval_Icc_of_ge_of_le (by norm_num)
        continuous_horseshoeWitnessMap.continuousOn
        (by norm_num [horseshoeWitnessMap]) (by norm_num [horseshoeWitnessMap])
    exact ⟨by norm_num, by norm_num,
      hcovL.mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num)),
      hcovL.mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num)),
      hcovR.mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num)),
      hcovR.mono Subset.rfl (Icc_subset_Icc (by norm_num) (by norm_num))⟩
  · intro hh
    exact Set.disjoint_left.mp hh.2
      (by norm_num : (3 / 2 : ℝ) ∈ Icc 0 (3 / 2))
      (by norm_num : (3 / 2 : ℝ) ∈ Icc (3 / 2) 3)
  · intro hg
    obtain ⟨x, _, hgx⟩ := coversInterval_iff.mp hg.2.2.2.1 2 (by norm_num)
    linarith

end Witnesses

end Dynamics
