module

public import Mathlib.Basic.NNReal.Defs
public import PaperLib.Topology.UniformSpace.LimitSpace.CauchyStructure

import Mathlib.Basic.NNReal.Basic

/-!
# Distance and Subsequence Cauchy Structures

This module develops Cauchy structures defined via $Y$-valued distance functions
(`PaperLib.LimitSpace.IsYDistance`, `PaperLib.LimitSpace.distanceCauchyStructure`) and via
order-valued finite-tuple functionals (`PaperLib.LimitSpace.subsequenceCauchyStructure`,
`PaperLib.LimitSpace.distanceSubsequenceCauchyStructure`). It proves that all three families form
sequential Cauchy structures, establishes the strong Cauchy property for
`PaperLib.LimitSpace.distanceCauchyStructure` under constant-limit injectivity, establishes the
$\mathfrak{C}_d\Lim$ limit equalities, and provides the canonical additive functional on
$\mathbb{R}_{\ge 0}$.

## Main definitions

- `PaperLib.LimitSpace.IsYDistance`, `PaperLib.LimitSpace.distanceCauchyStructure`: $Y$-valued
  distance functions and their Cauchy structures $\mathfrak{C}_d$.
- `PaperLib.LimitSpace.singletonList`, `PaperLib.LimitSpace.consList`,
  `PaperLib.LimitSpace.snocList`, `PaperLib.LimitSpace.prefixList`,
  `PaperLib.LimitSpace.HasTailDrop`, `PaperLib.LimitSpace.IsCoordMonotone`: nonempty finite-tuple
  operations, tail-drop inequality, and coordinatewise monotonicity.
- `PaperLib.LimitSpace.subsequenceCauchyStructure`, `PaperLib.LimitSpace.stepDist`,
  `PaperLib.LimitSpace.distanceSubsequenceCauchyStructure`: Cauchy structures $\mathfrak{C}_\psi$
  and $\mathfrak{C}_{\psi, d}$.
- `PaperLib.LimitSpace.realSumNonemptyList`: additive functional
  $\psi(y_0, \ldots, y_n) = \sum_{k=0}^n y_k$ on nonempty lists of nonnegative reals.

## Main results

- `PaperLib.LimitSpace.isCauchyStructure_distanceCauchyStructure`,
  `PaperLib.LimitSpace.isStrongCauchyStructure_distanceCauchyStructure`,
  `PaperLib.LimitSpace.cauchyLim_distanceCauchyStructure_subset`: Cauchy, strong Cauchy, and
  limit-equality theorems for $\mathfrak{C}_d$.
- `PaperLib.LimitSpace.isCauchyStructure_subsequenceCauchyStructure`,
  `PaperLib.LimitSpace.isCauchyStructure_distanceSubsequenceCauchyStructure`: Cauchy-structure
  theorems for $\mathfrak{C}_\psi$ and $\mathfrak{C}_{\psi, d}$.
- `PaperLib.LimitSpace.hasTailDrop_realSumNonemptyList`,
  `PaperLib.LimitSpace.isCoordMonotone_realSumNonemptyList`,
  `PaperLib.LimitSpace.realSumNonemptyList_append`: properties of the additive functional on
  $\mathbb{R}_{\ge 0}$.

## References

- R. Beattie and H.-P. Butzmann, *Convergence Structures and Applications to Functional Analysis*,
  Springer, Dordrecht, 2002, doi:10.1007/978-94-015-9942-9.
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  Cambridge, 1990, doi:10.1017/cbo9780511526152.
-/

public section

open Filter Set

namespace PaperLib.LimitSpace

/-! ### Cauchy Structures Defined by $Y$-Valued Distances -/

section DistanceCauchy

variable {X Y : Type*}

/-- A mapping $d : X \times X \to Y$ is a *$Y$-valued distance* if
$d(x, y) = d(y, x) = d(x, x) = d(y, y) \implies x = y$ for all $x, y \in X$. -/
def IsYDistance (d : X → X → Y) : Prop :=
  ∀ x y : X, d x y = d y x → d y x = d x x → d x x = d y y → x = y

/-- Definitional unfolding of `PaperLib.LimitSpace.IsYDistance`. -/
lemma isYDistance_def (d : X → X → Y) :
    IsYDistance d = ∀ x y : X, d x y = d y x → d y x = d x x → d x x = d y y → x = y := by
  rfl

/-- Characterization of `PaperLib.LimitSpace.IsYDistance`. -/
lemma isYDistance_iff (d : X → X → Y) :
    IsYDistance d ↔
      ∀ x y : X, d x y = d y x ∧ d y x = d x x ∧ d x x = d y y → x = y := by
  simp [IsYDistance, and_imp]

/-- Equality inference from a $Y$-valued distance. -/
lemma IsYDistance.eq_of_eq {d : X → X → Y} (hd : IsYDistance d) {x y : X}
    (h1 : d x y = d y x) (h2 : d y x = d x x) (h3 : d x x = d y y) :
    x = y :=
  hd x y h1 h2 h3

/-- The distance Cauchy structure $\mathfrak{C}_d$ associated to a $\Lim$-space $(Y, \Lim_Y)$ and
a mapping $d : X \times X \to Y$. -/
def distanceCauchyStructure (L_Y : LimSpace Y) (d : X → X → Y) : Set (ℕ → X) :=
  {x : ℕ → X |
    ∀ m n : ℕ → ℕ,
      Filter.Tendsto m Filter.atTop Filter.atTop →
      Filter.Tendsto n Filter.atTop Filter.atTop →
        (fun k ↦ d (x (m k)) (x (n k))) ∈ L_Y.convergent ∧
        ∀ m' n' : ℕ → ℕ,
          Filter.Tendsto m' Filter.atTop Filter.atTop →
          Filter.Tendsto n' Filter.atTop Filter.atTop →
            L_Y.lim (fun k ↦ d (x (m k)) (x (n k))) =
              L_Y.lim (fun k ↦ d (x (m' k)) (x (n' k)))}

/-- Definitional unfolding of `PaperLib.LimitSpace.distanceCauchyStructure`. -/
lemma distanceCauchyStructure_def (L_Y : LimSpace Y) (d : X → X → Y) :
    distanceCauchyStructure L_Y d =
      {x : ℕ → X |
        ∀ m n : ℕ → ℕ,
          Filter.Tendsto m Filter.atTop Filter.atTop →
          Filter.Tendsto n Filter.atTop Filter.atTop →
            (fun k ↦ d (x (m k)) (x (n k))) ∈ L_Y.convergent ∧
            ∀ m' n' : ℕ → ℕ,
              Filter.Tendsto m' Filter.atTop Filter.atTop →
              Filter.Tendsto n' Filter.atTop Filter.atTop →
                L_Y.lim (fun k ↦ d (x (m k)) (x (n k))) =
                  L_Y.lim (fun k ↦ d (x (m' k)) (x (n' k)))} := by
  rfl

/-- Membership characterization for `PaperLib.LimitSpace.distanceCauchyStructure`. -/
@[grind =]
lemma mem_distanceCauchyStructure_iff (L_Y : LimSpace Y) (d : X → X → Y) (x : ℕ → X) :
    x ∈ distanceCauchyStructure L_Y d ↔
      ∀ m n : ℕ → ℕ,
        Filter.Tendsto m Filter.atTop Filter.atTop →
        Filter.Tendsto n Filter.atTop Filter.atTop →
          (fun k ↦ d (x (m k)) (x (n k))) ∈ L_Y.convergent ∧
          ∀ m' n' : ℕ → ℕ,
            Filter.Tendsto m' Filter.atTop Filter.atTop →
            Filter.Tendsto n' Filter.atTop Filter.atTop →
              L_Y.lim (fun k ↦ d (x (m k)) (x (n k))) =
                L_Y.lim (fun k ↦ d (x (m' k)) (x (n' k))) :=
  Iff.rfl

private lemma tendsto_add_one_comp {m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun k ↦ m k + 1) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop] at hm ⊢
  intro b
  rcases hm b with ⟨N, hN⟩
  exact ⟨N, fun k hk ↦ Nat.le_succ_of_le (hN k hk)⟩

/-- For any $\Lim$-space $(Y, \Lim_Y)$ and map $d : X \times X \to Y$, $\mathfrak{C}_d$ is a
Cauchy structure. -/
lemma isCauchyStructure_distanceCauchyStructure (L_Y : LimSpace Y) (d : X → X → Y) :
    IsCauchyStructure (distanceCauchyStructure L_Y d) := by
  rw [isCauchyStructure_iff]
  intro x hx m n hm hn
  rcases hx (fun k ↦ m k + 1) (fun k ↦ n k + 1)
    (tendsto_add_one_comp hm) (tendsto_add_one_comp hn) with ⟨hconv, heq⟩
  refine ⟨hconv, fun m' n' hm' hn' ↦ ?_⟩
  exact heq (fun k ↦ m' k + 1) (fun k ↦ n' k + 1)
    (tendsto_add_one_comp hm') (tendsto_add_one_comp hn')

/-- If $d$ is a $Y$-valued distance, every constant sequence in $Y$ is convergent, and
$\Lim_Y\langle \alpha \rangle = \Lim_Y\langle \beta \rangle \implies \alpha = \beta$, then
$\mathfrak{C}_d$ is a strong Cauchy structure. -/
lemma isStrongCauchyStructure_distanceCauchyStructure (L_Y : LimSpace Y) (d : X → X → Y)
    (hd : IsYDistance d)
    (hconst : ∀ a : Y, constSeq a ∈ L_Y.convergent)
    (hinj : ∀ a b : Y, L_Y.lim (constSeq a) = L_Y.lim (constSeq b) → a = b) :
    IsStrongCauchyStructure (distanceCauchyStructure L_Y d) := by
  rw [isStrongCauchyStructure_iff]
  refine ⟨isCauchyStructure_distanceCauchyStructure L_Y d, ?_, ?_⟩
  · intro x m n _ _
    have hcx : (fun k : ℕ ↦ d (constSeq x (m k)) (constSeq x (n k))) = constSeq (d x x) := by
      ext k
      simp
    refine ⟨hcx.symm ▸ hconst (d x x), fun m' n' _ _ ↦ ?_⟩
    simp
  · intro n z hz
    let p : ℕ → ℕ := fun k ↦ k * (n + 1)
    let q : ℕ → ℕ := fun k ↦ k * (n + 1) + n
    have hp : Filter.Tendsto p Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun k hk ↦ le_trans hk (Nat.le_mul_of_pos_right k (Nat.succ_pos n))⟩
    have hq : Filter.Tendsto q Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun k hk ↦
        le_trans hk (le_trans (Nat.le_mul_of_pos_right k (Nat.succ_pos n)) (Nat.le_add_right _ n))⟩
    have hzp : ∀ k : ℕ, periodicSeq z (p k) = z 0 := by
      intro k
      simp [p, periodicSeq_apply, Nat.mul_mod_left]
    have hzq : ∀ k : ℕ, periodicSeq z (q k) = z ⟨n, Nat.lt_succ_self n⟩ := by
      intro k
      have hmod : (k * (n + 1) + n) % (n + 1) = n := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
      simp [q, periodicSeq_apply, hmod]
    have hconst_eq : ∀ y : Y, (fun _ : ℕ ↦ y) = constSeq y := fun y ↦ by ext; simp
    have h12 :
        L_Y.lim (constSeq (d (z 0) (z ⟨n, Nat.lt_succ_self n⟩))) =
          L_Y.lim (constSeq (d (z ⟨n, Nat.lt_succ_self n⟩) (z 0))) := by
      have h := (hz p q hp hq).2 q p hq hp
      simpa only [hzp, hzq, hconst_eq] using h
    have h23 :
        L_Y.lim (constSeq (d (z ⟨n, Nat.lt_succ_self n⟩) (z 0))) =
          L_Y.lim (constSeq (d (z 0) (z 0))) := by
      have h := (hz q p hq hp).2 p p hp hp
      simpa only [hzp, hzq, hconst_eq] using h
    have h34 :
        L_Y.lim (constSeq (d (z 0) (z 0))) =
          L_Y.lim (constSeq (d (z ⟨n, Nat.lt_succ_self n⟩) (z ⟨n, Nat.lt_succ_self n⟩))) := by
      have h := (hz p p hp hp).2 q q hq hq
      simpa only [hzp, hzq, hconst_eq] using h
    exact hd.eq_of_eq (hinj _ _ h12) (hinj _ _ h23) (hinj _ _ h34)

/-- For any sequence $\{x_n\}$ and any $a \in \mathfrak{C}_d\Lim\{x_n\}$, the limits of
$\{d(x_{m_k}, a)\}$, $\{d(a, x_{n_k})\}$, $\{d(x_{n_k}, x_{m_k})\}$, and $\langle d(a, a) \rangle$
coincide for all $\{m_k\}, \{n_k\} \in \mathfrak{N}$. -/
lemma cauchyLim_distanceCauchyStructure_subset (L_Y : LimSpace Y) (d : X → X → Y)
    {x : ℕ → X} {a : X} (ha : a ∈ cauchyLim (distanceCauchyStructure L_Y d) x)
    (m n : ℕ → ℕ)
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) :
    L_Y.lim (fun k ↦ d (x (m k)) a) = L_Y.lim (fun k ↦ d a (x (n k))) ∧
      L_Y.lim (fun k ↦ d a (x (n k))) = L_Y.lim (fun k ↦ d (x (n k)) (x (m k))) ∧
      L_Y.lim (fun k ↦ d (x (n k)) (x (m k))) = L_Y.lim (constSeq (d a a)) := by
  rw [mem_cauchyLim_iff, mem_distanceCauchyStructure_iff] at ha
  have hm' : Filter.Tendsto (fun k ↦ 2 * m k + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hm ⊢
    intro b
    rcases hm b with ⟨N, hN⟩
    exact ⟨N, fun k hk ↦ by have := hN k hk; omega⟩
  have hn' : Filter.Tendsto (fun k ↦ 2 * n k + 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hn ⊢
    intro b
    rcases hn b with ⟨N, hN⟩
    exact ⟨N, fun k hk ↦ by have := hN k hk; omega⟩
  have hev : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b, fun k hk ↦ by omega⟩
  have h1 := (ha (fun k ↦ 2 * m k + 1) (fun k ↦ 2 * k) hm' hev).2
    (fun k ↦ 2 * k) (fun k ↦ 2 * n k + 1) hev hn'
  have h2 := (ha (fun k ↦ 2 * k) (fun k ↦ 2 * n k + 1) hev hn').2
    (fun k ↦ 2 * n k + 1) (fun k ↦ 2 * m k + 1) hn' hm'
  have h3 := (ha (fun k ↦ 2 * n k + 1) (fun k ↦ 2 * m k + 1) hn' hm').2
    (fun k ↦ 2 * k) (fun k ↦ 2 * k) hev hev
  have hconst_eq : (fun _ : ℕ ↦ d a a) = constSeq (d a a) := by ext; simp
  simp only [altSeq_two_mul_add_one, altSeq_two_mul, constSeq_apply, hconst_eq] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end DistanceCauchy

/-! ### Nonempty Finite Tuples and Subsequence Cauchy Structures -/

section SubsequenceCauchy

variable {X Y : Type*}

/-- Construct a nonempty list from a single element. -/
def singletonList (x : X) : {l : List X // l ≠ []} :=
  ⟨[x], List.cons_ne_nil x []⟩

@[simp]
lemma singletonList_val (x : X) : (singletonList x).1 = [x] := by
  rfl

/-- Prepend an element to a nonempty list. -/
def consList (x : X) (l : {l : List X // l ≠ []}) : {l : List X // l ≠ []} :=
  ⟨x :: l.1, List.cons_ne_nil x l.1⟩

@[simp]
lemma consList_val (x : X) (l : {l : List X // l ≠ []}) :
    (consList x l).1 = x :: l.1 := by
  rfl

/-- Append an element to the end of a nonempty list. -/
def snocList (l : {l : List X // l ≠ []}) (x : X) : {l : List X // l ≠ []} :=
  ⟨l.1 ++ [x], List.append_ne_nil_of_right_ne_nil l.1 (List.cons_ne_nil x [])⟩

@[simp]
lemma snocList_val (l : {l : List X // l ≠ []}) (x : X) :
    (snocList l x).1 = l.1 ++ [x] := by
  rfl

/-- Associativity of prepending and appending on nonempty lists. -/
lemma consList_snocList (a : X) (l : {l : List X // l ≠ []}) (b : X) :
    consList a (snocList l b) = snocList (consList a l) b := by
  ext
  simp [List.cons_append]

/-- The nonempty prefix $[x_0, \ldots, x_n]$ of a sequence $x : \mathbb{N} \to X$. -/
def prefixList (x : ℕ → X) : ℕ → {l : List X // l ≠ []}
  | 0 => singletonList (x 0)
  | n + 1 => snocList (prefixList x n) (x (n + 1))

@[simp]
lemma prefixList_zero (x : ℕ → X) :
    prefixList x 0 = singletonList (x 0) := by
  rfl

@[simp]
lemma prefixList_succ (x : ℕ → X) (n : ℕ) :
    prefixList x (n + 1) = snocList (prefixList x n) (x (n + 1)) := by
  rfl

/-- Shifting a sequence prepends $x_0$ to the prefix of the shifted sequence. -/
lemma prefixList_succ_eq_consList (x : ℕ → X) (n : ℕ) :
    prefixList x (n + 1) = consList (x 0) (prefixList (fun k ↦ x (k + 1)) n) := by
  induction n with
  | zero =>
    ext
    simp
  | succ n ih =>
    rw [prefixList_succ, ih, ← consList_snocList]
    rfl

private lemma forall₂_snoc {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h : List.Forall₂ R l₁ l₂) {a b : α} (hab : R a b) :
    List.Forall₂ R (l₁ ++ [a]) (l₂ ++ [b]) := by
  induction h with
  | nil => exact List.Forall₂.cons hab List.Forall₂.nil
  | cons hxy _ ih => exact List.Forall₂.cons hxy ih

/-- Coordinatewise monotonicity on prefixes of two pointwise-ordered sequences. -/
lemma forall₂_prefixList [Preorder X] {x y : ℕ → X} (hxy : ∀ k : ℕ, x k ≤ y k) (n : ℕ) :
    List.Forall₂ (· ≤ ·) (prefixList x n).1 (prefixList y n).1 := by
  induction n with
  | zero =>
    simp [hxy 0]
  | succ n ih =>
    simp only [prefixList_succ, snocList_val]
    exact forall₂_snoc ih (hxy (n + 1))

/-- The tail-drop monotonicity property $\psi(y_1, \ldots, y_n) \le \psi(y_0, y_1, \ldots, y_n)$
for a functional $\psi$ on nonempty finite tuples. -/
def HasTailDrop [Preorder Y] (ψ : {l : List X // l ≠ []} → Y) : Prop :=
  ∀ (x : X) (l : {l : List X // l ≠ []}), ψ l ≤ ψ (consList x l)

/-- Definitional unfolding of `PaperLib.LimitSpace.HasTailDrop`. -/
lemma hasTailDrop_def [Preorder Y] (ψ : {l : List X // l ≠ []} → Y) :
    HasTailDrop ψ = ∀ (x : X) (l : {l : List X // l ≠ []}), ψ l ≤ ψ (consList x l) := by
  rfl

/-- Coordinatewise monotonicity of a functional $\psi$ on nonempty finite tuples. -/
def IsCoordMonotone [Preorder X] [Preorder Y] (ψ : {l : List X // l ≠ []} → Y) : Prop :=
  ∀ (l₁ l₂ : {l : List X // l ≠ []}), List.Forall₂ (· ≤ ·) l₁.1 l₂.1 → ψ l₁ ≤ ψ l₂

/-- Definitional unfolding of `PaperLib.LimitSpace.IsCoordMonotone`. -/
lemma isCoordMonotone_def [Preorder X] [Preorder Y] (ψ : {l : List X // l ≠ []} → Y) :
    IsCoordMonotone ψ =
      ∀ (l₁ l₂ : {l : List X // l ≠ []}), List.Forall₂ (· ≤ ·) l₁.1 l₂.1 → ψ l₁ ≤ ψ l₂ := by
  rfl

/-- The subsequence Cauchy structure $\mathfrak{C}_\psi$ consisting of sequences whose prefixes
have $\psi$-values bounded above in $Y$. -/
def subsequenceCauchyStructure [Preorder Y] (ψ : {l : List X // l ≠ []} → Y) : Set (ℕ → X) :=
  {x : ℕ → X | ∃ α : Y, ∀ n : ℕ, ψ (prefixList x n) ≤ α}

/-- Definitional unfolding of `PaperLib.LimitSpace.subsequenceCauchyStructure`. -/
lemma subsequenceCauchyStructure_def [Preorder Y] (ψ : {l : List X // l ≠ []} → Y) :
    subsequenceCauchyStructure ψ = {x : ℕ → X | ∃ α : Y, ∀ n : ℕ, ψ (prefixList x n) ≤ α} := by
  rfl

/-- Membership characterization for `PaperLib.LimitSpace.subsequenceCauchyStructure`. -/
@[grind =]
lemma mem_subsequenceCauchyStructure_iff [Preorder Y]
    (ψ : {l : List X // l ≠ []} → Y) (x : ℕ → X) :
    x ∈ subsequenceCauchyStructure ψ ↔ ∃ α : Y, ∀ n : ℕ, ψ (prefixList x n) ≤ α :=
  Iff.rfl

/-- When $\psi$ satisfies `PaperLib.LimitSpace.HasTailDrop`, $\mathfrak{C}_\psi$ is a Cauchy
structure. -/
lemma isCauchyStructure_subsequenceCauchyStructure [Preorder Y]
    {ψ : {l : List X // l ≠ []} → Y} (hψ : HasTailDrop ψ) :
    IsCauchyStructure (subsequenceCauchyStructure ψ) := by
  rw [isCauchyStructure_iff]
  rintro x ⟨α, hα⟩
  refine ⟨α, fun n ↦ ?_⟩
  have h1 := hψ (x 0) (prefixList (fun k ↦ x (k + 1)) n)
  rw [← prefixList_succ_eq_consList] at h1
  exact h1.trans (hα (n + 1))

/-- The consecutive-distance sequence $\{d(x_k, x_{k+1})\}_{k \in \mathbb{N}}$. -/
def stepDist (d : X → X → Y) (x : ℕ → X) : ℕ → Y :=
  fun k ↦ d (x k) (x (k + 1))

@[simp]
lemma stepDist_apply (d : X → X → Y) (x : ℕ → X) (k : ℕ) :
    stepDist d x k = d (x k) (x (k + 1)) := by
  rfl

@[simp]
lemma stepDist_shift (d : X → X → Y) (x : ℕ → X) :
    stepDist d (fun k ↦ x (k + 1)) = fun k ↦ stepDist d x (k + 1) := by
  rfl

/-- The subsequence-distance Cauchy structure $\mathfrak{C}_{\psi, d}$. -/
def distanceSubsequenceCauchyStructure [Preorder Y]
    (ψ : {l : List Y // l ≠ []} → Y) (d : X → X → Y) : Set (ℕ → X) :=
  {x : ℕ → X | stepDist d x ∈ subsequenceCauchyStructure ψ}

/-- Definitional unfolding of `PaperLib.LimitSpace.distanceSubsequenceCauchyStructure`. -/
lemma distanceSubsequenceCauchyStructure_def [Preorder Y]
    (ψ : {l : List Y // l ≠ []} → Y) (d : X → X → Y) :
    distanceSubsequenceCauchyStructure ψ d =
      {x : ℕ → X | stepDist d x ∈ subsequenceCauchyStructure ψ} := by
  rfl

/-- Membership characterization for `PaperLib.LimitSpace.distanceSubsequenceCauchyStructure`. -/
@[grind =]
lemma mem_distanceSubsequenceCauchyStructure_iff [Preorder Y]
    (ψ : {l : List Y // l ≠ []} → Y) (d : X → X → Y) (x : ℕ → X) :
    x ∈ distanceSubsequenceCauchyStructure ψ d ↔
      ∃ α : Y, ∀ n : ℕ, ψ (prefixList (stepDist d x) n) ≤ α :=
  Iff.rfl

/-- When $\psi$ satisfies `PaperLib.LimitSpace.HasTailDrop`, $\mathfrak{C}_{\psi, d}$ is a Cauchy
structure. -/
lemma isCauchyStructure_distanceSubsequenceCauchyStructure [Preorder Y]
    {ψ : {l : List Y // l ≠ []} → Y} (hψ : HasTailDrop ψ) (d : X → X → Y) :
    IsCauchyStructure (distanceSubsequenceCauchyStructure ψ d) := by
  rw [isCauchyStructure_iff]
  intro x hx
  rw [mem_distanceSubsequenceCauchyStructure_iff] at hx ⊢
  rw [stepDist_shift]
  exact (isCauchyStructure_subsequenceCauchyStructure hψ).shift hx

/-- The canonical additive functional $\psi(y_0, \ldots, y_n) = \sum_{k=0}^n y_k$ on nonempty
tuples of nonnegative reals. -/
def realSumNonemptyList (l : {l : List NNReal // l ≠ []}) : NNReal :=
  l.1.sum

@[simp]
lemma realSumNonemptyList_apply (l : {l : List NNReal // l ≠ []}) :
    realSumNonemptyList l = l.1.sum := by
  rfl

/-- Tail-drop inequality for `realSumNonemptyList`. -/
lemma hasTailDrop_realSumNonemptyList :
    HasTailDrop realSumNonemptyList := by
  intro x l
  simp [realSumNonemptyList]

private lemma list_sum_le_of_forall₂ {xs ys : List NNReal}
    (h : List.Forall₂ (· ≤ ·) xs ys) :
    xs.sum ≤ ys.sum := by
  induction h with
  | nil => simp
  | cons hab _ ih => exact add_le_add hab ih

/-- Coordinatewise monotonicity for `realSumNonemptyList`. -/
lemma isCoordMonotone_realSumNonemptyList :
    IsCoordMonotone realSumNonemptyList :=
  fun _ _ h ↦ list_sum_le_of_forall₂ h

/-- Associativity of `realSumNonemptyList` under concatenation. -/
lemma realSumNonemptyList_append (l₁ l₂ : {l : List NNReal // l ≠ []}) :
    realSumNonemptyList ⟨l₁.1 ++ l₂.1, List.append_ne_nil_of_left_ne_nil l₁.2 l₂.1⟩ =
      realSumNonemptyList
        ⟨l₁.1 ++ [realSumNonemptyList l₂],
          List.append_ne_nil_of_left_ne_nil l₁.2 [realSumNonemptyList l₂]⟩ := by
  simp [realSumNonemptyList]

end SubsequenceCauchy

end PaperLib.LimitSpace
