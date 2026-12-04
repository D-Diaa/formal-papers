module

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Piecewise Monotone Interval Maps, Turning Points, and Lap Bounds

This module develops the order-theoretic and topological theory of closed lap subintervals of
finite monotone interval subdivisions (`Order.IsIntervalSubdivision`,
`Dynamics.partitionSubinterval`), piecewise monotone maps and lap bounds
(`Dynamics.IsMonotoneOnLaps`, `Dynamics.HasAtMostLaps`), turning points
(`Dynamics.IsTurningPointOn`), unimodal extrema, and the
submultiplicativity of lap bounds under composition and iteration for continuous interval maps on
$\mathbb{R}$.

## Main declarations

- `Dynamics.partitionSubinterval`, `Order.isIntervalSubdivision_zero_iff`,
  `Order.IsIntervalSubdivision.partitionSubinterval_subset_Icc`,
  `Order.IsIntervalSubdivision.iUnion_partitionSubinterval`,
  `Order.IsIntervalSubdivision.snoc`: closed lap subintervals $J_k(p) = [p_k, p_{k+1}]$ of an
  interval subdivision (`Order.IsIntervalSubdivision` from
  `PaperLib.Order.Interval.Subdivision`),
  zero-lap characterization, closed-cell covering, and right-endpoint extension.
- `Dynamics.IsMonotoneOnLaps`, `Dynamics.HasAtMostLaps`: monotonicity/antitonicity on each lap of a
  subdivision and the predicate that $f$ is piecewise monotone with at most $m$ laps on $[a, b]$.
- `Dynamics.IsTurningPointOn`: interior turning points $c \in (a, b)$ splitting $[a, b]$ into a
  monotone and an antitone lap (or vice versa).
- `Dynamics.hasAtMostLaps_one_iff`, `Dynamics.HasAtMostLaps.mono`,
  `Dynamics.monotoneOn_or_antitoneOn_comp`, `Dynamics.hasAtMostLaps_two_of_monotoneOn_antitoneOn`,
  `Dynamics.hasAtMostLaps_two_of_antitoneOn_monotoneOn`,
  `Dynamics.apply_le_of_monotoneOn_antitoneOn`, `Dynamics.le_apply_of_antitoneOn_monotoneOn`:
  closure properties, monotonicity in the lap bound, composition on monotone branches, and unimodal
  two-lap partitions and global extrema.
- `Dynamics.HasAtMostLaps.comp_real`, `Dynamics.HasAtMostLaps.iterate_real`: submultiplicativity of
  lap bounds ($m_1 m_2$ laps for $g \circ f$, $m^n$ laps for $f^n$) on $\mathbb{R}$.
- `Dynamics.not_isMonotoneOnLaps_abs_sub_half_unit`, `Dynamics.not_isTurningPointOn_id_unit`,
  `Dynamics.exists_not_isMonotoneOnLaps_and_not_isTurningPointOn`: concrete `[Nontrivial]` negative
  witnesses on $[0, 1] \subseteq \mathbb{R}$.
-/

@[expose] public section

namespace Dynamics

open Set Function

section Preorder

variable {α : Type*} [Preorder α]

/-- The $k$-th closed subinterval $J_k(p) := [p_k, p_{k+1}]$ of a tuple of partition nodes
$p : \mathrm{Fin}\,(m + 1) \to \alpha$. -/
def partitionSubinterval {m : ℕ} (p : Fin (m + 1) → α) (k : Fin m) : Set α :=
  Icc (p k.castSucc) (p k.succ)

/-- Definitional equality for `Dynamics.partitionSubinterval`. -/
theorem partitionSubinterval_def {m : ℕ} (p : Fin (m + 1) → α) (k : Fin m) :
    partitionSubinterval p k = Icc (p k.castSucc) (p k.succ) := rfl

/-- Membership characterization for `Dynamics.partitionSubinterval`. -/
@[simp, grind =]
theorem mem_partitionSubinterval_iff {m : ℕ} {p : Fin (m + 1) → α} {k : Fin m} {x : α} :
    x ∈ partitionSubinterval p k ↔ p k.castSucc ≤ x ∧ x ≤ p k.succ := Iff.rfl

end Preorder

end Dynamics

namespace Order

open Set

section Preorder

variable {α : Type*} [Preorder α]

/-- A tuple $p : \mathrm{Fin}\,1 \to \alpha$ is a size-$0$ interval subdivision of $[a, b]$ if and
only if $a = b$ and $p_0 = a$. -/
theorem isIntervalSubdivision_zero_iff {a b : α} {p : Fin 1 → α} :
    IsIntervalSubdivision p a b ↔ a = b ∧ p 0 = a := by
  rw [isIntervalSubdivision_iff]
  refine ⟨fun ⟨_, h0, h1⟩ ↦ ⟨h0.symm.trans h1, h0⟩, fun ⟨hab, h0⟩ ↦ ⟨?_, h0, ?_⟩⟩
  · intro i j _
    obtain rfl : i = j := (Fin.eq_zero i).trans (Fin.eq_zero j).symm
    exact le_rfl
  · simpa [Fin.last_zero] using h0.trans hab

/-- Every closed lap subinterval $J_k(p)$ of an interval subdivision of $[a, b]$ is contained in
$[a, b]$. -/
theorem IsIntervalSubdivision.partitionSubinterval_subset_Icc {a b : α} {m : ℕ}
    {p : Fin (m + 1) → α} (hp : IsIntervalSubdivision p a b) (k : Fin m) :
    Dynamics.partitionSubinterval p k ⊆ Icc a b :=
  Icc_subset_Icc (hp.mem_Icc k.castSucc).1 (hp.mem_Icc k.succ).2

/-- Appending a right endpoint $b \ge c$ to an interval subdivision of $[a, c]$ yields an interval
subdivision of $[a, b]$ of size $m + 1$. -/
theorem IsIntervalSubdivision.snoc {a c b : α} {m : ℕ} {p : Fin (m + 1) → α}
    (hp : IsIntervalSubdivision p a c) (hcb : c ≤ b) :
    IsIntervalSubdivision (Fin.snoc p b) a b := by
  rw [isIntervalSubdivision_iff]
  refine ⟨?_, ?_, by simp⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · intro hij
      obtain rfl : j = Fin.last (m + 1) := le_antisymm (Fin.le_last j) hij
      exact le_rfl
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · intro _
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact (hp.mem_Icc i₀).2.trans hcb
      · intro hij
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hp.monotone (Fin.castSucc_le_castSucc_iff.mp hij)
  · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hp.apply_zero]

end Preorder

section LinearOrder

variable {α : Type*} [LinearOrder α]

/-- Reformulation of `Order.IsIntervalSubdivision.iUnion_Icc_castSucc_succ` in terms of
`Dynamics.partitionSubinterval`: for $m \ge 1$, the union of the closed lap subintervals equals
$[a, b]$. -/
theorem IsIntervalSubdivision.iUnion_partitionSubinterval {a b : α} {m : ℕ} {p : Fin (m + 1) → α}
    (hp : IsIntervalSubdivision p a b) (hm : 1 ≤ m) :
    (⋃ k : Fin m, Dynamics.partitionSubinterval p k) = Icc a b :=
  hp.iUnion_Icc_castSucc_succ hm

end LinearOrder

end Order

namespace Dynamics

open Set Function Order

section PreorderLaps

variable {α : Type*} [Preorder α]

/-- A self-map $f : \alpha \to \alpha$ is monotone on each lap of a partition tuple
$p : \mathrm{Fin}\,(m + 1) \to \alpha$ if on every subinterval $J_k(p) = [p_k, p_{k+1}]$, $f$ is
either monotone or antitone. -/
def IsMonotoneOnLaps (f : α → α) {m : ℕ} (p : Fin (m + 1) → α) : Prop :=
  ∀ k : Fin m, MonotoneOn f (partitionSubinterval p k) ∨ AntitoneOn f (partitionSubinterval p k)

/-- Definitional equality for `Dynamics.IsMonotoneOnLaps`. -/
theorem isMonotoneOnLaps_def (f : α → α) {m : ℕ} (p : Fin (m + 1) → α) :
    IsMonotoneOnLaps f p =
      (∀ k : Fin m,
        MonotoneOn f (partitionSubinterval p k) ∨ AntitoneOn f (partitionSubinterval p k)) := rfl

/-- Characterization of `Dynamics.IsMonotoneOnLaps`. -/
@[simp, grind =]
theorem isMonotoneOnLaps_iff {f : α → α} {m : ℕ} {p : Fin (m + 1) → α} :
    IsMonotoneOnLaps f p ↔
      ∀ k : Fin m,
        MonotoneOn f (partitionSubinterval p k) ∨ AntitoneOn f (partitionSubinterval p k) :=
  Iff.rfl

/-- A self-map $f : \alpha \to \alpha$ is piecewise monotone with at most $m$ laps on $[a, b]$ if
there exists an interval subdivision $p$ of $[a, b]$ of size $m$ (`Order.IsIntervalSubdivision`)
such that $f$ is monotone on each lap of $p$. -/
def HasAtMostLaps (f : α → α) (a b : α) (m : ℕ) : Prop :=
  ∃ p : Fin (m + 1) → α, IsIntervalSubdivision p a b ∧ IsMonotoneOnLaps f p

/-- Definitional equality for `Dynamics.HasAtMostLaps`. -/
theorem hasAtMostLaps_def (f : α → α) (a b : α) (m : ℕ) :
    HasAtMostLaps f a b m =
      (∃ p : Fin (m + 1) → α, IsIntervalSubdivision p a b ∧ IsMonotoneOnLaps f p) := rfl

/-- Characterization of `Dynamics.HasAtMostLaps`. -/
@[simp, grind =]
theorem hasAtMostLaps_iff {f : α → α} {a b : α} {m : ℕ} :
    HasAtMostLaps f a b m ↔
      ∃ p : Fin (m + 1) → α, IsIntervalSubdivision p a b ∧ IsMonotoneOnLaps f p := Iff.rfl

/-- If $f$ is piecewise monotone with at most $m$ laps on $[a, b]$, then $a \le b$. -/
theorem HasAtMostLaps.le {f : α → α} {a b : α} {m : ℕ} (hf : HasAtMostLaps f a b m) : a ≤ b := by
  rcases hf with ⟨p, hp, _⟩
  exact hp.le

/-- A map $f$ has at most $0$ laps on $[a, b]$ if and only if $a = b$. -/
theorem hasAtMostLaps_zero_iff {f : α → α} {a b : α} :
    HasAtMostLaps f a b 0 ↔ a = b := by
  refine ⟨fun ⟨p, hp, _⟩ ↦ (isIntervalSubdivision_zero_iff.mp hp).1, fun hab ↦ ?_⟩
  exact ⟨fun _ ↦ a, isIntervalSubdivision_zero_iff.mpr ⟨hab, rfl⟩, fun k ↦ Fin.elim0 k⟩

/-- A point $c \in (a, b)$ is a turning point of $f : \alpha \to \alpha$ on $[a, b]$ (with
respect to splitting at $c$) if $f$ is monotone on $[a, c]$ and antitone on $[c, b]$, or antitone
on $[a, c]$ and monotone on $[c, b]$. -/
def IsTurningPointOn (f : α → α) (a b c : α) : Prop :=
  c ∈ Ioo a b ∧
    ((MonotoneOn f (Icc a c) ∧ AntitoneOn f (Icc c b)) ∨
      (AntitoneOn f (Icc a c) ∧ MonotoneOn f (Icc c b)))

/-- Definitional equality for `Dynamics.IsTurningPointOn`. -/
theorem isTurningPointOn_def (f : α → α) (a b c : α) :
    IsTurningPointOn f a b c =
      (c ∈ Ioo a b ∧
        ((MonotoneOn f (Icc a c) ∧ AntitoneOn f (Icc c b)) ∨
          (AntitoneOn f (Icc a c) ∧ MonotoneOn f (Icc c b)))) := rfl

/-- Characterization of `Dynamics.IsTurningPointOn`. -/
@[simp, grind =]
theorem isTurningPointOn_iff {f : α → α} {a b c : α} :
    IsTurningPointOn f a b c ↔
      c ∈ Ioo a b ∧
        ((MonotoneOn f (Icc a c) ∧ AntitoneOn f (Icc c b)) ∨
          (AntitoneOn f (Icc a c) ∧ MonotoneOn f (Icc c b))) := Iff.rfl

/-- Every turning point $c$ of $f$ on $[a, b]$ lies in the open interval $(a, b)$. -/
theorem IsTurningPointOn.mem_Ioo {f : α → α} {a b c : α}
    (h : IsTurningPointOn f a b c) : c ∈ Ioo a b := h.1

/-- **Single-lap characterization**: when $a \le b$, $f : \alpha \to \alpha$ is piecewise monotone
with at most $1$ lap on $[a, b]$ if and only if $f$ is monotone or antitone on $[a, b]$. -/
theorem hasAtMostLaps_one_iff {f : α → α} {a b : α} (hab : a ≤ b) :
    HasAtMostLaps f a b 1 ↔ MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b) := by
  refine ⟨fun ⟨p, hp, hmp⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hsub : partitionSubinterval p 0 = Icc a b := by
      change Icc (p 0) (p 1) = Icc a b
      rw [hp.apply_zero]
      have h1 : (1 : Fin 2) = Fin.last 1 := rfl
      rw [h1, hp.apply_last]
    simpa [hsub] using hmp 0
  · let p : Fin 2 → α := fun i ↦ if i = 0 then a else b
    have hp : IsIntervalSubdivision p a b := isIntervalSubdivision_two_iff.mpr hab
    refine ⟨p, hp, fun k ↦ ?_⟩
    fin_cases k
    simpa [partitionSubinterval, p] using h

/-- Whenever $a \le b$, the identity map on $\alpha$ is piecewise monotone with at most $1$ lap on
$[a, b]$. -/
theorem hasAtMostLaps_one_id {a b : α} (hab : a ≤ b) :
    HasAtMostLaps (id : α → α) a b 1 :=
  (hasAtMostLaps_one_iff hab).mpr (Or.inl monotoneOn_id)

/-- Extending a piecewise monotone map with at most $m$ laps on $[a, c]$ by one monotone or
antitone lap on $[c, b]$ ($c \le b$) yields at most $m + 1$ laps on $[a, b]$. -/
theorem HasAtMostLaps.snoc {f : α → α} {a c b : α} {m : ℕ}
    (hf : HasAtMostLaps f a c m) (hcb : c ≤ b)
    (hlap : MonotoneOn f (Icc c b) ∨ AntitoneOn f (Icc c b)) :
    HasAtMostLaps f a b (m + 1) := by
  rcases hf with ⟨p, hp, hmp⟩
  refine ⟨Fin.snoc p b, hp.snoc hcb, fun k ↦ ?_⟩
  refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
  · have hsub : partitionSubinterval (Fin.snoc p b) (Fin.last m) = Icc c b := by
      simp [partitionSubinterval, Fin.snoc_castSucc, hp.apply_last]
    rw [hsub]
    exact hlap
  · have hsub : partitionSubinterval (Fin.snoc p b) k₀.castSucc = partitionSubinterval p k₀ := by
      simp [partitionSubinterval, ← Fin.castSucc_succ, Fin.snoc_castSucc]
    rw [hsub]
    exact hmp k₀

/-- **Composition on monotone or antitone branches**: if $f$ is monotone or antitone on $[a, b]$
with $f([a, b]) \subseteq [c, d]$ and $g$ is monotone or antitone on $[c, d]$, then $g \circ f$ is
monotone or antitone on $[a, b]$. -/
theorem monotoneOn_or_antitoneOn_comp {f g : α → α} {a b c d : α}
    (hf : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc c d))
    (hg : MonotoneOn g (Icc c d) ∨ AntitoneOn g (Icc c d)) :
    MonotoneOn (g ∘ f) (Icc a b) ∨ AntitoneOn (g ∘ f) (Icc a b) := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact Or.inl (hg.comp hf hmaps)
  · exact Or.inr fun x hx y hy hxy ↦ hg (hmaps hx) (hmaps hy) (hf hx hy hxy)
  · exact Or.inr fun x hx y hy hxy ↦ hg (hmaps hy) (hmaps hx) (hf hx hy hxy)
  · exact Or.inl (hg.comp hf hmaps)

/-- **Two-lap unimodal partition (monotone-then-antitone)**: if $a \le c \le b$, $f$ is monotone on
$[a, c]$, and $f$ is antitone on $[c, b]$, then $f$ is piecewise monotone with at most $2$ laps on
$[a, b]$. -/
theorem hasAtMostLaps_two_of_monotoneOn_antitoneOn {f : α → α} {a b c : α}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : MonotoneOn f (Icc a c)) (h₂ : AntitoneOn f (Icc c b)) :
    HasAtMostLaps f a b 2 :=
  ((hasAtMostLaps_one_iff hac).mpr (Or.inl h₁)).snoc hcb (Or.inr h₂)

/-- **Two-lap unimodal partition (antitone-then-monotone)**: if $a \le c \le b$, $f$ is antitone on
$[a, c]$, and $f$ is monotone on $[c, b]$, then $f$ is piecewise monotone with at most $2$ laps on
$[a, b]$. -/
theorem hasAtMostLaps_two_of_antitoneOn_monotoneOn {f : α → α} {a b c : α}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : AntitoneOn f (Icc a c)) (h₂ : MonotoneOn f (Icc c b)) :
    HasAtMostLaps f a b 2 :=
  ((hasAtMostLaps_one_iff hac).mpr (Or.inr h₁)).snoc hcb (Or.inl h₂)

/-- Every map admitting a turning point $c \in (a, b)$ on $[a, b]$ is piecewise monotone with at
most $2$ laps on $[a, b]$. -/
theorem IsTurningPointOn.hasAtMostLaps_two {f : α → α} {a b c : α}
    (h : IsTurningPointOn f a b c) : HasAtMostLaps f a b 2 := by
  rcases h with ⟨⟨hac, hcb⟩, ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩⟩
  · exact hasAtMostLaps_two_of_monotoneOn_antitoneOn hac.le hcb.le h₁ h₂
  · exact hasAtMostLaps_two_of_antitoneOn_monotoneOn hac.le hcb.le h₁ h₂

private lemma isIntervalSubdivision_init {a b : α} {m : ℕ} {p : Fin (m + 2) → α}
    (hp : IsIntervalSubdivision p a b) :
    IsIntervalSubdivision (p ∘ Fin.castSucc) a (p (Fin.last m).castSucc) :=
  isIntervalSubdivision_iff.mpr
    ⟨hp.monotone.comp (fun _ _ h ↦ Fin.castSucc_le_castSucc_iff.mpr h), hp.apply_zero, rfl⟩

private lemma IsMonotoneOnLaps.init {f : α → α} {m : ℕ} {p : Fin (m + 2) → α}
    (hmp : IsMonotoneOnLaps f p) :
    IsMonotoneOnLaps f (p ∘ Fin.castSucc) := by
  intro k
  have hsub : partitionSubinterval (p ∘ Fin.castSucc) k = partitionSubinterval p k.castSucc := by
    simp [partitionSubinterval, Function.comp_apply, Fin.castSucc_succ]
  rw [hsub]
  exact hmp k.castSucc

/-- **Additivity of lap bounds across adjacent intervals**: if $f$ has at most $m_1$ laps on
$[a, c]$ and at most $m_2$ laps on $[c, b]$, then $f$ has at most $m_1 + m_2$ laps on $[a, b]$. -/
theorem HasAtMostLaps.trans {f : α → α} {a c b : α} {m₁ m₂ : ℕ}
    (h₁ : HasAtMostLaps f a c m₁) (h₂ : HasAtMostLaps f c b m₂) :
    HasAtMostLaps f a b (m₁ + m₂) := by
  induction m₂ generalizing b with
  | zero =>
    obtain rfl : c = b := hasAtMostLaps_zero_iff.mp h₂
    exact h₁
  | succ m₂ ih =>
    rcases h₂ with ⟨q, hq, hmq⟩
    have hinit : HasAtMostLaps f c (q (Fin.last m₂).castSucc) m₂ :=
      ⟨q ∘ Fin.castSucc, isIntervalSubdivision_init hq, hmq.init⟩
    have hlast : MonotoneOn f (Icc (q (Fin.last m₂).castSucc) b) ∨
        AntitoneOn f (Icc (q (Fin.last m₂).castSucc) b) := by
      have hsub : partitionSubinterval q (Fin.last m₂) = Icc (q (Fin.last m₂).castSucc) b := by
        simp [partitionSubinterval, hq.apply_last]
      rw [← hsub]
      exact hmq (Fin.last m₂)
    have hle : q (Fin.last m₂).castSucc ≤ b := hq.apply_last ▸ hq.monotone (Fin.le_last _)
    exact (ih hinit).snoc hle hlast

end PreorderLaps

section PartialOrderLaps

variable {α : Type*} [PartialOrder α]

private lemma monotoneOn_singleton (f : α → α) (d : α) : MonotoneOn f (Icc d d) := by
  intro x hx y hy _
  have hx' : x = d := le_antisymm hx.2 hx.1
  have hy' : y = d := le_antisymm hy.2 hy.1
  rw [hx', hy']

/-- **Monotonicity in the lap bound**: if $f$ is piecewise monotone with at most $m$ laps on
$[a, b]$ and $m \le m'$, then $f$ is piecewise monotone with at most $m'$ laps on $[a, b]$. -/
theorem HasAtMostLaps.mono {f : α → α} {a b : α} {m m' : ℕ}
    (hf : HasAtMostLaps f a b m) (hmm' : m ≤ m') : HasAtMostLaps f a b m' :=
  Nat.le_induction hf (fun _ _ ih ↦ ih.snoc le_rfl (Or.inl (monotoneOn_singleton f b))) m' hmm'

end PartialOrderLaps

section LinearOrderExtrema

variable {α : Type*} [LinearOrder α]

/-- **Global maximum at a monotone-to-antitone splitting point**: if $a \le c \le b$, $f$ is
monotone on $[a, c]$, and $f$ is antitone on $[c, b]$, then $f(x) \le f(c)$ for all
$x \in [a, b]$. -/
theorem apply_le_of_monotoneOn_antitoneOn {f : α → α} {a b c : α}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : MonotoneOn f (Icc a c)) (h₂ : AntitoneOn f (Icc c b))
    {x : α} (hx : x ∈ Icc a b) : f x ≤ f c := by
  rcases le_total x c with hxc | hcx
  · exact h₁ ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩ hxc
  · exact h₂ ⟨le_rfl, hcb⟩ ⟨hcx, hx.2⟩ hcx

/-- **Global minimum at an antitone-to-monotone splitting point**: if $a \le c \le b$, $f$ is
antitone on $[a, c]$, and $f$ is monotone on $[c, b]$, then $f(c) \le f(x)$ for all
$x \in [a, b]$. -/
theorem le_apply_of_antitoneOn_monotoneOn {f : α → α} {a b c : α}
    (hac : a ≤ c) (hcb : c ≤ b)
    (h₁ : AntitoneOn f (Icc a c)) (h₂ : MonotoneOn f (Icc c b))
    {x : α} (hx : x ∈ Icc a b) : f c ≤ f x := by
  rcases le_total x c with hxc | hcx
  · exact h₁ ⟨hx.1, hxc⟩ ⟨hac, le_rfl⟩ hxc
  · exact h₂ ⟨le_rfl, hcb⟩ ⟨hcx, hx.2⟩ hcx

end LinearOrderExtrema

section RealCompositionAndIteration

private def pullbackSet (f : ℝ → ℝ) (a b y : ℝ) : Set ℝ :=
  Icc a b ∩ f ⁻¹' Iic y

private noncomputable def pullbackNode (f : ℝ → ℝ) (a b y : ℝ) : ℝ :=
  if y < f a then a else if f b ≤ y then b else sSup (pullbackSet f a b y)

private lemma pullbackSet_nonempty {f : ℝ → ℝ} {a b y : ℝ}
    (hab : a ≤ b) (hy : f a ≤ y) : (pullbackSet f a b y).Nonempty :=
  ⟨a, left_mem_Icc.mpr hab, hy⟩

private lemma pullbackSet_bddAbove (f : ℝ → ℝ) (a b y : ℝ) :
    BddAbove (pullbackSet f a b y) :=
  bddAbove_Icc.mono inter_subset_left

private lemma sSup_pullbackSet_mem {f : ℝ → ℝ} {a b y : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b)) (hy : f a ≤ y) :
    sSup (pullbackSet f a b y) ∈ pullbackSet f a b y :=
  (hf_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
    (pullbackSet_nonempty hab hy) (pullbackSet_bddAbove f a b y)

private lemma apply_sSup_pullbackSet_eq {f : ℝ → ℝ} {a b y : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b)) (hf_mono : MonotoneOn f (Icc a b))
    (hy₁ : f a ≤ y) (hy₂ : y ≤ f b) :
    f (sSup (pullbackSet f a b y)) = y := by
  have hmem := sSup_pullbackSet_mem hab hf_cont hy₁
  obtain ⟨w, hw, hfw⟩ := intermediate_value_Icc hab hf_cont ⟨hy₁, hy₂⟩
  have hwu : w ≤ sSup (pullbackSet f a b y) :=
    le_csSup (pullbackSet_bddAbove f a b y) ⟨hw, hfw.le⟩
  have hfw_le : f w ≤ f (sSup (pullbackSet f a b y)) := hf_mono hw hmem.1 hwu
  have hy_le : y ≤ f (sSup (pullbackSet f a b y)) := hfw ▸ hfw_le
  exact le_antisymm hmem.2 hy_le

private lemma pullbackNode_mem_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b)) (y : ℝ) :
    pullbackNode f a b y ∈ Icc a b := by
  dsimp [pullbackNode]
  split_ifs with h₁ h₂
  · exact left_mem_Icc.mpr hab
  · exact right_mem_Icc.mpr hab
  · exact (sSup_pullbackSet_mem hab hf_cont (not_lt.mp h₁)).1

private lemma pullbackNode_mono {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b)) :
    Monotone (pullbackNode f a b) := by
  intro y₁ y₂ hy
  by_cases h₁ : y₁ < f a
  · have h_eq : pullbackNode f a b y₁ = a := by simp [pullbackNode, h₁]
    rw [h_eq]
    exact (pullbackNode_mem_Icc hab hf_cont y₂).1
  · have hy₂_not_lt : ¬ y₂ < f a := fun h ↦ h₁ (hy.trans_lt h)
    by_cases h₂ : f b ≤ y₂
    · have h_eq : pullbackNode f a b y₂ = b := by simp [pullbackNode, hy₂_not_lt, h₂]
      rw [h_eq]
      exact (pullbackNode_mem_Icc hab hf_cont y₁).2
    · have hy₁_not_le : ¬ f b ≤ y₁ := fun h ↦ h₂ (h.trans hy)
      simp only [pullbackNode, h₁, hy₁_not_le, hy₂_not_lt, h₂, ↓reduceIte]
      exact csSup_le_csSup (pullbackSet_bddAbove f a b y₂)
        (pullbackSet_nonempty hab (not_lt.mp h₁))
        (inter_subset_inter_right _ (preimage_mono (Iic_subset_Iic.mpr hy)))

private lemma le_apply_of_pullbackNode_lt_right {f : ℝ → ℝ} {a b y x : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b)) (hf_mono : MonotoneOn f (Icc a b))
    (hlt : pullbackNode f a b y < b) (hx : x ∈ Icc (pullbackNode f a b y) b) :
    y ≤ f x := by
  dsimp [pullbackNode] at hlt hx
  split_ifs at hlt hx with h₁ h₂
  · exact h₁.le.trans (hf_mono (left_mem_Icc.mpr hab) hx hx.1)
  · exact absurd hlt (lt_irrefl b)
  · have hu_mem := (sSup_pullbackSet_mem hab hf_cont (not_lt.mp h₁)).1
    have hfu := apply_sSup_pullbackSet_eq hab hf_cont hf_mono (not_lt.mp h₁) (not_le.mp h₂).le
    exact hfu ▸ hf_mono hu_mem ⟨hu_mem.1.trans hx.1, hx.2⟩ hx.1

private lemma apply_le_of_left_lt_pullbackNode {f : ℝ → ℝ} {a b y x : ℝ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b)) (hf_mono : MonotoneOn f (Icc a b))
    (hlt : a < pullbackNode f a b y) (hx : x ∈ Icc a (pullbackNode f a b y)) :
    f x ≤ y := by
  dsimp [pullbackNode] at hlt hx
  split_ifs at hlt hx with h₁ h₂
  · exact absurd hlt (lt_irrefl a)
  · exact (hf_mono hx (right_mem_Icc.mpr hab) hx.2).trans h₂
  · have hu_mem := (sSup_pullbackSet_mem hab hf_cont (not_lt.mp h₁)).1
    have hfu := apply_sSup_pullbackSet_eq hab hf_cont hf_mono (not_lt.mp h₁) (not_le.mp h₂).le
    exact hfu ▸ hf_mono ⟨hx.1, hx.2.trans hu_mem.2⟩ hu_mem hx.2

/-- **Single-branch composition subdivision (monotone case)**: if $a \le b$, $m_2 \ge 1$,
$f : \mathbb{R} \to \mathbb{R}$ is continuous and monotone on $[a, b]$ with
$f([a, b]) \subseteq [c, d]$, and $g : \mathbb{R} \to \mathbb{R}$ has at most $m_2$ laps on
$[c, d]$, then $g \circ f$ has at most $m_2$ laps on $[a, b]$. -/
theorem hasAtMostLaps_comp_real_of_monotoneOn {f g : ℝ → ℝ} {a b c d : ℝ} {m₂ : ℕ}
    (hab : a ≤ b) (hm₂ : 1 ≤ m₂) (hf_cont : ContinuousOn f (Icc a b))
    (hf_mono : MonotoneOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc c d))
    (hg : HasAtMostLaps g c d m₂) :
    HasAtMostLaps (g ∘ f) a b m₂ := by
  rcases hg with ⟨q, hq, hg_laps⟩
  let r : Fin (m₂ + 1) → ℝ := fun i ↦
    if i = 0 then a else if i = Fin.last m₂ then b else pullbackNode f a b (q i)
  have h0_ne_last : (0 : Fin (m₂ + 1)) ≠ Fin.last m₂ := by
    intro h
    have : 0 = m₂ := congrArg Fin.val h
    omega
  have hr_mem : ∀ i : Fin (m₂ + 1), r i ∈ Icc a b := by
    intro i
    dsimp [r]
    split_ifs
    · exact left_mem_Icc.mpr hab
    · exact right_mem_Icc.mpr hab
    · exact pullbackNode_mem_Icc hab hf_cont (q i)
  have hr_part : IsIntervalSubdivision r a b := by
    rw [isIntervalSubdivision_iff]
    refine ⟨?_, by simp [r], by simp [r, h0_ne_last.symm]⟩
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_cases hi₀ : i = 0
      · have hri : r i = a := by simp [r, hi₀]
        rw [hri]
        exact (hr_mem j).1
      · by_cases hjl : j = Fin.last m₂
        · have hrj : r j = b := by simp [r, hjl, h0_ne_last.symm]
          rw [hrj]
          exact (hr_mem i).2
        · have hil : i ≠ Fin.last m₂ := (lt_of_lt_of_le hlt (Fin.le_last j)).ne
          have hj₀ : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hlt).ne'
          simp only [r, hi₀, hil, hj₀, hjl, ↓reduceIte]
          exact pullbackNode_mono hab hf_cont (hq.monotone hij)
  refine ⟨r, hr_part, fun k ↦ ?_⟩
  rcases eq_or_lt_of_le (hr_part.apply_castSucc_le_succ k) with heq | hlt
  · have hsub : partitionSubinterval r k = Icc (r k.castSucc) (r k.castSucc) := by
      simp [partitionSubinterval, heq]
    rw [hsub]
    exact Or.inl (monotoneOn_singleton (g ∘ f) (r k.castSucc))
  · have hsub_ab : partitionSubinterval r k ⊆ Icc a b :=
      hr_part.partitionSubinterval_subset_Icc k
    have hmaps_k : MapsTo f (partitionSubinterval r k) (partitionSubinterval q k) := by
      intro x hx
      have hx_ab : x ∈ Icc a b := hsub_ab hx
      refine ⟨?_, ?_⟩
      · by_cases hk₀ : k.castSucc = 0
        · rw [hk₀, hq.apply_zero]
          exact (hmaps hx_ab).1
        · have hkl : k.castSucc ≠ Fin.last m₂ := (Fin.castSucc_lt_last k).ne
          have hrk : r k.castSucc = pullbackNode f a b (q k.castSucc) := by
            simp [r, hk₀, hkl]
          have hlt_b : pullbackNode f a b (q k.castSucc) < b := by
            rw [← hrk]
            exact lt_of_lt_of_le hlt (hr_mem k.succ).2
          exact le_apply_of_pullbackNode_lt_right hab hf_cont hf_mono hlt_b ⟨hrk ▸ hx.1, hx_ab.2⟩
      · by_cases hkl : k.succ = Fin.last m₂
        · rw [hkl, hq.apply_last]
          exact (hmaps hx_ab).2
        · have hk₀ : k.succ ≠ 0 := Fin.succ_ne_zero k
          have hrk : r k.succ = pullbackNode f a b (q k.succ) := by
            simp [r, hk₀, hkl]
          have hlt_a : a < pullbackNode f a b (q k.succ) := by
            rw [← hrk]
            exact lt_of_le_of_lt (hr_mem k.castSucc).1 hlt
          exact apply_le_of_left_lt_pullbackNode hab hf_cont hf_mono hlt_a ⟨hx_ab.1, hrk ▸ hx.2⟩
    exact monotoneOn_or_antitoneOn_comp
      (Or.inl (hf_mono.mono hsub_ab)) hmaps_k (hg_laps k)

private lemma hasAtMostLaps_reflect {f g : ℝ → ℝ} {a b : ℝ} {m₂ : ℕ}
    (h : HasAtMostLaps (g ∘ fun t ↦ f (b - t)) 0 (b - a) m₂) :
    HasAtMostLaps (g ∘ f) a b m₂ := by
  rcases h with ⟨r, hr_part, hr_laps⟩
  let r' : Fin (m₂ + 1) → ℝ := fun i ↦ b - r i.rev
  have hr'_part : IsIntervalSubdivision r' a b := by
    rw [isIntervalSubdivision_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      dsimp [r']
      have hrev : r j.rev ≤ r i.rev := hr_part.monotone (Fin.rev_le_rev.mpr hij)
      linarith
    · dsimp [r']
      rw [Fin.rev_zero, hr_part.apply_last]
      ring
    · dsimp [r']
      rw [Fin.rev_last, hr_part.apply_zero]
      ring
  refine ⟨r', hr'_part, fun k ↦ ?_⟩
  let ψ : ℝ → ℝ := fun x ↦ b - x
  have hψ_anti : AntitoneOn ψ (partitionSubinterval r' k) :=
    fun x _ y _ hxy ↦ by dsimp [ψ]; linarith
  have hψ_maps : MapsTo ψ (partitionSubinterval r' k) (partitionSubinterval r k.rev) := by
    intro x hx
    have h1 : r' k.castSucc = b - r k.rev.succ := by
      dsimp [r']
      rw [Fin.rev_castSucc]
    have h2 : r' k.succ = b - r k.rev.castSucc := by
      dsimp [r']
      rw [Fin.rev_succ]
    refine ⟨?_, ?_⟩
    · have : x ≤ b - r k.rev.castSucc := h2 ▸ hx.2
      dsimp [ψ]
      linarith
    · have : b - r k.rev.succ ≤ x := h1 ▸ hx.1
      dsimp [ψ]
      linarith
  have hcomp := monotoneOn_or_antitoneOn_comp (Or.inr hψ_anti) hψ_maps (hr_laps k.rev)
  have heq : ((g ∘ fun t ↦ f (b - t)) ∘ ψ) = g ∘ f := by
    ext x
    simp [ψ]
  rwa [heq] at hcomp

/-- **Single-branch composition subdivision (antitone case)**: if $a \le b$, $m_2 \ge 1$,
$f : \mathbb{R} \to \mathbb{R}$ is continuous and antitone on $[a, b]$ with
$f([a, b]) \subseteq [c, d]$, and $g : \mathbb{R} \to \mathbb{R}$ has at most $m_2$ laps on
$[c, d]$, then $g \circ f$ has at most $m_2$ laps on $[a, b]$. -/
theorem hasAtMostLaps_comp_real_of_antitoneOn {f g : ℝ → ℝ} {a b c d : ℝ} {m₂ : ℕ}
    (hab : a ≤ b) (hm₂ : 1 ≤ m₂) (hf_cont : ContinuousOn f (Icc a b))
    (hf_anti : AntitoneOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc c d))
    (hg : HasAtMostLaps g c d m₂) :
    HasAtMostLaps (g ∘ f) a b m₂ := by
  let ψ : ℝ → ℝ := fun t ↦ b - t
  have hψ_maps : MapsTo ψ (Icc 0 (b - a)) (Icc a b) := by
    rintro t ⟨ht₀, htb⟩
    exact ⟨by dsimp [ψ]; linarith, by dsimp [ψ]; linarith⟩
  have hψ_cont : ContinuousOn ψ (Icc 0 (b - a)) := by fun_prop
  have hψ_anti : AntitoneOn ψ (Icc 0 (b - a)) :=
    fun x _ y _ hxy ↦ by dsimp [ψ]; linarith
  have hfψ_cont : ContinuousOn (f ∘ ψ) (Icc 0 (b - a)) :=
    hf_cont.comp hψ_cont hψ_maps
  have hfψ_mono : MonotoneOn (f ∘ ψ) (Icc 0 (b - a)) :=
    hf_anti.comp hψ_anti hψ_maps
  have hfψ_maps : MapsTo (f ∘ ψ) (Icc 0 (b - a)) (Icc c d) :=
    hmaps.comp hψ_maps
  have h0ba : 0 ≤ b - a := sub_nonneg.mpr hab
  exact hasAtMostLaps_reflect
    (hasAtMostLaps_comp_real_of_monotoneOn h0ba hm₂ hfψ_cont hfψ_mono hfψ_maps hg)

/-- **Submultiplicativity of lap bounds under composition**: if $m_2 \ge 1$,
$f : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, b]$ with $f([a, b]) \subseteq [c, d]$ and
piecewise monotone with at most $m_1$ laps on $[a, b]$, and $g : \mathbb{R} \to \mathbb{R}$ is
piecewise monotone with at most $m_2$ laps on $[c, d]$, then $g \circ f$ is piecewise monotone with
at most $m_1 m_2$ laps on $[a, b]$. -/
theorem HasAtMostLaps.comp_real {f g : ℝ → ℝ} {a b c d : ℝ} {m₁ m₂ : ℕ}
    (hm₂ : 1 ≤ m₂) (hf_cont : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc c d))
    (hf : HasAtMostLaps f a b m₁) (hg : HasAtMostLaps g c d m₂) :
    HasAtMostLaps (g ∘ f) a b (m₁ * m₂) := by
  induction m₁ generalizing b with
  | zero =>
    obtain rfl : a = b := hasAtMostLaps_zero_iff.mp hf
    simpa only [Nat.zero_mul] using hasAtMostLaps_zero_iff.mpr rfl
  | succ m₁ ih =>
    rcases hf with ⟨p, hp, hmp⟩
    let u := p (Fin.last m₁).castSucc
    have hau : a ≤ u := (hp.mem_Icc (Fin.last m₁).castSucc).1
    have hub : u ≤ b := (hp.mem_Icc (Fin.last m₁).castSucc).2
    have hinit : HasAtMostLaps f a u m₁ :=
      ⟨p ∘ Fin.castSucc, isIntervalSubdivision_init hp, hmp.init⟩
    have hsub_au : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hub
    have hsub_ub : Icc u b ⊆ Icc a b := Icc_subset_Icc_left hau
    have hlaps_au : HasAtMostLaps (g ∘ f) a u (m₁ * m₂) :=
      ih (hf_cont.mono hsub_au) (hmaps.mono_left hsub_au) hinit
    have hlast_mono : MonotoneOn f (Icc u b) ∨ AntitoneOn f (Icc u b) := by
      have hsub : partitionSubinterval p (Fin.last m₁) = Icc u b := by
        simp [partitionSubinterval, u, hp.apply_last]
      rw [← hsub]
      exact hmp (Fin.last m₁)
    have hlaps_ub : HasAtMostLaps (g ∘ f) u b m₂ := by
      rcases hlast_mono with hm | ha
      · exact hasAtMostLaps_comp_real_of_monotoneOn hub hm₂
          (hf_cont.mono hsub_ub) hm (hmaps.mono_left hsub_ub) hg
      · exact hasAtMostLaps_comp_real_of_antitoneOn hub hm₂
          (hf_cont.mono hsub_ub) ha (hmaps.mono_left hsub_ub) hg
    rw [Nat.succ_mul]
    exact hlaps_au.trans hlaps_ub

/-- **Submultiplicativity of lap bounds under iteration**: if $a \le b$ and
$f : \mathbb{R} \to \mathbb{R}$ is continuous on $[a, b]$, maps $[a, b]$ into $[a, b]$, and is
piecewise monotone with at most $m$ laps on $[a, b]$, then for every $n \in \mathbb{N}$ the iterate
$f^n$ is piecewise monotone with at most $m^n$ laps on $[a, b]$. -/
theorem HasAtMostLaps.iterate_real {f : ℝ → ℝ} {a b : ℝ} {m : ℕ}
    (hab : a ≤ b) (hf_cont : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hf : HasAtMostLaps f a b m) (n : ℕ) :
    HasAtMostLaps (f^[n]) a b (m ^ n) := by
  induction n with
  | zero =>
    simpa [iterate_zero, pow_zero] using hasAtMostLaps_one_id hab
  | succ n ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · obtain rfl : a = b := hasAtMostLaps_zero_iff.mp hf
      rw [Nat.zero_pow (Nat.succ_pos n)]
      exact hasAtMostLaps_zero_iff.mpr rfl
    · rw [iterate_succ, pow_succ']
      exact hf.comp_real (Nat.one_le_pow n m hm_pos) hf_cont hmaps ih

/-- Non-vacuity witness on $\mathbb{R}$: the absolute value map $x \mapsto |x|$ on $[-1, 1]$ has an
interior turning point at $0$, is piecewise monotone with at most $2$ laps on $[-1, 1]$, and does
not have at most $1$ lap on $[-1, 1]$. -/
theorem isTurningPointOn_and_hasAtMostLaps_two_and_not_one_abs :
    IsTurningPointOn (fun x : ℝ ↦ |x|) (-1) 1 0 ∧
      HasAtMostLaps (fun x : ℝ ↦ |x|) (-1) 1 2 ∧
      ¬ HasAtMostLaps (fun x : ℝ ↦ |x|) (-1) 1 1 := by
  have hanti : AntitoneOn (fun x : ℝ ↦ |x|) (Icc (-1) 0) := by
    intro x hx y hy hxy
    dsimp only
    rw [abs_of_nonpos hx.2, abs_of_nonpos hy.2]
    linarith
  have hmono : MonotoneOn (fun x : ℝ ↦ |x|) (Icc 0 1) := by
    intro x hx y hy hxy
    dsimp only
    rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    exact hxy
  have hturn : IsTurningPointOn (fun x : ℝ ↦ |x|) (-1) 1 0 :=
    ⟨⟨by norm_num, by norm_num⟩, Or.inr ⟨hanti, hmono⟩⟩
  refine ⟨hturn, hturn.hasAtMostLaps_two, ?_⟩
  rw [hasAtMostLaps_one_iff (by norm_num : (-1 : ℝ) ≤ 1)]
  rintro (hm | ha)
  · have h :=
      hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (-1 : ℝ) ≤ 0)
    norm_num at h
  · have h :=
      ha ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num : (0 : ℝ) ≤ 1)
    norm_num at h

/-- Negative witness on $\mathbb{R}$: the V-shaped map $x \mapsto |x - 1/2|$ is not monotone on
the single-lap subdivision of $[0, 1]$. -/
theorem not_isMonotoneOnLaps_abs_sub_half_unit :
    ¬ IsMonotoneOnLaps (fun x : ℝ ↦ |x - 1 / 2|)
        (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) := by
  intro h
  have hsub :
      partitionSubinterval (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1) 0 = Icc (0 : ℝ) 1 := by
    simp [partitionSubinterval_def]
  rcases h 0 with hm | ha
  · rw [hsub] at hm
    have hle := hm ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    norm_num at hle
  · rw [hsub] at ha
    have hle := ha ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
    norm_num at hle

/-- Negative witness on $\mathbb{R}$: the identity map on $[0, 1]$ has no turning point $c$. -/
theorem not_isTurningPointOn_id_unit (c : ℝ) :
    ¬ IsTurningPointOn (id : ℝ → ℝ) 0 1 c := by
  rintro ⟨⟨h0c, hc1⟩, ⟨_, hanti⟩ | ⟨hanti, _⟩⟩
  · have hle := hanti (left_mem_Icc.mpr hc1.le) (right_mem_Icc.mpr hc1.le) hc1.le
    dsimp only [id_eq] at hle
    linarith
  · have hle := hanti (left_mem_Icc.mpr h0c.le) (right_mem_Icc.mpr h0c.le) h0c.le
    dsimp only [id_eq] at hle
    linarith

/-- Non-tautology witnesses on a nontrivial preorder ($\mathbb{R}$) for
`Dynamics.IsMonotoneOnLaps` and `Dynamics.IsTurningPointOn`. -/
theorem exists_not_isMonotoneOnLaps_and_not_isTurningPointOn :
    (∃ (α : Type) (_ : Nontrivial α) (_ : Preorder α) (f : α → α) (m : ℕ) (p : Fin (m + 1) → α)
        (a b : α), IsIntervalSubdivision p a b ∧ ¬ IsMonotoneOnLaps f p) ∧
      (∃ (α : Type) (_ : Nontrivial α) (_ : Preorder α) (f : α → α) (a b : α),
        a < b ∧ ∀ c : α, ¬ IsTurningPointOn f a b c) :=
  ⟨⟨ℝ, inferInstance, inferInstance, fun x ↦ |x - 1 / 2|, 1,
      fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1, 0, 1,
      isIntervalSubdivision_two_iff.mpr (by norm_num),
      not_isMonotoneOnLaps_abs_sub_half_unit⟩,
    ⟨ℝ, inferInstance, inferInstance, id, 0, 1, by norm_num, not_isTurningPointOn_id_unit⟩⟩

end RealCompositionAndIteration

end Dynamics
