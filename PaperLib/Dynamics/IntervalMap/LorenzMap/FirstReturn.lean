module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Guarded First-Return Time and Poincaré First-Return Map

This module develops the general set-theoretic and topological theory of guarded first-return times
and Poincaré first-return maps $F_S(x) = f^{[\tau_S(x)]}(x)$ associated with an arbitrary self-map
$f : X \to X$ (without requiring continuity or invertibility of $f$, so the results apply directly
to discontinuous Lorenz and piecewise-smooth interval maps) and a target subset $S \subseteq X$:

1. **Guarded first-return time and Poincaré first-return map**: returnability predicates
   `PaperLib.Dynamics.ReturnsTo` and `PaperLib.Dynamics.AllReturnOn`, the `0`-totalized
   first-return time `PaperLib.Dynamics.firstReturnTime`, the Poincaré first-return map
   `PaperLib.Dynamics.firstReturnMap`, guarded positivity and minimality specifications, and
   forward invariance on $S$ under `PaperLib.Dynamics.AllReturnOn`.
2. **Cumulative return times, iterate correspondence, and periodic orbits**: recursive cumulative
   return times `PaperLib.Dynamics.cumulativeReturnTime`, the exact identity
   $(F_S)^{[k]}(x) = f^{[\tau_S^{(k)}(x)]}(x)$, strict monotonicity and visit-time classification
   on $S$ under `PaperLib.Dynamics.AllReturnOn`, and two-way correspondence between positive-period
   periodic points of $F_S$ and positive-period periodic points of $f$ in $S$.
3. **Orbit trace, orbit density, and $\omega$-limit correspondence**: exact orbit-trace equality
   $\{(F_S)^{[k]}(x) \mid k \in \mathbb{N}\} = \{f^{[n]}(x) \mid n \in \mathbb{N}\} \cap S$,
   inclusion $\omega_{F_S}(\{x\}) \subseteq \omega_f(\{x\})$, and exact equivalence of orbit-closure
   and $\omega$-limit membership at every interior point $y \in \mathrm{int}(S)$, together with
   concrete real benchmark evaluations for $x \mapsto -x$ on $(0, \infty)$ and $x \mapsto x + 1$ on
   $(-\infty, 0]$.

## Main declarations

- `PaperLib.Dynamics.ReturnsTo`, `PaperLib.Dynamics.AllReturnOn`,
  `PaperLib.Dynamics.firstReturnTime`, `PaperLib.Dynamics.firstReturnMap`: returnability
  predicates, guarded first-return time, and Poincaré first-return map.
- `PaperLib.Dynamics.ReturnsTo.firstReturnTime_pos`,
  `PaperLib.Dynamics.ReturnsTo.firstReturnMap_mem`,
  `PaperLib.Dynamics.ReturnsTo.not_mem_of_lt_firstReturnTime`,
  `PaperLib.Dynamics.firstReturnTime_eq_iff`,
  `PaperLib.Dynamics.firstReturnMap_eq_of_firstReturnTime_eq`,
  `PaperLib.Dynamics.AllReturnOn.mapsTo_firstReturnMap`: guarded specification and
  forward-invariance API.
- `PaperLib.Dynamics.cumulativeReturnTime`, `PaperLib.Dynamics.iterate_firstReturnMap`,
  `PaperLib.Dynamics.AllReturnOn.iterate_firstReturnMap_mem`,
  `PaperLib.Dynamics.AllReturnOn.strictMono_cumulativeReturnTime`,
  `PaperLib.Dynamics.AllReturnOn.le_cumulativeReturnTime`,
  `PaperLib.Dynamics.AllReturnOn.iterate_mem_iff_exists_cumulativeReturnTime`: cumulative return
  times, iterate identity, strict monotonicity, and complete characterization of visits to $S$.
- `PaperLib.Dynamics.isPeriodicPt_cumulativeReturnTime`,
  `PaperLib.Dynamics.ReturnsTo.isPeriodicPt_cumulativeReturnTime`,
  `PaperLib.Dynamics.AllReturnOn.isPeriodicPt_cumulativeReturnTime`,
  `PaperLib.Dynamics.exists_isPeriodicPt_firstReturnMap_of_isPeriodicPt`,
  `PaperLib.Dynamics.AllReturnOn.periodicPts_firstReturnMap_inter_eq`: bidirectional periodic-orbit
  correspondence between $f$ and $F_S$.
- `PaperLib.Dynamics.AllReturnOn.range_iterate_firstReturnMap`,
  `PaperLib.Dynamics.AllReturnOn.mem_closure_range_iterate_iff_of_mem_interior`,
  `PaperLib.Dynamics.AllReturnOn.omegaLimit_firstReturnMap_subset`,
  `PaperLib.Dynamics.AllReturnOn.mem_omegaLimit_iff_of_mem_interior`,
  `PaperLib.Dynamics.AllReturnOn.omegaLimit_firstReturnMap_inter_interior_eq`,
  `PaperLib.Dynamics.AllReturnOn.omegaLimit_firstReturnMap_inter_eq_of_isOpen`: forward-orbit
  trace, interior orbit-closure equivalence, and $\omega$-limit correspondence.
- `PaperLib.Dynamics.firstReturnTime_neg_Ioi_zero`,
  `PaperLib.Dynamics.eqOn_firstReturnMap_neg_Ioi_zero`,
  `PaperLib.Dynamics.not_returnsTo_add_one_Iic_zero`,
  `PaperLib.Dynamics.firstReturnTime_add_one_Iic_zero`: concrete benchmark witnesses on
  $\mathbb{R}$.
-/

public section

namespace PaperLib.Dynamics

open Set Function Filter
open scoped Topology

section FirstReturn

variable {X : Type*}

/-- A point $x \in X$ returns to a subset $S \subseteq X$ under $f : X \to X$ if some strictly
positive iterate $f^{[n]}(x)$ ($n \ge 1$) belongs to $S$. -/
@[expose] def ReturnsTo (f : X → X) (S : Set X) (x : X) : Prop :=
  ∃ n ≥ 1, f^[n] x ∈ S

/-- Definitional unfolding of `PaperLib.Dynamics.ReturnsTo`. -/
lemma returnsTo_def (f : X → X) (S : Set X) (x : X) :
    ReturnsTo f S x = (∃ n ≥ 1, f^[n] x ∈ S) :=
  rfl

/-- Logical characterization of `PaperLib.Dynamics.ReturnsTo`. -/
@[grind =]
lemma returnsTo_iff {f : X → X} {S : Set X} {x : X} :
    ReturnsTo f S x ↔ ∃ n ≥ 1, f^[n] x ∈ S :=
  Iff.rfl

/-- Returnability is monotone in the target subset $S \subseteq T$. -/
theorem ReturnsTo.mono {f : X → X} {S T : Set X} {x : X} (h : ReturnsTo f S x) (hST : S ⊆ T) :
    ReturnsTo f T x := by
  rcases h with ⟨n, hn, hmem⟩
  exact ⟨n, hn, hST hmem⟩

/-- Every point of $S \subseteq X$ returns to $S$ at some strictly positive iterate of $f$. -/
def AllReturnOn (f : X → X) (S : Set X) : Prop :=
  ∀ x ∈ S, ReturnsTo f S x

/-- Definitional unfolding of `PaperLib.Dynamics.AllReturnOn`. -/
lemma allReturnOn_def (f : X → X) (S : Set X) :
    AllReturnOn f S = (∀ x ∈ S, ReturnsTo f S x) := by
  rfl

/-- Logical characterization of `PaperLib.Dynamics.AllReturnOn`. -/
@[grind =]
lemma allReturnOn_iff {f : X → X} {S : Set X} :
    AllReturnOn f S ↔ ∀ x ∈ S, ReturnsTo f S x :=
  Iff.rfl

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$, every point $x \in S$ satisfies
`PaperLib.Dynamics.ReturnsTo` $f$ $S$ $x$. -/
theorem AllReturnOn.returnsTo {f : X → X} {S : Set X} (hS : AllReturnOn f S) {x : X}
    (hx : x ∈ S) : ReturnsTo f S x :=
  hS x hx

/-- The guarded first-return time $\tau_S(x) \in \mathbb{N}$ of $x \in X$ into $S \subseteq X$ under
$f : X \to X$: the least $n \ge 1$ with $f^{[n]}(x) \in S$ when `PaperLib.Dynamics.ReturnsTo` $f$
$S$ $x$ holds, and $0$ otherwise. -/
noncomputable def firstReturnTime (f : X → X) (S : Set X) (x : X) : ℕ := by
  classical exact if h : ReturnsTo f S x then Nat.find h else 0

/-- Definitional unfolding of `PaperLib.Dynamics.firstReturnTime`. -/
lemma firstReturnTime_def (f : X → X) (S : Set X) (x : X) :
    firstReturnTime f S x = by classical exact if h : ReturnsTo f S x then Nat.find h else 0 := by
  rfl

/-- When $x$ does not return to $S$ at any positive iterate, `PaperLib.Dynamics.firstReturnTime`
takes the fallback value $0$. -/
theorem firstReturnTime_eq_zero_of_not_returnsTo {f : X → X} {S : Set X} {x : X}
    (h : ¬ ReturnsTo f S x) : firstReturnTime f S x = 0 := by
  classical
  rw [firstReturnTime_def, dite_eq_right h]

/-- The Poincaré first-return map $F_S : X \to X$ sending $x \mapsto f^{[\tau_S(x)]}(x)$ where
$\tau_S(x)$ is `PaperLib.Dynamics.firstReturnTime` $f$ $S$ $x$. -/
noncomputable def firstReturnMap (f : X → X) (S : Set X) (x : X) : X :=
  f^[firstReturnTime f S x] x

/-- Definitional unfolding of `PaperLib.Dynamics.firstReturnMap`. -/
lemma firstReturnMap_def (f : X → X) (S : Set X) :
    firstReturnMap f S = fun x ↦ f^[firstReturnTime f S x] x := by
  rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.firstReturnMap`. -/
@[simp, grind =]
lemma firstReturnMap_apply (f : X → X) (S : Set X) (x : X) :
    firstReturnMap f S x = f^[firstReturnTime f S x] x := by
  rfl

/-- If $x$ returns to $S$ under $f$, then `PaperLib.Dynamics.firstReturnTime` $f$ $S$ $x$ is at
least $1$. -/
theorem ReturnsTo.firstReturnTime_pos {f : X → X} {S : Set X} {x : X} (h : ReturnsTo f S x) :
    1 ≤ firstReturnTime f S x := by
  classical
  rw [firstReturnTime_def, dite_eq_left h]
  exact (Nat.find_spec h).1

/-- `PaperLib.Dynamics.firstReturnTime` vanishes if and only if $x$ never enters $S$ at a positive
iterate. -/
theorem firstReturnTime_eq_zero_iff {f : X → X} {S : Set X} {x : X} :
    firstReturnTime f S x = 0 ↔ ¬ ReturnsTo f S x :=
  ⟨fun h0 hret ↦ by have hpos := hret.firstReturnTime_pos; omega,
    firstReturnTime_eq_zero_of_not_returnsTo⟩

/-- `PaperLib.Dynamics.firstReturnTime` is at least $1$ if and only if `PaperLib.Dynamics.ReturnsTo`
$f$ $S$ $x$ holds. -/
theorem one_le_firstReturnTime_iff {f : X → X} {S : Set X} {x : X} :
    1 ≤ firstReturnTime f S x ↔ ReturnsTo f S x := by
  refine ⟨fun h1 ↦ ?_, ReturnsTo.firstReturnTime_pos⟩
  by_contra hnot
  have h0 := firstReturnTime_eq_zero_of_not_returnsTo hnot
  omega

/-- If $x$ returns to $S$ under $f$, then the iterate $f^{[\tau_S(x)]}(x)$ lies in $S$. -/
theorem ReturnsTo.iterate_firstReturnTime_mem {f : X → X} {S : Set X} {x : X}
    (h : ReturnsTo f S x) : f^[firstReturnTime f S x] x ∈ S := by
  classical
  rw [firstReturnTime_def, dite_eq_left h]
  exact (Nat.find_spec h).2

/-- If $x$ returns to $S$ under $f$, then `PaperLib.Dynamics.firstReturnMap` $f$ $S$ $x$ lies in
$S$. -/
theorem ReturnsTo.firstReturnMap_mem {f : X → X} {S : Set X} {x : X} (h : ReturnsTo f S x) :
    firstReturnMap f S x ∈ S :=
  h.iterate_firstReturnTime_mem

/-- Every positive return time $n \ge 1$ with $f^{[n]}(x) \in S$ is an upper bound for
`PaperLib.Dynamics.firstReturnTime` $f$ $S$ $x$. -/
theorem firstReturnTime_le_of_mem {f : X → X} {S : Set X} {x : X} {n : ℕ} (hn : 1 ≤ n)
    (hmem : f^[n] x ∈ S) : firstReturnTime f S x ≤ n := by
  classical
  have hret : ReturnsTo f S x := ⟨n, hn, hmem⟩
  rw [firstReturnTime_def, dite_eq_left hret]
  exact Nat.find_min' hret ⟨hn, hmem⟩

/-- Positive iterates strictly preceding `PaperLib.Dynamics.firstReturnTime` $f$ $S$ $x$ avoid $S$.
-/
theorem ReturnsTo.not_mem_of_lt_firstReturnTime {f : X → X} {S : Set X} {x : X}
    (h : ReturnsTo f S x) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < firstReturnTime f S x) :
    f^[k] x ∉ S := by
  classical
  rw [firstReturnTime_def, dite_eq_left h] at hk2
  exact fun hmem ↦ Nat.find_min h hk2 ⟨hk1, hmem⟩

/-- For $n \ge 1$, `PaperLib.Dynamics.firstReturnTime` $f$ $S$ $x$ equals $n$ if and only if
$f^{[n]}(x) \in S$ and $f^{[k]}(x) \notin S$ for all $1 \le k < n$. -/
theorem firstReturnTime_eq_iff {f : X → X} {S : Set X} {x : X} {n : ℕ} (hn : 1 ≤ n) :
    firstReturnTime f S x = n ↔ f^[n] x ∈ S ∧ ∀ k, 1 ≤ k → k < n → f^[k] x ∉ S := by
  constructor
  · intro heq
    have hret : ReturnsTo f S x := one_le_firstReturnTime_iff.mp (heq ▸ hn)
    refine ⟨heq ▸ hret.iterate_firstReturnTime_mem, fun k hk1 hkn ↦ ?_⟩
    exact hret.not_mem_of_lt_firstReturnTime hk1 (heq.symm ▸ hkn)
  · rintro ⟨hmem, hmin⟩
    have hret : ReturnsTo f S x := ⟨n, hn, hmem⟩
    have hle : firstReturnTime f S x ≤ n := firstReturnTime_le_of_mem hn hmem
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (hmin (firstReturnTime f S x) hret.firstReturnTime_pos hlt
        hret.iterate_firstReturnTime_mem).elim
    · exact heq

/-- `PaperLib.Dynamics.firstReturnTime` $f$ $S$ $x$ equals $1$ if and only if $f(x) \in S$. -/
theorem firstReturnTime_eq_one_iff {f : X → X} {S : Set X} {x : X} :
    firstReturnTime f S x = 1 ↔ f x ∈ S := by
  rw [firstReturnTime_eq_iff le_rfl]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hk1 hkl ↦ by omega⟩⟩

/-- Rewriting `PaperLib.Dynamics.firstReturnMap` at a point once `PaperLib.Dynamics.firstReturnTime`
has been evaluated to $n$. -/
theorem firstReturnMap_eq_of_firstReturnTime_eq {f : X → X} {S : Set X} {x : X} {n : ℕ}
    (h : firstReturnTime f S x = n) : firstReturnMap f S x = f^[n] x := by
  rw [firstReturnMap_apply, h]

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$, the Poincaré first-return map preserves $S$. -/
theorem AllReturnOn.mapsTo_firstReturnMap {f : X → X} {S : Set X} (hS : AllReturnOn f S) :
    Set.MapsTo (firstReturnMap f S) S S :=
  fun _ hx ↦ (hS.returnsTo hx).firstReturnMap_mem

end FirstReturn

section CumulativeReturnAndIterates

variable {X : Type*}

/-- The $k$-th cumulative return time $\tau_S^{(k)}(x) \in \mathbb{N}$ of $x \in X$ with respect to
$S \subseteq X$ under $f : X \to X$, defined by $\tau_S^{(0)}(x) = 0$ and
$\tau_S^{(k+1)}(x) = \tau_S^{(k)}(x) + \tau_S((F_S)^{[k]}(x))$. -/
noncomputable def cumulativeReturnTime (f : X → X) (S : Set X) : ℕ → X → ℕ
  | 0, _ => 0
  | k + 1, x => cumulativeReturnTime f S k x + firstReturnTime f S ((firstReturnMap f S)^[k] x)

/-- Definitional recursion for `PaperLib.Dynamics.cumulativeReturnTime`. -/
lemma cumulativeReturnTime_def (f : X → X) (S : Set X) (k : ℕ) (x : X) :
    cumulativeReturnTime f S k x =
      match k with
      | 0 => 0
      | k + 1 =>
        cumulativeReturnTime f S k x + firstReturnTime f S ((firstReturnMap f S)^[k] x) := by
  cases k <;> rfl

/-- At step $0$, `PaperLib.Dynamics.cumulativeReturnTime` vanishes. -/
@[simp, grind =]
lemma cumulativeReturnTime_zero (f : X → X) (S : Set X) (x : X) :
    cumulativeReturnTime f S 0 x = 0 := by
  rfl

/-- One-step recursion for `PaperLib.Dynamics.cumulativeReturnTime` at $k + 1$. -/
@[simp, grind =]
lemma cumulativeReturnTime_succ (f : X → X) (S : Set X) (k : ℕ) (x : X) :
    cumulativeReturnTime f S (k + 1) x =
      cumulativeReturnTime f S k x + firstReturnTime f S ((firstReturnMap f S)^[k] x) := by
  rfl

/-- At step $1$, `PaperLib.Dynamics.cumulativeReturnTime` coincides with
`PaperLib.Dynamics.firstReturnTime`. -/
theorem cumulativeReturnTime_one (f : X → X) (S : Set X) (x : X) :
    cumulativeReturnTime f S 1 x = firstReturnTime f S x := by
  simp

/-- Additive cocycle identity for `PaperLib.Dynamics.cumulativeReturnTime` over iterates of
`PaperLib.Dynamics.firstReturnMap`. -/
theorem cumulativeReturnTime_add (f : X → X) (S : Set X) (k m : ℕ) (x : X) :
    cumulativeReturnTime f S (k + m) x =
      cumulativeReturnTime f S k x + cumulativeReturnTime f S m ((firstReturnMap f S)^[k] x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, cumulativeReturnTime_succ, ih, cumulativeReturnTime_succ, Nat.add_assoc,
      ← Function.iterate_add_apply, Nat.add_comm m k]

/-- For every $x \in X$, `PaperLib.Dynamics.cumulativeReturnTime` $f$ $S$ $\cdot$ $x$ is monotone.
-/
theorem monotone_cumulativeReturnTime (f : X → X) (S : Set X) (x : X) :
    Monotone fun k ↦ cumulativeReturnTime f S k x :=
  monotone_nat_of_le_succ fun k ↦ Nat.le_add_right (cumulativeReturnTime f S k x) _

/-- **Poincaré First-Return Iterate Identity**: for every $k \in \mathbb{N}$ and $x \in X$, the
$k$-th iterate of `PaperLib.Dynamics.firstReturnMap` equals the $\tau_S^{(k)}(x)$-th iterate of $f$.
-/
theorem iterate_firstReturnMap (f : X → X) (S : Set X) (k : ℕ) (x : X) :
    (firstReturnMap f S)^[k] x = f^[cumulativeReturnTime f S k x] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc (firstReturnMap f S)^[k + 1] x
      _ = f^[firstReturnTime f S ((firstReturnMap f S)^[k] x)] ((firstReturnMap f S)^[k] x) := by
        rw [Function.iterate_succ_apply', firstReturnMap_apply]
      _ = f^[firstReturnTime f S ((firstReturnMap f S)^[k] x)]
            (f^[cumulativeReturnTime f S k x] x) :=
        congrArg _ ih
      _ = f^[cumulativeReturnTime f S (k + 1) x] x := by
        rw [← Function.iterate_add_apply, Nat.add_comm, cumulativeReturnTime_succ]

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$, every iterate of
`PaperLib.Dynamics.firstReturnMap` starting at $x \in S$ remains in $S$. -/
theorem AllReturnOn.iterate_firstReturnMap_mem {f : X → X} {S : Set X} (hS : AllReturnOn f S)
    {x : X} (hx : x ∈ S) (k : ℕ) : (firstReturnMap f S)^[k] x ∈ S :=
  (hS.mapsTo_firstReturnMap.iterate k) hx

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$, the $\tau_S^{(k)}(x)$-th iterate of $f$ at $x \in
S$ lies in $S$ for every $k \in \mathbb{N}$. -/
theorem AllReturnOn.iterate_cumulativeReturnTime_mem {f : X → X} {S : Set X}
    (hS : AllReturnOn f S) {x : X} (hx : x ∈ S) (k : ℕ) :
    f^[cumulativeReturnTime f S k x] x ∈ S := by
  rw [← iterate_firstReturnMap]
  exact hS.iterate_firstReturnMap_mem hx k

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$ and $x \in S$, the cumulative return time sequence
$k \mapsto \tau_S^{(k)}(x)$ is strictly increasing. -/
theorem AllReturnOn.strictMono_cumulativeReturnTime {f : X → X} {S : Set X} (hS : AllReturnOn f S)
    {x : X} (hx : x ∈ S) : StrictMono fun k ↦ cumulativeReturnTime f S k x := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [cumulativeReturnTime_succ]
  have hpos := (hS.returnsTo (hS.iterate_firstReturnMap_mem hx k)).firstReturnTime_pos
  omega

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$ and $x \in S$, the $k$-th cumulative return time
satisfies $k \le \tau_S^{(k)}(x)$ for every $k \in \mathbb{N}$. -/
theorem AllReturnOn.le_cumulativeReturnTime {f : X → X} {S : Set X} (hS : AllReturnOn f S) {x : X}
    (hx : x ∈ S) (k : ℕ) : k ≤ cumulativeReturnTime f S k x :=
  (hS.strictMono_cumulativeReturnTime hx).id_le k

private lemma not_mem_of_cumulativeReturnTime_lt_lt_of_returnsTo {f : X → X} {S : Set X} {x : X}
    {k n : ℕ} (hret : ReturnsTo f S ((firstReturnMap f S)^[k] x))
    (hk : cumulativeReturnTime f S k x < n) (hn : n < cumulativeReturnTime f S (k + 1) x) :
    f^[n] x ∉ S := by
  let t := cumulativeReturnTime f S k x
  have hlt : n - t < firstReturnTime f S ((firstReturnMap f S)^[k] x) := by
    rw [cumulativeReturnTime_succ] at hn
    omega
  have hdecomp : n = n - t + t := by omega
  rw [hdecomp, Function.iterate_add_apply, ← iterate_firstReturnMap]
  exact hret.not_mem_of_lt_firstReturnTime (by omega) hlt

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$ and $x \in S$, no iterate strictly between
consecutive cumulative return times $\tau_S^{(k)}(x)$ and $\tau_S^{(k+1)}(x)$ visits $S$. -/
theorem AllReturnOn.not_mem_of_cumulativeReturnTime_lt_lt {f : X → X} {S : Set X}
    (hS : AllReturnOn f S) {x : X} (hx : x ∈ S) {k n : ℕ}
    (hk : cumulativeReturnTime f S k x < n) (hn : n < cumulativeReturnTime f S (k + 1) x) :
    f^[n] x ∉ S :=
  not_mem_of_cumulativeReturnTime_lt_lt_of_returnsTo
    (hS.returnsTo (hS.iterate_firstReturnMap_mem hx k)) hk hn

private lemma exists_cumulativeReturnTime_eq_of_mem {f : X → X} {S : Set X} {x : X}
    (hret : ∀ k, ReturnsTo f S ((firstReturnMap f S)^[k] x)) {n : ℕ} (hmem : f^[n] x ∈ S) :
    ∃ k : ℕ, n = cumulativeReturnTime f S k x := by
  classical
  have hmono : StrictMono fun k ↦ cumulativeReturnTime f S k x := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [cumulativeReturnTime_succ]
    have hpos := (hret k).firstReturnTime_pos
    omega
  have hex : ∃ m : ℕ, n < cumulativeReturnTime f S (m + 1) x :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hmono.id_le (n + 1))⟩
  have hk_upper : n < cumulativeReturnTime f S (Nat.find hex + 1) x := Nat.find_spec hex
  have hk_lower : cumulativeReturnTime f S (Nat.find hex) x ≤ n := by
    cases hfind : Nat.find hex with
    | zero => simp
    | succ j => exact not_lt.mp (Nat.find_min hex (hfind ▸ Nat.lt_succ_self j))
  rcases eq_or_lt_of_le hk_lower with heq | hlt
  · exact ⟨Nat.find hex, heq.symm⟩
  · exact (not_mem_of_cumulativeReturnTime_lt_lt_of_returnsTo (hret (Nat.find hex))
      hlt hk_upper hmem).elim

/-- **Complete Visit-Time Characterization**: under `PaperLib.Dynamics.AllReturnOn` $f$ $S$ and $x
\in S$, an iterate $f^{[n]}(x)$ belongs to $S$ if and only if $n = \tau_S^{(k)}(x)$ for some $k \in
\mathbb{N}$. -/
theorem AllReturnOn.iterate_mem_iff_exists_cumulativeReturnTime {f : X → X} {S : Set X}
    (hS : AllReturnOn f S) {x : X} (hx : x ∈ S) (n : ℕ) :
    f^[n] x ∈ S ↔ ∃ k : ℕ, n = cumulativeReturnTime f S k x := by
  refine ⟨exists_cumulativeReturnTime_eq_of_mem
    (fun k ↦ hS.returnsTo (hS.iterate_firstReturnMap_mem hx k)), ?_⟩
  rintro ⟨k, rfl⟩
  exact hS.iterate_cumulativeReturnTime_mem hx k

/-- Any periodic point $x$ of `PaperLib.Dynamics.firstReturnMap` $f$ $S$ of period $m$ is a periodic
point of $f$ of period `PaperLib.Dynamics.cumulativeReturnTime` $f$ $S$ $m$ $x$. -/
theorem isPeriodicPt_cumulativeReturnTime {f : X → X} {S : Set X} {m : ℕ} {x : X}
    (hper : Function.IsPeriodicPt (firstReturnMap f S) m x) :
    Function.IsPeriodicPt f (cumulativeReturnTime f S m x) x := by
  change f^[cumulativeReturnTime f S m x] x = x
  rw [← iterate_firstReturnMap]
  exact hper.eq

/-- If $x$ returns to $S$ and is periodic of period $m \ge 1$ under
`PaperLib.Dynamics.firstReturnMap` $f$ $S$, then $x$ is periodic under $f$ of period
$\tau_S^{(m)}(x) \ge 1$. -/
theorem ReturnsTo.isPeriodicPt_cumulativeReturnTime {f : X → X} {S : Set X} {x : X}
    (h : ReturnsTo f S x) {m : ℕ} (hm : 1 ≤ m)
    (hper : Function.IsPeriodicPt (firstReturnMap f S) m x) :
    1 ≤ cumulativeReturnTime f S m x ∧ Function.IsPeriodicPt f (cumulativeReturnTime f S m x) x :=
  ⟨(h.firstReturnTime_pos.trans_eq (cumulativeReturnTime_one f S x).symm).trans
    (monotone_cumulativeReturnTime f S x hm),
    PaperLib.Dynamics.isPeriodicPt_cumulativeReturnTime hper⟩

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$, if $x \in S$ is periodic of period $m \ge 1$
under `PaperLib.Dynamics.firstReturnMap` $f$ $S$, then $x$ is periodic under $f$ of period
$\tau_S^{(m)}(x) \ge 1$. -/
theorem AllReturnOn.isPeriodicPt_cumulativeReturnTime {f : X → X} {S : Set X} (hS : AllReturnOn f S)
    {x : X} (hx : x ∈ S) {m : ℕ} (hm : 1 ≤ m)
    (hper : Function.IsPeriodicPt (firstReturnMap f S) m x) :
    1 ≤ cumulativeReturnTime f S m x ∧ Function.IsPeriodicPt f (cumulativeReturnTime f S m x) x :=
  (hS.returnsTo hx).isPeriodicPt_cumulativeReturnTime hm hper

/-- **Converse Periodic-Point Correspondence**: if $x \in S$ is periodic under $f$ of period
$n \ge 1$, then there exists $m$ with $1 \le m \le n$ such that $\tau_S^{(m)}(x) = n$ and $x$ is
periodic of period $m$ under `PaperLib.Dynamics.firstReturnMap` $f$ $S$. -/
theorem exists_isPeriodicPt_firstReturnMap_of_isPeriodicPt {f : X → X} {S : Set X} {n : ℕ} {x : X}
    (hn : 1 ≤ n) (hx : x ∈ S) (hper : Function.IsPeriodicPt f n x) :
    ∃ m ≥ 1, m ≤ n ∧ cumulativeReturnTime f S m x = n ∧
      Function.IsPeriodicPt (firstReturnMap f S) m x := by
  have horb : ∀ k : ℕ, (firstReturnMap f S)^[k] x ∈ S ∧
      Function.IsPeriodicPt f n ((firstReturnMap f S)^[k] x) := by
    intro k
    induction k with
    | zero => exact ⟨hx, hper⟩
    | succ k ih =>
      have hret_k : ReturnsTo f S ((firstReturnMap f S)^[k] x) :=
        ⟨n, hn, by rw [ih.2.eq]; exact ih.1⟩
      rw [Function.iterate_succ_apply']
      exact ⟨hret_k.firstReturnMap_mem, ih.2.apply_iterate _⟩
  have hret : ∀ k : ℕ, ReturnsTo f S ((firstReturnMap f S)^[k] x) :=
    fun k ↦ ⟨n, hn, by rw [(horb k).2.eq]; exact (horb k).1⟩
  have hmem_n : f^[n] x ∈ S := by rwa [hper.eq]
  rcases exists_cumulativeReturnTime_eq_of_mem hret hmem_n with ⟨m, hmn⟩
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hmn
      omega
    · omega
  have hmono : StrictMono fun k ↦ cumulativeReturnTime f S k x := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [cumulativeReturnTime_succ]
    have hpos := (hret k).firstReturnTime_pos
    omega
  have hmn_le : m ≤ n := hmn ▸ hmono.id_le m
  have hper_F : Function.IsPeriodicPt (firstReturnMap f S) m x := by
    change (firstReturnMap f S)^[m] x = x
    rw [iterate_firstReturnMap, ← hmn]
    exact hper.eq
  exact ⟨m, hm1, hmn_le, hmn.symm, hper_F⟩

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$, the periodic points of
`PaperLib.Dynamics.firstReturnMap` $f$ $S$ inside $S$ coincide with the periodic points of $f$
inside $S$. -/
theorem AllReturnOn.periodicPts_firstReturnMap_inter_eq {f : X → X} {S : Set X}
    (hS : AllReturnOn f S) :
    Function.periodicPts (firstReturnMap f S) ∩ S = Function.periodicPts f ∩ S := by
  ext x
  simp only [Set.mem_inter_iff, Function.mem_periodicPts]
  refine ⟨fun ⟨⟨m, hm, hper⟩, hx⟩ ↦ ?_, fun ⟨⟨n, hn, hper⟩, hx⟩ ↦ ?_⟩
  · rcases hS.isPeriodicPt_cumulativeReturnTime hx hm hper with ⟨hc, hper_f⟩
    exact ⟨⟨cumulativeReturnTime f S m x, hc, hper_f⟩, hx⟩
  · rcases exists_isPeriodicPt_firstReturnMap_of_isPeriodicPt hn hx hper with ⟨m, hm, -, -, hper_F⟩
    exact ⟨⟨m, hm, hper_F⟩, hx⟩

end CumulativeReturnAndIterates

section OrbitTrace

variable {X : Type*}

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$ and $x \in S$, the forward orbit of $x$ under
`PaperLib.Dynamics.firstReturnMap` $f$ $S$ equals the intersection of the forward $f$-orbit of $x$
with $S$. -/
theorem AllReturnOn.range_iterate_firstReturnMap {f : X → X} {S : Set X} (hS : AllReturnOn f S)
    {x : X} (hx : x ∈ S) :
    Set.range (fun k : ℕ ↦ (firstReturnMap f S)^[k] x) = Set.range (fun n : ℕ ↦ f^[n] x) ∩ S := by
  ext y
  simp only [Set.mem_range, Set.mem_inter_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨cumulativeReturnTime f S k x, (iterate_firstReturnMap f S k x).symm⟩,
      hS.iterate_firstReturnMap_mem hx k⟩
  · rintro ⟨⟨n, rfl⟩, hmem⟩
    rcases (hS.iterate_mem_iff_exists_cumulativeReturnTime hx n).mp hmem with ⟨k, rfl⟩
    exact ⟨k, iterate_firstReturnMap f S k x⟩

end OrbitTrace

section OmegaLimit

variable {X : Type*} [TopologicalSpace X]

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$ and $x \in S$, an interior point $y \in
\mathrm{int}(S)$ lies in the forward $f$-orbit closure of $x$ if and only if $y$ lies in the forward
$(F_S)$-orbit closure of $x$. -/
theorem AllReturnOn.mem_closure_range_iterate_iff_of_mem_interior {f : X → X} {S : Set X}
    (hS : AllReturnOn f S) {x : X} (hx : x ∈ S) {y : X} (hy : y ∈ interior S) :
    y ∈ closure (Set.range fun n : ℕ ↦ f^[n] x) ↔
      y ∈ closure (Set.range fun k : ℕ ↦ (firstReturnMap f S)^[k] x) := by
  constructor
  · intro hy_cl
    rw [mem_closure_iff_nhds] at hy_cl ⊢
    intro U hU
    have hUS : U ∩ S ∈ 𝓝 y := Filter.inter_mem hU (mem_interior_iff_mem_nhds.mp hy)
    rcases hy_cl (U ∩ S) hUS with ⟨z, ⟨hzU, hzS⟩, hz_orb⟩
    refine ⟨z, hzU, ?_⟩
    rw [hS.range_iterate_firstReturnMap hx]
    exact ⟨hz_orb, hzS⟩
  · refine fun hy_cl ↦ closure_mono ?_ hy_cl
    rw [hS.range_iterate_firstReturnMap hx]
    exact Set.inter_subset_left

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$ and $x \in S$, the $\omega$-limit set of $\{x\}$
under `PaperLib.Dynamics.firstReturnMap` $f$ $S$ is contained in the $\omega$-limit set of $\{x\}$
under $f$. -/
theorem AllReturnOn.omegaLimit_firstReturnMap_subset {f : X → X} {S : Set X} (hS : AllReturnOn f S)
    {x : X} (hx : x ∈ S) :
    omegaLimit Filter.atTop (fun k z ↦ (firstReturnMap f S)^[k] z) {x} ⊆
      omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x} := by
  intro y hy
  simp_rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently,
    Filter.frequently_atTop] at hy ⊢
  intro U hU M
  rcases hy U hU M with ⟨k, hkM, hkU⟩
  refine ⟨cumulativeReturnTime f S k x, hkM.trans (hS.le_cumulativeReturnTime hx k), ?_⟩
  rwa [← iterate_firstReturnMap]

/-- **Poincaré First-Return $\omega$-Limit Theorem**: under `PaperLib.Dynamics.AllReturnOn` $f$ $S$
and $x \in S$, an interior point $y \in \mathrm{int}(S)$ belongs to $\omega_f(\{x\})$ if and only if
$y$ belongs to $\omega_{F_S}(\{x\})$. -/
theorem AllReturnOn.mem_omegaLimit_iff_of_mem_interior {f : X → X} {S : Set X}
    (hS : AllReturnOn f S) {x : X} (hx : x ∈ S) {y : X} (hy : y ∈ interior S) :
    y ∈ omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x} ↔
      y ∈ omegaLimit Filter.atTop (fun k z ↦ (firstReturnMap f S)^[k] z) {x} := by
  refine ⟨fun hy_om ↦ ?_, fun hy_om ↦ hS.omegaLimit_firstReturnMap_subset hx hy_om⟩
  simp_rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently,
    Filter.frequently_atTop] at hy_om ⊢
  intro U hU M
  have hUS : U ∩ S ∈ 𝓝 y := Filter.inter_mem hU (mem_interior_iff_mem_nhds.mp hy)
  rcases hy_om (U ∩ S) hUS (cumulativeReturnTime f S M x) with ⟨n, hnM, hnU, hnS⟩
  rcases (hS.iterate_mem_iff_exists_cumulativeReturnTime hx n).mp hnS with ⟨k, rfl⟩
  have hMk : M ≤ k := (hS.strictMono_cumulativeReturnTime hx).le_iff_le.mp hnM
  refine ⟨k, hMk, ?_⟩
  rwa [iterate_firstReturnMap]

/-- Under `PaperLib.Dynamics.AllReturnOn` $f$ $S$ and $x \in S$, the $\omega$-limit sets of $\{x\}$
under `PaperLib.Dynamics.firstReturnMap` $f$ $S$ and under $f$ have identical traces on `interior
S`. -/
theorem AllReturnOn.omegaLimit_firstReturnMap_inter_interior_eq {f : X → X} {S : Set X}
    (hS : AllReturnOn f S) {x : X} (hx : x ∈ S) :
    omegaLimit Filter.atTop (fun k z ↦ (firstReturnMap f S)^[k] z) {x} ∩ interior S =
      omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x} ∩ interior S := by
  ext y
  simp only [Set.mem_inter_iff]
  exact ⟨fun ⟨hy, hy_int⟩ ↦ ⟨hS.omegaLimit_firstReturnMap_subset hx hy, hy_int⟩,
    fun ⟨hy, hy_int⟩ ↦ ⟨(hS.mem_omegaLimit_iff_of_mem_interior hx hy_int).mp hy, hy_int⟩⟩

/-- When $S$ is open and satisfies `PaperLib.Dynamics.AllReturnOn` $f$ $S$, the $\omega$-limit sets
of $\{x\}$ ($x \in S$) under `PaperLib.Dynamics.firstReturnMap` $f$ $S$ and under $f$ agree on $S$.
-/
theorem AllReturnOn.omegaLimit_firstReturnMap_inter_eq_of_isOpen {f : X → X} {S : Set X}
    (hS : AllReturnOn f S) (hSo : IsOpen S) {x : X} (hx : x ∈ S) :
    omegaLimit Filter.atTop (fun k z ↦ (firstReturnMap f S)^[k] z) {x} ∩ S =
      omegaLimit Filter.atTop (fun n z ↦ f^[n] z) {x} ∩ S := by
  simpa only [hSo.interior_eq] using hS.omegaLimit_firstReturnMap_inter_interior_eq hx

end OmegaLimit

section Witnesses

/-- Every strictly positive real $x > 0$ returns to $(0, \infty)$ under the involution
$y \mapsto -y$ (at step $n = 2$). -/
theorem returnsTo_neg_Ioi_zero {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    ReturnsTo (fun y : ℝ ↦ -y) (Set.Ioi 0) x :=
  ⟨2, by omega, by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply,
    neg_neg] using hx⟩

/-- Every point of $(0, \infty)$ returns to $(0, \infty)$ under $y \mapsto -y$. -/
theorem allReturnOn_neg_Ioi_zero : AllReturnOn (fun y : ℝ ↦ -y) (Set.Ioi (0 : ℝ)) :=
  fun _ hx ↦ returnsTo_neg_Ioi_zero hx

/-- Under $y \mapsto -y$, every $x \in (0, \infty)$ has first-return time $2$ into $(0, \infty)$. -/
theorem firstReturnTime_neg_Ioi_zero {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    firstReturnTime (fun y : ℝ ↦ -y) (Set.Ioi 0) x = 2 := by
  rw [firstReturnTime_eq_iff (by omega : 1 ≤ 2)]
  refine ⟨by simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply, neg_neg]
    using hx, fun k hk1 hk2 ↦ ?_⟩
  have hk_eq : k = 1 := by omega
  subst hk_eq
  simp only [Function.iterate_one, Set.mem_Ioi, not_lt]
  exact neg_nonpos.mpr (le_of_lt hx)

/-- Under $y \mapsto -y$, the Poincaré first-return map on $(0, \infty)$ fixes every
$x \in (0, \infty)$. -/
theorem firstReturnMap_neg_Ioi_zero {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    firstReturnMap (fun y : ℝ ↦ -y) (Set.Ioi 0) x = x := by
  rw [firstReturnMap_eq_of_firstReturnTime_eq (firstReturnTime_neg_Ioi_zero hx)]
  simp

/-- On $(0, \infty)$, the Poincaré first-return map of $y \mapsto -y$ agrees with `id`. -/
theorem eqOn_firstReturnMap_neg_Ioi_zero :
    Set.EqOn (firstReturnMap (fun y : ℝ ↦ -y) (Set.Ioi 0)) id (Set.Ioi (0 : ℝ)) :=
  fun _ hx ↦ firstReturnMap_neg_Ioi_zero hx

/-- Under $y \mapsto -y$ on $(0, \infty)$, the $k$-th cumulative return time at $x > 0$ equals
$2k$. -/
theorem cumulativeReturnTime_neg_Ioi_zero {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) (k : ℕ) :
    cumulativeReturnTime (fun y : ℝ ↦ -y) (Set.Ioi 0) k x = 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hiter : (firstReturnMap (fun y : ℝ ↦ -y) (Set.Ioi 0))^[k] x = x := by
      have hfix : Function.IsFixedPt (firstReturnMap (fun y : ℝ ↦ -y) (Set.Ioi 0)) x :=
        firstReturnMap_neg_Ioi_zero hx
      exact (hfix.iterate k).eq
    rw [cumulativeReturnTime_succ, ih, hiter, firstReturnTime_neg_Ioi_zero hx]
    omega

private lemma iterate_add_one_real (n : ℕ) (x : ℝ) :
    (fun y : ℝ ↦ y + 1)^[n] x = x + (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Nat.cast_add, Nat.cast_one, add_assoc]

/-- Under the unit shift $x \mapsto x + 1$ on $\mathbb{R}$, the boundary point $0 \in (-\infty, 0]$
does not satisfy `PaperLib.Dynamics.ReturnsTo` on $(-\infty, 0]$. -/
theorem not_returnsTo_add_one_Iic_zero :
    ¬ ReturnsTo (fun x : ℝ ↦ x + 1) (Set.Iic 0) (0 : ℝ) := by
  rintro ⟨n, hn, hmem⟩
  rw [iterate_add_one_real, zero_add, Set.mem_Iic] at hmem
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact not_le_of_gt hn_pos hmem

/-- The unit shift $x \mapsto x + 1$ on $\mathbb{R}$ does not satisfy
`PaperLib.Dynamics.AllReturnOn` on $(-\infty, 0]$. -/
theorem not_allReturnOn_add_one_Iic_zero :
    ¬ AllReturnOn (fun x : ℝ ↦ x + 1) (Set.Iic (0 : ℝ)) :=
  fun h ↦ not_returnsTo_add_one_Iic_zero (h.returnsTo le_rfl)

/-- Because $0$ does not return to $(-\infty, 0]$ under $x \mapsto x + 1$, its guarded
`PaperLib.Dynamics.firstReturnTime` evaluates to $0$. -/
theorem firstReturnTime_add_one_Iic_zero :
    firstReturnTime (fun x : ℝ ↦ x + 1) (Set.Iic 0) (0 : ℝ) = 0 :=
  firstReturnTime_eq_zero_of_not_returnsTo not_returnsTo_add_one_Iic_zero

end Witnesses

end PaperLib.Dynamics
