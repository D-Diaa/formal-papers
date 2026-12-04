module

public import PaperLib.Topology.FixedPoint.Wardowski

/-!
# Fixed Circles, Fixed Discs, and Single-Valued $F_c$-Contractions

This module develops fixed circles and fixed discs on pseudometric and metric spaces using
Mathlib's `Metric.sphere` and `Metric.closedBall`, the minimal non-fixed displacement radius
$r(T) = \inf \{d(x, Tx) : Tx \neq x\}$, single-valued Wardowski $F_c$-contractions
(`IsFCircleContractionAt`, `IsFCircleContraction`) and their fixed-circle / fixed-disc theorem,
the Ćirić displacement quantity $m(x, y)$ (`ciricMax`), single-valued Ćirić-type $F_c$-contractions
(`IsCiricFCircleContractionAt`, `IsCiricFCircleContraction`), both the faithful and unconditional
half-radius / sharply repaired full-radius fixed-circle theorems, a machine-checked counterexample
to the unrepaired sub-radius statement, and `[Nontrivial]` witnesses on $\mathbb{R}$.

## Main declarations

- `Function.IsFixedCircle`, `Function.IsFixedDisc`, `fixedCircleRadius`: fixed circles on
  `Metric.sphere x₀ r`, fixed discs on `Metric.closedBall x₀ r`, and the minimal non-fixed
  displacement radius $r(T) = \inf \{d(x, Tx) : Tx \neq x\}$.
- `IsFCircleContractionAt`, `IsFCircleContraction`,
  `IsFCircleContractionAt.isFixedDisc_fixedCircleRadius`: single-valued $F_c$-contractions
  centered at $x_0$ and the fixed-disc / fixed-circle existence theorem.
- `ciricMax`, `IsCiricFCircleContractionAt`, `IsCiricFCircleContraction`,
  `IsFCircleContractionAt.isCiricFCircleContractionAt`,
  `IsCiricFCircleContractionAt.isFixedCircle_fixedCircleRadius`,
  `IsCiricFCircleContractionAt.isFixedDisc_half_fixedCircleRadius`,
  `IsCiricFCircleContractionAt.isFixedCircle_of_le_of_dist_le`: Ćirić quantity $m(x, y)$,
  Ćirić-type $F_c$-contractions, hierarchy bridge, faithful fixed-circle theorem on $C_{x_0, r}$,
  unconditional half-radius fixed disc $D_{x_0, r/2}$, and sharp repaired sub-radius/disc theorems.
- `ciricCounterexampleMap`, `not_isFixedCircle_ciricCounterexampleMap`, `fCircleWitnessMap`:
  counterexample refuting the unrepaired $\rho < r$ claim and `[Nontrivial]` witnesses on
  $\mathbb{R}$.

## Implementation notes

For a single-valued Ćirić-type $F_c$-contraction $T$ centered at $x_0$ with minimal non-fixed
displacement radius $r = r(T)$, the closed half-radius disc $D_{x_0, r/2}$ is fixed unconditionally
(`IsCiricFCircleContraction.isFixedDisc_half_fixedCircleRadius`), and any sub-radius sphere
$C_{x_0, \rho}$ with $\rho \le r$ is fixed whenever $d(x_0, Tx) \le r$ on $C_{x_0, \rho}$
(`IsCiricFCircleContraction.isFixedCircle_of_le_of_dist_le`). The boundary condition on
$d(x_0, Tx)$ is sharp for $r / 2 < \rho < r$, as witnessed on $\mathbb{R}$ by
`ciricCounterexampleMap` (`not_isFixedCircle_ciricCounterexampleMap`).

## References

- Lj. B. Ćirić, *A generalization of Banach's contraction principle*, Proc. Amer. Math. Soc.
  **45** (1974), 267–273. doi:10.1090/s0002-9939-1974-0356011-2
- K. Goebel and W. A. Kirk, *Topics in Metric Fixed Point Theory*, Cambridge University Press,
  1990. ISBN 9780521382892, doi:10.1017/cbo9780511526152
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, 2003. ISBN 9781441918055,
  doi:10.1007/978-0-387-21593-8
- N. Taş, N. Y. Özgür, and N. Mlaiki, *New types of $F_c$-contractions and the fixed-circle
  problem*, Mathematics **6** (2018), 188. doi:10.3390/math6100188
- N. Y. Özgür and N. Taş, *Some fixed-circle theorems on metric spaces*, Bull. Malays. Math. Sci.
  Soc. **42** (2019), 1433–1449. doi:10.1007/s40840-017-0555-z
- D. Wardowski, *Fixed points of a new type of contractive mappings in complete metric spaces*,
  Fixed Point Theory Appl. (2012), 2012:94. doi:10.1186/1687-1812-2012-94
-/

@[expose] public section

namespace Function

section FixedCirclePseudo

variable {X : Type*} [PseudoMetricSpace X] {T : X → X} {x₀ : X} {r r₁ r₂ ρ : ℝ}

/-- A circle `Metric.sphere x₀ r` is a *fixed circle* of $T : X \to X$ if $T(x) = x$ for every
$x \in \mathrm{sphere}(x_0, r)$. -/
def IsFixedCircle (T : X → X) (x₀ : X) (r : ℝ) : Prop :=
  ∀ x ∈ Metric.sphere x₀ r, T x = x

/-- A closed disc `Metric.closedBall x₀ r` is a *fixed disc* of $T : X \to X$ if $T(x) = x$ for
every $x \in \overline{B}(x_0, r)$. -/
def IsFixedDisc (T : X → X) (x₀ : X) (r : ℝ) : Prop :=
  ∀ x ∈ Metric.closedBall x₀ r, T x = x

lemma isFixedCircle_def (T : X → X) (x₀ : X) (r : ℝ) :
    IsFixedCircle T x₀ r = ∀ x ∈ Metric.sphere x₀ r, T x = x := rfl

@[grind =]
lemma isFixedCircle_iff : IsFixedCircle T x₀ r ↔ ∀ x ∈ Metric.sphere x₀ r, T x = x := Iff.rfl

lemma isFixedDisc_def (T : X → X) (x₀ : X) (r : ℝ) :
    IsFixedDisc T x₀ r = ∀ x ∈ Metric.closedBall x₀ r, T x = x := rfl

@[grind =]
lemma isFixedDisc_iff : IsFixedDisc T x₀ r ↔ ∀ x ∈ Metric.closedBall x₀ r, T x = x := Iff.rfl

lemma isFixedCircle_iff_isFixedPt :
    IsFixedCircle T x₀ r ↔ ∀ x ∈ Metric.sphere x₀ r, IsFixedPt T x := Iff.rfl

lemma isFixedDisc_iff_isFixedPt :
    IsFixedDisc T x₀ r ↔ ∀ x ∈ Metric.closedBall x₀ r, IsFixedPt T x := Iff.rfl

lemma IsFixedCircle.apply_eq (h : IsFixedCircle T x₀ r) {x : X} (hx : x ∈ Metric.sphere x₀ r) :
    T x = x := h x hx

lemma IsFixedDisc.apply_eq (h : IsFixedDisc T x₀ r) {x : X} (hx : x ∈ Metric.closedBall x₀ r) :
    T x = x := h x hx

/-- Every fixed disc fixes its boundary circle. -/
lemma IsFixedDisc.isFixedCircle (h : IsFixedDisc T x₀ r) : IsFixedCircle T x₀ r :=
  fun x hx ↦ h x (Metric.sphere_subset_closedBall hx)

/-- Monotonicity of fixed discs with respect to radius. -/
lemma IsFixedDisc.mono (h : IsFixedDisc T x₀ r₂) (hr : r₁ ≤ r₂) : IsFixedDisc T x₀ r₁ :=
  fun x hx ↦ h x (Metric.closedBall_subset_closedBall hr hx)

/-- A fixed disc of radius $r$ fixes every circle of radius $\rho \le r$. -/
lemma IsFixedDisc.isFixedCircle_of_le (h : IsFixedDisc T x₀ r) (hρ : ρ ≤ r) :
    IsFixedCircle T x₀ ρ := (h.mono hρ).isFixedCircle

/-- Every fixed disc of nonnegative radius fixes its center $x_0$. -/
lemma IsFixedDisc.apply_center (h : IsFixedDisc T x₀ r) (hr : 0 ≤ r) : T x₀ = x₀ :=
  h x₀ (Metric.mem_closedBall_self hr)

/-- Every circle of negative radius is vacuously a fixed circle. -/
lemma isFixedCircle_of_neg (hr : r < 0) : IsFixedCircle T x₀ r :=
  fun _ hx ↦ absurd hr (Metric.nonneg_of_mem_sphere hx).not_gt

/-- Every closed disc of negative radius is vacuously a fixed disc. -/
lemma isFixedDisc_of_neg (hr : r < 0) : IsFixedDisc T x₀ r :=
  fun _ hx ↦ absurd hr (Metric.nonneg_of_mem_closedBall hx).not_gt

@[simp]
lemma isFixedCircle_id (x₀ : X) (r : ℝ) : IsFixedCircle (id : X → X) x₀ r := fun _ _ ↦ rfl

@[simp]
lemma isFixedDisc_id (x₀ : X) (r : ℝ) : IsFixedDisc (id : X → X) x₀ r := fun _ _ ↦ rfl

end FixedCirclePseudo

section FixedCircleMetric

variable {X : Type*} [MetricSpace X] {T : X → X} {x₀ : X}

/-- On a metric space, fixing the radius-$0$ sphere at $x_0$ is equivalent to $T(x_0) = x_0$. -/
@[simp]
lemma isFixedCircle_zero_iff : IsFixedCircle T x₀ 0 ↔ T x₀ = x₀ := by
  refine ⟨fun h ↦ h x₀ (by simp), fun h x hx ↦ ?_⟩
  rw [Metric.mem_sphere, dist_eq_zero] at hx
  rw [hx, h]

/-- On a metric space, fixing the radius-$0$ closed ball at $x_0$ is equivalent to
$T(x_0) = x_0$. -/
@[simp]
lemma isFixedDisc_zero_iff : IsFixedDisc T x₀ 0 ↔ T x₀ = x₀ := by
  refine ⟨fun h ↦ h.apply_center le_rfl, fun h x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_le_zero] at hx
  rw [hx, h]

end FixedCircleMetric

end Function

section FixedCircleRadius

variable {X : Type*} [PseudoMetricSpace X] {T : X → X}

/-- The minimal non-fixed displacement radius $r(T) = \inf \{d(x, Tx) : Tx \neq x\}$ on a
pseudometric space (defaulting to $0$ via `Real.sInf ∅` when every point is fixed). -/
noncomputable def fixedCircleRadius (T : X → X) : ℝ :=
  sInf ((fun x ↦ dist x (T x)) '' {x | T x ≠ x})

lemma fixedCircleRadius_def (T : X → X) :
    fixedCircleRadius T = sInf ((fun x ↦ dist x (T x)) '' {x | T x ≠ x}) := rfl

lemma bddBelow_image_dist_ne (T : X → X) :
    BddBelow ((fun x ↦ dist x (T x)) '' {x | T x ≠ x}) :=
  ⟨0, fun _ ⟨_, _, hy⟩ ↦ hy ▸ dist_nonneg⟩

lemma fixedCircleRadius_nonneg (T : X → X) : 0 ≤ fixedCircleRadius T :=
  Real.sInf_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ dist_nonneg

lemma fixedCircleRadius_le_dist_of_ne {x : X} (hx : T x ≠ x) :
    fixedCircleRadius T ≤ dist x (T x) :=
  csInf_le (bddBelow_image_dist_ne T) ⟨x, hx, rfl⟩

/-- If $T$ fixes every point of $X$, then `fixedCircleRadius T = 0`. -/
lemma fixedCircleRadius_eq_zero_of_all_fixed (h : ∀ x, T x = x) :
    fixedCircleRadius T = 0 := by
  have hempty : {x : X | T x ≠ x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hx (h x)
  rw [fixedCircleRadius_def, hempty, Set.image_empty, Real.sInf_empty]

@[simp]
lemma fixedCircleRadius_id : fixedCircleRadius (id : X → X) = 0 :=
  fixedCircleRadius_eq_zero_of_all_fixed fun _ ↦ rfl

/-- Any point whose displacement is strictly smaller than `fixedCircleRadius T` is fixed by $T$. -/
lemma apply_eq_of_dist_lt_fixedCircleRadius {x : X} (hlt : dist x (T x) < fixedCircleRadius T) :
    T x = x := by
  by_contra hne
  exact (fixedCircleRadius_le_dist_of_ne hne).not_gt hlt

lemma le_fixedCircleRadius_iff_of_exists_ne (hne : ∃ x, T x ≠ x) {c : ℝ} :
    c ≤ fixedCircleRadius T ↔ ∀ x, T x ≠ x → c ≤ dist x (T x) := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [fixedCircleRadius_def, le_csInf_iff (bddBelow_image_dist_ne T) ⟨dist x₀ (T x₀), x₀, hx₀, rfl⟩]
  exact ⟨fun h x hx ↦ h (dist x (T x)) ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hy⟩ ↦ hy ▸ h x hx⟩

/-- If $a \in X$ is the unique point not fixed by $T$, then `fixedCircleRadius T = dist a (T a)`. -/
lemma fixedCircleRadius_eq_of_unique_ne {a : X} (ha : T a ≠ a) (huniq : ∀ x, x ≠ a → T x = x) :
    fixedCircleRadius T = dist a (T a) := by
  have hset : {x : X | T x ≠ x} = {a} := Set.ext fun x ↦
    ⟨fun hx ↦ by_contra fun hne ↦ hx (huniq x hne), fun hx ↦ hx.symm ▸ ha⟩
  rw [fixedCircleRadius_def, hset, Set.image_singleton, csInf_singleton]

end FixedCircleRadius

section FCircleContractionPseudo

open Set

variable {X : Type*} [PseudoMetricSpace X] {F : ℝ → ℝ} {t : ℝ} {x₀ : X} {T : X → X}

/-- A self-mapping $T : X \to X$ on a pseudometric space is an *$(F, t)$-circle contraction
centered at $x_0$* if $F \in \mathcal{F}$, $t > 0$, and whenever $d(x, Tx) > 0$ one has
$d(x_0, x) > 0$ and $t + F(d(x, Tx)) \le F(d(x_0, x))$. The guard $d(x_0, x) > 0$ keeps $F$ on its
domain $(0, \infty)$ even at $x = x_0$. -/
def IsFCircleContractionAt (F : ℝ → ℝ) (t : ℝ) (x₀ : X) (T : X → X) : Prop :=
  IsWardowskiFunction F ∧ 0 < t ∧
    ∀ x : X, 0 < dist x (T x) → 0 < dist x₀ x ∧ t + F (dist x (T x)) ≤ F (dist x₀ x)

lemma isFCircleContractionAt_def (F : ℝ → ℝ) (t : ℝ) (x₀ : X) (T : X → X) :
    IsFCircleContractionAt F t x₀ T = (IsWardowskiFunction F ∧ 0 < t ∧
      ∀ x : X, 0 < dist x (T x) → 0 < dist x₀ x ∧ t + F (dist x (T x)) ≤ F (dist x₀ x)) := rfl

@[grind =]
lemma isFCircleContractionAt_iff : IsFCircleContractionAt F t x₀ T ↔
    IsWardowskiFunction F ∧ 0 < t ∧
      ∀ x : X, 0 < dist x (T x) → 0 < dist x₀ x ∧ t + F (dist x (T x)) ≤ F (dist x₀ x) :=
  Iff.rfl

lemma IsFCircleContractionAt.isWardowskiFunction (h : IsFCircleContractionAt F t x₀ T) :
    IsWardowskiFunction F := h.1

lemma IsFCircleContractionAt.t_pos (h : IsFCircleContractionAt F t x₀ T) : 0 < t := h.2.1

lemma IsFCircleContractionAt.dist_center_pos (h : IsFCircleContractionAt F t x₀ T) {x : X}
    (hx : 0 < dist x (T x)) : 0 < dist x₀ x := (h.2.2 x hx).1

lemma IsFCircleContractionAt.add_dist_le (h : IsFCircleContractionAt F t x₀ T) {x : X}
    (hx : 0 < dist x (T x)) : t + F (dist x (T x)) ≤ F (dist x₀ x) := (h.2.2 x hx).2

/-- Congruence of `IsFCircleContractionAt` under pointwise agreement on $(0, \infty)$. -/
theorem IsFCircleContractionAt.congr {F₁ F₂ : ℝ → ℝ} (h : IsFCircleContractionAt F₁ t x₀ T)
    (heq : EqOn F₁ F₂ (Ioi 0)) : IsFCircleContractionAt F₂ t x₀ T := by
  refine ⟨h.1.congr heq, h.2.1, fun x hx ↦ ?_⟩
  obtain ⟨hpos, hle⟩ := h.2.2 x hx
  refine ⟨hpos, ?_⟩
  rwa [← heq hx, ← heq hpos]

/-- Equivalence of `IsFCircleContractionAt` under pointwise agreement on $(0, \infty)$. -/
theorem isFCircleContractionAt_congr {F₁ F₂ : ℝ → ℝ} (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsFCircleContractionAt F₁ t x₀ T ↔ IsFCircleContractionAt F₂ t x₀ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- A self-mapping $T : X \to X$ on a pseudometric space is an *$F_c$-contraction centered at
$x_0$* if there exist $F \in \mathcal{F}$ and $t > 0$ witnessing
`IsFCircleContractionAt F t x₀ T`. -/
def IsFCircleContraction (x₀ : X) (T : X → X) : Prop :=
  ∃ F t, IsFCircleContractionAt F t x₀ T

lemma isFCircleContraction_def (x₀ : X) (T : X → X) :
    IsFCircleContraction x₀ T = ∃ F t, IsFCircleContractionAt F t x₀ T := rfl

@[grind =]
lemma isFCircleContraction_iff :
    IsFCircleContraction x₀ T ↔ ∃ F t, IsFCircleContractionAt F t x₀ T := Iff.rfl

lemma IsFCircleContractionAt.isFCircleContraction (h : IsFCircleContractionAt F t x₀ T) :
    IsFCircleContraction x₀ T := ⟨F, t, h⟩

/-- Every $(F, t)$-circle contraction satisfies $d(x, Tx) < d(x_0, x)$ when $d(x, Tx) > 0$. -/
lemma IsFCircleContractionAt.dist_lt_dist_center (h : IsFCircleContractionAt F t x₀ T) {x : X}
    (hx : 0 < dist x (T x)) : dist x (T x) < dist x₀ x :=
  h.isWardowskiFunction.lt_of_add_le h.t_pos (h.add_dist_le hx) hx (h.dist_center_pos hx)

lemma IsFCircleContraction.dist_lt_dist_center (h : IsFCircleContraction x₀ T) {x : X}
    (hx : 0 < dist x (T x)) : dist x (T x) < dist x₀ x :=
  let ⟨_, _, hFt⟩ := h; hFt.dist_lt_dist_center hx

/-- On a pseudometric space, an $(F, t)$-circle contraction at $x_0$ has zero displacement at
$x_0$. -/
lemma IsFCircleContractionAt.dist_apply_center_eq_zero (h : IsFCircleContractionAt F t x₀ T) :
    dist x₀ (T x₀) = 0 := by
  by_contra hne
  have hlt := h.dist_center_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
  rw [dist_self] at hlt
  exact lt_irrefl 0 hlt

lemma IsFCircleContraction.dist_apply_center_eq_zero (h : IsFCircleContraction x₀ T) :
    dist x₀ (T x₀) = 0 :=
  let ⟨_, _, hFt⟩ := h; hFt.dist_apply_center_eq_zero

end FCircleContractionPseudo

section FCircleContractionMetric

variable {X : Type*} [MetricSpace X] {F : ℝ → ℝ} {t : ℝ} {x₀ : X} {T : X → X} {ρ : ℝ}

/-- On a metric space, every $(F, t)$-circle contraction centered at $x_0$ fixes $x_0$. -/
theorem IsFCircleContractionAt.apply_center (h : IsFCircleContractionAt F t x₀ T) : T x₀ = x₀ :=
  (dist_eq_zero.mp h.dist_apply_center_eq_zero).symm

/-- On a metric space, every $F_c$-contraction centered at $x_0$ fixes $x_0$. -/
theorem IsFCircleContraction.apply_center (h : IsFCircleContraction x₀ T) : T x₀ = x₀ :=
  let ⟨_, _, hFt⟩ := h; hFt.apply_center

/-- Pointwise fixed-disc criterion for $(F, t)$-circle contractions: every $x$ with
$d(x, x_0) \le r(T)$ satisfies $Tx = x$. -/
theorem IsFCircleContractionAt.apply_eq_of_dist_le_fixedCircleRadius
    (h : IsFCircleContractionAt F t x₀ T) {x : X} (hx : dist x x₀ ≤ fixedCircleRadius T) :
    T x = x := by
  by_contra hne
  have hpos : 0 < dist x (T x) := dist_pos.mpr (Ne.symm hne)
  have hr : fixedCircleRadius T ≤ dist x (T x) := fixedCircleRadius_le_dist_of_ne hne
  have hlt : dist x (T x) < dist x₀ x := h.dist_lt_dist_center hpos
  rw [dist_comm x₀ x] at hlt
  linarith

/-- Pointwise fixed-disc criterion for $F_c$-contractions: $d(x, x_0) \le r(T) \implies Tx = x$. -/
theorem IsFCircleContraction.apply_eq_of_dist_le_fixedCircleRadius
    (h : IsFCircleContraction x₀ T) {x : X} (hx : dist x x₀ ≤ fixedCircleRadius T) :
    T x = x :=
  let ⟨_, _, hFt⟩ := h; hFt.apply_eq_of_dist_le_fixedCircleRadius hx

/-- **Fixed-Disc Theorem for $(F, t)$-circle contractions** on a metric space. -/
theorem IsFCircleContractionAt.isFixedDisc_fixedCircleRadius
    (h : IsFCircleContractionAt F t x₀ T) : Function.IsFixedDisc T x₀ (fixedCircleRadius T) :=
  fun _ hx ↦ h.apply_eq_of_dist_le_fixedCircleRadius hx

/-- **Fixed-Disc Theorem for $F_c$-contractions** on a metric space. -/
theorem IsFCircleContraction.isFixedDisc_fixedCircleRadius (h : IsFCircleContraction x₀ T) :
    Function.IsFixedDisc T x₀ (fixedCircleRadius T) :=
  let ⟨_, _, hFt⟩ := h; hFt.isFixedDisc_fixedCircleRadius

/-- **Fixed-Circle Theorem for $(F, t)$-circle contractions** on `Metric.sphere x₀ (r(T))`. -/
theorem IsFCircleContractionAt.isFixedCircle_fixedCircleRadius
    (h : IsFCircleContractionAt F t x₀ T) : Function.IsFixedCircle T x₀ (fixedCircleRadius T) :=
  h.isFixedDisc_fixedCircleRadius.isFixedCircle

/-- **Fixed-Circle Theorem for $F_c$-contractions** on `Metric.sphere x₀ (r(T))`. -/
theorem IsFCircleContraction.isFixedCircle_fixedCircleRadius (h : IsFCircleContraction x₀ T) :
    Function.IsFixedCircle T x₀ (fixedCircleRadius T) :=
  h.isFixedDisc_fixedCircleRadius.isFixedCircle

/-- Every $(F, t)$-circle contraction fixes every circle of radius $\rho \le r(T)$. -/
theorem IsFCircleContractionAt.isFixedCircle_of_le (h : IsFCircleContractionAt F t x₀ T)
    (hρ : ρ ≤ fixedCircleRadius T) : Function.IsFixedCircle T x₀ ρ :=
  h.isFixedDisc_fixedCircleRadius.isFixedCircle_of_le hρ

/-- Every $F_c$-contraction fixes every circle of radius $\rho \le r(T)$. -/
theorem IsFCircleContraction.isFixedCircle_of_le (h : IsFCircleContraction x₀ T)
    (hρ : ρ ≤ fixedCircleRadius T) : Function.IsFixedCircle T x₀ ρ :=
  h.isFixedDisc_fixedCircleRadius.isFixedCircle_of_le hρ

/-- Every $(F, t)$-circle contraction fixes every circle of radius $\rho < r(T)$. -/
theorem IsFCircleContractionAt.isFixedCircle_of_lt (h : IsFCircleContractionAt F t x₀ T)
    (hρ : ρ < fixedCircleRadius T) : Function.IsFixedCircle T x₀ ρ :=
  h.isFixedCircle_of_le hρ.le

/-- Every $F_c$-contraction fixes every circle of radius $\rho < r(T)$. -/
theorem IsFCircleContraction.isFixedCircle_of_lt (h : IsFCircleContraction x₀ T)
    (hρ : ρ < fixedCircleRadius T) : Function.IsFixedCircle T x₀ ρ :=
  h.isFixedCircle_of_le hρ.le

end FCircleContractionMetric

section CiricMax

variable {X : Type*} [PseudoMetricSpace X] (T : X → X)

/-- Ćirić's generalized displacement quantity
$m(x, y) = \max \{d(x, y), d(x, Tx), d(y, Ty), \tfrac{1}{2}(d(x, Ty) + d(y, Tx))\}$. -/
noncomputable def ciricMax (T : X → X) (x y : X) : ℝ :=
  max (dist x y) (max (dist x (T x)) (max (dist y (T y)) ((dist x (T y) + dist y (T x)) / 2)))

lemma ciricMax_def : ciricMax T = fun x y ↦
    max (dist x y) (max (dist x (T x)) (max (dist y (T y)) ((dist x (T y) + dist y (T x)) / 2))) :=
  rfl

@[grind =]
lemma ciricMax_apply (x y : X) : ciricMax T x y =
    max (dist x y) (max (dist x (T x)) (max (dist y (T y)) ((dist x (T y) + dist y (T x)) / 2))) :=
  rfl

lemma ciricMax_nonneg (x y : X) : 0 ≤ ciricMax T x y :=
  le_max_of_le_left dist_nonneg

lemma dist_le_ciricMax (x y : X) : dist x y ≤ ciricMax T x y := le_max_left _ _

lemma dist_self_left_le_ciricMax (x y : X) : dist x (T x) ≤ ciricMax T x y :=
  le_trans (le_max_left _ _) (le_max_right _ _)

lemma dist_self_right_le_ciricMax (x y : X) : dist y (T y) ≤ ciricMax T x y :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma dist_avg_le_ciricMax (x y : X) : (dist x (T y) + dist y (T x)) / 2 ≤ ciricMax T x y :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))

lemma ciricMax_le_iff {x y : X} {c : ℝ} :
    ciricMax T x y ≤ c ↔ dist x y ≤ c ∧ dist x (T x) ≤ c ∧
      dist y (T y) ≤ c ∧ (dist x (T y) + dist y (T x)) / 2 ≤ c := by
  simp only [ciricMax_apply, max_le_iff]

/-- Symmetry of `ciricMax T x y` in $x$ and $y$. -/
lemma ciricMax_comm (x y : X) : ciricMax T x y = ciricMax T y x := by
  refine le_antisymm ?_ ?_
  · rw [ciricMax_le_iff]
    refine ⟨?_, dist_self_right_le_ciricMax T y x, dist_self_left_le_ciricMax T y x, ?_⟩
    · simpa only [dist_comm] using dist_le_ciricMax T y x
    · simpa only [add_comm] using dist_avg_le_ciricMax T y x
  · rw [ciricMax_le_iff]
    refine ⟨?_, dist_self_right_le_ciricMax T x y, dist_self_left_le_ciricMax T x y, ?_⟩
    · simpa only [dist_comm] using dist_le_ciricMax T x y
    · simpa only [add_comm] using dist_avg_le_ciricMax T x y

@[simp]
lemma ciricMax_self (x : X) : ciricMax T x x = dist x (T x) := by
  refine le_antisymm ?_ (dist_self_left_le_ciricMax T x x)
  rw [ciricMax_le_iff, dist_self]
  refine ⟨dist_nonneg, le_rfl, le_rfl, ?_⟩
  linarith

end CiricMax

section CiricFCircleContractionPseudo

open Set

variable {X : Type*} [PseudoMetricSpace X] {F : ℝ → ℝ} {t : ℝ} {x₀ : X} {T : X → X}

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Ćirić-type $(F, t)$-circle
contraction centered at $x_0$* if $F \in \mathcal{F}$, $t > 0$, and whenever $d(x, Tx) > 0$ one
has $t + F(d(x, Tx)) \le F(m(x, x_0))$. Note $d(x, Tx) > 0$ automatically gives
$m(x, x_0) \ge d(x, Tx) > 0$, keeping $F$ on $(0, \infty)$. -/
def IsCiricFCircleContractionAt (F : ℝ → ℝ) (t : ℝ) (x₀ : X) (T : X → X) : Prop :=
  IsWardowskiFunction F ∧ 0 < t ∧
    ∀ x : X, 0 < dist x (T x) → t + F (dist x (T x)) ≤ F (ciricMax T x x₀)

lemma isCiricFCircleContractionAt_def (F : ℝ → ℝ) (t : ℝ) (x₀ : X) (T : X → X) :
    IsCiricFCircleContractionAt F t x₀ T = (IsWardowskiFunction F ∧ 0 < t ∧
      ∀ x : X, 0 < dist x (T x) → t + F (dist x (T x)) ≤ F (ciricMax T x x₀)) := rfl

@[grind =]
lemma isCiricFCircleContractionAt_iff : IsCiricFCircleContractionAt F t x₀ T ↔
    IsWardowskiFunction F ∧ 0 < t ∧
      ∀ x : X, 0 < dist x (T x) → t + F (dist x (T x)) ≤ F (ciricMax T x x₀) := Iff.rfl

lemma IsCiricFCircleContractionAt.isWardowskiFunction
    (h : IsCiricFCircleContractionAt F t x₀ T) : IsWardowskiFunction F := h.1

lemma IsCiricFCircleContractionAt.t_pos (h : IsCiricFCircleContractionAt F t x₀ T) : 0 < t := h.2.1

lemma IsCiricFCircleContractionAt.add_dist_le (h : IsCiricFCircleContractionAt F t x₀ T) {x : X}
    (hx : 0 < dist x (T x)) : t + F (dist x (T x)) ≤ F (ciricMax T x x₀) := h.2.2 x hx

/-- Congruence of `IsCiricFCircleContractionAt` under pointwise agreement on $(0, \infty)$. -/
theorem IsCiricFCircleContractionAt.congr {F₁ F₂ : ℝ → ℝ}
    (h : IsCiricFCircleContractionAt F₁ t x₀ T) (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsCiricFCircleContractionAt F₂ t x₀ T := by
  refine ⟨h.1.congr heq, h.2.1, fun x hx ↦ ?_⟩
  have hmax_pos : 0 < ciricMax T x x₀ := lt_of_lt_of_le hx (dist_self_left_le_ciricMax T x x₀)
  have hle := h.2.2 x hx
  rwa [← heq hx, ← heq hmax_pos]

/-- Equivalence of `IsCiricFCircleContractionAt` under pointwise agreement on $(0, \infty)$. -/
theorem isCiricFCircleContractionAt_congr {F₁ F₂ : ℝ → ℝ} (heq : EqOn F₁ F₂ (Ioi 0)) :
    IsCiricFCircleContractionAt F₁ t x₀ T ↔ IsCiricFCircleContractionAt F₂ t x₀ T :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Ćirić-type $F_c$-contraction
centered at $x_0$* if there exist $F \in \mathcal{F}$ and $t > 0$ witnessing
`IsCiricFCircleContractionAt F t x₀ T`. -/
def IsCiricFCircleContraction (x₀ : X) (T : X → X) : Prop :=
  ∃ F t, IsCiricFCircleContractionAt F t x₀ T

lemma isCiricFCircleContraction_def (x₀ : X) (T : X → X) :
    IsCiricFCircleContraction x₀ T = ∃ F t, IsCiricFCircleContractionAt F t x₀ T := rfl

@[grind =]
lemma isCiricFCircleContraction_iff :
    IsCiricFCircleContraction x₀ T ↔ ∃ F t, IsCiricFCircleContractionAt F t x₀ T := Iff.rfl

lemma IsCiricFCircleContractionAt.isCiricFCircleContraction
    (h : IsCiricFCircleContractionAt F t x₀ T) : IsCiricFCircleContraction x₀ T := ⟨F, t, h⟩

/-- Every Ćirić-type $(F, t)$-circle contraction has $d(x, Tx) < m(x, x_0)$ if $d(x, Tx) > 0$. -/
lemma IsCiricFCircleContractionAt.dist_lt_ciricMax (h : IsCiricFCircleContractionAt F t x₀ T)
    {x : X} (hx : 0 < dist x (T x)) : dist x (T x) < ciricMax T x x₀ :=
  h.isWardowskiFunction.lt_of_add_le h.t_pos (h.add_dist_le hx) hx
    (lt_of_lt_of_le hx (dist_self_left_le_ciricMax T x x₀))

lemma IsCiricFCircleContraction.dist_lt_ciricMax (h : IsCiricFCircleContraction x₀ T) {x : X}
    (hx : 0 < dist x (T x)) : dist x (T x) < ciricMax T x x₀ :=
  let ⟨_, _, hFt⟩ := h; hFt.dist_lt_ciricMax hx

/-- On a pseudometric space, a Ćirić-type $(F, t)$-circle contraction fixes $x_0$ metrically. -/
lemma IsCiricFCircleContractionAt.dist_apply_center_eq_zero
    (h : IsCiricFCircleContractionAt F t x₀ T) : dist x₀ (T x₀) = 0 := by
  by_contra hne
  have hlt := h.dist_lt_ciricMax (lt_of_le_of_ne dist_nonneg (Ne.symm hne))
  rw [ciricMax_self] at hlt
  exact lt_irrefl _ hlt

lemma IsCiricFCircleContraction.dist_apply_center_eq_zero (h : IsCiricFCircleContraction x₀ T) :
    dist x₀ (T x₀) = 0 :=
  let ⟨_, _, hFt⟩ := h; hFt.dist_apply_center_eq_zero

/-- Every $(F, t)$-circle contraction is a Ćirić-type $(F, t)$-circle contraction. -/
theorem IsFCircleContractionAt.isCiricFCircleContractionAt (h : IsFCircleContractionAt F t x₀ T) :
    IsCiricFCircleContractionAt F t x₀ T := by
  refine ⟨h.isWardowskiFunction, h.t_pos, fun x hx ↦ ?_⟩
  have hpos : 0 < dist x₀ x := h.dist_center_pos hx
  have hle_max : dist x₀ x ≤ ciricMax T x x₀ := dist_comm x₀ x ▸ dist_le_ciricMax T x x₀
  exact (h.add_dist_le hx).trans
    ((h.isWardowskiFunction.le_iff_le hpos (hpos.trans_le hle_max)).mpr hle_max)

/-- Every $F_c$-contraction is a Ćirić-type $F_c$-contraction. -/
theorem IsFCircleContraction.isCiricFCircleContraction (h : IsFCircleContraction x₀ T) :
    IsCiricFCircleContraction x₀ T :=
  let ⟨_, _, hFt⟩ := h; hFt.isCiricFCircleContractionAt.isCiricFCircleContraction

end CiricFCircleContractionPseudo

section CiricFCircleContractionMetric

variable {X : Type*} [MetricSpace X] {F : ℝ → ℝ} {t : ℝ} {x₀ : X} {T : X → X} {ρ : ℝ}

/-- On a metric space, every Ćirić-type $(F, t)$-circle contraction at $x_0$ fixes $x_0$. -/
theorem IsCiricFCircleContractionAt.apply_center (h : IsCiricFCircleContractionAt F t x₀ T) :
    T x₀ = x₀ := (dist_eq_zero.mp h.dist_apply_center_eq_zero).symm

/-- On a metric space, every Ćirić-type $F_c$-contraction at $x_0$ fixes $x_0$. -/
theorem IsCiricFCircleContraction.apply_center (h : IsCiricFCircleContraction x₀ T) :
    T x₀ = x₀ :=
  let ⟨_, _, hFt⟩ := h; hFt.apply_center

/-- Pointwise fixedness criterion for Ćirić-type $(F, t)$-circle contractions:
$d(x, x_0) \le r(T)$ and $d(x_0, Tx) \le r(T)$ imply $Tx = x$. -/
theorem IsCiricFCircleContractionAt.apply_eq_of_dist_le_of_dist_center_le
    (h : IsCiricFCircleContractionAt F t x₀ T) {x : X}
    (hx : dist x x₀ ≤ fixedCircleRadius T) (hTx : dist x₀ (T x) ≤ fixedCircleRadius T) :
    T x = x := by
  by_contra hne
  have hpos : 0 < dist x (T x) := dist_pos.mpr (Ne.symm hne)
  have hr : fixedCircleRadius T ≤ dist x (T x) := fixedCircleRadius_le_dist_of_ne hne
  have hmax : ciricMax T x x₀ ≤ dist x (T x) := by
    rw [ciricMax_le_iff, h.apply_center, dist_self]
    refine ⟨hx.trans hr, le_rfl, dist_nonneg, ?_⟩
    linarith
  exact hmax.not_gt (h.dist_lt_ciricMax hpos)

/-- Pointwise fixedness criterion for Ćirić-type $F_c$-contractions. -/
theorem IsCiricFCircleContraction.apply_eq_of_dist_le_of_dist_center_le
    (h : IsCiricFCircleContraction x₀ T) {x : X}
    (hx : dist x x₀ ≤ fixedCircleRadius T) (hTx : dist x₀ (T x) ≤ fixedCircleRadius T) :
    T x = x :=
  let ⟨_, _, hFt⟩ := h; hFt.apply_eq_of_dist_le_of_dist_center_le hx hTx

/-- A Ćirić-type $(F, t)$-circle contraction fixes `Metric.sphere x₀ (fixedCircleRadius T)`
whenever $d(x_0, Tx) \le r(T)$ on that sphere. -/
theorem IsCiricFCircleContractionAt.isFixedCircle_fixedCircleRadius_of_dist_le
    (h : IsCiricFCircleContractionAt F t x₀ T)
    (hdist : ∀ x ∈ Metric.sphere x₀ (fixedCircleRadius T), dist x₀ (T x) ≤ fixedCircleRadius T) :
    Function.IsFixedCircle T x₀ (fixedCircleRadius T) :=
  fun x hx ↦ h.apply_eq_of_dist_le_of_dist_center_le hx.le (hdist x hx)

/-- `IsCiricFCircleContraction` version of `isFixedCircle_fixedCircleRadius_of_dist_le`. -/
theorem IsCiricFCircleContraction.isFixedCircle_fixedCircleRadius_of_dist_le
    (h : IsCiricFCircleContraction x₀ T)
    (hdist : ∀ x ∈ Metric.sphere x₀ (fixedCircleRadius T), dist x₀ (T x) ≤ fixedCircleRadius T) :
    Function.IsFixedCircle T x₀ (fixedCircleRadius T) :=
  let ⟨_, _, hFt⟩ := h; hFt.isFixedCircle_fixedCircleRadius_of_dist_le hdist

/-- **Fixed-Circle Theorem for Ćirić-type $(F, t)$-circle contractions**: if
$d(x_0, Tx) = r(T)$ on `Metric.sphere x₀ (fixedCircleRadius T)`, then $T$ fixes that sphere. -/
theorem IsCiricFCircleContractionAt.isFixedCircle_fixedCircleRadius
    (h : IsCiricFCircleContractionAt F t x₀ T)
    (hdist : ∀ x ∈ Metric.sphere x₀ (fixedCircleRadius T), dist x₀ (T x) = fixedCircleRadius T) :
    Function.IsFixedCircle T x₀ (fixedCircleRadius T) :=
  h.isFixedCircle_fixedCircleRadius_of_dist_le fun x hx ↦ (hdist x hx).le

/-- **Fixed-Circle Theorem for Ćirić-type $F_c$-contractions**: if $d(x_0, Tx) = r(T)$ on
`Metric.sphere x₀ (fixedCircleRadius T)`, then $T$ fixes that sphere. -/
theorem IsCiricFCircleContraction.isFixedCircle_fixedCircleRadius
    (h : IsCiricFCircleContraction x₀ T)
    (hdist : ∀ x ∈ Metric.sphere x₀ (fixedCircleRadius T), dist x₀ (T x) = fixedCircleRadius T) :
    Function.IsFixedCircle T x₀ (fixedCircleRadius T) :=
  h.isFixedCircle_fixedCircleRadius_of_dist_le fun x hx ↦ (hdist x hx).le

/-- **Unconditional half-radius fixed-disc theorem**: every Ćirić-type $(F, t)$-circle
contraction on a metric space fixes $\overline{B}(x_0, r(T) / 2)$ with no image bound. -/
theorem IsCiricFCircleContractionAt.isFixedDisc_half_fixedCircleRadius
    (h : IsCiricFCircleContractionAt F t x₀ T) :
    Function.IsFixedDisc T x₀ (fixedCircleRadius T / 2) := by
  intro x hx
  rw [Metric.mem_closedBall] at hx
  by_contra hne
  have hpos : 0 < dist x (T x) := dist_pos.mpr (Ne.symm hne)
  have hr : fixedCircleRadius T ≤ dist x (T x) := fixedCircleRadius_le_dist_of_ne hne
  have htri : dist x₀ (T x) ≤ dist x₀ x + dist x (T x) := dist_triangle x₀ x (T x)
  rw [dist_comm x₀ x] at htri
  have havg : (dist x x₀ + dist x₀ (T x)) / 2 ≤ dist x (T x) := by linarith
  have hmax : ciricMax T x x₀ ≤ dist x (T x) := by
    rw [ciricMax_le_iff, h.apply_center, dist_self]
    refine ⟨?_, le_rfl, dist_nonneg, havg⟩
    linarith [fixedCircleRadius_nonneg T]
  exact hmax.not_gt (h.dist_lt_ciricMax hpos)

/-- **Unconditional half-radius fixed-disc theorem** for Ćirić-type $F_c$-contractions. -/
theorem IsCiricFCircleContraction.isFixedDisc_half_fixedCircleRadius
    (h : IsCiricFCircleContraction x₀ T) :
    Function.IsFixedDisc T x₀ (fixedCircleRadius T / 2) :=
  let ⟨_, _, hFt⟩ := h; hFt.isFixedDisc_half_fixedCircleRadius

/-- Every Ćirić-type $(F, t)$-circle contraction fixes spheres of radius $\rho \le r(T) / 2$. -/
theorem IsCiricFCircleContractionAt.isFixedCircle_of_le_half_fixedCircleRadius
    (h : IsCiricFCircleContractionAt F t x₀ T) (hρ : ρ ≤ fixedCircleRadius T / 2) :
    Function.IsFixedCircle T x₀ ρ :=
  h.isFixedDisc_half_fixedCircleRadius.isFixedCircle_of_le hρ

/-- Every Ćirić-type $F_c$-contraction fixes every sphere of radius $\rho \le r(T) / 2$. -/
theorem IsCiricFCircleContraction.isFixedCircle_of_le_half_fixedCircleRadius
    (h : IsCiricFCircleContraction x₀ T) (hρ : ρ ≤ fixedCircleRadius T / 2) :
    Function.IsFixedCircle T x₀ ρ :=
  h.isFixedDisc_half_fixedCircleRadius.isFixedCircle_of_le hρ

/-- Sharp repaired full-disc theorem under $d(x_0, Tx) \le r(T)$ on $\overline{B}(x_0, r(T))$. -/
theorem IsCiricFCircleContractionAt.isFixedDisc_fixedCircleRadius_of_dist_le
    (h : IsCiricFCircleContractionAt F t x₀ T)
    (hdist : ∀ x ∈ Metric.closedBall x₀ (fixedCircleRadius T),
      dist x₀ (T x) ≤ fixedCircleRadius T) :
    Function.IsFixedDisc T x₀ (fixedCircleRadius T) :=
  fun x hx ↦ h.apply_eq_of_dist_le_of_dist_center_le hx (hdist x hx)

/-- Sharp repaired full-disc theorem for Ćirić-type $F_c$-contractions. -/
theorem IsCiricFCircleContraction.isFixedDisc_fixedCircleRadius_of_dist_le
    (h : IsCiricFCircleContraction x₀ T)
    (hdist : ∀ x ∈ Metric.closedBall x₀ (fixedCircleRadius T),
      dist x₀ (T x) ≤ fixedCircleRadius T) :
    Function.IsFixedDisc T x₀ (fixedCircleRadius T) :=
  let ⟨_, _, hFt⟩ := h; hFt.isFixedDisc_fixedCircleRadius_of_dist_le hdist

/-- Sharp repaired sub-radius theorem when $\rho \le r(T)$ and $d(x_0, Tx) \le r(T)$ on
`Metric.sphere x₀ ρ`. -/
theorem IsCiricFCircleContractionAt.isFixedCircle_of_le_of_dist_le
    (h : IsCiricFCircleContractionAt F t x₀ T) (hρ : ρ ≤ fixedCircleRadius T)
    (hdist : ∀ x ∈ Metric.sphere x₀ ρ, dist x₀ (T x) ≤ fixedCircleRadius T) :
    Function.IsFixedCircle T x₀ ρ :=
  fun x hx ↦ h.apply_eq_of_dist_le_of_dist_center_le (hx.symm ▸ hρ) (hdist x hx)

/-- Sharp repaired sub-radius theorem for Ćirić-type $F_c$-contractions ($\rho \le r(T)$). -/
theorem IsCiricFCircleContraction.isFixedCircle_of_le_of_dist_le
    (h : IsCiricFCircleContraction x₀ T) (hρ : ρ ≤ fixedCircleRadius T)
    (hdist : ∀ x ∈ Metric.sphere x₀ ρ, dist x₀ (T x) ≤ fixedCircleRadius T) :
    Function.IsFixedCircle T x₀ ρ :=
  let ⟨_, _, hFt⟩ := h; hFt.isFixedCircle_of_le_of_dist_le hρ hdist

/-- Sharp repaired strict sub-radius theorem for Ćirić-type $(F, t)$-circle contractions. -/
theorem IsCiricFCircleContractionAt.isFixedCircle_of_lt_of_dist_le
    (h : IsCiricFCircleContractionAt F t x₀ T) (hρ : ρ < fixedCircleRadius T)
    (hdist : ∀ x ∈ Metric.sphere x₀ ρ, dist x₀ (T x) ≤ fixedCircleRadius T) :
    Function.IsFixedCircle T x₀ ρ :=
  h.isFixedCircle_of_le_of_dist_le hρ.le hdist

/-- Sharp repaired strict sub-radius theorem for Ćirić-type $F_c$-contractions. -/
theorem IsCiricFCircleContraction.isFixedCircle_of_lt_of_dist_le
    (h : IsCiricFCircleContraction x₀ T) (hρ : ρ < fixedCircleRadius T)
    (hdist : ∀ x ∈ Metric.sphere x₀ ρ, dist x₀ (T x) ≤ fixedCircleRadius T) :
    Function.IsFixedCircle T x₀ ρ :=
  h.isFixedCircle_of_le_of_dist_le hρ.le hdist

/-- Sharp repaired strict sub-radius theorem under $d(x_0, Tx) = \rho$ on `Metric.sphere x₀ ρ`. -/
theorem IsCiricFCircleContraction.isFixedCircle_of_lt_of_dist_eq
    (h : IsCiricFCircleContraction x₀ T) (hρ : ρ < fixedCircleRadius T)
    (hdist : ∀ x ∈ Metric.sphere x₀ ρ, dist x₀ (T x) = ρ) :
    Function.IsFixedCircle T x₀ ρ :=
  h.isFixedCircle_of_lt_of_dist_le hρ fun x hx ↦ (hdist x hx).le.trans hρ.le

end CiricFCircleContractionMetric

section WitnessesAndCounterexamples

/-- Counterexample map on $\mathbb{R}$ sending $2 \mapsto 5$ and fixing all other points,
refuting the unrepaired sub-radius fixed-circle claim for Ćirić-type $F_c$-contractions. -/
noncomputable def ciricCounterexampleMap (x : ℝ) : ℝ :=
  @ite _ (x = 2) (Classical.propDecidable _) 5 x

lemma ciricCounterexampleMap_def (x : ℝ) :
    ciricCounterexampleMap x = @ite _ (x = 2) (Classical.propDecidable _) 5 x := rfl

@[simp]
lemma ciricCounterexampleMap_two : ciricCounterexampleMap 2 = 5 := by
  simp [ciricCounterexampleMap_def]

lemma ciricCounterexampleMap_of_ne {x : ℝ} (hx : x ≠ 2) : ciricCounterexampleMap x = x := by
  simp [ciricCounterexampleMap_def, hx]

lemma ciricCounterexampleMap_ne_self_iff {x : ℝ} : ciricCounterexampleMap x ≠ x ↔ x = 2 := by
  by_cases hx : x = 2
  · rw [hx, ciricCounterexampleMap_two]
    exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num⟩
  · rw [ciricCounterexampleMap_of_ne hx]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hx⟩

/-- `ciricCounterexampleMap` is a Ćirić-type $(\ln, \ln(7/6))$-circle contraction at $0$. -/
theorem isCiricFCircleContractionAt_ciricCounterexampleMap :
    IsCiricFCircleContractionAt Real.log (Real.log (7 / 6)) (0 : ℝ) ciricCounterexampleMap := by
  refine ⟨isWardowskiFunction_real_log, Real.log_pos (by norm_num), fun x hx ↦ ?_⟩
  have hx2 : x = 2 := ciricCounterexampleMap_ne_self_iff.mp (dist_pos.mp hx).symm
  subst hx2
  have hT0 : ciricCounterexampleMap 0 = 0 := ciricCounterexampleMap_of_ne (by norm_num)
  have hdist25 : dist (2 : ℝ) (ciricCounterexampleMap 2) = 3 := by
    rw [ciricCounterexampleMap_two, Real.dist_eq]; norm_num
  have hmax : ciricMax ciricCounterexampleMap 2 0 = 7 / 2 := by
    rw [ciricMax_apply, ciricCounterexampleMap_two, hT0]; norm_num [Real.dist_eq]
  rw [hdist25, hmax, ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

/-- `ciricCounterexampleMap` is a Ćirić-type $F_c$-contraction at $0 \in \mathbb{R}$. -/
theorem isCiricFCircleContraction_ciricCounterexampleMap :
    IsCiricFCircleContraction (0 : ℝ) ciricCounterexampleMap :=
  isCiricFCircleContractionAt_ciricCounterexampleMap.isCiricFCircleContraction

/-- The minimal non-fixed displacement radius of `ciricCounterexampleMap` is $3$. -/
theorem fixedCircleRadius_ciricCounterexampleMap :
    fixedCircleRadius ciricCounterexampleMap = 3 := by
  rw [fixedCircleRadius_eq_of_unique_ne (a := (2 : ℝ))
    (ciricCounterexampleMap_ne_self_iff.mpr rfl) fun _ ↦ ciricCounterexampleMap_of_ne,
    ciricCounterexampleMap_two, Real.dist_eq]
  norm_num

/-- `ciricCounterexampleMap` satisfies $d(0, Tx) = 3 = r(T)$ on `Metric.sphere (0 : ℝ) 3`. -/
theorem dist_ciricCounterexampleMap_eq_on_sphere :
    ∀ x ∈ Metric.sphere (0 : ℝ) 3, dist (0 : ℝ) (ciricCounterexampleMap x) = 3 := by
  intro x hx
  rw [Metric.mem_sphere] at hx
  have hx2 : x ≠ 2 := fun h ↦ by rw [h, Real.dist_eq] at hx; norm_num at hx
  rw [ciricCounterexampleMap_of_ne hx2, dist_comm, hx]

/-- `ciricCounterexampleMap` does NOT fix `Metric.sphere (0 : ℝ) 2`, despite $2 < 3 = r(T)$. -/
theorem not_isFixedCircle_ciricCounterexampleMap :
    ¬ Function.IsFixedCircle ciricCounterexampleMap (0 : ℝ) 2 := fun h ↦ by
  have hfix := h 2 (by rw [Metric.mem_sphere, Real.dist_eq]; norm_num)
  rw [ciricCounterexampleMap_two] at hfix; norm_num at hfix

/-- Counterexample showing a Ćirić-type $F_c$-contraction with $d(x_0, Tx) = r$ on
`Metric.sphere x₀ r` need not fix every sub-radius sphere `Metric.sphere x₀ ρ` ($\rho < r$). -/
theorem exists_not_isFixedCircle_lt_fixedCircleRadius_ciricCounterexampleMap :
    ∃ ρ < fixedCircleRadius ciricCounterexampleMap,
      ¬ Function.IsFixedCircle ciricCounterexampleMap (0 : ℝ) ρ :=
  ⟨2, by rw [fixedCircleRadius_ciricCounterexampleMap]; norm_num,
    not_isFixedCircle_ciricCounterexampleMap⟩

/-- Strict separation: `ciricCounterexampleMap` is a Ćirić-type $F_c$-contraction at $0$ that
fails to be an $F_c$-contraction at $0$. -/
theorem not_isFCircleContraction_ciricCounterexampleMap :
    ¬ IsFCircleContraction (0 : ℝ) ciricCounterexampleMap := fun h ↦
  not_isFixedCircle_ciricCounterexampleMap
    (h.isFixedCircle_of_le (by rw [fixedCircleRadius_ciricCounterexampleMap]; norm_num))

/-- Positive `[Nontrivial]` witness map on $\mathbb{R}$ fixing $[-2, 2]$ and halving points with
$|x| > 2$. -/
noncomputable def fCircleWitnessMap (x : ℝ) : ℝ :=
  @ite _ (|x| ≤ 2) (Classical.propDecidable _) x (x / 2)

lemma fCircleWitnessMap_def (x : ℝ) :
    fCircleWitnessMap x = @ite _ (|x| ≤ 2) (Classical.propDecidable _) x (x / 2) := rfl

lemma fCircleWitnessMap_of_abs_le {x : ℝ} (hx : |x| ≤ 2) : fCircleWitnessMap x = x := by
  simp [fCircleWitnessMap_def, hx]

lemma fCircleWitnessMap_of_two_lt_abs {x : ℝ} (hx : 2 < |x|) :
    fCircleWitnessMap x = x / 2 := by
  simp [fCircleWitnessMap_def, not_le.mpr hx]

lemma fCircleWitnessMap_ne_self_iff {x : ℝ} : fCircleWitnessMap x ≠ x ↔ 2 < |x| := by
  by_cases hx : |x| ≤ 2
  · rw [fCircleWitnessMap_of_abs_le hx]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd hx (not_le.mpr h)⟩
  · have hgt : 2 < |x| := not_le.mp hx
    rw [fCircleWitnessMap_of_two_lt_abs hgt]
    exact ⟨fun _ ↦ hgt, fun _ heq ↦ by
      have hx0 : x = 0 := by linarith
      rw [hx0, abs_zero] at hgt; norm_num at hgt⟩

/-- `fCircleWitnessMap` is a genuine $(\ln, \ln 2)$-circle contraction at $0 \in \mathbb{R}$. -/
theorem isFCircleContractionAt_fCircleWitnessMap :
    IsFCircleContractionAt Real.log (Real.log 2) (0 : ℝ) fCircleWitnessMap := by
  refine ⟨isWardowskiFunction_real_log, Real.log_pos (by norm_num), fun x hx ↦ ?_⟩
  have hgt : 2 < |x| := fCircleWitnessMap_ne_self_iff.mp (dist_pos.mp hx).symm
  have hdist0 : dist (0 : ℝ) x = |x| := by rw [Real.dist_eq, zero_sub, abs_neg]
  have hdistT : dist x (fCircleWitnessMap x) = |x| / 2 := by
    rw [fCircleWitnessMap_of_two_lt_abs hgt, Real.dist_eq,
      show x - x / 2 = x / 2 by ring, abs_div, abs_two]
  refine ⟨by rw [hdist0]; linarith, ?_⟩
  rw [hdistT, hdist0, ← Real.log_mul (by norm_num) (by linarith),
    show (2 : ℝ) * (|x| / 2) = |x| by ring]

/-- `fCircleWitnessMap` is an $F_c$-contraction centered at $0 \in \mathbb{R}$. -/
theorem isFCircleContraction_fCircleWitnessMap :
    IsFCircleContraction (0 : ℝ) fCircleWitnessMap :=
  isFCircleContractionAt_fCircleWitnessMap.isFCircleContraction

/-- The minimal non-fixed displacement radius of `fCircleWitnessMap` is $1$. -/
theorem fixedCircleRadius_fCircleWitnessMap : fixedCircleRadius fCircleWitnessMap = 1 := by
  have hne3 : fCircleWitnessMap 3 ≠ 3 := fCircleWitnessMap_ne_self_iff.mpr (by norm_num)
  refine le_antisymm ?_ ((le_fixedCircleRadius_iff_of_exists_ne ⟨3, hne3⟩).mpr fun x hx ↦ ?_)
  · by_contra hlt
    let ε : ℝ := fixedCircleRadius fCircleWitnessMap - 1
    have hε : 0 < ε := sub_pos.mpr (not_le.mp hlt)
    have hx_gt : 2 < |2 + ε| := by rw [abs_of_pos (by linarith)]; linarith
    have hle := fixedCircleRadius_le_dist_of_ne (fCircleWitnessMap_ne_self_iff.mpr hx_gt)
    have hdist : dist (2 + ε) (fCircleWitnessMap (2 + ε)) = 1 + ε / 2 := by
      rw [fCircleWitnessMap_of_two_lt_abs hx_gt, Real.dist_eq,
        show (2 + ε) - (2 + ε) / 2 = 1 + ε / 2 by ring, abs_of_pos (by linarith)]
    rw [hdist] at hle; dsimp only [ε] at hle; linarith
  · have hgt : 2 < |x| := fCircleWitnessMap_ne_self_iff.mp hx
    rw [fCircleWitnessMap_of_two_lt_abs hgt, Real.dist_eq,
      show x - x / 2 = x / 2 by ring, abs_div, abs_two]
    linarith

/-- `fCircleWitnessMap` fixes the unit closed disc `Metric.closedBall (0 : ℝ) 1`. -/
theorem isFixedDisc_fCircleWitnessMap : Function.IsFixedDisc fCircleWitnessMap (0 : ℝ) 1 := by
  simpa only [fixedCircleRadius_fCircleWitnessMap] using
    isFCircleContraction_fCircleWitnessMap.isFixedDisc_fixedCircleRadius

/-- `fCircleWitnessMap` fixes the unit sphere `Metric.sphere (0 : ℝ) 1`. -/
theorem isFixedCircle_fCircleWitnessMap : Function.IsFixedCircle fCircleWitnessMap (0 : ℝ) 1 :=
  isFixedDisc_fCircleWitnessMap.isFixedCircle

/-- The translation $x \mapsto x + 1$ on $\mathbb{R}$ fixes no circle of nonnegative radius. -/
theorem not_isFixedCircle_add_one (x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ¬ Function.IsFixedCircle (fun x : ℝ ↦ x + 1) x₀ r := fun h ↦ by
  have heq := h (x₀ + r)
    (by rw [Metric.mem_sphere, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hr])
  linarith

/-- The translation $x \mapsto x + 1$ on $\mathbb{R}$ fixes no disc of nonnegative radius. -/
theorem not_isFixedDisc_add_one (x₀ : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ¬ Function.IsFixedDisc (fun x : ℝ ↦ x + 1) x₀ r :=
  fun h ↦ not_isFixedCircle_add_one x₀ hr h.isFixedCircle

/-- The translation $x \mapsto x + 1$ fails to be a Ćirić-type $F_c$-contraction at any $x_0$. -/
theorem not_isCiricFCircleContraction_add_one (x₀ : ℝ) :
    ¬ IsCiricFCircleContraction x₀ (fun x : ℝ ↦ x + 1) := fun h ↦ by
  have heq := h.apply_center; linarith

/-- The translation $x \mapsto x + 1$ fails to be an $F_c$-contraction at any $x_0$. -/
theorem not_isFCircleContraction_add_one (x₀ : ℝ) :
    ¬ IsFCircleContraction x₀ (fun x : ℝ ↦ x + 1) :=
  fun h ↦ not_isCiricFCircleContraction_add_one x₀ h.isCiricFCircleContraction

/-- Non-vacuity witness: there exists a `Nontrivial` metric space carrying an $F_c$-contraction
with strictly positive fixed-circle radius. -/
theorem exists_nontrivial_isFCircleContraction :
    ∃ (X : Type) (m : MetricSpace X) (x₀ : X) (T : X → X),
      Nontrivial X ∧ @IsFCircleContraction X m.toPseudoMetricSpace x₀ T ∧
        0 < @fixedCircleRadius X m.toPseudoMetricSpace T :=
  ⟨ℝ, inferInstance, 0, fCircleWitnessMap, inferInstance, isFCircleContraction_fCircleWitnessMap,
    by rw [fixedCircleRadius_fCircleWitnessMap]; norm_num⟩

/-- Non-tautology witness: there exists a map on $\mathbb{R}$ failing `IsCiricFCircleContraction`
for every center $x_0 \in \mathbb{R}$. -/
theorem exists_not_isCiricFCircleContraction :
    ∃ T : ℝ → ℝ, ∀ x₀ : ℝ, ¬ IsCiricFCircleContraction x₀ T :=
  ⟨fun x ↦ x + 1, not_isCiricFCircleContraction_add_one⟩

end WitnessesAndCounterexamples
