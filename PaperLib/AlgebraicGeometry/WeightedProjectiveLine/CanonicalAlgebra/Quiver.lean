module

public import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.StringGroup.NormalForm
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Basic

import PaperLib.AlgebraicGeometry.WeightedProjectiveLine.CartanMatrix.Order

/-!
# Octopus Quiver and Ringel Canonical Algebra Presentation

For a weight sequence `p : Fin t → ℕ`, we construct the acyclic octopus quiver
$\Delta(\mathbf{p})$ (`OctopusQuiver p`) with unique source `zero`, unique sink `top`, and $t$
directed arms of lengths $p_i$, together with its bijection $\beta_{\mathbf{p}}$ onto the canonical
interval $[0, \vec{c}] \subseteq \mathbb{L}(\mathbf{p})$, path classification, and Ringel's
canonical bound-quiver $k$-algebra $\Lambda(\mathbf{p}, \boldsymbol{\lambda}) =
k\Delta(\mathbf{p}) / J(\mathbf{p}, \boldsymbol{\lambda})$ (`RingelCanonicalAlg k p lam`) with
its universal quotient property `RingelCanonicalAlg.lift`.

## Main declarations

* `AlgebraicGeometry.OctopusQuiver`, `AlgebraicGeometry.OctopusQuiver.zero`,
  `AlgebraicGeometry.OctopusQuiver.arm`, `AlgebraicGeometry.OctopusQuiver.top`,
  `AlgebraicGeometry.OctopusQuiver.canonicalIndexEquiv`,
  `AlgebraicGeometry.OctopusQuiver.instNontrivial`,
  `AlgebraicGeometry.OctopusQuiver.vertexToStringGroup`,
  `AlgebraicGeometry.OctopusQuiver.vertexIntervalEquiv`,
  `AlgebraicGeometry.OctopusQuiver.armVertex`, `AlgebraicGeometry.OctopusQuiver.Arrow`,
  `AlgebraicGeometry.OctopusQuiver.instQuiver`,
  `AlgebraicGeometry.OctopusQuiver.arrowSigmaEquiv`,
  `AlgebraicGeometry.OctopusQuiver.armArrow`, `AlgebraicGeometry.OctopusQuiver.isAcyclic`,
  `AlgebraicGeometry.OctopusQuiver.armSubpath`, `AlgebraicGeometry.OctopusQuiver.fullArmPath`,
  `AlgebraicGeometry.OctopusQuiver.totalPath_eq_nil_or_armSubpath`
* `AlgebraicGeometry.ringelArmElem`, `AlgebraicGeometry.ringelRelator`,
  `AlgebraicGeometry.ringelRelTwoSidedIdeal`, `AlgebraicGeometry.ringelRelIdeal`,
  `AlgebraicGeometry.restrictScalars_ringelRelIdeal_eq_span`,
  `AlgebraicGeometry.RingelCanonicalAlg`, `AlgebraicGeometry.RingelCanonicalAlg.mk`,
  `AlgebraicGeometry.RingelCanonicalAlg.lift`
-/

public section

namespace AlgebraicGeometry

open StringGroup

universe u

/-- Vertex carrier $\Delta_0(\mathbf{p})$ of the octopus quiver $\Delta(\mathbf{p})$. -/
@[ext] structure OctopusQuiver {t : ℕ} (p : Fin t → ℕ) : Type where
  /-- Constructs a vertex of `OctopusQuiver p` from `CanonicalIndex p`. -/
  ofCanonicalIndex ::
  /-- Underlying `CanonicalIndex p` coordinate of a quiver vertex. -/
  toCanonicalIndex : CanonicalIndex p
  deriving DecidableEq

namespace OctopusQuiver

section QuiverStructure

/-- The unique source vertex $0 \in \Delta_0(\mathbf{p})$. -/
def zero {t : ℕ} {p : Fin t → ℕ} : OctopusQuiver p := ⟨.zero⟩

/-- Definitional unfolding of `OctopusQuiver.zero`. -/
theorem zero_def {t : ℕ} {p : Fin t → ℕ} : (zero : OctopusQuiver p) = ⟨.zero⟩ := by rfl

/-- The underlying canonical index of `zero` is `CanonicalIndex.zero`. -/
@[simp, grind =] theorem toCanonicalIndex_zero {t : ℕ} {p : Fin t → ℕ} :
    (zero : OctopusQuiver p).toCanonicalIndex = .zero := by rfl

/-- The $s$-th interior vertex $(i, s + 1) \in \Delta_0(\mathbf{p})$ along arm `i`. -/
def arm {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) : OctopusQuiver p := ⟨.arm i s⟩

/-- Definitional unfolding of `OctopusQuiver.arm`. -/
theorem arm_def {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (s : Fin (p i - 1)) :
    arm i s = ⟨.arm i s⟩ := by rfl

/-- The underlying canonical index of `arm i s` is `CanonicalIndex.arm i s`. -/
@[simp, grind =] theorem toCanonicalIndex_arm {t : ℕ} {p : Fin t → ℕ} (i : Fin t)
    (s : Fin (p i - 1)) : (arm i s).toCanonicalIndex = .arm i s := by rfl

/-- The unique sink vertex $\infty \in \Delta_0(\mathbf{p})$. -/
def top {t : ℕ} {p : Fin t → ℕ} : OctopusQuiver p := ⟨.top⟩

/-- Definitional unfolding of `OctopusQuiver.top`. -/
theorem top_def {t : ℕ} {p : Fin t → ℕ} : (top : OctopusQuiver p) = ⟨.top⟩ := by rfl

/-- The underlying canonical index of `top` is `CanonicalIndex.top`. -/
@[simp, grind =] theorem toCanonicalIndex_top {t : ℕ} {p : Fin t → ℕ} :
    (top : OctopusQuiver p).toCanonicalIndex = .top := by rfl

/-- Bijection $\beta_p : \Delta_0(p) \xrightarrow{\sim} I_{\mathrm{can}}(p)$. -/
def canonicalIndexEquiv {t : ℕ} (p : Fin t → ℕ) : OctopusQuiver p ≃ CanonicalIndex p :=
  ⟨toCanonicalIndex, ofCanonicalIndex, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `canonicalIndexEquiv p`. -/
@[simp, grind =] theorem canonicalIndexEquiv_apply {t : ℕ} (p : Fin t → ℕ) (u : OctopusQuiver p) :
    canonicalIndexEquiv p u = u.toCanonicalIndex := by rfl

/-- Inverse evaluation of `(canonicalIndexEquiv p).symm`. -/
@[simp, grind =] theorem canonicalIndexEquiv_symm_apply {t : ℕ} (p : Fin t → ℕ)
    (x : CanonicalIndex p) : (canonicalIndexEquiv p).symm x = ⟨x⟩ := by rfl

/-- Finite vertex instance on `OctopusQuiver p`. -/
instance instFintype {t : ℕ} (p : Fin t → ℕ) : Fintype (OctopusQuiver p) :=
  Fintype.ofEquiv _ (canonicalIndexEquiv p).symm

/-- Every `OctopusQuiver p` has at least the two distinct vertices `zero` and `top`. -/
instance instNontrivial {t : ℕ} (p : Fin t → ℕ) : Nontrivial (OctopusQuiver p) :=
  ⟨⟨zero, top, fun h ↦ by cases congrArg toCanonicalIndex h⟩⟩

/-- Evaluates a vertex $u \in \Delta_0(\mathbf{p})$ in `StringGroup p`. -/
def vertexToStringGroup {t : ℕ} {p : Fin t → ℕ} (u : OctopusQuiver p) : StringGroup p :=
  u.toCanonicalIndex.toStringGroup

/-- Definitional unfolding of `vertexToStringGroup`. -/
theorem vertexToStringGroup_def {t : ℕ} {p : Fin t → ℕ} (u : OctopusQuiver p) :
    u.vertexToStringGroup = u.toCanonicalIndex.toStringGroup := by rfl

/-- `zero` evaluates to `0` in `StringGroup p`. -/
@[simp, grind =] theorem vertexToStringGroup_zero {t : ℕ} {p : Fin t → ℕ} :
    (zero : OctopusQuiver p).vertexToStringGroup = 0 := by
  rw [vertexToStringGroup_def, toCanonicalIndex_zero, CanonicalIndex.toStringGroup_zero]

/-- `arm i s` evaluates to `(s.1 + 1) • StringGroup.gen p i` in `StringGroup p`. -/
@[simp, grind =] theorem vertexToStringGroup_arm {t : ℕ} {p : Fin t → ℕ} (i : Fin t)
    (s : Fin (p i - 1)) : (arm i s).vertexToStringGroup = (s.1 + 1) • StringGroup.gen p i := by
  rw [vertexToStringGroup_def, toCanonicalIndex_arm, CanonicalIndex.toStringGroup_arm]

/-- `top` evaluates to `StringGroup.canonical p` in `StringGroup p`. -/
@[simp, grind =] theorem vertexToStringGroup_top {t : ℕ} {p : Fin t → ℕ} :
    (top : OctopusQuiver p).vertexToStringGroup = StringGroup.canonical p := by
  rw [vertexToStringGroup_def, toCanonicalIndex_top, CanonicalIndex.toStringGroup_top]

/-- **Vertex-interval bijection** $\beta_p : \Delta_0(p) \simeq [0, \vec{c}]$. -/
noncomputable def vertexIntervalEquiv {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i) :
    OctopusQuiver p ≃ { y : StringGroup p // 0 ≤ y ∧ y ≤ StringGroup.canonical p } :=
  (canonicalIndexEquiv p).trans (StringGroup.canonicalIndexEquiv hp)

/-- Coercing `vertexIntervalEquiv hp u` to `StringGroup p` yields `u.vertexToStringGroup`. -/
@[simp, grind =] theorem vertexIntervalEquiv_apply_coe {t : ℕ} {p : Fin t → ℕ} (hp : ∀ i, 0 < p i)
    (u : OctopusQuiver p) :
    (vertexIntervalEquiv hp u : StringGroup p) = u.vertexToStringGroup := by
  rw [vertexIntervalEquiv, Equiv.trans_apply, canonicalIndexEquiv_apply,
    StringGroup.canonicalIndexEquiv_apply_coe, vertexToStringGroup_def]

/-- The $s$-th vertex $v_{i, s} \in \Delta_0(\mathbf{p})$ along arm `i`. -/
def armVertex {t : ℕ} (p : Fin t → ℕ) (i : Fin t) : ℕ → OctopusQuiver p
  | 0 => zero
  | s + 1 => if h : s < p i - 1 then arm i ⟨s, h⟩ else top

/-- Definitional unfolding of `armVertex`. -/
theorem armVertex_def {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (s : ℕ) :
    armVertex p i s = match s with
      | 0 => zero | s' + 1 => if h : s' < p i - 1 then arm i ⟨s', h⟩ else top := by rfl

/-- The initial arm vertex `armVertex p i 0` is `zero`. -/
@[simp, grind =] theorem armVertex_zero {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    armVertex p i 0 = zero := by rfl

/-- For `s < p i - 1`, `armVertex p i (s + 1)` is the interior vertex `arm i ⟨s, h⟩`. -/
@[simp, grind =] theorem armVertex_succ_of_lt {t : ℕ} (p : Fin t → ℕ) (i : Fin t) {s : ℕ}
    (h : s < p i - 1) : armVertex p i (s + 1) = arm i ⟨s, h⟩ := by simp [armVertex, h]

/-- For `p i - 1 ≤ s`, `armVertex p i (s + 1)` is `top`. -/
@[simp, grind =] theorem armVertex_succ_of_ge {t : ℕ} (p : Fin t → ℕ) (i : Fin t) {s : ℕ}
    (h : p i - 1 ≤ s) : armVertex p i (s + 1) = top := by simp [armVertex, Nat.not_lt.mpr h]

/-- For `0 < p i`, the terminal arm vertex `armVertex p i (p i)` is `top`. -/
theorem armVertex_weight {t : ℕ} {p : Fin t → ℕ} (i : Fin t) (hpos : 0 < p i) :
    armVertex p i (p i) = top := by
  rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
  rw [hm]; exact armVertex_succ_of_ge p i (by omega)

/-- Evaluates $\beta_{\mathbf{p}}(v_{i, s}) = s\vec{x}_i$ for all `s ≤ p i`. -/
@[simp, grind =] theorem vertexToStringGroup_armVertex {t : ℕ} {p : Fin t → ℕ} {i : Fin t}
    {s : ℕ} (hs : s ≤ p i) : (armVertex p i s).vertexToStringGroup = s • StringGroup.gen p i := by
  rcases s with _ | s
  · simp
  · by_cases hlt : s < p i - 1
    · simp [hlt]
    · rw [armVertex_succ_of_ge p i (Nat.not_lt.mp hlt), vertexToStringGroup_top,
        show s + 1 = p i by omega, StringGroup.nsmul_gen]

/-- **Step-difference law** $\beta_p(v_{i, s + 1}) - \beta_p(v_{i, s}) = \vec{x}_i$. -/
theorem vertexToStringGroup_armVertex_succ_sub {t : ℕ} {p : Fin t → ℕ} {i : Fin t} {s : ℕ}
    (hs : s + 1 ≤ p i) :
    (armVertex p i (s + 1)).vertexToStringGroup - (armVertex p i s).vertexToStringGroup =
      StringGroup.gen p i := by
  rw [vertexToStringGroup_armVertex hs, vertexToStringGroup_armVertex (Nat.le_of_succ_le hs),
    succ_nsmul, add_sub_cancel_left]

/-- Concrete quiver-hom structure $\Delta_1(\mathbf{p})(u, v)$ for the octopus quiver
$\Delta(\mathbf{p})$, recording arm index `armIdx` and step `step`. -/
@[ext] structure Arrow {t : ℕ} {p : Fin t → ℕ} (u v : OctopusQuiver p) : Type where
  /-- Arm index $0 \le i < t$ carrying the arrow. -/
  armIdx : Fin t
  /-- Step index $0 \le s < p_i$ along arm `armIdx` (representing $\alpha_{i, s + 1}$). -/
  step : Fin (p armIdx)
  /-- Source vertex compatibility $v_{i, s} = u$. -/
  source_eq : armVertex p armIdx step.1 = u
  /-- Target vertex compatibility $v_{i, s + 1} = v$. -/
  target_eq : armVertex p armIdx (step.1 + 1) = v
  deriving DecidableEq

/-- Quiver instance on `OctopusQuiver p`. -/
instance instQuiver {t : ℕ} (p : Fin t → ℕ) : Quiver.{0} (OctopusQuiver p) where Hom := Arrow

/-- Equivalence between `u ⟶ v` and arm-step pairs `(i, s)` with endpoints `(u, v)`. -/
@[expose] def arrowSigmaEquiv {t : ℕ} {p : Fin t → ℕ} (u v : OctopusQuiver p) :
    (u ⟶ v) ≃ { x : Σ i : Fin t, Fin (p i) //
      armVertex p x.1 x.2.1 = u ∧ armVertex p x.1 (x.2.1 + 1) = v } :=
  ⟨fun a ↦ ⟨⟨a.armIdx, a.step⟩, a.source_eq, a.target_eq⟩,
    fun x ↦ ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `arrowSigmaEquiv u v`. -/
@[simp, grind =] theorem arrowSigmaEquiv_apply {t : ℕ} {p : Fin t → ℕ} {u v : OctopusQuiver p}
    (a : u ⟶ v) : arrowSigmaEquiv u v a = ⟨⟨a.armIdx, a.step⟩, a.source_eq, a.target_eq⟩ := rfl

/-- Inverse evaluation of `(arrowSigmaEquiv u v).symm`. -/
@[simp, grind =] theorem arrowSigmaEquiv_symm_apply {t : ℕ} {p : Fin t → ℕ} {u v : OctopusQuiver p}
    (x : { x : Σ i : Fin t, Fin (p i) //
      armVertex p x.1 x.2.1 = u ∧ armVertex p x.1 (x.2.1 + 1) = v }) :
    (arrowSigmaEquiv u v).symm x = ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩ := rfl

/-- Finite arrow type instance on `OctopusQuiver p`. -/
instance instFintypeArrow {t : ℕ} {p : Fin t → ℕ} (u v : OctopusQuiver p) : Fintype (u ⟶ v) :=
  Fintype.ofEquiv _ (arrowSigmaEquiv u v).symm

/-- The $(s + 1)$-st arm arrow $\alpha_{i, s + 1} : v_{i, s} \to v_{i, s + 1}$. -/
@[expose] def armArrow {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (s : Fin (p i)) :
    armVertex p i s.1 ⟶ armVertex p i (s.1 + 1) := ⟨i, s, rfl, rfl⟩

/-- Definitional unfolding of `armArrow`. -/
theorem armArrow_def {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (s : Fin (p i)) :
    armArrow p i s = ⟨i, s, rfl, rfl⟩ := rfl

/-- The arm index of `armArrow p i s` is `i`. -/
@[simp, grind =] theorem armArrow_armIdx {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (s : Fin (p i)) :
    (armArrow p i s).armIdx = i := rfl

/-- The step index of `armArrow p i s` is `s`. -/
@[simp, grind =] theorem armArrow_step {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (s : Fin (p i)) :
    (armArrow p i s).step = s := rfl

private lemma lt_of_arrow {t : ℕ} {p : Fin t → ℕ} {u v : OctopusQuiver p} (a : u ⟶ v) :
    u.toCanonicalIndex < v.toCanonicalIndex := by
  obtain ⟨i, ⟨s, hs⟩, rfl, rfl⟩ := a; dsimp only at hs ⊢
  rcases s with _ | s
  · by_cases h0 : 0 < p i - 1
    · rw [armVertex_zero, armVertex_succ_of_lt p i h0]
      exact lt_of_le_of_ne (CanonicalIndex.zero_le _) (by simp)
    · rw [armVertex_zero, armVertex_succ_of_ge p i (by omega)]
      exact lt_of_le_of_ne (CanonicalIndex.zero_le _) (by simp)
  · rw [armVertex_succ_of_lt p i (by omega)]
    by_cases hsucc : s + 1 < p i - 1
    · rw [armVertex_succ_of_lt p i hsucc, lt_iff_le_and_ne]
      refine ⟨CanonicalIndex.arm_le_arm_iff.mpr ⟨rfl, by dsimp; omega⟩, fun heq ↦ ?_⟩
      injection heq with _ hfin; have hv := congrArg Fin.val hfin; dsimp at hv; omega
    · rw [armVertex_succ_of_ge p i (by omega)]
      exact lt_of_le_of_ne (CanonicalIndex.le_top' _) (by simp)

private lemma lt_of_path_cons {t : ℕ} {p : Fin t → ℕ} {u v w : OctopusQuiver p}
    (q : Quiver.Path u v) (a : v ⟶ w) : u.toCanonicalIndex < w.toCanonicalIndex := by
  induction q generalizing w with
  | nil => exact lt_of_arrow a
  | cons _ b ih => exact (ih b).trans (lt_of_arrow a)

/-- The octopus quiver $\Delta(\mathbf{p})$ is acyclic for every weight sequence `p`. -/
theorem isAcyclic {t : ℕ} (p : Fin t → ℕ) : TauCeti.Quiver.IsAcyclic (OctopusQuiver p) :=
  TauCeti.Quiver.isAcyclic_def.mpr fun _ q ↦ by
    cases q with
    | nil => rfl
    | cons q' a => exact absurd (lt_of_path_cons q' a) (lt_irrefl _)

/-- Directed subpath along arm `i` from `armVertex p i a` to `armVertex p i b` (`a ≤ b ≤ p i`). -/
def armSubpath {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (a : ℕ) :
    ∀ (b : ℕ), a ≤ b → b ≤ p i → Quiver.Path (armVertex p i a) (armVertex p i b)
  | 0, hab, _ => Nat.eq_zero_of_le_zero hab ▸ .nil
  | b + 1, hab, hb =>
    if h : a = b + 1 then h ▸ .nil
    else (armSubpath p i a b (by omega) (by omega)).cons (armArrow p i ⟨b, hb⟩)

/-- A zero-length `armSubpath` from `a` to `a` is the empty path `.nil`. -/
@[simp, grind =] theorem armSubpath_self {t : ℕ} (p : Fin t → ℕ) (i : Fin t) {a : ℕ}
    (ha : a ≤ p i) : armSubpath p i a a le_rfl ha = .nil := by cases a <;> simp [armSubpath]

/-- Step recursion appending `armArrow p i ⟨b, hb⟩` to `armSubpath p i a b`. -/
theorem armSubpath_succ {t : ℕ} (p : Fin t → ℕ) (i : Fin t) {a b : ℕ}
    (hab : a ≤ b) (hb : b + 1 ≤ p i) :
    armSubpath p i a (b + 1) (Nat.le_succ_of_le hab) hb =
      (armSubpath p i a b hab (Nat.le_of_succ_le hb)).cons (armArrow p i ⟨b, hb⟩) := by
  simp [armSubpath, show a ≠ b + 1 by omega]

/-- The full arm path $\gamma_i : 0 \to \infty$ of length $p_i$ along arm `i` (`0 < p i`). -/
def fullArmPath {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (hpos : 0 < p i) :
    Quiver.Path (zero (p := p)) top :=
  armVertex_zero p i ▸ armVertex_weight i hpos ▸ armSubpath p i 0 (p i) (Nat.zero_le _) le_rfl

/-- Definitional unfolding of `fullArmPath`. -/
theorem fullArmPath_def {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (hpos : 0 < p i) :
    fullArmPath p i hpos = armVertex_zero p i ▸ armVertex_weight i hpos ▸
      armSubpath p i 0 (p i) (Nat.zero_le _) le_rfl := by rfl

private lemma mk_totalPath_eq_rec {t : ℕ} {p : Fin t → ℕ} {u u' v v' : OctopusQuiver p}
    (hu : u = u') (hv : v = v') (q : Quiver.Path u v) :
    (⟨u', v', hu ▸ hv ▸ q⟩ : TauCeti.Quiver.TotalPath (OctopusQuiver p)) = ⟨u, v, q⟩ := by
  subst hu hv; rfl

/-- Identification of `fullArmPath p i hpos` with `armSubpath p i 0 (p i)` as total paths. -/
theorem totalPath_fullArmPath_eq {t : ℕ} (p : Fin t → ℕ) (i : Fin t) (hpos : 0 < p i) :
    (⟨zero, top, fullArmPath p i hpos⟩ : TauCeti.Quiver.TotalPath (OctopusQuiver p)) =
      ⟨armVertex p i 0, armVertex p i (p i), armSubpath p i 0 (p i) (Nat.zero_le _) le_rfl⟩ :=
  mk_totalPath_eq_rec (armVertex_zero p i) (armVertex_weight i hpos) _

/-- Every path in `OctopusQuiver p` is trivial or a positive-length `armSubpath`. -/
theorem totalPath_eq_nil_or_armSubpath {t : ℕ} {p : Fin t → ℕ} {u w : OctopusQuiver p}
    (q : Quiver.Path u w) :
    (⟨u, w, q⟩ : TauCeti.Quiver.TotalPath (OctopusQuiver p)) = ⟨u, u, .nil⟩ ∨
      ∃ (i : Fin t) (a b : ℕ) (hab : a < b) (hb : b ≤ p i),
        (⟨u, w, q⟩ : TauCeti.Quiver.TotalPath (OctopusQuiver p)) =
          ⟨armVertex p i a, armVertex p i b, armSubpath p i a b hab.le hb⟩ := by
  induction q with
  | nil => exact Or.inl rfl
  | @cons v w q' e ih =>
    obtain ⟨j, ⟨s, hs⟩, hv, hw⟩ := e; dsimp only at hs hv hw; subst hw
    rcases ih with hnil | ⟨i, a, b, hab, hb, hsub⟩
    · injection hnil with _ h2; injection h2 with huv hq'
      subst huv; obtain rfl : q' = .nil := eq_of_heq hq'; subst hv
      refine Or.inr ⟨j, s, s + 1, Nat.lt_succ_self s, hs, ?_⟩
      rw [armSubpath_succ p j le_rfl hs, armSubpath_self]; rfl
    · injection hsub with hu h2; subst hu
      replace h2 : (⟨v, q'⟩ : Σ x, Quiver.Path (armVertex p i a) x) =
        ⟨armVertex p i b, armSubpath p i a b hab.le hb⟩ := eq_of_heq h2
      injection h2 with hv_eq hq'
      have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le a) hab
      have heq_arm : armVertex p j s = armVertex p i b := hv.trans hv_eq
      rcases Nat.exists_eq_succ_of_ne_zero hb_pos.ne' with ⟨b', rfl⟩
      rcases s with _ | s'
      · rw [armVertex_zero] at heq_arm
        by_cases hb' : b' < p i - 1
        · rw [armVertex_succ_of_lt p i hb'] at heq_arm; simp [zero, arm] at heq_arm
        · rw [armVertex_succ_of_ge p i (by omega)] at heq_arm; simp [zero, top] at heq_arm
      · rw [armVertex_succ_of_lt p j (by omega)] at heq_arm
        by_cases hb' : b' < p i - 1
        · rw [armVertex_succ_of_lt p i hb'] at heq_arm
          have hcan := congrArg toCanonicalIndex heq_arm
          simp only [arm, CanonicalIndex.arm.injEq] at hcan; obtain ⟨rfl, hfin⟩ := hcan
          have hb'_eq : s' = b' := congrArg Fin.val (eq_of_heq hfin); subst hb'_eq hv_eq
          obtain rfl : q' = armSubpath p j a (s' + 1) hab.le hb := eq_of_heq hq'
          refine Or.inr ⟨j, a, s' + 2, by omega, hs, ?_⟩; rw [armSubpath_succ p j hab.le hs]; rfl
        · rw [armVertex_succ_of_ge p i (by omega)] at heq_arm; simp [arm, top] at heq_arm

private lemma path_to_zero_eq_nil {t : ℕ} {p : Fin t → ℕ} {u : OctopusQuiver p}
    (q : Quiver.Path u zero) :
    (⟨u, zero, q⟩ : TauCeti.Quiver.TotalPath (OctopusQuiver p)) = ⟨zero, zero, .nil⟩ := by
  rcases q with _ | ⟨q', a⟩
  · rfl
  · exact absurd (lt_of_path_cons q' a) (CanonicalIndex.zero_le _).not_gt

private lemma path_from_top_eq_nil {t : ℕ} {p : Fin t → ℕ} {v : OctopusQuiver p}
    (q : Quiver.Path top v) :
    (⟨top, v, q⟩ : TauCeti.Quiver.TotalPath (OctopusQuiver p)) = ⟨top, top, .nil⟩ := by
  rcases q with _ | ⟨q', a⟩
  · rfl
  · exact absurd (lt_of_path_cons q' a) (CanonicalIndex.le_top' _).not_gt

end QuiverStructure

end OctopusQuiver

section RingelCanonicalAlgebra

variable (k : Type u) [CommRing k] {n : ℕ}

/-- Full arm element $\gamma_i \in e_{\infty}(k\Delta(\mathbf{p}))e_0$ (`0` when `p i = 0`). -/
noncomputable def ringelArmElem {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    TauCeti.pathAlgebra k (OctopusQuiver p) :=
  if h : 0 < p i then
    TauCeti.PathAlgebra.ofPath ⟨OctopusQuiver.zero, OctopusQuiver.top,
      OctopusQuiver.fullArmPath p i h⟩
  else 0

/-- Definitional unfolding of `ringelArmElem`. -/
theorem ringelArmElem_def {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    ringelArmElem k p i = if h : 0 < p i then
      TauCeti.PathAlgebra.ofPath ⟨OctopusQuiver.zero, OctopusQuiver.top,
        OctopusQuiver.fullArmPath p i h⟩ else 0 := by rfl

/-- For `0 < p i`, `ringelArmElem k p i` is the path-algebra image of `fullArmPath p i h`. -/
@[simp, grind =] theorem ringelArmElem_of_pos {t : ℕ} {p : Fin t → ℕ} {i : Fin t} (h : 0 < p i) :
    ringelArmElem k p i = TauCeti.PathAlgebra.ofPath ⟨OctopusQuiver.zero, OctopusQuiver.top,
      OctopusQuiver.fullArmPath p i h⟩ := dite_eq_left h

/-- Left absorption of the sink idempotent `vertexIdempotent k top` by `ringelArmElem k p i`. -/
@[simp] theorem vertexIdempotent_top_mul_ringelArmElem {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    TauCeti.PathAlgebra.vertexIdempotent k OctopusQuiver.top * ringelArmElem k p i =
      ringelArmElem k p i := by
  rw [ringelArmElem_def]; split_ifs with h
  exacts [TauCeti.PathAlgebra.vertexIdempotent_mul_ofPath _, by simp]

/-- Right absorption of the source idempotent `vertexIdempotent k zero` by `ringelArmElem k p i`. -/
@[simp] theorem ringelArmElem_mul_vertexIdempotent_zero {t : ℕ} (p : Fin t → ℕ) (i : Fin t) :
    ringelArmElem k p i * TauCeti.PathAlgebra.vertexIdempotent k OctopusQuiver.zero =
      ringelArmElem k p i := by
  rw [ringelArmElem_def]; split_ifs with h
  exacts [TauCeti.PathAlgebra.ofPath_mul_vertexIdempotent _, by simp]

/-- Canonical trinomial relator $r_j = \gamma_{j+2} - \gamma_1 + \lambda_j \gamma_0$. -/
noncomputable def ringelRelator (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (j : Fin n) :
    TauCeti.pathAlgebra k (OctopusQuiver p) :=
  ringelArmElem k p j.succ.succ - ringelArmElem k p 1 + lam j • ringelArmElem k p 0

/-- Definitional unfolding of `ringelRelator`. -/
theorem ringelRelator_def (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (j : Fin n) :
    ringelRelator k p lam j =
      ringelArmElem k p j.succ.succ - ringelArmElem k p 1 + lam j • ringelArmElem k p 0 := by rfl

/-- Left absorption of the sink idempotent `vertexIdempotent k top` by `ringelRelator k p lam j`. -/
@[simp] theorem vertexIdempotent_top_mul_ringelRelator (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (j : Fin n) :
    TauCeti.PathAlgebra.vertexIdempotent k OctopusQuiver.top * ringelRelator k p lam j =
      ringelRelator k p lam j := by rw [ringelRelator_def, mul_add, mul_sub, mul_smul_comm]; simp

/-- Right absorption of the source idempotent `vertexIdempotent k zero` by
`ringelRelator k p lam j`. -/
@[simp] theorem ringelRelator_mul_vertexIdempotent_zero (p : Fin (n + 2) → ℕ) (lam : Fin n → k)
    (j : Fin n) :
    ringelRelator k p lam j * TauCeti.PathAlgebra.vertexIdempotent k OctopusQuiver.zero =
      ringelRelator k p lam j := by rw [ringelRelator_def, add_mul, sub_mul, smul_mul_assoc]; simp

/-- Two-sided relation ideal $J(\mathbf{p}, \boldsymbol{\lambda})$ generated by `ringelRelator`. -/
noncomputable def ringelRelTwoSidedIdeal (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    TwoSidedIdeal (TauCeti.pathAlgebra k (OctopusQuiver p)) :=
  TwoSidedIdeal.span (Set.range (ringelRelator k p lam))

/-- Underlying `Ideal` of `ringelRelTwoSidedIdeal k p lam` (carrying `Ideal.IsTwoSided`). -/
noncomputable abbrev ringelRelIdeal (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    Ideal (TauCeti.pathAlgebra k (OctopusQuiver p)) := (ringelRelTwoSidedIdeal k p lam).asIdeal

/-- Each canonical relator `ringelRelator k p lam j` lies in `ringelRelIdeal k p lam`. -/
theorem ringelRelator_mem_ringelRelIdeal (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (j : Fin n) :
    ringelRelator k p lam j ∈ ringelRelIdeal k p lam :=
  TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span ⟨j, rfl⟩)

private lemma mul_corner_top_zero {t : ℕ} {p : Fin t → ℕ}
    {r : TauCeti.pathAlgebra k (OctopusQuiver p)}
    (hl : TauCeti.PathAlgebra.vertexIdempotent k OctopusQuiver.top * r = r)
    (hr : r * TauCeti.PathAlgebra.vertexIdempotent k OctopusQuiver.zero = r)
    (a b : TauCeti.pathAlgebra k (OctopusQuiver p)) : ∃ c : k, a * r * b = c • r := by
  have hL (x) : ∃ c₁ : k, x * r = c₁ • r := by
    induction x using TauCeti.PathAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ ih₁ ih₂ =>
      rcases ih₁, ih₂ with ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩; exact ⟨c₁ + c₂, by rw [add_mul, h₁, h₂, add_smul]⟩
    | single y d =>
      rw [TauCeti.PathAlgebra.single_eq_smul_ofPath, smul_mul_assoc]; obtain ⟨u, _, q⟩ := y
      by_cases hu : u = OctopusQuiver.top
      · subst hu; exact ⟨d, by rw [OctopusQuiver.path_from_top_eq_nil q,
          ← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath, hl]⟩
      · exact ⟨0, by rw [← hl, ← mul_assoc,
          TauCeti.PathAlgebra.ofPath_mul_vertexIdempotent_of_ne _ (Ne.symm hu)]; simp⟩
  have hR (y) : ∃ c₂ : k, r * y = c₂ • r := by
    induction y using TauCeti.PathAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ ih₁ ih₂ =>
      rcases ih₁, ih₂ with ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩; exact ⟨c₁ + c₂, by rw [mul_add, h₁, h₂, add_smul]⟩
    | single z d =>
      rw [TauCeti.PathAlgebra.single_eq_smul_ofPath, mul_smul_comm]; obtain ⟨_, v, q⟩ := z
      by_cases hv : v = OctopusQuiver.zero
      · subst hv; exact ⟨d, by rw [OctopusQuiver.path_to_zero_eq_nil q,
          ← TauCeti.PathAlgebra.vertexIdempotent_eq_ofPath, hr]⟩
      · exact ⟨0, by rw [← hr, mul_assoc,
          TauCeti.PathAlgebra.vertexIdempotent_mul_ofPath_of_ne _ (Ne.symm hv)]; simp⟩
  rcases hL a, hR b with ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
  exact ⟨c₁ * c₂, by rw [hc₁, smul_mul_assoc, hc₂, smul_smul]⟩

/-- `ringelRelIdeal k p lam` coincides as a $k$-module with the span of `ringelRelator`. -/
theorem restrictScalars_ringelRelIdeal_eq_span (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    (ringelRelIdeal k p lam).restrictScalars k =
      Submodule.span k (Set.range (ringelRelator k p lam)) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [Submodule.restrictScalars_mem, TwoSidedIdeal.mem_asIdeal] at hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem _ hz => exact Submodule.subset_span hz
    | zero => exact zero_mem _
    | add _ _ _ _ hz₁ hz₂ => exact add_mem hz₁ hz₂
    | neg _ _ hz => exact neg_mem hz
    | left_absorb a _ _ hz =>
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ mul_add a _ _ ▸ add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ mul_smul_comm c a _ ▸ Submodule.smul_mem _ c h₁) hz
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := mul_corner_top_zero k (vertexIdempotent_top_mul_ringelRelator k p lam j)
        (ringelRelator_mul_vertexIdempotent_zero k p lam j) a 1
      rw [mul_one] at hc; rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
    | right_absorb b _ _ hz =>
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ add_mul _ _ b ▸ add_mem h₁ h₂)
        (fun c _ _ h₁ ↦ smul_mul_assoc c _ b ▸ Submodule.smul_mem _ c h₁) hz
      rintro _ ⟨j, rfl⟩
      obtain ⟨c, hc⟩ := mul_corner_top_zero k (vertexIdempotent_top_mul_ringelRelator k p lam j)
        (ringelRelator_mul_vertexIdempotent_zero k p lam j) 1 b
      rw [one_mul] at hc; rw [hc]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩; exact ringelRelator_mem_ringelRelIdeal k p lam j

/-- **Ringel's canonical $k$-algebra** $\Lambda(\mathbf{p}, \boldsymbol{\lambda})$. -/
noncomputable abbrev RingelCanonicalAlg (p : Fin (n + 2) → ℕ) (lam : Fin n → k) : Type u :=
  TauCeti.pathAlgebra k (OctopusQuiver p) ⧸ ringelRelIdeal k p lam

namespace RingelCanonicalAlg

/-- Quotient $k$-algebra projection onto `RingelCanonicalAlg k p lam`. -/
noncomputable def mk (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    TauCeti.pathAlgebra k (OctopusQuiver p) →ₐ[k] RingelCanonicalAlg k p lam :=
  Ideal.Quotient.mkₐ k (ringelRelIdeal k p lam)

/-- Definitional unfolding of `RingelCanonicalAlg.mk`. -/
theorem mk_def (p : Fin (n + 2) → ℕ) (lam : Fin n → k) :
    mk k p lam = Ideal.Quotient.mkₐ k (ringelRelIdeal k p lam) := by rfl

/-- The canonical quotient projection `RingelCanonicalAlg.mk` is surjective. -/
theorem mk_surjective (p : Fin (n + 2) → ℕ) (lam : Fin n → k) : Function.Surjective (mk k p lam) :=
  Ideal.Quotient.mkₐ_surjective k (ringelRelIdeal k p lam)

/-- An element of the path algebra maps to `0` in `RingelCanonicalAlg` iff it lies in
`ringelRelIdeal`. -/
@[simp, grind =] theorem mk_eq_zero_iff {p : Fin (n + 2) → ℕ} {lam : Fin n → k}
    {x : TauCeti.pathAlgebra k (OctopusQuiver p)} :
    mk k p lam x = 0 ↔ x ∈ ringelRelIdeal k p lam := by
  rw [mk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- Every canonical relator `ringelRelator k p lam j` vanishes in `RingelCanonicalAlg k p lam`. -/
@[simp, grind =] theorem mk_ringelRelator (p : Fin (n + 2) → ℕ) (lam : Fin n → k) (j : Fin n) :
    mk k p lam (ringelRelator k p lam j) = 0 :=
  (mk_eq_zero_iff k).mpr (ringelRelator_mem_ringelRelIdeal k p lam j)

/-- Universal $k$-algebra lift out of `RingelCanonicalAlg k p lam`. -/
noncomputable def lift {p : Fin (n + 2) → ℕ} {lam : Fin n → k} {A : Type*} [Semiring A]
    [Algebra k A] (f : TauCeti.pathAlgebra k (OctopusQuiver p) →ₐ[k] A)
    (hf : ∀ j : Fin n, f (ringelRelator k p lam j) = 0) : RingelCanonicalAlg k p lam →ₐ[k] A :=
  Ideal.Quotient.liftₐ (ringelRelIdeal k p lam) f fun _ hx ↦ by
    have hle : ringelRelTwoSidedIdeal k p lam ≤ TwoSidedIdeal.ker f := by
      refine TwoSidedIdeal.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
      exact (TwoSidedIdeal.mem_ker f).mpr (hf j)
    exact (TwoSidedIdeal.mem_ker f).mp (hle (TwoSidedIdeal.mem_asIdeal.mp hx))

/-- Computation rule for `RingelCanonicalAlg.lift` on a quotient class `mk k p lam x`. -/
@[simp, grind =] theorem lift_mk {p : Fin (n + 2) → ℕ} {lam : Fin n → k} {A : Type*} [Semiring A]
    [Algebra k A] (f : TauCeti.pathAlgebra k (OctopusQuiver p) →ₐ[k] A)
    (hf : ∀ j : Fin n, f (ringelRelator k p lam j) = 0)
    (x : TauCeti.pathAlgebra k (OctopusQuiver p)) : lift k f hf (mk k p lam x) = f x := by rfl

/-- Uniqueness of the universal $k$-algebra lift out of `RingelCanonicalAlg k p lam`. -/
theorem lift_unique {p : Fin (n + 2) → ℕ} {lam : Fin n → k} {A : Type*} [Semiring A]
    [Algebra k A] {f : TauCeti.pathAlgebra k (OctopusQuiver p) →ₐ[k] A}
    (hf : ∀ j : Fin n, f (ringelRelator k p lam j) = 0)
    (g : RingelCanonicalAlg k p lam →ₐ[k] A) (hg : g.comp (mk k p lam) = f) : g = lift k f hf := by
  refine AlgHom.ext fun y ↦ ?_; obtain ⟨x, rfl⟩ := mk_surjective k p lam y
  rw [lift_mk, ← hg, AlgHom.comp_apply]

end RingelCanonicalAlg

end RingelCanonicalAlgebra

end AlgebraicGeometry
