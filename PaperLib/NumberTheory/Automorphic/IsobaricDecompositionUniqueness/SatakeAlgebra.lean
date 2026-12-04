module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fintype.Card

/-!
# Global Unramified Satake Algebra, Isobaric Sums, and Finite-$S$-Excision Pole Invariance

Global algebraic and real-analytic infrastructure for unramified Satake parameter systems,
pairwise and iterated isobaric sums $\boxplus$, bilinear multiplicativity of local and
finite-transition Rankin–Selberg Euler factors, and invariance of real-analytic logarithmic pole
orders at $s = 1$ under excision of finitely many places subject to the strict Jacquet–Shalika
bound $\|\alpha_{v, i}\| < \sqrt{q_v}$ (H. Jacquet and J. A. Shalika, *On Euler products and the
classification of automorphic representations II*, Amer. J. Math. **103**, 1981, 777–815, §§1–4,
and S. Gelbart and F. Shahidi, *Analytic Properties of Automorphic L-Functions*, Ch. I, §4).

## Main declarations

- `AutomorphicForm.GlobalSatakeSpace`,
  `AutomorphicForm.SatakeEquivOutside`, `AutomorphicForm.AlmostEverywhereSatakeEquiv`,
  `AutomorphicForm.AlmostEverywhereSatakeEquiv.deg_eq`
- `AutomorphicForm.isobaricSumPair`, `AutomorphicForm.isobaricSumList`,
  `AutomorphicForm.ofFn_isobaricSumPair_satake`, `AutomorphicForm.ofFn_isobaricSumList_satake`,
  `AutomorphicForm.deg_isobaricSumList`, `AutomorphicForm.satakeEquivOutside_empty_of_perm`
- `AutomorphicForm.systemLocalRankinFactor`,
  `AutomorphicForm.systemLocalRankinFactor_congr_of_satakeEquivOutside`,
  `AutomorphicForm.systemLocalRankinFactor_isobaricSumList`
- `AutomorphicForm.IsJacquetShalikaBoundedOutside`, `AutomorphicForm.transitionRankinProduct`,
  `AutomorphicForm.transitionRankinProduct_continuousAt_and_ne_zero_one`,
  `AutomorphicForm.HasLogPoleOrderAtOne`, `AutomorphicForm.hasLogPoleOrderAtOne_iff_of_transition`
- `AutomorphicForm.trivialPrimeSatakeSpace`, `AutomorphicForm.alternatingUnitaryPrimeSatakeSpace`,
  `AutomorphicForm.complementaryQuarterPrimeSatakeSpace`,
  `AutomorphicForm.rankThreeIsobaricPrimeSatakeSpace`, `AutomorphicForm.gl2BoundarySatakeSpace`,
  `AutomorphicForm.transitionRankinProduct_shifts_logPoleOrder_at_boundary`

## Source correspondence

- Companion blueprint `IsobaricDecompositionUniqueness/SatakeAlgebra.tex`,
  `\label{sec:js-isobaric-satake-algebra}` (`\label{def:js-isa-global-satake-system}` through
  `\label{thm:js-isa-boundary-sharpness}`).
-/

@[expose] public section

namespace AutomorphicForm

open Finset Filter
open scoped Topology

/-! ### 1. Global Unramified Satake Systems and Outside-$S$ Equivalence -/

section GlobalSatakeCarrier

/-- Global unramified Satake parameter carrier over `Place`, recording `deg : ℕ`, finite ramified
locus `ramified : Finset Place`, and local Satake tuples `satake : Place → Fin deg → ℂ`. -/
structure GlobalSatakeSpace (Place : Type*) where
  /-- Global Euler degree $d \in \mathbb{N}$ of the Satake system. -/
  deg : ℕ
  /-- Finite set $S \subset \mathrm{Place}$ of ramified places. -/
  ramified : Finset Place
  /-- Local complex Satake parameter tuple $(\alpha_{v, 0}, \dots, \alpha_{v, d - 1})$ at $v$. -/
  satake : Place → Fin deg → ℂ

/-- Zero-degree everywhere-unramified global Satake space $0_{\mathrm{Place}}$. -/
def zeroGlobalSatakeSpace (Place : Type*) : GlobalSatakeSpace Place := ⟨0, ∅, fun _ i ↦ i.elim0⟩

/-- The zero-degree global Satake space has degree $0$. -/
@[simp] lemma deg_zeroGlobalSatakeSpace (Place : Type*) :
    (zeroGlobalSatakeSpace Place).deg = 0 := rfl

/-- The zero-degree global Satake space has empty ramified locus. -/
@[simp] lemma ramified_zeroGlobalSatakeSpace (Place : Type*) :
    (zeroGlobalSatakeSpace Place).ramified = ∅ := rfl

/-- At every place $v$, the local Satake multiset of `zeroGlobalSatakeSpace` is $0$. -/
lemma ofFn_zeroGlobalSatakeSpace_satake {Place : Type*} (v : Place) :
    (List.ofFn ((zeroGlobalSatakeSpace Place).satake v) : Multiset ℂ) = 0 := by
  simp [zeroGlobalSatakeSpace]

/-- Unordered local Satake multiset $\mathcal{M}_\pi(v)$ of $\pi$ at place $v$. -/
def satakeMultiset {Place : Type*} (π : GlobalSatakeSpace Place) (v : Place) : Multiset ℂ :=
  (List.ofFn (π.satake v) : Multiset ℂ)

/-- Unfolding formula for `AutomorphicForm.satakeMultiset`. -/
lemma satakeMultiset_def {Place : Type*} (π : GlobalSatakeSpace Place) (v : Place) :
    satakeMultiset π v = (List.ofFn (π.satake v) : Multiset ℂ) := rfl

/-- At every place $v$, the cardinality of `satakeMultiset π v` equals `π.deg`. -/
theorem card_satakeMultiset {Place : Type*} (π : GlobalSatakeSpace Place) (v : Place) :
    (satakeMultiset π v).card = π.deg := by simp [satakeMultiset]

/-- Two global Satake systems are Satake-equivalent outside $S$ if their unordered local Satake
multisets agree at every place $v \notin S$. -/
def SatakeEquivOutside {Place : Type*} (S : Finset Place)
    (π₁ π₂ : GlobalSatakeSpace Place) : Prop :=
  ∀ v : Place, v ∉ S →
    (List.ofFn (π₁.satake v) : Multiset ℂ) = (List.ofFn (π₂.satake v) : Multiset ℂ)

/-- Definitional equation for `AutomorphicForm.SatakeEquivOutside`. -/
lemma satakeEquivOutside_def {Place : Type*} (S : Finset Place)
    (π₁ π₂ : GlobalSatakeSpace Place) :
    SatakeEquivOutside S π₁ π₂ = (∀ v : Place, v ∉ S →
      (List.ofFn (π₁.satake v) : Multiset ℂ) = (List.ofFn (π₂.satake v) : Multiset ℂ)) := rfl

/-- Membership characterization of `AutomorphicForm.SatakeEquivOutside`. -/
lemma satakeEquivOutside_iff {Place : Type*} (S : Finset Place)
    (π₁ π₂ : GlobalSatakeSpace Place) :
    SatakeEquivOutside S π₁ π₂ ↔ ∀ v : Place, v ∉ S →
      (List.ofFn (π₁.satake v) : Multiset ℂ) = (List.ofFn (π₂.satake v) : Multiset ℂ) := Iff.rfl

/-- Almost-everywhere Satake equivalence: `SatakeEquivOutside S` for some finite set $S$. -/
def AlmostEverywhereSatakeEquiv {Place : Type*} (π₁ π₂ : GlobalSatakeSpace Place) : Prop :=
  ∃ S : Finset Place, SatakeEquivOutside S π₁ π₂

/-- Definitional equation for `AutomorphicForm.AlmostEverywhereSatakeEquiv`. -/
lemma almostEverywhereSatakeEquiv_def {Place : Type*} (π₁ π₂ : GlobalSatakeSpace Place) :
    AlmostEverywhereSatakeEquiv π₁ π₂ = ∃ S : Finset Place, SatakeEquivOutside S π₁ π₂ := rfl

/-- Existential characterization of `AutomorphicForm.AlmostEverywhereSatakeEquiv`. -/
lemma almostEverywhereSatakeEquiv_iff {Place : Type*} (π₁ π₂ : GlobalSatakeSpace Place) :
    AlmostEverywhereSatakeEquiv π₁ π₂ ↔ ∃ S : Finset Place, SatakeEquivOutside S π₁ π₂ := Iff.rfl

/-- Reflexivity of `AutomorphicForm.SatakeEquivOutside`. -/
theorem SatakeEquivOutside.refl {Place : Type*} (S : Finset Place)
    (π : GlobalSatakeSpace Place) : SatakeEquivOutside S π π := fun _ _ ↦ rfl

/-- Symmetry of `AutomorphicForm.SatakeEquivOutside`. -/
theorem SatakeEquivOutside.symm {Place : Type*} {S : Finset Place}
    {π₁ π₂ : GlobalSatakeSpace Place} (h : SatakeEquivOutside S π₁ π₂) :
    SatakeEquivOutside S π₂ π₁ := fun v hv ↦ (h v hv).symm

/-- Transitivity of `AutomorphicForm.SatakeEquivOutside` at a fixed finite set $S$. -/
theorem SatakeEquivOutside.trans {Place : Type*} {S : Finset Place}
    {π₁ π₂ π₃ : GlobalSatakeSpace Place}
    (h₁₂ : SatakeEquivOutside S π₁ π₂) (h₂₃ : SatakeEquivOutside S π₂ π₃) :
    SatakeEquivOutside S π₁ π₃ := fun v hv ↦ (h₁₂ v hv).trans (h₂₃ v hv)

/-- For every finite set $S$, `SatakeEquivOutside S` is an equivalence relation. -/
theorem equivalence_satakeEquivOutside {Place : Type*} (S : Finset Place) :
    Equivalence (SatakeEquivOutside S) :=
  ⟨SatakeEquivOutside.refl S, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Setoid of global Satake systems modulo `SatakeEquivOutside S`. -/
def satakeEquivOutsideSetoid {Place : Type*} (S : Finset Place) :
    Setoid (GlobalSatakeSpace Place) := ⟨SatakeEquivOutside S, equivalence_satakeEquivOutside S⟩

/-- Underlying relation of `AutomorphicForm.satakeEquivOutsideSetoid`. -/
lemma satakeEquivOutsideSetoid_rel {Place : Type*} (S : Finset Place)
    (π₁ π₂ : GlobalSatakeSpace Place) :
    (satakeEquivOutsideSetoid S).r π₁ π₂ ↔ SatakeEquivOutside S π₁ π₂ := Iff.rfl

/-- Monotonicity of `SatakeEquivOutside` under $S_1 \subseteq S_2$. -/
theorem SatakeEquivOutside.mono {Place : Type*} {S₁ S₂ : Finset Place} (hS : S₁ ⊆ S₂)
    {π₁ π₂ : GlobalSatakeSpace Place} (h : SatakeEquivOutside S₁ π₁ π₂) :
    SatakeEquivOutside S₂ π₁ π₂ := fun v hv ↦ h v (fun hv₁ ↦ hv (hS hv₁))

/-- Everywhere Satake equivalence (`S = ∅`) implies `SatakeEquivOutside S` for any finite $S$. -/
theorem SatakeEquivOutside.of_empty {Place : Type*} {π₁ π₂ : GlobalSatakeSpace Place}
    (h : SatakeEquivOutside ∅ π₁ π₂) (S : Finset Place) : SatakeEquivOutside S π₁ π₂ :=
  h.mono (Finset.empty_subset S)

/-- `SatakeEquivOutside S` implies `AlmostEverywhereSatakeEquiv`. -/
theorem SatakeEquivOutside.almostEverywhereSatakeEquiv {Place : Type*} {S : Finset Place}
    {π₁ π₂ : GlobalSatakeSpace Place} (h : SatakeEquivOutside S π₁ π₂) :
    AlmostEverywhereSatakeEquiv π₁ π₂ := ⟨S, h⟩

/-- Any witness place $v \notin S$ under `SatakeEquivOutside S π₁ π₂` forces `π₁.deg = π₂.deg`. -/
theorem SatakeEquivOutside.deg_eq_of_notMem {Place : Type*} {S : Finset Place}
    {π₁ π₂ : GlobalSatakeSpace Place} (h : SatakeEquivOutside S π₁ π₂)
    {v : Place} (hv : v ∉ S) : π₁.deg = π₂.deg := by
  simpa only [Multiset.coe_card, List.length_ofFn] using congrArg Multiset.card (h v hv)

/-- Reflexivity of `AutomorphicForm.AlmostEverywhereSatakeEquiv`. -/
theorem AlmostEverywhereSatakeEquiv.refl {Place : Type*} (π : GlobalSatakeSpace Place) :
    AlmostEverywhereSatakeEquiv π π := ⟨∅, SatakeEquivOutside.refl ∅ π⟩

/-- Symmetry of `AutomorphicForm.AlmostEverywhereSatakeEquiv`. -/
theorem AlmostEverywhereSatakeEquiv.symm {Place : Type*}
    {π₁ π₂ : GlobalSatakeSpace Place} :
    AlmostEverywhereSatakeEquiv π₁ π₂ → AlmostEverywhereSatakeEquiv π₂ π₁
  | ⟨S, hS⟩ => ⟨S, hS.symm⟩

/-- Transitivity of `AlmostEverywhereSatakeEquiv` via finite union $S_1 \cup S_2$. -/
theorem AlmostEverywhereSatakeEquiv.trans {Place : Type*} {π₁ π₂ π₃ : GlobalSatakeSpace Place}
    (h₁₂ : AlmostEverywhereSatakeEquiv π₁ π₂) (h₂₃ : AlmostEverywhereSatakeEquiv π₂ π₃) :
    AlmostEverywhereSatakeEquiv π₁ π₃ := by
  classical
  obtain ⟨S₁, h₁⟩ := h₁₂
  obtain ⟨S₂, h₂⟩ := h₂₃
  exact ⟨S₁ ∪ S₂, (h₁.mono Finset.subset_union_left).trans (h₂.mono Finset.subset_union_right)⟩

/-- `AlmostEverywhereSatakeEquiv` is an equivalence relation on `GlobalSatakeSpace Place`. -/
theorem equivalence_almostEverywhereSatakeEquiv (Place : Type*) :
    Equivalence (@AlmostEverywhereSatakeEquiv Place) :=
  ⟨AlmostEverywhereSatakeEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Canonical `Setoid` instance on `GlobalSatakeSpace Place` via `AlmostEverywhereSatakeEquiv`. -/
scoped instance instSetoidGlobalSatakeSpace (Place : Type*) : Setoid (GlobalSatakeSpace Place) :=
  ⟨AlmostEverywhereSatakeEquiv, equivalence_almostEverywhereSatakeEquiv Place⟩

/-- Named setoid of global Satake systems modulo almost-everywhere Satake equivalence. -/
def almostEverywhereSatakeSetoid (Place : Type*) : Setoid (GlobalSatakeSpace Place) :=
  instSetoidGlobalSatakeSpace Place

/-- Underlying relation of `AutomorphicForm.almostEverywhereSatakeSetoid`. -/
lemma almostEverywhereSatakeSetoid_rel {Place : Type*} (π₁ π₂ : GlobalSatakeSpace Place) :
    (almostEverywhereSatakeSetoid Place).r π₁ π₂ ↔ AlmostEverywhereSatakeEquiv π₁ π₂ := Iff.rfl

/-- Over an infinite place set `Place`, `AlmostEverywhereSatakeEquiv π₁ π₂` forces
`π₁.deg = π₂.deg`. -/
theorem AlmostEverywhereSatakeEquiv.deg_eq {Place : Type*} [Infinite Place]
    {π₁ π₂ : GlobalSatakeSpace Place} : AlmostEverywhereSatakeEquiv π₁ π₂ → π₁.deg = π₂.deg
  | ⟨S, hS⟩ => let ⟨_, hv⟩ := Infinite.exists_notMem_finset S
      hS.deg_eq_of_notMem hv

end GlobalSatakeCarrier

/-! ### 2. Isobaric Sums $\boxplus$, Multiset Additivity, and Permutation Invariance -/

section IsobaricSumAlgebra

private lemma multiset_ofFn_append {α : Type*} {m n : ℕ} (f : Fin m → α) (g : Fin n → α) :
    (List.ofFn (Fin.append f g) : Multiset α) =
      (List.ofFn f : Multiset α) + (List.ofFn g : Multiset α) := by
  have hlist : List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
    rw [List.ofFn_add]
    congr 1
    · refine congrArg List.ofFn (funext fun i ↦ ?_)
      have hcast : Fin.castLE (Nat.le_add_right m n) i = Fin.castAdd n i := Fin.ext rfl
      rw [hcast, Fin.append_left]
    · exact congrArg List.ofFn (funext fun j ↦ Fin.append_right f g j)
  simpa only [Multiset.coe_add] using congrArg (fun L : List α ↦ (L : Multiset α)) hlist

/-- Pairwise isobaric sum $\pi_1 \boxplus \pi_2$ of two global Satake systems. -/
def isobaricSumPair {Place : Type*} [DecidableEq Place]
    (π₁ π₂ : GlobalSatakeSpace Place) : GlobalSatakeSpace Place :=
  ⟨π₁.deg + π₂.deg, π₁.ramified ∪ π₂.ramified, fun v ↦ Fin.append (π₁.satake v) (π₂.satake v)⟩

/-- Degree of `isobaricSumPair π₁ π₂`. -/
@[simp] lemma deg_isobaricSumPair {Place : Type*} [DecidableEq Place]
    (π₁ π₂ : GlobalSatakeSpace Place) : (isobaricSumPair π₁ π₂).deg = π₁.deg + π₂.deg := rfl

/-- Ramified locus of `isobaricSumPair π₁ π₂`. -/
@[simp] lemma ramified_isobaricSumPair {Place : Type*} [DecidableEq Place]
    (π₁ π₂ : GlobalSatakeSpace Place) :
    (isobaricSumPair π₁ π₂).ramified = π₁.ramified ∪ π₂.ramified := rfl

/-- Local Satake tuple of `isobaricSumPair π₁ π₂` at place $v$. -/
@[simp] lemma satake_isobaricSumPair {Place : Type*} [DecidableEq Place]
    (π₁ π₂ : GlobalSatakeSpace Place) (v : Place) :
    (isobaricSumPair π₁ π₂).satake v = Fin.append (π₁.satake v) (π₂.satake v) := rfl

/-- Iterated isobaric sum $\boxplus L$ of a finite list of global Satake systems. -/
def isobaricSumList {Place : Type*} [DecidableEq Place] :
    List (GlobalSatakeSpace Place) → GlobalSatakeSpace Place
  | [] => zeroGlobalSatakeSpace Place
  | π :: L => isobaricSumPair π (isobaricSumList L)

/-- Base evaluation of `isobaricSumList` on `[]`. -/
@[simp] lemma isobaricSumList_nil (Place : Type*) [DecidableEq Place] :
    isobaricSumList ([] : List (GlobalSatakeSpace Place)) = zeroGlobalSatakeSpace Place := rfl

/-- Recursive step of `isobaricSumList` on `π :: L`. -/
@[simp] lemma isobaricSumList_cons {Place : Type*} [DecidableEq Place]
    (π : GlobalSatakeSpace Place) (L : List (GlobalSatakeSpace Place)) :
    isobaricSumList (π :: L) = isobaricSumPair π (isobaricSumList L) := rfl

/-- Exact local multiset additivity of `isobaricSumPair` at every place $v$. -/
theorem ofFn_isobaricSumPair_satake {Place : Type*} [DecidableEq Place]
    (π₁ π₂ : GlobalSatakeSpace Place) (v : Place) :
    (List.ofFn ((isobaricSumPair π₁ π₂).satake v) : Multiset ℂ) =
      (List.ofFn (π₁.satake v) : Multiset ℂ) + (List.ofFn (π₂.satake v) : Multiset ℂ) :=
  multiset_ofFn_append (π₁.satake v) (π₂.satake v)

/-- Exact local multiset additivity of `isobaricSumList` at every place $v$. -/
theorem ofFn_isobaricSumList_satake {Place : Type*} [DecidableEq Place]
    (L : List (GlobalSatakeSpace Place)) (v : Place) :
    (List.ofFn ((isobaricSumList L).satake v) : Multiset ℂ) =
      (L.map (fun π ↦ (List.ofFn (π.satake v) : Multiset ℂ))).sum := by
  induction L with
  | nil => simp [zeroGlobalSatakeSpace]
  | cons π tail ih =>
    rw [isobaricSumList_cons, ofFn_isobaricSumPair_satake, ih, List.map_cons, List.sum_cons]

/-- Local Satake multiset compatibility of `isobaricSumList` under list concatenation `++`. -/
theorem ofFn_isobaricSumList_append_satake {Place : Type*} [DecidableEq Place]
    (L₁ L₂ : List (GlobalSatakeSpace Place)) (v : Place) :
    (List.ofFn ((isobaricSumList (L₁ ++ L₂)).satake v) : Multiset ℂ) =
      (List.ofFn ((isobaricSumPair (isobaricSumList L₁) (isobaricSumList L₂)).satake v) :
        Multiset ℂ) := by
  rw [ofFn_isobaricSumList_satake, List.map_append, List.sum_append,
    ofFn_isobaricSumPair_satake, ofFn_isobaricSumList_satake, ofFn_isobaricSumList_satake]

/-- Degree additivity of `isobaricSumList`. -/
@[simp] theorem deg_isobaricSumList {Place : Type*} [DecidableEq Place]
    (L : List (GlobalSatakeSpace Place)) :
    (isobaricSumList L).deg = (L.map GlobalSatakeSpace.deg).sum := by
  induction L with
  | nil => rfl
  | cons π tail ih =>
    rw [isobaricSumList_cons, deg_isobaricSumPair, ih, List.map_cons, List.sum_cons]

/-- Degree of `isobaricSumList (L₁ ++ L₂)` splits additively. -/
theorem deg_isobaricSumList_append {Place : Type*} [DecidableEq Place]
    (L₁ L₂ : List (GlobalSatakeSpace Place)) :
    (isobaricSumList (L₁ ++ L₂)).deg = (isobaricSumList L₁).deg + (isobaricSumList L₂).deg := by
  rw [deg_isobaricSumList, List.map_append, List.sum_append,
    deg_isobaricSumList, deg_isobaricSumList]

/-- Membership in `(isobaricSumList L).ramified` holds iff ramified for some constituent in `L`. -/
theorem mem_ramified_isobaricSumList_iff {Place : Type*} [DecidableEq Place]
    {L : List (GlobalSatakeSpace Place)} {v : Place} :
    v ∈ (isobaricSumList L).ramified ↔ ∃ π ∈ L, v ∈ π.ramified := by
  induction L with
  | nil => simp
  | cons π tail ih =>
    rw [isobaricSumList_cons, ramified_isobaricSumPair, Finset.mem_union, ih]
    simp

/-- Singleton normalization: $\boxplus [\pi] \sim_\emptyset \pi$. -/
theorem satakeEquivOutside_empty_isobaricSumList_singleton {Place : Type*} [DecidableEq Place]
    (π : GlobalSatakeSpace Place) : SatakeEquivOutside ∅ (isobaricSumList [π]) π :=
  fun v _ ↦ by
    rw [isobaricSumList_cons, isobaricSumList_nil, ofFn_isobaricSumPair_satake,
      ofFn_zeroGlobalSatakeSpace_satake, add_zero]

/-- Commutativity of `isobaricSumPair` up to `SatakeEquivOutside ∅`. -/
theorem satakeEquivOutside_empty_isobaricSumPair_comm {Place : Type*} [DecidableEq Place]
    (π₁ π₂ : GlobalSatakeSpace Place) :
    SatakeEquivOutside ∅ (isobaricSumPair π₁ π₂) (isobaricSumPair π₂ π₁) :=
  fun v _ ↦ by rw [ofFn_isobaricSumPair_satake, ofFn_isobaricSumPair_satake, add_comm]

/-- Associativity of `isobaricSumPair` up to `SatakeEquivOutside ∅`. -/
theorem satakeEquivOutside_empty_isobaricSumPair_assoc {Place : Type*} [DecidableEq Place]
    (π₁ π₂ π₃ : GlobalSatakeSpace Place) :
    SatakeEquivOutside ∅ (isobaricSumPair (isobaricSumPair π₁ π₂) π₃)
      (isobaricSumPair π₁ (isobaricSumPair π₂ π₃)) :=
  fun _ _ ↦ by simp only [ofFn_isobaricSumPair_satake, add_assoc]

/-- Left identity law $0 \boxplus \pi \sim_\emptyset \pi$. -/
theorem satakeEquivOutside_empty_zero_isobaricSumPair {Place : Type*} [DecidableEq Place]
    (π : GlobalSatakeSpace Place) :
    SatakeEquivOutside ∅ (isobaricSumPair (zeroGlobalSatakeSpace Place) π) π :=
  fun v _ ↦ by rw [ofFn_isobaricSumPair_satake, ofFn_zeroGlobalSatakeSpace_satake, zero_add]

/-- Right identity law $\pi \boxplus 0 \sim_\emptyset \pi$. -/
theorem satakeEquivOutside_empty_isobaricSumPair_zero {Place : Type*} [DecidableEq Place]
    (π : GlobalSatakeSpace Place) :
    SatakeEquivOutside ∅ (isobaricSumPair π (zeroGlobalSatakeSpace Place)) π :=
  fun v _ ↦ by rw [ofFn_isobaricSumPair_satake, ofFn_zeroGlobalSatakeSpace_satake, add_zero]

/-- List concatenation law $\boxplus(L_1 \mathbin{+\!\!+} L_2) \sim_\emptyset (\boxplus L_1)
\boxplus (\boxplus L_2)$. -/
theorem satakeEquivOutside_empty_isobaricSumList_append {Place : Type*} [DecidableEq Place]
    (L₁ L₂ : List (GlobalSatakeSpace Place)) :
    SatakeEquivOutside ∅ (isobaricSumList (L₁ ++ L₂))
      (isobaricSumPair (isobaricSumList L₁) (isobaricSumList L₂)) :=
  fun v _ ↦ ofFn_isobaricSumList_append_satake L₁ L₂ v

/-- Congruence of `isobaricSumPair` with respect to `SatakeEquivOutside S`. -/
theorem SatakeEquivOutside.isobaricSumPair {Place : Type*} [DecidableEq Place]
    {S : Finset Place} {π₁ π₁' π₂ π₂' : GlobalSatakeSpace Place}
    (h₁ : SatakeEquivOutside S π₁ π₁') (h₂ : SatakeEquivOutside S π₂ π₂') :
    SatakeEquivOutside S (AutomorphicForm.isobaricSumPair π₁ π₂)
      (AutomorphicForm.isobaricSumPair π₁' π₂') :=
  fun v hv ↦ by rw [ofFn_isobaricSumPair_satake, ofFn_isobaricSumPair_satake, h₁ v hv, h₂ v hv]

/-- Congruence of `isobaricSumPair` with respect to `AlmostEverywhereSatakeEquiv`. -/
theorem AlmostEverywhereSatakeEquiv.isobaricSumPair {Place : Type*} [DecidableEq Place]
    {π₁ π₁' π₂ π₂' : GlobalSatakeSpace Place} :
    AlmostEverywhereSatakeEquiv π₁ π₁' → AlmostEverywhereSatakeEquiv π₂ π₂' →
      AlmostEverywhereSatakeEquiv (AutomorphicForm.isobaricSumPair π₁ π₂)
        (AutomorphicForm.isobaricSumPair π₁' π₂')
  | ⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩ => ⟨S₁ ∪ S₂, (hS₁.mono Finset.subset_union_left).isobaricSumPair
      (hS₂.mono Finset.subset_union_right)⟩

/-- Listwise congruence of `isobaricSumList` with respect to `SatakeEquivOutside S`. -/
theorem SatakeEquivOutside.isobaricSumList_forall₂ {Place : Type*} [DecidableEq Place]
    {S : Finset Place} {L₁ L₂ : List (GlobalSatakeSpace Place)}
    (h : List.Forall₂ (SatakeEquivOutside S) L₁ L₂) :
    SatakeEquivOutside S (isobaricSumList L₁) (isobaricSumList L₂) := by
  induction h with
  | nil => exact SatakeEquivOutside.refl S _
  | cons hhead _ ih => exact hhead.isobaricSumPair ih

/-- Listwise congruence of `isobaricSumList` with respect to `AlmostEverywhereSatakeEquiv`. -/
theorem AlmostEverywhereSatakeEquiv.isobaricSumList_forall₂ {Place : Type*} [DecidableEq Place]
    {L₁ L₂ : List (GlobalSatakeSpace Place)}
    (h : List.Forall₂ AlmostEverywhereSatakeEquiv L₁ L₂) :
    AlmostEverywhereSatakeEquiv (isobaricSumList L₁) (isobaricSumList L₂) := by
  induction h with
  | nil => exact AlmostEverywhereSatakeEquiv.refl _
  | cons hhead _ ih => exact hhead.isobaricSumPair ih

/-- Additive Grothendieck cancellation law for `isobaricSumPair` under `SatakeEquivOutside S`. -/
theorem satakeEquivOutside_isobaricSumPair_left_iff {Place : Type*} [DecidableEq Place]
    (S : Finset Place) (τ π₁ π₂ : GlobalSatakeSpace Place) :
    SatakeEquivOutside S (isobaricSumPair τ π₁) (isobaricSumPair τ π₂) ↔
      SatakeEquivOutside S π₁ π₂ := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ (SatakeEquivOutside.refl S τ).isobaricSumPair h⟩
  have hv_eq := h v hv
  rw [ofFn_isobaricSumPair_satake, ofFn_isobaricSumPair_satake] at hv_eq
  exact add_left_cancel hv_eq

/-- Additive Grothendieck cancellation law for `isobaricSumPair` under
`AlmostEverywhereSatakeEquiv`. -/
theorem almostEverywhereSatakeEquiv_isobaricSumPair_left_iff {Place : Type*} [DecidableEq Place]
    (τ π₁ π₂ : GlobalSatakeSpace Place) :
    AlmostEverywhereSatakeEquiv (isobaricSumPair τ π₁) (isobaricSumPair τ π₂) ↔
      AlmostEverywhereSatakeEquiv π₁ π₂ :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨S, (satakeEquivOutside_isobaricSumPair_left_iff S τ π₁ π₂).mp hS⟩,
    fun h ↦ (AlmostEverywhereSatakeEquiv.refl τ).isobaricSumPair h⟩

/-- Permutation invariance of `isobaricSumList`: $L_1 \sim L_2 \implies \boxplus L_1 \sim_\emptyset
\boxplus L_2$. -/
theorem satakeEquivOutside_empty_of_perm {Place : Type*} [DecidableEq Place]
    {L₁ L₂ : List (GlobalSatakeSpace Place)} (h : L₁.Perm L₂) :
    SatakeEquivOutside ∅ (isobaricSumList L₁) (isobaricSumList L₂) := fun v _ ↦ by
  rw [ofFn_isobaricSumList_satake, ofFn_isobaricSumList_satake]
  exact (h.map (fun π ↦ (List.ofFn (π.satake v) : Multiset ℂ))).sum_eq

/-- Permutation invariance of `isobaricSumList` up to `AlmostEverywhereSatakeEquiv`. -/
theorem almostEverywhereSatakeEquiv_of_perm {Place : Type*} [DecidableEq Place]
    {L₁ L₂ : List (GlobalSatakeSpace Place)} (h : L₁.Perm L₂) :
    AlmostEverywhereSatakeEquiv (isobaricSumList L₁) (isobaricSumList L₂) :=
  ⟨∅, satakeEquivOutside_empty_of_perm h⟩

end IsobaricSumAlgebra

/-! ### 3. Isobaric Multiplicativity of Local Rankin–Selberg Factors -/

section LocalRankinFactors

/-- System-level local unramified Rankin–Selberg polynomial denominator at place $v$. -/
noncomputable def systemLocalRankinDenom {Place : Type*} (q : Place → ℝ)
    (π σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) : ℂ :=
  ∏ i : Fin π.deg, ∏ j : Fin σ.deg,
    (1 - π.satake v i * star (σ.satake v j) * (q v : ℂ) ^ (-s))

/-- Unfolding formula for `AutomorphicForm.systemLocalRankinDenom`. -/
lemma systemLocalRankinDenom_def {Place : Type*} (q : Place → ℝ)
    (π σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinDenom q π σ v s =
      ∏ i : Fin π.deg, ∏ j : Fin σ.deg,
        (1 - π.satake v i * star (σ.satake v j) * (q v : ℂ) ^ (-s)) := rfl

/-- System-level local unramified Rankin–Selberg Euler factor at place $v$:
$L_v(s, \pi \times \widetilde{\sigma}) = (\prod_{i, j} (1 - \alpha_\pi(v, i)
\overline{\alpha_\sigma(v, j)} q_v^{-s}))^{-1}$. -/
noncomputable def systemLocalRankinFactor {Place : Type*} (q : Place → ℝ)
    (π σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) : ℂ :=
  (∏ i : Fin π.deg, ∏ j : Fin σ.deg,
    (1 - π.satake v i * star (σ.satake v j) * (q v : ℂ) ^ (-s)))⁻¹

/-- Unfolding formula for `AutomorphicForm.systemLocalRankinFactor`. -/
lemma systemLocalRankinFactor_def {Place : Type*} (q : Place → ℝ)
    (π σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q π σ v s =
      (∏ i : Fin π.deg, ∏ j : Fin σ.deg,
        (1 - π.satake v i * star (σ.satake v j) * (q v : ℂ) ^ (-s)))⁻¹ := rfl

private lemma systemLocalRankinFactor_eq_inv_denom {Place : Type*} (q : Place → ℝ)
    (π σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q π σ v s = (systemLocalRankinDenom q π σ v s)⁻¹ := rfl

/-- Left normalization of `systemLocalRankinFactor` on `zeroGlobalSatakeSpace`. -/
@[simp] theorem systemLocalRankinFactor_zero_left {Place : Type*} (q : Place → ℝ)
    (σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q (zeroGlobalSatakeSpace Place) σ v s = 1 := by
  dsimp [systemLocalRankinFactor, zeroGlobalSatakeSpace]
  rw [Fin.prod_univ_zero, inv_one]

/-- Right normalization of `systemLocalRankinFactor` on `zeroGlobalSatakeSpace`. -/
@[simp] theorem systemLocalRankinFactor_zero_right {Place : Type*} (q : Place → ℝ)
    (π : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q π (zeroGlobalSatakeSpace Place) v s = 1 := by
  dsimp [systemLocalRankinFactor, zeroGlobalSatakeSpace]
  simp only [Fin.prod_univ_zero, Finset.prod_const_one, inv_one]

private lemma multiset_map_ofFn_prod {d : ℕ} (f : Fin d → ℂ) (g : ℂ → ℂ) :
    (((List.ofFn f : Multiset ℂ)).map g).prod = ∏ i : Fin d, g (f i) := by
  rw [Multiset.map_coe, List.map_ofFn, Multiset.prod_coe, List.prod_ofFn]
  rfl

/-- Expression of `systemLocalRankinDenom` via the unordered local Satake multisets at $v$. -/
theorem systemLocalRankinDenom_eq_multisetProd {Place : Type*} (q : Place → ℝ)
    (π σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinDenom q π σ v s =
      (((List.ofFn (π.satake v) : Multiset ℂ)).map (fun α ↦
        (((List.ofFn (σ.satake v) : Multiset ℂ)).map (fun β ↦
          1 - α * star β * (q v : ℂ) ^ (-s))).prod)).prod := by
  rw [systemLocalRankinDenom_def, multiset_map_ofFn_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (multiset_map_ofFn_prod (σ.satake v)
    (fun β ↦ 1 - π.satake v i * star β * (q v : ℂ) ^ (-s))).symm

/-- Pointwise well-definedness of `systemLocalRankinFactor` under local Satake multiset equality. -/
theorem systemLocalRankinFactor_congr_of_ofFn_eq {Place : Type*} (q : Place → ℝ)
    {π₁ π₂ σ₁ σ₂ : GlobalSatakeSpace Place} {v : Place}
    (hπ : (List.ofFn (π₁.satake v) : Multiset ℂ) = (List.ofFn (π₂.satake v) : Multiset ℂ))
    (hσ : (List.ofFn (σ₁.satake v) : Multiset ℂ) = (List.ofFn (σ₂.satake v) : Multiset ℂ))
    (s : ℂ) :
    systemLocalRankinFactor q π₁ σ₁ v s = systemLocalRankinFactor q π₂ σ₂ v s := by
  rw [systemLocalRankinFactor_eq_inv_denom, systemLocalRankinFactor_eq_inv_denom,
    systemLocalRankinDenom_eq_multisetProd, systemLocalRankinDenom_eq_multisetProd, hπ, hσ]

/-- Well-definedness of `systemLocalRankinFactor` outside $S$ under `SatakeEquivOutside S`. -/
theorem systemLocalRankinFactor_congr_of_satakeEquivOutside {Place : Type*} (q : Place → ℝ)
    {S : Finset Place} {π₁ π₂ σ₁ σ₂ : GlobalSatakeSpace Place}
    (hπ : SatakeEquivOutside S π₁ π₂) (hσ : SatakeEquivOutside S σ₁ σ₂)
    {v : Place} (hv : v ∉ S) (s : ℂ) :
    systemLocalRankinFactor q π₁ σ₁ v s = systemLocalRankinFactor q π₂ σ₂ v s :=
  systemLocalRankinFactor_congr_of_ofFn_eq q (hπ v hv) (hσ v hv) s

/-- Hermitian conjugation symmetry of `systemLocalRankinFactor` whenever $q_v \ge 0$. -/
theorem star_systemLocalRankinFactor {Place : Type*} {q : Place → ℝ} {v : Place}
    (hq : 0 ≤ q v) (π σ : GlobalSatakeSpace Place) (s : ℂ) :
    star (systemLocalRankinFactor q π σ v s) = systemLocalRankinFactor q σ π v (star s) := by
  have harg : ((q v : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hq]
    exact Real.pi_ne_zero.symm
  have hcpow : star (((q v : ℝ) : ℂ) ^ (-s)) = ((q v : ℝ) : ℂ) ^ (-star s) := by
    have hconj := Complex.cpow_conj ((q v : ℝ) : ℂ) (-s) harg
    simp only [Complex.conj_ofReal, map_neg, RCLike.star_def] at hconj ⊢
    exact hconj.symm
  rw [systemLocalRankinFactor_def, systemLocalRankinFactor_def, star_inv₀, star_prod]
  congr 1
  have hinner :
      (∏ x : Fin π.deg, star (∏ j : Fin σ.deg,
        (1 - π.satake v x * star (σ.satake v j) * (q v : ℂ) ^ (-s)))) =
      ∏ x : Fin π.deg, ∏ j : Fin σ.deg,
        (1 - σ.satake v j * star (π.satake v x) * (q v : ℂ) ^ (-star s)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [star_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [star_sub, star_one, star_mul, star_mul, star_star, hcpow]
    ring
  rw [hinner, Finset.prod_comm]

/-- Conjugate symmetry of `systemLocalRankinFactor` at real arguments $s = x \in \mathbb{R}$. -/
theorem systemLocalRankinFactor_real_symm {Place : Type*} {q : Place → ℝ} {v : Place}
    (hq : 0 ≤ q v) (π σ : GlobalSatakeSpace Place) (x : ℝ) :
    systemLocalRankinFactor q σ π v (x : ℂ) = star (systemLocalRankinFactor q π σ v (x : ℂ)) := by
  rw [star_systemLocalRankinFactor hq π σ (x : ℂ)]
  simp [RCLike.star_def]

/-- Norm symmetry of `systemLocalRankinFactor` along the real axis when $q_v \ge 0$. -/
theorem norm_systemLocalRankinFactor_real_comm {Place : Type*} {q : Place → ℝ} {v : Place}
    (hq : 0 ≤ q v) (π σ : GlobalSatakeSpace Place) (x : ℝ) :
    ‖systemLocalRankinFactor q π σ v (x : ℂ)‖ = ‖systemLocalRankinFactor q σ π v (x : ℂ)‖ := by
  rw [systemLocalRankinFactor_real_symm hq π σ x, norm_star]

/-- Left pairwise isobaric multiplicativity of `systemLocalRankinFactor`. -/
theorem systemLocalRankinFactor_isobaricSumPair_left {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (π₁ π₂ σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q (isobaricSumPair π₁ π₂) σ v s =
      systemLocalRankinFactor q π₁ σ v s * systemLocalRankinFactor q π₂ σ v s := by
  dsimp only [systemLocalRankinFactor, isobaricSumPair]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_inv]

/-- Right pairwise isobaric multiplicativity of `systemLocalRankinFactor`. -/
theorem systemLocalRankinFactor_isobaricSumPair_right {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (π σ₁ σ₂ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q π (isobaricSumPair σ₁ σ₂) v s =
      systemLocalRankinFactor q π σ₁ v s * systemLocalRankinFactor q π σ₂ v s := by
  dsimp only [systemLocalRankinFactor, isobaricSumPair]
  have hsplit :
      (∏ i : Fin π.deg, ∏ j : Fin (σ₁.deg + σ₂.deg),
        (1 - π.satake v i * star (Fin.append (σ₁.satake v) (σ₂.satake v) j) *
          (q v : ℂ) ^ (-s))) =
      (∏ i : Fin π.deg, ∏ j : Fin σ₁.deg,
        (1 - π.satake v i * star (σ₁.satake v j) * (q v : ℂ) ^ (-s))) *
      (∏ i : Fin π.deg, ∏ j : Fin σ₂.deg,
        (1 - π.satake v i * star (σ₂.satake v j) * (q v : ℂ) ^ (-s))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  rw [hsplit, mul_inv]

/-- Left listwise isobaric multiplicativity of `systemLocalRankinFactor`. -/
theorem systemLocalRankinFactor_isobaricSumList_left {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (L₁ : List (GlobalSatakeSpace Place))
    (σ : GlobalSatakeSpace Place) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q (isobaricSumList L₁) σ v s =
      (L₁.map (fun π ↦ systemLocalRankinFactor q π σ v s)).prod := by
  induction L₁ with
  | nil => simp
  | cons π tail ih =>
    rw [isobaricSumList_cons, systemLocalRankinFactor_isobaricSumPair_left, ih,
      List.map_cons, List.prod_cons]

/-- Right listwise isobaric multiplicativity of `systemLocalRankinFactor`. -/
theorem systemLocalRankinFactor_isobaricSumList_right {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (π : GlobalSatakeSpace Place)
    (L₂ : List (GlobalSatakeSpace Place)) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q π (isobaricSumList L₂) v s =
      (L₂.map (fun σ ↦ systemLocalRankinFactor q π σ v s)).prod := by
  induction L₂ with
  | nil => simp
  | cons σ tail ih =>
    rw [isobaricSumList_cons, systemLocalRankinFactor_isobaricSumPair_right, ih,
      List.map_cons, List.prod_cons]

/-- Full bilinear isobaric multiplicativity of `systemLocalRankinFactor` across $\boxplus L_1$ and
$\boxplus L_2$. -/
theorem systemLocalRankinFactor_isobaricSumList {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (L₁ L₂ : List (GlobalSatakeSpace Place)) (v : Place) (s : ℂ) :
    systemLocalRankinFactor q (isobaricSumList L₁) (isobaricSumList L₂) v s =
      (L₁.map (fun π ↦ (L₂.map (fun σ ↦ systemLocalRankinFactor q π σ v s)).prod)).prod := by
  rw [systemLocalRankinFactor_isobaricSumList_left]
  congr 1
  exact List.map_congr_left fun π _ ↦ systemLocalRankinFactor_isobaricSumList_right q π L₂ v s

end LocalRankinFactors

/-! ### 4. Finite-$S$-Excision Invariance of Real-Analytic Pole Order at $s = 1$ -/

section FiniteExcisionPoleInvariance

/-- Global strict Jacquet–Shalika bound outside $S$: for every $v \notin S$, $q_v > 1$ and
$\|\alpha_\pi(v, i)\| < \sqrt{q_v}$ for all $i$. -/
def IsJacquetShalikaBoundedOutside {Place : Type*} (q : Place → ℝ) (S : Finset Place)
    (π : GlobalSatakeSpace Place) : Prop :=
  ∀ v ∉ S, 1 < q v ∧ ∀ i : Fin π.deg, ‖π.satake v i‖ < Real.sqrt (q v)

/-- Definitional equation for `AutomorphicForm.IsJacquetShalikaBoundedOutside`. -/
lemma isJacquetShalikaBoundedOutside_def {Place : Type*} (q : Place → ℝ) (S : Finset Place)
    (π : GlobalSatakeSpace Place) :
    IsJacquetShalikaBoundedOutside q S π =
      (∀ v ∉ S, 1 < q v ∧ ∀ i : Fin π.deg, ‖π.satake v i‖ < Real.sqrt (q v)) := rfl

/-- Pointwise characterization of `AutomorphicForm.IsJacquetShalikaBoundedOutside`. -/
lemma isJacquetShalikaBoundedOutside_iff {Place : Type*} (q : Place → ℝ) (S : Finset Place)
    (π : GlobalSatakeSpace Place) :
    IsJacquetShalikaBoundedOutside q S π ↔
      ∀ v ∉ S, 1 < q v ∧ ∀ i : Fin π.deg, ‖π.satake v i‖ < Real.sqrt (q v) := Iff.rfl

/-- Finite transition Rankin–Selberg Euler product over $S_2 \setminus S_1$. -/
noncomputable def transitionRankinProduct {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (π σ : GlobalSatakeSpace Place) (S₁ S₂ : Finset Place) (s : ℂ) : ℂ :=
  ∏ v ∈ S₂ \ S₁, systemLocalRankinFactor q π σ v s

/-- Unfolding formula for `AutomorphicForm.transitionRankinProduct`. -/
lemma transitionRankinProduct_def {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (π σ : GlobalSatakeSpace Place) (S₁ S₂ : Finset Place) (s : ℂ) :
    transitionRankinProduct q π σ S₁ S₂ s =
      ∏ v ∈ S₂ \ S₁, systemLocalRankinFactor q π σ v s := rfl

/-- Trivial transition normalization when $S_1 = S_2$. -/
@[simp] theorem transitionRankinProduct_self {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (π σ : GlobalSatakeSpace Place) (S : Finset Place) (s : ℂ) :
    transitionRankinProduct q π σ S S s = 1 := by simp [transitionRankinProduct]

/-- Whenever $S_2 \subseteq S_1$, the transition product `transitionRankinProduct` equals $1$. -/
theorem transitionRankinProduct_of_subset {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (π σ : GlobalSatakeSpace Place)
    {S₁ S₂ : Finset Place} (hS : S₂ ⊆ S₁) (s : ℂ) :
    transitionRankinProduct q π σ S₁ S₂ s = 1 := by
  rw [transitionRankinProduct_def, Finset.sdiff_eq_empty_iff_subset.mpr hS, Finset.prod_empty]

/-- Real-analytic logarithmic pole order $m \in \mathbb{R}$ of $L : \mathbb{C} \to \mathbb{C}$ as
$x \to 1^+$: $\lim_{x \to 1^+} \frac{\log \|L(x)\|}{-\log(x - 1)} = m$. -/
def HasLogPoleOrderAtOne (L : ℂ → ℂ) (m : ℝ) : Prop :=
  Filter.Tendsto (fun x : ℝ ↦ Real.log ‖L (x : ℂ)‖ / (-Real.log (x - 1)))
    (nhdsWithin 1 (Set.Ioi 1)) (nhds m)

/-- Definitional equation for `AutomorphicForm.HasLogPoleOrderAtOne`. -/
lemma hasLogPoleOrderAtOne_def (L : ℂ → ℂ) (m : ℝ) :
    HasLogPoleOrderAtOne L m =
      Filter.Tendsto (fun x : ℝ ↦ Real.log ‖L (x : ℂ)‖ / (-Real.log (x - 1)))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds m) := rfl

/-- Monotonicity of `IsJacquetShalikaBoundedOutside` under $S_1 \subseteq S_2$. -/
theorem IsJacquetShalikaBoundedOutside.mono {Place : Type*} {q : Place → ℝ}
    {S₁ S₂ : Finset Place} (hS : S₁ ⊆ S₂) {π : GlobalSatakeSpace Place}
    (h : IsJacquetShalikaBoundedOutside q S₁ π) :
    IsJacquetShalikaBoundedOutside q S₂ π := fun v hv ↦ h v (fun hv₁ ↦ hv (hS hv₁))

/-- Invariance of `IsJacquetShalikaBoundedOutside` under `SatakeEquivOutside S`. -/
theorem IsJacquetShalikaBoundedOutside.of_satakeEquivOutside {Place : Type*} {q : Place → ℝ}
    {S : Finset Place} {π₁ π₂ : GlobalSatakeSpace Place}
    (heq : SatakeEquivOutside S π₁ π₂) (h₁ : IsJacquetShalikaBoundedOutside q S π₁) :
    IsJacquetShalikaBoundedOutside q S π₂ := by
  intro v hv
  obtain ⟨hqv, hbound⟩ := h₁ v hv
  refine ⟨hqv, fun i ↦ ?_⟩
  have hmem : π₂.satake v i ∈ (List.ofFn (π₂.satake v) : Multiset ℂ) := by
    rw [Multiset.mem_coe, List.mem_ofFn]
    exact ⟨i, rfl⟩
  rw [← heq v hv, Multiset.mem_coe, List.mem_ofFn] at hmem
  obtain ⟨j, hj⟩ := hmem
  exact hj ▸ hbound j

/-- Closure of `IsJacquetShalikaBoundedOutside` under `isobaricSumPair`. -/
theorem IsJacquetShalikaBoundedOutside.isobaricSumPair {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S : Finset Place} {π₁ π₂ : GlobalSatakeSpace Place}
    (h₁ : IsJacquetShalikaBoundedOutside q S π₁) (h₂ : IsJacquetShalikaBoundedOutside q S π₂) :
    IsJacquetShalikaBoundedOutside q S (AutomorphicForm.isobaricSumPair π₁ π₂) := by
  intro v hv
  obtain ⟨hqv, hb₁⟩ := h₁ v hv
  obtain ⟨_, hb₂⟩ := h₂ v hv
  refine ⟨hqv, fun k ↦ Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k⟩
  · simpa only [satake_isobaricSumPair, Fin.append_left] using hb₁ i
  · simpa only [satake_isobaricSumPair, Fin.append_right] using hb₂ j

/-- Exact splitting equivalence for `IsJacquetShalikaBoundedOutside` on `isobaricSumPair`. -/
@[simp] theorem isJacquetShalikaBoundedOutside_isobaricSumPair_iff {Place : Type*}
    [DecidableEq Place] (q : Place → ℝ) (S : Finset Place) (π₁ π₂ : GlobalSatakeSpace Place) :
    IsJacquetShalikaBoundedOutside q S (isobaricSumPair π₁ π₂) ↔
      IsJacquetShalikaBoundedOutside q S π₁ ∧ IsJacquetShalikaBoundedOutside q S π₂ := by
  refine ⟨fun h ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁.isobaricSumPair h₂⟩
  · exact ⟨(h v hv).1, fun i ↦ by
      simpa only [satake_isobaricSumPair, Fin.append_left] using (h v hv).2 (Fin.castAdd π₂.deg i)⟩
  · exact ⟨(h v hv).1, fun j ↦ by
      simpa only [satake_isobaricSumPair, Fin.append_right] using (h v hv).2 (Fin.natAdd π₁.deg j)⟩

/-- Closure of `IsJacquetShalikaBoundedOutside` under `isobaricSumList` when $q_v > 1$ outside
$S$. -/
theorem IsJacquetShalikaBoundedOutside.isobaricSumList {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S : Finset Place} (hq : ∀ v ∉ S, 1 < q v)
    {L : List (GlobalSatakeSpace Place)}
    (hL : ∀ π ∈ L, IsJacquetShalikaBoundedOutside q S π) :
    IsJacquetShalikaBoundedOutside q S (AutomorphicForm.isobaricSumList L) := by
  induction L with
  | nil => exact fun v hv ↦ ⟨hq v hv, fun i ↦ i.elim0⟩
  | cons π tail ih =>
    rw [isobaricSumList_cons]
    exact (hL π List.mem_cons_self).isobaricSumPair
      (ih fun σ hσ ↦ hL σ (List.mem_cons_of_mem π hσ))

/-- Closure of `IsJacquetShalikaBoundedOutside` under `isobaricSumList` for non-empty $L \ne []$. -/
theorem IsJacquetShalikaBoundedOutside.isobaricSumList_of_ne_nil {Place : Type*}
    [DecidableEq Place] {q : Place → ℝ} {S : Finset Place}
    {L : List (GlobalSatakeSpace Place)} (hL_ne : L ≠ [])
    (hL : ∀ π ∈ L, IsJacquetShalikaBoundedOutside q S π) :
    IsJacquetShalikaBoundedOutside q S (AutomorphicForm.isobaricSumList L) := by
  cases L with
  | nil => exact absurd rfl hL_ne
  | cons π _ =>
    exact IsJacquetShalikaBoundedOutside.isobaricSumList
      (fun v hv ↦ ((hL π List.mem_cons_self) v hv).1) hL

/-- Exact characterization of `IsJacquetShalikaBoundedOutside` on `isobaricSumList`. -/
theorem isJacquetShalikaBoundedOutside_isobaricSumList_iff {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S : Finset Place} (hq : ∀ v ∉ S, 1 < q v)
    (L : List (GlobalSatakeSpace Place)) :
    IsJacquetShalikaBoundedOutside q S (isobaricSumList L) ↔
      ∀ π ∈ L, IsJacquetShalikaBoundedOutside q S π := by
  refine ⟨fun h ↦ ?_, IsJacquetShalikaBoundedOutside.isobaricSumList hq⟩
  induction L with
  | nil =>
    intro _ hmem
    cases hmem
  | cons π tail ih =>
    rw [isobaricSumList_cons, isJacquetShalikaBoundedOutside_isobaricSumPair_iff] at h
    intro σ hσ
    rcases List.mem_cons.mp hσ with rfl | htail
    · exact h.1
    · exact ih h.2 σ htail

/-- Multiplicative cocycle law for nested finite transitions $S_1 \subseteq S_2 \subseteq S_3$. -/
theorem transitionRankinProduct_mul_transitionRankinProduct {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (π σ : GlobalSatakeSpace Place)
    {S₁ S₂ S₃ : Finset Place} (h₁₂ : S₁ ⊆ S₂) (h₂₃ : S₂ ⊆ S₃) (s : ℂ) :
    transitionRankinProduct q π σ S₁ S₂ s * transitionRankinProduct q π σ S₂ S₃ s =
      transitionRankinProduct q π σ S₁ S₃ s := by
  rw [transitionRankinProduct_def, transitionRankinProduct_def, transitionRankinProduct_def]
  have hdisj : Disjoint (S₂ \ S₁) (S₃ \ S₂) := Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    (Finset.mem_sdiff.mp hv₂).2 (Finset.mem_sdiff.mp hv₁).1
  have hunion : (S₂ \ S₁) ∪ (S₃ \ S₂) = S₃ \ S₁ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rintro (⟨hv₂, hv₁⟩ | ⟨hv₃, hv₂⟩)
      · exact ⟨h₂₃ hv₂, hv₁⟩
      · exact ⟨hv₃, fun hv₁ ↦ hv₂ (h₁₂ hv₁)⟩
    · rintro ⟨hv₃, hv₁⟩
      exact if hv₂ : v ∈ S₂ then Or.inl ⟨hv₂, hv₁⟩ else Or.inr ⟨hv₃, hv₂⟩
  rw [← Finset.prod_union hdisj, hunion]

/-- Well-definedness of `transitionRankinProduct` under `SatakeEquivOutside S₁`. -/
theorem transitionRankinProduct_congr_of_satakeEquivOutside {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) {S₁ : Finset Place} (S₂ : Finset Place)
    {π₁ π₂ σ₁ σ₂ : GlobalSatakeSpace Place}
    (hπ : SatakeEquivOutside S₁ π₁ π₂) (hσ : SatakeEquivOutside S₁ σ₁ σ₂) (s : ℂ) :
    transitionRankinProduct q π₁ σ₁ S₁ S₂ s = transitionRankinProduct q π₂ σ₂ S₁ S₂ s :=
  Finset.prod_congr rfl fun _ hv ↦
    systemLocalRankinFactor_congr_of_satakeEquivOutside q hπ hσ (Finset.mem_sdiff.mp hv).2 s

/-- Bilinear isobaric multiplicativity of `transitionRankinProduct` across $\boxplus L_1$ and
$\boxplus L_2$. -/
theorem transitionRankinProduct_isobaricSumList {Place : Type*} [DecidableEq Place]
    (q : Place → ℝ) (L₁ L₂ : List (GlobalSatakeSpace Place))
    (S₁ S₂ : Finset Place) (s : ℂ) :
    transitionRankinProduct q (isobaricSumList L₁) (isobaricSumList L₂) S₁ S₂ s =
      (L₁.map (fun π ↦ (L₂.map (fun σ ↦ transitionRankinProduct q π σ S₁ S₂ s)).prod)).prod := by
  have hleft : ∀ (L : List (GlobalSatakeSpace Place)) (σ : GlobalSatakeSpace Place),
      transitionRankinProduct q (isobaricSumList L) σ S₁ S₂ s =
        (L.map (fun π ↦ transitionRankinProduct q π σ S₁ S₂ s)).prod := by
    intro L σ
    induction L with
    | nil => simp [transitionRankinProduct]
    | cons π tail ih =>
      rw [isobaricSumList_cons, List.map_cons, List.prod_cons, ← ih]
      simp only [transitionRankinProduct_def, systemLocalRankinFactor_isobaricSumPair_left,
        Finset.prod_mul_distrib]
  have hright : ∀ (π : GlobalSatakeSpace Place) (L : List (GlobalSatakeSpace Place)),
      transitionRankinProduct q π (isobaricSumList L) S₁ S₂ s =
        (L.map (fun σ ↦ transitionRankinProduct q π σ S₁ S₂ s)).prod := by
    intro π L
    induction L with
    | nil => simp [transitionRankinProduct]
    | cons σ tail ih =>
      rw [isobaricSumList_cons, List.map_cons, List.prod_cons, ← ih]
      simp only [transitionRankinProduct_def, systemLocalRankinFactor_isobaricSumPair_right,
        Finset.prod_mul_distrib]
  rw [hleft]
  congr 1
  exact List.map_congr_left fun π _ ↦ hright π L₂

private lemma differentiableAt_finset_prod_complex {ι : Type*} (T : Finset ι) (f : ι → ℂ → ℂ)
    {z : ℂ} (hf : ∀ i ∈ T, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w : ℂ ↦ ∏ i ∈ T, f i w) z := by
  induction T using Finset.cons_induction with
  | empty => simpa only [Finset.prod_empty] using differentiableAt_const (1 : ℂ)
  | cons a t _ ih =>
    have hmul : DifferentiableAt ℂ (fun w ↦ f a w * ∏ i ∈ t, f i w) z :=
      (hf a (Finset.mem_cons_self a t)).fun_mul (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    simpa only [Finset.prod_cons] using hmul

private lemma norm_local_eigenvalue_lt_one_of_re_ge_one {q₀ : ℝ} (hq : 1 < q₀)
    {α β s : ℂ} (hα : ‖α‖ < Real.sqrt q₀) (hβ : ‖β‖ < Real.sqrt q₀) (hs : 1 ≤ s.re) :
    ‖α * star β * (q₀ : ℂ) ^ (-s)‖ < 1 := by
  have hq0 : 0 < q₀ := zero_lt_one.trans hq
  have hmul_sqrt : ‖α‖ * ‖star β‖ < q₀ := by
    rw [norm_star]
    calc
      ‖α‖ * ‖β‖ ≤ ‖α‖ * Real.sqrt q₀ := mul_le_mul_of_nonneg_left hβ.le (norm_nonneg α)
      _ < Real.sqrt q₀ * Real.sqrt q₀ := mul_lt_mul_of_pos_right hα (Real.sqrt_pos.mpr hq0)
      _ = q₀ := Real.mul_self_sqrt hq0.le
  have hcpow : ‖(q₀ : ℂ) ^ (-s)‖ ≤ q₀⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, ← Real.rpow_neg_one q₀]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)
  rw [norm_mul, norm_mul]
  calc
    ‖α‖ * ‖star β‖ * ‖(q₀ : ℂ) ^ (-s)‖ ≤ ‖α‖ * ‖star β‖ * q₀⁻¹ :=
      mul_le_mul_of_nonneg_left hcpow (mul_nonneg (norm_nonneg α) (norm_nonneg (star β)))
    _ < q₀ * q₀⁻¹ := mul_lt_mul_of_pos_right hmul_sqrt (inv_pos.mpr hq0)
    _ = 1 := mul_inv_cancel₀ hq0.ne'

private lemma systemLocalRankinDenom_ne_zero_of_re_ge_one {Place : Type*} {q : Place → ℝ}
    {S : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S π) (hσ : IsJacquetShalikaBoundedOutside q S σ)
    {v : Place} (hv : v ∉ S) {s : ℂ} (hs : 1 ≤ s.re) :
    systemLocalRankinDenom q π σ v s ≠ 0 := by
  obtain ⟨hqv, hbπ⟩ := hπ v hv
  obtain ⟨_, hbσ⟩ := hσ v hv
  rw [systemLocalRankinDenom_def]
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  have hlt := norm_local_eigenvalue_lt_one_of_re_ge_one hqv (hbπ i) (hbσ j) hs
  intro hsub
  have heq1 : π.satake v i * star (σ.satake v j) * (q v : ℂ) ^ (-s) = 1 :=
    (sub_eq_zero.mp hsub).symm
  rw [heq1, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Under `IsJacquetShalikaBoundedOutside q S`, `systemLocalRankinFactor q π σ v` is complex
differentiable across $\mathrm{Re}(s) \ge 1$ for $v \notin S$. -/
theorem differentiableAt_systemLocalRankinFactor_of_re_ge_one {Place : Type*} {q : Place → ℝ}
    {S : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S π) (hσ : IsJacquetShalikaBoundedOutside q S σ)
    {v : Place} (hv : v ∉ S) {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (systemLocalRankinFactor q π σ v) s := by
  have hq_ne : (q v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (hπ v hv).1).ne'
  have hdenom_diff : DifferentiableAt ℂ (systemLocalRankinDenom q π σ v) s := by
    unfold systemLocalRankinDenom
    refine differentiableAt_finset_prod_complex Finset.univ _ fun i _ ↦ ?_
    refine differentiableAt_finset_prod_complex Finset.univ _ fun j _ ↦ ?_
    have hcpow : DifferentiableAt ℂ (fun w : ℂ ↦ (q v : ℂ) ^ (-w)) s :=
      differentiableAt_id.fun_neg.const_cpow (Or.inl hq_ne)
    exact (differentiableAt_const (1 : ℂ)).fun_sub
      ((differentiableAt_const (π.satake v i * star (σ.satake v j))).fun_mul hcpow)
  exact hdenom_diff.fun_inv (systemLocalRankinDenom_ne_zero_of_re_ge_one hπ hσ hv hs)

/-- Under `IsJacquetShalikaBoundedOutside q S`, `systemLocalRankinFactor q π σ v s ≠ 0` on
$\mathrm{Re}(s) \ge 1$ for $v \notin S$. -/
theorem systemLocalRankinFactor_ne_zero_of_re_ge_one {Place : Type*} {q : Place → ℝ}
    {S : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S π) (hσ : IsJacquetShalikaBoundedOutside q S σ)
    {v : Place} (hv : v ∉ S) {s : ℂ} (hs : 1 ≤ s.re) :
    systemLocalRankinFactor q π σ v s ≠ 0 :=
  inv_ne_zero (systemLocalRankinDenom_ne_zero_of_re_ge_one hπ hσ hv hs)

/-- Under `IsJacquetShalikaBoundedOutside q S₁`, `transitionRankinProduct q π σ S₁ S₂` is complex
differentiable across $\mathrm{Re}(s) \ge 1$. -/
theorem differentiableAt_transitionRankinProduct_of_re_ge_one {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ : Finset Place} (S₂ : Finset Place)
    {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ : IsJacquetShalikaBoundedOutside q S₁ σ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    DifferentiableAt ℂ (transitionRankinProduct q π σ S₁ S₂) s := by
  unfold transitionRankinProduct
  exact differentiableAt_finset_prod_complex (S₂ \ S₁) _ fun _ hv ↦
    differentiableAt_systemLocalRankinFactor_of_re_ge_one hπ hσ (Finset.mem_sdiff.mp hv).2 hs

/-- Under `IsJacquetShalikaBoundedOutside q S₁`, `transitionRankinProduct q π σ S₁ S₂ s ≠ 0` across
$\mathrm{Re}(s) \ge 1$. -/
theorem transitionRankinProduct_ne_zero_of_re_ge_one {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ : Finset Place} (S₂ : Finset Place)
    {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ : IsJacquetShalikaBoundedOutside q S₁ σ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    transitionRankinProduct q π σ S₁ S₂ s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hv ↦
    systemLocalRankinFactor_ne_zero_of_re_ge_one hπ hσ (Finset.mem_sdiff.mp hv).2 hs

/-- Under `IsJacquetShalikaBoundedOutside q S₁`, `transitionRankinProduct q π σ S₁ S₂` is
continuous and non-vanishing at $s = 1$. -/
theorem transitionRankinProduct_continuousAt_and_ne_zero_one {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ S₂ : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ : IsJacquetShalikaBoundedOutside q S₁ σ) :
    ContinuousAt (transitionRankinProduct q π σ S₁ S₂) 1 ∧
      transitionRankinProduct q π σ S₁ S₂ 1 ≠ 0 := by
  have hs1 : (1 : ℝ) ≤ (1 : ℂ).re := by simp
  exact ⟨(differentiableAt_transitionRankinProduct_of_re_ge_one S₂ hπ hσ hs1).continuousAt,
    transitionRankinProduct_ne_zero_of_re_ge_one S₂ hπ hσ hs1⟩

private lemma tendsto_neg_log_sub_one_nhdsGT_one :
    Filter.Tendsto (fun x : ℝ ↦ -Real.log (x - 1))
      (nhdsWithin 1 (Set.Ioi 1)) Filter.atTop := by
  have hsub_cont : ContinuousAt (fun x : ℝ ↦ x - 1) 1 := continuousAt_id.fun_sub continuousAt_const
  have hsub_nhds : Filter.Tendsto (fun x : ℝ ↦ x - 1) (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    simpa only [sub_self] using hsub_cont.mono_left nhdsWithin_le_nhds
  have hsub : Filter.Tendsto (fun x : ℝ ↦ x - 1)
      (nhdsWithin 1 (Set.Ioi 1)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_nhds
      (eventually_nhdsWithin_of_forall fun (y : ℝ) (hy : 1 < y) ↦ sub_pos.mpr hy)
  exact Filter.tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)

private lemma neBot_nhdsGT_one : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hU : (∅ : Set ℝ) ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) := by simp [hbot]
  obtain ⟨t, ht_open, h1_mem, ht_sub⟩ := mem_nhdsWithin.mp hU
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp ht_open 1 h1_mem
  have hmem : 1 + ε / 2 ∈ t ∩ Set.Ioi 1 := by
    refine ⟨hball ?_, Set.mem_Ioi.mpr (by linarith)⟩
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]
    exact half_lt_self hε_pos
  exact ht_sub hmem

/-- Uniqueness of the real-analytic logarithmic pole order at $s = 1$. -/
theorem HasLogPoleOrderAtOne.unique {L : ℂ → ℂ} {m₁ m₂ : ℝ}
    (h₁ : HasLogPoleOrderAtOne L m₁) (h₂ : HasLogPoleOrderAtOne L m₂) : m₁ = m₂ := by
  have _ : (nhdsWithin (1 : ℝ) (Set.Ioi 1)).NeBot := neBot_nhdsGT_one
  exact tendsto_nhds_unique h₁ h₂

/-- `HasLogPoleOrderAtOne` depends only on the right-hand real germ of $L(x)$ as $x \to 1^+$. -/
theorem HasLogPoleOrderAtOne.congr_eventually {L₁ L₂ : ℂ → ℂ} {m : ℝ}
    (h₁ : HasLogPoleOrderAtOne L₁ m)
    (heq : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L₁ (x : ℂ) = L₂ (x : ℂ)) :
    HasLogPoleOrderAtOne L₂ m := by
  refine h₁.congr' ?_
  filter_upwards [heq] with x hx
  rw [hx]

/-- Any $L : \mathbb{C} \to \mathbb{C}$ continuous at $s = 1$ with $L(1) \ne 0$ has logarithmic
pole order $0$ at $s = 1$. -/
theorem hasLogPoleOrderAtOne_zero_of_continuousAt_ne_zero {L : ℂ → ℂ}
    (hcont : ContinuousAt L 1) (hne : L 1 ≠ 0) : HasLogPoleOrderAtOne L 0 := by
  have hreal_cont : ContinuousAt (fun x : ℝ ↦ L (x : ℂ)) 1 :=
    (Complex.ofReal_one.symm ▸ hcont).comp Complex.continuous_ofReal.continuousAt
  have hnorm_ne : ‖L ((1 : ℝ) : ℂ)‖ ≠ 0 := by
    simpa only [Complex.ofReal_one, ne_eq, norm_eq_zero] using hne
  have hlog_cont : ContinuousAt (fun x : ℝ ↦ Real.log ‖L (x : ℂ)‖) 1 :=
    ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ ‖L (x : ℂ)‖)
      (Real.continuousAt_log hnorm_ne) hreal_cont.norm
  exact (hlog_cont.mono_left nhdsWithin_le_nhds).div_atTop tendsto_neg_log_sub_one_nhdsGT_one

/-- Pointwise inversion negates the logarithmic pole order at $s = 1$. -/
theorem HasLogPoleOrderAtOne.inv {L : ℂ → ℂ} {m : ℝ} (h : HasLogPoleOrderAtOne L m) :
    HasLogPoleOrderAtOne (fun s ↦ (L s)⁻¹) (-m) := by
  refine h.neg.congr' ?_
  filter_upwards with x
  rw [norm_inv, Real.log_inv, neg_div]

/-- Additivity of logarithmic pole orders at $s = 1$ under pointwise multiplication. -/
theorem HasLogPoleOrderAtOne.mul {L₁ L₂ : ℂ → ℂ} {m₁ m₂ : ℝ}
    (h₁ : HasLogPoleOrderAtOne L₁ m₁) (h₂ : HasLogPoleOrderAtOne L₂ m₂)
    (hne₁ : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L₁ (x : ℂ) ≠ 0)
    (hne₂ : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L₂ (x : ℂ) ≠ 0) :
    HasLogPoleOrderAtOne (fun s ↦ L₁ s * L₂ s) (m₁ + m₂) := by
  refine (h₁.add h₂).congr' ?_
  filter_upwards [hne₁, hne₂] with x hx₁ hx₂
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx₁) (norm_ne_zero_iff.mpr hx₂), add_div]

/-- Multiplying by any factor $P$ continuous and nonzero at $s = 1$ preserves the logarithmic pole
order $m$ for every $m \in \mathbb{R}$. -/
theorem hasLogPoleOrderAtOne_iff_of_eventually_mul {P L₁ L₂ : ℂ → ℂ}
    (hP_cont : ContinuousAt P 1) (hP_ne : P 1 ≠ 0)
    (hEq : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L₁ (x : ℂ) = P (x : ℂ) * L₂ (x : ℂ))
    (hL₂_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L₂ (x : ℂ) ≠ 0) (m : ℝ) :
    HasLogPoleOrderAtOne L₁ m ↔ HasLogPoleOrderAtOne L₂ m := by
  have hP_zero := hasLogPoleOrderAtOne_zero_of_continuousAt_ne_zero hP_cont hP_ne
  have hP_real_cont : ContinuousAt (fun x : ℝ ↦ P (x : ℂ)) 1 :=
    (Complex.ofReal_one.symm ▸ hP_cont).comp Complex.continuous_ofReal.continuousAt
  have hP_ev_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), P (x : ℂ) ≠ 0 := by
    have h1 : P ((1 : ℝ) : ℂ) ≠ 0 := by simpa only [Complex.ofReal_one] using hP_ne
    exact (hP_real_cont.eventually_ne h1).filter_mono nhdsWithin_le_nhds
  refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
  · have hP_inv_zero : HasLogPoleOrderAtOne (fun s ↦ (P s)⁻¹) 0 := by
      simpa only [neg_zero] using hP_zero.inv
    have hL₁_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L₁ (x : ℂ) ≠ 0 := by
      filter_upwards [hEq, hP_ev_ne, hL₂_ne] with x hx hp hl₂
      rw [hx]
      exact mul_ne_zero hp hl₂
    have hprod : HasLogPoleOrderAtOne (fun s ↦ (P s)⁻¹ * L₁ s) m := by
      simpa only [zero_add] using hP_inv_zero.mul h₁ (hP_ev_ne.mono fun _ ↦ inv_ne_zero) hL₁_ne
    refine hprod.congr_eventually ?_
    filter_upwards [hEq, hP_ev_ne] with x hx hp
    rw [hx, inv_mul_cancel_left₀ hp]
  · have hprod : HasLogPoleOrderAtOne (fun s ↦ P s * L₂ s) m := by
      simpa only [zero_add] using hP_zero.mul h₂ hP_ev_ne hL₂_ne
    exact hprod.congr_eventually (hEq.mono fun _ hx ↦ hx.symm)

/-- Headline Finite-$S$-Excision Pole-Order Invariance Theorem: under
`IsJacquetShalikaBoundedOutside q S₁`, transitioning by `transitionRankinProduct q π σ S₁ S₂`
preserves `HasLogPoleOrderAtOne` for every $m \in \mathbb{R}$. -/
theorem hasLogPoleOrderAtOne_iff_of_transition {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ S₂ : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ : IsJacquetShalikaBoundedOutside q S₁ σ)
    {L_S1 L_S2 : ℂ → ℂ}
    (hEq : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
      L_S1 (x : ℂ) = transitionRankinProduct q π σ S₁ S₂ (x : ℂ) * L_S2 (x : ℂ))
    (hL₂_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L_S2 (x : ℂ) ≠ 0) (m : ℝ) :
    HasLogPoleOrderAtOne L_S1 m ↔ HasLogPoleOrderAtOne L_S2 m := by
  obtain ⟨hcont, hne⟩ := transitionRankinProduct_continuousAt_and_ne_zero_one (S₂ := S₂) hπ hσ
  exact hasLogPoleOrderAtOne_iff_of_eventually_mul hcont hne hEq hL₂_ne m

/-- Two-sided finite-set comparison via $S_1 \cup S_2$ for arbitrary finite sets $S_1, S_2$. -/
theorem hasLogPoleOrderAtOne_iff_of_union_transition {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {S₁ S₂ : Finset Place} {π σ : GlobalSatakeSpace Place}
    (hπ₁ : IsJacquetShalikaBoundedOutside q S₁ π) (hσ₁ : IsJacquetShalikaBoundedOutside q S₁ σ)
    (hπ₂ : IsJacquetShalikaBoundedOutside q S₂ π) (hσ₂ : IsJacquetShalikaBoundedOutside q S₂ σ)
    {L_S1 L_S2 L_U : ℂ → ℂ}
    (hEq₁ : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
      L_S1 (x : ℂ) = transitionRankinProduct q π σ S₁ (S₁ ∪ S₂) (x : ℂ) * L_U (x : ℂ))
    (hEq₂ : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
      L_S2 (x : ℂ) = transitionRankinProduct q π σ S₂ (S₁ ∪ S₂) (x : ℂ) * L_U (x : ℂ))
    (hLU_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L_U (x : ℂ) ≠ 0) (m : ℝ) :
    HasLogPoleOrderAtOne L_S1 m ↔ HasLogPoleOrderAtOne L_S2 m :=
  (hasLogPoleOrderAtOne_iff_of_transition hπ₁ hσ₁ hEq₁ hLU_ne m).trans
    (hasLogPoleOrderAtOne_iff_of_transition hπ₂ hσ₂ hEq₂ hLU_ne m).symm

end FiniteExcisionPoleInvariance

/-! ### 5. Concrete Rational-Prime Witnesses and Boundary Sharpness Counterexample -/

section WitnessesAndSharpness

/-- Canonical prime residue cardinality $q(p) = (p : \mathbb{R})$ on `Nat.Primes`. -/
def primeResidueNorm (p : Nat.Primes) : ℝ := (p.1 : ℝ)

/-- Unfolding formula for `AutomorphicForm.primeResidueNorm`. -/
lemma primeResidueNorm_def (p : Nat.Primes) : primeResidueNorm p = (p.1 : ℝ) := rfl

/-- Every rational prime has residue cardinality $q(p) > 1$. -/
theorem one_lt_primeResidueNorm (p : Nat.Primes) : 1 < primeResidueNorm p :=
  Nat.one_lt_cast.mpr p.2.one_lt

private lemma one_lt_sqrt_primeResidueNorm (p : Nat.Primes) :
    1 < Real.sqrt (primeResidueNorm p) :=
  Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one (one_lt_primeResidueNorm p)

/-- Degree-$1$ everywhere-unramified trivial Satake system $\mathbf{1}_{\mathcal{P}}$. -/
def trivialPrimeSatakeSpace : GlobalSatakeSpace Nat.Primes := ⟨1, ∅, fun _ _ ↦ 1⟩

/-- Degree of `trivialPrimeSatakeSpace`. -/
@[simp] lemma deg_trivialPrimeSatakeSpace : trivialPrimeSatakeSpace.deg = 1 := rfl

/-- `trivialPrimeSatakeSpace` satisfies `IsJacquetShalikaBoundedOutside` on `S = ∅`. -/
theorem isJacquetShalikaBoundedOutside_trivialPrimeSatakeSpace :
    IsJacquetShalikaBoundedOutside primeResidueNorm ∅ trivialPrimeSatakeSpace :=
  fun p _ ↦ ⟨one_lt_primeResidueNorm p, fun _ ↦ by
    simpa only [trivialPrimeSatakeSpace, norm_one] using one_lt_sqrt_primeResidueNorm p⟩

/-- Degree-$2$ alternating unitary Satake system over `Nat.Primes` with pair $(i, -i)$. -/
def alternatingUnitaryPrimeSatakeSpace : GlobalSatakeSpace Nat.Primes :=
  ⟨2, ∅, fun _ ↦ ![Complex.I, -Complex.I]⟩

/-- Degree of `alternatingUnitaryPrimeSatakeSpace`. -/
@[simp] lemma deg_alternatingUnitaryPrimeSatakeSpace :
    alternatingUnitaryPrimeSatakeSpace.deg = 2 := rfl

/-- `alternatingUnitaryPrimeSatakeSpace` satisfies `IsJacquetShalikaBoundedOutside` on `S = ∅`. -/
theorem isJacquetShalikaBoundedOutside_alternatingUnitaryPrimeSatakeSpace :
    IsJacquetShalikaBoundedOutside primeResidueNorm ∅ alternatingUnitaryPrimeSatakeSpace := by
  intro p _
  refine ⟨one_lt_primeResidueNorm p, fun i ↦ ?_⟩
  fin_cases i
  · simpa [alternatingUnitaryPrimeSatakeSpace] using one_lt_sqrt_primeResidueNorm p
  · simpa [alternatingUnitaryPrimeSatakeSpace] using one_lt_sqrt_primeResidueNorm p

/-- Degree-$2$ non-tempered exponent-$1/4$ complementary-series Satake system over `Nat.Primes`. -/
noncomputable def complementaryQuarterPrimeSatakeSpace : GlobalSatakeSpace Nat.Primes :=
  ⟨2, ∅, fun p ↦ ![(((primeResidueNorm p) ^ (1 / 4 : ℝ) : ℝ) : ℂ),
    (((primeResidueNorm p) ^ (-1 / 4 : ℝ) : ℝ) : ℂ)]⟩

/-- Degree of `complementaryQuarterPrimeSatakeSpace`. -/
@[simp] lemma deg_complementaryQuarterPrimeSatakeSpace :
    complementaryQuarterPrimeSatakeSpace.deg = 2 := rfl

/-- Non-temperedness witness: $\|\alpha(p, 0)\| = p^{1/4} > 1$ at every prime $p$. -/
theorem one_lt_norm_complementaryQuarterPrimeSatakeSpace_zero (p : Nat.Primes) :
    1 < ‖complementaryQuarterPrimeSatakeSpace.satake p (0 : Fin 2)‖ := by
  have hp1 : 1 < primeResidueNorm p := one_lt_primeResidueNorm p
  have hrpow_pos : 0 < (primeResidueNorm p) ^ (1 / 4 : ℝ) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans hp1) (1 / 4 : ℝ)
  simp only [complementaryQuarterPrimeSatakeSpace, Fin.isValue, Matrix.cons_val_zero,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpow_pos]
  exact Real.one_lt_rpow hp1 (by norm_num)

/-- `complementaryQuarterPrimeSatakeSpace` satisfies `IsJacquetShalikaBoundedOutside` on `∅`. -/
theorem isJacquetShalikaBoundedOutside_complementaryQuarterPrimeSatakeSpace :
    IsJacquetShalikaBoundedOutside primeResidueNorm ∅ complementaryQuarterPrimeSatakeSpace := by
  intro p _
  have hp1 : 1 < primeResidueNorm p := one_lt_primeResidueNorm p
  have hp0 : 0 < primeResidueNorm p := zero_lt_one.trans hp1
  refine ⟨hp1, fun i ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  fin_cases i
  · simp only [complementaryQuarterPrimeSatakeSpace, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hp0 (1 / 4 : ℝ))]
    exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by norm_num)
  · simp only [complementaryQuarterPrimeSatakeSpace, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hp0 (-1 / 4 : ℝ))]
    exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by norm_num)

/-- Concrete degree-$3$ isobaric sum $\Pi_3 = \mathbf{1}_{\mathcal{P}} \boxplus \pi_{\mathrm{alt}}$
over `Nat.Primes`. -/
def rankThreeIsobaricPrimeSatakeSpace : GlobalSatakeSpace Nat.Primes :=
  isobaricSumPair trivialPrimeSatakeSpace alternatingUnitaryPrimeSatakeSpace

/-- `rankThreeIsobaricPrimeSatakeSpace` has Euler degree $3$. -/
@[simp] lemma deg_rankThreeIsobaricPrimeSatakeSpace :
    rankThreeIsobaricPrimeSatakeSpace.deg = 3 := rfl

/-- `rankThreeIsobaricPrimeSatakeSpace` satisfies `IsJacquetShalikaBoundedOutside` on `∅`. -/
theorem isJacquetShalikaBoundedOutside_rankThreeIsobaricPrimeSatakeSpace :
    IsJacquetShalikaBoundedOutside primeResidueNorm ∅ rankThreeIsobaricPrimeSatakeSpace :=
  isJacquetShalikaBoundedOutside_trivialPrimeSatakeSpace.isobaricSumPair
    isJacquetShalikaBoundedOutside_alternatingUnitaryPrimeSatakeSpace

/-- For every finite set $S$ of rational primes, the self-Rankin–Selberg transition product of
`rankThreeIsobaricPrimeSatakeSpace` at $s = 1$ is nonzero. -/
theorem transitionRankinProduct_rankThreeIsobaricPrimeSatakeSpace_ne_zero
    (S : Finset Nat.Primes) :
    transitionRankinProduct primeResidueNorm
      rankThreeIsobaricPrimeSatakeSpace rankThreeIsobaricPrimeSatakeSpace ∅ S 1 ≠ 0 :=
  (transitionRankinProduct_continuousAt_and_ne_zero_one
    isJacquetShalikaBoundedOutside_rankThreeIsobaricPrimeSatakeSpace
    isJacquetShalikaBoundedOutside_rankThreeIsobaricPrimeSatakeSpace).2

/-- Elementary boundary pole lemma: for $q_0 > 1$, the single Euler factor
$s \mapsto (1 - q_0^{1 - s})^{-1}$ has real-analytic logarithmic pole order $1$ at $s = 1$. -/
theorem hasLogPoleOrderAtOne_inv_one_sub_cpow_one_sub {q₀ : ℝ} (hq₀ : 1 < q₀) :
    HasLogPoleOrderAtOne (fun s : ℂ ↦ (1 - (q₀ : ℂ) ^ (1 - s))⁻¹) 1 := by
  have hq0_pos : 0 < q₀ := zero_lt_one.trans hq₀
  let g : ℝ → ℝ := fun x ↦ 1 - q₀ ^ (1 - x)
  have hg_one : g 1 = 0 := by simp [g]
  have hg_deriv : HasDerivAt g (Real.log q₀) 1 := by
    have hlin : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x) (-(1 : ℝ)) 1 :=
      (hasDerivAt_id (1 : ℝ)).const_sub (1 : ℝ)
    have hexp_eq : (fun x : ℝ ↦ q₀ ^ (1 - x)) = fun x ↦ Real.exp (Real.log q₀ * (1 - x)) :=
      funext fun _ ↦ Real.rpow_def_of_pos hq0_pos _
    have hrpow : HasDerivAt (fun x : ℝ ↦ q₀ ^ (1 - x)) (-Real.log q₀) 1 := by
      rw [hexp_eq]
      have hexp := (hlin.const_mul (Real.log q₀)).exp
      have hval : Real.exp (Real.log q₀ * (1 - 1)) * (Real.log q₀ * -1) = -Real.log q₀ := by
        simp
      exact hval ▸ hexp
    exact neg_neg (Real.log q₀) ▸ hrpow.const_sub (1 : ℝ)
  have hslope_gt : Filter.Tendsto (slope g 1)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log q₀)) :=
    hg_deriv.tendsto_slope.mono_left (nhdsWithin_mono 1 fun _ (hx : 1 < _) ↦ ne_of_gt hx)
  have hlog_slope : Filter.Tendsto (fun x : ℝ ↦ Real.log (slope g 1 x))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log (Real.log q₀))) :=
    (Real.continuousAt_log (Real.log_pos hq₀).ne').tendsto.comp hslope_gt
  have hlim_one : Filter.Tendsto
      (fun x : ℝ ↦ 1 - Real.log (slope g 1 x) / (-Real.log (x - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (hlog_slope.div_atTop tendsto_neg_log_sub_one_nhdsGT_one)
  have hIoo_mem : Set.Ioo (1 : ℝ) 2 ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1) :=
    mem_nhdsWithin.mpr ⟨Set.Iio 2, isOpen_Iio, by norm_num, fun _ ⟨hx2, hx1⟩ ↦ ⟨hx1, hx2⟩⟩
  refine hlim_one.congr' ?_
  filter_upwards [hIoo_mem] with x ⟨hx1, hx2⟩
  have hsub_pos : 0 < x - 1 := sub_pos.mpr hx1
  have hneg_log_ne : -Real.log (x - 1) ≠ 0 :=
    neg_ne_zero.mpr (Real.log_neg hsub_pos (by linarith)).ne
  have hg_pos : 0 < g x :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq₀ (by linarith))
  have hslope_eq : slope g 1 x = g x / (x - 1) := by rw [slope_def_field, hg_one, sub_zero]
  have hslope_pos : 0 < slope g 1 x := hslope_eq ▸ div_pos hg_pos hsub_pos
  have hgx_prod : g x = (x - 1) * slope g 1 x := by
    rw [hslope_eq, mul_div_cancel₀ _ hsub_pos.ne']
  have hcpow_eq : (1 - (q₀ : ℂ) ^ (1 - (x : ℂ)))⁻¹ = ((g x)⁻¹ : ℝ) := by
    have h1x : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by simp
    rw [h1x, ← Complex.ofReal_cpow hq0_pos.le (1 - x)]
    push_cast [g]
    ring
  have hnorm_eq : ‖(1 - (q₀ : ℂ) ^ (1 - (x : ℂ)))⁻¹‖ = (g x)⁻¹ := by
    rw [hcpow_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hg_pos)]
  symm
  rw [hnorm_eq, Real.log_inv, hgx_prod, Real.log_mul hsub_pos.ne' hslope_pos.ne',
    neg_add, ← sub_eq_add_neg, sub_div, div_self hneg_log_ne]

/-- Degree-$2$ boundary global Satake system $\pi_{\mathrm{bdry}}$ with Satake pair
$(\sqrt{q_v}, (\sqrt{q_v})^{-1})$. -/
noncomputable def gl2BoundarySatakeSpace {Place : Type*} (q : Place → ℝ) :
    GlobalSatakeSpace Place :=
  ⟨2, ∅, fun v ↦ ![(Real.sqrt (q v) : ℂ), ((Real.sqrt (q v))⁻¹ : ℂ)]⟩

/-- `gl2BoundarySatakeSpace` has Euler degree $2$. -/
@[simp] lemma deg_gl2BoundarySatakeSpace {Place : Type*} (q : Place → ℝ) :
    (gl2BoundarySatakeSpace q).deg = 2 := rfl

/-- Boundary violation: if $q(v_0) > 1$, `gl2BoundarySatakeSpace q` violates
`IsJacquetShalikaBoundedOutside q ∅`. -/
theorem not_isJacquetShalikaBoundedOutside_gl2BoundarySatakeSpace {Place : Type*}
    {q : Place → ℝ} {v₀ : Place} (hq : 1 < q v₀) :
    ¬ IsJacquetShalikaBoundedOutside q ∅ (gl2BoundarySatakeSpace q) := by
  intro hJS
  have h0 := (hJS v₀ (Finset.notMem_empty v₀)).2 (0 : Fin 2)
  dsimp [gl2BoundarySatakeSpace] at h0
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (zero_lt_one.trans hq))] at h0
  exact lt_irrefl _ h0

private lemma gl2Boundary_transition_real_eq {Place : Type*} [DecidableEq Place]
    {q : Place → ℝ} {v₀ : Place} (hq : 1 < q v₀) (x : ℝ) :
    transitionRankinProduct q (gl2BoundarySatakeSpace q) (gl2BoundarySatakeSpace q)
      ∅ {v₀} (x : ℂ) =
    ((1 - (q v₀ : ℂ) ^ (-(x : ℂ))) * (1 - (q v₀ : ℂ) ^ (-(x : ℂ))) *
      (1 - ((q v₀)⁻¹ : ℂ) * (q v₀ : ℂ) ^ (-(x : ℂ))))⁻¹ *
      (1 - (q v₀ : ℂ) ^ (1 - (x : ℂ)))⁻¹ := by
  have hq0 : 0 < q v₀ := zero_lt_one.trans hq
  have hsqrt_ne : (Real.sqrt (q v₀) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq0).ne'
  rw [transitionRankinProduct_def, Finset.sdiff_empty, Finset.prod_singleton]
  dsimp only [systemLocalRankinFactor, gl2BoundarySatakeSpace]
  simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.star_def, Complex.conj_ofReal, map_inv₀]
  have hsqrt_mul : (Real.sqrt (q v₀) : ℂ) * (Real.sqrt (q v₀) : ℂ) = (q v₀ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hq0.le
  have hinv_mul : ((Real.sqrt (q v₀) : ℂ))⁻¹ * ((Real.sqrt (q v₀) : ℂ))⁻¹ = ((q v₀)⁻¹ : ℂ) := by
    rw [← mul_inv, hsqrt_mul]
  have hcpow_add : (q v₀ : ℂ) * (q v₀ : ℂ) ^ (-(x : ℂ)) = (q v₀ : ℂ) ^ (1 - (x : ℂ)) := by
    have hm1 : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := (Complex.ofReal_neg x).symm
    have h1x : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by simp
    rw [hm1, h1x, ← Complex.ofReal_cpow hq0.le (-x), ← Complex.ofReal_cpow hq0.le (1 - x)]
    have hrpow : q v₀ * q v₀ ^ (-x) = q v₀ ^ (1 - x) := by
      calc
        q v₀ * q v₀ ^ (-x) = q v₀ ^ (1 : ℝ) * q v₀ ^ (-x) := by rw [Real.rpow_one]
        _ = q v₀ ^ (1 + -x) := (Real.rpow_add hq0 1 (-x)).symm
        _ = q v₀ ^ (1 - x) := by ring_nf
    exact_mod_cast hrpow
  rw [hsqrt_mul, mul_inv_cancel₀ hsqrt_ne, inv_mul_cancel₀ hsqrt_ne, hinv_mul,
    one_mul, hcpow_add, ← mul_inv]
  congr 1
  ring

private noncomputable def gl2BoundaryRegDenom {Place : Type*} (q : Place → ℝ) (v₀ : Place)
    (s : ℂ) : ℂ :=
  (1 - (q v₀ : ℂ) ^ (-s)) * (1 - (q v₀ : ℂ) ^ (-s)) *
    (1 - ((q v₀)⁻¹ : ℂ) * (q v₀ : ℂ) ^ (-s))

private lemma gl2BoundaryRegDenom_ne_zero_of_one_le {Place : Type*} {q : Place → ℝ}
    {v₀ : Place} (hq : 1 < q v₀) {x : ℝ} (hx : 1 ≤ x) :
    gl2BoundaryRegDenom q v₀ (x : ℂ) ≠ 0 := by
  have hq0 : 0 < q v₀ := zero_lt_one.trans hq
  have hneg_lt : (q v₀) ^ (-x) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos (zero_lt_one.trans_le hx))
  have hinv_lt : (q v₀)⁻¹ * (q v₀) ^ (-x) < 1 := by
    calc
      (q v₀)⁻¹ * (q v₀) ^ (-x) < 1 * 1 :=
        mul_lt_mul'' (inv_lt_one_of_one_lt₀ hq) hneg_lt
          (inv_pos.mpr hq0).le (Real.rpow_pos_of_pos hq0 (-x)).le
      _ = 1 := one_mul 1
  have hm1 : (-(x : ℂ)) = ((-x : ℝ) : ℂ) := (Complex.ofReal_neg x).symm
  simp only [gl2BoundaryRegDenom, hm1, ← Complex.ofReal_cpow hq0.le (-x)]
  have hne1 : (1 : ℂ) - ((q v₀ ^ (-x) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hneg_lt).ne'
  have hne2 : (1 : ℂ) - ((q v₀)⁻¹ : ℂ) * ((q v₀ ^ (-x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hinv_lt).ne'
  exact mul_ne_zero (mul_ne_zero hne1 hne1) hne2

private lemma gl2Boundary_pole_factor_ne_zero {q₀ : ℝ} (hq : 1 < q₀) {x : ℝ} (hx : 1 < x) :
    ((1 : ℂ) - (q₀ : ℂ) ^ (1 - (x : ℂ)))⁻¹ ≠ 0 := by
  have h1x_lt : q₀ ^ (1 - x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h1x : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by simp
  rw [h1x, ← Complex.ofReal_cpow (zero_lt_one.trans hq).le (1 - x)]
  exact inv_ne_zero (by exact_mod_cast (sub_pos.mpr h1x_lt).ne')

/-- The single-place self-Rankin–Selberg transition product of `gl2BoundarySatakeSpace q` at $v_0$
with $q(v_0) > 1$ has logarithmic pole order $1$ at $s = 1$. -/
theorem hasLogPoleOrderAtOne_transitionRankinProduct_gl2BoundarySatakeSpace {Place : Type*}
    [DecidableEq Place] {q : Place → ℝ} {v₀ : Place} (hq : 1 < q v₀) :
    HasLogPoleOrderAtOne
      (transitionRankinProduct q (gl2BoundarySatakeSpace q) (gl2BoundarySatakeSpace q)
        ∅ {v₀}) 1 := by
  have hq_ne : (q v₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hq).ne'
  have hD_ne : gl2BoundaryRegDenom q v₀ 1 ≠ 0 := by
    simpa only [Complex.ofReal_one] using gl2BoundaryRegDenom_ne_zero_of_one_le hq le_rfl
  have hP_diff : DifferentiableAt ℂ (fun s ↦ (gl2BoundaryRegDenom q v₀ s)⁻¹) 1 := by
    have hcpow : DifferentiableAt ℂ (fun s : ℂ ↦ (q v₀ : ℂ) ^ (-s)) 1 :=
      differentiableAt_id.fun_neg.const_cpow (Or.inl hq_ne)
    have hf1 := (differentiableAt_const (1 : ℂ)).fun_sub hcpow
    have hf2 := (differentiableAt_const (1 : ℂ)).fun_sub
      ((differentiableAt_const (((q v₀)⁻¹ : ℂ))).fun_mul hcpow)
    exact ((hf1.fun_mul hf1).fun_mul hf2).fun_inv hD_ne
  have hpole_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
      ((1 : ℂ) - (q v₀ : ℂ) ^ (1 - (x : ℂ)))⁻¹ ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ hx ↦ gl2Boundary_pole_factor_ne_zero hq hx
  have hEq : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
      transitionRankinProduct q (gl2BoundarySatakeSpace q) (gl2BoundarySatakeSpace q)
        ∅ {v₀} (x : ℂ) =
        (gl2BoundaryRegDenom q v₀ (x : ℂ))⁻¹ * (1 - (q v₀ : ℂ) ^ (1 - (x : ℂ)))⁻¹ :=
    eventually_nhdsWithin_of_forall fun x _ ↦ gl2Boundary_transition_real_eq hq x
  exact (hasLogPoleOrderAtOne_iff_of_eventually_mul
    hP_diff.continuousAt (inv_ne_zero hD_ne) hEq hpole_ne 1).mpr
    (hasLogPoleOrderAtOne_inv_one_sub_cpow_one_sub hq)

/-- Sharpness Counterexample: at a single boundary-violating place $v_0$ ($q(v_0) > 1$) with Satake
pair $(\sqrt{q(v_0)}, (\sqrt{q(v_0)})^{-1})$, `IsJacquetShalikaBoundedOutside` fails, the factor
$(1 - q(v_0)^{1 - s})^{-1}$ has logarithmic pole order $1$, and transitioning any function $L_2$ of
pole order $m$ shifts its logarithmic pole order to $m + 1 \ne m$. -/
theorem transitionRankinProduct_shifts_logPoleOrder_at_boundary {Place : Type*}
    [DecidableEq Place] {q : Place → ℝ} {v₀ : Place} (hq : 1 < q v₀)
    {L_S2 : ℂ → ℂ} {m : ℝ} (hL₂_pole : HasLogPoleOrderAtOne L_S2 m)
    (hL₂_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), L_S2 (x : ℂ) ≠ 0) :
    ¬ IsJacquetShalikaBoundedOutside q ∅ (gl2BoundarySatakeSpace q) ∧
      HasLogPoleOrderAtOne (fun s : ℂ ↦ (1 - (q v₀ : ℂ) ^ (1 - s))⁻¹) 1 ∧
      HasLogPoleOrderAtOne (fun s : ℂ ↦ transitionRankinProduct q (gl2BoundarySatakeSpace q)
        (gl2BoundarySatakeSpace q) ∅ {v₀} s * L_S2 s) (m + 1) ∧
      ¬ HasLogPoleOrderAtOne (fun s : ℂ ↦ transitionRankinProduct q (gl2BoundarySatakeSpace q)
        (gl2BoundarySatakeSpace q) ∅ {v₀} s * L_S2 s) m := by
  have htrans_pole := hasLogPoleOrderAtOne_transitionRankinProduct_gl2BoundarySatakeSpace hq
  have htrans_ne : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
      transitionRankinProduct q (gl2BoundarySatakeSpace q) (gl2BoundarySatakeSpace q)
        ∅ {v₀} (x : ℂ) ≠ 0 := by
    refine eventually_nhdsWithin_of_forall fun x (hx : 1 < x) ↦ ?_
    rw [gl2Boundary_transition_real_eq hq x]
    exact mul_ne_zero (inv_ne_zero (gl2BoundaryRegDenom_ne_zero_of_one_le hq hx.le))
      (gl2Boundary_pole_factor_ne_zero hq hx)
  have hshifted : HasLogPoleOrderAtOne (fun s : ℂ ↦ transitionRankinProduct q
      (gl2BoundarySatakeSpace q) (gl2BoundarySatakeSpace q) ∅ {v₀} s * L_S2 s) (m + 1) :=
    add_comm 1 m ▸ htrans_pole.mul hL₂_pole htrans_ne hL₂_ne
  refine ⟨not_isJacquetShalikaBoundedOutside_gl2BoundarySatakeSpace hq,
    hasLogPoleOrderAtOne_inv_one_sub_cpow_one_sub hq, hshifted, fun hm ↦ ?_⟩
  have heq := hshifted.unique hm
  linarith

end WitnessesAndSharpness

end AutomorphicForm
