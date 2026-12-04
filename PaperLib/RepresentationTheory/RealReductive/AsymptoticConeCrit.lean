module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Algebra.AsymptoticCone
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basic

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Kobayashi's Asymptotic-Cone Criterion for `U(p, q + 1)` Restricted to `U(p, q)`

This module formalizes Toshiyuki Kobayashi's asymptotic-cone and noncompact root-cone criterion
for discretely decomposable restrictions with finite multiplicities of discrete-series modules of
`G = U(p, q + 1)` along `H = U(p, q)` (`K = U(p) × U(q + 1)`, `K_H = U(p) × U(q)`):

1. Compact Cartan weights, chamber sorting `dominantRep`, and exact sequence `lastCoordEmbedLM` /
   `cartanResLM`.
2. Gelfand–Tsetlin fibers `BranchesToKH`, `realGTFiber`, interior pinching, and exact topological
   asymptotic cone `asymptoticCone_realGTFiber` (`asymptoticCone ℝ = subgroupNullCone ℝ`).
3. Noncompact root sign matrices, `2 ^ p` out of `2 ^ (p * (q + 1))` row-uniform chambers, charge
   conservation, `asymptoticKCone`, `BlattnerChart`, `BranchingSlice`, explicit bounds, full
   Kobayashi equivalences, ground realizations, and three sharpness theorems.

## References
* T. Kobayashi, *Invent. Math.* **117** (1994), Thm. 1.2, and **131** (1998), Thms. 3.2 and 4.1.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace RepresentationTheory.RealReductive.AsymptoticConeCrit

section CartanWeights

/-- Dominance (`Antitone` on each compact factor) for a `K = U(p) × U(q + 1)` Cartan weight. -/
def IsDominantK {p q : ℕ} {α : Type*} [Preorder α]
    (w : (Fin p → α) × (Fin (q + 1) → α)) : Prop := Antitone w.1 ∧ Antitone w.2

/-- Dominance (`Antitone` on each compact factor) for a `K_H = U(p) × U(q)` Cartan weight. -/
def IsDominantKH {p q : ℕ} {α : Type*} [Preorder α] (u : (Fin p → α) × (Fin q → α)) : Prop :=
  Antitone u.1 ∧ Antitone u.2

/-- Canonical dominant `W_K = S_p × S_{q + 1}` chamber representative via `Tuple.sortDesc`. -/
def dominantRep {p q : ℕ} {α : Type*} [LinearOrder α]
    (w : (Fin p → α) × (Fin (q + 1) → α)) : (Fin p → α) × (Fin (q + 1) → α) :=
  (w.1 ∘ Tuple.sortDesc w.1, w.2 ∘ Tuple.sortDesc w.2)

/-- The compact Weyl chamber representative `dominantRep w` is always dominant. -/
theorem isDominantK_dominantRep {p q : ℕ} {α : Type*} [LinearOrder α]
    (w : (Fin p → α) × (Fin (q + 1) → α)) : IsDominantK (dominantRep w) :=
  ⟨Tuple.antitone_sortDesc w.1, Tuple.antitone_sortDesc w.2⟩

/-- A `K`-weight that is already dominant coincides with its `dominantRep`. -/
theorem dominantRep_eq_self {p q : ℕ} {α : Type*} [LinearOrder α]
    {w : (Fin p → α) × (Fin (q + 1) → α)} (hw : IsDominantK w) : dominantRep w = w :=
  Prod.ext (Tuple.unique_antitone (τ := Equiv.refl _) (Tuple.antitone_sortDesc w.1) hw.1)
    (Tuple.unique_antitone (τ := Equiv.refl _) (Tuple.antitone_sortDesc w.2) hw.2)

/-- `dominantRep` is invariant under the right action of `S_p × S_{q + 1}` on coordinates. -/
theorem dominantRep_comp_perm {p q : ℕ} {α : Type*} [LinearOrder α]
    (w : (Fin p → α) × (Fin (q + 1) → α))
    (σ₁ : Equiv.Perm (Fin p)) (σ₂ : Equiv.Perm (Fin (q + 1))) :
    dominantRep (w.1 ∘ σ₁, w.2 ∘ σ₂) = dominantRep w := by
  have h {n : ℕ} (f : Fin n → α) (σ : Equiv.Perm (Fin n)) :
      (f ∘ σ) ∘ Tuple.sortDesc (f ∘ σ) = f ∘ Tuple.sortDesc f := by
    have ha : Antitone (f ∘ ((Tuple.sortDesc (f ∘ σ)).trans σ)) := by
      rw [Equiv.coe_trans, ← Function.comp_assoc]
      exact Tuple.antitone_sortDesc (f ∘ σ)
    rw [Function.comp_assoc, ← Equiv.coe_trans]
    exact Tuple.unique_antitone ha (Tuple.antitone_sortDesc f)
  exact Prod.ext (h w.1 σ₁) (h w.2 σ₂)

/-- `dominantRep` is idempotent on `(Fin p → α) × (Fin (q + 1) → α)`. -/
@[scoped simp]
theorem dominantRep_idempotent {p q : ℕ} {α : Type*} [LinearOrder α]
    (w : (Fin p → α) × (Fin (q + 1) → α)) : dominantRep (dominantRep w) = dominantRep w :=
  dominantRep_eq_self (isDominantK_dominantRep w)

/-- Sorting into the dominant `K`-chamber preserves total coordinate sum across both factors. -/
theorem sum_dominantRep_eq {p q : ℕ} {α : Type*} [AddCommMonoid α] [LinearOrder α]
    (w : (Fin p → α) × (Fin (q + 1) → α)) :
    (∑ i : Fin p, (dominantRep w).1 i) + (∑ j : Fin (q + 1), (dominantRep w).2 j) =
      (∑ i : Fin p, w.1 i) + (∑ j : Fin (q + 1), w.2 j) :=
  congrArg₂ (· + ·) (Equiv.sum_comp (Tuple.sortDesc w.1) w.1)
    (Equiv.sum_comp (Tuple.sortDesc w.2) w.2)

/-- Nonnegative scalar multiplication commutes with `dominantRep` over a strict ordered ring. -/
theorem dominantRep_smul_nonneg {p q : ℕ} {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {c : R} (hc : 0 ≤ c) (w : (Fin p → R) × (Fin (q + 1) → R)) :
    dominantRep (c • w) = c • dominantRep w :=
  Prod.ext
    (Tuple.unique_antitone (Tuple.antitone_sortDesc (c • w.1))
      (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (Tuple.antitone_sortDesc w.1 hij) hc))
    (Tuple.unique_antitone (Tuple.antitone_sortDesc (c • w.2))
      (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (Tuple.antitone_sortDesc w.2 hij) hc))

/-- Scalar-extension homomorphism from the integer `K`-weight lattice into `t_K^*(R)`. -/
def castWeightK (R : Type*) [AddGroupWithOne R] {p q : ℕ} :
    (Fin p → ℤ) × (Fin (q + 1) → ℤ) →+ (Fin p → R) × (Fin (q + 1) → R) :=
  ⟨⟨fun w ↦ (fun i ↦ (w.1 i : R), fun j ↦ (w.2 j : R)),
    Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ Int.cast_zero)⟩,
    fun x y ↦ Prod.ext (funext fun i ↦ Int.cast_add (x.1 i) (y.1 i))
      (funext fun j ↦ Int.cast_add (x.2 j) (y.2 j))⟩

/-- Scalar-extension homomorphism from the integer `K_H`-weight lattice into `t_{K_H}^*(R)`. -/
def castWeightKH (R : Type*) [AddGroupWithOne R] {p q : ℕ} :
    (Fin p → ℤ) × (Fin q → ℤ) →+ (Fin p → R) × (Fin q → R) :=
  ⟨⟨fun u ↦ (fun i ↦ (u.1 i : R), fun r ↦ (u.2 r : R)),
    Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ Int.cast_zero)⟩,
    fun x y ↦ Prod.ext (funext fun i ↦ Int.cast_add (x.1 i) (y.1 i))
      (funext fun r ↦ Int.cast_add (x.2 r) (y.2 r))⟩

/-- Over a characteristic-zero ring `R`, `castWeightK R` is injective. -/
theorem castWeightK_injective (R : Type*) [Ring R] [CharZero R] {p q : ℕ} :
    Function.Injective (castWeightK R (p := p) (q := q)) := fun _ _ hxy ↦
  Prod.ext (funext fun i ↦ Int.cast_injective (congrFun (congrArg Prod.fst hxy) i))
    (funext fun j ↦ Int.cast_injective (congrFun (congrArg Prod.snd hxy) j))
/-- Over a characteristic-zero ring `R`, `castWeightKH R` is injective. -/
theorem castWeightKH_injective (R : Type*) [Ring R] [CharZero R] {p q : ℕ} :
    Function.Injective (castWeightKH R (p := p) (q := q)) := fun _ _ hxy ↦
  Prod.ext (funext fun i ↦ Int.cast_injective (congrFun (congrArg Prod.fst hxy) i))
    (funext fun r ↦ Int.cast_injective (congrFun (congrArg Prod.snd hxy) r))
/-- Scalar extension to a strict ordered ring preserves and reflects `K`-dominance. -/
theorem isDominantK_castWeightK_iff (R : Type*) [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : ℕ} {w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)} :
    IsDominantK (castWeightK R w) ↔ IsDominantK w :=
  ⟨fun h ↦ ⟨fun _ _ hij ↦ Int.cast_le.mp (h.1 hij), fun _ _ hij ↦ Int.cast_le.mp (h.2 hij)⟩,
    fun h ↦ ⟨fun _ _ hij ↦ Int.cast_le.mpr (h.1 hij), fun _ _ hij ↦ Int.cast_le.mpr (h.2 hij)⟩⟩
/-- Scalar extension to a strict ordered ring commutes with `dominantRep`. -/
theorem dominantRep_castWeightK (R : Type*) [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : ℕ} (w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)) :
    dominantRep (castWeightK R w) = castWeightK R (dominantRep w) :=
  (dominantRep_comp_perm (castWeightK R w) (Tuple.sortDesc w.1) (Tuple.sortDesc w.2)).symm.trans
    (dominantRep_eq_self ((isDominantK_castWeightK_iff R).mpr (isDominantK_dominantRep w)))
/-- Canonical `R`-linear restriction map `t_K^* → t_{K_H}^*` along `Fin.castSucc`. -/
def cartanResLM (R : Type*) [CommSemiring R] (p q : ℕ) :
    ((Fin p → R) × (Fin (q + 1) → R)) →ₗ[R] ((Fin p → R) × (Fin q → R)) :=
  ⟨⟨fun w ↦ (w.1, fun r ↦ w.2 r.castSucc), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical `R`-linear embedding of the annihilator line `t_K^* ∩ k_H^⊥` along `Fin.last q`. -/
def lastCoordEmbedLM (R : Type*) [CommSemiring R] (p q : ℕ) :
    R →ₗ[R] ((Fin p → R) × (Fin (q + 1) → R)) where
  toFun c := (0, fun j ↦ if j = Fin.last q then c else 0)
  map_add' a b := Prod.ext (by simp) (funext fun j ↦
    if h : j = Fin.last q then by simp [h] else by simp [h])
  map_smul' a b := Prod.ext (by simp) (funext fun j ↦
    if h : j = Fin.last q then by simp [h] else by simp [h])

/-- The Cartan restriction map `cartanResLM R p q` is surjective. -/
theorem cartanResLM_surjective (R : Type*) [CommSemiring R] (p q : ℕ) :
    Function.Surjective (cartanResLM R p q) := fun u ↦
  ⟨(u.1, Fin.snoc (α := fun _ ↦ R) u.2 0), Prod.ext rfl (funext fun _ ↦ by simp [cartanResLM])⟩

/-- Exactness `range (lastCoordEmbedLM R p q) = ker (cartanResLM R p q)` on `t_K^*`. -/
theorem range_lastCoord_eq_ker_res (R : Type*) [CommRing R] (p q : ℕ) :
    LinearMap.range (lastCoordEmbedLM R p q) = LinearMap.ker (cartanResLM R p q) := by
  apply le_antisymm
  · rw [LinearMap.range_le_ker_iff]
    refine LinearMap.ext fun c ↦ Prod.ext rfl (funext fun r ↦ ?_)
    change (if r.castSucc = Fin.last q then c else 0) = 0
    simp [Fin.castSucc_ne_last r]
  · intro w hw
    rw [LinearMap.mem_ker] at hw
    refine ⟨w.2 (Fin.last q), Prod.ext (congrArg Prod.fst hw).symm (funext fun j ↦ ?_)⟩
    change (if j = Fin.last q then w.2 (Fin.last q) else 0) = w.2 j
    refine Fin.lastCases (by simp) (fun r ↦ ?_) j
    have hr : w.2 r.castSucc = 0 := congrFun (congrArg Prod.snd hw) r
    simp [Fin.castSucc_ne_last r, hr]

end CartanWeights

section GelfandTsetlinCones

/-- Lattice Gelfand–Tsetlin branching relation from `K = U(p) × U(q + 1)` to `U(p) × U(q)`. -/
def BranchesToKH {p q : ℕ}
    (w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)) (u : (Fin p → ℤ) × (Fin q → ℤ)) : Prop :=
  w.1 = u.1 ∧ TauCeti.Interlaces w.2 u.2

/-- Scalar-extended Gelfand–Tsetlin branching cone over a preordered type `R`. -/
def RealBranchesToKH {p q : ℕ} {R : Type*} [Preorder R]
    (w : (Fin p → R) × (Fin (q + 1) → R)) (u : (Fin p → R) × (Fin q → R)) : Prop :=
  w.1 = u.1 ∧ ∀ r : Fin q, w.2 r.succ ≤ u.2 r ∧ u.2 r ≤ w.2 r.castSucc

/-- Over a strict ordered ring `R`, `RealBranchesToKH` on scalar-extended weights coincides with
`BranchesToKH` on the integer lattice. -/
theorem realBranchesToKH_cast_iff (R : Type*) [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : ℕ} {w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)} {u : (Fin p → ℤ) × (Fin q → ℤ)} :
    RealBranchesToKH (castWeightK R w) (castWeightKH R u) ↔ BranchesToKH w u := by
  rw [RealBranchesToKH, BranchesToKH, TauCeti.interlaces_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨funext fun i ↦ Int.cast_injective (congrFun h1 i),
      fun r ↦ ⟨Int.cast_le.mp (h2 r).2, Int.cast_le.mp (h2 r).1⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨congrArg (fun f : Fin p → ℤ ↦ fun i ↦ (f i : R)) h1,
      fun r ↦ ⟨Int.cast_le.mpr (h2 r).2, Int.cast_le.mpr (h2 r).1⟩⟩⟩

/-- Scalar extension carries `BranchesToKH w u` to `RealBranchesToKH` over `R`. -/
theorem realBranchesToKH_of_branchesToKH (R : Type*) [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {p q : ℕ} {w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)}
    {u : (Fin p → ℤ) × (Fin q → ℤ)} (hb : BranchesToKH w u) :
    RealBranchesToKH (castWeightK R w) (castWeightKH R u) :=
  (realBranchesToKH_cast_iff R).mpr hb

/-- Any `K_H`-weight occurring in the restriction of a dominant `K`-weight is `K_H`-dominant. -/
theorem isDominantKH_of_branchesToKH {p q : ℕ}
    {w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)} {u : (Fin p → ℤ) × (Fin q → ℤ)}
    (hw : IsDominantK w) (hb : BranchesToKH w u) : IsDominantKH u :=
  ⟨hb.1 ▸ hw.1, hb.2.antitone⟩

/-- Any `K`-weight branching to `u` is `Antitone` on `U(q + 1)`. -/
theorem antitone_right_of_branchesToKH {p q : ℕ}
    {w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)} {u : (Fin p → ℤ) × (Fin q → ℤ)}
    (hb : BranchesToKH w u) : Antitone w.2 :=
  Fin.antitone_iff_succ_le.mpr fun r ↦ (hb.2.succ_le r).trans (hb.2.le_castSucc r)

/-- Interior coordinate pinching: every interior index `s.succ = t.castSucc` lies in
`[u.2 t, u.2 s]`, while `w.1 = u.1`. -/
theorem branchesToKH_interior_pinch {p q : ℕ}
    {w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)} {u : (Fin p → ℤ) × (Fin q → ℤ)}
    (hb : BranchesToKH w u) {s t : Fin q} (hst : s.succ = t.castSucc) :
    w.1 = u.1 ∧ u.2 t ≤ w.2 s.succ ∧ w.2 s.succ ≤ u.2 s :=
  ⟨hb.1, hst.symm ▸ hb.2.le_castSucc t, hb.2.succ_le s⟩

/-- One-sided boundary inequalities at `0` and `Fin.last (r + 1)` for `q = r + 1`. -/
theorem branchesToKH_boundary_bounds {p r : ℕ}
    {w : (Fin p → ℤ) × (Fin (r + 2) → ℤ)} {u : (Fin p → ℤ) × (Fin (r + 1) → ℤ)}
    (hb : BranchesToKH w u) : u.2 0 ≤ w.2 0 ∧ w.2 (Fin.last (r + 1)) ≤ u.2 (Fin.last r) :=
  ⟨hb.2.le_castSucc 0, hb.2.succ_le (Fin.last r)⟩

/-- Unbounded top-and-bottom Gelfand–Tsetlin ray over any dominant `K_H`-weight at `q = r + 1`. -/
theorem branchesToKH_ray_unbounded {p r : ℕ}
    {u : (Fin p → ℤ) × (Fin (r + 1) → ℤ)} (hu : IsDominantKH u) (m : ℕ) :
    let base : Fin (r + 2) → ℤ := Fin.snoc (α := fun _ ↦ ℤ) u.2 (u.2 (Fin.last r))
    let shift : Fin (r + 2) → ℤ :=
      fun j ↦ (if j = 0 then (m : ℤ) else 0) + (if j = Fin.last (r + 1) then -(m : ℤ) else 0)
    IsDominantK (u.1, base + shift) ∧ BranchesToKH (u.1, base + shift) u := by
  intro base shift
  have hbr : BranchesToKH (u.1, base + shift) u := by
    rw [BranchesToKH, TauCeti.interlaces_iff]
    refine ⟨rfl, fun k ↦ ⟨?_, ?_⟩⟩
    · change u.2 k ≤ base k.castSucc + shift k.castSucc
      have hb : base k.castSucc = u.2 k := by simp [base]
      dsimp [shift]
      simp only [Fin.castSucc_ne_last k, ↓reduceIte, add_zero]
      split_ifs
      · omega
      · omega
    · change base k.succ + shift k.succ ≤ u.2 k
      have hb : base k.succ ≤ u.2 k := Fin.lastCases
        (by
          change Fin.snoc (α := fun _ ↦ ℤ) u.2 (u.2 (Fin.last r)) (Fin.last (r + 1)) ≤ _
          rw [Fin.snoc_last])
        (fun s ↦ by
          rw [show (s.castSucc).succ = s.succ.castSucc from Fin.ext rfl]
          change Fin.snoc (α := fun _ ↦ ℤ) u.2 (u.2 (Fin.last r)) s.succ.castSucc ≤ u.2 s.castSucc
          rw [Fin.snoc_castSucc]
          exact hu.2 (Fin.castSucc_le_succ s)) k
      dsimp [shift]
      rw [zero_add]
      split_ifs
      · omega
      · omega
  exact ⟨⟨hu.1, antitone_right_of_branchesToKH hbr⟩, hbr⟩

/-- Dominant coadjoint annihilator / Gelfand–Tsetlin recession cone `Ad^*(K)(k_H^⊥) ∩ C_+(K)`. -/
def subgroupNullCone (R : Type*) [Zero R] [Preorder R] (p q : ℕ) :
    Set ((Fin p → R) × (Fin (q + 1) → R)) := { w | RealBranchesToKH w 0 }

/-- The zero weight belongs to `subgroupNullCone R p q`. -/
theorem zero_mem_subgroupNullCone (R : Type*) [Zero R] [Preorder R] (p q : ℕ) :
    (0 : (Fin p → R) × (Fin (q + 1) → R)) ∈ subgroupNullCone R p q :=
  ⟨rfl, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

/-- Every element of `subgroupNullCone R p q` lies in the dominant `K`-chamber `C_+(K)`. -/
theorem isDominantK_of_subgroupNullCone {R : Type*} [Zero R] [PartialOrder R] {p q : ℕ}
    {w : (Fin p → R) × (Fin (q + 1) → R)} (hw : w ∈ subgroupNullCone R p q) : IsDominantK w :=
  ⟨hw.1 ▸ fun _ _ _ ↦ le_rfl, Fin.antitone_iff_succ_le.mpr fun r ↦ (hw.2 r).1.trans (hw.2 r).2⟩

/-- `subgroupNullCone R p q` is invariant under nonnegative scalar multiplication. -/
theorem smul_mem_subgroupNullCone {R : Type*}
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {p q : ℕ} {c : R} (hc : 0 ≤ c)
    {w : (Fin p → R) × (Fin (q + 1) → R)} (hw : w ∈ subgroupNullCone R p q) :
    c • w ∈ subgroupNullCone R p q :=
  ⟨by simp [hw.1], fun r ↦ ⟨mul_nonpos_of_nonneg_of_nonpos hc (hw.2 r).1,
    mul_nonneg hc (hw.2 r).2⟩⟩

/-- `subgroupNullCone R p q` is closed under addition. -/
theorem add_mem_subgroupNullCone {R : Type*}
    [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R] {p q : ℕ}
    {w₁ w₂ : (Fin p → R) × (Fin (q + 1) → R)}
    (hw₁ : w₁ ∈ subgroupNullCone R p q) (hw₂ : w₂ ∈ subgroupNullCone R p q) :
    w₁ + w₂ ∈ subgroupNullCone R p q :=
  ⟨by simp [hw₁.1, hw₂.1], fun r ↦ ⟨add_nonpos (hw₁.2 r).1 (hw₂.2 r).1,
    add_nonneg (hw₁.2 r).2 (hw₂.2 r).2⟩⟩

/-- Coordinate description of `Ad^*(K)(k_H^⊥) ∩ C_+(K)` for `q = r + 1 ≥ 1`. -/
theorem mem_subgroupNullCone_succ_iff {R : Type*} [Zero R] [PartialOrder R] {p r : ℕ}
    {w : (Fin p → R) × (Fin (r + 2) → R)} :
    w ∈ subgroupNullCone R p (r + 1) ↔
      w.1 = 0 ∧ 0 ≤ w.2 0 ∧ w.2 (Fin.last (r + 1)) ≤ 0 ∧
        ∀ j : Fin (r + 2), j ≠ 0 → j ≠ Fin.last (r + 1) → w.2 j = 0 := by
  refine ⟨fun ⟨hw1, hw2⟩ ↦ ⟨hw1, (hw2 0).2, (hw2 (Fin.last r)).1, fun j hj0 hjl ↦ ?_⟩,
    fun ⟨hw1, htop, hbot, hint⟩ ↦ ⟨hw1, fun k ↦ ⟨?_, ?_⟩⟩⟩
  · cases j using Fin.cases with
    | zero => exact False.elim (hj0 rfl)
    | succ k =>
      cases k using Fin.lastCases with
      | last => exact False.elim (hjl rfl)
      | cast s =>
        have hge : 0 ≤ w.2 s.succ.castSucc := (hw2 s.succ).2
        rw [← show s.castSucc.succ = s.succ.castSucc from Fin.ext rfl] at hge
        exact le_antisymm (hw2 s.castSucc).1 hge
  · change w.2 k.succ ≤ 0
    exact if hkl : k.succ = Fin.last (r + 1) then hkl ▸ hbot
      else (hint k.succ (Fin.succ_ne_zero k) hkl).le
  · change 0 ≤ w.2 k.castSucc
    exact if hk0 : k.castSucc = 0 then hk0 ▸ htop
      else (hint k.castSucc hk0 (Fin.castSucc_ne_last k)).ge

/-- Real Gelfand–Tsetlin fiber over a `K_H`-functional `u : (Fin p → ℝ) × (Fin q → ℝ)`. -/
def realGTFiber {p q : ℕ} (u : (Fin p → ℝ) × (Fin q → ℝ)) :
    Set ((Fin p → ℝ) × (Fin (q + 1) → ℝ)) := { w | RealBranchesToKH w u }

/-- Every real Gelfand–Tsetlin fiber `realGTFiber u` is convex over `ℝ`. -/
theorem convex_realGTFiber {p q : ℕ} (u : (Fin p → ℝ) × (Fin q → ℝ)) :
    Convex ℝ (realGTFiber u) := fun x hx y hy a b ha hb hab ↦ by
  have hconv : ∀ r : Fin q, a * u.2 r + b * u.2 r = u.2 r := fun r ↦ by
    rw [← add_mul, hab, one_mul]
  refine ⟨funext fun i ↦ by
      change a * x.1 i + b * y.1 i = u.1 i
      rw [hx.1, hy.1, ← add_mul, hab, one_mul], fun r ↦ ⟨?_, ?_⟩⟩
  · change a * x.2 r.succ + b * y.2 r.succ ≤ u.2 r
    linarith [hconv r, mul_le_mul_of_nonneg_left (hx.2 r).1 ha,
      mul_le_mul_of_nonneg_left (hy.2 r).1 hb]
  · change u.2 r ≤ a * x.2 r.castSucc + b * y.2 r.castSucc
    linarith [hconv r, mul_le_mul_of_nonneg_left (hx.2 r).2 ha,
      mul_le_mul_of_nonneg_left (hy.2 r).2 hb]

/-- Every real Gelfand–Tsetlin fiber `realGTFiber u` is closed in the product topology. -/
theorem isClosed_realGTFiber {p q : ℕ} (u : (Fin p → ℝ) × (Fin q → ℝ)) :
    IsClosed (realGTFiber u) := by
  rw [show realGTFiber u = { w : (Fin p → ℝ) × (Fin (q + 1) → ℝ) | w.1 = u.1 } ∩
      ⋂ r : Fin q, { w | w.2 r.succ ≤ u.2 r } ∩ { w | u.2 r ≤ w.2 r.castSucc } by
    ext w
    simp [realGTFiber, RealBranchesToKH]]
  exact IsClosed.inter (isClosed_eq continuous_fst continuous_const)
    (isClosed_iInter fun r ↦ IsClosed.inter
      (isClosed_le ((continuous_apply r.succ).comp continuous_snd) continuous_const)
      (isClosed_le continuous_const ((continuous_apply r.castSucc).comp continuous_snd)))

/-- The real Gelfand–Tsetlin fiber over `u` is nonempty if and only if `u.2` is `Antitone`. -/
theorem realGTFiber_nonempty_iff {p q : ℕ} (u : (Fin p → ℝ) × (Fin q → ℝ)) :
    (realGTFiber u).Nonempty ↔ Antitone u.2 := by
  constructor
  · rintro ⟨w, hw⟩ i j hij
    have hw_anti := Fin.antitone_iff_succ_le.mpr fun r ↦ (hw.2 r).1.trans (hw.2 r).2
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact ((hw.2 j).2.trans (hw_anti (Fin.succ_le_castSucc_iff.mpr hlt))).trans (hw.2 i).1
  · intro hu
    cases q with
    | zero => exact ⟨(u.1, 0), rfl, fun r ↦ False.elim (Nat.not_lt_zero r.val r.isLt)⟩
    | succ m =>
      refine ⟨(u.1, Fin.snoc (α := fun _ ↦ ℝ) u.2 (u.2 (Fin.last m))), rfl, fun r ↦ ⟨?_, ?_⟩⟩
      · refine Fin.lastCases ?_ (fun s ↦ ?_) r
        · change Fin.snoc (α := fun _ ↦ ℝ) u.2 (u.2 (Fin.last m)) (Fin.last (m + 1)) ≤ _
          rw [Fin.snoc_last]
        · rw [show (s.castSucc).succ = s.succ.castSucc from Fin.ext rfl]
          change Fin.snoc (α := fun _ ↦ ℝ) u.2 (u.2 (Fin.last m)) s.succ.castSucc ≤ u.2 s.castSucc
          rw [Fin.snoc_castSucc]
          exact hu (Fin.castSucc_le_succ s)
      · change u.2 r ≤ Fin.snoc (α := fun _ ↦ ℝ) u.2 (u.2 (Fin.last m)) r.castSucc
        rw [Fin.snoc_castSucc]

/-- Mathlib's topological `asymptoticCone ℝ` of any nonempty Gelfand–Tsetlin fiber
`realGTFiber u` coincides identically with `subgroupNullCone ℝ p q`. -/
theorem asymptoticCone_realGTFiber {p q : ℕ} {u : (Fin p → ℝ) × (Fin q → ℝ)} (hu : Antitone u.2) :
    asymptoticCone ℝ (realGTFiber u) = subgroupNullCone ℝ p q := by
  obtain ⟨p₀, hp₀⟩ := (realGTFiber_nonempty_iff u).mpr hu
  ext v
  constructor
  · intro hv
    have hray : ∀ c : ℝ, 0 ≤ c → c • v + p₀ ∈ realGTFiber u := fun c hc ↦
      (convex_realGTFiber u).smul_vadd_mem_of_isClosed_of_mem_asymptoticCone
        (isClosed_realGTFiber u) hc hv hp₀
    refine ⟨funext fun i ↦ ?_, fun r ↦ ⟨?_, ?_⟩⟩
    · change v.1 i = 0
      have hv1 : 1 * v.1 i + p₀.1 i = u.1 i := congrFun (hray 1 zero_le_one).1 i
      have hp1 : p₀.1 i = u.1 i := congrFun hp₀.1 i
      linarith
    · by_contra hpos
      have hpos' : 0 < v.2 r.succ := lt_of_not_ge hpos
      set c := (|u.2 r - p₀.2 r.succ| + 1) / v.2 r.succ
      have hle : c * v.2 r.succ + p₀.2 r.succ ≤ u.2 r :=
        ((hray c (div_nonneg (by positivity) hpos'.le)).2 r).1
      linarith [div_mul_cancel₀ (|u.2 r - p₀.2 r.succ| + 1) hpos'.ne',
        le_abs_self (u.2 r - p₀.2 r.succ)]
    · by_contra hneg
      have hneg_pos : 0 < -v.2 r.castSucc := neg_pos.mpr (lt_of_not_ge hneg)
      set c := (|p₀.2 r.castSucc - u.2 r| + 1) / (-v.2 r.castSucc)
      have hge : u.2 r ≤ c * v.2 r.castSucc + p₀.2 r.castSucc :=
        ((hray c (div_nonneg (by positivity) hneg_pos.le)).2 r).2
      have hmul : c * (-v.2 r.castSucc) = |p₀.2 r.castSucc - u.2 r| + 1 :=
        div_mul_cancel₀ (|p₀.2 r.castSucc - u.2 r| + 1) hneg_pos.ne'
      rw [mul_neg] at hmul
      linarith [hmul, le_abs_self (p₀.2 r.castSucc - u.2 r)]
  · intro hv
    rw [mem_asymptoticCone_iff]
    refine (Filter.tendsto_id.atTop_smul_const_tendsto_asymptoticNhds v
      |>.asymptoticNhds_vadd_const p₀).frequently (Filter.Eventually.frequently ?_)
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with c hc
    have hcv : c • v ∈ subgroupNullCone ℝ p q := smul_mem_subgroupNullCone hc hv
    refine ⟨funext fun i ↦ ?_, fun r ↦ ⟨add_le_of_nonpos_of_le (hcv.2 r).1 (hp₀.2 r).1,
      le_add_of_nonneg_of_le (hcv.2 r).2 (hp₀.2 r).2⟩⟩
    have hv0 : v.1 i = 0 := congrFun hv.1 i
    have hp1 : p₀.1 i = u.1 i := congrFun hp₀.1 i
    change c * v.1 i + p₀.1 i = u.1 i
    rw [hv0, mul_zero, zero_add, hp1]

end GelfandTsetlinCones

section ChamberCones

/-- Chamber sign valuation sending `true` to `+1` and `false` to `-1` in any ring `R`. -/
def chamberSign {R : Type*} [Ring R] (b : Bool) : R := if b then 1 else -1

/-- Squaring `chamberSign b` yields `1` in any ring `R`. -/
@[scoped simp]
theorem chamberSign_mul_self {R : Type*} [Ring R] (b : Bool) :
    (chamberSign b : R) * chamberSign b = 1 :=
  Bool.rec (by simp [chamberSign]) (by simp [chamberSign]) b

/-- Over a characteristic-zero ring `R`, `chamberSign` is injective. -/
theorem chamberSign_eq_iff (R : Type*) [Ring R] [CharZero R] {b₁ b₂ : Bool} :
    (chamberSign b₁ : R) = chamberSign b₂ ↔ b₁ = b₂ := by
  have hcast : ∀ b : Bool, ((chamberSign b : ℤ) : R) = chamberSign b :=
    Bool.rec (by simp [chamberSign]) (by simp [chamberSign])
  rw [← hcast b₁, ← hcast b₂, Int.cast_inj]
  exact Bool.rec (Bool.rec (by decide) (by decide)) (Bool.rec (by decide) (by decide)) b₁ b₂

/-- Multiplying `(k : ℤ)` by `chamberSign b` preserves `.natAbs = k` for every `k : ℕ`. -/
theorem natAbs_chamberSign_mul (b : Bool) (k : ℕ) : (chamberSign b * (k : ℤ)).natAbs = k :=
  Bool.rec (by simp [chamberSign]) (by simp [chamberSign]) b

/-- Row-uniformity of `P : Matrix (Fin p) (Fin (q + 1)) Bool`: each `U(p)`-row is constant. -/
def IsRowUniform {p q : ℕ} (P : Matrix (Fin p) (Fin (q + 1)) Bool) : Prop :=
  ∀ i : Fin p, ∀ j₁ j₂ : Fin (q + 1), P i j₁ = P i j₂

/-- Decidability of `IsRowUniform`. -/
instance instDecidableIsRowUniform {p q : ℕ} (P : Matrix (Fin p) (Fin (q + 1)) Bool) :
    Decidable (IsRowUniform P) :=
  inferInstanceAs (Decidable (∀ i : Fin p, ∀ j₁ j₂ : Fin (q + 1), P i j₁ = P i j₂))

/-- Canonical row-uniform `p × (q + 1)` sign matrix extracted from `s : Fin p → Bool`. -/
def rowUniformMatrix {p q : ℕ} (s : Fin p → Bool) : Matrix (Fin p) (Fin (q + 1)) Bool :=
  fun i _ ↦ s i

/-- `rowUniformMatrix` is injective for every `p, q : ℕ` since `0 : Fin (q + 1)` exists. -/
theorem rowUniformMatrix_injective (p q : ℕ) :
    Function.Injective (rowUniformMatrix (p := p) (q := q)) :=
  fun _ _ h ↦ funext fun i ↦ congrFun (congrFun h i) 0

/-- `IsRowUniform P` holds iff `P = rowUniformMatrix s` for some `s : Fin p → Bool`. -/
theorem isRowUniform_iff_exists_vec {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool} :
    IsRowUniform P ↔ ∃ s : Fin p → Bool, P = rowUniformMatrix s :=
  ⟨fun hP ↦ ⟨fun i ↦ P i 0, Matrix.ext fun i j ↦ hP i j 0⟩,
    fun ⟨_, hs⟩ ↦ hs ▸ fun _ _ _ ↦ rfl⟩

/-- Finite set of all row-uniform (`U(p, q)`-compatible) chamber sign matrices. -/
def rowUniformFinset (p q : ℕ) : Finset (Matrix (Fin p) (Fin (q + 1)) Bool) :=
  Finset.univ.filter IsRowUniform

/-- Membership characterization for `rowUniformFinset p q`. -/
@[scoped simp]
theorem mem_rowUniformFinset_iff {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool} :
    P ∈ rowUniformFinset p q ↔ IsRowUniform P := Finset.mem_filter_univ P

/-- Total number of `p × (q + 1)` noncompact root sign matrices equals `2 ^ (p * (q + 1))`. -/
theorem card_allSignMatrices (p q : ℕ) :
    Fintype.card (Matrix (Fin p) (Fin (q + 1)) Bool) = 2 ^ (p * (q + 1)) := by
  let e : Matrix (Fin p) (Fin (q + 1)) Bool ≃ (Fin p × Fin (q + 1) → Bool) :=
    ⟨fun M x ↦ M x.1 x.2, fun f i j ↦ f (i, j), fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

/-- Exact chamber enumeration: exactly `2 ^ p` sign matrices are row-uniform. -/
theorem card_rowUniformFinset (p q : ℕ) : (rowUniformFinset p q).card = 2 ^ p := by
  rw [show rowUniformFinset p q = Finset.univ.image (rowUniformMatrix (p := p) (q := q)) by
    ext P
    simp [mem_rowUniformFinset_iff, isRowUniform_iff_exists_vec, eq_comm],
    Finset.card_image_of_injective _ (rowUniformMatrix_injective p q)]
  simp

/-- For `1 ≤ p` and `1 ≤ q`, row-uniform chambers form a strictly proper subset. -/
theorem card_rowUniformFinset_lt {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    (rowUniformFinset p q).card < Fintype.card (Matrix (Fin p) (Fin (q + 1)) Bool) := by
  rw [card_rowUniformFinset, card_allSignMatrices]
  exact Nat.pow_lt_pow_right (by omega)
    (by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < q + 1 by omega) (show 0 < p by omega))

/-- At `q = 0` (`U(p, 1) ↓ U(p, 0)` compact), every sign matrix is automatically row-uniform. -/
theorem isRowUniform_of_eq_zero {p q : ℕ} (hq : q = 0)
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) : IsRowUniform P :=
  fun i _ _ ↦ congrArg (P i) (Fin.ext (by omega))

/-- At `q = 0`, `rowUniformFinset p 0` coincides with the full universe of sign matrices. -/
theorem rowUniformFinset_at_zero (p : ℕ) : rowUniformFinset p 0 = Finset.univ :=
  Finset.ext fun P ↦ by simp [isRowUniform_of_eq_zero rfl P]

/-- Holomorphic discrete-series chamber predicate (`ε_{i, j} = +1` for all `i, j`). -/
def IsHolomorphicChamber {p q : ℕ} (P : Matrix (Fin p) (Fin (q + 1)) Bool) : Prop :=
  ∀ i : Fin p, ∀ j : Fin (q + 1), P i j = true

/-- Antiholomorphic discrete-series chamber predicate (`ε_{i, j} = -1` for all `i, j`). -/
def IsAntiholomorphicChamber {p q : ℕ} (P : Matrix (Fin p) (Fin (q + 1)) Bool) : Prop :=
  ∀ i : Fin p, ∀ j : Fin (q + 1), P i j = false

/-- Every holomorphic chamber is row-uniform. -/
theorem isRowUniform_of_holomorphic {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool}
    (h : IsHolomorphicChamber P) : IsRowUniform P := fun i j₁ j₂ ↦ (h i j₁).trans (h i j₂).symm

/-- Every antiholomorphic chamber is row-uniform. -/
theorem isRowUniform_of_antiholomorphic {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool}
    (h : IsAntiholomorphicChamber P) : IsRowUniform P :=
  fun i j₁ j₂ ↦ (h i j₁).trans (h i j₂).symm

/-- For `2 ≤ p`, `2 < (rowUniformFinset p q).card`, giving non-holomorphic compatible chambers. -/
theorem two_lt_card_rowUniformFinset {p q : ℕ} (hp : 2 ≤ p) :
    2 < (rowUniformFinset p q).card := by
  rw [card_rowUniformFinset]
  exact (pow_one 2).symm ▸ Nat.pow_lt_pow_right (show 1 < 2 by omega) (show 1 < p by omega)

/-- Left (`U(p)`) Cartan coordinate of `∑_{i, j} w_{i, j} ε_{i, j} (e_i - f_j)`. -/
def rootShiftLeft {p q : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) (w : Matrix (Fin p) (Fin (q + 1)) R) : Fin p → R :=
  fun i ↦ ∑ j : Fin (q + 1), chamberSign (P i j) * w i j

/-- Right (`U(q + 1)`) Cartan coordinate of `∑_{i, j} w_{i, j} ε_{i, j} (e_i - f_j)`. -/
def rootShiftRight {p q : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) (w : Matrix (Fin p) (Fin (q + 1)) R) :
    Fin (q + 1) → R := fun j ↦ -∑ i : Fin p, chamberSign (P i j) * w i j

/-- `rootShiftLeft P` is additive in the multiplicity matrix `w`. -/
theorem rootShiftLeft_add {p q : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) (w₁ w₂ : Matrix (Fin p) (Fin (q + 1)) R) :
    rootShiftLeft P (w₁ + w₂) = rootShiftLeft P w₁ + rootShiftLeft P w₂ := funext fun i ↦ by
  dsimp [rootShiftLeft]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ mul_add (chamberSign (P i j)) (w₁ i j) (w₂ i j)

/-- `rootShiftRight P` is additive in the multiplicity matrix `w`. -/
theorem rootShiftRight_add {p q : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) (w₁ w₂ : Matrix (Fin p) (Fin (q + 1)) R) :
    rootShiftRight P (w₁ + w₂) = rootShiftRight P w₁ + rootShiftRight P w₂ := funext fun j ↦ by
  dsimp [rootShiftRight]
  rw [← neg_add, ← Finset.sum_add_distrib]
  exact congrArg Neg.neg
    (Finset.sum_congr rfl fun i _ ↦ mul_add (chamberSign (P i j)) (w₁ i j) (w₂ i j))

/-- Combined `K = U(p) × U(q + 1)` noncompact root combination `rootShiftPair P w`. -/
def rootShiftPair {p q : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) (w : Matrix (Fin p) (Fin (q + 1)) R) :
    (Fin p → R) × (Fin (q + 1) → R) := (rootShiftLeft P w, rootShiftRight P w)

/-- Central charge conservation: total coordinate sum of `rootShiftPair P w` is `0`. -/
theorem sum_rootShiftPair_eq_zero {p q : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) (w : Matrix (Fin p) (Fin (q + 1)) R) :
    (∑ i : Fin p, (rootShiftPair P w).1 i) +
      (∑ j : Fin (q + 1), (rootShiftPair P w).2 j) = 0 := by
  dsimp [rootShiftPair, rootShiftLeft, rootShiftRight]
  rw [Finset.sum_neg_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact add_neg_cancel _

/-- Kobayashi's asymptotic `K`-support cone `AS_K(π_λ) ⊆ C_+(K)` generated by noncompact roots. -/
def asymptoticKCone (R : Type*) [CommRing R] [LinearOrder R] {p q : ℕ}
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) : Set ((Fin p → R) × (Fin (q + 1) → R)) :=
  { v | ∃ w : Matrix (Fin p) (Fin (q + 1)) R,
      (∀ i : Fin p, ∀ j : Fin (q + 1), 0 ≤ w i j) ∧ dominantRep (rootShiftPair P w) = v }

/-- The zero weight belongs to `asymptoticKCone R P`. -/
theorem zero_mem_asymptoticKCone (R : Type*) [CommRing R] [LinearOrder R] {p q : ℕ}
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) :
    (0 : (Fin p → R) × (Fin (q + 1) → R)) ∈ asymptoticKCone R P := by
  refine ⟨0, fun _ _ ↦ le_rfl, ?_⟩
  rw [show rootShiftPair P (0 : Matrix (Fin p) (Fin (q + 1)) R) = 0 from
    Prod.ext (funext fun _ ↦ by simp [rootShiftPair, rootShiftLeft])
      (funext fun _ ↦ by simp [rootShiftPair, rootShiftRight])]
  exact dominantRep_eq_self ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩

/-- Every element of `asymptoticKCone R P` lies in the dominant `K`-chamber `C_+(K)`. -/
theorem isDominantK_of_asymptoticKCone {R : Type*} [CommRing R] [LinearOrder R] {p q : ℕ}
    {P : Matrix (Fin p) (Fin (q + 1)) Bool} {v : (Fin p → R) × (Fin (q + 1) → R)} :
    v ∈ asymptoticKCone R P → IsDominantK v :=
  fun ⟨w, _, hw⟩ ↦ hw ▸ isDominantK_dominantRep (rootShiftPair P w)

/-- Every element of `asymptoticKCone R P` satisfies total charge conservation. -/
theorem sum_eq_zero_of_asymptoticKCone {R : Type*} [CommRing R] [LinearOrder R] {p q : ℕ}
    {P : Matrix (Fin p) (Fin (q + 1)) Bool} {v : (Fin p → R) × (Fin (q + 1) → R)} :
    v ∈ asymptoticKCone R P → (∑ i : Fin p, v.1 i) + (∑ j : Fin (q + 1), v.2 j) = 0 :=
  fun ⟨w, _, hw⟩ ↦ hw ▸ (sum_dominantRep_eq (rootShiftPair P w)).trans
    (sum_rootShiftPair_eq_zero P w)

/-- `asymptoticKCone R P` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_asymptoticKCone {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool} {c : R} (hc : 0 ≤ c)
    {v : (Fin p → R) × (Fin (q + 1) → R)} (hv : v ∈ asymptoticKCone R P) :
    c • v ∈ asymptoticKCone R P := by
  rcases hv with ⟨w, hw, rfl⟩
  refine ⟨c • w, fun i j ↦ mul_nonneg hc (hw i j), ?_⟩
  have h1 : rootShiftLeft P (c • w) = c • rootShiftLeft P w := funext fun i ↦ by
    dsimp [rootShiftLeft]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : rootShiftRight P (c • w) = c • rootShiftRight P w := funext fun j ↦ by
    dsimp [rootShiftRight]
    rw [show (∑ i : Fin p, chamberSign (P i j) * (c * w i j)) =
      c * ∑ i : Fin p, chamberSign (P i j) * w i j by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, mul_neg]
  rw [show rootShiftPair P (c • w) = c • rootShiftPair P w from Prod.ext h1 h2,
    dominantRep_smul_nonneg hc]

end ChamberCones

section KobayashiEquivalence

/-- Discrete-series Blattner chamber specification for `G = U(p, q + 1)`. -/
structure BlattnerChart (p q : ℕ) where
  /-- Noncompact positive root polarity `ε_{i, j} ∈ {-1, +1}` on `e_i - f_j`. -/
  polarity : Matrix (Fin p) (Fin (q + 1)) Bool
  /-- `U(p)`-component of the minimal `K`-type (Blattner parameter). -/
  blattnerLeft : Fin p → ℤ
  /-- `U(q + 1)`-component of the minimal `K`-type (Blattner parameter). -/
  blattnerRight : Fin (q + 1) → ℤ

/-- Entrywise cast of a natural-number multiplicity matrix into a semiring `R`. -/
def natMatrixCast (R : Type*) [Semiring R] {p q : ℕ}
    (n : Matrix (Fin p) (Fin (q + 1)) ℕ) : Matrix (Fin p) (Fin (q + 1)) R := fun i j ↦ (n i j : R)

/-- `natMatrixCast R` preserves matrix addition. -/
theorem natMatrixCast_add (R : Type*) [Semiring R] {p q : ℕ}
    (n₁ n₂ : Matrix (Fin p) (Fin (q + 1)) ℕ) :
    natMatrixCast R (n₁ + n₂) = natMatrixCast R n₁ + natMatrixCast R n₂ :=
  Matrix.ext fun i j ↦ Nat.cast_add (n₁ i j) (n₂ i j)

/-- Under row-uniformity, `(rootShiftLeft P (natMatrixCast ℤ n) i).natAbs = ∑ j, n i j`. -/
theorem natAbs_rootShiftLeft_rowUniform {p q : ℕ}
    {P : Matrix (Fin p) (Fin (q + 1)) Bool} (hP : IsRowUniform P)
    (n : Matrix (Fin p) (Fin (q + 1)) ℕ) (i : Fin p) :
    (rootShiftLeft P (natMatrixCast ℤ n) i).natAbs = ∑ j : Fin (q + 1), n i j := by
  have hrow : rootShiftLeft P (natMatrixCast ℤ n) i =
      chamberSign (P i 0) * ((∑ j : Fin (q + 1), n i j : ℕ) : ℤ) := by
    dsimp [rootShiftLeft, natMatrixCast]
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hP i j 0]
  exact hrow ▸ natAbs_chamberSign_mul (P i 0) (∑ j : Fin (q + 1), n i j)

/-- Unsorted Blattner weight `(blattnerLeft, blattnerRight) + rootShiftPair` for `n`. -/
def rawBlattnerWeight {p q : ℕ} (C : BlattnerChart p q)
    (n : Matrix (Fin p) (Fin (q + 1)) ℕ) : (Fin p → ℤ) × (Fin (q + 1) → ℤ) :=
  (C.blattnerLeft + rootShiftLeft C.polarity (natMatrixCast ℤ n),
    C.blattnerRight + rootShiftRight C.polarity (natMatrixCast ℤ n))

/-- Dominant `K`-type generated by `n`, sorting `rawBlattnerWeight C n` into `C_+(K)`. -/
def blattnerKType {p q : ℕ} (C : BlattnerChart p q)
    (n : Matrix (Fin p) (Fin (q + 1)) ℕ) : (Fin p → ℤ) × (Fin (q + 1) → ℤ) :=
  dominantRep (rawBlattnerWeight C n)

/-- Every `blattnerKType C n` lies in the dominant `K`-chamber. -/
theorem isDominantK_blattnerKType {p q : ℕ} (C : BlattnerChart p q)
    (n : Matrix (Fin p) (Fin (q + 1)) ℕ) : IsDominantK (blattnerKType C n) :=
  isDominantK_dominantRep (rawBlattnerWeight C n)

/-- Total central charge conservation for `rawBlattnerWeight C n`. -/
theorem sum_rawBlattnerWeight_eq {p q : ℕ} (C : BlattnerChart p q)
    (n : Matrix (Fin p) (Fin (q + 1)) ℕ) :
    (∑ i : Fin p, (rawBlattnerWeight C n).1 i) +
        (∑ j : Fin (q + 1), (rawBlattnerWeight C n).2 j) =
      (∑ i : Fin p, C.blattnerLeft i) + (∑ j : Fin (q + 1), C.blattnerRight j) := by
  dsimp [rawBlattnerWeight]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hz := sum_rootShiftPair_eq_zero C.polarity (natMatrixCast ℤ n)
  dsimp [rootShiftPair] at hz
  linarith

/-- Total central charge conservation for `blattnerKType C n`. -/
theorem sum_blattnerKType_eq {p q : ℕ} (C : BlattnerChart p q)
    (n : Matrix (Fin p) (Fin (q + 1)) ℕ) :
    (∑ i : Fin p, (blattnerKType C n).1 i) +
        (∑ j : Fin (q + 1), (blattnerKType C n).2 j) =
      (∑ i : Fin p, C.blattnerLeft i) + (∑ j : Fin (q + 1), C.blattnerRight j) :=
  (sum_dominantRep_eq (rawBlattnerWeight C n)).trans (sum_rawBlattnerWeight_eq C n)

/-- Total noncompact root multiplicity `∑_{i, j} n_{i, j}` of a Blattner multi-index `n`. -/
def paramDegree {p q : ℕ} (n : Matrix (Fin p) (Fin (q + 1)) ℕ) : ℕ :=
  ∑ i : Fin p, ∑ j : Fin (q + 1), n i j

/-- Explicit finite box of `p × (q + 1)` natural-number matrices bounded entrywise by `B`. -/
def boundedParamFinset (p q B : ℕ) : Finset (Matrix (Fin p) (Fin (q + 1)) ℕ) :=
  (Fintype.piFinset fun _ : Fin p ↦
    Fintype.piFinset fun _ : Fin (q + 1) ↦ Finset.range (B + 1)).map Matrix.of.toEmbedding

/-- Membership in `boundedParamFinset p q B` is equivalent to `∀ i j, n i j ≤ B`. -/
@[scoped simp]
theorem mem_boundedParamFinset_iff {p q B : ℕ} {n : Matrix (Fin p) (Fin (q + 1)) ℕ} :
    n ∈ boundedParamFinset p q B ↔ ∀ i : Fin p, ∀ j : Fin (q + 1), n i j ≤ B := by
  rw [boundedParamFinset, Finset.mem_map]
  refine ⟨fun ⟨f, hf, hfn⟩ i j ↦ ?_, fun hn ↦ ⟨fun i j ↦ n i j, ?_, rfl⟩⟩
  · have hfi := Fintype.mem_piFinset.mp hf i
    exact hfn ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hfi j))
  · exact Fintype.mem_piFinset.mpr fun i ↦ Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hn i j))

/-- Exact cardinality `(B + 1) ^ (p * (q + 1))` of `boundedParamFinset p q B`. -/
theorem card_boundedParamFinset (p q B : ℕ) :
    (boundedParamFinset p q B).card = (B + 1) ^ (p * (q + 1)) := by
  rw [boundedParamFinset, Finset.card_map, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.card_range, ← pow_mul, mul_comm]

/-- Subgroup branching slice pairing `chart : BlattnerChart p q` with `(subLeft, subRight)`. -/
structure BranchingSlice (p q : ℕ) where
  /-- Ambient `U(p, q + 1)` Blattner chamber chart. -/
  chart : BlattnerChart p q
  /-- Target `U(p)`-weight component on `K_H`. -/
  subLeft : Fin p → ℤ
  /-- Target `U(q)`-weight component on `K_H`. -/
  subRight : Fin q → ℤ

/-- Explicit `L¹`-degree upper bound on Blattner multi-indices in a row-uniform slice `S`. -/
def sliceDegreeBound {p q : ℕ} (S : BranchingSlice p q) : ℕ :=
  (∑ i : Fin p, (S.subLeft i).natAbs) + (∑ i : Fin p, (S.chart.blattnerLeft i).natAbs)

/-- Explicit finite cardinality upper bound on both parameter and `K`-type fibers of `S`. -/
def sliceCardBound {p q : ℕ} (S : BranchingSlice p q) : ℕ :=
  (sliceDegreeBound S + 1) ^ (p * (q + 1))

/-- Multi-index fiber of `n` whose `blattnerKType` branches to `(S.subLeft, S.subRight)`. -/
def sliceParamFiber {p q : ℕ} (S : BranchingSlice p q) : Set (Matrix (Fin p) (Fin (q + 1)) ℕ) :=
  { n | BranchesToKH (blattnerKType S.chart n) (S.subLeft, S.subRight) }

/-- Fiber of dominant `K`-types of `S.chart` that branch to `(S.subLeft, S.subRight)`. -/
def sliceKTypeFiber {p q : ℕ} (S : BranchingSlice p q) : Set ((Fin p → ℤ) × (Fin (q + 1) → ℤ)) :=
  { w | (∃ n, blattnerKType S.chart n = w) ∧ BranchesToKH w (S.subLeft, S.subRight) }

/-- `sliceKTypeFiber S` is the image of `sliceParamFiber S` under `blattnerKType S.chart`. -/
theorem image_sliceParamFiber_eq {p q : ℕ} (S : BranchingSlice p q) :
    blattnerKType S.chart '' sliceParamFiber S = sliceKTypeFiber S := by
  ext w
  exact ⟨by rintro ⟨n, hn, rfl⟩
            exact ⟨⟨n, rfl⟩, hn⟩,
         by rintro ⟨⟨n, rfl⟩, hn⟩
            exact ⟨n, hn, rfl⟩⟩

/-- Any inhabited `sliceKTypeFiber S` forces `(S.subLeft, S.subRight)` to be `K_H`-dominant. -/
theorem isDominantKH_of_sliceKTypeFiber {p q : ℕ} {S : BranchingSlice p q}
    {w : (Fin p → ℤ) × (Fin (q + 1) → ℤ)} (hw : w ∈ sliceKTypeFiber S) :
    w.1 = S.subLeft ∧ TauCeti.Interlaces w.2 S.subRight ∧
      IsDominantKH (S.subLeft, S.subRight) := by
  rcases hw with ⟨⟨n, rfl⟩, hb⟩
  exact ⟨hb.1, hb.2, isDominantKH_of_branchesToKH (isDominantK_blattnerKType S.chart n) hb⟩

/-- Dominant minimal `K`-type interlacing `η` belongs to `sliceKTypeFiber` via `n = 0`. -/
theorem minKType_mem_sliceKTypeFiber {p q : ℕ} {C : BlattnerChart p q} {η : Fin q → ℤ}
    (hdom : IsDominantK (C.blattnerLeft, C.blattnerRight))
    (hint : TauCeti.Interlaces C.blattnerRight η) :
    (C.blattnerLeft, C.blattnerRight) ∈ sliceKTypeFiber ⟨C, C.blattnerLeft, η⟩ := by
  have hraw : rawBlattnerWeight C 0 = (C.blattnerLeft, C.blattnerRight) :=
    Prod.ext (funext fun _ ↦ by simp [rawBlattnerWeight, rootShiftLeft, natMatrixCast])
      (funext fun _ ↦ by simp [rawBlattnerWeight, rootShiftRight, natMatrixCast])
  refine ⟨⟨0, ?_⟩, rfl, hint⟩
  change dominantRep (rawBlattnerWeight C 0) = (C.blattnerLeft, C.blattnerRight)
  rw [hraw]
  exact dominantRep_eq_self hdom

private def singleEntry {p q : ℕ} {α : Type*} [Zero α]
    (i₀ : Fin p) (j₀ : Fin (q + 1)) (c : α) : Matrix (Fin p) (Fin (q + 1)) α :=
  fun i j ↦ if i = i₀ ∧ j = j₀ then c else 0

private def pairedStep {p q : ℕ} {α : Type*} [AddMonoid α]
    (i₀ : Fin p) (j₁ j₂ : Fin (q + 1)) (c : α) : Matrix (Fin p) (Fin (q + 1)) α :=
  singleEntry i₀ j₁ c + singleEntry i₀ j₂ c

private theorem singleEntry_nonneg {p q : ℕ} {R : Type*} [Zero R] [Preorder R]
    {i₀ i : Fin p} {j₀ j : Fin (q + 1)} {c : R} (hc : 0 ≤ c) :
    0 ≤ singleEntry i₀ j₀ c i j :=
  if h : i = i₀ ∧ j = j₀ then by simp [singleEntry, h, hc] else by simp [singleEntry, h]

private theorem natMatrixCast_pairedStep {p q : ℕ} (i₀ : Fin p) (j₁ j₂ : Fin (q + 1)) (m : ℕ) :
    natMatrixCast ℤ (pairedStep i₀ j₁ j₂ m) = pairedStep i₀ j₁ j₂ (m : ℤ) :=
  Matrix.ext fun i j ↦ by
    change ((singleEntry i₀ j₁ m i j + singleEntry i₀ j₂ m i j : ℕ) : ℤ) =
      singleEntry i₀ j₁ (m : ℤ) i j + singleEntry i₀ j₂ (m : ℤ) i j
    simp [singleEntry, apply_ite Nat.cast]

private theorem rootShiftLeft_singleEntry {p q : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) (i₀ : Fin p) (j₀ : Fin (q + 1)) (c : R) (i : Fin p) :
    rootShiftLeft P (singleEntry i₀ j₀ c) i =
      if i = i₀ then chamberSign (P i₀ j₀) * c else 0 := by
  dsimp [rootShiftLeft, singleEntry]
  by_cases hi : i = i₀
  · subst hi
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
      (fun hj0 ↦ False.elim (hj0 (Finset.mem_univ j₀)))]
    simp
  · simp [hi]

private theorem rootShiftRight_singleEntry {p q : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin p) (Fin (q + 1)) Bool) (i₀ : Fin p) (j₀ : Fin (q + 1)) (c : R)
    (j : Fin (q + 1)) :
    rootShiftRight P (singleEntry i₀ j₀ c) j =
      if j = j₀ then -(chamberSign (P i₀ j₀) * c) else 0 := by
  dsimp [rootShiftRight, singleEntry]
  by_cases hj : j = j₀
  · subst hj
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi])
      (fun hi0 ↦ False.elim (hi0 (Finset.mem_univ i₀)))]
    simp
  · simp [hj]

private theorem rootShiftLeft_pairedStep_eq_zero {p q : ℕ} {R : Type*} [CommRing R]
    {P : Matrix (Fin p) (Fin (q + 1)) Bool} {i₀ : Fin p} {j₁ j₂ : Fin (q + 1)}
    (hpos : P i₀ j₁ = false) (hneg : P i₀ j₂ = true) (c : R) :
    rootShiftLeft P (pairedStep i₀ j₁ j₂ c) = 0 := by
  rw [pairedStep, rootShiftLeft_add]
  funext i
  change rootShiftLeft P (singleEntry i₀ j₁ c) i + rootShiftLeft P (singleEntry i₀ j₂ c) i = 0
  rw [rootShiftLeft_singleEntry, rootShiftLeft_singleEntry]
  exact if hi : i = i₀ then by simp [hi, hpos, hneg, chamberSign] else by simp [hi]

private theorem rootShiftRight_pairedStep_apply {p q : ℕ} {R : Type*} [CommRing R]
    {P : Matrix (Fin p) (Fin (q + 1)) Bool} {i₀ : Fin p} {j₁ j₂ : Fin (q + 1)}
    (hne : j₁ ≠ j₂) (hpos : P i₀ j₁ = false) (hneg : P i₀ j₂ = true) (c : R) (j : Fin (q + 1)) :
    rootShiftRight P (pairedStep i₀ j₁ j₂ c) j =
      if j = j₁ then c else if j = j₂ then -c else 0 := by
  have hadd := congrFun (rootShiftRight_add P (singleEntry i₀ j₁ c) (singleEntry i₀ j₂ c)) j
  change rootShiftRight P (pairedStep i₀ j₁ j₂ c) j =
    rootShiftRight P (singleEntry i₀ j₁ c) j + rootShiftRight P (singleEntry i₀ j₂ c) j at hadd
  rw [hadd, rootShiftRight_singleEntry, rootShiftRight_singleEntry]
  exact if hj1 : j = j₁ then by simp [hj1, hne, hpos, chamberSign]
    else if hj2 : j = j₂ then by simp [hj2, hne.symm, hneg, chamberSign]
    else by simp [hj1, hj2]

private theorem exists_mixed_row_pair {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool}
    (hnot : ¬ IsRowUniform P) :
    ∃ (i₀ : Fin p) (j₁ j₂ : Fin (q + 1)), j₁ ≠ j₂ ∧ P i₀ j₁ = false ∧ P i₀ j₂ = true := by
  unfold IsRowUniform at hnot
  push Not at hnot
  rcases hnot with ⟨i₀, a, b, hne_val⟩
  have hne_idx : a ≠ b := fun h ↦ hne_val (congrArg (P i₀) h)
  cases h1 : P i₀ a
  · cases h2 : P i₀ b
    · exact False.elim (hne_val (h1.trans h2.symm))
    · exact ⟨i₀, a, b, hne_idx, h1, h2⟩
  · cases h2 : P i₀ b
    · exact ⟨i₀, b, a, hne_idx.symm, h2, h1⟩
    · exact False.elim (hne_val (h1.trans h2.symm))

private theorem exists_perm_sending_pair {n : ℕ}
    {a₁ a₂ b₁ b₂ : Fin n} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm (Fin n), σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap a₁ b₁
  refine ⟨τ₁.trans (Equiv.swap (τ₁ a₂) b₂), ?_, Equiv.swap_apply_left (τ₁ a₂) b₂⟩
  change Equiv.swap (τ₁ a₂) b₂ (τ₁ a₁) = b₁
  have ht1 : τ₁ a₁ = b₁ := Equiv.swap_apply_left a₁ b₁
  rw [ht1]
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (τ₁.injective (ht1.trans h))) hb

/-- Forward direction of Kobayashi's criterion: row-uniformity implies
`asymptoticKCone R P ∩ subgroupNullCone R p q = {0}` over any strict ordered commutative ring. -/
theorem asymptoticInter_of_rowUniform (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool} (hP : IsRowUniform P) :
    asymptoticKCone R P ∩ subgroupNullCone R p q = {0} := by
  apply Set.Subset.antisymm
  · rintro v ⟨⟨w, hw, rfl⟩, hvN⟩
    have hshift1 : ∀ i : Fin p, rootShiftLeft P w i = 0 := fun i ↦ by
      let σ₁ := Tuple.sortDesc (rootShiftPair P w).1
      have hcomp := congrFun hvN.1 (σ₁.symm i)
      change (rootShiftLeft P w) (σ₁ (σ₁.symm i)) = 0 at hcomp
      rwa [Equiv.apply_symm_apply] at hcomp
    have hw_zero : w = 0 := Matrix.ext fun i j ↦ by
      have hrow : chamberSign (P i 0) * (∑ k : Fin (q + 1), w i k) = 0 := by
        rw [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun k _ ↦ by rw [hP i k 0]).trans (hshift1 i)
      have hsum0 : (∑ k : Fin (q + 1), w i k) = 0 := by
        have hsq := congrArg ((chamberSign (P i 0) : R) * ·) hrow
        rwa [← mul_assoc, chamberSign_mul_self, one_mul, mul_zero] at hsq
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw i k).mp hsum0 j (Finset.mem_univ j)
    rw [hw_zero, show rootShiftPair P (0 : Matrix (Fin p) (Fin (q + 1)) R) = 0 from
      Prod.ext (funext fun _ ↦ by simp [rootShiftPair, rootShiftLeft])
        (funext fun _ ↦ by simp [rootShiftPair, rootShiftRight])]
    exact Set.mem_singleton_iff.mpr (dominantRep_eq_self ⟨fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩)
  · intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    exact ⟨zero_mem_asymptoticKCone R P, zero_mem_subgroupNullCone R p q⟩

private theorem exists_nonzero_coneInter_of_not_rowUniform (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool} (hnot : ¬ IsRowUniform P) :
    ∃ v : (Fin p → R) × (Fin (q + 1) → R),
      v ≠ 0 ∧ v ∈ asymptoticKCone R P ∩ subgroupNullCone R p q := by
  obtain ⟨i₀, j₁, j₂, hne, hpos, hneg⟩ := exists_mixed_row_pair hnot
  have h0last : (0 : Fin (q + 1)) ≠ Fin.last q := fun h0l ↦ by
    have hq0 : q = 0 := (congrArg Fin.val h0l).symm
    exact hne (Fin.ext (by omega))
  obtain ⟨σ, hσ0, hσl⟩ := exists_perm_sending_pair h0last hne
  let w : Matrix (Fin p) (Fin (q + 1)) R := pairedStep i₀ j₁ j₂ 1
  let ζ : Fin (q + 1) → R := rootShiftRight P w ∘ σ
  have hζ0 : ζ 0 = 1 := by
    change rootShiftRight P w (σ 0) = 1
    rw [hσ0, rootShiftRight_pairedStep_apply hne hpos hneg 1 j₁]
    simp
  have hζl : ζ (Fin.last q) = -1 := by
    change rootShiftRight P w (σ (Fin.last q)) = -1
    rw [hσl, rootShiftRight_pairedStep_apply hne hpos hneg 1 j₂]
    simp [hne.symm]
  have hζ_mid : ∀ j : Fin (q + 1), j ≠ 0 → j ≠ Fin.last q → ζ j = 0 := fun j hj0 hjl ↦ by
    change rootShiftRight P w (σ j) = 0
    rw [rootShiftRight_pairedStep_apply hne hpos hneg 1 (σ j)]
    simp [show σ j ≠ j₁ from fun h ↦ hj0 (σ.injective (h.trans hσ0.symm)),
      show σ j ≠ j₂ from fun h ↦ hjl (σ.injective (h.trans hσl.symm))]
  have hvN : ((0 : Fin p → R), ζ) ∈ subgroupNullCone R p q := by
    refine ⟨rfl, fun r ↦ ⟨?_, ?_⟩⟩
    · change ζ r.succ ≤ 0
      by_cases hrl : r.succ = Fin.last q
      · rw [hrl, hζl]
        linarith [zero_le_one (α := R)]
      · rw [hζ_mid r.succ (Fin.succ_ne_zero r) hrl]
    · change 0 ≤ ζ r.castSucc
      by_cases hr0 : r.castSucc = (0 : Fin (q + 1))
      · rw [hr0, hζ0]
        exact zero_le_one
      · rw [hζ_mid r.castSucc hr0 (Fin.castSucc_ne_last r)]
  have hrep : dominantRep (rootShiftPair P w) = (0, ζ) := by
    calc
      dominantRep (rootShiftPair P w) = dominantRep (0, rootShiftRight P w) := by
        rw [rootShiftPair, rootShiftLeft_pairedStep_eq_zero hpos hneg 1]
      _ = dominantRep ((0 : Fin p → R) ∘ Equiv.refl (Fin p), rootShiftRight P w ∘ σ) :=
        (dominantRep_comp_perm (0, rootShiftRight P w) (Equiv.refl (Fin p)) σ).symm
      _ = (0, ζ) := dominantRep_eq_self (isDominantK_of_subgroupNullCone hvN)
  have hne0 : ((0 : Fin p → R), ζ) ≠ 0 := fun hzero ↦ by
    have h0 : ζ 0 = 0 := congrFun (congrArg Prod.snd hzero) 0
    exact one_ne_zero (hζ0.symm.trans h0)
  exact ⟨(0, ζ), hne0,
    ⟨w, fun _ _ ↦ add_nonneg (singleEntry_nonneg zero_le_one) (singleEntry_nonneg zero_le_one),
      hrep⟩, hvN⟩

/-- Equivalence between `IsRowUniform P` and trivial intersection of `asymptoticKCone`. -/
theorem isRowUniform_iff_coneInter (R : Type*)
    [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool} :
    IsRowUniform P ↔ asymptoticKCone R P ∩ subgroupNullCone R p q = {0} :=
  ⟨asymptoticInter_of_rowUniform R, fun hinter ↦ by
    by_contra hnot
    obtain ⟨v, hv_ne, hv_mem⟩ := exists_nonzero_coneInter_of_not_rowUniform R hnot
    exact hv_ne (Set.mem_singleton_iff.mp (hinter ▸ hv_mem))⟩

/-- Real topological asymptotic-cone equivalence via `asymptoticCone ℝ (realGTFiber u)`. -/
theorem isRowUniform_iff_realConeInter {p q : ℕ} {P : Matrix (Fin p) (Fin (q + 1)) Bool}
    {u : (Fin p → ℝ) × (Fin q → ℝ)} (hu : Antitone u.2) :
    IsRowUniform P ↔ asymptoticKCone ℝ P ∩ asymptoticCone ℝ (realGTFiber u) = {0} :=
  asymptoticCone_realGTFiber hu ▸ isRowUniform_iff_coneInter ℝ

/-- Explicit total-multiplicity bound for row-uniform chambers. -/
theorem paramDegree_le_of_rowUniform {p q : ℕ} {S : BranchingSlice p q}
    (hP : IsRowUniform S.chart.polarity) {n : Matrix (Fin p) (Fin (q + 1)) ℕ}
    (hn : n ∈ sliceParamFiber S) : paramDegree n ≤ sliceDegreeBound S := by
  let σ₁ := Tuple.sortDesc (rawBlattnerWeight S.chart n).1
  have hpt : ∀ i : Fin p, ∑ j : Fin (q + 1), n i j ≤
      (S.subLeft (σ₁.symm i)).natAbs + (S.chart.blattnerLeft i).natAbs := fun i ↦ by
    have hval := congrFun hn.1 (σ₁.symm i)
    change (S.chart.blattnerLeft +
        rootShiftLeft S.chart.polarity (natMatrixCast ℤ n)) (σ₁ (σ₁.symm i)) =
      S.subLeft (σ₁.symm i) at hval
    rw [Equiv.apply_symm_apply] at hval
    have hval' : S.chart.blattnerLeft i +
        rootShiftLeft S.chart.polarity (natMatrixCast ℤ n) i = S.subLeft (σ₁.symm i) := hval
    rw [← natAbs_rootShiftLeft_rowUniform hP n i, show rootShiftLeft S.chart.polarity
      (natMatrixCast ℤ n) i = S.subLeft (σ₁.symm i) - S.chart.blattnerLeft i by linarith]
    exact Int.natAbs_sub_le (S.subLeft (σ₁.symm i)) (S.chart.blattnerLeft i)
  calc
    paramDegree n ≤
        ∑ i : Fin p, ((S.subLeft (σ₁.symm i)).natAbs + (S.chart.blattnerLeft i).natAbs) :=
      Finset.sum_le_sum fun i _ ↦ hpt i
    _ = (∑ i : Fin p, (S.subLeft (σ₁.symm i)).natAbs) +
          (∑ i : Fin p, (S.chart.blattnerLeft i).natAbs) := Finset.sum_add_distrib
    _ = sliceDegreeBound S := by
      dsimp [sliceDegreeBound]
      rw [Equiv.sum_comp σ₁.symm (fun i ↦ (S.subLeft i).natAbs)]

/-- Under row-uniformity, `sliceParamFiber S ⊆ boundedParamFinset p q (sliceDegreeBound S)`. -/
theorem sliceParamFiber_subset_bounded {p q : ℕ} {S : BranchingSlice p q}
    (hP : IsRowUniform S.chart.polarity) :
    sliceParamFiber S ⊆ (boundedParamFinset p q (sliceDegreeBound S) : Set _) := fun n hn ↦ by
  rw [Finset.mem_coe, mem_boundedParamFinset_iff]
  refine fun i j ↦ ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans ?_
    ).trans (paramDegree_le_of_rowUniform hP hn)
  exact Finset.single_le_sum (f := fun x : Fin p ↦ ∑ k : Fin (q + 1), n x k)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- Under row-uniformity, the Blattner multi-index fiber `sliceParamFiber S` is finite. -/
theorem finite_sliceParamFiber {p q : ℕ} {S : BranchingSlice p q}
    (hP : IsRowUniform S.chart.polarity) : (sliceParamFiber S).Finite :=
  (boundedParamFinset p q (sliceDegreeBound S)).finite_toSet.subset
    (sliceParamFiber_subset_bounded hP)

/-- Explicit cardinality bound on `sliceParamFiber S` under row-uniformity. -/
theorem ncard_sliceParamFiber_le {p q : ℕ} {S : BranchingSlice p q}
    (hP : IsRowUniform S.chart.polarity) : (sliceParamFiber S).ncard ≤ sliceCardBound S :=
  (Set.ncard_le_ncard (sliceParamFiber_subset_bounded hP)
      (boundedParamFinset p q (sliceDegreeBound S)).finite_toSet).trans
    ((Set.ncard_coe_finset _).trans (card_boundedParamFinset p q (sliceDegreeBound S))).le

/-- Under row-uniformity, the dominant `K`-type fiber `sliceKTypeFiber S` is finite. -/
theorem finite_sliceKTypeFiber {p q : ℕ} {S : BranchingSlice p q}
    (hP : IsRowUniform S.chart.polarity) : (sliceKTypeFiber S).Finite :=
  image_sliceParamFiber_eq S ▸ (finite_sliceParamFiber hP).image (blattnerKType S.chart)

/-- Explicit cardinality bound on `sliceKTypeFiber S` under row-uniformity. -/
theorem ncard_sliceKTypeFiber_le {p q : ℕ} {S : BranchingSlice p q}
    (hP : IsRowUniform S.chart.polarity) : (sliceKTypeFiber S).ncard ≤ sliceCardBound S :=
  image_sliceParamFiber_eq S ▸
    (Set.ncard_image_le (finite_sliceParamFiber hP)).trans (ncard_sliceParamFiber_le hP)

private theorem antitone_endDelta {q : ℕ} (k : ℕ) :
    Antitone (fun s : Fin (q + 1) ↦
      if s = 0 then (k : ℤ) else if s = Fin.last q then -(k : ℤ) else 0) :=
  Fin.antitone_iff_succ_le.mpr fun r ↦ by
    simp only [Fin.succ_ne_zero r, Fin.castSucc_ne_last r, ↓reduceIte]
    split_ifs
    · omega
    · omega
    · omega
    · omega

private theorem exists_infinite_slice_of_not_rowUniform {p q : ℕ} {C : BlattnerChart p q}
    (hnot : ¬ IsRowUniform C.polarity) :
    ∃ u : (Fin p → ℤ) × (Fin q → ℤ), ∃ seq : ℕ → Matrix (Fin p) (Fin (q + 1)) ℕ,
      Function.Injective (fun k ↦ blattnerKType C (seq k)) ∧
        ∀ k : ℕ, blattnerKType C (seq k) ∈ sliceKTypeFiber ⟨C, u.1, u.2⟩ := by
  obtain ⟨i₀, j₁, j₂, hne, hpos, hneg⟩ := exists_mixed_row_pair hnot
  let B : ℕ := ∑ j : Fin (q + 1), (C.blattnerRight j).natAbs
  let M₀ : ℕ := 1 + 2 * B
  let v : ℕ → Fin (q + 1) → ℤ := fun m ↦ (rawBlattnerWeight C (pairedStep i₀ j₁ j₂ m)).2
  have hv_apply : ∀ (m : ℕ) (j : Fin (q + 1)), v m j = C.blattnerRight j +
      (if j = j₁ then (m : ℤ) else if j = j₂ then -(m : ℤ) else 0) := fun m j ↦ by
    dsimp [v, rawBlattnerWeight]
    rw [natMatrixCast_pairedStep, rootShiftRight_pairedStep_apply hne hpos hneg (m : ℤ) j]
  have habs_le : ∀ j : Fin (q + 1), (C.blattnerRight j).natAbs ≤ B := fun j ↦
    Finset.single_le_sum (f := fun x : Fin (q + 1) ↦ (C.blattnerRight x).natAbs)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  let τ₀ := Tuple.sortDesc (v M₀)
  have hτ_top : τ₀ 0 = j₁ := by
    by_contra htop_ne
    have h := Tuple.antitone_sortDesc (v M₀) (Fin.zero_le (τ₀.symm j₁))
    change v M₀ (τ₀ (τ₀.symm j₁)) ≤ v M₀ (τ₀ 0) at h
    rw [Equiv.apply_symm_apply, hv_apply M₀ j₁, hv_apply M₀ (τ₀ 0)] at h
    have hj1 := habs_le j₁
    have hj2 := habs_le (τ₀ 0)
    simp only [↓reduceIte, htop_ne] at h
    split_ifs at h
    · omega
    · omega
  have hτ_bot : τ₀ (Fin.last q) = j₂ := by
    by_contra hbot_ne
    have h := Tuple.antitone_sortDesc (v M₀) (Fin.le_last (τ₀.symm j₂))
    change v M₀ (τ₀ (Fin.last q)) ≤ v M₀ (τ₀ (τ₀.symm j₂)) at h
    rw [Equiv.apply_symm_apply, hv_apply M₀ j₂, hv_apply M₀ (τ₀ (Fin.last q))] at h
    have hj0 := habs_le j₁
    have hj1 := habs_le j₂
    have hj2 := habs_le (τ₀ (Fin.last q))
    by_cases htop : τ₀ (Fin.last q) = j₁
    · simp only [htop, hne.symm, ↓reduceIte] at h
      omega
    · simp only [htop, hbot_ne, hne.symm, ↓reduceIte] at h
      omega
  have hv_comp : ∀ (k : ℕ) (s : Fin (q + 1)), v (M₀ + k) (τ₀ s) = v M₀ (τ₀ s) +
      (if s = 0 then (k : ℤ) else if s = Fin.last q then -(k : ℤ) else 0) := fun k s ↦ by
    by_cases hs0 : s = 0
    · subst hs0
      rw [hτ_top, hv_apply (M₀ + k) j₁, hv_apply M₀ j₁]
      simp only [↓reduceIte]
      omega
    · by_cases hsl : s = Fin.last q
      · subst hsl
        rw [hτ_bot, hv_apply (M₀ + k) j₂, hv_apply M₀ j₂]
        simp only [hs0, hne.symm, ↓reduceIte]
        omega
      · rw [hv_apply (M₀ + k) (τ₀ s), hv_apply M₀ (τ₀ s)]
        simp [hs0, hsl, show τ₀ s ≠ j₁ from fun h ↦ hs0 (τ₀.injective (h.trans hτ_top.symm)),
          show τ₀ s ≠ j₂ from fun h ↦ hsl (τ₀.injective (h.trans hτ_bot.symm))]
  have hsort_k : ∀ k : ℕ,
      (blattnerKType C (pairedStep i₀ j₁ j₂ (M₀ + k))).2 = v (M₀ + k) ∘ τ₀ := fun k ↦ by
    refine Tuple.unique_antitone (Tuple.antitone_sortDesc (v (M₀ + k))) ?_
    rw [show v (M₀ + k) ∘ τ₀ = (v M₀ ∘ τ₀) +
      fun s ↦ if s = 0 then (k : ℤ) else if s = Fin.last q then -(k : ℤ) else 0 from
      funext (hv_comp k)]
    exact (Tuple.antitone_sortDesc (v M₀)).add (antitone_endDelta k)
  have hleft_k : ∀ k : ℕ, (blattnerKType C (pairedStep i₀ j₁ j₂ (M₀ + k))).1 =
      C.blattnerLeft ∘ Tuple.sortDesc C.blattnerLeft := fun k ↦ by
    have hraw1 : (rawBlattnerWeight C (pairedStep i₀ j₁ j₂ (M₀ + k))).1 = C.blattnerLeft := by
      dsimp [rawBlattnerWeight]
      rw [natMatrixCast_pairedStep, rootShiftLeft_pairedStep_eq_zero hpos hneg ((M₀ + k : ℕ) : ℤ),
        add_zero]
    change (rawBlattnerWeight C (pairedStep i₀ j₁ j₂ (M₀ + k))).1 ∘
        Tuple.sortDesc (rawBlattnerWeight C (pairedStep i₀ j₁ j₂ (M₀ + k))).1 = _
    rw [hraw1]
  refine ⟨(C.blattnerLeft ∘ Tuple.sortDesc C.blattnerLeft, fun r ↦ v M₀ (τ₀ r.castSucc)),
    fun k ↦ pairedStep i₀ j₁ j₂ (M₀ + k), fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩
  · have hk2 := congrFun (congrArg Prod.snd hk) 0
    rw [hsort_k k₁, hsort_k k₂] at hk2
    change v (M₀ + k₁) (τ₀ 0) = v (M₀ + k₂) (τ₀ 0) at hk2
    rw [hv_comp k₁ 0, hv_comp k₂ 0] at hk2
    simp only [↓reduceIte] at hk2
    omega
  · refine ⟨⟨pairedStep i₀ j₁ j₂ (M₀ + k), rfl⟩, hleft_k k,
      TauCeti.interlaces_iff.mpr fun r ↦ ⟨?_, ?_⟩⟩
    · rw [hsort_k k]
      change v M₀ (τ₀ r.castSucc) ≤ v (M₀ + k) (τ₀ r.castSucc)
      rw [hv_comp k r.castSucc]
      simp only [Fin.castSucc_ne_last r, ↓reduceIte]
      split_ifs
      · omega
      · omega
    · rw [hsort_k k]
      change v (M₀ + k) (τ₀ r.succ) ≤ v M₀ (τ₀ r.castSucc)
      rw [hv_comp k r.succ]
      have hstep : v M₀ (τ₀ r.succ) ≤ v M₀ (τ₀ r.castSucc) :=
        Tuple.antitone_sortDesc (v M₀) (Fin.castSucc_le_succ r)
      simp only [Fin.succ_ne_zero r, ↓reduceIte]
      split_ifs
      · omega
      · omega

/-- Kobayashi's finite `K_H`-multiplicity criterion on `K`-types. -/
theorem kobayashi_kTypeFiber_iff {p q : ℕ} (C : BlattnerChart p q) :
    (∀ u : (Fin p → ℤ) × (Fin q → ℤ), (sliceKTypeFiber ⟨C, u.1, u.2⟩).Finite) ↔
      IsRowUniform C.polarity := by
  refine ⟨fun hfin ↦ ?_, fun hP u ↦ finite_sliceKTypeFiber hP⟩
  by_contra hnot
  obtain ⟨u, seq, hinj, hmem⟩ := exists_infinite_slice_of_not_rowUniform hnot
  exact (Set.infinite_of_injective_forall_mem hinj hmem) (hfin u)

/-- Parameter-level counterpart of Kobayashi's criterion on `sliceParamFiber`. -/
theorem kobayashi_paramFiber_iff {p q : ℕ} (C : BlattnerChart p q) :
    (∀ u : (Fin p → ℤ) × (Fin q → ℤ), (sliceParamFiber ⟨C, u.1, u.2⟩).Finite) ↔
      IsRowUniform C.polarity := by
  refine ⟨fun hfin ↦ ?_, fun hP u ↦ finite_sliceParamFiber hP⟩
  rw [← kobayashi_kTypeFiber_iff]
  exact fun u ↦ image_sliceParamFiber_eq ⟨C, u.1, u.2⟩ ▸ (hfin u).image (blattnerKType C)

/-- Kobayashi's asymptotic-cone criterion (*Invent. Math.* 117 Thm. 1.2 & 131 Thm. 4.1). -/
theorem kobayashi_asymptotic_iff (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {p q : ℕ} (C : BlattnerChart p q) :
    (∀ u : (Fin p → ℤ) × (Fin q → ℤ), (sliceKTypeFiber ⟨C, u.1, u.2⟩).Finite) ↔
      asymptoticKCone R C.polarity ∩ subgroupNullCone R p q = {0} := by
  rw [kobayashi_kTypeFiber_iff, isRowUniform_iff_coneInter R]

/-- Real topological formulation of Kobayashi's criterion via `asymptoticCone ℝ`. -/
theorem kobayashi_realAsymptotic_iff {p q : ℕ} (C : BlattnerChart p q)
    {u₀ : (Fin p → ℝ) × (Fin q → ℝ)} (hu₀ : Antitone u₀.2) :
    (∀ u : (Fin p → ℤ) × (Fin q → ℤ), (sliceKTypeFiber ⟨C, u.1, u.2⟩).Finite) ↔
      asymptoticKCone ℝ C.polarity ∩ asymptoticCone ℝ (realGTFiber u₀) = {0} := by
  rw [kobayashi_kTypeFiber_iff, isRowUniform_iff_realConeInter hu₀]

end KobayashiEquivalence

section RealizationsAndSharpness

/-- Closed holomorphic Blattner chart on `U(2, 2) ↓ U(2, 1)` (`(p, q) = (2, 1)`). -/
def holomorphicChart21 : BlattnerChart 2 1 :=
  ⟨fun _ _ ↦ true, fun i ↦ if i.val = 0 then 2 else 1, fun j ↦ if j.val = 0 then -1 else -2⟩

/-- Closed branching slice over `holomorphicChart21` at `K_H`-weight `((3, 1), (-2))`. -/
def holomorphicSlice21 : BranchingSlice 2 1 :=
  ⟨holomorphicChart21, fun i ↦ if i.val = 0 then 3 else 1, fun _ ↦ -2⟩

/-- Non-emptiness and degree bound of `sliceKTypeFiber holomorphicSlice21` via a `(0, 0)` step. -/
theorem holomorphicSlice21_nonempty :
    sliceDegreeBound holomorphicSlice21 = 7 ∧ (sliceKTypeFiber holomorphicSlice21).Nonempty := by
  refine ⟨by decide, ?_⟩
  let n : Matrix (Fin 2) (Fin 2) ℕ := fun i j ↦ if i.val = 0 ∧ j.val = 0 then 1 else 0
  refine ⟨blattnerKType holomorphicChart21 n, ⟨n, rfl⟩, ?_⟩
  have hraw : rawBlattnerWeight holomorphicChart21 n =
      (fun i : Fin 2 ↦ if i.val = 0 then 3 else 1, fun _ : Fin 2 ↦ -2) :=
    Prod.ext (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
      (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  have hkt : blattnerKType holomorphicChart21 n =
      (fun i : Fin 2 ↦ if i.val = 0 then 3 else 1, fun _ : Fin 2 ↦ -2) :=
    hraw ▸ dominantRep_eq_self ⟨by decide, by decide⟩
  rw [hkt, BranchesToKH, TauCeti.interlaces_iff]
  exact ⟨funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩), by decide⟩

/-- Closed holomorphic properties and cardinality bound on `U(2, 2) ↓ U(2, 1)`. -/
theorem holomorphicSlice21_properties :
    IsHolomorphicChamber (BlattnerChart.polarity holomorphicChart21) ∧
      (sliceKTypeFiber holomorphicSlice21).Finite ∧
      (sliceKTypeFiber holomorphicSlice21).Nonempty ∧
      (sliceKTypeFiber holomorphicSlice21).ncard ≤ sliceCardBound holomorphicSlice21 := by
  have hhol : IsHolomorphicChamber (BlattnerChart.polarity holomorphicChart21) := fun _ _ ↦ rfl
  have hru : IsRowUniform holomorphicSlice21.chart.polarity := isRowUniform_of_holomorphic hhol
  exact ⟨hhol, finite_sliceKTypeFiber hru, holomorphicSlice21_nonempty.2,
    ncard_sliceKTypeFiber_le hru⟩

/-- Closed non-holomorphic saddle Blattner chart on `U(2, 3) ↓ U(2, 2)` (`(p, q) = (2, 2)`). -/
def saddleChart22 : BlattnerChart 2 2 :=
  ⟨fun i _ ↦ decide (i.val = 0), fun i ↦ if i.val = 0 then 3 else -2,
    fun j ↦ if j.val = 0 then 2 else if j.val = 1 then 0 else -2⟩

/-- Closed branching slice over `saddleChart22` at `K_H`-weight `((3, -2), (1, -1))`. -/
def saddleSlice22 : BranchingSlice 2 2 :=
  ⟨saddleChart22, saddleChart22.blattnerLeft, fun r ↦ if r.val = 0 then 1 else -1⟩

/-- Closed discrete decomposability and non-emptiness on `U(2, 3) ↓ U(2, 2)`. -/
theorem saddleSlice22_properties :
    IsRowUniform (BlattnerChart.polarity saddleChart22) ∧
      asymptoticKCone ℝ (BlattnerChart.polarity saddleChart22) ∩ subgroupNullCone ℝ 2 2 = {0} ∧
      (sliceKTypeFiber saddleSlice22).Finite ∧ (sliceKTypeFiber saddleSlice22).Nonempty := by
  have hru : IsRowUniform saddleChart22.polarity := fun _ _ _ ↦ rfl
  exact ⟨hru, asymptoticInter_of_rowUniform ℝ hru, finite_sliceKTypeFiber hru,
    ⟨_, minKType_mem_sliceKTypeFiber ⟨by decide, by decide⟩
      (TauCeti.interlaces_iff.mpr (by decide))⟩⟩

/-- Closed antiholomorphic Blattner chart on `U(1, 3) ↓ U(1, 2)` (`(p, q) = (1, 2)`). -/
def antiholomorphicChart12 : BlattnerChart 1 2 :=
  ⟨fun _ _ ↦ false, fun _ ↦ -2, fun j ↦ if j.val = 0 then 2 else if j.val = 1 then 0 else -2⟩

/-- Closed branching slice over `antiholomorphicChart12` at `K_H`-weight `((-2), (1, -1))`. -/
def antiholomorphicSlice12 : BranchingSlice 1 2 :=
  ⟨antiholomorphicChart12, antiholomorphicChart12.blattnerLeft,
    fun r ↦ if r.val = 0 then 1 else -1⟩

/-- Closed antiholomorphic properties, non-emptiness, and bound on `U(1, 3) ↓ U(1, 2)`. -/
theorem antiholomorphicSlice12_props :
    IsAntiholomorphicChamber (BlattnerChart.polarity antiholomorphicChart12) ∧
      (sliceKTypeFiber antiholomorphicSlice12).Finite ∧
      (sliceKTypeFiber antiholomorphicSlice12).Nonempty ∧
      (sliceKTypeFiber antiholomorphicSlice12).ncard ≤ sliceCardBound antiholomorphicSlice12 := by
  have hanti : IsAntiholomorphicChamber antiholomorphicChart12.polarity := fun _ _ ↦ rfl
  have hru : IsRowUniform antiholomorphicSlice12.chart.polarity :=
    isRowUniform_of_antiholomorphic hanti
  exact ⟨hanti, finite_sliceKTypeFiber hru,
    ⟨_, minKType_mem_sliceKTypeFiber ⟨by decide, by decide⟩
      (TauCeti.interlaces_iff.mpr (by decide))⟩, ncard_sliceKTypeFiber_le hru⟩

/-- Sharpness (i): mixed-row chamber on `U(2, 2) ↓ U(2, 1)` (`ε_{0, 0} = +1`, `ε_{0, 1} = -1`). -/
def mixedRowChart21 : BlattnerChart 2 1 := ⟨fun i j ↦ !(i.val = 0 && j.val = 1), 0, 0⟩

/-- Trivial `K_H`-type branching slice `((0, 0), (0))` over `mixedRowChart21`. -/
def mixedTrivialSlice21 : BranchingSlice 2 1 := ⟨mixedRowChart21, 0, 0⟩

/-- Explicit infinite sequence `m ↦ ((0, 0), (m, -m))` of dominant `K`-types on `U(2) × U(2)`. -/
def mixedFamilyKType21 (m : ℕ) : (Fin 2 → ℤ) × (Fin 2 → ℤ) :=
  (0, fun j ↦ if j.val = 0 then (m : ℤ) else -(m : ℤ))

/-- The sequence `mixedFamilyKType21` consists of pairwise distinct `K`-types. -/
theorem mixedFamilyKType21_injective : Function.Injective mixedFamilyKType21 := fun _ _ h ↦ by
  have h0 := congrFun (congrArg Prod.snd h) 0
  dsimp [mixedFamilyKType21] at h0
  omega

/-- Sharpness (i), positive membership: `mixedFamilyKType21 m` lies in `mixedTrivialSlice21`. -/
theorem mixedFamilyKType21_mem_fiber (m : ℕ) :
    blattnerKType mixedRowChart21 (fun i _ ↦ if i.val = 0 then m else 0) =
        mixedFamilyKType21 m ∧
      mixedFamilyKType21 m ∈ sliceKTypeFiber mixedTrivialSlice21 := by
  let n : Matrix (Fin 2) (Fin 2) ℕ := pairedStep 0 1 0 m
  have hn_eq : (fun (i : Fin 2) (_ : Fin 2) ↦ if i.val = 0 then m else 0) = n :=
    Matrix.ext fun i j ↦
      if hi : i = 0 then
        if hj : j = 0 then by simp [hi, hj, n, pairedStep, singleEntry]
        else by simp [hi, show j = 1 by omega, n, pairedStep, singleEntry]
      else by simp [show i = 1 by omega, n, pairedStep, singleEntry]
  have hkt : blattnerKType mixedRowChart21 n = mixedFamilyKType21 m := by
    have hpos : mixedRowChart21.polarity 0 1 = false := rfl
    have hneg : mixedRowChart21.polarity 0 0 = true := rfl
    have hne : (1 : Fin 2) ≠ 0 := by decide
    have hraw : rawBlattnerWeight mixedRowChart21 n =
        (0, fun j : Fin 2 ↦ if j = 1 then (m : ℤ) else if j = 0 then -(m : ℤ) else 0) := by
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · dsimp only [rawBlattnerWeight, n]
        rw [natMatrixCast_pairedStep, rootShiftLeft_pairedStep_eq_zero hpos hneg (m : ℤ)]
        exact add_zero _
      · dsimp only [rawBlattnerWeight, n]
        rw [natMatrixCast_pairedStep]
        change mixedRowChart21.blattnerRight j +
            rootShiftRight mixedRowChart21.polarity (pairedStep 0 1 0 (m : ℤ)) j = _
        rw [rootShiftRight_pairedStep_apply hne hpos hneg (m : ℤ) j]
        exact zero_add _
    have hdom : IsDominantK (mixedFamilyKType21 m) := ⟨fun _ _ _ ↦ le_rfl,
      Fin.antitone_iff_succ_le.mpr fun j ↦ by
        fin_cases j
        dsimp [mixedFamilyKType21]
        omega⟩
    have hswap : ((0 : Fin 2 → ℤ) ∘ Equiv.refl (Fin 2),
        (fun j : Fin 2 ↦ if j = 1 then (m : ℤ) else if j = 0 then -(m : ℤ) else 0) ∘
          Equiv.swap 0 1) = mixedFamilyKType21 m := by
      refine Prod.ext rfl (funext fun j ↦ ?_)
      fin_cases j
      · rfl
      · rfl
    change dominantRep (rawBlattnerWeight mixedRowChart21 n) = mixedFamilyKType21 m
    rw [hraw, ← dominantRep_comp_perm _ (Equiv.refl (Fin 2)) (Equiv.swap 0 1), hswap,
      dominantRep_eq_self hdom]
  refine ⟨hn_eq ▸ hkt, ⟨n, hkt⟩, ?_⟩
  rw [BranchesToKH, TauCeti.interlaces_iff]
  refine ⟨rfl, fun r ↦ ?_⟩
  fin_cases r
  dsimp [mixedFamilyKType21, mixedTrivialSlice21]
  omega

/-- Sharpness (i), `K_H`-inadmissibility: `mixedTrivialSlice21` has infinite `K`-type fiber. -/
theorem mixedTrivialSlice21_infinite :
    ¬ IsRowUniform mixedRowChart21.polarity ∧
      (sliceKTypeFiber mixedTrivialSlice21).Infinite :=
  ⟨fun hru ↦ Bool.noConfusion (hru 0 0 1),
    Set.infinite_of_injective_forall_mem mixedFamilyKType21_injective fun m ↦
      (mixedFamilyKType21_mem_fiber m).2⟩

/-- Sharpness (ii), general `q = 0`: every `S : BranchingSlice p 0` is automatically finite. -/
theorem finite_sliceKTypeFiber_at_zero (p : ℕ) (S : BranchingSlice p 0) :
    IsRowUniform S.chart.polarity ∧ (sliceKTypeFiber S).Finite ∧
      (sliceKTypeFiber S).ncard ≤ sliceCardBound S := by
  have hru : IsRowUniform S.chart.polarity := isRowUniform_of_eq_zero rfl S.chart.polarity
  exact ⟨hru, finite_sliceKTypeFiber hru, ncard_sliceKTypeFiber_le hru⟩

/-- Closed `q = 0` Blattner chart on `U(2, 1) ↓ U(2, 0)` with opposite signs across the rows. -/
def compactTargetChart20 : BlattnerChart 2 0 :=
  ⟨fun i _ ↦ decide (i.val = 0), fun i ↦ if i.val = 0 then 2 else -1, fun _ ↦ 0⟩

/-- Closed `q = 0` branching slice over `compactTargetChart20` at `U(2)`-weight `(3, -2)`. -/
def compactTargetSlice20 : BranchingSlice 2 0 :=
  ⟨compactTargetChart20, fun i ↦ if i.val = 0 then 3 else -2,
    fun r ↦ False.elim (Nat.not_lt_zero r.val r.isLt)⟩

/-- Closed `q = 0` verification on `compactTargetSlice20`: finite fiber with degree bound `8`. -/
theorem compactTargetSlice20_finite :
    IsRowUniform (BlattnerChart.polarity compactTargetChart20) ∧
      (sliceKTypeFiber compactTargetSlice20).Finite ∧
      sliceDegreeBound compactTargetSlice20 = 8 := by
  have h := finite_sliceKTypeFiber_at_zero 2 compactTargetSlice20
  exact ⟨h.1, h.2.1, by decide⟩

/-- Sharpness (iii): non-holomorphic, non-antiholomorphic saddle chart on `U(2, 2) ↓ U(2, 1)`. -/
def saddleChart21 : BlattnerChart 2 1 :=
  ⟨fun i _ ↦ decide (i.val = 0), fun i ↦ if i.val = 0 then 3 else -2,
    fun j ↦ if j.val = 0 then 1 else -2⟩

/-- Closed branching slice over `saddleChart21` at `K_H`-weight `((3, -2), (0))`. -/
def saddleSlice21 : BranchingSlice 2 1 := ⟨saddleChart21, saddleChart21.blattnerLeft, fun _ ↦ 0⟩

/-- Sharpness (iii), positive discrete decomposability theorem on `saddleSlice21`. -/
theorem saddleSlice21_properties :
    IsRowUniform (BlattnerChart.polarity saddleChart21) ∧
      asymptoticKCone ℝ (BlattnerChart.polarity saddleChart21) ∩ subgroupNullCone ℝ 2 1 = {0} ∧
      (sliceKTypeFiber saddleSlice21).Finite ∧ (sliceKTypeFiber saddleSlice21).Nonempty := by
  have hru : IsRowUniform saddleChart21.polarity := fun _ _ _ ↦ rfl
  exact ⟨hru, asymptoticInter_of_rowUniform ℝ hru, finite_sliceKTypeFiber hru,
    ⟨_, minKType_mem_sliceKTypeFiber ⟨by decide, by decide⟩
      (TauCeti.interlaces_iff.mpr (by decide))⟩⟩

/-- Sharpness (iii), separation: `saddleChart21` is neither holomorphic nor antiholomorphic. -/
theorem saddleChart21_nonholomorphic :
    IsRowUniform saddleChart21.polarity ∧
      ¬ IsHolomorphicChamber saddleChart21.polarity ∧
      ¬ IsAntiholomorphicChamber saddleChart21.polarity :=
  ⟨fun _ _ _ ↦ rfl, fun h ↦ Bool.noConfusion (h 1 0), fun h ↦ Bool.noConfusion (h 0 0)⟩

end RealizationsAndSharpness

end RepresentationTheory.RealReductive.AsymptoticConeCrit
