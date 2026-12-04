/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChordDiagram.WeightSystem

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Unitrivalent Jacobi Diagrams, AS/STU/IHX Relations, and Bar-Natan's Theorem

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
unitrivalent `JacobiDiagram`, vertex orientation reversal (`flipVertex`), orientation-preserving
isomorphism (`IsVertexIso`), `IsSTUTriple`, combinatorial `IsIHXTriple`/`IsIHXTripleAt`,
and Bar-Natan's theorem (`stuRelation_implies_fourTerm_ihx`) deriving `IHX` (when one vertex
is attached to a circle leg without local self-edges) and `4T` from `AS`, `IsVertexIso`, and `STU`.

## References

* D. Bar-Natan, *On the Vassiliev knot invariants*, Topology **34** (1995), no. 2, 423–472,
  doi:10.1016/0040-9383(95)93237-2.
* S. Chmutov, S. Duzhin, and J. Mostovoy, *Introduction to Vassiliev Knot Invariants*,
  Cambridge University Press, 2012, doi:10.1017/cbo9781139107846.
-/

public section

namespace PaperLib.KnotTheory.Vassiliev

open Equiv Finset TauCeti

private def mkPM {α : Type*} (f : α → α) (hi : ∀ x, f (f x) = x) (hf : ∀ x, f x ≠ x) :
    PerfectMatching α := PerfectMatching.mk ⟨f, f, hi, hi⟩ hi hf

private def emptyMatching : PerfectMatching (Fin (2 * 0)) :=
  PerfectMatching.mk (Equiv.refl _) (fun x ↦ Fin.elim0 x) (fun x ↦ Fin.elim0 x)

/-! ### 3. Unitrivalent Jacobi diagrams, `AS`/`STU`/`IHX`, and Bar-Natan's theorem -/
/-- A **unitrivalent Jacobi diagram**: `m` legs on `S¹` and `v` oriented trivalent vertices. -/
@[ext] structure JacobiDiagram (m v : ℕ) where
  /-- Perfect matching pairing all circle legs and trivalent half-edge ports. -/
  matching : PerfectMatching (Fin m ⊕ (Fin v × Fin 3))
namespace JacobiDiagram
/-- Canonical embedding of a `k`-chord matching as a `0`-vertex Jacobi diagram. -/
@[expose] def ofMatching {k : ℕ} (p : PerfectMatching (Fin (2 * k))) : JacobiDiagram (2 * k) 0 :=
  ⟨PerfectMatching.congr ⟨Sum.inl, fun | .inl i => i | .inr p => Fin.elim0 p.1,
    fun _ ↦ rfl, fun | .inl _ => rfl | .inr p => Fin.elim0 p.1⟩ p⟩
/-- Evaluation of `(ofMatching p).matching` on a circle leg `Sum.inl i`. -/
@[simp] theorem ofMatching_val_inl {k : ℕ} (p : PerfectMatching (Fin (2 * k)))
    (i : Fin (2 * k)) : (ofMatching p).matching.val (Sum.inl i) = Sum.inl (p.val i) := by
  simp [ofMatching]
/-- Reverse the cyclic orientation of internal trivalent vertex `u` in `D`. -/
@[expose] def flipVertex {m v : ℕ} (D : JacobiDiagram m v) (u : Fin v) : JacobiDiagram m v :=
  ⟨PerfectMatching.congr (Equiv.swap (.inr (u, 1)) (.inr (u, 2))) D.matching⟩

/-- Matching projection of `flipVertex`. -/
@[simp] theorem flipVertex_matching {m v : ℕ} (D : JacobiDiagram m v) (u : Fin v) :
    (D.flipVertex u).matching =
      PerfectMatching.congr (Equiv.swap (.inr (u, 1)) (.inr (u, 2))) D.matching := rfl

/-- Reversing the orientation of an internal vertex twice is the identity. -/
@[simp] theorem flipVertex_flipVertex {m v : ℕ} (D : JacobiDiagram m v) (u : Fin v) :
    (D.flipVertex u).flipVertex u = D :=
  JacobiDiagram.ext <| Subtype.ext <| Equiv.ext fun x ↦ by simp [flipVertex]

/-- Orientation-preserving isomorphism between Jacobi diagrams. -/
@[expose] def IsVertexIso {m v : ℕ} (D₁ D₂ : JacobiDiagram m v) : Prop :=
  ∃ (r : ℕ) (σ : Equiv.Perm (Fin v)) (ρ : Fin v → Fin 3),
    let e : Equiv.Perm (Fin m ⊕ (Fin v × Fin 3)) :=
      ⟨fun | .inl i => .inl ((finRotate m ^ r) i) | .inr (w, p) => .inr (σ w,
        (finRotate 3 ^ (ρ w).1) p),
       fun | .inl i => .inl (((finRotate m)⁻¹ ^ r) i)
           | .inr (w, p) => .inr (σ.symm w, ((finRotate 3)⁻¹ ^ (ρ (σ.symm w)).1) p),
       fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> simp, fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> simp⟩
    D₂.matching = PerfectMatching.congr e D₁.matching

/-- A **single-vertex STU triple** `(D_S, D_T, D_U)` resolving vertex `0` at circle leg `i`. -/
@[expose] def IsSTUTriple {m v : ℕ} (D_S : JacobiDiagram (m + 1) (v + 1))
    (D_T D_U : JacobiDiagram (m + 2) v) : Prop :=
  ∃ (i : Fin (m + 1)) (a b : Fin m ⊕ (Fin v × Fin 3)),
    let liftHalf := Sum.map i.succAbove (Prod.map (Fin.succ : Fin v → _) (id : Fin 3 → _))
    let splitHalf := Sum.map (fun j : Fin m ↦ if j.1 < i.1 then ⟨j.1, by omega⟩
      else ⟨j.1 + 2, by omega⟩) (id : Fin v × Fin 3 → _)
    D_S.matching.val (Sum.inl i) = Sum.inr (0, 0) ∧ D_S.matching.val (Sum.inr (0, 1)) = liftHalf a ∧
    D_S.matching.val (Sum.inr (0, 2)) = liftHalf b ∧
      D_T.matching.val (Sum.inl ⟨i.1, by omega⟩) = splitHalf a ∧
    D_T.matching.val (Sum.inl ⟨i.1 + 1, by omega⟩) = splitHalf b ∧
      D_U.matching.val (Sum.inl ⟨i.1, by omega⟩) = splitHalf b ∧
    D_U.matching.val (Sum.inl ⟨i.1 + 1, by omega⟩) = splitHalf a ∧
    (∀ x, x ≠ a → x ≠ b → ∃ y, D_S.matching.val (liftHalf x) = liftHalf y ∧
      D_T.matching.val (splitHalf x) = splitHalf y ∧ D_U.matching.val (splitHalf x) = splitHalf y)

/-- Local combinatorial `(I, H, X)` relation at distinct internal vertices `u₁ ≠ u₂` with cyclic
port offsets `r₁, r₂ : Fin 3`: `(u₁, r₁)` joins `(u₂, r₂)`, while `D_H` and `D_X` cyclically
permute the remaining three ports `((u₁, r₁ + 2) → (u₂, r₂ + 1) → (u₂, r₂ + 2))`. -/
@[expose] def IsIHXTripleAt {m v : ℕ} (D_I D_H D_X : JacobiDiagram m (v + 2))
    (u₁ u₂ : Fin (v + 2)) (r₁ r₂ : Fin 3) : Prop :=
  u₁ ≠ u₂ ∧
  let p₁ : Fin 3 → Fin m ⊕ (Fin (v + 2) × Fin 3) :=
    fun k ↦ Sum.inr (u₁, (finRotate 3 ^ r₁.1) k)
  let p₂ : Fin 3 → Fin m ⊕ (Fin (v + 2) × Fin 3) :=
    fun k ↦ Sum.inr (u₂, (finRotate 3 ^ r₂.1) k)
  D_I.matching.val (p₁ 0) = p₂ 0 ∧
  let σ : Equiv.Perm (Fin m ⊕ (Fin (v + 2) × Fin 3)) :=
    Equiv.swap (p₁ 2) (p₂ 1) * Equiv.swap (p₂ 1) (p₂ 2)
  D_H.matching = PerfectMatching.congr σ D_I.matching ∧
  D_X.matching = PerfectMatching.congr (σ ^ 2) D_I.matching

/-- A combinatorial **IHX triple** `(D_I, D_H, D_X)` on `m` circle legs and `v + 2` internal
trivalent vertices. -/
@[expose] def IsIHXTriple {m v : ℕ} (D_I D_H D_X : JacobiDiagram m (v + 2)) : Prop :=
  ∃ u₁ u₂ r₁ r₂, IsIHXTripleAt D_I D_H D_X u₁ u₂ r₁ r₂

end JacobiDiagram

/-- Antisymmetry (`AS`) for a Jacobi diagram invariant `Φ`. -/
@[expose] def SatisfiesAS {M : Type*} [AddCommGroup M]
    (Φ : ∀ {m v : ℕ}, JacobiDiagram m v → M) : Prop :=
  ∀ {m v : ℕ} (D : JacobiDiagram m v) (u : Fin v), Φ (D.flipVertex u) = - Φ D

/-- Orientation-preserving vertex isomorphism invariance for `Φ`. -/
@[expose] def SatisfiesVertexIso {M : Type*} (Φ : ∀ {m v : ℕ}, JacobiDiagram m v → M) : Prop :=
  ∀ {m v : ℕ} {D₁ D₂ : JacobiDiagram m v}, D₁.IsVertexIso D₂ → Φ D₁ = Φ D₂

/-- The `STU` relation for `Φ`: `Φ D_S = Φ D_T - Φ D_U` on every `STU` triple. -/
@[expose] def SatisfiesSTU {M : Type*} [AddCommGroup M]
    (Φ : ∀ {m v : ℕ}, JacobiDiagram m v → M) : Prop :=
  ∀ {m v : ℕ} {D_S : JacobiDiagram (m + 1) (v + 1)} {D_T D_U : JacobiDiagram (m + 2) v},
    JacobiDiagram.IsSTUTriple D_S D_T D_U → Φ D_S = Φ D_T - Φ D_U

/-- The `IHX` relation for `Φ`: `Φ D_I + Φ D_H + Φ D_X = 0` on every `IHX` triple. -/
@[expose] def SatisfiesIHX {M : Type*} [AddCommGroup M]
    (Φ : ∀ {m v : ℕ}, JacobiDiagram m v → M) : Prop :=
  ∀ {m v : ℕ} {D_I D_H D_X : JacobiDiagram m (v + 2)},
    JacobiDiagram.IsIHXTriple D_I D_H D_X → Φ D_I + Φ D_H + Φ D_X = 0
private def ftSeg {n : ℕ} (cfg : Combinatorics.FourTermConfig n) :
    Fin 3 → List (Fin 3 ⊕ Fin (2 * n))
  | ⟨0, _⟩ => (List.finRange cfg.a).map fun i ↦ Sum.inr ⟨i.1, by have := cfg.sum_eq; omega⟩
  | ⟨1, _⟩ =>
    (List.finRange cfg.b).map fun i ↦ Sum.inr ⟨cfg.a + i.1, by have := cfg.sum_eq; omega⟩
  | ⟨2, _⟩ => (List.finRange cfg.c).map fun i ↦
      Sum.inr ⟨cfg.a + cfg.b + i.1, by have := cfg.sum_eq; omega⟩
private theorem fourTermConfig_dartList_eq {n : ℕ} (cfg : Combinatorics.FourTermConfig n)
    (idx : Fin 4) : cfg.dartList idx =
      [some (Sum.inl 0)] ++ (ftSeg cfg 0).map some ++ (match idx with
        | ⟨0, _⟩ => [none, some (Sum.inl 1)] ++ (ftSeg cfg 1).map some ++ [some (Sum.inl 2)]
        | ⟨1, _⟩ => [some (Sum.inl 1), none] ++ (ftSeg cfg 1).map some ++ [some (Sum.inl 2)]
        | ⟨2, _⟩ => [some (Sum.inl 1)] ++ (ftSeg cfg 1).map some ++ [none, some (Sum.inl 2)]
        | ⟨3, _⟩ => [some (Sum.inl 1)] ++ (ftSeg cfg 1).map some ++ [some (Sum.inl 2), none]) ++
      (ftSeg cfg 2).map some := by
  fin_cases idx <;> simp only [ftSeg, List.map_map, Function.comp_def] <;> rfl
private def fourTermLegList {n : ℕ} (cfg : Combinatorics.FourTermConfig n) :
    List (Fin 3 ⊕ Fin (2 * n)) :=
  [Sum.inl 0] ++ ftSeg cfg 0 ++ [Sum.inl 1] ++ ftSeg cfg 1 ++ [Sum.inl 2] ++ ftSeg cfg 2
private theorem length_fourTermLegList {n : ℕ} (cfg : Combinatorics.FourTermConfig n) :
    (fourTermLegList cfg).length = 2 * n + 3 := by
  simp only [fourTermLegList, ftSeg, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_finRange]; have := cfg.sum_eq; omega
private noncomputable def fourTermLegEquiv {n : ℕ} (cfg : Combinatorics.FourTermConfig n) :
    Fin (2 * n + 3) ≃ Fin 3 ⊕ Fin (2 * n) :=
  have hnodup : (fourTermLegList cfg).Nodup := List.Nodup.of_map some <|
    (show (fourTermLegList cfg).map some = (cfg.dartList 0).filter Option.isSome from by
      rw [fourTermConfig_dartList_eq]; simp [fourTermLegList, List.filter_append,
        List.map_append, List.filter_map, Function.comp_def]) ▸ (cfg.nodup_dartList 0).filter _
  have hmem : ∀ d, d ∈ fourTermLegList cfg := fun d ↦ by
    rcases d with j | u; · fin_cases j <;> simp [fourTermLegList]
    simp only [fourTermLegList, ftSeg, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_finRange, true_and, Sum.inr.injEq, Fin.ext_iff]
    by_cases h1 : u.1 < cfg.a
    · exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨⟨u.1, h1⟩, rfl⟩
    by_cases h2 : u.1 < cfg.a + cfg.b
    · exact Or.inl <| Or.inl <| Or.inr ⟨⟨u.1 - cfg.a, by omega⟩, by dsimp; omega⟩
    exact Or.inr ⟨⟨u.1 - (cfg.a + cfg.b), by have := cfg.sum_eq; omega⟩, by dsimp; omega⟩
  ⟨fun k ↦ (fourTermLegList cfg)[k.1]'(by rw [length_fourTermLegList]; exact k.isLt),
   fun d ↦ ⟨(fourTermLegList cfg).idxOf d, by
     rw [← length_fourTermLegList cfg]; exact List.idxOf_lt_length_iff.mpr (hmem d)⟩,
   fun k ↦ Fin.ext (by simp [hnodup.idxOf_getElem]), fun d ↦ List.getElem_idxOf _⟩
private def fourTermPairFn {n : ℕ} (cfg : Combinatorics.FourTermConfig n) (atQ : Bool) :
    (Fin 3 ⊕ Fin (2 * n)) ⊕ (Fin 1 × Fin 3) → (Fin 3 ⊕ Fin (2 * n)) ⊕ (Fin 1 × Fin 3)
  | .inl (.inr u) => .inl (.inr (cfg.matching.val u))
  | .inl (.inl 0) => .inr (0, 1) | .inl (.inl 1) => .inr (0, if atQ then 2 else 0)
  | .inl (.inl 2) => .inr (0, if atQ then 0 else 2)
  | .inr (_, 0) => .inl (.inl (if atQ then 2 else 1))
  | .inr (_, 1) => .inl (.inl 0) | .inr (_, 2) => .inl (.inl (if atQ then 1 else 2))
private noncomputable def fourTermYDiagram {n : ℕ} (cfg : Combinatorics.FourTermConfig n)
    (atQ : Bool) : JacobiDiagram (2 * n + 3) 1 :=
  ⟨PerfectMatching.congr (Equiv.sumCongr (fourTermLegEquiv cfg).symm (Equiv.refl _))
    (mkPM (fourTermPairFn cfg atQ)
      (fun | .inl (.inl j) => by fin_cases j <;> cases atQ <;> rfl
           | .inl (.inr u) => by simp [fourTermPairFn, cfg.matching.apply_apply]
           | .inr (w, p) => by fin_cases w; fin_cases p <;> cases atQ <;> rfl)
      (fun | .inl (.inl j), h => by fin_cases j <;> cases atQ <;> simp [fourTermPairFn] at h
           | .inl (.inr u), h => cfg.matching.apply_ne u (Sum.inr.inj (Sum.inl.inj h))
           | .inr (w, p), h => by fin_cases w; fin_cases p <;> cases atQ <;>
               simp [fourTermPairFn] at h))⟩
private theorem fourTermYDiagram_val {n : ℕ} (cfg : Combinatorics.FourTermConfig n) (atQ : Bool)
    (x : Fin (2 * n + 3) ⊕ Fin 1 × Fin 3) :
    (fourTermYDiagram cfg atQ).matching.val x = Sum.map (fourTermLegEquiv cfg).symm id
      (fourTermPairFn cfg atQ (Sum.map (fourTermLegEquiv cfg) id x)) := by
  simp [fourTermYDiagram, mkPM]
private theorem fourTermYDiagram_true_iso_flip {n : ℕ} (cfg : Combinatorics.FourTermConfig n) :
    ((fourTermYDiagram cfg false).flipVertex 0).IsVertexIso (fourTermYDiagram cfg true) := by
  refine ⟨0, Equiv.refl _, fun _ ↦ 2, Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
  have hrot : (finRotate 3 ^ 2) 0 = 2 ∧ (finRotate 3 ^ 2) 1 = 0 ∧ (finRotate 3 ^ 2) 2 = 1 ∧
      (Equiv.symm (finRotate 3 ^ 2)) 0 = 1 ∧ (Equiv.symm (finRotate 3 ^ 2)) 1 = 2 ∧
      (Equiv.symm (finRotate 3 ^ 2)) 2 = 0 := by decide
  simp only [JacobiDiagram.flipVertex, Equiv.refl_apply, pow_zero,
    PerfectMatching.congr_val_apply, Equiv.Perm.coe_one, id_eq, Equiv.symm_swap,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rcases x with k | ⟨w, p⟩
  · simp only [fourTermYDiagram_val, Sum.map_inl, Equiv.swap_apply_def, reduceCtorEq,
      ↓reduceIte]
    cases (fourTermLegEquiv cfg) k with
    | inl j => fin_cases j <;> simp [fourTermPairFn, hrot] | inr _ => simp [fourTermPairFn]
  · fin_cases w; fin_cases p <;>
      simp [fourTermYDiagram_val, fourTermPairFn, Equiv.swap_apply_def, hrot]
private theorem list_split_getElem? {α : Type*} (pre suf : List α) (d : α) (m : ℕ)
    (hpre : pre.length = m) :
    let L := pre ++ d :: suf; let T := pre.map some ++ none :: some d :: suf.map some
    let U := pre.map some ++ some d :: none :: suf.map some
    L[m]? = some d ∧ T[m]? = some none ∧ T[m + 1]? = some (some d) ∧
    U[m]? = some (some d) ∧ U[m + 1]? = some none ∧ ∀ k,
      T[if k < m then k else k + 2]? = (L[if k < m then k else k + 1]?).map some ∧
      U[if k < m then k else k + 2]? = (L[if k < m then k else k + 1]?).map some := by
  have hM : (pre.map some).length = m := by simp [hpre]
  refine ⟨by rw [List.getElem?_append_right (by omega), hpre, Nat.sub_self]; rfl,
    by rw [List.getElem?_append_right (by omega), hM, Nat.sub_self]; rfl,
    by rw [List.getElem?_append_right (by omega), hM]; simp,
    by rw [List.getElem?_append_right (by omega), hM, Nat.sub_self]; rfl,
    by rw [List.getElem?_append_right (by omega), hM]; simp, fun k ↦ ?_⟩
  by_cases hlt : k < m <;> simp only [hlt, ↓reduceIte]
  · constructor <;> rw [List.getElem?_append_left (by omega),
      List.getElem?_append_left (by omega), List.getElem?_map]
  · constructor <;> (rw [List.getElem?_append_right (by omega), List.getElem?_append_right
      (by omega), hM, hpre, show k + 2 - m = (k - m) + 2 by omega,
      show k + 1 - m = (k - m) + 1 by omega]; simp [List.getElem?_map])
private theorem dartList_split_eq {n : ℕ} (cfg : Combinatorics.FourTermConfig n) (atQ : Bool) :
    let iPos := if atQ then 2 + cfg.a + cfg.b else 1 + cfg.a
    let idxT : Fin 4 := if atQ then 2 else 0; let idxU : Fin 4 := if atQ then 3 else 1
    let dF : Fin 3 := if atQ then 2 else 1
    (fourTermLegList cfg)[iPos]? = some (Sum.inl dF) ∧ (cfg.dartList idxT)[iPos]? = some none ∧
      (cfg.dartList idxT)[iPos + 1]? = some (some (Sum.inl dF)) ∧
    (cfg.dartList idxU)[iPos]? = some (some (Sum.inl dF)) ∧
      (cfg.dartList idxU)[iPos + 1]? = some none ∧
    ∀ k, (cfg.dartList idxT)[if k < iPos then k else k + 2]? =
        ((fourTermLegList cfg)[if k < iPos then k else k + 1]?).map some ∧
      (cfg.dartList idxU)[if k < iPos then k else k + 2]? =
        ((fourTermLegList cfg)[if k < iPos then k else k + 1]?).map some := by
  cases atQ
  · simpa only [Bool.false_eq_true, ↓reduceIte, fourTermLegList, fourTermConfig_dartList_eq,
      List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]
      using list_split_getElem? (Sum.inl 0 :: ftSeg cfg 0) (ftSeg cfg 1 ++
        Sum.inl 2 :: ftSeg cfg 2) (Sum.inl 1) (1 + cfg.a) (by simp [ftSeg]; omega)
  · simpa only [↓reduceIte, fourTermLegList, fourTermConfig_dartList_eq, List.map_append,
      List.map_cons, List.append_assoc, List.cons_append, List.nil_append] using
      list_split_getElem? (Sum.inl 0 :: ftSeg cfg 0 ++ Sum.inl 1 :: ftSeg cfg 1) (ftSeg cfg 2)
        (Sum.inl 2) (2 + cfg.a + cfg.b) (by simp [ftSeg]; omega)
private theorem getElem_of_getElem? {α : Type*} {l : List α} {k : ℕ} {x : α}
    (hk : k < l.length) (h : l[k]? = some x) : l[k]'hk = x :=
  Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans h)
private theorem isSTUTriple_fourTerm {n : ℕ} (cfg : Combinatorics.FourTermConfig n)
    (atQ : Bool) : JacobiDiagram.IsSTUTriple (m := 2 * n + 2) (v := 0)
      (fourTermYDiagram cfg atQ) (JacobiDiagram.ofMatching (cfg.diagram (if atQ then 2 else 0)))
      (JacobiDiagram.ofMatching (cfg.diagram (if atQ then 3 else 1))) := by
  have hsum := cfg.sum_eq; let iPos := if atQ then 2 + cfg.a + cfg.b else 1 + cfg.a
  have hiPos : iPos < 2 * n + 3 := by cases atQ <;> dsimp [iPos] <;> omega
  let i : Fin (2 * n + 3) := ⟨iPos, hiPos⟩; let e := fourTermLegEquiv cfg
  let idxT : Fin 4 := if atQ then 2 else 0; let idxU : Fin 4 := if atQ then 3 else 1
  let dF : Fin 3 := if atQ then 2 else 1; let dO : Fin 3 := if atQ then 1 else 2
  let bPos := if atQ then 1 + cfg.a else 1 + cfg.a + cfg.b
  let bFin : Fin (2 * n + 2) := ⟨bPos, by cases atQ <;> dsimp [bPos] <;> omega⟩
  obtain ⟨hleg_i?, hT0?, hT1?, hU0?, hU1?, hRest⟩ := dartList_split_eq cfg atQ
  have hleg_i' : e i = Sum.inl dF :=
    getElem_of_getElem? (by rw [length_fourTermLegList]; exact hiPos) hleg_i?
  have hbo : (i.succAbove bFin).1 = if atQ then 1 + cfg.a else 2 + cfg.a + cfg.b := by
    cases atQ
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, i, iPos, bFin, bPos])]
      simp [bFin, bPos]; omega
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, i, iPos, bFin, bPos]; omega)]
      simp [bFin, bPos]
  have hleg_o : e (i.succAbove bFin) = Sum.inl dO := getElem_of_getElem?
    (by rw [length_fourTermLegList]; exact (i.succAbove _).isLt)
    (by rw [hbo]; cases atQ <;> [exact (dartList_split_eq cfg true).1;
        exact (dartList_split_eq cfg false).1])
  have hleg_a : e (i.succAbove ⟨0, by omega⟩) = Sum.inl 0 := by
    have hp : (0 : ℕ) < iPos := by cases atQ <;> dsimp [iPos] <;> omega
    change (fourTermLegList cfg)[(i.succAbove ⟨0, by omega⟩).1]'_ = Sum.inl 0
    simp [Fin.succAbove, Fin.lt_def, i, hp, fourTermLegList]
  have hde (idx : Fin 4) (m : Fin (2 * (n + 2))) {x} (h : (cfg.dartList idx)[m.1]? = some x) :=
    (cfg.dartEquiv_apply idx m).trans (getElem_of_getElem? (l := cfg.dartList idx) _ h)
  have hsp (k : Fin (2 * n + 2)) :
      cfg.dartEquiv idxT (if k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 2, by omega⟩) =
        some (e (i.succAbove k)) ∧
      cfg.dartEquiv idxU (if k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 2, by omega⟩) =
        some (e (i.succAbove k)) := by
    have hk := hRest k.1
    have hsucc : (i.succAbove k).1 = if k.1 < iPos then k.1 else k.1 + 1 := by
      by_cases hlt : k.1 < iPos <;> simp [Fin.succAbove, Fin.lt_def, i, hlt]
    have hl : (fourTermLegList cfg)[if k.1 < iPos then k.1 else k.1 + 1]? =
        some (e (i.succAbove k)) := by
      rw [← hsucc]
      exact List.getElem?_eq_getElem (by rw [length_fourTermLegList]; exact (i.succAbove k).isLt)
    rw [hl, Option.map_some] at hk
    have hidx : (if k.1 < i.1 then (⟨k.1, by omega⟩ : Fin (2 * (n + 2))) else
        ⟨k.1 + 2, by omega⟩).1 = if k.1 < iPos then k.1 else k.1 + 2 := by split_ifs <;> rfl
    exact ⟨hde idxT _ (hidx ▸ hk.1), hde idxU _ (hidx ▸ hk.2)⟩
  have hmd (idx : Fin 4) (u v : Fin (2 * (n + 2)))
      (h : (Combinatorics.FourTermConfig.modelMatching cfg.matching).val (cfg.dartEquiv idx u) =
        cfg.dartEquiv idx v) := (JacobiDiagram.ofMatching_val_inl _ _).trans
    (congrArg Sum.inl ((cfg.diagram_val_eq_iff _ _ _).mpr h))
  refine ⟨i, Sum.inl ⟨0, by omega⟩, Sum.inl bFin,
    by rw [fourTermYDiagram_val, Sum.map_inl, hleg_i']; cases atQ <;> rfl,
    by rw [fourTermYDiagram_val, Sum.map_inr, Sum.map_inl, id_eq]; dsimp [fourTermPairFn]
       rw [← hleg_a, e.symm_apply_apply]; rfl,
    by rw [fourTermYDiagram_val, Sum.map_inr, Sum.map_inl, id_eq]; dsimp [fourTermPairFn]
       change Sum.inl (e.symm (Sum.inl dO)) = _; rw [← hleg_o, e.symm_apply_apply],
    hmd idxT _ _ (by rw [(hsp ⟨0, by omega⟩).1, hleg_a, hde idxT _ hT0?]; simp),
    hmd idxT _ _ (by rw [(hsp bFin).1, hleg_o, hde idxT _ hT1?]; cases atQ <;> simp [dO]),
    hmd idxU _ _ (by rw [(hsp bFin).2, hleg_o, hde idxU _ hU0?]; cases atQ <;> simp [dO]),
    hmd idxU _ _ (by rw [(hsp ⟨0, by omega⟩).2, hleg_a, hde idxU _ hU1?]; simp), ?_⟩
  rintro (k | ⟨u, _⟩) hxa hxb
  · cases hkx : e (i.succAbove k) with
    | inl j =>
      have hinj {d : Fin 3} (h : e (i.succAbove k) = Sum.inl d) {y} (hy : e y = Sum.inl d) :=
        e.injective (h.trans hy.symm)
      fin_cases j
      · exact (hxa (congrArg Sum.inl (i.succAbove_right_injective (hinj hkx hleg_a)))).elim
      · cases atQ <;> [exact (Fin.succAbove_ne i k (hinj hkx hleg_i')).elim;
          exact (hxb (congrArg Sum.inl (i.succAbove_right_injective (hinj hkx hleg_o)))).elim]
      · cases atQ <;> [
          exact (hxb (congrArg Sum.inl (i.succAbove_right_injective (hinj hkx hleg_o)))).elim;
          exact (Fin.succAbove_ne i k (hinj hkx hleg_i')).elim]
    | inr u =>
      let v := cfg.matching.val u
      have hne : e.symm (Sum.inr v) ≠ i := fun h ↦ by simpa [hleg_i'] using congrArg e h
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hne
      have hleg_y : e (i.succAbove y) = Sum.inr v := hy ▸ e.apply_symm_apply _
      refine ⟨Sum.inl y, (by rw [Sum.map_inl, fourTermYDiagram_val, Sum.map_inl, hkx]
                             exact congrArg Sum.inl hy.symm),
        hmd idxT _ _ (by rw [(hsp k).1, (hsp y).1, hkx, hleg_y]; simp [v]),
        hmd idxU _ _ (by rw [(hsp k).2, (hsp y).2, hkx, hleg_y]; simp [v])⟩
  · exact Fin.elim0 u
private abbrev ihxLift2 {m v : ℕ} (i : Fin (m + 1)) :
    Fin m ⊕ Fin v × Fin 3 → Fin (m + 1) ⊕ Fin (v + 2) × Fin 3 :=
  Sum.map i.succAbove (Prod.map (Fin.succ ∘ Fin.succ) id)

private abbrev ihxLiftW {m v : ℕ} :
    Fin m ⊕ Fin v × Fin 3 → Fin m ⊕ Fin (v + 1) × Fin 3 :=
  Sum.map id (Prod.map Fin.succ id)

private abbrev ihxLift1 {m v : ℕ} (i : Fin (m + 1)) :
    Fin m ⊕ Fin (v + 1) × Fin 3 → Fin (m + 1) ⊕ Fin (v + 2) × Fin 3 :=
  Sum.map i.succAbove (Prod.map Fin.succ id)

private def ihxSplit2 {m v : ℕ} (i : Fin (m + 1)) :
    Fin 2 ⊕ (Fin 1 × Fin 3) ⊕ (Fin m ⊕ Fin v × Fin 3) ≃
      Fin (m + 2) ⊕ Fin (v + 1) × Fin 3 where
  toFun
    | .inl k => .inl ⟨i.1 + k.1, by omega⟩
    | .inr (.inl (_, p)) => .inr (0, p)
    | .inr (.inr (.inl j)) =>
        .inl (if j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 2, by omega⟩)
    | .inr (.inr (.inr (u, p))) => .inr (u.succ, p)
  invFun
    | .inl j => if h1 : j.1 < i.1 then .inr (.inr (.inl ⟨j.1, by omega⟩))
        else if h2 : j.1 < i.1 + 2 then .inl ⟨j.1 - i.1, by omega⟩
        else .inr (.inr (.inl ⟨j.1 - 2, by omega⟩))
    | .inr (u, p) => Fin.cases (.inr (.inl (0, p))) (fun u' ↦ .inr (.inr (.inr (u', p)))) u
  left_inv x := by
    rcases x with k | ⟨⟨u, p⟩ | (j | ⟨u, p⟩)⟩
    · dsimp; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · fin_cases u; rfl
    · dsimp; by_cases hj : j.1 < i.1
      · rw [ite_eq_left hj]; dsimp; rw [dite_eq_left hj]
      · rw [ite_eq_right hj]; dsimp; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · simp
  right_inv x := by
    rcases x with j | ⟨u, p⟩
    · by_cases h1 : j.1 < i.1
      · dsimp; rw [dite_eq_left h1]; dsimp; rw [ite_eq_left h1]
      · by_cases h2 : j.1 < i.1 + 2
        · dsimp; rw [dite_eq_right h1, dite_eq_left h2]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · dsimp; rw [dite_eq_right h1, dite_eq_right h2]; dsimp; rw [ite_eq_right (by omega)]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · refine Fin.cases ?_ (fun _ ↦ rfl) u; rfl

private def ihxSplit3 {m v : ℕ} (i : Fin (m + 1)) :
    Fin 3 ⊕ (Fin m ⊕ Fin v × Fin 3) ≃ Fin (m + 3) ⊕ Fin v × Fin 3 where
  toFun
    | .inl k => .inl ⟨i.1 + k.1, by omega⟩
    | .inr (.inl j) => .inl (if j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 3, by omega⟩)
    | .inr (.inr vp) => .inr vp
  invFun
    | .inl j => if h1 : j.1 < i.1 then .inr (.inl ⟨j.1, by omega⟩)
        else if h2 : j.1 < i.1 + 3 then .inl ⟨j.1 - i.1, by omega⟩
        else .inr (.inl ⟨j.1 - 3, by omega⟩)
    | .inr vp => .inr (.inr vp)
  left_inv x := by
    rcases x with k | (j | vp)
    · dsimp; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · dsimp; by_cases hj : j.1 < i.1
      · rw [ite_eq_left hj]; dsimp; rw [dite_eq_left hj]
      · rw [ite_eq_right hj]; dsimp; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by dsimp; omega))
    · rfl
  right_inv x := by
    rcases x with j | vp
    · by_cases h1 : j.1 < i.1
      · dsimp; rw [dite_eq_left h1]; dsimp; rw [ite_eq_left h1]
      · by_cases h2 : j.1 < i.1 + 3
        · dsimp; rw [dite_eq_right h1, dite_eq_left h2]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · dsimp; rw [dite_eq_right h1, dite_eq_right h2]; dsimp
          rw [ite_eq_right (by omega)]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · rfl

private theorem ihxLift2_inj {m v : ℕ} (i : Fin (m + 1)) :
    Function.Injective (ihxLift2 i : Fin m ⊕ Fin v × Fin 3 → _) :=
  Sum.map_injective.mpr ⟨Fin.succAbove_right_injective,
    Function.Injective.prodMap ((Fin.succ_injective (n := v + 1)).comp
      (Fin.succ_injective (n := v))) Function.injective_id⟩

private theorem ihxSplit2_ihxLiftW {m v : ℕ} (i : Fin (m + 1)) (x : Fin m ⊕ Fin v × Fin 3) :
    ihxSplit2 i (.inr (.inr x)) =
      Sum.map (fun j : Fin m ↦ if j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 + 2, by omega⟩) id
        (ihxLiftW x) := by
  rcases x with j | ⟨u, p⟩ <;> rfl

private theorem ihxLift1_ihxLiftW {m v : ℕ} (i : Fin (m + 1)) (x : Fin m ⊕ Fin v × Fin 3) :
    ihxLift1 i (ihxLiftW x) = ihxLift2 i x := by
  rcases x with j | ⟨u, p⟩ <;> rfl

private theorem stu_implies_ihx_canon {M : Type*} [AddCommGroup M]
    (Φ : ∀ {m v : ℕ}, JacobiDiagram m v → M)
    (hIso : SatisfiesVertexIso Φ) (hSTU : SatisfiesSTU Φ)
    {m v : ℕ} {D_I D_H D_X : JacobiDiagram (m + 1) (v + 2)}
    (hIHX : JacobiDiagram.IsIHXTripleAt D_I D_H D_X 0 1 0 0)
    (i : Fin (m + 1)) (hi : D_I.matching.val (.inl i) = .inr (0, 1))
    (a b c : Fin m ⊕ Fin v × Fin 3)
    (ha : D_I.matching.val (.inr (0, 2)) = ihxLift2 i a)
    (hb : D_I.matching.val (.inr (1, 1)) = ihxLift2 i b)
    (hc : D_I.matching.val (.inr (1, 2)) = ihxLift2 i c) :
    Φ D_I + Φ D_H + Φ D_X = 0 := by
  classical
  let W := Fin m ⊕ Fin v × Fin 3
  have h00 : D_I.matching.val (.inr (0, 0)) = .inr (1, 0) := by
    simpa [JacobiDiagram.IsIHXTripleAt] using hIHX.2.1
  have h10 : D_I.matching.val (.inr (1, 0)) = .inr (0, 0) := by
    rw [← h00, D_I.matching.apply_apply]
  have h01 : D_I.matching.val (.inr (0, 1)) = .inl i := by rw [← hi, D_I.matching.apply_apply]
  have ha' : D_I.matching.val (ihxLift2 i a) = .inr (0, 2) := by
    rw [← ha, D_I.matching.apply_apply]
  have hb' : D_I.matching.val (ihxLift2 i b) = .inr (1, 1) := by
    rw [← hb, D_I.matching.apply_apply]
  have hc' : D_I.matching.val (ihxLift2 i c) = .inr (1, 2) := by
    rw [← hc, D_I.matching.apply_apply]
  have hab : a ≠ b := fun h ↦ by
    have := D_I.matching.val.injective (ha.trans (h ▸ hb.symm)); simp at this
  have hac : a ≠ c := fun h ↦ by
    have := D_I.matching.val.injective (ha.trans (h ▸ hc.symm)); simp at this
  have hbc : b ≠ c := fun h ↦ by
    have := D_I.matching.val.injective (hb.trans (h ▸ hc.symm)); simp at this
  let restFn : W → W := fun x ↦
    if h : ∃ y, D_I.matching.val (ihxLift2 i x) = ihxLift2 i y then h.choose else x
  have hrest_ex : ∀ x, x ≠ a → x ≠ b → x ≠ c →
      ∃ y, D_I.matching.val (ihxLift2 i x) = ihxLift2 i y := fun x hxa hxb hxc ↦ by
    cases hy : D_I.matching.val (ihxLift2 i x) with
    | inl j =>
      have hj : j ≠ i := fun h ↦ by
        subst h
        have := D_I.matching.val.injective (hy.trans h01.symm)
        rcases x with _ | ⟨_, _⟩ <;> simp [ihxLift2] at this
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj; exact ⟨.inl j', rfl⟩
    | inr wp =>
      rcases wp with ⟨w, p⟩
      have hw0 : w ≠ 0 := fun h ↦ by
        subst h; fin_cases p
        · have h' := D_I.matching.val.injective (hy.trans h10.symm)
          rcases x with _ | ⟨w', _⟩
          · simp [ihxLift2] at h'
          · obtain ⟨hw, _⟩ := Prod.mk.inj (Sum.inr.inj h')
            have hv := congrArg Fin.val hw; simp at hv
        · have h' := D_I.matching.val.injective (hy.trans hi.symm)
          rcases x with _ | ⟨_, _⟩ <;> simp [ihxLift2] at h'
        · exact hxa (ihxLift2_inj i (D_I.matching.val.injective (hy.trans ha'.symm)))
      have hw1 : w ≠ 1 := fun h ↦ by
        subst h; fin_cases p
        · have h' := D_I.matching.val.injective (hy.trans h00.symm)
          rcases x with _ | ⟨w', _⟩
          · simp [ihxLift2] at h'
          · obtain ⟨hw, _⟩ := Prod.mk.inj (Sum.inr.inj h')
            have hv := congrArg Fin.val hw; simp at hv
        · exact hxb (ihxLift2_inj i (D_I.matching.val.injective (hy.trans hb'.symm)))
        · exact hxc (ihxLift2_inj i (D_I.matching.val.injective (hy.trans hc'.symm)))
      obtain ⟨w1, rfl⟩ := Fin.exists_succ_eq.mpr hw0
      obtain ⟨w2, hw2⟩ := Fin.exists_succ_eq.mpr (fun h ↦ hw1 (congrArg Fin.succ h))
      exact ⟨.inr (w2, p), by simp [ihxLift2, hw2]⟩
  have hrest_spec : ∀ x, x ≠ a → x ≠ b → x ≠ c →
      D_I.matching.val (ihxLift2 i x) = ihxLift2 i (restFn x) ∧
      restFn (restFn x) = x ∧ restFn x ≠ x ∧
      restFn x ≠ a ∧ restFn x ≠ b ∧ restFn x ≠ c := fun x hxa hxb hxc ↦ by
    have h1 := (hrest_ex x hxa hxb hxc).choose_spec
    have hr : restFn x = (hrest_ex x hxa hxb hxc).choose := dite_eq_left (hrest_ex x hxa hxb hxc)
    rw [← hr] at h1
    have hne : restFn x ≠ x := fun h ↦ D_I.matching.apply_ne _ (h1.trans (congrArg _ h))
    have hne_pt (z : W) (u : Fin (v + 2)) (p : Fin 3) (hu : u = 0 ∨ u = 1)
        (hz : D_I.matching.val (ihxLift2 i z) = .inr (u, p)) : restFn x ≠ z := fun h ↦ by
      have h' := congrArg D_I.matching.val h1
      rw [D_I.matching.apply_apply, h, hz] at h'
      rcases x with _ | ⟨_, _⟩
      · simp [ihxLift2] at h'
      · obtain ⟨hw, _⟩ := Prod.mk.inj (Sum.inr.inj h')
        have hv := congrArg Fin.val hw; rcases hu with rfl | rfl <;> simp at hv
    have hra : restFn x ≠ a := hne_pt a 0 2 (Or.inl rfl) ha'
    have hrb : restFn x ≠ b := hne_pt b 1 1 (Or.inr rfl) hb'
    have hrc : restFn x ≠ c := hne_pt c 1 2 (Or.inr rfl) hc'
    have h2 := (hrest_ex (restFn x) hra hrb hrc).choose_spec
    have hr2 : restFn (restFn x) = (hrest_ex (restFn x) hra hrb hrc).choose :=
      dite_eq_left (hrest_ex (restFn x) hra hrb hrc)
    rw [← hr2] at h2
    have hinv : restFn (restFn x) = x := ihxLift2_inj i <| by
      have h' := congrArg D_I.matching.val h1
      rw [D_I.matching.apply_apply] at h'
      exact h2.symm.trans h'.symm
    exact ⟨h1, hinv, hne, hra, hrb, hrc⟩
  let fnC (x₀ x₁ x₂ : W) : Fin 3 ⊕ W → Fin 3 ⊕ W
    | .inl 0 => .inr x₀ | .inl 1 => .inr x₁ | .inl 2 => .inr x₂
    | .inr x => if x = x₀ then .inl 0 else if x = x₁ then .inl 1
        else if x = x₂ then .inl 2 else .inr (restFn x)
  have hmkC_valid (x₀ x₁ x₂ : W) (h01' : x₀ ≠ x₁) (h02' : x₀ ≠ x₂) (h12' : x₁ ≠ x₂)
      (hmem : ∀ x, x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
      (∀ z, fnC x₀ x₁ x₂ (fnC x₀ x₁ x₂ z) = z) ∧ ∀ z, fnC x₀ x₁ x₂ z ≠ z := by
    refine ⟨fun z ↦ ?_, fun z h ↦ ?_⟩
    · rcases z with k | x
      · fin_cases k <;> simp [fnC, h01'.symm, h02'.symm, h12'.symm]
      · dsimp only [fnC]; split_ifs with hx0 hx1 hx2
        · simp [hx0]
        · simp [hx1]
        · simp [hx2]
        · obtain ⟨hxa, hxb, hxc⟩ := (hmem x).mp ⟨hx0, hx1, hx2⟩
          obtain ⟨_, hi2, _, hra, hrb, hrc⟩ := hrest_spec x hxa hxb hxc
          obtain ⟨hr0, hr1, hr2⟩ := (hmem (restFn x)).mpr ⟨hra, hrb, hrc⟩
          simp [hr0, hr1, hr2, hi2]
    · rcases z with k | x
      · fin_cases k <;> simp [fnC] at h
      · dsimp only [fnC] at h
        split_ifs at h with hx0 hx1 hx2
        obtain ⟨hxa, hxb, hxc⟩ := (hmem x).mp ⟨hx0, hx1, hx2⟩
        exact (hrest_spec x hxa hxb hxc).2.2.1 (Sum.inr.inj h)
  let mkC (x₀ x₁ x₂ : W) (h01' : x₀ ≠ x₁) (h02' : x₀ ≠ x₂) (h12' : x₁ ≠ x₂)
      (hmem : ∀ x, x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
      JacobiDiagram (m + 3) v :=
    ⟨PerfectMatching.congr (ihxSplit3 i)
      (mkPM (fnC x₀ x₁ x₂) (hmkC_valid x₀ x₁ x₂ h01' h02' h12' hmem).1
        (hmkC_valid x₀ x₁ x₂ h01' h02' h12' hmem).2)⟩
  let fnT (x₀ x₁ x₂ : W) :
      Fin 2 ⊕ (Fin 1 × Fin 3) ⊕ W → Fin 2 ⊕ (Fin 1 × Fin 3) ⊕ W
    | .inl 0 => .inr (.inr x₀) | .inl 1 => .inr (.inl (0, 0))
    | .inr (.inl (_, 0)) => .inl 1 | .inr (.inl (_, 1)) => .inr (.inr x₁)
    | .inr (.inl (_, 2)) => .inr (.inr x₂)
    | .inr (.inr x) => if x = x₀ then .inl 0 else if x = x₁ then .inr (.inl (0, 1))
        else if x = x₂ then .inr (.inl (0, 2)) else .inr (.inr (restFn x))
  have hmkT_valid (x₀ x₁ x₂ : W) (h01' : x₀ ≠ x₁) (h02' : x₀ ≠ x₂) (h12' : x₁ ≠ x₂)
      (hmem : ∀ x, x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
      (∀ z, fnT x₀ x₁ x₂ (fnT x₀ x₁ x₂ z) = z) ∧ ∀ z, fnT x₀ x₁ x₂ z ≠ z := by
    refine ⟨fun z ↦ ?_, fun z h ↦ ?_⟩
    · rcases z with k | ⟨⟨u, p⟩ | x⟩
      · fin_cases k <;> simp [fnT]
      · fin_cases u; fin_cases p <;> simp [fnT, h01'.symm, h02'.symm, h12'.symm]
      · dsimp only [fnT]; split_ifs with hx0 hx1 hx2
        · simp [hx0]
        · simp [hx1]
        · simp [hx2]
        · obtain ⟨hxa, hxb, hxc⟩ := (hmem x).mp ⟨hx0, hx1, hx2⟩
          obtain ⟨_, hi2, _, hra, hrb, hrc⟩ := hrest_spec x hxa hxb hxc
          obtain ⟨hr0, hr1, hr2⟩ := (hmem (restFn x)).mpr ⟨hra, hrb, hrc⟩
          simp [hr0, hr1, hr2, hi2]
    · rcases z with k | ⟨⟨u, p⟩ | x⟩
      · fin_cases k <;> simp [fnT] at h
      · fin_cases u; fin_cases p <;> simp [fnT] at h
      · dsimp only [fnT] at h
        split_ifs at h with hx0 hx1 hx2 <;> simp only [Sum.inr.injEq, reduceCtorEq] at h
        obtain ⟨hxa, hxb, hxc⟩ := (hmem x).mp ⟨hx0, hx1, hx2⟩
        exact (hrest_spec x hxa hxb hxc).2.2.1 h
  let mkT (x₀ x₁ x₂ : W) (h01' : x₀ ≠ x₁) (h02' : x₀ ≠ x₂) (h12' : x₁ ≠ x₂)
      (hmem : ∀ x, x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
      JacobiDiagram (m + 2) (v + 1) :=
    ⟨PerfectMatching.congr (ihxSplit2 i)
      (mkPM (fnT x₀ x₁ x₂) (hmkT_valid x₀ x₁ x₂ h01' h02' h12' hmem).1
        (hmkT_valid x₀ x₁ x₂ h01' h02' h12' hmem).2)⟩
  let swLeg : Equiv.Perm (Fin (m + 2) ⊕ Fin (v + 1) × Fin 3) :=
    Equiv.swap (.inl ⟨i.1, by omega⟩) (.inl ⟨i.1 + 1, by omega⟩)
  let mkU (x₀ x₁ x₂ : W) (h01' : x₀ ≠ x₁) (h02' : x₀ ≠ x₂) (h12' : x₁ ≠ x₂)
      (hmem : ∀ x, x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
      JacobiDiagram (m + 2) (v + 1) :=
    ⟨PerfectMatching.congr swLeg (mkT x₀ x₁ x₂ h01' h02' h12' hmem).matching⟩
  let liftLeg : W → Fin (m + 1) ⊕ Fin v × Fin 3 := Sum.map i.succAbove id
  have hliftLeg_inj : Function.Injective liftLeg :=
    Sum.map_injective.mpr ⟨Fin.succAbove_right_injective, Function.injective_id⟩
  have hl_lift (x : W) :
      Sum.map (Fin.succAbove ⟨i.1 + 1, by omega⟩) (Prod.map Fin.succ id) (liftLeg x) =
        ihxSplit2 i (.inr (.inr x)) := by
    rcases x with j | ⟨u, p⟩
    · simp only [liftLeg, Sum.map_inl, ihxSplit2]; congr 1
      by_cases hj : j.1 < i.1
      · rw [Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr hj)]
        rw [Fin.succAbove_of_castSucc_lt ⟨i.1 + 1, by omega⟩ j.castSucc
          (Fin.lt_def.mpr (by dsimp [Fin.castSucc]; omega))]
        rw [ite_eq_left hj]; rfl
      · rw [Fin.succAbove_of_le_castSucc i j (Fin.le_def.mpr (by dsimp [Fin.castSucc]; omega))]
        rw [Fin.succAbove_of_le_castSucc ⟨i.1 + 1, by omega⟩ j.succ
          (Fin.le_def.mpr (by dsimp [Fin.castSucc, Fin.succ]; omega))]
        rw [ite_eq_right hj]; simp [Fin.ext_iff]
    · rfl
  have hl_liftU (x : W) :
      Sum.map (Fin.succAbove ⟨i.1, by omega⟩) (Prod.map Fin.succ id) (liftLeg x) =
        swLeg (ihxSplit2 i (.inr (.inr x))) := by
    rcases x with j | ⟨u, p⟩
    · simp only [liftLeg, Sum.map_inl, ihxSplit2, swLeg, Equiv.coe_fn_mk]
      by_cases hj : j.1 < i.1
      · rw [Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr hj)]
        rw [Fin.succAbove_of_castSucc_lt ⟨i.1, by omega⟩ j.castSucc
          (Fin.lt_def.mpr (by dsimp [Fin.castSucc]; exact hj))]
        rw [ite_eq_left hj]
        have hne1 : (.inl ⟨j.1, by omega⟩ : Fin (m + 2) ⊕ Fin (v + 1) × Fin 3) ≠
            .inl ⟨i.1, by omega⟩ := by simp [Fin.ext_iff]; omega
        have hne2 : (.inl ⟨j.1, by omega⟩ : Fin (m + 2) ⊕ Fin (v + 1) × Fin 3) ≠
            .inl ⟨i.1 + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; rfl
      · rw [Fin.succAbove_of_le_castSucc i j (Fin.le_def.mpr (by dsimp [Fin.castSucc]; omega))]
        rw [Fin.succAbove_of_le_castSucc ⟨i.1, by omega⟩ j.succ
          (Fin.le_def.mpr (by dsimp [Fin.castSucc, Fin.succ]; omega))]
        rw [ite_eq_right hj]
        have hne1 : (.inl ⟨j.1 + 2, by omega⟩ : Fin (m + 2) ⊕ Fin (v + 1) × Fin 3) ≠
            .inl ⟨i.1, by omega⟩ := by simp [Fin.ext_iff]; omega
        have hne2 : (.inl ⟨j.1 + 2, by omega⟩ : Fin (m + 2) ⊕ Fin (v + 1) × Fin 3) ≠
            .inl ⟨i.1 + 1, by omega⟩ := by simp [Fin.ext_iff]; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        simp [Fin.ext_iff]
    · simp [liftLeg, ihxSplit2, swLeg, Equiv.swap_apply_of_ne_of_ne]
  have hs_lift (k₀ : Fin (m + 2)) (hk₀ : k₀.1 = i.1 ∨ k₀.1 = i.1 + 1) (x : W) :
      Sum.map (fun j : Fin (m + 1) ↦ if j.1 < k₀.1 then ⟨j.1, by omega⟩
          else ⟨j.1 + 2, by omega⟩) id (liftLeg x) =
        ihxSplit3 i (.inr x) := by
    rcases x with j | ⟨u, p⟩
    · simp only [liftLeg, Sum.map_inl, ihxSplit3]; congr 1
      by_cases hj : j.1 < i.1
      · rw [Fin.succAbove_of_castSucc_lt i j (Fin.lt_def.mpr hj)]
        rw [ite_eq_left hj]
        dsimp; rw [ite_eq_left (by omega)]
      · rw [Fin.succAbove_of_le_castSucc i j (Fin.le_def.mpr (by dsimp [Fin.castSucc]; omega))]
        rw [ite_eq_right hj]
        dsimp; rw [ite_eq_right (by omega)]
    · rfl
  have hl_i : Sum.map (Fin.succAbove ⟨i.1 + 1, by omega⟩) (Prod.map Fin.succ id)
      (.inl ⟨i.1, by omega⟩ : Fin (m + 1) ⊕ Fin v × Fin 3) =
      ihxSplit2 i (.inl 0) := by
    simp [Fin.succAbove, Fin.lt_def, ihxSplit2, Fin.ext_iff]
  have hl_iU : Sum.map (Fin.succAbove ⟨i.1, by omega⟩) (Prod.map Fin.succ id)
      (.inl ⟨i.1, by omega⟩ : Fin (m + 1) ⊕ Fin v × Fin 3) =
      swLeg (ihxSplit2 i (.inl 0)) := by
    simp [Fin.succAbove, Fin.lt_def, ihxSplit2, swLeg, Fin.ext_iff]
  have hs_iT : Sum.map (fun j : Fin (m + 1) ↦ if j.1 < i.1 + 1 then ⟨j.1, by omega⟩
        else ⟨j.1 + 2, by omega⟩) id (.inl ⟨i.1, by omega⟩ : Fin (m + 1) ⊕ Fin v × Fin 3) =
      ihxSplit3 i (.inl 0) := by
    simp [ihxSplit3]
  have hs_iU : Sum.map (fun j : Fin (m + 1) ↦ if j.1 < i.1 then ⟨j.1, by omega⟩
        else ⟨j.1 + 2, by omega⟩) id (.inl ⟨i.1, by omega⟩ : Fin (m + 1) ⊕ Fin v × Fin 3) =
      ihxSplit3 i (.inl 2) := by
    simp [ihxSplit3]
  have hs_lift_T := hs_lift ⟨i.1 + 1, by omega⟩ (Or.inr rfl)
  have hs_lift_U := hs_lift ⟨i.1, by omega⟩ (Or.inl rfl)
  have hstuT (x₀ x₁ x₂ : W) (h01' : x₀ ≠ x₁) (h02' : x₀ ≠ x₂) (h12' : x₁ ≠ x₂)
      (hmem : ∀ x, x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
      JacobiDiagram.IsSTUTriple (mkT x₀ x₁ x₂ h01' h02' h12' hmem)
        (mkC x₀ x₁ x₂ h01' h02' h12' hmem) (mkC x₀ x₂ x₁ h02' h01' h12'.symm
          (fun x ↦ by simpa [and_comm, and_left_comm, and_assoc] using hmem x)) := by
    refine ⟨⟨i.1 + 1, by omega⟩, liftLeg x₁, liftLeg x₂, ?_⟩
    have hsl (z) : (mkT x₀ x₁ x₂ h01' h02' h12' hmem).matching.val z =
        ihxSplit2 i (fnT x₀ x₁ x₂ ((ihxSplit2 i).symm z)) := by simp [mkT, mkPM]
    have hsc1 (z) : (mkC x₀ x₁ x₂ h01' h02' h12' hmem).matching.val z =
        ihxSplit3 i (fnC x₀ x₁ x₂ ((ihxSplit3 i).symm z)) := by simp [mkC, mkPM]
    have hsc2 (z) : (mkC x₀ x₂ x₁ h02' h01' h12'.symm
          (fun x ↦ by simpa [and_comm, and_left_comm, and_assoc] using hmem x)).matching.val z =
        ihxSplit3 i (fnC x₀ x₂ x₁ ((ihxSplit3 i).symm z)) := by simp [mkC, mkPM]
    have hsi : (ihxSplit2 (m := m) (v := v) i).symm (.inl ⟨i.1 + 1, by omega⟩) = .inl 1 := by
      dsimp [ihxSplit2]; split_ifs with h1 h2 <;> [omega; simp; omega]
    have hsi0 : (ihxSplit3 (m := m) (v := v) i).symm (.inl ⟨i.1 + 1, by omega⟩) = .inl 1 := by
      dsimp [ihxSplit3]; split_ifs with h1 h2 <;> [omega; simp; omega]
    have hsi1 : (ihxSplit3 (m := m) (v := v) i).symm (.inl ⟨i.1 + 2, by omega⟩) = .inl 2 := by
      dsimp [ihxSplit3]; split_ifs with h1 h2 <;> [omega; simp; omega]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsl, hsi]; rfl
    · rw [hsl]; simp [ihxSplit2, fnT, hl_lift]
    · rw [hsl]; simp [ihxSplit2, fnT, hl_lift]
    · rw [hsc1, hsi0]; dsimp only [fnC]; rw [hs_lift_T]
    · rw [hsc1, hsi1]; dsimp only [fnC]; rw [hs_lift_T]
    · rw [hsc2, hsi0]; dsimp only [fnC]; rw [hs_lift_T]
    · rw [hsc2, hsi1]; dsimp only [fnC]; rw [hs_lift_T]
    · intro x hx1 hx2
      rcases x with j | ⟨u, p⟩
      · by_cases hji : j.1 = i.1
        · have hjeq : (⟨j.1, j.isLt⟩ : Fin (m + 1)) = ⟨i.1, by omega⟩ := Fin.ext hji
          rw [show Sum.inl j = (.inl ⟨i.1, by omega⟩ : Fin (m + 1) ⊕ Fin v × Fin 3) from
            congrArg Sum.inl hjeq]
          refine ⟨liftLeg x₀, ?_, ?_, ?_⟩
          · rw [hl_i, hsl, Equiv.symm_apply_apply]; simp [fnT, hl_lift]
          · rw [hs_iT, hsc1, Equiv.symm_apply_apply]; dsimp only [fnC]; rw [hs_lift_T]
          · rw [hs_iT, hsc2, Equiv.symm_apply_apply]; dsimp only [fnC]; rw [hs_lift_T]
        · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Fin.ext_iff.ne.mpr hji)
          have hxj : Sum.inl j = liftLeg (.inl j') := congrArg Sum.inl hj'.symm
          rw [hxj] at hx1 hx2 ⊢
          have hjx1 : (.inl j' : W) ≠ x₁ := fun h ↦ hx1 (congrArg liftLeg h)
          have hjx2 : (.inl j' : W) ≠ x₂ := fun h ↦ hx2 (congrArg liftLeg h)
          by_cases hjx0 : (.inl j' : W) = x₀
          · refine ⟨.inl ⟨i.1, by omega⟩, ?_, ?_, ?_⟩
            · rw [hl_lift, hsl, Equiv.symm_apply_apply]; simp [fnT, hjx0, hl_i]
            · rw [hs_lift_T, hsc1, Equiv.symm_apply_apply]; simp [fnC, hjx0, ihxSplit3]
            · rw [hs_lift_T, hsc2, Equiv.symm_apply_apply]; simp [fnC, hjx0, ihxSplit3]
          · obtain ⟨hxa, hxb, hxc⟩ := (hmem (.inl j')).mp ⟨hjx0, hjx1, hjx2⟩
            refine ⟨liftLeg (restFn (.inl j')), ?_, ?_, ?_⟩
            · rw [hl_lift, hsl, Equiv.symm_apply_apply]; simp [fnT, hjx0, hjx1, hjx2, hl_lift]
            · rw [hs_lift_T, hsc1, Equiv.symm_apply_apply]
              simp only [fnC, hjx0, hjx1, hjx2, ite_false]; rw [hs_lift_T]
            · rw [hs_lift_T, hsc2, Equiv.symm_apply_apply]
              simp only [fnC, hjx0, hjx2, hjx1, ite_false]; rw [hs_lift_T]
      · have hxu : Sum.inr (u, p) = liftLeg (.inr (u, p)) := rfl
        rw [hxu] at hx1 hx2 ⊢
        have hux1 : (.inr (u, p) : W) ≠ x₁ := fun h ↦ hx1 (congrArg liftLeg h)
        have hux2 : (.inr (u, p) : W) ≠ x₂ := fun h ↦ hx2 (congrArg liftLeg h)
        by_cases hux0 : (.inr (u, p) : W) = x₀
        · refine ⟨.inl ⟨i.1, by omega⟩, ?_, ?_, ?_⟩
          · rw [hl_lift, hsl, Equiv.symm_apply_apply]; simp [fnT, hux0, hl_i]
          · rw [hs_lift_T, hsc1, Equiv.symm_apply_apply]; simp [fnC, hux0, ihxSplit3]
          · rw [hs_lift_T, hsc2, Equiv.symm_apply_apply]; simp [fnC, hux0, ihxSplit3]
        · refine ⟨liftLeg (restFn (.inr (u, p))), ?_, ?_, ?_⟩
          · rw [hl_lift, hsl, Equiv.symm_apply_apply]; simp [fnT, hux0, hux1, hux2, hl_lift]
          · rw [hs_lift_T, hsc1, Equiv.symm_apply_apply]
            simp only [fnC, hux0, hux1, hux2, ite_false]; rw [hs_lift_T]
          · rw [hs_lift_T, hsc2, Equiv.symm_apply_apply]
            simp only [fnC, hux0, hux2, hux1, ite_false]; rw [hs_lift_T]
  have hstuU (x₀ x₁ x₂ : W) (h01' : x₀ ≠ x₁) (h02' : x₀ ≠ x₂) (h12' : x₁ ≠ x₂)
      (hmem : ∀ x, x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c) :
      JacobiDiagram.IsSTUTriple (mkU x₀ x₁ x₂ h01' h02' h12' hmem)
        (mkC x₁ x₂ x₀ h12' h01'.symm h02'.symm
          (fun x ↦ by simpa [and_comm, and_left_comm, and_assoc] using hmem x))
        (mkC x₂ x₁ x₀ h12'.symm h02'.symm h01'.symm
          (fun x ↦ by simpa [and_comm, and_left_comm, and_assoc] using hmem x)) := by
    refine ⟨⟨i.1, by omega⟩, liftLeg x₁, liftLeg x₂, ?_⟩
    have hsl (z) : (mkU x₀ x₁ x₂ h01' h02' h12' hmem).matching.val z =
        swLeg (ihxSplit2 i (fnT x₀ x₁ x₂ ((ihxSplit2 i).symm (swLeg.symm z)))) := by
      simp [mkU, mkT, mkPM]
    have hsc1 (z) : (mkC x₁ x₂ x₀ h12' h01'.symm h02'.symm
          (fun x ↦ by simpa [and_comm, and_left_comm, and_assoc] using hmem x)).matching.val z =
        ihxSplit3 i (fnC x₁ x₂ x₀ ((ihxSplit3 i).symm z)) := by simp [mkC, mkPM]
    have hsc2 (z) : (mkC x₂ x₁ x₀ h12'.symm h02'.symm h01'.symm
          (fun x ↦ by simpa [and_comm, and_left_comm, and_assoc] using hmem x)).matching.val z =
        ihxSplit3 i (fnC x₂ x₁ x₀ ((ihxSplit3 i).symm z)) := by simp [mkC, mkPM]
    have hsw0 : swLeg.symm (.inl ⟨i.1, by omega⟩) = .inl ⟨i.1 + 1, by omega⟩ := by simp [swLeg]
    have hsi : (ihxSplit2 (m := m) (v := v) i).symm (.inl ⟨i.1 + 1, by omega⟩) = .inl 1 := by
      dsimp [ihxSplit2]; split_ifs with h1 h2 <;> [omega; simp; omega]
    have hsi0 : (ihxSplit3 (m := m) (v := v) i).symm (.inl ⟨i.1, by omega⟩) = .inl 0 := by
      dsimp [ihxSplit3]; split_ifs with h1 h2 <;> [omega; simp; omega]
    have hsi1 : (ihxSplit3 (m := m) (v := v) i).symm (.inl ⟨i.1 + 1, by omega⟩) = .inl 1 := by
      dsimp [ihxSplit3]; split_ifs with h1 h2 <;> [omega; simp; omega]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hsl, hsw0, hsi]; simp [fnT, ihxSplit2, swLeg, Equiv.swap_apply_def]
    · rw [hsl]; simp [swLeg, Equiv.swap_apply_def, ihxSplit2, fnT, hl_liftU]
    · rw [hsl]; simp [swLeg, Equiv.swap_apply_def, ihxSplit2, fnT, hl_liftU]
    · rw [hsc1, hsi0]; dsimp only [fnC]; rw [hs_lift_U]
    · rw [hsc1, hsi1]; dsimp only [fnC]; rw [hs_lift_U]
    · rw [hsc2, hsi0]; dsimp only [fnC]; rw [hs_lift_U]
    · rw [hsc2, hsi1]; dsimp only [fnC]; rw [hs_lift_U]
    · intro x hx1 hx2
      rcases x with j | ⟨u, p⟩
      · by_cases hji : j.1 = i.1
        · have hjeq : (⟨j.1, j.isLt⟩ : Fin (m + 1)) = ⟨i.1, by omega⟩ := Fin.ext hji
          rw [show Sum.inl j = (.inl ⟨i.1, by omega⟩ : Fin (m + 1) ⊕ Fin v × Fin 3) from
            congrArg Sum.inl hjeq]
          refine ⟨liftLeg x₀, ?_, ?_, ?_⟩
          · rw [hl_iU, hsl, swLeg.symm_apply_apply]
            simp [Equiv.symm_apply_apply, fnT, hl_liftU]
          · rw [hs_iU, hsc1, Equiv.symm_apply_apply]; dsimp only [fnC]; rw [hs_lift_U]
          · rw [hs_iU, hsc2, Equiv.symm_apply_apply]; dsimp only [fnC]; rw [hs_lift_U]
        · obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq (Fin.ext_iff.ne.mpr hji)
          have hxj : Sum.inl j = liftLeg (.inl j') := congrArg Sum.inl hj'.symm
          rw [hxj] at hx1 hx2 ⊢
          have hjx1 : (.inl j' : W) ≠ x₁ := fun h ↦ hx1 (congrArg liftLeg h)
          have hjx2 : (.inl j' : W) ≠ x₂ := fun h ↦ hx2 (congrArg liftLeg h)
          by_cases hjx0 : (.inl j' : W) = x₀
          · refine ⟨.inl ⟨i.1, by omega⟩, ?_, ?_, ?_⟩
            · rw [hl_liftU, hsl, swLeg.symm_apply_apply]
              simp [Equiv.symm_apply_apply, fnT, hjx0, hl_iU]
            · rw [hs_lift_U, hsc1, Equiv.symm_apply_apply]; dsimp only [fnC]
              rw [hjx0, ite_eq_right h01', ite_eq_right h02', ite_eq_left rfl]; simp [ihxSplit3]
            · rw [hs_lift_U, hsc2, Equiv.symm_apply_apply]; dsimp only [fnC]
              rw [hjx0, ite_eq_right h02', ite_eq_right h01', ite_eq_left rfl]; simp [ihxSplit3]
          · refine ⟨liftLeg (restFn (.inl j')), ?_, ?_, ?_⟩
            · rw [hl_liftU, hsl, swLeg.symm_apply_apply]
              simp [Equiv.symm_apply_apply, fnT, hjx0, hjx1, hjx2, hl_liftU]
            · rw [hs_lift_U, hsc1, Equiv.symm_apply_apply]
              simp only [fnC, hjx0, hjx1, hjx2, ite_false]; rw [hs_lift_U]
            · rw [hs_lift_U, hsc2, Equiv.symm_apply_apply]
              simp only [fnC, hjx0, hjx2, hjx1, ite_false]; rw [hs_lift_U]
      · have hxu : Sum.inr (u, p) = liftLeg (.inr (u, p)) := rfl
        rw [hxu] at hx1 hx2 ⊢
        have hux1 : (.inr (u, p) : W) ≠ x₁ := fun h ↦ hx1 (congrArg liftLeg h)
        have hux2 : (.inr (u, p) : W) ≠ x₂ := fun h ↦ hx2 (congrArg liftLeg h)
        by_cases hux0 : (.inr (u, p) : W) = x₀
        · refine ⟨.inl ⟨i.1, by omega⟩, ?_, ?_, ?_⟩
          · rw [hl_liftU, hsl, swLeg.symm_apply_apply]
            simp [Equiv.symm_apply_apply, fnT, hux0, hl_iU]
          · rw [hs_lift_U, hsc1, Equiv.symm_apply_apply]; dsimp only [fnC]
            rw [hux0, ite_eq_right h01', ite_eq_right h02', ite_eq_left rfl]; simp [ihxSplit3]
          · rw [hs_lift_U, hsc2, Equiv.symm_apply_apply]; dsimp only [fnC]
            rw [hux0, ite_eq_right h02', ite_eq_right h01', ite_eq_left rfl]; simp [ihxSplit3]
        · refine ⟨liftLeg (restFn (.inr (u, p))), ?_, ?_, ?_⟩
          · rw [hl_liftU, hsl, swLeg.symm_apply_apply]
            simp [Equiv.symm_apply_apply, fnT, hux0, hux1, hux2, hl_liftU]
          · rw [hs_lift_U, hsc1, Equiv.symm_apply_apply]
            simp only [fnC, hux0, hux1, hux2, ite_false]; rw [hs_lift_U]
          · rw [hs_lift_U, hsc2, Equiv.symm_apply_apply]
            simp only [fnC, hux0, hux2, hux1, ite_false]; rw [hs_lift_U]
  have hstuD (D : JacobiDiagram (m + 1) (v + 2)) (x₀ x₁ x₂ : W)
      (h01' : x₀ ≠ x₁) (h02' : x₀ ≠ x₂) (h12' : x₁ ≠ x₂)
      (hmem : ∀ x, x ≠ x₀ ∧ x ≠ x₁ ∧ x ≠ x₂ ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c)
      (hd00 : D.matching.val (.inr (0, 0)) = .inr (1, 0))
      (hd01 : D.matching.val (.inl i) = .inr (0, 1))
      (hd02 : D.matching.val (.inr (0, 2)) = ihxLift2 i x₀)
      (hd11 : D.matching.val (.inr (1, 1)) = ihxLift2 i x₁)
      (hd12 : D.matching.val (.inr (1, 2)) = ihxLift2 i x₂)
      (hdrest : ∀ x, x ≠ a → x ≠ b → x ≠ c →
        D.matching.val (ihxLift2 i x) = ihxLift2 i (restFn x)) :
      ∃ D_rot : JacobiDiagram (m + 1) (v + 2), D.IsVertexIso D_rot ∧
        JacobiDiagram.IsSTUTriple D_rot (mkT x₀ x₁ x₂ h01' h02' h12' hmem)
          (mkU x₀ x₁ x₂ h01' h02' h12' hmem) := by
    let rot0 : Equiv.Perm (Fin (m + 1) ⊕ Fin (v + 2) × Fin 3) :=
      ⟨fun | .inl k => .inl k | .inr (w, p) => .inr (w, if w = 0 then (finRotate 3)⁻¹ p else p),
       fun | .inl k => .inl k | .inr (w, p) => .inr (w, if w = 0 then finRotate 3 p else p),
       fun z ↦ by rcases z with _ | ⟨w, p⟩ <;> simp; split_ifs <;> simp,
       fun z ↦ by rcases z with _ | ⟨w, p⟩ <;> simp; split_ifs <;> simp⟩
    let D_rot : JacobiDiagram (m + 1) (v + 2) := ⟨PerfectMatching.congr rot0 D.matching⟩
    have hiso : D.IsVertexIso D_rot := by
      have h2 : ((finRotate 3 ^ 2 : Equiv.Perm (Fin 3)) : Fin 3 → Fin 3) = (finRotate 3)⁻¹ := by
        decide
      refine ⟨0, Equiv.refl _, fun w ↦ if w = 0 then 2 else 0,
        congrArg (fun f ↦ PerfectMatching.congr f D.matching) (Equiv.ext fun z ↦ ?_)⟩
      rcases z with _ | ⟨w, p⟩
      · simp [rot0]
      · by_cases hw : w = 0 <;> simp [rot0, hw, h2]
    have hrot_lift (y : W) : rot0 (ihxLift2 i y) = ihxLift2 i y := by
      rcases y with _ | ⟨_, _⟩ <;> simp [rot0, ihxLift2]
    have hrot_symm_lift (y : W) : rot0.symm (ihxLift2 i y) = ihxLift2 i y := by
      rcases y with _ | ⟨_, _⟩ <;> simp [rot0, ihxLift2]
    refine ⟨D_rot, hiso, i, ihxLiftW x₀, .inr (0, 0), ?_⟩
    have hsl (z) : (mkT x₀ x₁ x₂ h01' h02' h12' hmem).matching.val z =
        ihxSplit2 i (fnT x₀ x₁ x₂ ((ihxSplit2 i).symm z)) := by simp [mkT, mkPM]
    have hsu (z) : (mkU x₀ x₁ x₂ h01' h02' h12' hmem).matching.val z =
        swLeg (ihxSplit2 i (fnT x₀ x₁ x₂ ((ihxSplit2 i).symm (swLeg.symm z)))) := by
      simp [mkU, mkT, mkPM]
    have hne_sw (y : W) : ihxSplit2 i (.inr (.inr y)) ≠ .inl ⟨i.1, by omega⟩ ∧
        ihxSplit2 i (.inr (.inr y)) ≠ .inl ⟨i.1 + 1, by omega⟩ := by
      rcases y with j | ⟨u, p⟩
      · dsimp [ihxSplit2]
        by_cases hj : j.1 < i.1
        · rw [ite_eq_left hj]; simp [Fin.ext_iff]; omega
        · rw [ite_eq_right hj]; simp [Fin.ext_iff]; omega
      · simp [ihxSplit2]
    have hll (y : W) : Sum.map i.succAbove (Prod.map Fin.succ id) (ihxLiftW y) =
        ihxLift2 i y := by rcases y with _ | ⟨_, _⟩ <;> rfl
    have hsi0 : (ihxSplit2 (m := m) (v := v) i).symm (.inl ⟨i.1, by omega⟩) = .inl 0 := by
      dsimp [ihxSplit2]; rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    have hsw1 : swLeg.symm (.inl ⟨i.1 + 1, by omega⟩) = .inl ⟨i.1, by omega⟩ := by simp [swLeg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [D_rot, rot0, hd01]
    · rw [hll]; simp only [D_rot, PerfectMatching.congr_val_apply]
      rw [show rot0.symm (.inr (0, 1)) = .inr (0, 2) from by simp [rot0], hd02, hrot_lift]
    · simp [D_rot, rot0, hd00]
    · rw [hsl, hsi0]; exact ihxSplit2_ihxLiftW i x₀
    · rw [hsl]; simp [ihxSplit2, fnT]
    · rw [hsu]; simp [swLeg, Equiv.swap_apply_def, ihxSplit2, fnT]
    · rw [hsu, hsw1, hsi0]; dsimp only [fnT, swLeg]
      rw [Equiv.swap_apply_of_ne_of_ne (hne_sw x₀).1 (hne_sw x₀).2]; exact ihxSplit2_ihxLiftW i x₀
    · intro x hx0 hx10
      have hor : (x = .inr (0, 1)) ∨ (x = .inr (0, 2)) ∨ (∃ x' : W, x = ihxLiftW x') := by
        rcases x with j | ⟨u, p⟩
        · exact Or.inr (Or.inr ⟨.inl j, rfl⟩)
        · rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
          · fin_cases p
            · exact absurd rfl hx10
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨.inr (u', p), rfl⟩)
      rcases hor with rfl | rfl | ⟨x', rfl⟩
      · refine ⟨ihxLiftW x₁, ?_, ?_, ?_⟩
        · rw [hll, Sum.map_inr, Prod.map_apply, Fin.succ_zero_eq_one, id_eq]
          simp only [D_rot, PerfectMatching.congr_val_apply]
          rw [show rot0.symm (.inr (1, 1)) = .inr (1, 1) from by simp [rot0], hd11, hrot_lift]
        · rw [hsl]; exact (ihxSplit2_ihxLiftW i x₁ : _)
        · rw [hsu, Sum.map_inr, id_eq, show swLeg.symm (.inr (0, 1)) = .inr (0, 1) from by
            simp [swLeg, Equiv.swap_apply_def]]
          rw [show (ihxSplit2 i).symm (.inr (0, 1)) = .inr (.inl (0, 1)) from rfl]
          dsimp only [fnT, swLeg]
          rw [Equiv.swap_apply_of_ne_of_ne (hne_sw x₁).1 (hne_sw x₁).2]
          exact ihxSplit2_ihxLiftW i x₁
      · refine ⟨ihxLiftW x₂, ?_, ?_, ?_⟩
        · rw [hll, Sum.map_inr, Prod.map_apply, Fin.succ_zero_eq_one, id_eq]
          simp only [D_rot, PerfectMatching.congr_val_apply]
          rw [show rot0.symm (.inr (1, 2)) = .inr (1, 2) from by simp [rot0], hd12, hrot_lift]
        · rw [hsl]; exact (ihxSplit2_ihxLiftW i x₂ : _)
        · rw [hsu, Sum.map_inr, id_eq, show swLeg.symm (.inr (0, 2)) = .inr (0, 2) from by
            simp [swLeg, Equiv.swap_apply_def]]
          rw [show (ihxSplit2 i).symm (.inr (0, 2)) = .inr (.inl (0, 2)) from rfl]
          dsimp only [fnT, swLeg]
          rw [Equiv.swap_apply_of_ne_of_ne (hne_sw x₂).1 (hne_sw x₂).2]
          exact ihxSplit2_ihxLiftW i x₂
      · have hx'0 : x' ≠ x₀ := fun h ↦ hx0 (congrArg ihxLiftW h)
        have hd11' : D.matching.val (ihxLift2 i x₁) = .inr (1, 1) := by
          rw [← hd11, D.matching.apply_apply]
        have hd12' : D.matching.val (ihxLift2 i x₂) = .inr (1, 2) := by
          rw [← hd12, D.matching.apply_apply]
        by_cases hx'1 : x' = x₁
        · subst hx'1
          refine ⟨.inr (0, 1), ?_, ?_, ?_⟩
          · rw [hll, show D_rot.matching.val (ihxLift2 i x') =
                rot0 (D.matching.val (rot0.symm (ihxLift2 i x'))) from by simp [D_rot],
              hrot_symm_lift, hd11']; simp [rot0]
          · rw [hsl, ← ihxSplit2_ihxLiftW, Equiv.symm_apply_apply]
            dsimp only [fnT]; simp [h01'.symm, ihxSplit2]
          · rw [hsu, ← ihxSplit2_ihxLiftW]; dsimp only [swLeg]
            rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (hne_sw x').1 (hne_sw x').2,
              Equiv.symm_apply_apply]
            dsimp only [fnT]; simp [h01'.symm, ihxSplit2, Equiv.swap_apply_def]
        · by_cases hx'2 : x' = x₂
          · subst hx'2
            refine ⟨.inr (0, 2), ?_, ?_, ?_⟩
            · rw [hll, show D_rot.matching.val (ihxLift2 i x') =
                  rot0 (D.matching.val (rot0.symm (ihxLift2 i x'))) from by simp [D_rot],
                hrot_symm_lift, hd12']; simp [rot0]
            · rw [hsl, ← ihxSplit2_ihxLiftW, Equiv.symm_apply_apply]
              dsimp only [fnT]; simp [h02'.symm, h12'.symm, ihxSplit2]
            · rw [hsu, ← ihxSplit2_ihxLiftW]; dsimp only [swLeg]
              rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (hne_sw x').1 (hne_sw x').2,
                Equiv.symm_apply_apply]
              dsimp only [fnT]; simp [h02'.symm, h12'.symm, ihxSplit2, Equiv.swap_apply_def]
          · obtain ⟨hxa, hxb, hxc⟩ := (hmem x').mp ⟨hx'0, hx'1, hx'2⟩
            refine ⟨ihxLiftW (restFn x'), ?_, ?_, ?_⟩
            · rw [hll, hll, show D_rot.matching.val (ihxLift2 i x') =
                rot0 (D.matching.val (rot0.symm (ihxLift2 i x'))) from by simp [D_rot],
                hrot_symm_lift, hdrest x' hxa hxb hxc, hrot_lift]
            · rw [hsl, ← ihxSplit2_ihxLiftW, Equiv.symm_apply_apply]
              dsimp only [fnT]; simp only [hx'0, hx'1, hx'2, ite_false]
              exact ihxSplit2_ihxLiftW i (restFn x')
            · have hsw_x : swLeg.symm (ihxSplit2 i (.inr (.inr x'))) =
                  ihxSplit2 i (.inr (.inr x')) := by
                rw [Equiv.symm_swap]
                exact Equiv.swap_apply_of_ne_of_ne (hne_sw x').1 (hne_sw x').2
              rw [hsu, ← ihxSplit2_ihxLiftW, hsw_x, Equiv.symm_apply_apply]
              dsimp only [fnT]; simp only [hx'0, hx'1, hx'2, ite_false]
              rw [Equiv.swap_apply_of_ne_of_ne (hne_sw (restFn x')).1 (hne_sw (restFn x')).2,
                ihxSplit2_ihxLiftW]
  have hmem_abc : ∀ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c := fun _ ↦ Iff.rfl
  have hmem_cab : ∀ x, x ≠ c ∧ x ≠ a ∧ x ≠ b ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c := fun _ ↦ by tauto
  have hmem_bca : ∀ x, x ≠ b ∧ x ≠ c ∧ x ≠ a ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c := fun _ ↦ by tauto
  let σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (v + 2) × Fin 3) :=
    Equiv.swap (.inr (0, 2)) (.inr (1, 1)) * Equiv.swap (.inr (1, 1)) (.inr (1, 2))
  have hσ_spec : D_H.matching = PerfectMatching.congr σ D_I.matching ∧
      D_X.matching = PerfectMatching.congr (σ ^ 2) D_I.matching := by
    simpa [JacobiDiagram.IsIHXTripleAt, σ] using hIHX.2.2
  have hσ_ext : ∀ y : W, σ (ihxLift2 i y) = ihxLift2 i y ∧ σ.symm (ihxLift2 i y) = ihxLift2 i y :=
    fun y ↦ by
      simp only [σ, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
      rcases y with j | ⟨u, p⟩
      · simp [ihxLift2, Equiv.swap_apply_def]
      · have hne0 : u.succ.succ ≠ (0 : Fin (v + 2)) := Fin.succ_ne_zero _
        have hne1 : u.succ.succ ≠ (1 : Fin (v + 2)) := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [ihxLift2, Equiv.swap_apply_def, hne0, hne1]
  have hσ_fix (z) (hz : z ≠ .inr (0, 2) ∧ z ≠ .inr (1, 1) ∧ z ≠ .inr (1, 2)) :
      σ z = z ∧ σ.symm z = z := by
    simp only [σ, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    simp [Equiv.swap_apply_def, hz.1, hz.2.1, hz.2.2]
  have hσ_i := hσ_fix (.inl i) (by simp); have hσ_01 := hσ_fix (.inr (0, 1)) (by simp)
  have hσ_00 := hσ_fix (.inr (0, 0)) (by simp); have hσ_10 := hσ_fix (.inr (1, 0)) (by simp)
  have hσ_rot : σ.symm (.inr (0, 2)) = .inr (1, 2) ∧ σ.symm (.inr (1, 1)) = .inr (0, 2) ∧
      σ.symm (.inr (1, 2)) = .inr (1, 1) ∧ (σ ^ 2).symm (.inr (0, 2)) = .inr (1, 1) ∧
      (σ ^ 2).symm (.inr (1, 1)) = .inr (1, 2) ∧ (σ ^ 2).symm (.inr (1, 2)) = .inr (0, 2) := by
    simp only [σ, pow_two, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_swap]
    simp [Equiv.swap_apply_def]
  obtain ⟨DI_r, hDI_iso, hDI_stu⟩ := hstuD D_I a b c hab hac hbc hmem_abc h00 hi ha hb hc
    fun x hxa hxb hxc ↦ (hrest_spec x hxa hxb hxc).1
  obtain ⟨DH_r, hDH_iso, hDH_stu⟩ := hstuD D_H c a b hac.symm hbc.symm hab hmem_cab
    (by simp [hσ_spec.1, hσ_00.2, h00, hσ_10.1]) (by simp [hσ_spec.1, hσ_i.2, hi, hσ_01.1])
    (by simp [hσ_spec.1, hσ_rot.1, hc, (hσ_ext c).1])
    (by simp [hσ_spec.1, hσ_rot.2.1, ha, (hσ_ext a).1])
    (by simp [hσ_spec.1, hσ_rot.2.2.1, hb, (hσ_ext b).1]) fun x hxa hxb hxc ↦ by
      simp [hσ_spec.1, (hσ_ext x).2, (hrest_spec x hxa hxb hxc).1, (hσ_ext (restFn x)).1]
  obtain ⟨DX_r, hDX_iso, hDX_stu⟩ := hstuD D_X b c a hbc hab.symm hac.symm hmem_bca
    (by simp [hσ_spec.2, pow_two, hσ_00.2, h00, hσ_10.1])
    (by simp [hσ_spec.2, pow_two, hσ_i.2, hi, hσ_01.1])
    (by simp only [hσ_spec.2, PerfectMatching.congr_val_apply, hσ_rot.2.2.2.1, hb]
        simp [pow_two, (hσ_ext b).1])
    (by simp only [hσ_spec.2, PerfectMatching.congr_val_apply, hσ_rot.2.2.2.2.1, hc]
        simp [pow_two, (hσ_ext c).1])
    (by simp only [hσ_spec.2, PerfectMatching.congr_val_apply, hσ_rot.2.2.2.2.2, ha]
        simp [pow_two, (hσ_ext a).1]) fun x hxa hxb hxc ↦ by
      simp [hσ_spec.2, pow_two, (hσ_ext x).2, (hrest_spec x hxa hxb hxc).1,
        (hσ_ext (restFn x)).1]
  have eI : Φ D_I = Φ DI_r := hIso hDI_iso; have eH : Φ D_H = Φ DH_r := hIso hDH_iso
  have eX : Φ D_X = Φ DX_r := hIso hDX_iso
  have sI : Φ DI_r = Φ (mkT _ _ _ hab hac hbc hmem_abc) - _ := hSTU hDI_stu
  have sH : Φ DH_r = Φ (mkT _ _ _ hac.symm hbc.symm hab hmem_cab) - _ := hSTU hDH_stu
  have sX : Φ DX_r = Φ (mkT _ _ _ hbc hab.symm hac.symm hmem_bca) - _ := hSTU hDX_stu
  have tI := hSTU (hstuT _ _ _ hab hac hbc hmem_abc)
  have uI := hSTU (hstuU _ _ _ hab hac hbc hmem_abc)
  have tH := hSTU (hstuT _ _ _ hac.symm hbc.symm hab hmem_cab)
  have uH := hSTU (hstuU _ _ _ hac.symm hbc.symm hab hmem_cab)
  have tX := hSTU (hstuT _ _ _ hbc hab.symm hac.symm hmem_bca)
  have uX := hSTU (hstuU _ _ _ hbc hab.symm hac.symm hmem_bca)
  dsimp only at sI sH sX tI uI tH uH tX uX
  rw [eI, eH, eX, sI, sH, sX, tI, uI, tH, uH, tX, uX]; abel

private theorem stu_implies_ihx_01 {M : Type*} [AddCommGroup M]
    (Φ : ∀ {m v : ℕ}, JacobiDiagram m v → M)
    (hIso : SatisfiesVertexIso Φ) (hSTU : SatisfiesSTU Φ)
    {m v : ℕ} {D_I D_H D_X : JacobiDiagram (m + 1) (v + 2)}
    (hIHX : JacobiDiagram.IsIHXTripleAt D_I D_H D_X 0 1 0 0)
    (i : Fin (m + 1)) (hi : D_I.matching.val (.inl i) = .inr (0, 1))
    (hext : ∀ u w : Fin (v + 2), (u = 0 ∨ u = 1) → (w = 0 ∨ w = 1) → ∀ q₁ q₂ : Fin 3,
      D_I.matching.val (.inr (u, q₁)) = .inr (w, q₂) →
      (u = 0 ∧ w = 1 ∧ q₁ = 0) ∨ (u = 1 ∧ w = 0 ∧ q₁ = 0)) :
    Φ D_I + Φ D_H + Φ D_X = 0 := by
  have extract (u : Fin (v + 2)) (hu : u = 0 ∨ u = 1) (q : Fin 3) (hq : q ≠ 0)
      (hne : D_I.matching.val (.inr (u, q)) ≠ .inl i) :
      ∃ y : Fin m ⊕ Fin v × Fin 3, D_I.matching.val (.inr (u, q)) = ihxLift2 i y := by
    cases hz : D_I.matching.val (.inr (u, q)) with
    | inl j =>
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hne (hz.trans (congrArg Sum.inl h)))
      exact ⟨.inl j', rfl⟩
    | inr wp =>
      rcases wp with ⟨w, p⟩
      have hw0 : w ≠ 0 := fun h ↦ by
        subst h; rcases hext u 0 hu (Or.inl rfl) q p hz with ⟨_, h01, _⟩ | ⟨_, _, hq0⟩
        · exact absurd h01 Fin.zero_ne_one
        · exact hq hq0
      have hw1 : w ≠ 1 := fun h ↦ by
        subst h; rcases hext u 1 hu (Or.inr rfl) q p hz with ⟨_, _, hq0⟩ | ⟨_, h10, _⟩
        · exact hq hq0
        · exact absurd h10 Fin.zero_ne_one.symm
      obtain ⟨w1, rfl⟩ := Fin.exists_succ_eq.mpr hw0
      obtain ⟨w2, hw2⟩ := Fin.exists_succ_eq.mpr (fun h ↦ hw1 (congrArg Fin.succ h))
      exact ⟨.inr (w2, p), by simp [ihxLift2, hw2]⟩
  have h01 : D_I.matching.val (.inr (0, 1)) = .inl i := by rw [← hi, D_I.matching.apply_apply]
  have hne_i (u : Fin (v + 2)) (p : Fin 3) (hup : (u, p) ≠ (0, 1)) :
      D_I.matching.val (.inr (u, p)) ≠ .inl i :=
    fun h ↦ hup (Sum.inr.inj (D_I.matching.val.injective (h.trans h01.symm)))
  obtain ⟨a, ha⟩ := extract 0 (Or.inl rfl) 2 (by decide) (hne_i 0 2 (by simp))
  obtain ⟨b, hb⟩ := extract 1 (Or.inr rfl) 1 (by decide) (hne_i 1 1 (by simp))
  obtain ⟨c, hc⟩ := extract 1 (Or.inr rfl) 2 (by decide) (hne_i 1 2 (by simp))
  exact stu_implies_ihx_canon Φ hIso hSTU hIHX i hi a b c ha hb hc

private theorem ihxTripleAt_cyc {m v : ℕ} {D_I D_H D_X : JacobiDiagram m (v + 2)}
    (h : JacobiDiagram.IsIHXTripleAt D_I D_H D_X 0 1 0 0) :
    JacobiDiagram.IsIHXTripleAt D_H D_X D_I 0 1 0 0 := by
  let σ : Equiv.Perm (Fin m ⊕ Fin (v + 2) × Fin 3) :=
    Equiv.swap (.inr (0, 2)) (.inr (1, 1)) * Equiv.swap (.inr (1, 1)) (.inr (1, 2))
  have hσ3 : σ ^ 3 = 1 := by
    ext x; rcases x with k | ⟨u, p⟩
    · simp [σ, pow_three, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
    · by_cases h0 : u = 0
      · subst h0; fin_cases p <;> simp [σ, pow_succ, Equiv.swap_apply_def]
      · by_cases h1 : u = 1
        · subst h1; fin_cases p <;> simp [σ, pow_succ, Equiv.swap_apply_def]
        · simp [σ, pow_succ, Equiv.swap_apply_of_ne_of_ne, h0, h1]
  have h00 : D_I.matching.val (.inr (0, 0)) = .inr (1, 0) :=
    by simpa [JacobiDiagram.IsIHXTripleAt] using h.2.1
  have hH : D_H.matching = PerfectMatching.congr σ D_I.matching :=
    by simpa [JacobiDiagram.IsIHXTripleAt, σ] using h.2.2.1
  have hX : D_X.matching = PerfectMatching.congr (σ ^ 2) D_I.matching :=
    by simpa [JacobiDiagram.IsIHXTripleAt, σ] using h.2.2.2
  have hσ_00 : σ (.inr (0, 0)) = .inr (0, 0) ∧ σ.symm (.inr (0, 0)) = .inr (0, 0) := by
    simp [σ, Equiv.Perm.mul_def, Equiv.swap_apply_of_ne_of_ne]
  have hσ_10 : σ (.inr (1, 0)) = .inr (1, 0) := by
    simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
  refine ⟨Fin.zero_ne_one, ?_, ?_, ?_⟩
  · rw [hH, PerfectMatching.congr_val_apply]; simp [hσ_00.2, h00, hσ_10]
  · simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [hX, hH, ← PerfectMatching.congr_mul, ← pow_two]
  · simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq]
    rw [hH, ← PerfectMatching.congr_mul, ← pow_succ, hσ3, Equiv.Perm.one_def,
      PerfectMatching.congr_refl]

/-- **Bar-Natan's Theorem**: `AS` + vertex-iso + `STU` implies `IHX` (on any triple connected to
a circle leg without local self-edges) and `4T`. -/
theorem stuRelation_implies_fourTerm_ihx {M : Type*} [AddCommGroup M]
    (Φ : ∀ {m v : ℕ}, JacobiDiagram m v → M)
    (hAS : SatisfiesAS Φ) (hIso : SatisfiesVertexIso Φ) (hSTU : SatisfiesSTU Φ) :
    (∀ {m v : ℕ} {D_I D_H D_X : JacobiDiagram (m + 1) (v + 2)}
      {u₁ u₂ : Fin (v + 2)} {r₁ r₂ : Fin 3},
      JacobiDiagram.IsIHXTripleAt D_I D_H D_X u₁ u₂ r₁ r₂ →
      (∃ i : Fin (m + 1), ∃ q : Fin 3,
        D_I.matching.val (Sum.inl i) = Sum.inr (u₁, q) ∨
        D_I.matching.val (Sum.inl i) = Sum.inr (u₂, q)) →
      (∀ u w : Fin (v + 2), (u = u₁ ∨ u = u₂) → (w = u₁ ∨ w = u₂) → ∀ q₁ q₂ : Fin 3,
        D_I.matching.val (Sum.inr (u, q₁)) = Sum.inr (w, q₂) →
        (u = u₁ ∧ w = u₂ ∧ q₁ = (finRotate 3 ^ r₁.1) 0) ∨
        (u = u₂ ∧ w = u₁ ∧ q₁ = (finRotate 3 ^ r₂.1) 0)) →
      Φ D_I + Φ D_H + Φ D_X = 0) ∧
    ∀ {n : ℕ} (cfg : Combinatorics.FourTermConfig n),
      Φ (JacobiDiagram.ofMatching (cfg.diagram 0)) -
        Φ (JacobiDiagram.ofMatching (cfg.diagram 1)) +
        Φ (JacobiDiagram.ofMatching (cfg.diagram 2)) -
        Φ (JacobiDiagram.ofMatching (cfg.diagram 3)) = 0 := by
  refine ⟨?_, fun cfg ↦ ?_⟩
  · intro m v D_I D_H D_X u₁ u₂ r₁ r₂ hIHX ⟨i, q, hleg⟩ hext
    let τ : Equiv.Perm (Fin (v + 2)) :=
      Equiv.swap 1 (Equiv.swap 0 u₁ u₂) * Equiv.swap 0 u₁
    have hτ1 : τ u₁ = 0 := by
      dsimp [τ]; rw [Equiv.swap_apply_right]
      have hne : (0 : Fin (v + 2)) ≠ Equiv.swap 0 u₁ u₂ := by
        intro h; have := Equiv.swap_apply_right (0 : Fin (v + 2)) u₁
        exact hIHX.1 ((Equiv.swap 0 u₁).injective (this.trans h))
      exact Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one hne
    have hτ2 : τ u₂ = 1 := by dsimp [τ]; rw [Equiv.swap_apply_right]
    let inv3 (r : Fin 3) : Fin 3 := ⟨(3 - r.1) % 3, Nat.mod_lt _ (by decide)⟩
    have hinv3 (r : Fin 3) : finRotate 3 ^ (inv3 r).1 = (finRotate 3 ^ r.1)⁻¹ := by
      fin_cases r <;> decide
    let ρ : Fin (v + 2) → Fin 3 := fun w ↦ if w = u₁ then inv3 r₁ else if w = u₂ then inv3 r₂ else 0
    let e : Equiv.Perm (Fin (m + 1) ⊕ Fin (v + 2) × Fin 3) :=
      ⟨fun | .inl k => .inl ((finRotate (m + 1) ^ 0) k)
           | .inr (w, p) => .inr (τ w, (finRotate 3 ^ (ρ w).1) p),
       fun | .inl k => .inl (((finRotate (m + 1))⁻¹ ^ 0) k)
           | .inr (w, p) => .inr (τ.symm w, ((finRotate 3)⁻¹ ^ (ρ (τ.symm w)).1) p),
       fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> simp,
       fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> simp⟩
    let liftD (D : JacobiDiagram (m + 1) (v + 2)) : JacobiDiagram (m + 1) (v + 2) :=
      ⟨PerfectMatching.congr e D.matching⟩
    have hiso (D : JacobiDiagram (m + 1) (v + 2)) : JacobiDiagram.IsVertexIso D (liftD D) :=
      ⟨0, τ, ρ, congrArg (fun f ↦ PerfectMatching.congr f D.matching)
        (Equiv.ext fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> rfl)⟩
    have he_p1 (k : Fin 3) : e (.inr (u₁, (finRotate 3 ^ r₁.1) k)) = .inr (0, k) := by
      simp [e, hτ1, ρ, hinv3]
    have he_p2 (k : Fin 3) : e (.inr (u₂, (finRotate 3 ^ r₂.1) k)) = .inr (1, k) := by
      simp [e, hτ2, ρ, hIHX.1.symm, hinv3]
    have hIHX' : JacobiDiagram.IsIHXTripleAt (liftD D_I) (liftD D_H) (liftD D_X) 0 1 0 0 := by
      let σ : Equiv.Perm (Fin (m + 1) ⊕ Fin (v + 2) × Fin 3) :=
        Equiv.swap (.inr (u₁, (finRotate 3 ^ r₁.1) 2)) (.inr (u₂, (finRotate 3 ^ r₂.1) 1)) *
        Equiv.swap (.inr (u₂, (finRotate 3 ^ r₂.1) 1)) (.inr (u₂, (finRotate 3 ^ r₂.1) 2))
      let σ0 : Equiv.Perm (Fin (m + 1) ⊕ Fin (v + 2) × Fin 3) :=
        Equiv.swap (.inr (0, 2)) (.inr (1, 1)) * Equiv.swap (.inr (1, 1)) (.inr (1, 2))
      let p12 : Fin (m + 1) ⊕ Fin (v + 2) × Fin 3 := .inr (u₁, (finRotate 3 ^ r₁.1) 2)
      let p21 : Fin (m + 1) ⊕ Fin (v + 2) × Fin 3 := .inr (u₂, (finRotate 3 ^ r₂.1) 1)
      let p22 : Fin (m + 1) ⊕ Fin (v + 2) × Fin 3 := .inr (u₂, (finRotate 3 ^ r₂.1) 2)
      have hp12_21 : p12 ≠ p21 := by simp [p12, p21, hIHX.1]
      have hp12_22 : p12 ≠ p22 := by simp [p12, p22, hIHX.1]
      have hp21_22 : p21 ≠ p22 := fun h ↦ by
        have h' := (finRotate 3 ^ r₂.1).injective (Prod.mk.inj (Sum.inr.inj h)).2
        exact absurd h' (by decide)
      have hconj' : e * σ = σ0 * e := by
        ext x
        by_cases h1 : x = p12
        · subst h1
          have hσ1 : σ p12 = p21 := by
            simp only [σ, Equiv.Perm.mul_apply, p12, p21]
            rw [Equiv.swap_apply_of_ne_of_ne hp12_21 hp12_22, Equiv.swap_apply_left]
          rw [Equiv.Perm.mul_apply, hσ1, he_p2 1, Equiv.Perm.mul_apply, he_p1 2]
          simp [σ0, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        by_cases h2 : x = p21
        · subst h2
          have hσ2 : σ p21 = p22 := by
            simp only [σ, Equiv.Perm.mul_apply, p21, p22]
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hp12_22.symm hp21_22.symm]
          rw [Equiv.Perm.mul_apply, hσ2, he_p2 2, Equiv.Perm.mul_apply, he_p2 1]
          simp [σ0, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        by_cases h3 : x = p22
        · subst h3
          have hσ3 : σ p22 = p12 := by
            simp only [σ, Equiv.Perm.mul_apply, p12, p22]
            rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
          rw [Equiv.Perm.mul_apply, hσ3, he_p1 2, Equiv.Perm.mul_apply, he_p2 2]
          simp [σ0, Equiv.Perm.mul_apply]
        have hσx : σ x = x := by
          simp only [σ, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne h2 h3, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hex1 : e x ≠ .inr (0, 2) := fun h ↦ h1 (e.injective (h.trans (he_p1 2).symm))
        have hex2 : e x ≠ .inr (1, 1) := fun h ↦ h2 (e.injective (h.trans (he_p2 1).symm))
        have hex3 : e x ≠ .inr (1, 2) := fun h ↦ h3 (e.injective (h.trans (he_p2 2).symm))
        rw [Equiv.Perm.mul_apply, hσx, Equiv.Perm.mul_apply]; dsimp only [σ0]
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hex2 hex3,
          Equiv.swap_apply_of_ne_of_ne hex1 hex2]
      have hconj2 : e * σ ^ 2 = σ0 ^ 2 * e := by
        rw [pow_two, ← mul_assoc, hconj', mul_assoc, hconj', ← mul_assoc, ← pow_two]
      refine ⟨Fin.zero_ne_one, ?_, ?_, ?_⟩
      · simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq,
          liftD, PerfectMatching.congr_val_apply]
        rw [e.symm_apply_eq.mpr (he_p1 0).symm]
        have h00_I : D_I.matching.val (.inr (u₁, (finRotate 3 ^ r₁.1) 0)) =
            .inr (u₂, (finRotate 3 ^ r₂.1) 0) := by
          simpa [JacobiDiagram.IsIHXTripleAt] using hIHX.2.1
        rw [h00_I, he_p2 0]
      · simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq, liftD]
        have hH_eq : D_H.matching = PerfectMatching.congr σ D_I.matching := hIHX.2.2.1
        rw [hH_eq, ← PerfectMatching.congr_mul, hconj', PerfectMatching.congr_mul]
      · simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq, liftD]
        have hX_eq : D_X.matching = PerfectMatching.congr (σ ^ 2) D_I.matching := hIHX.2.2.2
        rw [hX_eq, ← PerfectMatching.congr_mul, hconj2, PerfectMatching.congr_mul]
    have hext' : ∀ u w : Fin (v + 2), (u = 0 ∨ u = 1) → (w = 0 ∨ w = 1) → ∀ q₁ q₂ : Fin 3,
        (liftD D_I).matching.val (.inr (u, q₁)) = .inr (w, q₂) →
        (u = 0 ∧ w = 1 ∧ q₁ = 0) ∨ (u = 1 ∧ w = 0 ∧ q₁ = 0) := by
      intro u w hu hw q₁ q₂ hval
      have hs0 (q0 : Fin 3) : e.symm (.inr (0, q0)) = .inr (u₁, (finRotate 3 ^ r₁.1) q0) :=
        e.symm_apply_eq.mpr (he_p1 q0).symm
      have hs1 (q0 : Fin 3) : e.symm (.inr (1, q0)) = .inr (u₂, (finRotate 3 ^ r₂.1) q0) :=
        e.symm_apply_eq.mpr (he_p2 q0).symm
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · rw [PerfectMatching.congr_val_apply, hs0 q₁] at hval
        have h' := congrArg e.symm hval; rw [Equiv.symm_apply_apply, hs0 q₂] at h'
        rcases hext u₁ u₁ (Or.inl rfl) (Or.inl rfl) _ _ h' with ⟨_, h12, _⟩ | ⟨h12, _, _⟩ <;>
          exact absurd h12 hIHX.1
      · rw [PerfectMatching.congr_val_apply, hs0 q₁] at hval
        have h' := congrArg e.symm hval; rw [Equiv.symm_apply_apply, hs1 q₂] at h'
        rcases hext u₁ u₂ (Or.inl rfl) (Or.inr rfl) _ _ h' with ⟨_, _, hq⟩ | ⟨h12, _, _⟩
        · exact Or.inl ⟨rfl, rfl, (finRotate 3 ^ r₁.1).injective hq⟩
        · exact absurd h12 hIHX.1
      · rw [PerfectMatching.congr_val_apply, hs1 q₁] at hval
        have h' := congrArg e.symm hval; rw [Equiv.symm_apply_apply, hs0 q₂] at h'
        rcases hext u₂ u₁ (Or.inr rfl) (Or.inl rfl) _ _ h' with ⟨h12, _, _⟩ | ⟨_, _, hq⟩
        · exact absurd h12.symm hIHX.1
        · exact Or.inr ⟨rfl, rfl, (finRotate 3 ^ r₂.1).injective hq⟩
      · rw [PerfectMatching.congr_val_apply, hs1 q₁] at hval
        have h' := congrArg e.symm hval; rw [Equiv.symm_apply_apply, hs1 q₂] at h'
        rcases hext u₂ u₂ (Or.inr rfl) (Or.inr rfl) _ _ h' with ⟨h12, _, _⟩ | ⟨_, h12, _⟩ <;>
          exact absurd h12.symm hIHX.1
    have solve11 : ∀ {E_I E_H E_X : JacobiDiagram (m + 1) (v + 2)},
        JacobiDiagram.IsIHXTripleAt E_I E_H E_X 0 1 0 0 →
        E_I.matching.val (.inl i) = .inr (1, 1) →
        (∀ u w : Fin (v + 2), (u = 0 ∨ u = 1) → (w = 0 ∨ w = 1) → ∀ q₁ q₂ : Fin 3,
          E_I.matching.val (.inr (u, q₁)) = .inr (w, q₂) →
          (u = 0 ∧ w = 1 ∧ q₁ = 0) ∨ (u = 1 ∧ w = 0 ∧ q₁ = 0)) →
        Φ E_I + Φ E_H + Φ E_X = 0 := by
      intro E_I E_H E_X hE hE11 hEext
      let swv : Equiv.Perm (Fin (m + 1) ⊕ Fin (v + 2) × Fin 3) :=
        ⟨fun | .inl k => .inl k | .inr (w, p) => .inr (Equiv.swap 0 1 w, p),
         fun | .inl k => .inl k | .inr (w, p) => .inr (Equiv.swap 0 1 w, p),
         fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> simp,
         fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> simp⟩
      let swD (E : JacobiDiagram (m + 1) (v + 2)) : JacobiDiagram (m + 1) (v + 2) :=
        ⟨PerfectMatching.congr swv E.matching⟩
      have hsw_iso (E : JacobiDiagram (m + 1) (v + 2)) : JacobiDiagram.IsVertexIso E (swD E) :=
        ⟨0, Equiv.swap 0 1, fun _ ↦ 0, congrArg (fun f ↦ PerfectMatching.congr f E.matching)
          (Equiv.ext fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> simp [swv])⟩
      let E_I' := swD E_I
      let E_H' := swD ((E_H.flipVertex 0).flipVertex 1)
      let E_X' := (E_X.flipVertex 0).flipVertex 1
      have hΦI : Φ E_I = Φ E_I' := hIso (hsw_iso E_I)
      have hΦH : Φ E_H = Φ E_H' := by
        rw [← neg_neg (Φ E_H), ← hAS E_H 0, ← hAS (E_H.flipVertex 0) 1]; exact hIso (hsw_iso _)
      have hΦX : Φ E_X = Φ E_X' := by
        rw [← neg_neg (Φ E_X), ← hAS E_X 0, ← hAS (E_X.flipVertex 0) 1]
      let σ0 : Equiv.Perm (Fin (m + 1) ⊕ Fin (v + 2) × Fin 3) :=
        Equiv.swap (.inr (0, 2)) (.inr (1, 1)) * Equiv.swap (.inr (1, 1)) (.inr (1, 2))
      have hE' : JacobiDiagram.IsIHXTripleAt E_I' E_H' E_X' 0 1 0 0 := by
        have h00 : E_I.matching.val (.inr (0, 0)) = .inr (1, 0) := by
          simpa [JacobiDiagram.IsIHXTripleAt] using hE.2.1
        have h10 : E_I.matching.val (.inr (1, 0)) = .inr (0, 0) := by
          rw [← h00, E_I.matching.apply_apply]
        have hEH : E_H.matching = PerfectMatching.congr σ0 E_I.matching := by
          simpa [JacobiDiagram.IsIHXTripleAt, σ0] using hE.2.2.1
        have hEX : E_X.matching = PerfectMatching.congr (σ0 ^ 2) E_I.matching := by
          simpa [JacobiDiagram.IsIHXTripleAt, σ0] using hE.2.2.2
        have hsw00 :
            PerfectMatching.congr (Equiv.swap (.inr (0, 0)) (.inr (1, 0))) E_I.matching =
              E_I.matching := by
          ext z; rw [PerfectMatching.congr_val_apply]
          by_cases hz0 : z = .inr (0, 0)
          · subst hz0; simp [h00, h10]
          by_cases hz1 : z = .inr (1, 0)
          · subst hz1; simp [h00, h10]
          have hne0 : E_I.matching.val z ≠ .inr (0, 0) := fun h ↦
            hz1 (E_I.matching.val.injective (h.trans h10.symm))
          have hne1 : E_I.matching.val z ≠ .inr (1, 0) := fun h ↦
            hz0 (E_I.matching.val.injective (h.trans h00.symm))
          simp [Equiv.swap_apply_of_ne_of_ne, hz0, hz1, hne0, hne1]
        refine ⟨Fin.zero_ne_one, ?_, ?_, ?_⟩
        · simp [E_I', swD, swv, ← h00, E_I.matching.apply_apply]
        · simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq,
            E_H', E_I', swD, JacobiDiagram.flipVertex,
            ← PerfectMatching.congr_mul, hEH]
          refine congrArg (fun f ↦ PerfectMatching.congr f E_I.matching) (Equiv.ext fun x ↦ ?_)
          rcases x with k | ⟨u, p⟩
          · simp [swv, σ0, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hu0 : u = 0
            · subst hu0; fin_cases p <;> simp [swv, σ0, Equiv.swap_apply_def]
            · by_cases hu1 : u = 1
              · subst hu1; fin_cases p <;> simp [swv, σ0, Equiv.swap_apply_def]
              · simp [swv, σ0, Equiv.swap_apply_of_ne_of_ne, hu0, hu1]
        · simp only [Fin.val_zero, pow_zero, Equiv.Perm.coe_one, id_eq,
            E_X', E_I', swD, JacobiDiagram.flipVertex,
            ← PerfectMatching.congr_mul, hEX, pow_two]
          conv_lhs => rw [← hsw00, ← PerfectMatching.congr_mul]
          refine congrArg (fun f ↦ PerfectMatching.congr f E_I.matching) (Equiv.ext fun x ↦ ?_)
          rcases x with k | ⟨u, p⟩
          · simp [swv, σ0, Equiv.swap_apply_of_ne_of_ne]
          · by_cases hu0 : u = 0
            · subst hu0; fin_cases p <;> simp [swv, σ0, Equiv.swap_apply_def]
            · by_cases hu1 : u = 1
              · subst hu1; fin_cases p <;> simp [swv, σ0, Equiv.swap_apply_def]
              · simp [swv, σ0, Equiv.swap_apply_of_ne_of_ne, hu0, hu1]
      have hE'1 : E_I'.matching.val (.inl i) = .inr (0, 1) := by simp [E_I', swD, swv, hE11]
      have hE'ext : ∀ u w : Fin (v + 2), (u = 0 ∨ u = 1) → (w = 0 ∨ w = 1) → ∀ q₁ q₂ : Fin 3,
          E_I'.matching.val (.inr (u, q₁)) = .inr (w, q₂) →
          (u = 0 ∧ w = 1 ∧ q₁ = 0) ∨ (u = 1 ∧ w = 0 ∧ q₁ = 0) := by
        intro u w hu hw q₁ q₂ hval
        simp only [E_I', swD, PerfectMatching.congr_val_apply] at hval
        have h' := congrArg swv.symm hval; rw [Equiv.symm_apply_apply] at h'
        have hswv_inr (u0 : Fin (v + 2)) (q0 : Fin 3) :
            swv.symm (.inr (u0, q0)) = .inr (Equiv.swap 0 1 u0, q0) := rfl
        rw [hswv_inr, hswv_inr] at h'
        rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
        · simp only [Equiv.swap_apply_left] at h'
          rcases hEext 1 1 (Or.inr rfl) (Or.inr rfl) q₁ q₂ h' with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
          · exact absurd h1 Fin.zero_ne_one.symm
          · exact absurd h2 Fin.zero_ne_one.symm
        · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h'
          rcases hEext 1 0 (Or.inr rfl) (Or.inl rfl) q₁ q₂ h' with ⟨h1, _, _⟩ | ⟨_, _, hq⟩
          · exact absurd h1 Fin.zero_ne_one.symm
          · exact Or.inl ⟨rfl, rfl, hq⟩
        · simp only [Equiv.swap_apply_right, Equiv.swap_apply_left] at h'
          rcases hEext 0 1 (Or.inl rfl) (Or.inr rfl) q₁ q₂ h' with ⟨_, _, hq⟩ | ⟨h1, _, _⟩
          · exact Or.inr ⟨rfl, rfl, hq⟩
          · exact absurd h1 Fin.zero_ne_one
        · simp only [Equiv.swap_apply_right] at h'
          rcases hEext 0 0 (Or.inl rfl) (Or.inl rfl) q₁ q₂ h' with ⟨_, h2, _⟩ | ⟨h1, _, _⟩
          · exact absurd h2 Fin.zero_ne_one
          · exact absurd h1 Fin.zero_ne_one
      rw [hΦI, hΦH, hΦX]; exact stu_implies_ihx_01 Φ hIso hSTU hE' i hE'1 hE'ext
    have hleg' : (liftD D_I).matching.val (.inl i) = .inr (0, 1) ∨
        (liftD D_I).matching.val (.inl i) = .inr (0, 2) ∨
        (liftD D_I).matching.val (.inl i) = .inr (1, 1) ∨
        (liftD D_I).matching.val (.inl i) = .inr (1, 2) := by
      have h00' : (liftD D_I).matching.val (.inr (0, 0)) = .inr (1, 0) := by
        simpa [JacobiDiagram.IsIHXTripleAt] using hIHX'.2.1
      have h10' : (liftD D_I).matching.val (.inr (1, 0)) = .inr (0, 0) := by
        rw [← h00', (liftD D_I).matching.apply_apply]
      rcases hleg with h | h
      · have hv : (liftD D_I).matching.val (.inl i) = .inr (0, (finRotate 3 ^ r₁.1)⁻¹ q) := by
          simp [liftD, e, h, hτ1, ρ, hinv3]
        generalize (finRotate 3 ^ r₁.1)⁻¹ q = q' at hv
        fin_cases q'
        · have := (liftD D_I).matching.val.injective (hv.trans h10'.symm); simp at this
        · exact Or.inl hv
        · exact Or.inr (Or.inl hv)
      · have hv : (liftD D_I).matching.val (.inl i) = .inr (1, (finRotate 3 ^ r₂.1)⁻¹ q) := by
          simp [liftD, e, h, hτ2, ρ, hIHX.1.symm, hinv3]
        generalize (finRotate 3 ^ r₂.1)⁻¹ q = q' at hv
        fin_cases q'
        · have := (liftD D_I).matching.val.injective (hv.trans h00'.symm); simp at this
        · exact Or.inr (Or.inr (Or.inl hv))
        · exact Or.inr (Or.inr (Or.inr hv))
    rw [show Φ D_I = Φ (liftD D_I) from hIso (hiso D_I),
      show Φ D_H = Φ (liftD D_H) from hIso (hiso D_H),
      show Φ D_X = Φ (liftD D_X) from hIso (hiso D_X)]
    let σ0 : Equiv.Perm (Fin (m + 1) ⊕ Fin (v + 2) × Fin 3) :=
      Equiv.swap (.inr (0, 2)) (.inr (1, 1)) * Equiv.swap (.inr (1, 1)) (.inr (1, 2))
    have hσ_ext_check : ∀ (E_I E_H E_X : JacobiDiagram (m + 1) (v + 2)),
        JacobiDiagram.IsIHXTripleAt E_I E_H E_X 0 1 0 0 →
        (∀ u w : Fin (v + 2), (u = 0 ∨ u = 1) → (w = 0 ∨ w = 1) → ∀ q₁ q₂ : Fin 3,
          E_I.matching.val (.inr (u, q₁)) = .inr (w, q₂) →
          (u = 0 ∧ w = 1 ∧ q₁ = 0) ∨ (u = 1 ∧ w = 0 ∧ q₁ = 0)) →
        ∀ u w : Fin (v + 2), (u = 0 ∨ u = 1) → (w = 0 ∨ w = 1) → ∀ q₁ q₂ : Fin 3,
          E_H.matching.val (.inr (u, q₁)) = .inr (w, q₂) →
          (u = 0 ∧ w = 1 ∧ q₁ = 0) ∨ (u = 1 ∧ w = 0 ∧ q₁ = 0) := by
      intro E_I E_H _ hE hEe u w hu hw q₁ q₂ hv
      have hEH : E_H.matching = PerfectMatching.congr σ0 E_I.matching := by
        simpa [JacobiDiagram.IsIHXTripleAt, σ0] using hE.2.2.1
      have hE00 : E_I.matching.val (.inr (0, 0)) = .inr (1, 0) := by
        simpa [JacobiDiagram.IsIHXTripleAt] using hE.2.1
      have hE10 : E_I.matching.val (.inr (1, 0)) = .inr (0, 0) := by
        rw [← hE00, E_I.matching.apply_apply]
      have hsymm (u0 : Fin (v + 2)) (q0 : Fin 3) (h0 : u0 = 0 ∨ u0 = 1) :
          ∃ u' q', σ0.symm (.inr (u0, q0)) = .inr (u', q') ∧ (u' = 0 ∨ u' = 1) ∧
            (q' = 0 ↔ q0 = 0) ∧ (q0 = 0 → u' = u0) := by
        rcases h0 with rfl | rfl <;> fin_cases q0 <;>
          simp [σ0, Equiv.Perm.mul_def, Equiv.swap_apply_def]
      obtain ⟨u', q₁', hsu, hu', hq10, hu0⟩ := hsymm u q₁ hu
      obtain ⟨w', q₂', hsw, hw', hq20, hw0⟩ := hsymm w q₂ hw
      rw [hEH, PerfectMatching.congr_val_apply] at hv
      have h' := congrArg σ0.symm hv
      rw [Equiv.symm_apply_apply, hsu, hsw] at h'
      rcases hEe u' w' hu' hw' q₁' q₂' h' with ⟨h1, _, hq'⟩ | ⟨h1, _, hq'⟩
      · have hq1 : q₁ = 0 := hq10.mp hq'
        have hu_eq : u = 0 := (hu0 hq1).symm.trans h1
        have hw'1 : E_I.matching.val (.inr (0, 0)) = .inr (w', q₂') := by
          simpa [h1, hq'] using h'
        rw [hE00] at hw'1
        obtain ⟨hw'eq, hq2'⟩ := Prod.mk.inj (Sum.inr.inj hw'1)
        have hq2 : q₂ = 0 := hq20.mp hq2'.symm
        exact Or.inl ⟨hu_eq, by rw [← hw0 hq2, ← hw'eq], hq1⟩
      · have hq1 : q₁ = 0 := hq10.mp hq'
        have hu_eq : u = 1 := (hu0 hq1).symm.trans h1
        have hw'0 : E_I.matching.val (.inr (1, 0)) = .inr (w', q₂') := by
          simpa [h1, hq'] using h'
        rw [hE10] at hw'0
        obtain ⟨hw'eq, hq2'⟩ := Prod.mk.inj (Sum.inr.inj hw'0)
        have hq2 : q₂ = 0 := hq20.mp hq2'.symm
        exact Or.inr ⟨hu_eq, by rw [← hw0 hq2, ← hw'eq], hq1⟩
    rcases hleg' with h01 | h02 | h11 | h12
    · exact stu_implies_ihx_01 Φ hIso hSTU hIHX' i h01 hext'
    · have hIHX2 := ihxTripleAt_cyc hIHX'
      have hH_eq : (liftD D_H).matching = PerfectMatching.congr σ0 (liftD D_I).matching := by
        simpa [JacobiDiagram.IsIHXTripleAt, σ0] using hIHX'.2.2.1
      have hσ0_i : σ0.symm (.inl i) = .inl i := by
        simp [σ0, Equiv.Perm.mul_def, Equiv.swap_apply_of_ne_of_ne]
      have hH11 : (liftD D_H).matching.val (.inl i) = .inr (1, 1) := by
        rw [hH_eq, PerfectMatching.congr_val_apply, hσ0_i, h02]
        simp [σ0, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      have hs := solve11 hIHX2 hH11 (hσ_ext_check _ _ _ hIHX' hext')
      rw [show Φ (liftD D_I) + Φ (liftD D_H) + Φ (liftD D_X) =
          Φ (liftD D_H) + Φ (liftD D_X) + Φ (liftD D_I) from by abel]; exact hs
    · exact solve11 hIHX' h11 hext'
    · have hIHX2 := ihxTripleAt_cyc hIHX'; have hIHX3 := ihxTripleAt_cyc hIHX2
      have hX_eq : (liftD D_X).matching = PerfectMatching.congr (σ0 ^ 2) (liftD D_I).matching := by
        simpa [JacobiDiagram.IsIHXTripleAt, σ0] using hIHX'.2.2.2
      have hσ02_i : (σ0 ^ 2).symm (.inl i) = .inl i := by
        simp [pow_two, σ0, Equiv.Perm.mul_def, Equiv.swap_apply_of_ne_of_ne]
      have hX11 : (liftD D_X).matching.val (.inl i) = .inr (1, 1) := by
        rw [hX_eq, PerfectMatching.congr_val_apply, hσ02_i, h12]
        simp [pow_two, σ0, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      have hext2 := hσ_ext_check _ _ _ hIHX' hext'
      have hs := solve11 hIHX3 hX11 (hσ_ext_check _ _ _ hIHX2 hext2)
      rw [show Φ (liftD D_I) + Φ (liftD D_H) + Φ (liftD D_X) =
          Φ (liftD D_X) + Φ (liftD D_I) + Φ (liftD D_H) from by abel]; exact hs
  · have hP := hSTU (isSTUTriple_fourTerm cfg false)
    have hQ := hSTU (isSTUTriple_fourTerm cfg true)
    have hQneg := (hIso (fourTermYDiagram_true_iso_flip cfg)).symm.trans (hAS _ 0)
    have hsum : Φ (fourTermYDiagram cfg false) + Φ (fourTermYDiagram cfg true) = 0 := by
      dsimp only at hQneg; rw [hQneg, add_neg_cancel]
    dsimp only at hP hQ; rw [hP, hQ] at hsum; convert hsum using 1; abel

private theorem jacobiDiagram_nonvacuous_witness :
    ∃ (D : JacobiDiagram 3 1) (D_T D_U : JacobiDiagram 4 0), D.flipVertex 0 ≠ D ∧
      (D.flipVertex 0).flipVertex 0 = D ∧ JacobiDiagram.IsSTUTriple D D_T D_U := by
  let cfg0 : Combinatorics.FourTermConfig 0 := ⟨0, 0, 0, rfl, emptyMatching⟩
  refine ⟨fourTermYDiagram cfg0 false, JacobiDiagram.ofMatching (cfg0.diagram 0),
    JacobiDiagram.ofMatching (cfg0.diagram 1), fun h ↦ ?_,
    JacobiDiagram.flipVertex_flipVertex _ 0, isSTUTriple_fourTerm cfg0 false⟩
  have hval := congrArg (fun E : JacobiDiagram 3 1 ↦ E.matching.val (Sum.inr (0, 1))) h
  simp only [JacobiDiagram.flipVertex,
    PerfectMatching.congr_val_apply, Equiv.symm_swap, Equiv.swap_apply_left,
    fourTermYDiagram_val, Sum.map_inr, id_eq, fourTermPairFn, Sum.map_inl, Equiv.swap_apply_def,
    reduceCtorEq, ↓reduceIte, Sum.inl.injEq] at hval
  have hinj := (fourTermLegEquiv cfg0).symm.injective hval; simp at hinj

private theorem ihxTriple_nonvacuous_witness :
    (∃ D_I D_H D_X : JacobiDiagram 0 2, JacobiDiagram.IsIHXTriple D_I D_H D_X) ∧
    (∃ D_I D_H D_X : JacobiDiagram 4 2, JacobiDiagram.IsIHXTriple D_I D_H D_X) := by
  let f0 : Fin 0 ⊕ Fin 2 × Fin 3 → Fin 0 ⊕ Fin 2 × Fin 3 := fun
    | .inl x => Fin.elim0 x | .inr (0, 0) => .inr (1, 0) | .inr (1, 0) => .inr (0, 0)
    | .inr (0, 1) => .inr (0, 2) | .inr (0, 2) => .inr (0, 1)
    | .inr (1, 1) => .inr (1, 2) | .inr (1, 2) => .inr (1, 1)
  let f4 : Fin 4 ⊕ Fin 2 × Fin 3 → Fin 4 ⊕ Fin 2 × Fin 3 := fun
    | .inl 0 => .inr (0, 1) | .inr (0, 1) => .inl 0 | .inl 1 => .inr (0, 2)
    | .inr (0, 2) => .inl 1 | .inr (0, 0) => .inr (1, 0) | .inr (1, 0) => .inr (0, 0)
    | .inl 2 => .inr (1, 1) | .inr (1, 1) => .inl 2 | .inl 3 => .inr (1, 2) | .inr _ => .inl 3
  have ⟨h0, h4⟩ : ((∀ x, f0 (f0 x) = x) ∧ ∀ x, f0 x ≠ x) ∧
      ((∀ x, f4 (f4 x) = x) ∧ ∀ x, f4 x ≠ x) := by decide
  let D0 : JacobiDiagram 0 2 := ⟨mkPM f0 h0.1 h0.2⟩
  let D4 : JacobiDiagram 4 2 := ⟨mkPM f4 h4.1 h4.2⟩
  let σ0 : Equiv.Perm (Fin 0 ⊕ Fin 2 × Fin 3) :=
    Equiv.swap (.inr (0, 2)) (.inr (1, 1)) * Equiv.swap (.inr (1, 1)) (.inr (1, 2))
  let σ4 : Equiv.Perm (Fin 4 ⊕ Fin 2 × Fin 3) :=
    Equiv.swap (.inr (0, 2)) (.inr (1, 1)) * Equiv.swap (.inr (1, 1)) (.inr (1, 2))
  exact ⟨⟨D0, ⟨PerfectMatching.congr σ0 D0.matching⟩, ⟨PerfectMatching.congr (σ0 ^ 2) D0.matching⟩,
      0, 1, 0, 0, Fin.zero_ne_one, by simp [D0, mkPM, PerfectMatching.val_mk, f0], rfl, rfl⟩,
    ⟨D4, ⟨PerfectMatching.congr σ4 D4.matching⟩, ⟨PerfectMatching.congr (σ4 ^ 2) D4.matching⟩,
      0, 1, 0, 0, Fin.zero_ne_one, by simp [D4, mkPM, PerfectMatching.val_mk, f4], rfl, rfl⟩⟩

private theorem stuRelation_nonvacuous_invariant :
    ∃ Φ : ∀ {m v : ℕ}, JacobiDiagram m v → ℤ, SatisfiesAS Φ ∧ SatisfiesVertexIso Φ ∧
      SatisfiesSTU Φ ∧ Φ (JacobiDiagram.ofMatching emptyMatching) ≠ 0 :=
  ⟨fun {_ v} _ ↦ if v = 0 then 1 else 0,
    fun {_ _} _ u ↦ by simp [Nat.ne_of_gt (Nat.pos_of_ne_zero (Fin.pos u).ne')],
    fun {_ _} _ _ _ ↦ rfl, fun {_ _} _ _ _ _ ↦ by simp, by decide⟩

end PaperLib.KnotTheory.Vassiliev
