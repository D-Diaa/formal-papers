module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import PaperLib.Computability.Complexity.PromiseCSP.Quotient
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.GetD
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Polynomial-Time Balanced `Fin 6`-Leveling of Finite Digraphs

This module provides a polynomial-time balanced `Fin 6`-leveling decision and extraction toolkit
(`levelStep`, `levelTable`, `checkCompLevel`, `checkLeveling`, `canonLevel`, `compHeight`), proved
sound, complete, and polynomial-time computable under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.PCSP.levelStep`, `levelTable`, `checkCompLevel`, `checkLeveling`:
  relative-offset reachability and balanced `Fin 6`-leveling check.
- `PaperLib.Computability.PCSP.canonLevel`, `compHeight`: canonical leveling with minimum component
  level `0` and component height at most `5`.

## Main results

- `PaperLib.Computability.PCSP.checkLeveling_eq_true_iff`, `canonLevel_spec`: soundness and
  completeness of `checkLeveling`, `canonLevel`, and `compHeight`.
- `PaperLib.Computability.PCSP.computableInPolyTime_levelTable`,
  `computableInPolyTime_checkLeveling`, `computableInPolyTime_canonLevel`,
  `computableInPolyTime_compHeight`: polynomial-time computability of the leveling toolkit.

## References

- L. Barto, J. Bulín, A. Krokhin, and J. Opršal, *Algebraic approach to promise constraint
  satisfaction*, J. ACM 68(4), Article 28, 2021, doi:10.1145/3457606.
- J. Bulín, D. Delić, M. Jackson, and T. Niven, *A finer reduction of constraint problems to
  digraphs*, Log. Methods Comput. Sci. 11(4), Paper 18, 2015, doi:10.2168/LMCS-11(4:18)2015.
-/

public section

namespace PaperLib

namespace Computability

namespace PCSP

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Auxiliary polytime combinators for constant lists and defaults -/

private theorem computableInPolyTime_foldl_const {γ α β : Type} {encIn : γ ↪ List Bool}
    {encB : β ↪ List Bool} (l : List α) {init : γ → β} {step : γ → β → α → β}
    (hinit : ComputableInPolyTime init encIn encB)
    (hstep : ∀ a ∈ l, ComputableInPolyTime (fun p : γ × β => step p.1 p.2 a)
      (encPair encIn encB) encB) :
    ComputableInPolyTime (fun x => l.foldl (step x) (init x)) encIn encB := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a as ih =>
    simp only [List.foldl_cons]
    refine ih (init := fun x => step x (init x) a) ?_ (fun b hb =>
      hstep b (List.mem_cons_of_mem _ hb))
    exact (hstep a List.mem_cons_self).comp (id'.prod hinit)

private theorem computableInPolyTime_getD_nat {γ : Type} {encIn : γ ↪ List Bool}
    {list : γ → List ℕ} {idx : γ → ℕ} (d : ℕ)
    (hlist : ComputableInPolyTime list encIn (encList encUnary))
    (hidx : ComputableInPolyTime idx encIn encUnary) :
    ComputableInPolyTime (fun x => (list x).getD (idx x) d) encIn encUnary := by
  have heq : (fun x => (list x).getD (idx x) d) =
      fun x => if decide (idx x < (list x).length) then (list x).getD (idx x) 0 else d :=
    funext fun x => getD_nat_eq_ite _ _ _
  rw [heq]
  exact ite' (unary_lt.comp (hidx.prod ((length_list encUnary).comp hlist)))
    (listGetDWithInput hlist hidx 0) (const d)

/-! ### Polynomial-time balanced `Fin 6`-leveling of finite digraphs -/

/-- One relaxation step of the `11`-offset relative-level reachability table on `0, …, V - 1`
(offset `d ∈ 0..10` represents relative level `d - 5`). -/
def levelStep (V : ℕ) (edges : List (ℕ × ℕ)) (tab : List Bool) : List Bool :=
  (List.range (11 * V)).map fun idx =>
    let u := idx / 11
    let d := idx % 11
    tab.getD idx false ||
      ((decide (0 < d)) && edges.any fun e => (e.2 == u) && tab.getD (e.1 * 11 + (d - 1)) false) ||
      ((decide (d < 10)) && edges.any fun e => (e.1 == u) && tab.getD (e.2 * 11 + (d + 1)) false)

/-- Relative-level reachability table from root `s` after `V` relaxation steps. -/
def levelTable (V : ℕ) (edges : List (ℕ × ℕ)) (s : ℕ) : List Bool :=
  let init := (List.range (11 * V)).map fun idx => (idx / 11 == s) && (idx % 11 == 5)
  (levelStep V edges)^[V] init

/-- Check whether `tab = levelTable V edges s` encodes a valid `Fin 6`-leveling on the component
of `s`, returning `true` iff every vertex has at most one offset, every edge shifts offset by
`+1` within `0..10`, and all attained offsets lie within a span of at most `5`. -/
def checkCompLevel (V : ℕ) (edges : List (ℕ × ℕ)) (tab : List Bool) : Bool :=
  let uniq := (List.range V).all fun u =>
    (List.range 11).all fun d1 =>
      (List.range 11).all fun d2 =>
        (d1 == d2) || !tab.getD (u * 11 + d1) false || !tab.getD (u * 11 + d2) false
  let edgeOk := edges.all fun e =>
    (List.range 11).all fun d =>
      (!tab.getD (e.1 * 11 + d) false ||
        (decide (d < 10) && tab.getD (e.2 * 11 + (d + 1)) false)) &&
      (!tab.getD (e.2 * 11 + d) false ||
        (decide (0 < d) && tab.getD (e.1 * 11 + (d - 1)) false))
  let spanOk := (List.range 11).all fun d1 =>
    (List.range 11).all fun d2 =>
      !(List.range V).any (fun u => tab.getD (u * 11 + d1) false) ||
      !(List.range V).any (fun u => tab.getD (u * 11 + d2) false) ||
      decide (d1 < d2 + 6)
  uniq && edgeOk && spanOk

/-- Check whether every connected component of the digraph `(V, edges)` admits a balanced
`Fin 6`-leveling. -/
def checkLeveling (V : ℕ) (edges : List (ℕ × ℕ)) : Bool :=
  let rep := repList V edges
  (List.range V).all fun u => checkCompLevel V edges (levelTable V edges (rep.getD u V))

/-- Canonical level in `0..5` of vertex `u` in its component (with minimum component level `0`). -/
def canonLevel (V : ℕ) (edges : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  let rep := repList V edges
  let tab := levelTable V edges (rep.getD u V)
  let minD := (List.range 11).foldl (fun acc d =>
    if (List.range V).any (fun w => tab.getD (w * 11 + d) false) then min acc d else acc) 10
  let du := (List.range 11).foldl (fun acc d => if tab.getD (u * 11 + d) false then d else acc) 0
  du - minD

/-- Component height (`maxLevel - minLevel ≤ 5`) of vertex `u`'s component. -/
def compHeight (V : ℕ) (edges : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  let rep := repList V edges
  let tab := levelTable V edges (rep.getD u V)
  let minD := (List.range 11).foldl (fun acc d =>
    if (List.range V).any (fun w => tab.getD (w * 11 + d) false) then min acc d else acc) 10
  let maxD := (List.range 11).foldl (fun acc d =>
    if (List.range V).any (fun w => tab.getD (w * 11 + d) false) then max acc d else acc) 0
  maxD - minD

@[simp] private theorem levelStep_length (V : ℕ) (edges : List (ℕ × ℕ)) (tab : List Bool) :
    (levelStep V edges tab).length = 11 * V := by
  simp [levelStep]

private theorem levelIter_length (V : ℕ) (edges : List (ℕ × ℕ)) (s t : ℕ) :
    ((levelStep V edges)^[t]
      ((List.range (11 * V)).map fun idx => (idx / 11 == s) && (idx % 11 == 5))).length =
    11 * V := by
  induction t with
  | zero => simp
  | succ t _ => rw [Function.iterate_succ_apply']; exact levelStep_length _ _ _

private theorem levelStep_getD {V : ℕ} {edges : List (ℕ × ℕ)} {tab : List Bool} {u d : ℕ}
    (hu : u < V) (hd : d < 11) :
    (levelStep V edges tab).getD (u * 11 + d) false =
      (tab.getD (u * 11 + d) false ||
        ((decide (0 < d)) && edges.any fun e =>
          (e.2 == u) && tab.getD (e.1 * 11 + (d - 1)) false) ||
        ((decide (d < 10)) && edges.any fun e =>
          (e.1 == u) && tab.getD (e.2 * 11 + (d + 1)) false)) := by
  have hidx : u * 11 + d < 11 * V := by omega
  have hdiv : (u * 11 + d) / 11 = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  have hmod : (u * 11 + d) % 11 = d := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  unfold levelStep
  rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
  simp only [hdiv, hmod]

private theorem levelIter_mono {V : ℕ} {edges : List (ℕ × ℕ)} {s u d : ℕ}
    (hu : u < V) (hd : d < 11) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ →
      ((levelStep V edges)^[t₁]
        ((List.range (11 * V)).map fun idx => (idx / 11 == s) && (idx % 11 == 5))).getD
        (u * 11 + d) false = true →
      ((levelStep V edges)^[t₂]
        ((List.range (11 * V)).map fun idx => (idx / 11 == s) && (idx % 11 == 5))).getD
        (u * 11 + d) false = true := by
  intro t₁ t₂ hle h
  induction hle with
  | refl => exact h
  | step _ ih =>
    rw [Function.iterate_succ_apply', levelStep_getD hu hd, ih]; simp

private theorem levelTable_root {V : ℕ} {edges : List (ℕ × ℕ)} {s : ℕ} (hs : s < V) :
    (levelTable V edges s).getD (s * 11 + 5) false = true := by
  unfold levelTable
  refine levelIter_mono hs (by omega) (Nat.zero_le V) ?_
  simp only [Function.iterate_zero, id_eq]
  have hidx : s * 11 + 5 < 11 * V := by omega
  have hdiv : (s * 11 + 5) / 11 = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega)]; simp
  have hmod : (s * 11 + 5) % 11 = 5 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
  simp [hdiv, hmod]

private theorem foldl_min_spec {α : Type} (l : List α) (f : α → ℕ) (p : α → Bool) (init : ℕ) :
    l.foldl (fun acc x => if p x then min acc (f x) else acc) init ≤ init ∧
    (∀ x ∈ l, p x = true → l.foldl (fun acc x => if p x then min acc (f x) else acc) init ≤ f x) ∧
    (l.foldl (fun acc x => if p x then min acc (f x) else acc) init = init ∨
      ∃ x ∈ l, p x = true ∧
        l.foldl (fun acc x => if p x then min acc (f x) else acc) init = f x) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, by simp, Or.inl rfl⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    let next := if p a then min init (f a) else init
    rcases ih next with ⟨hle, hall, hchoice⟩
    refine ⟨hle.trans (by dsimp [next]; split_ifs <;> simp), fun x hx hpx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · refine hle.trans ?_; simp [next, hpx]
      · exact hall x hx' hpx
    · rcases hchoice with hEq | ⟨x, hx, hpx, hEq⟩
      · dsimp [next] at hEq
        by_cases hpa : p a = true
        · simp only [hpa, ↓reduceIte] at hEq ⊢
          rcases min_choice init (f a) with hm | hm
          · exact Or.inl (hEq.trans hm)
          · exact Or.inr ⟨a, List.mem_cons_self, hpa, hEq.trans hm⟩
        · simp only [Bool.eq_false_iff.mpr hpa, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
          exact Or.inl hEq
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hpx, hEq⟩

private theorem foldl_max_spec {α : Type} (l : List α) (f : α → ℕ) (p : α → Bool) (init : ℕ) :
    init ≤ l.foldl (fun acc x => if p x then max acc (f x) else acc) init ∧
    (∀ x ∈ l, p x = true → f x ≤ l.foldl (fun acc x => if p x then max acc (f x) else acc) init) ∧
    (l.foldl (fun acc x => if p x then max acc (f x) else acc) init = init ∨
      ∃ x ∈ l, p x = true ∧
        l.foldl (fun acc x => if p x then max acc (f x) else acc) init = f x) := by
  induction l generalizing init with
  | nil => exact ⟨le_rfl, by simp, Or.inl rfl⟩
  | cons a as ih =>
    simp only [List.foldl_cons]
    let next := if p a then max init (f a) else init
    rcases ih next with ⟨hle, hall, hchoice⟩
    refine ⟨(by dsimp [next]; split_ifs <;> simp : init ≤ next).trans hle, fun x hx hpx => ?_, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact (by simp [next, hpx] : f x ≤ next).trans hle
      · exact hall x hx' hpx
    · rcases hchoice with hEq | ⟨x, hx, hpx, hEq⟩
      · dsimp [next] at hEq
        by_cases hpa : p a = true
        · simp only [hpa, ↓reduceIte] at hEq ⊢
          rcases max_choice init (f a) with hm | hm
          · exact Or.inl (hEq.trans hm)
          · exact Or.inr ⟨a, List.mem_cons_self, hpa, hEq.trans hm⟩
        · simp only [Bool.eq_false_iff.mpr hpa, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
          exact Or.inl hEq
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hpx, hEq⟩

private theorem foldl_unique_eq (l : List ℕ) (p : ℕ → Bool) (d₀ : ℕ) (init : ℕ)
    (hmem : d₀ ∈ l) (h1 : p d₀ = true) (h2 : ∀ d ∈ l, p d = true → d = d₀) :
    l.foldl (fun acc d => if p d then d else acc) init = d₀ := by
  induction l generalizing init with
  | nil => simp at hmem
  | cons a as ih =>
    simp only [List.foldl_cons]
    have hsub : ∀ d ∈ as, p d = true → d = d₀ := fun d hd => h2 d (List.mem_cons_of_mem _ hd)
    by_cases hd0 : d₀ ∈ as
    · exact ih _ hd0 hsub
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · have hnone : ∀ d ∈ as, p d = false := fun d hd => by
          cases hpd : p d
          · rfl
          · exact False.elim (hd0 (hsub d hd hpd ▸ hd))
        have hkeep : ∀ (bs : List ℕ) (acc : ℕ), (∀ d ∈ bs, p d = false) →
            bs.foldl (fun acc d => if p d then d else acc) acc = acc := by
          intro bs; induction bs with
          | nil => intro _ _; rfl
          | cons b bs' ihb =>
            intro acc hb
            simp only [List.foldl_cons, hb b List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
            exact ihb acc fun d hd => hb d (List.mem_cons_of_mem _ hd)
        simp only [h1, ↓reduceIte]; exact hkeep as d₀ hnone
      · exact False.elim (hd0 hmem')

private inductive LvlReach (V : ℕ) (edges : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → Prop
  | zero {u : ℕ} (hu : u < V) : LvlReach V edges 0 u u
  | step {d s y x : ℕ} (h : LvlReach V edges d s y) (hadj : EdgeAdj V edges y x) :
      LvlReach V edges (d + 1) s x

private theorem lvlReach_lt_left {V : ℕ} {edges : List (ℕ × ℕ)} {d s x : ℕ}
    (h : LvlReach V edges d s x) : s < V := by
  induction h with
  | zero hu => exact hu
  | step _ _ ih => exact ih

private theorem lvlReach_lt_right {V : ℕ} {edges : List (ℕ × ℕ)} {d s x : ℕ}
    (h : LvlReach V edges d s x) : x < V := by
  induction h with
  | zero hu => exact hu
  | step _ hadj => exact hadj.2.1

private theorem lvlReach_trans {V : ℕ} {edges : List (ℕ × ℕ)} {d₁ d₂ s y x : ℕ}
    (h1 : LvlReach V edges d₁ s y) (h2 : LvlReach V edges d₂ y x) :
    LvlReach V edges (d₁ + d₂) s x := by
  induction h2 with
  | zero _ => simpa using h1
  | step _ hadj ih => exact LvlReach.step (ih h1) hadj

private theorem lvlReach_of_eqvGen {V : ℕ} {edges : List (ℕ × ℕ)} {s x : ℕ}
    (h : Relation.EqvGen (EdgeAdj V edges) s x) :
    (s < V → ∃ d, LvlReach V edges d s x) ∧ (x < V → ∃ d, LvlReach V edges d x s) := by
  induction h with
  | refl u => exact ⟨fun hu => ⟨0, LvlReach.zero hu⟩, fun hu => ⟨0, LvlReach.zero hu⟩⟩
  | rel a b hab =>
    exact ⟨fun _ => ⟨1, LvlReach.step (LvlReach.zero hab.1) hab⟩,
      fun _ => ⟨1, LvlReach.step (LvlReach.zero hab.2.1) ⟨hab.2.1, hab.1, hab.2.2.symm⟩⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih1 ih2 =>
    refine ⟨fun hs => ?_, fun hx => ?_⟩
    · rcases ih1.1 hs with ⟨d1, hd1⟩
      rcases ih2.1 (lvlReach_lt_right hd1) with ⟨d2, hd2⟩
      exact ⟨d1 + d2, lvlReach_trans hd1 hd2⟩
    · rcases ih2.2 hx with ⟨d2, hd2⟩
      rcases ih1.2 (lvlReach_lt_right hd2) with ⟨d1, hd1⟩
      exact ⟨d2 + d1, lvlReach_trans hd2 hd1⟩

private theorem lvlReach_to_path {V : ℕ} {edges : List (ℕ × ℕ)} {d s x : ℕ}
    (h : LvlReach V edges d s x) :
    ∃ p : Fin (d + 1) → Fin V, (p 0).val = s ∧ (p ⟨d, Nat.lt_succ_self d⟩).val = x ∧
      ∀ i : Fin d, EdgeAdj V edges (p i.castSucc).val (p i.succ).val := by
  induction h with
  | zero hu => exact ⟨fun _ => ⟨_, hu⟩, rfl, rfl, fun i => Fin.elim0 i⟩
  | @step d s y x _ hadj ih =>
    rcases ih with ⟨p, hp0, hplast, hstep⟩
    let xF : Fin V := ⟨x, hadj.2.1⟩
    refine ⟨Fin.snoc (α := fun _ => Fin V) p xF, ?_, ?_, fun i => ?_⟩
    · simp [Fin.snoc, hp0]
    · simp [Fin.snoc, xF]
    · by_cases hi : i.val < d
      · have h1 : (Fin.snoc (α := fun _ => Fin V) p xF i.castSucc) = p i := by
          rw [Fin.snoc_castSucc]
        have h2 : (Fin.snoc (α := fun _ => Fin V) p xF i.succ) = p ⟨i.val + 1, by omega⟩ := by
          simp only [Fin.snoc, Fin.val_succ, show i.val + 1 < d + 1 by omega, ↓reduceDIte]
          congr 1
        rw [h1, h2]
        exact hstep ⟨i.val, hi⟩
      · have hid : i.val = d := by omega
        have h1 : (Fin.snoc (α := fun _ => Fin V) p xF i.castSucc) =
            p ⟨d, Nat.lt_succ_self d⟩ := by
          rw [Fin.snoc_castSucc]; exact congrArg p (Fin.ext hid)
        have h2 : (Fin.snoc (α := fun _ => Fin V) p xF i.succ) = xF := by
          have : i.succ = Fin.last (d + 1) := Fin.ext (by simp [Fin.last, hid])
          rw [this, Fin.snoc_last]
        rw [h1, h2, hplast]; exact hadj

private theorem lvlReach_of_path {V : ℕ} {edges : List (ℕ × ℕ)} {d : ℕ}
    (p : Fin (d + 1) → Fin V)
    (hstep : ∀ i : Fin d, EdgeAdj V edges (p i.castSucc).val (p i.succ).val) :
    LvlReach V edges d (p 0).val (p ⟨d, Nat.lt_succ_self d⟩).val := by
  induction d with
  | zero => exact LvlReach.zero (p 0).isLt
  | succ d ih =>
    have hinit := ih (fun j => p j.castSucc) (fun j => hstep j.castSucc)
    have hlast := hstep ⟨d, Nat.lt_succ_self d⟩
    exact LvlReach.step hinit hlast

private theorem exists_lt_V_lvlReach {V : ℕ} {edges : List (ℕ × ℕ)} {s x : ℕ}
    (h : ∃ d, LvlReach V edges d s x) : ∃ d < V, LvlReach V edges d s x := by
  classical
  let d := Nat.find h
  have hd : LvlReach V edges d s x := Nat.find_spec h
  have hs : s < V := lvlReach_lt_left hd
  by_cases hlt : d < V
  · exact ⟨d, hlt, hd⟩
  · exfalso
    rcases lvlReach_to_path hd with ⟨p, hp0, hplast, hstep⟩
    have hcard : Fintype.card (Fin V) < Fintype.card (Fin (d + 1)) := by simp; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt p hcard with ⟨i, j, hne, hpij⟩
    wlog hij : i < j generalizing i j
    · exact this j i hne.symm hpij.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
    let d' := i.val + (d - j.val)
    have hd'_lt : d' < d := by omega
    let q : Fin (d' + 1) → Fin V := fun k =>
      if hk : k.val ≤ i.val then p ⟨k.val, by omega⟩
      else p ⟨j.val + (k.val - i.val), by omega⟩
    have hqstep : ∀ k : Fin d', EdgeAdj V edges (q k.castSucc).val (q k.succ).val := fun k => by
      dsimp [q]
      by_cases hk : k.val < i.val
      · simp only [show k.val ≤ i.val by omega, show k.val + 1 ≤ i.val by omega, dite_true]
        exact hstep ⟨k.val, by omega⟩
      · by_cases hkeq : k.val = i.val
        · simp only [show k.val ≤ i.val by omega, show ¬ (k.val + 1 ≤ i.val) by omega,
            dite_true, dite_false]
          have h1 : (⟨k.val, by omega⟩ : Fin (d + 1)) = i := Fin.ext hkeq
          have h2 : (⟨j.val + (k.val + 1 - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val, by omega⟩ : Fin d).succ := Fin.ext (by simp [hkeq])
          rw [h1, hpij, h2]; exact hstep ⟨j.val, by omega⟩
        · simp only [show ¬ (k.val ≤ i.val) by omega, show ¬ (k.val + 1 ≤ i.val) by omega,
            dite_false]
          have h1 : (⟨j.val + (k.val - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val + (k.val - i.val), by omega⟩ : Fin d).castSucc := Fin.ext (by simp)
          have h2 : (⟨j.val + (k.val + 1 - i.val), by omega⟩ : Fin (d + 1)) =
              (⟨j.val + (k.val - i.val), by omega⟩ : Fin d).succ := Fin.ext (by simp; omega)
          rw [h1, h2]; exact hstep ⟨j.val + (k.val - i.val), by omega⟩
    have hreach := lvlReach_of_path q hqstep
    have hq0 : (q 0).val = s := by simp [q, hp0]
    have hqlast : (q ⟨d', Nat.lt_succ_self d'⟩).val = x := by
      dsimp [q]
      by_cases hle0 : d' ≤ i.val
      · have hjd : j.val = d := by omega
        have hdi : d' = i.val := by omega
        simp only [hle0, dite_true]
        have h1 : (⟨d', by omega⟩ : Fin (d + 1)) = i := Fin.ext hdi
        have h2 : j = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hjd
        rw [h1, hpij, h2, hplast]
      · simp only [hle0, dite_false]
        have h1 : (⟨j.val + (d' - i.val), by omega⟩ : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ :=
          Fin.ext (by dsimp [d']; omega)
        rw [h1, hplast]
    rw [hq0, hqlast] at hreach
    exact Nat.find_min h hd'_lt hreach

private theorem levelIter_eqvGen {V : ℕ} {edges : List (ℕ × ℕ)} {s : ℕ}
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V) :
    ∀ t u d, u < V → d < 11 →
      ((levelStep V edges)^[t]
        ((List.range (11 * V)).map fun idx => (idx / 11 == s) && (idx % 11 == 5))).getD
        (u * 11 + d) false = true →
      Relation.EqvGen (EdgeAdj V edges) s u := by
  intro t; induction t with
  | zero =>
    intro u d hu hd hget
    simp only [Function.iterate_zero, id_eq] at hget
    have hidx : u * 11 + d < 11 * V := by omega
    have hdiv : (u * 11 + d) / 11 = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
    rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range] at hget
    simp only [hdiv, Bool.and_eq_true, beq_iff_eq] at hget
    rw [hget.1]; exact Relation.EqvGen.refl _
  | succ t ih =>
    intro u d hu hd hget
    rw [Function.iterate_succ_apply', levelStep_getD hu hd] at hget
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hget
    rcases hget with (h0 | ⟨hd0, e, he, rfl, hprev⟩) | ⟨hd10, e, he, rfl, hprev⟩
    · exact ih u d hu hd h0
    · exact Relation.EqvGen.trans _ _ _ (ih e.1 (d - 1) (hedges e he).1 (by omega) hprev)
        (Relation.EqvGen.rel _ _ ⟨(hedges e he).1, hu, Or.inl he⟩)
    · exact Relation.EqvGen.trans _ _ _ (ih e.2 (d + 1) (hedges e he).2 (by omega) hprev)
        (Relation.EqvGen.rel _ _ ⟨(hedges e he).2, hu, Or.inr he⟩)

/-- **Soundness and completeness of `canonLevel` and `compHeight`** whenever
`checkLeveling V edges = true`. -/
theorem canonLevel_spec {V : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V) (hck : checkLeveling V edges = true) :
    (∀ u < V, canonLevel V edges u ≤ 5) ∧
    (∀ e ∈ edges, canonLevel V edges e.2 = canonLevel V edges e.1 + 1) ∧
    (∀ u < V, canonLevel V edges u ≤ compHeight V edges u) ∧
    (∀ u < V, compHeight V edges u ≤ 5) ∧
    (∀ u w, u < V → w < V → Relation.EqvGen (EdgeAdj V edges) u w →
      compHeight V edges u = compHeight V edges w) ∧
    (∀ u < V, ∃ w < V, Relation.EqvGen (EdgeAdj V edges) u w ∧ canonLevel V edges w = 0) ∧
    (∀ u < V, ∃ w < V, Relation.EqvGen (EdgeAdj V edges) u w ∧
      canonLevel V edges w = compHeight V edges u) := by
  unfold checkLeveling at hck
  rw [List.all_eq_true] at hck
  have hcomp : ∀ u < V,
      let rep := repList V edges
      let tab := levelTable V edges (rep.getD u V)
      (∀ x < V, ∀ d1 < 11, ∀ d2 < 11, tab.getD (x * 11 + d1) false = true →
        tab.getD (x * 11 + d2) false = true → d1 = d2) ∧
      (∀ e ∈ edges, ∀ d < 11,
        (tab.getD (e.1 * 11 + d) false = true →
          d < 10 ∧ tab.getD (e.2 * 11 + (d + 1)) false = true) ∧
        (tab.getD (e.2 * 11 + d) false = true →
          0 < d ∧ tab.getD (e.1 * 11 + (d - 1)) false = true)) ∧
      (∀ d1 < 11, ∀ d2 < 11, (∃ x < V, tab.getD (x * 11 + d1) false = true) →
        (∃ x < V, tab.getD (x * 11 + d2) false = true) → d1 ≤ d2 + 5) := by
    intro u hu
    have hcu := hck u (List.mem_range.mpr hu)
    dsimp [checkCompLevel] at hcu
    simp only [Bool.and_eq_true] at hcu
    refine ⟨?_, ?_, ?_⟩
    · intro x hx d1 hd1 d2 hd2 h1 h2
      have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcu.1.1 x
        (List.mem_range.mpr hx)) d1 (List.mem_range.mpr hd1)) d2 (List.mem_range.mpr hd2)
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rcases h with (hEq | hfl) | hfl
      · exact hEq
      · rw [h1] at hfl; simp at hfl
      · rw [h2] at hfl; simp at hfl
    · intro e he d hd
      have h := List.all_eq_true.mp (List.all_eq_true.mp hcu.1.2 e he) d (List.mem_range.mpr hd)
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      constructor
      · intro h1
        rcases h.1 with hfl | hr
        · rw [h1] at hfl; simp at hfl
        · exact hr
      · intro h2
        rcases h.2 with hfl | hr
        · rw [h2] at hfl; simp at hfl
        · exact hr
    · intro d1 hd1 d2 hd2 ⟨x1, hx1, h1⟩ ⟨x2, hx2, h2⟩
      have h := List.all_eq_true.mp (List.all_eq_true.mp hcu.2 d1 (List.mem_range.mpr hd1)) d2
        (List.mem_range.mpr hd2)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      rcases h with (hfl | hfl) | hle
      · rw [List.any_eq_false] at hfl
        have h1' := hfl x1 (List.mem_range.mpr hx1); rw [h1] at h1'; simp at h1'
      · rw [List.any_eq_false] at hfl
        have h2' := hfl x2 (List.mem_range.mpr hx2); rw [h2] at h2'; simp at h2'
      · omega
  -- Extract unique offset `d(x)` for any `x` in `u`'s component
  have hhasOff : ∀ u < V, ∀ x < V, Relation.EqvGen (EdgeAdj V edges) u x →
      ∃ d < 11,
        (levelTable V edges ((repList V edges).getD u V)).getD (x * 11 + d) false = true := by
    intro u hu x hx heqv
    let s := (repList V edges).getD u V
    have hs : s < V := repList_getD_lt hu
    have heqv_sx : Relation.EqvGen (EdgeAdj V edges) s x :=
      Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (repList_getD_eqvGen hu)) heqv
    have hedgeOk := (hcomp u hu).2.1
    suffices hprop : ∀ a b, Relation.EqvGen (EdgeAdj V edges) a b →
        ((∃ d < 11, (levelTable V edges s).getD (a * 11 + d) false = true) ↔
         (∃ d < 11, (levelTable V edges s).getD (b * 11 + d) false = true)) from
      (hprop s x heqv_sx).mp ⟨5, by omega, levelTable_root hs⟩
    intro a b hab
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel a b hrel =>
      constructor
      · rintro ⟨d, hd, htd⟩
        rcases hrel.2.2 with hm | hm
        · have hr := (hedgeOk (a, b) hm d hd).1 htd; exact ⟨d + 1, by omega, hr.2⟩
        · have hr := (hedgeOk (b, a) hm d hd).2 htd; exact ⟨d - 1, by omega, hr.2⟩
      · rintro ⟨d, hd, htd⟩
        rcases hrel.2.2 with hm | hm
        · have hr := (hedgeOk (a, b) hm d hd).2 htd; exact ⟨d - 1, by omega, hr.2⟩
        · have hr := (hedgeOk (b, a) hm d hd).1 htd; exact ⟨d + 1, by omega, hr.2⟩
  -- Characterize `minD`, `maxD`, and `du` for every `u < V`
  have hbounds : ∀ u < V,
      let tab := levelTable V edges ((repList V edges).getD u V)
      let minD := (List.range 11).foldl (fun acc d =>
        if (List.range V).any (fun w => tab.getD (w * 11 + d) false) then min acc d else acc) 10
      let maxD := (List.range 11).foldl (fun acc d =>
        if (List.range V).any (fun w => tab.getD (w * 11 + d) false) then max acc d else acc) 0
      let du := (List.range 11).foldl
        (fun acc d => if tab.getD (u * 11 + d) false then d else acc) 0
      minD ≤ du ∧ du ≤ maxD ∧ maxD ≤ minD + 5 ∧
      (∃ w < V, Relation.EqvGen (EdgeAdj V edges) u w ∧
        tab.getD (w * 11 + minD) false = true) ∧
      (∃ w < V, Relation.EqvGen (EdgeAdj V edges) u w ∧
        tab.getD (w * 11 + maxD) false = true) ∧
      tab.getD (u * 11 + du) false = true ∧ du < 11 := by
    intro u hu
    dsimp only
    let s := (repList V edges).getD u V
    have hs : s < V := repList_getD_lt hu
    let tab := levelTable V edges s
    let p : ℕ → Bool := fun d => (List.range V).any fun w => tab.getD (w * 11 + d) false
    rcases hhasOff u hu u hu (Relation.EqvGen.refl u) with ⟨d₀, hd₀, htd₀⟩
    have hp_d0 : p d₀ = true := List.any_eq_true.mpr ⟨u, List.mem_range.mpr hu, htd₀⟩
    have hdu : (List.range 11).foldl
        (fun acc d => if tab.getD (u * 11 + d) false then d else acc) 0 = d₀ :=
      foldl_unique_eq (List.range 11) (fun d => tab.getD (u * 11 + d) false) d₀ 0
          (List.mem_range.mpr hd₀) htd₀
          (fun d hd htd => (hcomp u hu).1 u hu d (List.mem_range.mp hd) d₀ hd₀ htd htd₀)
    rcases foldl_min_spec (List.range 11) id p 10 with ⟨hmin_le10, hmin_le, hmin_ch⟩
    rcases foldl_max_spec (List.range 11) id p 0 with ⟨hmax_ge0, hmax_ge, hmax_ch⟩
    dsimp only [id_eq] at hmin_le10 hmin_le hmin_ch hmax_ge0 hmax_ge hmax_ch
    have hmin_att : ∃ w < V, tab.getD (w * 11 + (List.range 11).foldl
        (fun acc d => if p d then min acc d else acc) 10) false = true ∧
        (List.range 11).foldl (fun acc d => if p d then min acc d else acc) 10 < 11 := by
      rcases hmin_ch with hEq | ⟨d, hd, hpd, hEq⟩
      · have hle_d0 := hmin_le d₀ (List.mem_range.mpr hd₀) hp_d0
        have hEq10 : d₀ = 10 := by omega
        exact ⟨u, hu, by rwa [hEq, ← hEq10], by omega⟩
      · rcases List.any_eq_true.mp hpd with ⟨w, hw, htw⟩
        exact ⟨w, List.mem_range.mp hw, by rwa [hEq], by rw [hEq]; exact List.mem_range.mp hd⟩
    have hmax_att : ∃ w < V, tab.getD (w * 11 + (List.range 11).foldl
        (fun acc d => if p d then max acc d else acc) 0) false = true ∧
        (List.range 11).foldl (fun acc d => if p d then max acc d else acc) 0 < 11 := by
      rcases hmax_ch with hEq | ⟨d, hd, hpd, hEq⟩
      · have hge_d0 := hmax_ge d₀ (List.mem_range.mpr hd₀) hp_d0
        have hEq0 : d₀ = 0 := by omega
        exact ⟨u, hu, by rwa [hEq, ← hEq0], by omega⟩
      · rcases List.any_eq_true.mp hpd with ⟨w, hw, htw⟩
        exact ⟨w, List.mem_range.mp hw, by rwa [hEq], by rw [hEq]; exact List.mem_range.mp hd⟩
    rcases hmin_att with ⟨w1, hw1, htw1, hmin_lt⟩
    rcases hmax_att with ⟨w2, hw2, htw2, hmax_lt⟩
    have hspan := (hcomp u hu).2.2 _ hmax_lt _ hmin_lt ⟨w2, hw2, htw2⟩ ⟨w1, hw1, htw1⟩
    have heqv_w1 : Relation.EqvGen (EdgeAdj V edges) u w1 :=
      Relation.EqvGen.trans _ _ _ (repList_getD_eqvGen hu)
        (levelIter_eqvGen hedges V w1 _ hw1 hmin_lt htw1)
    have heqv_w2 : Relation.EqvGen (EdgeAdj V edges) u w2 :=
      Relation.EqvGen.trans _ _ _ (repList_getD_eqvGen hu)
        (levelIter_eqvGen hedges V w2 _ hw2 hmax_lt htw2)
    refine ⟨?_, ?_, hspan, ⟨w1, hw1, heqv_w1, htw1⟩, ⟨w2, hw2, heqv_w2, htw2⟩,
      by rwa [hdu], by rw [hdu]; exact hd₀⟩
    · rw [hdu]; exact hmin_le d₀ (List.mem_range.mpr hd₀) hp_d0
    · rw [hdu]; exact hmax_ge d₀ (List.mem_range.mpr hd₀) hp_d0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; rcases hbounds u hu with ⟨h1, h2, h3, _⟩; dsimp [canonLevel]; omega
  · intro e he
    have ha := (hedges e he).1; have hb := (hedges e he).2
    have hrep : (repList V edges).getD e.1 V = (repList V edges).getD e.2 V :=
      (repList_getD_eq_iff ha hb).mpr (Relation.EqvGen.rel _ _ ⟨ha, hb, Or.inl he⟩)
    rcases hbounds e.1 ha with ⟨hmin1, _, _, _, _, ht1, hd1⟩
    rcases hbounds e.2 hb with ⟨_, _, _, _, _, ht2, hd2⟩
    have hstep := ((hcomp e.1 ha).2.1 e he _ hd1).1 ht1
    rw [← hrep] at ht2 hd2
    have hEq : (List.range 11).foldl
          (fun acc d => if (levelTable V edges ((repList V edges).getD e.1 V)).getD
            (e.2 * 11 + d) false then d else acc) 0 =
        (List.range 11).foldl
          (fun acc d => if (levelTable V edges ((repList V edges).getD e.1 V)).getD
            (e.1 * 11 + d) false then d else acc) 0 + 1 :=
      (hcomp e.1 ha).1 e.2 hb _ hd2 _ (by omega) ht2 hstep.2
    dsimp [canonLevel]; rw [← hrep, hEq]; omega
  · intro u hu; rcases hbounds u hu with ⟨h1, h2, _, _⟩; dsimp [canonLevel, compHeight]; omega
  · intro u hu; rcases hbounds u hu with ⟨_, _, h3, _⟩; dsimp [compHeight]; omega
  · intro u w hu hw heqv
    have hrep := (repList_getD_eq_iff hu hw).mpr heqv
    dsimp [compHeight]; rw [hrep]
  · intro u hu
    rcases hbounds u hu with ⟨_, _, _, ⟨w, hw, heqv, htw⟩, _⟩
    have hrep := (repList_getD_eq_iff hu hw).mpr heqv
    rcases hbounds w hw with ⟨hminw, _, _, _, _, htw', hdw'⟩
    have hEq : (List.range 11).foldl (fun acc d => if (levelTable V edges
        ((repList V edges).getD u V)).getD (w * 11 + d) false then d else acc) 0 =
        (List.range 11).foldl (fun acc d => if (List.range V).any (fun x =>
          (levelTable V edges ((repList V edges).getD u V)).getD (x * 11 + d) false)
          then min acc d else acc) 10 := by
      have hmin_lt : (List.range 11).foldl (fun acc d => if (List.range V).any (fun x =>
          (levelTable V edges ((repList V edges).getD u V)).getD (x * 11 + d) false)
          then min acc d else acc) 10 < 11 := by
        have := (foldl_min_spec (List.range 11) id (fun d => (List.range V).any (fun x =>
          (levelTable V edges ((repList V edges).getD u V)).getD (x * 11 + d) false)) 10).1
        dsimp only [id_eq] at this; omega
      rw [hrep] at htw hmin_lt ⊢
      exact (hcomp w hw).1 w hw _ hdw' _ hmin_lt htw' htw
    refine ⟨w, hw, heqv, ?_⟩
    dsimp [canonLevel]; rw [← hrep, hEq]; omega
  · intro u hu
    rcases hbounds u hu with ⟨_, _, _, _, ⟨w, hw, heqv, htw⟩, _⟩
    have hrep := (repList_getD_eq_iff hu hw).mpr heqv
    rcases hbounds w hw with ⟨_, _, _, _, _, htw', hdw'⟩
    have hEq : (List.range 11).foldl (fun acc d => if (levelTable V edges
        ((repList V edges).getD u V)).getD (w * 11 + d) false then d else acc) 0 =
        (List.range 11).foldl (fun acc d => if (List.range V).any (fun x =>
          (levelTable V edges ((repList V edges).getD u V)).getD (x * 11 + d) false)
          then max acc d else acc) 0 := by
      have hmax_lt : (List.range 11).foldl (fun acc d => if (List.range V).any (fun x =>
          (levelTable V edges ((repList V edges).getD u V)).getD (x * 11 + d) false)
          then max acc d else acc) 0 < 11 := by
        rcases (foldl_max_spec (List.range 11) id (fun d => (List.range V).any (fun x =>
          (levelTable V edges ((repList V edges).getD u V)).getD (x * 11 + d) false)) 0).2.2 with
            h0 | ⟨d, hd, _, h0⟩
        · dsimp only [id_eq] at h0; rw [h0]; omega
        · dsimp only [id_eq] at h0; rw [h0]; exact List.mem_range.mp hd
      rw [hrep] at htw hmax_lt ⊢
      exact (hcomp w hw).1 w hw _ hdw' _ hmax_lt htw' htw
    refine ⟨w, hw, heqv, ?_⟩
    dsimp [canonLevel, compHeight]; rw [← hrep, hEq]

/-- **Correctness of `checkLeveling`**: assuming every edge endpoint in `edges` is `< V`,
`checkLeveling V edges = true` iff there exists a valid `Fin 6`-leveling `lvl : ℕ → ℕ` (every edge
increases `lvl` by `1`, all `lvl u ≤ 5`). -/
theorem checkLeveling_eq_true_iff {V : ℕ} {edges : List (ℕ × ℕ)}
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V) :
    checkLeveling V edges = true ↔
      ∃ lvl : ℕ → ℕ, (∀ u < V, lvl u ≤ 5) ∧ (∀ e ∈ edges, lvl e.2 = lvl e.1 + 1) := by
  constructor
  · intro hck
    have hs := canonLevel_spec hedges hck
    exact ⟨canonLevel V edges, hs.1, hs.2.1⟩
  · rintro ⟨lvl, hlvl, hedge⟩
    unfold checkLeveling
    rw [List.all_eq_true]
    intro u hu
    have hu' : u < V := List.mem_range.mp hu
    let s := (repList V edges).getD u V
    have hs : s < V := repList_getD_lt hu'
    have hsound : ∀ t x d, x < V → d < 11 →
        ((levelStep V edges)^[t]
          ((List.range (11 * V)).map fun idx => (idx / 11 == s) && (idx % 11 == 5))).getD
          (x * 11 + d) false = true →
        d + lvl s = lvl x + 5 := by
      intro t; induction t with
      | zero =>
        intro x d hx hd hget
        simp only [Function.iterate_zero, id_eq] at hget
        have hidx : x * 11 + d < 11 * V := by omega
        have hdiv : (x * 11 + d) / 11 = x := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
        have hmod : (x * 11 + d) % 11 = d := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
        rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range] at hget
        simp only [hdiv, hmod, Bool.and_eq_true, beq_iff_eq] at hget
        rw [hget.1, hget.2]; omega
      | succ t ih =>
        intro x d hx hd hget
        rw [Function.iterate_succ_apply', levelStep_getD hx hd] at hget
        simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, beq_iff_eq,
          decide_eq_true_eq] at hget
        rcases hget with (h0 | ⟨hd0, e, he, rfl, hprev⟩) | ⟨hd10, e, he, rfl, hprev⟩
        · exact ih x d hx hd h0
        · have h1 := ih e.1 (d - 1) (hedges e he).1 (by omega) hprev
          have h2 := hedge e he; omega
        · have h1 := ih e.2 (d + 1) (hedges e he).2 (by omega) hprev
          have h2 := hedge e he; omega
    have hcomp_reach : ∀ t s' x, LvlReach V edges t s' x → s' = s →
        ((levelStep V edges)^[t]
          ((List.range (11 * V)).map fun idx => (idx / 11 == s) && (idx % 11 == 5))).getD
          (x * 11 + (lvl x + 5 - lvl s)) false = true := by
      intro t s' x hr
      induction hr with
      | zero _ =>
        rintro rfl
        have h5 : lvl s + 5 - lvl s = 5 := by have := hlvl s hs; omega
        rw [h5]
        simp only [Function.iterate_zero, id_eq]
        have hidx : s * 11 + 5 < 11 * V := by omega
        have hdiv : (s * 11 + 5) / 11 = s := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega)]; simp
        have hmod : (s * 11 + 5) % 11 = 5 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_map, List.getElem_range]
        simp [hdiv, hmod]
      | @step d s' y x hprev hadj ih =>
        rintro rfl
        have ih' := ih rfl
        have hy := lvlReach_lt_right hprev
        have hx := hadj.2.1
        have hly := hlvl y hy; have hlx := hlvl x hx; have hls := hlvl s hs
        rw [Function.iterate_succ_apply', levelStep_getD hx (by omega)]
        rcases hadj.2.2 with hm | hm
        · have heq := hedge (y, x) hm; dsimp only at heq
          have hdx : 0 < lvl x + 5 - lvl s := by omega
          have hsub : lvl x + 5 - lvl s - 1 = lvl y + 5 - lvl s := by omega
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
            beq_iff_eq]
          exact Or.inl (Or.inr ⟨hdx, (y, x), hm, rfl, by rwa [hsub]⟩)
        · have heq := hedge (x, y) hm; dsimp only at heq
          have hdx : lvl x + 5 - lvl s < 10 := by omega
          have hadd : lvl x + 5 - lvl s + 1 = lvl y + 5 - lvl s := by omega
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
            beq_iff_eq]
          exact Or.inr ⟨hdx, (x, y), hm, rfl, by rwa [hadd]⟩
    dsimp [checkCompLevel]
    simp only [Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [List.all_eq_true]; intro x hx
      rw [List.all_eq_true]; intro d1 hd1
      rw [List.all_eq_true]; intro d2 hd2
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true']
      by_cases h1 : (levelTable V edges s).getD (x * 11 + d1) false = true
      · by_cases h2 : (levelTable V edges s).getD (x * 11 + d2) false = true
        · left; left
          have hs1 := hsound V x d1 (List.mem_range.mp hx) (List.mem_range.mp hd1) h1
          have hs2 := hsound V x d2 (List.mem_range.mp hx) (List.mem_range.mp hd2) h2
          omega
        · right; exact Bool.eq_false_iff.mpr h2
      · left; right; exact Bool.eq_false_iff.mpr h1
    · rw [List.all_eq_true]; intro e he
      rw [List.all_eq_true]; intro d hd
      have hd' := List.mem_range.mp hd
      have ha := (hedges e he).1; have hb := (hedges e he).2
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · by_cases h1 : (levelTable V edges s).getD (e.1 * 11 + d) false = true
        · right
          have hsd := hsound V e.1 d ha hd' h1
          have heq := hedge e he; have hlb := hlvl e.2 hb; have hls := hlvl s hs
          have hreach_a := levelIter_eqvGen hedges V e.1 d ha hd' h1
          rcases exists_lt_V_lvlReach ((lvlReach_of_eqvGen hreach_a).1 hs) with ⟨t, ht, hrt⟩
          have hrt' := LvlReach.step hrt ⟨ha, hb, Or.inl he⟩
          have htab := levelIter_mono hb (by omega) (show t + 1 ≤ V by omega)
            (hcomp_reach (t + 1) s e.2 hrt' rfl)
          have hdeq : lvl e.2 + 5 - lvl s = d + 1 := by omega
          rw [hdeq] at htab
          exact ⟨by omega, htab⟩
        · left; exact Bool.eq_false_iff.mpr h1
      · by_cases h2 : (levelTable V edges s).getD (e.2 * 11 + d) false = true
        · right
          have hsd := hsound V e.2 d hb hd' h2
          have heq := hedge e he; have hla := hlvl e.1 ha; have hls := hlvl s hs
          have hreach_b := levelIter_eqvGen hedges V e.2 d hb hd' h2
          rcases exists_lt_V_lvlReach ((lvlReach_of_eqvGen hreach_b).1 hs) with ⟨t, ht, hrt⟩
          have hrt' := LvlReach.step hrt ⟨hb, ha, Or.inr he⟩
          have htab := levelIter_mono ha (by omega) (show t + 1 ≤ V by omega)
            (hcomp_reach (t + 1) s e.1 hrt' rfl)
          have hdeq : lvl e.1 + 5 - lvl s = d - 1 := by omega
          rw [hdeq] at htab
          exact ⟨by omega, htab⟩
        · left; exact Bool.eq_false_iff.mpr h2
    · rw [List.all_eq_true]; intro d1 hd1
      rw [List.all_eq_true]; intro d2 hd2
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      by_cases h1 : (List.range V).any (fun x => (levelTable V edges s).getD (x * 11 + d1) false)
      · by_cases h2 : (List.range V).any (fun x => (levelTable V edges s).getD (x * 11 + d2) false)
        · right
          rcases List.any_eq_true.mp h1 with ⟨x1, hx1, ht1⟩
          rcases List.any_eq_true.mp h2 with ⟨x2, hx2, ht2⟩
          have hs1 := hsound V x1 d1 (List.mem_range.mp hx1) (List.mem_range.mp hd1) ht1
          have hs2 := hsound V x2 d2 (List.mem_range.mp hx2) (List.mem_range.mp hd2) ht2
          have hl1 := hlvl x1 (List.mem_range.mp hx1)
          omega
        · left; right; exact Bool.eq_false_iff.mpr h2
      · left; left; exact Bool.eq_false_iff.mpr h1

/-! ### Polynomial-time computability of the leveling toolkit -/

theorem computableInPolyTime_levelTable :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => levelTable p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary) encBits := by
  unfold levelTable
  let encPar := encPair encUnary (encList (encPair encUnary encUnary))
  let encIn := encPair encPar encUnary
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => levelStep q.1.1 q.1.2 q.2)
      (encPair encPar encBits) encBits := by
    unfold levelStep
    have hV : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.1.1)
        (encPair encPar encBits) encUnary := (fst _ _).comp (fst _ _)
    have h11V := unary_mul' (const 11) hV
    refine (bits_encList_polyTime encBool).2.comp (mapWithInput (unary_range' h11V) ?_)
    let encQ := encPair (encPair encPar encBits) encUnary
    have htab : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ => r.1.2)
        encQ encBits := (snd _ _).comp (fst _ _)
    have hedges : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ => r.1.1.2)
        encQ (encList (encPair encUnary encUnary)) :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hidx : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ => r.2)
        encQ encUnary := snd _ _
    have hu := unary_div' hidx (const 11)
    have hd := unary_mod' hidx (const 11)
    have hget0 := bitsGetDWithInput htab hidx false
    have hany1 : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ =>
        r.1.1.2.any fun e => (e.2 == r.2 / 11) && r.1.2.getD (e.1 * 11 + (r.2 % 11 - 1)) false)
        encQ encBool :=
      anyWithInput hedges (bool_and'
        (unary_beq ((snd _ _).comp (snd _ _)) (hu.comp (fst _ _)))
        (bitsGetDWithInput (htab.comp (fst _ _))
          (unary_add' (unary_mul' ((fst _ _).comp (snd _ _)) (const 11))
            (unary_sub' (hd.comp (fst _ _)) (const 1))) false))
    have hany2 : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ =>
        r.1.1.2.any fun e => (e.1 == r.2 / 11) && r.1.2.getD (e.2 * 11 + (r.2 % 11 + 1)) false)
        encQ encBool :=
      anyWithInput hedges (bool_and'
        (unary_beq ((fst _ _).comp (snd _ _)) (hu.comp (fst _ _)))
        (bitsGetDWithInput (htab.comp (fst _ _))
          (unary_add' (unary_mul' ((snd _ _).comp (snd _ _)) (const 11))
            (unary_add' (hd.comp (fst _ _)) (const 1))) false))
    exact bool_or' (bool_or' hget0 (bool_and' (unary_lt.comp ((const 0).prod hd)) hany1))
      (bool_and' (unary_lt.comp (hd.prod (const 10))) hany2)
  have hinit : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (List.range (11 * p.1.1)).map fun idx => (idx / 11 == p.2) && (idx % 11 == 5))
      encIn encBits :=
    (bits_encList_polyTime encBool).2.comp
      (mapWithInput (unary_range' (unary_mul' (const 11) ((fst _ _).comp (fst _ _))))
        (bool_and' (unary_beq (unary_div' (snd _ _) (const 11)) ((snd _ _).comp (fst _ _)))
          (unary_beq (unary_mod' (snd _ _) (const 11)) (const 5))))
  have hpb : PolyBounded (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => (encIn p).length)
      (fun p => 11 * (encIn p).length) := by
    simpa only [Nat.mul_comm] using
      (PolyBounded.self (size := fun p : (ℕ × List (ℕ × ℕ)) × ℕ => (encIn p).length)).mul
        (.const 11)
  refine iterateWith (encPar := encPar) (par := fun p : (ℕ × List (ℕ × ℕ)) × ℕ => p.1)
    (count := fun p => p.1.1) (step := fun par tab => levelStep par.1 par.2 tab)
    (fst _ _) ((fst _ _).comp (fst _ _)) hinit hstep hpb (fun p i _ => ?_)
  change ((levelStep p.1.1 p.1.2)^[i] _).length ≤ 11 * (encIn p).length
  rw [levelIter_length]
  have hVp : p.1.1 ≤ (encIn p).length := by
    have h1 : p.1.1 ≤ (encPar p.1).length := by
      simp only [encPar, length_encPair, encUnary_apply, List.length_replicate]; omega
    have h2 : (encPar p.1).length ≤ (encIn p).length := by
      simp only [encIn, length_encPair]; omega
    omega
  omega

private theorem computableInPolyTime_checkCompLevel :
    ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => checkCompLevel q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encBits) encBool := by
  unfold checkCompLevel
  let encPar := encPair encUnary (encList (encPair encUnary encUnary))
  let encQ := encPair encPar encBits
  have hV : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.1.1) encQ encUnary :=
    (fst _ _).comp (fst _ _)
  have hedges : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.1.2)
      encQ (encList (encPair encUnary encUnary)) := (snd _ _).comp (fst _ _)
  have htab : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.2)
      encQ encBits := snd _ _
  have huniq : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool =>
      (List.range q.1.1).all fun u => (List.range 11).all fun d1 => (List.range 11).all fun d2 =>
        (d1 == d2) || !q.2.getD (u * 11 + d1) false || !q.2.getD (u * 11 + d2) false)
      encQ encBool :=
    allWithInput (unary_range' hV)
      (allWithInput (const (List.range 11))
        (allWithInput (const (List.range 11))
          (bool_or' (bool_or'
            (unary_beq ((snd _ _).comp (fst _ _)) (snd _ _))
            (bool_not.comp (bitsGetDWithInput
              (htab.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
              (unary_add' (unary_mul' ((snd _ _).comp ((fst _ _).comp (fst _ _))) (const 11))
                ((snd _ _).comp (fst _ _))) false)))
            (bool_not.comp (bitsGetDWithInput
              (htab.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
              (unary_add' (unary_mul' ((snd _ _).comp ((fst _ _).comp (fst _ _))) (const 11))
                (snd _ _)) false)))))
  have hedgeOk : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool =>
      q.1.2.all fun e => (List.range 11).all fun d =>
        (!q.2.getD (e.1 * 11 + d) false ||
          (decide (d < 10) && q.2.getD (e.2 * 11 + (d + 1)) false)) &&
        (!q.2.getD (e.2 * 11 + d) false ||
          (decide (0 < d) && q.2.getD (e.1 * 11 + (d - 1)) false))) encQ encBool :=
    allWithInput hedges (allWithInput (const (List.range 11))
      (bool_and'
        (bool_or'
          (bool_not.comp (bitsGetDWithInput (htab.comp ((fst _ _).comp (fst _ _)))
            (unary_add' (unary_mul' ((fst _ _).comp ((snd _ _).comp (fst _ _))) (const 11))
              (snd _ _)) false))
          (bool_and' (unary_lt.comp ((snd _ _).prod (const 10)))
            (bitsGetDWithInput (htab.comp ((fst _ _).comp (fst _ _)))
              (unary_add' (unary_mul' ((snd _ _).comp ((snd _ _).comp (fst _ _))) (const 11))
                (unary_add' (snd _ _) (const 1))) false)))
        (bool_or'
          (bool_not.comp (bitsGetDWithInput (htab.comp ((fst _ _).comp (fst _ _)))
            (unary_add' (unary_mul' ((snd _ _).comp ((snd _ _).comp (fst _ _))) (const 11))
              (snd _ _)) false))
          (bool_and' (unary_lt.comp ((const 0).prod (snd _ _)))
            (bitsGetDWithInput (htab.comp ((fst _ _).comp (fst _ _)))
              (unary_add' (unary_mul' ((fst _ _).comp ((snd _ _).comp (fst _ _))) (const 11))
                (unary_sub' (snd _ _) (const 1))) false)))))
  have hspanOk : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool =>
      (List.range 11).all fun d1 => (List.range 11).all fun d2 =>
        !(List.range q.1.1).any (fun u => q.2.getD (u * 11 + d1) false) ||
        !(List.range q.1.1).any (fun u => q.2.getD (u * 11 + d2) false) ||
        decide (d1 < d2 + 6)) encQ encBool :=
    allWithInput (const (List.range 11)) (allWithInput (const (List.range 11))
      (bool_or' (bool_or'
        (bool_not.comp (anyWithInput (unary_range' (hV.comp ((fst _ _).comp (fst _ _))))
          (bitsGetDWithInput (htab.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
            (unary_add' (unary_mul' (snd _ _) (const 11))
              ((snd _ _).comp ((fst _ _).comp (fst _ _)))) false)))
        (bool_not.comp (anyWithInput (unary_range' (hV.comp ((fst _ _).comp (fst _ _))))
          (bitsGetDWithInput (htab.comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
            (unary_add' (unary_mul' (snd _ _) (const 11))
              ((snd _ _).comp (fst _ _))) false))))
        (unary_lt.comp (((snd _ _).comp (fst _ _)).prod (unary_add' (snd _ _) (const 6))))))
  exact bool_and' (bool_and' huniq hedgeOk) hspanOk

theorem computableInPolyTime_checkLeveling :
    ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => checkLeveling p.1 p.2)
      (encPair encUnary (encList (encPair encUnary encUnary))) encBool := by
  let encPar := encPair encUnary (encList (encPair encUnary encUnary))
  have hrep : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => repList p.1 p.2)
      encPar (encList encUnary) := computableInPolyTime_repList
  have hget : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (repList q.1.1 q.1.2).getD q.2 q.1.1) (encPair encPar encUnary) encUnary := by
    have heq : (fun q : (ℕ × List (ℕ × ℕ)) × ℕ => (repList q.1.1 q.1.2).getD q.2 q.1.1) =
        fun q => if decide (q.2 < (repList q.1.1 q.1.2).length) then
          (repList q.1.1 q.1.2).getD q.2 0 else q.1.1 :=
      funext fun q => getD_nat_eq_ite _ _ _
    rw [heq]
    exact ite'
      (unary_lt.comp ((snd encPar encUnary).prod
        ((length_list encUnary).comp (hrep.comp (fst encPar encUnary)))))
      (listGetDWithInput (hrep.comp (fst encPar encUnary)) (snd encPar encUnary) 0)
      ((fst encUnary (encList (encPair encUnary encUnary))).comp (fst encPar encUnary))
  have htab : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ =>
      levelTable q.1.1 q.1.2 ((repList q.1.1 q.1.2).getD q.2 q.1.1))
      (encPair encPar encUnary) encBits :=
    (computableInPolyTime_levelTable.comp ((fst encPar encUnary).prod hget)).of_enc_eq
      fun _ => by dsimp only [Function.comp_def]
  have hbody : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ =>
      checkCompLevel q.1.1 q.1.2
        (levelTable q.1.1 q.1.2 ((repList q.1.1 q.1.2).getD q.2 q.1.1)))
      (encPair encPar encUnary) encBool :=
    (computableInPolyTime_checkCompLevel.comp ((fst encPar encUnary).prod htab)).of_enc_eq
      fun _ => by dsimp only [Function.comp_def]
  have hlist : ComputableInPolyTime (fun p : ℕ × List (ℕ × ℕ) => List.range p.1)
      encPar (encList encUnary) :=
    (unary_range' (fst encUnary (encList (encPair encUnary encUnary)))).of_enc_eq
      fun _ => by dsimp only [Function.comp_def]
  exact (allWithInput hlist hbody).of_enc_eq fun _ => by dsimp only [checkLeveling]

private theorem computableInPolyTime_minD_maxD :
    ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool =>
      (List.range 11).foldl (fun acc d =>
        if (List.range q.1.1).any (fun w => q.2.getD (w * 11 + d) false) then min acc d else acc)
        10) (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encBits) encUnary ∧
    ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool =>
      (List.range 11).foldl (fun acc d =>
        if (List.range q.1.1).any (fun w => q.2.getD (w * 11 + d) false) then max acc d else acc)
        0) (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encBits) encUnary := by
  let encPar := encPair encUnary (encList (encPair encUnary encUnary))
  let encQ := encPair encPar encBits
  have hV : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.1.1) encQ encUnary :=
    (fst _ _).comp (fst _ _)
  have htab : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => q.2) encQ encBits :=
    snd _ _
  have hany : ∀ d : ℕ, ComputableInPolyTime
      (fun p : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ =>
        (List.range p.1.1.1).any fun w => p.1.2.getD (w * 11 + d) false)
      (encPair encQ encUnary) encBool := fun d => by
    have h1 : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool =>
        (List.range q.1.1).any fun w => q.2.getD (w * 11 + d) false) encQ encBool :=
      anyWithInput (unary_range' hV) (bitsGetDWithInput (htab.comp (fst encQ encUnary))
        (unary_add' (unary_mul' (snd encQ encUnary) (const 11)) (const d)) false)
    exact h1.comp (fst encQ encUnary)
  constructor
  · exact computableInPolyTime_foldl_const (List.range 11) (const 10) fun d _ =>
      ite' (hany d) (unary_min' (snd _ _) (const d)) (snd _ _)
  · exact computableInPolyTime_foldl_const (List.range 11) (const 0) fun d _ =>
      ite' (hany d) (unary_max' (snd _ _) (const d)) (snd _ _)

theorem computableInPolyTime_canonLevel :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => canonLevel p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary) encUnary := by
  let encPar := encPair encUnary (encList (encPair encUnary encUnary))
  let encIn := encPair encPar encUnary
  unfold canonLevel
  have hget : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => (repList p.1.1 p.1.2).getD p.2 p.1.1)
      encIn encUnary := by
    have heq : (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => (repList p.1.1 p.1.2).getD p.2 p.1.1) =
        fun p => if decide (p.2 < (repList p.1.1 p.1.2).length) then
          (repList p.1.1 p.1.2).getD p.2 0 else p.1.1 := funext fun p => getD_nat_eq_ite _ _ _
    rw [heq]
    exact ite' (unary_lt.comp ((snd _ _).prod ((length_list encUnary).comp
      (computableInPolyTime_repList.comp (fst _ _)))))
      (listGetDWithInput (computableInPolyTime_repList.comp (fst _ _)) (snd _ _) 0)
      ((fst _ _).comp (fst _ _))
  have htab : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
      levelTable p.1.1 p.1.2 ((repList p.1.1 p.1.2).getD p.2 p.1.1)) encIn encBits :=
    computableInPolyTime_levelTable.comp ((fst _ _).prod hget)
  have hminD := computableInPolyTime_minD_maxD.1.comp ((fst _ _).prod htab)
  have hdu : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
      (List.range 11).foldl (fun acc d =>
        if (levelTable p.1.1 p.1.2 ((repList p.1.1 p.1.2).getD p.2 p.1.1)).getD (p.2 * 11 + d) false
        then d else acc) 0) encIn encUnary :=
    computableInPolyTime_foldl_const (List.range 11) (const 0) fun d _ =>
      ite' (bitsGetDWithInput (htab.comp (fst _ _))
        (unary_add' (unary_mul' ((snd _ _).comp (fst _ _)) (const 11)) (const d)) false)
        (const d) (snd _ _)
  exact unary_sub' hdu hminD

theorem computableInPolyTime_compHeight :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => compHeight p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary) encUnary := by
  let encPar := encPair encUnary (encList (encPair encUnary encUnary))
  let encIn := encPair encPar encUnary
  unfold compHeight
  have hget : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => (repList p.1.1 p.1.2).getD p.2 p.1.1)
      encIn encUnary := by
    have heq : (fun p : (ℕ × List (ℕ × ℕ)) × ℕ => (repList p.1.1 p.1.2).getD p.2 p.1.1) =
        fun p => if decide (p.2 < (repList p.1.1 p.1.2).length) then
          (repList p.1.1 p.1.2).getD p.2 0 else p.1.1 := funext fun p => getD_nat_eq_ite _ _ _
    rw [heq]
    exact ite' (unary_lt.comp ((snd _ _).prod ((length_list encUnary).comp
      (computableInPolyTime_repList.comp (fst _ _)))))
      (listGetDWithInput (computableInPolyTime_repList.comp (fst _ _)) (snd _ _) 0)
      ((fst _ _).comp (fst _ _))
  have htab : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ =>
      levelTable p.1.1 p.1.2 ((repList p.1.1 p.1.2).getD p.2 p.1.1)) encIn encBits :=
    computableInPolyTime_levelTable.comp ((fst _ _).prod hget)
  exact unary_sub' (computableInPolyTime_minD_maxD.2.comp ((fst _ _).prod htab))
    (computableInPolyTime_minD_maxD.1.comp ((fst _ _).prod htab))

end PCSP

end Computability

end PaperLib
