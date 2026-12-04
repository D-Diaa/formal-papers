module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import PaperLib.Computability.Complexity.PromiseCSP.PathGadget
import PaperLib.Computability.Complexity.PromiseCSP.Quotient
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Polynomial-Time Threshold Path-Homomorphism Solver

This module provides a polynomial-time 4-rule threshold backward-closure solver (`pathSolveStep`,
`pathSolveTable`, `pathAccepts`, `pathHomFun`) deciding whether a leveled digraph piece with vertex
kinds in `{0..6}` admits an endpoint-fixing homomorphism into any balanced height-5 oriented path
`P`, proved sound, complete, and polynomial-time computable under standard Lean axioms.

## Main definitions

- `PaperLib.Computability.PCSP.pathSolveStep`, `pathSolveTable`, `pathAccepts`, `pathHomFun`:
  polynomial-time 4-rule threshold homomorphism solver for `K⁺ → P`.

## Main results

- `PaperLib.Computability.PCSP.pathAccepts_sound`, `pathAccepts_eq_true_iff`: soundness and
  completeness of `pathAccepts` and `pathHomFun`.
- `PaperLib.Computability.PCSP.computableInPolyTime_pathAccepts`: polynomial-time computability of
  `pathAccepts` for any fixed oriented path `P`.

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

/-! ### Polynomial-time 4-rule threshold solver for `K⁺ → P` -/

/-- One backward-closure step of the 4-rule threshold solver for `K⁺ → P`.
`state` is a `List Bool` of length `V * (P.len + 1)` indexed by `u * (P.len + 1) + i`, where
`true` means `h(u) ≤ i`. Entry `kind.getD u 6` is `0` for `U(K)` (level 0), `5` for `V(K)`
(level 5), `1..4` for `u ∈ K` (interior levels), and `6` for inactive vertices. -/
def pathSolveStep (P : OrientedPath) (V : ℕ) (edges : List (ℕ × ℕ)) (kind : List ℕ)
    (state : List Bool) : List Bool :=
  let W := P.len + 1
  (List.range (V * W)).map fun idx =>
    let u := idx / W
    let i := idx % W
    let ku := kind.getD u 6
    if ku == 6 then state.getD idx false
    else
      state.getD idx false &&
        (if decide (i < P.len) then state.getD (u * W + (i + 1)) false else true) &&
        (if ku == 5 then i == P.len else true) &&
        (if !(P.lvl i == ku) then decide (0 < i) && state.getD (u * W + (i - 1)) false
         else true) &&
        edges.all fun e =>
          let ka := kind.getD e.1 6
          let kb := kind.getD e.2 6
          if (ka == 6) || (kb == 6) then true
          else
            (if e.1 == u then
              (if decide (i + 1 < W) then state.getD (e.2 * W + (i + 1)) false else true) &&
              (if decide (i < P.len) && !(P.dir i) then state.getD (e.2 * W + i) false else true)
             else true) &&
            (if e.2 == u then
              (if decide (i + 1 < W) then state.getD (e.1 * W + (i + 1)) false else true) &&
              (if decide (i < P.len) && P.dir i then state.getD (e.1 * W + i) false else true)
             else true)

/-- The fixed-point threshold table for `K⁺ → P` (iterated `V * (P.len + 1)` times). -/
def pathSolveTable (P : OrientedPath) (V : ℕ) (edges : List (ℕ × ℕ)) (kind : List ℕ) : List Bool :=
  (pathSolveStep P V edges kind)^[V * (P.len + 1)] (List.replicate (V * (P.len + 1)) true)

/-- The threshold solver accepts `K⁺ → P` iff `b(u, P.len) = true` for all active vertices `u` and
`b(u, 0) = true` for all `U(K)` vertices (`kind.getD u 6 = 0`). -/
def pathAccepts (P : OrientedPath) (V : ℕ) (edges : List (ℕ × ℕ)) (kind : List ℕ) : Bool :=
  let W := P.len + 1
  let tab := pathSolveTable P V edges kind
  (List.range V).all fun u =>
    let ku := kind.getD u 6
    if ku == 6 then true
    else tab.getD (u * W + P.len) false && (if ku == 0 then tab.getD (u * W) false else true)

/-- Extract the minimal threshold homomorphism `h(u) = min {i ≤ P.len | b(u, i) = true}`. -/
def pathHomFun (P : OrientedPath) (V : ℕ) (edges : List (ℕ × ℕ)) (kind : List ℕ) (u : ℕ) : ℕ :=
  let W := P.len + 1
  let tab := pathSolveTable P V edges kind
  (List.range W).foldl (fun acc i => if tab.getD (u * W + i) false then min acc i else acc) P.len

@[simp] private theorem pathSolveStep_length (P : OrientedPath) (V : ℕ) (edges : List (ℕ × ℕ))
    (kind : List ℕ) (state : List Bool) :
    (pathSolveStep P V edges kind state).length = V * (P.len + 1) := by
  simp [pathSolveStep]

private theorem pathSolveIter_length (P : OrientedPath) (V : ℕ) (edges : List (ℕ × ℕ))
    (kind : List ℕ) (t : ℕ) :
    ((pathSolveStep P V edges kind)^[t] (List.replicate (V * (P.len + 1)) true)).length =
      V * (P.len + 1) := by
  induction t with
  | zero => simp
  | succ t _ => rw [Function.iterate_succ_apply']; exact pathSolveStep_length _ _ _ _ _

private theorem pathSolveStep_getD {P : OrientedPath} {V : ℕ} {edges : List (ℕ × ℕ)}
    {kind : List ℕ} {state : List Bool} {u i : ℕ} (hu : u < V) (hi : i ≤ P.len) :
    (pathSolveStep P V edges kind state).getD (u * (P.len + 1) + i) false =
      (let W := P.len + 1
       let ku := kind.getD u 6
       if ku == 6 then state.getD (u * W + i) false
       else
         state.getD (u * W + i) false &&
           (if decide (i < P.len) then state.getD (u * W + (i + 1)) false else true) &&
           (if ku == 5 then i == P.len else true) &&
           (if !(P.lvl i == ku) then decide (0 < i) && state.getD (u * W + (i - 1)) false
            else true) &&
           edges.all fun e =>
             let ka := kind.getD e.1 6
             let kb := kind.getD e.2 6
             if (ka == 6) || (kb == 6) then true
             else
               (if e.1 == u then
                 (if decide (i + 1 < W) then state.getD (e.2 * W + (i + 1)) false else true) &&
                 (if decide (i < P.len) && !(P.dir i) then state.getD (e.2 * W + i) false
                  else true)
                else true) &&
               (if e.2 == u then
                 (if decide (i + 1 < W) then state.getD (e.1 * W + (i + 1)) false else true) &&
                 (if decide (i < P.len) && P.dir i then state.getD (e.1 * W + i) false else true)
                else true)) := by
  let W := P.len + 1
  have hW : 0 < W := by omega
  have hiW : i < W := by omega
  have hidx : u * W + i < V * W := by
    calc u * W + i < u * W + W := by omega
      _ = (u + 1) * W := by ring
      _ ≤ V * W := Nat.mul_le_mul_right W hu
  have hdiv : (u * W + i) / W = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hiW, Nat.zero_add]
  have hmod : (u * W + i) % W = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hiW]
  unfold pathSolveStep
  rw [List.getD_eq_getElem _ _ (by simp [W, hidx]), List.getElem_map, List.getElem_range]
  simp only [W, hdiv, hmod]

private theorem pathSolveStep_le (P : OrientedPath) (V : ℕ) (edges : List (ℕ × ℕ))
    (kind : List ℕ) (state : List Bool) (idx : ℕ) (hidx : idx < V * (P.len + 1)) :
    (pathSolveStep P V edges kind state).getD idx false = true →
      state.getD idx false = true := by
  let W := P.len + 1
  have hW : 0 < W := by omega
  have hu : idx / W < V := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hi : idx % W ≤ P.len := by have := Nat.mod_lt idx hW; omega
  have hEq : (idx / W) * W + idx % W = idx := by
    have := Nat.div_add_mod idx W; rw [Nat.mul_comm]; exact this
  rw [← hEq, pathSolveStep_getD hu hi]
  dsimp only [W]
  by_cases hku : kind.getD (idx / (P.len + 1)) 6 = 6
  · simp only [beq_iff_eq, hku, ↓reduceIte]; exact id
  · simp only [beq_iff_eq, hku, ↓reduceIte]
    intro h; simp only [Bool.and_eq_true] at h; exact h.1.1.1.1

private theorem countP_id_le_of_imp : ∀ {s₁ s₂ : List Bool}, s₂.length = s₁.length →
    (∀ idx < s₁.length, s₂.getD idx false = true → s₁.getD idx false = true) →
    s₂.countP id ≤ s₁.countP id ∧ (s₂.countP id = s₁.countP id → s₂ = s₁) := by
  intro s₁
  induction s₁ with
  | nil =>
    intro s₂ hlen _; cases s₂ with
    | nil => exact ⟨le_rfl, fun _ => rfl⟩
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro s₂ hlen himp
    cases s₂ with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : bs.length = as.length := by simpa using hlen
      have h0 : b = true → a = true := by simpa using himp 0 (by simp)
      have htail : ∀ idx < as.length, bs.getD idx false = true → as.getD idx false = true :=
        fun idx hidx => by simpa using himp (idx + 1) (by simp; omega)
      rcases ih hlen' htail with ⟨hle, heq⟩
      cases a <;> cases b
      · refine ⟨by simpa using hle, fun h => by congr; exact heq (by simpa using h)⟩
      · exact False.elim (by simpa using h0 rfl)
      · refine ⟨by simp; omega, fun h => by simp at h; omega⟩
      · refine ⟨by simp; omega, fun h => by congr; exact heq (by simpa using h)⟩

private theorem pathSolveTable_fixed (P : OrientedPath) (V : ℕ) (edges : List (ℕ × ℕ))
    (kind : List ℕ) :
    pathSolveStep P V edges kind (pathSolveTable P V edges kind) =
      pathSolveTable P V edges kind := by
  let step := pathSolveStep P V edges kind
  let N := V * (P.len + 1)
  let s : ℕ → List Bool := fun t => step^[t] (List.replicate N true)
  by_contra hne
  have hne_all : ∀ t ≤ N, s (t + 1) ≠ s t := by
    intro t ht heq
    have hconst : ∀ k, s (t + k) = s t := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        have hstep0 : s (t + 1) = step (s t) := by
          dsimp only [s]; rw [Function.iterate_succ_apply']
        have hstep_eq : s (t + (k + 1)) = step (s (t + k)) := by
          dsimp only [s]
          rw [show t + (k + 1) = (t + k) + 1 by omega, Function.iterate_succ_apply']
        rw [hstep_eq, ih, ← hstep0]; exact heq
    have h1 := hconst (N - t)
    have h2 := hconst (N + 1 - t)
    have ht1 : t + (N - t) = N := by omega
    have ht2 : t + (N + 1 - t) = N + 1 := by omega
    rw [ht1] at h1; rw [ht2] at h2
    have hstep_N : s (N + 1) = step (s N) := by
      dsimp only [s]; rw [Function.iterate_succ_apply']
    exact hne (hstep_N.symm.trans (h2.trans h1.symm))
  have hdec : ∀ t ≤ N + 1, (s t).countP id + t ≤ N := by
    intro t; induction t with
    | zero =>
      intro _
      have h0 : (List.replicate N true).countP id = N := by
        induction N with
        | zero => simp
        | succ n ih => simp [List.replicate_succ, ih]
      simp [s, h0]
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hlen1 : (s t).length = N := pathSolveIter_length P V edges kind t
      have hlen2 : (s (t + 1)).length = N := pathSolveIter_length P V edges kind (t + 1)
      have hstep_t : s (t + 1) = pathSolveStep P V edges kind (s t) := by
        dsimp only [s]; rw [Function.iterate_succ_apply']
      rcases countP_id_le_of_imp (hlen2.trans hlen1.symm) (fun idx hidx => by
          rw [hstep_t]; exact pathSolveStep_le P V edges kind (s t) idx (by omega)) with ⟨hle, heq⟩
      have hlt : (s (t + 1)).countP id < (s t).countP id :=
        Nat.lt_of_le_of_ne hle (fun h => hne_all t (by omega) (heq h))
      omega
  have := hdec (N + 1) le_rfl; omega

/-- **Soundness of `pathAccepts`**: whenever `pathAccepts P V edges kind = true` for an oriented
path `P`, `pathHomFun P V edges kind` is a valid endpoint-fixing homomorphism on all active
vertices. -/
theorem pathAccepts_sound {P : OrientedPath} {V : ℕ}
    {edges : List (ℕ × ℕ)} {kind : List ℕ}
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V)
    (hstep : ∀ e ∈ edges, kind.getD e.1 6 ≠ 6 → kind.getD e.2 6 ≠ 6 →
      kind.getD e.2 6 = kind.getD e.1 6 + 1)
    (hacc : pathAccepts P V edges kind = true) :
    let h := pathHomFun P V edges kind
    (∀ u < V, kind.getD u 6 ≠ 6 → h u ≤ P.len ∧ P.lvl (h u) = kind.getD u 6) ∧
    (∀ u < V, kind.getD u 6 = 0 → h u = 0) ∧
    (∀ u < V, kind.getD u 6 = 5 → h u = P.len) ∧
    (∀ e ∈ edges, kind.getD e.1 6 ≠ 6 → kind.getD e.2 6 ≠ 6 → P.Edge (h e.1) (h e.2)) := by
  let W := P.len + 1
  let tab := pathSolveTable P V edges kind
  let h := pathHomFun P V edges kind
  have hfix : ∀ u < V, ∀ i ≤ P.len,
      (pathSolveStep P V edges kind tab).getD (u * W + i) false = tab.getD (u * W + i) false :=
    fun u _ i _ => by rw [pathSolveTable_fixed]
  have hacc_u : ∀ u < V, kind.getD u 6 ≠ 6 →
      tab.getD (u * W + P.len) false = true ∧
      (kind.getD u 6 = 0 → tab.getD (u * W) false = true) := by
    intro u hu hku
    unfold pathAccepts at hacc
    have h1 := List.all_eq_true.mp hacc u (List.mem_range.mpr hu)
    simp only [beq_iff_eq, hku, ↓reduceIte, Bool.and_eq_true] at h1
    refine ⟨h1.1, fun hk0 => ?_⟩
    have h2 := h1.2; simp only [hk0, ↓reduceIte] at h2; exact h2
  have hhu_spec : ∀ u < V, kind.getD u 6 ≠ 6 →
      h u ≤ P.len ∧ tab.getD (u * W + h u) false = true ∧
      ∀ i ≤ P.len, tab.getD (u * W + i) false = true → h u ≤ i := by
    intro u hu hku
    rcases foldl_min_spec (List.range W) id (fun i => tab.getD (u * W + i) false) P.len with
      ⟨hle, hmin, hch⟩
    dsimp only [id_eq] at hle hmin hch
    refine ⟨hle, ?_, fun i hi hti => hmin i (List.mem_range.mpr (by omega)) hti⟩
    rcases hch with hEq | ⟨i, _, hti, hEq⟩
    · dsimp [h, pathHomFun]; rw [hEq]; exact (hacc_u u hu hku).1
    · dsimp [h, pathHomFun]; rwa [hEq]
  have hmono : ∀ u < V, kind.getD u 6 ≠ 6 → ∀ i j, i ≤ j → j ≤ P.len →
      tab.getD (u * W + i) false = true → tab.getD (u * W + j) false = true := by
    intro u hu hku i j hij hj hti
    suffices haux : ∀ d, i + d ≤ P.len → tab.getD (u * W + (i + d)) false = true by
      have := haux (j - i) (by omega)
      simpa [show i + (j - i) = j by omega] using this
    intro d; induction d with
    | zero => intro _; simpa using hti
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have h1 : (pathSolveStep P V edges kind tab).getD (u * W + (i + d)) false = true :=
        (hfix u hu (i + d) (by omega)).trans hprev
      rw [pathSolveStep_getD hu (by omega)] at h1
      dsimp only [W] at h1
      simp only [beq_iff_eq, hku, ↓reduceIte, Bool.and_eq_true] at h1
      have hlt : decide (i + d < P.len) = true := decide_eq_true (by omega)
      have hnext := h1.1.1.1.2
      simp only [hlt, ↓reduceIte] at hnext
      simpa [Nat.add_assoc] using hnext
  have htab_iff : ∀ u < V, kind.getD u 6 ≠ 6 → ∀ i ≤ P.len,
      tab.getD (u * W + i) false = true ↔ h u ≤ i := fun u hu hku i hi =>
    ⟨(hhu_spec u hu hku).2.2 i hi, fun hle => hmono u hu hku (h u) i hle hi (hhu_spec u hu hku).2.1⟩
  have hrules : ∀ u < V, kind.getD u 6 ≠ 6 → ∀ i ≤ P.len, tab.getD (u * W + i) false = true →
      (kind.getD u 6 = 5 → i = P.len) ∧
      (P.lvl i ≠ kind.getD u 6 → 0 < i ∧ tab.getD (u * W + (i - 1)) false = true) ∧
      (∀ e ∈ edges, kind.getD e.1 6 ≠ 6 → kind.getD e.2 6 ≠ 6 →
        (e.1 = u → (i + 1 < W → tab.getD (e.2 * W + (i + 1)) false = true) ∧
          (i < P.len → P.dir i = false → tab.getD (e.2 * W + i) false = true)) ∧
        (e.2 = u → (i + 1 < W → tab.getD (e.1 * W + (i + 1)) false = true) ∧
          (i < P.len → P.dir i = true → tab.getD (e.1 * W + i) false = true))) := by
    intro u hu hku i hi hti
    have hf := hfix u hu i hi
    rw [pathSolveStep_getD hu hi, hti] at hf
    dsimp only [W] at hf
    simp only [beq_iff_eq, hku, ↓reduceIte, Bool.and_eq_true] at hf
    refine ⟨fun hk5 => ?_, fun hnl => ?_, fun e he hka hkb => ?_⟩
    · have h1 := hf.1.1.2; simp only [hk5, ↓reduceIte, beq_iff_eq] at h1; exact h1
    · have h1 := hf.1.2
      have hb : (P.lvl i == kind.getD u 6) = false := beq_eq_false_iff_ne.mpr hnl
      simp only [hb, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
      exact h1
    · have h1 := List.all_eq_true.mp hf.2 e he
      simp only [Bool.or_eq_true, beq_iff_eq, hka, hkb, or_self, ↓reduceIte, Bool.and_eq_true] at h1
      constructor
      · intro he1; have h2 := h1.1; simp only [he1, ↓reduceIte, Bool.and_eq_true] at h2
        refine ⟨fun hlt => ?_, fun hlt hdir => ?_⟩
        · have h3 := h2.1
          have hd : decide (i + 1 < P.len + 1) = true := decide_eq_true hlt
          rw [hd] at h3; exact h3
        · have h3 := h2.2
          simp only [hlt, hdir, Bool.not_false, and_self, decide_true, ↓reduceIte] at h3
          exact h3
      · intro he2; have h2 := h1.2; simp only [he2, ↓reduceIte, Bool.and_eq_true] at h2
        refine ⟨fun hlt => ?_, fun hlt hdir => ?_⟩
        · have h3 := h2.1
          have hd : decide (i + 1 < P.len + 1) = true := decide_eq_true hlt
          rw [hd] at h3; exact h3
        · have h3 := h2.2
          simp only [hlt, hdir, and_self, decide_true, ↓reduceIte] at h3
          exact h3
  have hlvl_ok : ∀ u < V, kind.getD u 6 ≠ 6 → P.lvl (h u) = kind.getD u 6 := by
    intro u hu hku
    by_contra hne
    rcases (hrules u hu hku (h u) (hhu_spec u hu hku).1 (hhu_spec u hu hku).2.1).2.1 hne with
      ⟨hpos, hprev⟩
    have hle := (hhu_spec u hu hku).2.2 (h u - 1) (by have := (hhu_spec u hu hku).1; omega) hprev
    omega
  refine ⟨fun u hu hku => ⟨(hhu_spec u hu hku).1, hlvl_ok u hu hku⟩, ?_, ?_, ?_⟩
  · intro u hu hk0
    have ht0 := (hacc_u u hu (by omega)).2 hk0
    have hle := (hhu_spec u hu (by omega)).2.2 0 (Nat.zero_le _) (by simpa using ht0)
    exact Nat.eq_zero_of_le_zero hle
  · intro u hu hk5
    exact (hrules u hu (by omega) (h u) (hhu_spec u hu (by omega)).1
      (hhu_spec u hu (by omega)).2.1).1 hk5
  · intro e he hka hkb
    have ha := (hedges e he).1; have hb := (hedges e he).2
    have hha := (hhu_spec e.1 ha hka).1; have hhb := (hhu_spec e.2 hb hkb).1
    have hra := (hrules e.1 ha hka (h e.1) hha (hhu_spec e.1 ha hka).2.1).2.2 e he hka hkb
    have hrb := (hrules e.2 hb hkb (h e.2) hhb (hhu_spec e.2 hb hkb).2.1).2.2 e he hka hkb
    have hba : h e.2 ≤ h e.1 + 1 := by
      by_cases hlt : h e.1 < P.len
      · exact (htab_iff e.2 hb hkb (h e.1 + 1) (by omega)).mp ((hra.1 rfl).1 (by omega))
      · omega
    have hab : h e.1 ≤ h e.2 + 1 := by
      by_cases hlt : h e.2 < P.len
      · exact (htab_iff e.1 ha hka (h e.2 + 1) (by omega)).mp ((hrb.2 rfl).1 (by omega))
      · omega
    have hne : h e.1 ≠ h e.2 := by
      intro hEq
      have h1 := hlvl_ok e.1 ha hka
      have h2 := hlvl_ok e.2 hb hkb
      have h3 := hstep e he hka hkb
      rw [hEq] at h1; omega
    have hcases : h e.2 = h e.1 + 1 ∨ h e.1 = h e.2 + 1 := by omega
    rcases hcases with hup | hdn
    · refine Or.inl ⟨by change h e.1 < P.len; omega, hup, ?_⟩
      cases hdir : P.dir (h e.1)
      · exfalso
        have ht := (hra.1 rfl).2 (by omega) hdir
        have hle := (htab_iff e.2 hb hkb (h e.1) hha).mp ht
        omega
      · rfl
    · refine Or.inr ⟨by change h e.2 < P.len; omega, hdn, ?_⟩
      cases hdir : P.dir (h e.2)
      · rfl
      · exfalso
        have ht := (hrb.2 rfl).2 (by omega) hdir
        have hle := (htab_iff e.1 ha hka (h e.2) hhb).mp ht
        omega

/-- **Soundness and completeness of `pathAccepts`**. -/
theorem pathAccepts_eq_true_iff {P : OrientedPath} {V : ℕ}
    {edges : List (ℕ × ℕ)} {kind : List ℕ}
    (hedges : ∀ e ∈ edges, e.1 < V ∧ e.2 < V)
    (hstep : ∀ e ∈ edges, kind.getD e.1 6 ≠ 6 → kind.getD e.2 6 ≠ 6 →
      kind.getD e.2 6 = kind.getD e.1 6 + 1) :
    pathAccepts P V edges kind = true ↔
      ∃ h : ℕ → ℕ,
        (∀ u < V, kind.getD u 6 ≠ 6 → h u ≤ P.len ∧ P.lvl (h u) = kind.getD u 6) ∧
        (∀ u < V, kind.getD u 6 = 0 → h u = 0) ∧
        (∀ u < V, kind.getD u 6 = 5 → h u = P.len) ∧
        (∀ e ∈ edges, kind.getD e.1 6 ≠ 6 → kind.getD e.2 6 ≠ 6 → P.Edge (h e.1) (h e.2)) := by
  constructor
  · intro hacc; exact ⟨pathHomFun P V edges kind, pathAccepts_sound hedges hstep hacc⟩
  · rintro ⟨h, hdom, hk0, hk5, hedge⟩
    let W := P.len + 1
    have hinv : ∀ t u i, u < V → kind.getD u 6 ≠ 6 → i ≤ P.len → h u ≤ i →
        ((pathSolveStep P V edges kind)^[t] (List.replicate (V * W) true)).getD
          (u * W + i) false = true := by
      intro t; induction t with
      | zero =>
        intro u i hu _ hi _
        simp only [Function.iterate_zero, id_eq]
        have hidx : u * W + i < V * W := by
          calc u * W + i < u * W + W := by omega
            _ = (u + 1) * W := by ring
            _ ≤ V * W := Nat.mul_le_mul_right W hu
        rw [List.getD_eq_getElem _ _ (by simp [hidx]), List.getElem_replicate]
      | succ t ih =>
        intro u i hu hku hi hle
        rw [Function.iterate_succ_apply', pathSolveStep_getD hu hi]
        dsimp only [W]
        simp only [beq_iff_eq, hku, ↓reduceIte, Bool.and_eq_true]
        refine ⟨⟨⟨⟨ih u i hu hku hi hle, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · split_ifs with hlt
          · rw [decide_eq_true_eq] at hlt
            exact ih u (i + 1) hu hku (by omega) (by omega)
          · rfl
        · split_ifs with h5
          · rw [beq_iff_eq]; have := hk5 u hu h5; omega
          · rfl
        · split_ifs with hnl
          · rw [Bool.not_eq_true', beq_eq_false_iff_ne] at hnl
            have hne : h u ≠ i := fun hEq => hnl (hEq ▸ (hdom u hu hku).2)
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, ih u (i - 1) hu hku (by omega) (by omega)⟩
          · rfl
        · rw [List.all_eq_true]; intro e he
          have ha := (hedges e he).1; have hb := (hedges e he).2
          by_cases hka : kind.getD e.1 6 = 6
          · simp only [hka, beq_self_eq_true, Bool.true_or, ↓reduceIte]
          · by_cases hkb : kind.getD e.2 6 = 6
            · simp only [hkb, beq_self_eq_true, Bool.or_true, ↓reduceIte]
            · simp only [Bool.or_eq_true, beq_iff_eq, hka, hkb, or_self, ↓reduceIte,
                Bool.and_eq_true]
              have hpe := hedge e he hka hkb
              constructor
              · by_cases he1 : e.1 = u
                · simp only [he1, ↓reduceIte, Bool.and_eq_true]
                  constructor
                  · split_ifs with hlt
                    · rw [decide_eq_true_eq] at hlt
                      have hle' : h e.2 ≤ i + 1 := by
                        rw [he1] at hpe
                        rcases hpe with ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ <;> omega
                      exact ih e.2 (i + 1) hb hkb (by omega) hle'
                    · rfl
                  · split_ifs with hcond
                    · simp only [decide_eq_true_eq, Bool.not_eq_true'] at hcond
                      have hle' : h e.2 ≤ i := by
                        rw [he1] at hpe
                        rcases hpe with ⟨_, hEq, hd⟩ | ⟨_, hEq, _⟩
                        · by_cases heq : h u = i
                          · rw [heq, hcond.2] at hd; simp at hd
                          · omega
                        · omega
                      exact ih e.2 i hb hkb hi hle'
                    · rfl
                · simp only [he1, ↓reduceIte]
              · by_cases he2 : e.2 = u
                · simp only [he2, ↓reduceIte, Bool.and_eq_true]
                  constructor
                  · split_ifs with hlt
                    · rw [decide_eq_true_eq] at hlt
                      have hle' : h e.1 ≤ i + 1 := by
                        rw [he2] at hpe
                        rcases hpe with ⟨_, hEq, _⟩ | ⟨_, hEq, _⟩ <;> omega
                      exact ih e.1 (i + 1) ha hka (by omega) hle'
                    · rfl
                  · split_ifs with hcond
                    · simp only [decide_eq_true_eq] at hcond
                      have hle' : h e.1 ≤ i := by
                        rw [he2] at hpe
                        rcases hpe with ⟨_, hEq, _⟩ | ⟨_, hEq, hd⟩
                        · omega
                        · by_cases heq : h u = i
                          · rw [heq, hcond.2] at hd; simp at hd
                          · omega
                      exact ih e.1 i ha hka hi hle'
                    · rfl
                · simp only [he2, ↓reduceIte]
    unfold pathAccepts
    rw [List.all_eq_true]; intro u hu
    have hu' := List.mem_range.mp hu
    by_cases hku : kind.getD u 6 = 6
    · dsimp only; simp only [hku, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_iff_eq, hku, ↓reduceIte, Bool.and_eq_true]
      refine ⟨hinv (V * W) u P.len hu' hku le_rfl (hdom u hu' hku).1, ?_⟩
      by_cases h0 : kind.getD u 6 = 0
      · simp only [h0, ↓reduceIte]
        have := hk0 u hu' h0
        unfold pathSolveTable
        simpa [W] using hinv (V * W) u 0 hu' hku (Nat.zero_le _) (by omega)
      · simp only [h0, ↓reduceIte]

/-- Polynomial-time computability of `pathAccepts` for any fixed oriented path `P`. -/
theorem computableInPolyTime_pathAccepts (P : OrientedPath) :
    ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => pathAccepts P p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary))
      encBool := by
  let W := P.len + 1
  let encPar := encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool =>
        pathSolveStep P q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair encPar encBits) encBits := by
    unfold pathSolveStep
    have hV : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool => q.1.1.1)
        (encPair encPar encBits) encUnary := (fst _ _).comp ((fst _ _).comp (fst _ _))
    refine (bits_encList_polyTime encBool).2.comp
      (mapWithInput (unary_range' (unary_mul' hV (const W))) ?_)
    let encR := encPair (encPair encPar encBits) encUnary
    have hstate : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ => r.1.2) encR encBits :=
      (snd _ _).comp (fst _ _)
    have hedges : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ => r.1.1.1.2)
        encR (encList (encPair encUnary encUnary)) :=
      (snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hkind : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ => r.1.1.2)
        encR (encList encUnary) := (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hidx : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ => r.2) encR encUnary := snd _ _
    have hu := unary_div' hidx (const W)
    have hi := unary_mod' hidx (const W)
    have hku := computableInPolyTime_getD_nat 6 hkind hu
    have hlvl_eq : (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ => P.lvl (r.2 % W)) =
        fun r => ((List.range W).map P.lvl).getD (r.2 % W) 0 := funext fun r => by
      have hm : r.2 % W < W := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_map, List.getElem_range]
    have hdir_eq : (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ => P.dir (r.2 % W)) =
        fun r => ((List.range W).map P.dir).getD (r.2 % W) false := funext fun r => by
      have hm : r.2 % W < W := Nat.mod_lt _ (by omega)
      rw [List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_map, List.getElem_range]
    have hPlvl : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ => P.lvl (r.2 % W))
        encR encUnary := by
      rw [hlvl_eq]; exact computableInPolyTime_getD_nat 0 (const _) hi
    have hPdir : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ => P.dir (r.2 % W))
        encR encBool := by
      rw [hdir_eq]; exact bitsGetDWithInput (const _) hi false
    have hst0 := bitsGetDWithInput hstate hidx false
    have hst1 := ite' (unary_lt.comp (hi.prod (const P.len)))
      (bitsGetDWithInput hstate
        (unary_add' (unary_mul' hu (const W)) (unary_add' hi (const 1))) false)
      (const true)
    have hst2 := ite' (unary_beq hku (const 5)) (unary_beq hi (const P.len)) (const true)
    have hst3 := ite' (bool_not.comp (unary_beq hPlvl hku))
      (bool_and' (unary_lt.comp ((const 0).prod hi))
        (bitsGetDWithInput hstate
          (unary_add' (unary_mul' hu (const W)) (unary_sub' hi (const 1))) false))
      (const true)
    have hka : ComputableInPolyTime
        (fun q : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ) × (ℕ × ℕ) =>
          q.1.1.1.2.getD q.2.1 6) (encPair encR (encPair encUnary encUnary)) encUnary :=
      computableInPolyTime_getD_nat 6 (hkind.comp (fst encR (encPair encUnary encUnary)))
        ((fst encUnary encUnary).comp (snd encR (encPair encUnary encUnary)))
    have hkb : ComputableInPolyTime
        (fun q : ((((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ) × (ℕ × ℕ) =>
          q.1.1.1.2.getD q.2.2 6) (encPair encR (encPair encUnary encUnary)) encUnary :=
      computableInPolyTime_getD_nat 6 (hkind.comp (fst encR (encPair encUnary encUnary)))
        ((snd encUnary encUnary).comp (snd encR (encPair encUnary encUnary)))
    have hst4 : ComputableInPolyTime
        (fun r : (((ℕ × List (ℕ × ℕ)) × List ℕ) × List Bool) × ℕ =>
          r.1.1.1.2.all fun e =>
            let ka := r.1.1.2.getD e.1 6
            let kb := r.1.1.2.getD e.2 6
            if (ka == 6) || (kb == 6) then true
            else
              (if e.1 == r.2 / W then
                (if decide (r.2 % W + 1 < W) then r.1.2.getD (e.2 * W + (r.2 % W + 1)) false
                 else true) &&
                (if decide (r.2 % W < P.len) && !(P.dir (r.2 % W)) then
                  r.1.2.getD (e.2 * W + r.2 % W) false else true)
               else true) &&
              (if e.2 == r.2 / W then
                (if decide (r.2 % W + 1 < W) then r.1.2.getD (e.1 * W + (r.2 % W + 1)) false
                 else true) &&
                (if decide (r.2 % W < P.len) && P.dir (r.2 % W) then
                  r.1.2.getD (e.1 * W + r.2 % W) false else true)
               else true)) encR encBool :=
      allWithInput hedges (ite' (bool_or' (unary_beq hka (const 6)) (unary_beq hkb (const 6)))
        (const true)
        (bool_and'
          (ite' (unary_beq ((fst _ _).comp (snd _ _)) (hu.comp (fst _ _)))
            (bool_and'
              (ite' (unary_lt.comp ((unary_add' (hi.comp (fst _ _)) (const 1)).prod (const W)))
                (bitsGetDWithInput (hstate.comp (fst _ _))
                  (unary_add' (unary_mul' ((snd _ _).comp (snd _ _)) (const W))
                    (unary_add' (hi.comp (fst _ _)) (const 1))) false)
                (const true))
              (ite' (bool_and' (unary_lt.comp ((hi.comp (fst _ _)).prod (const P.len)))
                  (bool_not.comp (hPdir.comp (fst _ _))))
                (bitsGetDWithInput (hstate.comp (fst _ _))
                  (unary_add' (unary_mul' ((snd _ _).comp (snd _ _)) (const W))
                    (hi.comp (fst _ _))) false)
                (const true)))
            (const true))
          (ite' (unary_beq ((snd _ _).comp (snd _ _)) (hu.comp (fst _ _)))
            (bool_and'
              (ite' (unary_lt.comp ((unary_add' (hi.comp (fst _ _)) (const 1)).prod (const W)))
                (bitsGetDWithInput (hstate.comp (fst _ _))
                  (unary_add' (unary_mul' ((fst _ _).comp (snd _ _)) (const W))
                    (unary_add' (hi.comp (fst _ _)) (const 1))) false)
                (const true))
              (ite' (bool_and' (unary_lt.comp ((hi.comp (fst _ _)).prod (const P.len)))
                  (hPdir.comp (fst _ _)))
                (bitsGetDWithInput (hstate.comp (fst _ _))
                  (unary_add' (unary_mul' ((fst _ _).comp (snd _ _)) (const W))
                    (hi.comp (fst _ _))) false)
                (const true)))
            (const true))))
    exact ite' (unary_beq hku (const 6)) hst0
      (bool_and' (bool_and' (bool_and' (bool_and' hst0 hst1) hst2) hst3) hst4)
  have htable : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => pathSolveTable P p.1.1 p.1.2 p.2) encPar encBits := by
    unfold pathSolveTable
    have hcount : ComputableInPolyTime
        (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => p.1.1 * W) encPar encUnary :=
      unary_mul' ((fst _ _).comp (fst _ _)) (const W)
    have hinit : ComputableInPolyTime
        (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => List.replicate (p.1.1 * W) true) encPar encBits :=
      hcount.of_enc_eq fun _ => rfl
    have hpb : PolyBounded (fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => (encPar p).length)
        (fun p => W * (encPar p).length) := by
      simpa only [Nat.mul_comm] using
        (PolyBounded.self (size := fun p : (ℕ × List (ℕ × ℕ)) × List ℕ => (encPar p).length)).mul
          (.const W)
    refine iterateWith (encPar := encPar) (par := id) (count := fun p => p.1.1 * W)
      (step := fun par st => pathSolveStep P par.1.1 par.1.2 par.2 st)
      id' hcount hinit hstep hpb (fun p t _ => ?_)
    change ((pathSolveStep P p.1.1 p.1.2 p.2)^[t] (List.replicate (p.1.1 * W) true)).length ≤
      W * (encPar p).length
    rw [pathSolveIter_length]
    have hVp : p.1.1 ≤ (encPar p).length := by
      have h1 : p.1.1 ≤ (encPair encUnary (encList (encPair encUnary encUnary)) p.1).length := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
      have h2 : (encPair encUnary (encList (encPair encUnary encUnary)) p.1).length ≤
          (encPar p).length := by
        change _ ≤ (encPair _ _ p).length; simp only [length_encPair]; omega
      omega
    change p.1.1 * W ≤ W * (encPar p).length
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left W hVp
  unfold pathAccepts
  have hku : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
      q.1.2.getD q.2 6) (encPair encPar encUnary) encUnary :=
    computableInPolyTime_getD_nat 6
      ((snd (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary)).comp
        (fst encPar encUnary))
      (snd encPar encUnary)
  have hbody : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × ℕ)) × List ℕ) × ℕ =>
      let ku := q.1.2.getD q.2 6
      if ku == 6 then true
      else (pathSolveTable P q.1.1.1 q.1.1.2 q.1.2).getD (q.2 * W + P.len) false &&
        (if ku == 0 then (pathSolveTable P q.1.1.1 q.1.1.2 q.1.2).getD (q.2 * W) false else true))
      (encPair encPar encUnary) encBool :=
    ite' (unary_beq hku (const 6)) (const true)
      (bool_and'
        (bitsGetDWithInput (htable.comp (fst encPar encUnary))
          (unary_add' (unary_mul' (snd encPar encUnary) (const W)) (const P.len)) false)
        (ite' (unary_beq hku (const 0))
          (bitsGetDWithInput (htable.comp (fst encPar encUnary))
            (unary_mul' (snd encPar encUnary) (const W)) false)
          (const true)))
  exact allWithInput
    (unary_range' ((fst encUnary (encList (encPair encUnary encUnary))).comp
      (fst (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary)))) hbody

end PCSP

end Computability

end PaperLib
