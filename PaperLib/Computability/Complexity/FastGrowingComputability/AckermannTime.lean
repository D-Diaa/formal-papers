/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.FastGrowingComputability.PrimrecEquiv
public import PaperLib.Computability.Complexity.FastGrowingComputability.TimeCombinators
public import PaperLib.Computability.Complexity.BinaryNat

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import Mathlib.Computability.Primrec.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathscr{F}_{<\omega}$-Time Simulation and Ackermann-Time Computability

This module establishes deterministic multi-stack Turing machine (`Turing.FinTM2`) upper and lower
bounds for the fast-growing hierarchy:

1. **$\mathscr{F}_{<\omega}$-time simulation of primitive recursive functions**: every primitive
   recursive (equivalently, unary $\mathscr{F}_{<\omega}$) function $h : \mathbb{N} \to \mathbb{N}$
   is bounded by $F_k(n + d)$ and computable from unary to unary (`Computability.unaryUnit`) in
   time $c \cdot F_k(n + d) + c$ for constants $k, c, d \in \mathbb{N}$ with $k \ge 2$.
2. **Five-stack diagonal evaluator $M_{\mathrm{diag}}$**: $n \mapsto F_\omega(n)$ is computable
   from unary to unary in time $c_0 \cdot F_\omega(n + 1) + c_0$.
3. **Ackermann-time computability of $n \mapsto 1^{F_\omega(h(n))}$**: for every primitive
   recursive / $\mathscr{F}_{<\omega}$ function $h : \mathbb{N} \to \mathbb{N}$,
   $n \mapsto F_\omega(h(n))$ is computable from unary to unary (and Boolean unary) in time
   $c \cdot F_\omega(\max(n, h(n)) + d) + c$ and $c \cdot F_\omega(n + h(n) + d) + c$, tightening
   to $c \cdot F_\omega(h(n) + d) + c$ when $h$ is expansive ($\forall n,\; n \le h(n)$).
4. **Binary-input converter and corollary**: an explicit four-stack binary-to-unary converter in
   time $9 F_3(\ell + 1)$ yields computability of $n \mapsto F_\omega(h(n))$ from binary input
   in time $c \cdot F_\omega(h'(\ell) + d) + c$ for $h'(\ell) = \max(\ell, h(2^\ell))$.
5. **Sharpness counterexample**: for $h(n) = 0$, no machine computes $n \mapsto F_\omega(h(n))$
   from unary to unary in time $c \cdot F_\omega(h(n) + d) + c$.

All results are proved unconditionally under standard Lean axioms.

## Main results

* `PaperLib.Computability.natPrimrec_le_and_computableInTime_fgh`,
  `PaperLib.Computability.primrec_le_and_computableInTime_fgh`,
  `PaperLib.Computability.inExtGrzegorczykLt_omega_le_and_computableInTime_fgh`
* `PaperLib.Computability.computableInTime_fastGrowingHierarchy_omega`
* `PaperLib.Computability.computableInTime_fastGrowingHierarchy_omega_comp_primrec`,
  `PaperLib.Computability.computableInTime_fastGrowingHierarchy_omega_comp_inExtGrzegorczykLt`,
  `PaperLib.Computability.computableInTime_fastGrowingHierarchy_omega_comp_expansive_primrec`,
  `computableInTime_fastGrowingHierarchy_omega_comp_expansive_inExtGrzegorczykLt`
* `PaperLib.Computability.computableInTime_binary_to_unary`,
  `PaperLib.Computability.computableInTime_fastGrowingHierarchy_omega_comp_binary_primrec`,
  `computableInTime_fastGrowingHierarchy_omega_comp_binary_inExtGrzegorczykLt`
* `PaperLib.Computability.not_computableInTime_fastGrowingHierarchy_omega_const_zero`

## References

* S. Schmitz, *Complexity Hierarchies beyond Elementary*, ACM Transactions on Computation Theory
  8(1), Article 3, 2016, `doi:10.1145/2858784`.
* H. E. Rose, *Subrecursion: Functions and Hierarchies*, Oxford Logic Guides, Clarendon Press, 1984.
-/

public section

namespace PaperLib.Computability

open Ordinal Order
open _root_.Computability

/-! ### Shared Hierarchy and Multi-Stack Machine Helpers -/

private lemma natCast_lt_eps (k : ℕ) : (k : Ordinal.{0}) < Ordinal.epsilon 0 :=
  (Ordinal.natCast_lt_omega0 k).trans (Ordinal.omega0_lt_epsilon 0)

private lemma fgh_mono_nat (k : ℕ) : Monotone (fastGrowingHierarchy (k : Ordinal.{0})) :=
  (strictMono_fastGrowingHierarchy (natCast_lt_eps k)).monotone

private lemma fgh_pos (k n : ℕ) : 1 ≤ fastGrowingHierarchy (k : Ordinal.{0}) n :=
  Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le n) (lt_fastGrowingHierarchy (natCast_lt_eps k) n))

private lemma fgh_omega_mono : Monotone (fastGrowingHierarchy ω) :=
  (strictMono_fastGrowingHierarchy (Ordinal.omega0_lt_epsilon 0)).monotone

private lemma fgh_omega_time_mono (c d : ℕ) :
    Monotone (fun n ↦ c * fastGrowingHierarchy ω (n + d) + c) := fun _ _ hn ↦
  Nat.add_le_add_right (Nat.mul_le_mul_left c (fgh_omega_mono (Nat.add_le_add_right hn d))) c

private lemma exists_pow_two_ge (m : ℕ) : ∃ r : ℕ, m ≤ 2 ^ r :=
  ⟨m, Nat.le_of_lt Nat.lt_two_pow_self⟩

private lemma cfg_ext {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : Turing.TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [Turing.TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact iterate_bind_none f n

private lemma exists_iterate_step {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  refine ⟨s + 1, Nat.add_le_add_right hs 1, ?_⟩
  rw [Function.iterate_succ_apply]; change (flip bind f)^[s] (f c) = _; rw [hstep, hev]

private lemma exists_iterate_trans {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

private lemma stepOne {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}
    {p : Λ → Turing.TM2.Stmt Γ Λ σ} {a b : Turing.TM2.Cfg Γ Λ σ}
    (h : Turing.TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (Turing.TM2.step p))^[s] (some a) = some b :=
  exists_iterate_step h ⟨0, le_rfl, rfl⟩

private noncomputable def outputsInTimeOfExists {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → Turing.TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : Turing.TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (Turing.TM2.step m))^[s] (some c₀) = some c₁) :
    Turing.TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : Turing.FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : Turing.initList tm L = c₀ := cfg_ext hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk; · cases hk; exact hc₀.2.2.1.symm
    exact (hc₀.2.2.2 k hk).symm
  have hhalt : Turing.haltList tm L' = c₁ := cfg_ext hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk; · cases hk; exact hc₁.2.2.1.symm
    exact (hc₁.2.2.2 k hk).symm
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (Turing.TM2.step m))^[Classical.choose h] (some (Turing.initList tm L)) =
    some (Turing.haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

/-! ### $\mathscr{F}_{<\omega}$-Time Simulation of Primitive Recursive Functions -/

private lemma computableInTime_fgh_of_polyTime {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ∃ c : ℕ, ComputableInTime ea eb (fun n ↦ c * fastGrowingHierarchy 2 n + c) f := by
  obtain ⟨p, hp⟩ := computableInPolyTime_iff_exists_poly.mp hf
  obtain ⟨C, hC⟩ := poly_eval_le_fastGrowingHierarchy_two p; exact ⟨C, hp.mono hC⟩

private lemma polyTime_pair_unary :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) unaryUnit
      (fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) := by
  have ha := computableInPolyTime_fst unaryUnit unaryUnit
  have hb := computableInPolyTime_snd unaryUnit unaryUnit
  refine (ComputableInPolyTime.ite computableInPolyTime_lt_unary
    (polyTime_add (polyTime_mul hb hb) ha)
    (polyTime_add (polyTime_add (polyTime_mul ha ha) ha) hb)).of_eq fun p ↦ ?_
  by_cases h : p.1 < p.2 <;> simp [Nat.pair, h]

private lemma polyTime_unpair_left_unary :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ (Nat.unpair n).1) := by
  have hrem := polyTime_sub (computableInPolyTime_id unaryUnit)
    (polyTime_mul computableInPolyTime_isqrt_unary computableInPolyTime_isqrt_unary)
  refine (ComputableInPolyTime.ite (polyTime_lt hrem computableInPolyTime_isqrt_unary)
    hrem computableInPolyTime_isqrt_unary).of_eq fun n ↦ ?_
  by_cases h : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n <;> simp [Nat.unpair, h]

private lemma polyTime_unpair_right_unary :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ (Nat.unpair n).2) := by
  have hrem := polyTime_sub (computableInPolyTime_id unaryUnit)
    (polyTime_mul computableInPolyTime_isqrt_unary computableInPolyTime_isqrt_unary)
  refine (ComputableInPolyTime.ite (polyTime_lt hrem computableInPolyTime_isqrt_unary)
    computableInPolyTime_isqrt_unary (polyTime_sub hrem computableInPolyTime_isqrt_unary)).of_eq
    fun n ↦ by by_cases h : n - Nat.sqrt n * Nat.sqrt n < Nat.sqrt n <;> simp [Nat.unpair, h]

private lemma fgh_time_mono (k c d : ℕ) :
    Monotone (fun n ↦ c * fastGrowingHierarchy (k : Ordinal.{0}) (n + d) + c) := fun _ _ hn ↦
  Nat.add_le_add_right (Nat.mul_le_mul_left c (fgh_mono_nat k (Nat.add_le_add_right hn d))) c

private lemma pair_mono_right {x j z : ℕ} (hjz : j ≤ z) : Nat.pair x j ≤ Nat.pair x z := by
  simp only [Nat.pair]; split_ifs
  · exact Nat.add_le_add_right (Nat.mul_le_mul hjz hjz) x
  · omega
  · have hmul : (x + 1) * (x + 1) ≤ z * z := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  · omega

private lemma comp_fgh_time {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    {k₁ c₁ d₁ k₂ c₂ d₂ : ℕ} (hk₁ : 2 ≤ k₁) (_hk₂ : 2 ≤ k₂)
    (hf : ComputableInTime ea eb (fun n ↦ c₁ * fastGrowingHierarchy k₁ (n + d₁) + c₁) f)
    (hg : ComputableInTime eb ec (fun n ↦ c₂ * fastGrowingHierarchy k₂ (n + d₂) + c₂) g) :
    ∃ k c d : ℕ, 2 ≤ k ∧
      ComputableInTime ea ec (fun n ↦ c * fastGrowingHierarchy k (n + d) + c) (g ∘ f) := by
  obtain ⟨M₁, hM₁⟩ := computableInTime_iff_exists_time_eq.mp hf
  let K := max k₁ k₂; have hK1 : 1 ≤ K := by omega
  let D := max d₁ d₂; let p₁ := M₁.tm.stepPushBound
  let B : ℕ → ℕ := fun n ↦ n + (c₁ * fastGrowingHierarchy k₁ (n + d₁) + c₁) * p₁
  have hB : ∀ a, (eb (f a)).length ≤ B (ea a).length := fun a ↦ by
    have hlen := tm2ComputableInTime_length_output_le M₁ a; rwa [hM₁] at hlen
  have hcomp := computableInTime_comp_with_bound hf hg (fgh_time_mono k₂ c₂ d₂) hB
  obtain ⟨r, hr⟩ := exists_pow_two_ge ((1 + c₁ * p₁) + (c₁ * p₁ + D) + 1)
  let c' := c₁ + 2 * (1 + c₁ * p₁) + 2 * (c₁ * p₁) + 2 + c₂ + c₂
  refine ⟨K + 1, c', D + r + 2, by omega, hcomp.mono fun n ↦ ?_⟩
  have hFK1_pos : 1 ≤ fastGrowingHierarchy (K + 1) (n + D + r + 2) :=
    fgh_pos (K + 1) (n + D + r + 2)
  have hF1_le : fastGrowingHierarchy k₁ (n + d₁) ≤ fastGrowingHierarchy K (n + D) :=
    (fastGrowingHierarchy_le_of_le (le_max_left k₁ k₂) (n + d₁)).trans
      (fgh_mono_nat K (Nat.add_le_add_left (le_max_left d₁ d₂) n))
  have hn_le : n ≤ fastGrowingHierarchy K (n + D) := by
    have hlt := lt_fastGrowingHierarchy (natCast_lt_eps K) (n + D); omega
  have hB_le : B n ≤ (1 + c₁ * p₁) * fastGrowingHierarchy K (n + D) + c₁ * p₁ := by
    dsimp only [B]
    have hmul : c₁ * fastGrowingHierarchy k₁ (n + d₁) * p₁ ≤
        c₁ * p₁ * fastGrowingHierarchy K (n + D) := by
      have := Nat.mul_le_mul_left (c₁ * p₁) hF1_le; nlinarith
    rw [Nat.add_mul]; nlinarith
  have hFK_le_next : fastGrowingHierarchy K (n + D) ≤
      fastGrowingHierarchy (K + 1) (n + D + r + 2) :=
    (fastGrowingHierarchy_le_of_le (Nat.le_succ K) (n + D)).trans (fgh_mono_nat (K + 1) (by omega))
  have hF2_le : fastGrowingHierarchy k₂ (B n + d₂) ≤
      fastGrowingHierarchy (K + 1) (n + D + r + 2) := by
    have h1 := fastGrowingHierarchy_le_of_le (le_max_right k₁ k₂) (B n + d₂)
    have h2 : B n + d₂ ≤ (1 + c₁ * p₁) * fastGrowingHierarchy K (n + D) + (c₁ * p₁ + D) := by
      have : d₂ ≤ D := le_max_right d₁ d₂; omega
    have h4 := (linear_mul_fastGrowingHierarchy_absorb hK1 hr (n + D)).2
    exact h1.trans ((fgh_mono_nat K h2).trans
      (by simpa [Nat.cast_add, Nat.cast_one, Nat.add_assoc] using h4))
  have hB_next := hB_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hFK_le_next) _)
  have hF1_next := hF1_le.trans hFK_le_next
  rw [show n + (D + r + 2) = n + D + r + 2 by omega]
  have hmul1 := Nat.mul_le_mul_left c₁ hF1_next
  have hmul2 := Nat.mul_le_mul_left c₂ hF2_le
  have hcp := Nat.le_mul_of_pos_right (c₁ * p₁) hFK1_pos
  dsimp only [c']; nlinarith

private lemma natPrimrec_computableInTime_fgh {h : ℕ → ℕ} (hh : Nat.Primrec h) :
    ∃ k c d : ℕ, 2 ≤ k ∧
      ComputableInTime unaryUnit unaryUnit (fun n ↦ c * fastGrowingHierarchy k (n + d) + c) h := by
  induction hh with
  | zero =>
    obtain ⟨c, hc⟩ := computableInTime_fgh_of_polyTime
      (computableInPolyTime_const unaryUnit unaryUnit (0 : ℕ))
    exact ⟨2, c, 0, le_rfl, by simpa using hc⟩
  | succ =>
    obtain ⟨c, hc⟩ := computableInTime_fgh_of_polyTime computableInPolyTime_succ_unary
    exact ⟨2, c, 0, le_rfl, by simpa using hc⟩
  | left =>
    obtain ⟨c, hc⟩ := computableInTime_fgh_of_polyTime polyTime_unpair_left_unary
    exact ⟨2, c, 0, le_rfl, by simpa using hc⟩
  | right =>
    obtain ⟨c, hc⟩ := computableInTime_fgh_of_polyTime polyTime_unpair_right_unary
    exact ⟨2, c, 0, le_rfl, by simpa using hc⟩
  | @pair f g _ _ ihf ihg =>
    obtain ⟨k₁, c₁, d₁, hk₁, hf⟩ := ihf; obtain ⟨k₂, c₂, d₂, _, hg⟩ := ihg
    obtain ⟨Mf, hMf⟩ := computableInTime_iff_exists_time_eq.mp hf
    obtain ⟨Mg, hMg⟩ := computableInTime_iff_exists_time_eq.mp hg
    let p₁ := Mf.tm.stepPushBound; let p₂ := Mg.tm.stepPushBound
    let B₁ (n : ℕ) := n + (c₁ * fastGrowingHierarchy k₁ (n + d₁) + c₁) * p₁
    let B₂ (n : ℕ) := n + (c₂ * fastGrowingHierarchy k₂ (n + d₂) + c₂) * p₂
    have hB₁ : ∀ a, (unaryUnit (f a)).length ≤ B₁ (unaryUnit a).length := fun a ↦ by
      have h := tm2ComputableInTime_length_output_le Mf a; rwa [hMf] at h
    have hB₂ : ∀ a, (unaryUnit (g a)).length ≤ B₂ (unaryUnit a).length := fun a ↦ by
      have h := tm2ComputableInTime_length_output_le Mg a; rwa [hMg] at h
    have hprod := computableInTime_prodMk_with_bound hf hg hB₁ hB₂
    let K := max k₁ k₂; let D := max d₁ d₂
    let cP := 7 + 7 + c₁ + c₂ + 2 * (c₁ * p₁ + c₁ * p₁) + 2 * (c₂ * p₂ + c₂ * p₂)
    have hprodF : ComputableInTime unaryUnit (encodeProdList unaryUnit unaryUnit)
        (fun n ↦ cP * fastGrowingHierarchy K (n + D) + cP) (fun a ↦ (f a, g a)) := by
      refine hprod.mono fun n ↦ ?_
      let F := fastGrowingHierarchy K (n + D)
      have hFK_pos : 1 ≤ F := fgh_pos K (n + D)
      have hn_le : n ≤ F := by have := lt_fastGrowingHierarchy (natCast_lt_eps K) (n + D); omega
      have hF1 : fastGrowingHierarchy k₁ (n + d₁) ≤ F :=
        (fastGrowingHierarchy_le_of_le (le_max_left _ _) _).trans
          (fgh_mono_nat K (Nat.add_le_add_left (le_max_left _ _) n))
      have hF2 : fastGrowingHierarchy k₂ (n + d₂) ≤ F :=
        (fastGrowingHierarchy_le_of_le (le_max_right _ _) _).trans
          (fgh_mono_nat K (Nat.add_le_add_left (le_max_right _ _) n))
      have h1 : (c₁ * fastGrowingHierarchy k₁ (n + d₁) + c₁) * p₁ ≤ c₁ * p₁ * F + c₁ * p₁ := by
        have h1' : c₁ * fastGrowingHierarchy k₁ (n + d₁) * p₁ ≤ c₁ * p₁ * F :=
          calc c₁ * fastGrowingHierarchy k₁ (n + d₁) * p₁
              = c₁ * p₁ * fastGrowingHierarchy k₁ (n + d₁) := by ring
            _ ≤ c₁ * p₁ * F := Nat.mul_le_mul_left _ hF1
        rw [Nat.add_mul]; exact Nat.add_le_add_right h1' _
      have h2 : (c₂ * fastGrowingHierarchy k₂ (n + d₂) + c₂) * p₂ ≤ c₂ * p₂ * F + c₂ * p₂ := by
        have h2' : c₂ * fastGrowingHierarchy k₂ (n + d₂) * p₂ ≤ c₂ * p₂ * F :=
          calc c₂ * fastGrowingHierarchy k₂ (n + d₂) * p₂
              = c₂ * p₂ * fastGrowingHierarchy k₂ (n + d₂) := by ring
            _ ≤ c₂ * p₂ * F := Nat.mul_le_mul_left _ hF2
        rw [Nat.add_mul]; exact Nat.add_le_add_right h2' _
      have h7 : 7 ≤ 7 * F := Nat.le_mul_of_pos_right 7 hFK_pos
      have hcp1 := Nat.le_mul_of_pos_right (c₁ * p₁) hFK_pos
      have hcp2 := Nat.le_mul_of_pos_right (c₂ * p₂) hFK_pos
      dsimp only [B₁, B₂, cP]; nlinarith [hF1, hF2, h1, h2]
    obtain ⟨c_pair, hpair⟩ := computableInTime_fgh_of_polyTime polyTime_pair_unary
    have hpair0 : ComputableInTime (encodeProdList unaryUnit unaryUnit) unaryUnit
        (fun n ↦ c_pair * fastGrowingHierarchy 2 (n + 0) + c_pair) (fun p ↦ Nat.pair p.1 p.2) := by
      simpa using hpair
    exact comp_fgh_time (le_trans hk₁ (le_max_left _ _)) le_rfl hprodF hpair0
  | comp _ _ ihf ihg =>
    obtain ⟨k₁, c₁, d₁, hk₁, hf⟩ := ihf; obtain ⟨k₂, c₂, d₂, hk₂, hg⟩ := ihg
    exact comp_fgh_time hk₂ hk₁ hg hf
  | @prec f g hpf hpg ihf ihg =>
    obtain ⟨k_f, c_f, d_f, hkf, htf⟩ := ihf; obtain ⟨k_g, c_g, d_g, hkg, htg⟩ := ihg
    let hfun : ℕ → ℕ :=
      Nat.unpaired fun z n ↦ Nat.rec (f z) (fun y IH ↦ g (Nat.pair z (Nat.pair y IH))) n
    have hh_grz : InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ hfun (v 0)) :=
      (inExtGrzegorczykLt_omega_unary_iff_natPrimrec hfun).mpr (.prec hpf hpg)
    rw [inExtGrzegorczykLt_iff] at hh_grz
    rcases hh_grz with ⟨β, hβ, hh_β⟩; obtain ⟨kb, rfl⟩ := Ordinal.lt_omega0.mp hβ
    obtain ⟨r₀, c₀, hr₀⟩ := inExtGrzegorczyk_nat_le_iterate hh_β
    let k₀ := max (max kb 1 + 1) 2; let d₀ := r₀ + c₀
    have hh_le : ∀ m : ℕ, hfun m ≤ fastGrowingHierarchy k₀ (m + d₀) := fun m ↦ by
      have h1 := (hr₀ (fun _ : Fin 1 ↦ m)).1.trans (hr₀ (fun _ : Fin 1 ↦ m)).2
      have hsup : Finset.univ.sup (fun _ : Fin 1 ↦ m) = m :=
        le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
          (Finset.le_sup (f := fun _ : Fin 1 ↦ m) (Finset.mem_univ (0 : Fin 1)))
      rw [hsup] at h1
      have h2 := fastGrowingHierarchy_le_of_le (le_max_left (max kb 1 + 1) 2) (m + r₀ + c₀)
      rw [show m + r₀ + c₀ = m + d₀ by dsimp only [d₀]; omega] at h1 h2; exact h1.trans h2
    let bnd : ℕ → ℕ := fun n ↦ (Nat.unpair n).2
    let initFn : ℕ → List Bool := fun n ↦ List.replicate (f (Nat.unpair n).1) true
    let packArg : (ℕ × ℕ) × List Bool → ℕ :=
      fun q ↦ Nat.pair (Nat.unpair q.1.1).1 (Nat.pair q.1.2 q.2.length)
    let stepFn : (ℕ × ℕ) × List Bool → List Bool := fun q ↦ List.replicate (g (packArg q)) true
    have hiter_eq : ∀ (n j : ℕ),
        iterUnary stepFn initFn n j = List.replicate (hfun (Nat.pair (Nat.unpair n).1 j)) true := by
      intro n j; induction j with
      | zero => simp [iterUnary_zero, initFn, hfun, Nat.unpaired, Nat.unpair_pair]
      | succ j ih =>
        simp only [iterUnary_succ, stepFn, packArg, ih, List.length_replicate]
        simp [hfun, Nat.unpaired, Nat.unpair_pair]
    have hiter_final : ∀ n : ℕ,
        iterUnary stepFn initFn n (bnd n) = List.replicate (hfun n) true := fun n ↦ by
      rw [hiter_eq n (bnd n)]; simp [bnd, Nat.pair_unpair]
    let S (n : ℕ) : ℕ := fastGrowingHierarchy k₀ (n + d₀)
    have hS_mono : Monotone S := fun _ _ hn ↦ fgh_mono_nat k₀ (Nat.add_le_add_right hn d₀)
    have hS : ∀ n j, j ≤ bnd n →
        (iterUnary stepFn initFn n j).length ≤ S (unaryUnit n).length := fun n j hj ↦ by
      rw [hiter_eq n j, List.length_replicate, length_unaryUnit]
      have hp : Nat.pair (Nat.unpair n).1 j ≤ n := by
        simpa [bnd, Nat.pair_unpair] using pair_mono_right (x := (Nat.unpair n).1) hj
      exact (hh_le _).trans (fgh_mono_nat k₀ (Nat.add_le_add_right hp d₀))
    obtain ⟨c_b, hbnd_t⟩ := computableInTime_fgh_of_polyTime polyTime_unpair_right_unary
    have hbnd_le : ∀ n, bnd n ≤ id (unaryUnit n).length := fun n ↦ by
      rw [id_eq, length_unaryUnit]; exact Nat.unpair_right_le n
    have htr_bool_fgh : ComputableInTime unaryUnit (id : List Bool → List Bool)
        (fun m ↦ 2 * fastGrowingHierarchy ((2 : ℕ) : Ordinal.{0}) (m + 0) + 2)
        (fun m ↦ List.replicate m true) := by
      refine (computableInTime_constMap true (fun m ↦ by simp [length_unaryUnit])).mono fun m ↦ ?_
      have := lt_fastGrowingHierarchy (natCast_lt_eps 2) (m + 0); omega
    obtain ⟨c_ul, hul⟩ := computableInTime_fgh_of_polyTime polyTime_unpair_left_unary
    have hul0 : ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c_ul * fastGrowingHierarchy ((2 : ℕ) : Ordinal.{0}) (n + 0) + c_ul)
        (fun n ↦ (Nat.unpair n).1) := by simpa using hul
    obtain ⟨k_i1, c_i1, d_i1, hki1, hi1⟩ := comp_fgh_time le_rfl hkf hul0 htf
    obtain ⟨k_i, c_i, d_i, _, hinit_t⟩ := comp_fgh_time hki1 le_rfl hi1 htr_bool_fgh
    have hpack_poly : ComputableInPolyTime
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        unaryUnit packArg := by
      let ea_pair := encodeProdList unaryUnit unaryUnit
      let ea_all := encodeProdList ea_pair (id : List Bool → List Bool)
      have h1 := computableInPolyTime_fst ea_pair (id : List Bool → List Bool)
      have h2 := computableInPolyTime_snd ea_pair (id : List Bool → List Bool)
      have hn := (h1.comp (computableInPolyTime_fst unaryUnit unaryUnit)).comp
        polyTime_unpair_left_unary
      have hy := h1.comp (computableInPolyTime_snd unaryUnit unaryUnit)
      have hlen := h2.comp (computableInPolyTime_length (id : List Bool → List Bool))
      exact (hn.prodMk ((hy.prodMk hlen).comp polyTime_pair_unary)).comp polyTime_pair_unary
    obtain ⟨c_pk, hpk⟩ := computableInTime_fgh_of_polyTime hpack_poly
    have hpk0 : ComputableInTime
        (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
        unaryUnit (fun n ↦ c_pk * fastGrowingHierarchy ((2 : ℕ) : Ordinal.{0}) (n + 0) + c_pk)
        packArg := by simpa using hpk
    obtain ⟨k_s1, c_s1, d_s1, hks1, hs1⟩ := comp_fgh_time le_rfl hkg hpk0 htg
    obtain ⟨k_s, c_s, d_s, _, hstep_t⟩ := comp_fgh_time hks1 le_rfl hs1 htr_bool_fgh
    have hiter_t := computableInTime_iterate_unary (B := id) hbnd_t hbnd_le hinit_t hstep_t
      (fgh_time_mono k_s c_s d_s) hS_mono hS
    let K₁ := max (max k_i k_s) (max k₀ 2); have hK₁1 : 1 ≤ K₁ := by omega
    have hki_K₁ : k_i ≤ K₁ := le_trans (le_max_left _ _) (le_max_left _ _)
    have hks_K₁ : k_s ≤ K₁ := le_trans (le_max_right _ _) (le_max_left _ _)
    have hk₀_K₁ : k₀ ≤ K₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    let D' := max (max d_i d_s) d₀
    have hdi_D' : d_i ≤ D' := le_trans (le_max_left _ _) (le_max_left _ _)
    have hds_D' : d_s ≤ D' := le_trans (le_max_right _ _) (le_max_left _ _)
    have hd₀_D' : d₀ ≤ D' := le_max_right _ _
    obtain ⟨r₁, hr₁⟩ := exists_pow_two_ge (3 + D' + 1)
    obtain ⟨r₂, hr₂⟩ := exists_pow_two_ge (4 + D' + 1)
    let D'' := D' + r₁ + r₂ + 3
    let A₀ := c_b + c_i + 28 + 1 + 2 + 2 + 8 + c_s + c_s + 22
    let c₂ := 2 * A₀ + 2 * A₀ + 2
    have hiter_fgh : ComputableInTime unaryUnit (id : List Bool → List Bool)
        (fun n ↦ c₂ * fastGrowingHierarchy ((K₁ + 2 : ℕ) : Ordinal.{0}) (n + (D'' + 1)) + c₂)
        (fun n ↦ List.replicate (hfun n) true) := by
      have heq : (fun x ↦ iterUnary ((fun m ↦ List.replicate m true) ∘ g ∘ packArg)
            ((fun m ↦ List.replicate m true) ∘ f ∘ fun n ↦ (Nat.unpair n).1)
            x (Nat.unpair x).2) = (fun n ↦ List.replicate (hfun n) true) := funext hiter_final
      rw [heq] at hiter_t; refine hiter_t.mono fun n ↦ ?_
      let M_n := n + n + S n
      have hn_le_FK₁ : n ≤ fastGrowingHierarchy K₁ (n + D') := by
        have := lt_fastGrowingHierarchy (natCast_lt_eps K₁) (n + D'); omega
      have hS_le_FK₁ : S n ≤ fastGrowingHierarchy K₁ (n + D') :=
        (fastGrowingHierarchy_le_of_le hk₀_K₁ (n + d₀)).trans
          (fgh_mono_nat K₁ (Nat.add_le_add_left hd₀_D' n))
      have hM_le : M_n ≤ 3 * fastGrowingHierarchy K₁ (n + D') := by dsimp only [M_n]; omega
      have hSM_le_iter : S M_n ≤ (fastGrowingHierarchy K₁)^[r₁ + 2] (n + D') := by
        have h1 := (fastGrowingHierarchy_le_of_le hk₀_K₁ (M_n + d₀)).trans
          (fgh_mono_nat K₁ (Nat.add_le_add_left hd₀_D' M_n))
        have h3 := (linear_mul_fastGrowingHierarchy_absorb hK₁1 hr₁ (n + D')).1
        have h4 : fastGrowingHierarchy K₁ (3 * fastGrowingHierarchy K₁ (n + D') + D') ≤
            (fastGrowingHierarchy K₁)^[r₁ + 2] (n + D') := by
          rw [Function.iterate_succ_apply']; exact fgh_mono_nat K₁ h3
        exact h1.trans ((fgh_mono_nat K₁ (by omega)).trans h4)
      have hFK₁_le_iter : fastGrowingHierarchy K₁ (n + D') ≤
          (fastGrowingHierarchy K₁)^[r₁ + 2] (n + D') := by
        have h1 := add_le_fastGrowingHierarchy_iterate K₁ (r₁ + 1)
          (fastGrowingHierarchy K₁ (n + D'))
        rw [← Function.iterate_succ_apply] at h1
        change _ ≤ (fastGrowingHierarchy K₁)^[r₁ + 2] (n + D') at h1; omega
      have harg_le_iter : M_n + S M_n + d_s ≤ (fastGrowingHierarchy K₁)^[r₁ + r₂ + 2] (n + D') := by
        have hpos_it : 1 ≤ (fastGrowingHierarchy K₁)^[r₁ + 2] (n + D') := by
          have := fgh_pos K₁ (n + D'); omega
        have hpow := two_pow_mul_le_fastGrowingHierarchy_iterate hK₁1 r₂
          ((fastGrowingHierarchy K₁)^[r₁ + 2] (n + D'))
        rw [← Function.iterate_add_apply, Nat.add_comm r₂ (r₁ + 2),
          show r₁ + 2 + r₂ = r₁ + r₂ + 2 by omega] at hpow
        have h4D := Nat.mul_le_mul_right ((fastGrowingHierarchy K₁)^[r₁ + 2] (n + D'))
          (show 4 + D' ≤ 2 ^ r₂ by omega)
        have hD := Nat.le_mul_of_pos_right D' hpos_it
        rw [Nat.add_mul] at h4D; exact le_trans (by omega) (le_trans (Nat.le_add_right _ _) hpow)
      have hstep_le_next : fastGrowingHierarchy k_s (M_n + S M_n + d_s) ≤
          fastGrowingHierarchy ((K₁ + 1 : ℕ) : Ordinal.{0}) (n + D'') := by
        have h1 := fastGrowingHierarchy_le_of_le hks_K₁ (M_n + S M_n + d_s)
        have h2 : fastGrowingHierarchy K₁ (M_n + S M_n + d_s) ≤
            (fastGrowingHierarchy K₁)^[r₁ + r₂ + 3] (n + D') := by
          rw [Function.iterate_succ_apply']; exact fgh_mono_nat K₁ harg_le_iter
        have h3 := fastGrowingHierarchy_iterate_add_le K₁ (r₁ + r₂ + 3) (n + D') 0
        rw [Nat.add_zero, show n + D' + (r₁ + r₂ + 3) = n + D'' by dsimp only [D'']; omega] at h3
        exact h1.trans (h2.trans h3)
      let F := fastGrowingHierarchy ((K₁ + 1 : ℕ) : Ordinal.{0}) (n + D'')
      let G := fastGrowingHierarchy ((K₁ + 2 : ℕ) : Ordinal.{0}) (n + (D'' + 1))
      have hFnext_pos : 1 ≤ F := fgh_pos (K₁ + 1) (n + D'')
      have hFK₁_le_next : fastGrowingHierarchy K₁ (n + D') ≤ F :=
        (fastGrowingHierarchy_le_of_le (Nat.le_succ K₁) (n + D')).trans
          (fgh_mono_nat (K₁ + 1) (by dsimp only [D'']; omega))
      have hM_le_next : M_n ≤ F := by
        have h2 := (linear_mul_fastGrowingHierarchy_absorb hK₁1 hr₁ (n + D')).1
        have h3 : (fastGrowingHierarchy K₁)^[r₁ + 1] (n + D') ≤
            fastGrowingHierarchy ((K₁ + 1 : ℕ) : Ordinal.{0}) (n + D' + (r₁ + 1)) := by
          simpa [Nat.add_zero] using fastGrowingHierarchy_iterate_add_le K₁ (r₁ + 1) (n + D') 0
        have h4 := fgh_mono_nat (K₁ + 1)
          (show n + D' + (r₁ + 1) ≤ n + D'' by dsimp only [D'']; omega)
        exact (hM_le.trans (Nat.le_add_right _ D')).trans (h2.trans (h3.trans h4))
      have hSM_le_next : S M_n ≤ F := by
        have h1 : (fastGrowingHierarchy K₁)^[r₁ + 2] (n + D') ≤
            fastGrowingHierarchy ((K₁ + 1 : ℕ) : Ordinal.{0}) (n + D' + (r₁ + 2)) := by
          simpa [Nat.add_zero] using fastGrowingHierarchy_iterate_add_le K₁ (r₁ + 2) (n + D') 0
        exact hSM_le_iter.trans (h1.trans (fgh_mono_nat (K₁ + 1)
          (show n + D' + (r₁ + 2) ≤ n + D'' by dsimp only [D'']; omega)))
      have hF2_le_next : fastGrowingHierarchy 2 n ≤ F :=
        (fastGrowingHierarchy_le_of_le (by omega : 2 ≤ K₁ + 1) n).trans
          (fgh_mono_nat (K₁ + 1) (Nat.le_add_right n D''))
      have hFi_le_next : fastGrowingHierarchy k_i (n + d_i) ≤ F :=
        ((fastGrowingHierarchy_le_of_le hki_K₁ (n + d_i)).trans
          (fgh_mono_nat K₁ (Nat.add_le_add_left hdi_D' n))).trans hFK₁_le_next
      have hsq := (sq_fastGrowingHierarchy_le (k := K₁ + 1) (by omega) (n + D'')).1.trans
        (sq_fastGrowingHierarchy_le (k := K₁ + 1) (by omega) (n + D'')).2
      have hsq' : F ^ 2 ≤ G := by
        have hcast : ((K₁ + 2 : ℕ) : Ordinal.{0}) = ((K₁ + 1 : ℕ) : Ordinal.{0}) + 1 := by
          rw [show K₁ + 2 = (K₁ + 1) + 1 from rfl, Nat.cast_add, Nat.cast_one]
        dsimp only [F, G]; rw [hcast]; simpa only [Nat.add_assoc] using hsq
      have hlin_le_sq : F ≤ G := (by rw [sq]; exact Nat.le_mul_of_pos_right _ hFnext_pos :
        F ≤ F ^ 2).trans hsq'
      have hcb := Nat.mul_le_mul_left c_b hF2_le_next
      have hci := Nat.mul_le_mul_left c_i hFi_le_next
      have hcs : c_s * fastGrowingHierarchy k_s (M_n + S M_n + d_s) ≤ c_s * F :=
        Nat.mul_le_mul_left c_s hstep_le_next
      have hmul_sum : (c_b + c_i + 28 + 1 + 2 + 2 + 8 + c_s + c_s + 22) * F =
          c_b * F + c_i * F + 28 * F + F + 2 * F + 2 * F + 8 * F + c_s * F + c_s * F +
          22 * F := by ring
      have hhead : c_b * fastGrowingHierarchy 2 n + c_b +
          (c_i * fastGrowingHierarchy k_i (n + d_i) + c_i) + 14 * n + 8 * n + 6 * S n +
          S M_n + 22 ≤ A₀ * F + A₀ := by
        have hSn : S n ≤ F := hS_le_FK₁.trans hFK₁_le_next
        have hnF : n ≤ F := hn_le_FK₁.trans hFK₁_le_next
        dsimp only [A₀]; rw [hmul_sum]; omega
      have hbody : 2 * M_n + 2 * S M_n + 8 +
          (c_s * fastGrowingHierarchy k_s (M_n + S M_n + d_s) + c_s) ≤ A₀ * F + A₀ := by
        dsimp only [A₀]; rw [hmul_sum]; omega
      have hprod_le : M_n * (2 * M_n + 2 * S M_n + 8 +
          (c_s * fastGrowingHierarchy k_s (M_n + S M_n + d_s) + c_s)) ≤ A₀ * F ^ 2 + A₀ * F := by
        have h1 := Nat.mul_le_mul hM_le_next hbody
        change M_n * _ ≤ F * (A₀ * F + A₀) at h1
        rw [show F * (A₀ * F + A₀) = A₀ * F ^ 2 + A₀ * F by ring] at h1; exact h1
      have hA₀sq := Nat.mul_le_mul_left A₀ hsq'; have hA₀lin := Nat.mul_le_mul_left A₀ hlin_le_sq
      have hGpos : 1 ≤ G := fgh_pos (K₁ + 2) (n + (D'' + 1))
      have hA₀_G := Nat.le_mul_of_pos_right A₀ hGpos
      change c_b * fastGrowingHierarchy 2 n + c_b +
        (c_i * fastGrowingHierarchy k_i (n + d_i) + c_i) + 14 * n + 8 * n + 6 * S n + S M_n + 22 +
        M_n * (2 * M_n + 2 * S M_n + 8 +
          (c_s * fastGrowingHierarchy k_s (M_n + S M_n + d_s) + c_s)) ≤ c₂ * G + c₂
      dsimp only [c₂]
      rw [show (2 * A₀ + 2 * A₀ + 2) * G = 2 * (A₀ * G) + 2 * (A₀ * G) + 2 * G by ring]; omega
    have htr_un : ComputableInTime (id : List Bool → List Bool) unaryUnit
        (fun m ↦ m + 1) (List.length : List Bool → ℕ) :=
      computableInTime_constMap () (fun L ↦ by simp [unaryUnit_def])
    have hB_fin : ∀ n : ℕ, (id (List.replicate (hfun n) true)).length ≤
        fastGrowingHierarchy ((K₁ + 2 : ℕ) : Ordinal.{0}) ((unaryUnit n).length + (D'' + 1)) := by
      intro n; rw [id_eq, List.length_replicate, length_unaryUnit]
      exact (hh_le n).trans ((fastGrowingHierarchy_le_of_le (by omega : k₀ ≤ K₁ + 2) (n + d₀)).trans
        (fgh_mono_nat (K₁ + 2) (show n + d₀ ≤ n + (D'' + 1) by dsimp only [D'']; omega)))
    have hcomp_fin := computableInTime_comp_with_bound
      (B := fun m ↦ fastGrowingHierarchy ((K₁ + 2 : ℕ) : Ordinal.{0}) (m + (D'' + 1)))
      hiter_fgh htr_un (fun _ _ h ↦ Nat.add_le_add_right h 1) hB_fin
    rw [show (List.length ∘ fun n ↦ List.replicate (hfun n) true) = hfun from funext fun _ ↦ by
      simp] at hcomp_fin
    refine ⟨K₁ + 2, c₂ + 3, D'' + 1, by omega, hcomp_fin.mono fun n ↦ ?_⟩
    have := fgh_pos (K₁ + 2) (n + (D'' + 1)); nlinarith

/-- Every `Nat.Primrec` function $h : \mathbb{N} \to \mathbb{N}$ is bounded by $F_k(n + d)$ and
computable on a deterministic multi-stack Turing machine from unary to unary in time
$c \cdot F_k(n + d) + c$ for constants $k, c, d \in \mathbb{N}$ with $k \ge 2$. -/
theorem natPrimrec_le_and_computableInTime_fgh {h : ℕ → ℕ} (hh : Nat.Primrec h) :
    ∃ k c d : ℕ, 2 ≤ k ∧
      (∀ n, h n ≤ fastGrowingHierarchy k (n + d)) ∧
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy k (n + d) + c) h := by
  have hh_grz : InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h (v 0)) :=
    (inExtGrzegorczykLt_omega_unary_iff_natPrimrec h).mpr hh
  rw [inExtGrzegorczykLt_iff] at hh_grz; rcases hh_grz with ⟨β, hβ, hh_β⟩
  obtain ⟨kb, rfl⟩ := Ordinal.lt_omega0.mp hβ
  obtain ⟨r₀, c₀, hr₀⟩ := inExtGrzegorczyk_nat_le_iterate hh_β
  obtain ⟨k₁, c₁, d₁, hk₁, ht⟩ := natPrimrec_computableInTime_fgh hh
  let K := max (max kb 1 + 1) k₁; let D := max (r₀ + c₀) d₁
  refine ⟨K, c₁, D, le_trans hk₁ (le_max_right _ _), fun n ↦ ?_, ht.mono fun n ↦ ?_⟩
  · have h1 := (hr₀ (fun _ : Fin 1 ↦ n)).1.trans (hr₀ (fun _ : Fin 1 ↦ n)).2
    have hsup : Finset.univ.sup (fun _ : Fin 1 ↦ n) = n :=
      le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
        (Finset.le_sup (f := fun _ : Fin 1 ↦ n) (Finset.mem_univ (0 : Fin 1)))
    rw [hsup] at h1
    exact h1.trans ((fastGrowingHierarchy_le_of_le (le_max_left (max kb 1 + 1) k₁)
      (n + r₀ + c₀)).trans (fgh_mono_nat K (show n + r₀ + c₀ ≤ n + D by dsimp only [D]; omega)))
  · have h1 := fastGrowingHierarchy_le_of_le (le_max_right (max kb 1 + 1) k₁) (n + d₁)
    have h2 := fgh_mono_nat K (Nat.add_le_add_left (le_max_right (r₀ + c₀) d₁) n)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left c₁ (h1.trans h2)) c₁

/-- Every Mathlib `Primrec` function $h : \mathbb{N} \to \mathbb{N}$ is bounded by $F_k(n + d)$
and computable on a deterministic multi-stack Turing machine from unary to unary in time
$c \cdot F_k(n + d) + c$ for constants $k, c, d \in \mathbb{N}$ with $k \ge 2$. -/
theorem primrec_le_and_computableInTime_fgh {h : ℕ → ℕ} (hh : Primrec h) :
    ∃ k c d : ℕ, 2 ≤ k ∧
      (∀ n, h n ≤ fastGrowingHierarchy k (n + d)) ∧
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy k (n + d) + c) h :=
  natPrimrec_le_and_computableInTime_fgh (Primrec.nat_iff.mp hh)

/-- Every unary $\mathscr{F}_{<\omega}$ function $h : \mathbb{N} \to \mathbb{N}$ is bounded by
$F_k(n + d)$ and computable on a deterministic multi-stack Turing machine from unary to unary in
time $c \cdot F_k(n + d) + c$ for constants $k, c, d \in \mathbb{N}$ with $k \ge 2$. -/
theorem inExtGrzegorczykLt_omega_le_and_computableInTime_fgh {h : ℕ → ℕ}
    (hh : InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h (v 0))) :
    ∃ k c d : ℕ, 2 ≤ k ∧
      (∀ n, h n ≤ fastGrowingHierarchy k (n + d)) ∧
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy k (n + d) + c) h :=
  natPrimrec_le_and_computableInTime_fgh ((inExtGrzegorczykLt_omega_unary_iff_natPrimrec h).mp hh)

/-! ### Explicit Five-Stack Machine $M_{\mathrm{diag}}$ for $n \mapsto 1^{F_\omega(n)}$ -/

private def encStack : List ℕ → List Bool
  | [] => []
  | m :: s => List.replicate m true ++ false :: encStack s

private abbrev diagΓ : Fin 5 → Type
  | 0 => Unit | 1 => Unit | 2 => Bool | 3 => Bool | 4 => Bool

private def diagProg : Fin 9 → Turing.TM2.Stmt diagΓ (Fin 9) (Option Bool)
  | 0 => .push 2 (fun _ ↦ false) (.push 2 (fun _ ↦ true) (.goto fun _ ↦ 1))
  | 1 => .pop 0 (fun _ o ↦ o.map fun _ ↦ true) (.branch (fun o ↦ o.isSome)
      (.push 1 (fun _ ↦ ()) (.push 2 (fun _ ↦ true) (.load (fun _ ↦ none) (.goto fun _ ↦ 1))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 2 => .pop 2 (fun _ o ↦ o) (.branch (fun o ↦ o.isSome)
      (.branch (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) .halt))
  | 3 => .pop 2 (fun _ o ↦ o) (.branch (fun o ↦ o.getD false)
      (.push 3 (fun _ ↦ true) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.push 3 (fun _ ↦ false) (.load (fun _ ↦ none) (.goto fun _ ↦ 4))))
  | 4 => .pop 3 (fun _ o ↦ o) (.branch (fun o ↦ o.isSome)
      (.push 2 (fun o ↦ o.getD false) (.push 4 (fun o ↦ o.getD false)
        (.load (fun _ ↦ none) (.goto fun _ ↦ 4))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 5)))
  | 5 => .pop 4 (fun _ o ↦ o) (.branch (fun o ↦ o.isSome)
      (.push 3 (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ 5)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 6)))
  | 6 => .pop 1 (fun _ o ↦ o.map fun _ ↦ true) (.branch (fun o ↦ o.isSome)
      (.push 0 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 7)))
  | 7 => .pop 3 (fun _ o ↦ o) (.branch (fun o ↦ o.isSome)
      (.load (fun _ ↦ none) (.goto fun _ ↦ 7)) (.load (fun _ ↦ none) (.goto fun _ ↦ 8)))
  | 8 => .pop 0 (fun _ o ↦ o.map fun _ ↦ true) (.branch (fun o ↦ o.isSome)
      (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 8)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))

private def diagCfg (l : Option (Fin 9)) (u0 u1 : List Unit) (u2 u3 u4 : List Bool) :
    Turing.TM2.Cfg diagΓ (Fin 9) (Option Bool) :=
  ⟨l, none, fun | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3 | 4 => u4⟩

private lemma diag_init_loop (k m : ℕ) (rest : List Bool) :
    ∃ s ≤ k + 1, (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 1) (List.replicate k ()) (List.replicate m ()) rest [] [])) =
        some (diagCfg (some 2) [] (List.replicate (k + m) ())
          (List.replicate k true ++ rest) [] []) := by
  induction k generalizing m rest with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun j ↦ by
      fin_cases j <;> simp [diagProg, diagCfg, Turing.TM2.stepAux]))
  | succ k ih =>
    have hstep : Turing.TM2.step diagProg
        (diagCfg (some 1) (List.replicate (k + 1) ()) (List.replicate m ()) rest [] []) =
        some (diagCfg (some 1) (List.replicate k ()) (List.replicate (m + 1) ())
          (true :: rest) [] []) :=
      congrArg some (cfg_ext rfl rfl fun j ↦ by
        fin_cases j <;> simp [diagProg, diagCfg, Turing.TM2.stepAux, List.replicate_succ])
    rcases exists_iterate_step hstep (ih (m + 1) (true :: rest)) with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans (by omega), ?_⟩
    rw [show k + (m + 1) = k + 1 + m by omega, show List.replicate k true ++ true :: rest =
      List.replicate (k + 1) true ++ rest from by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]] at hev
    exact hev

private lemma diag_init (n : ℕ) :
    ∃ s ≤ n + 2, (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 0) (List.replicate n ()) [] [] [] [])) =
        some (diagCfg (some 2) [] (List.replicate n ()) (encStack [n + 1]) [] []) := by
  have hstep : Turing.TM2.step diagProg (diagCfg (some 0) (List.replicate n ()) [] [] [] []) =
      some (diagCfg (some 1) (List.replicate n ()) (List.replicate 0 ()) [true, false] [] []) :=
    congrArg some (cfg_ext rfl rfl fun j ↦ by fin_cases j <;> rfl)
  rcases exists_iterate_step hstep (diag_init_loop n 0 [true, false]) with ⟨s, hs, hev⟩
  refine ⟨s, hs.trans (by omega), ?_⟩
  have henc : List.replicate n true ++ [true, false] = encStack [n + 1] := by
    simp [encStack, List.replicate_succ', List.append_assoc]
  simpa [henc] using hev

private lemma diag_read_block (j : ℕ) (v : List Unit) (rest acc : List Bool) :
    ∃ s ≤ j + 1, (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 3) [] v (List.replicate j true ++ false :: rest) acc [])) =
        some (diagCfg (some 4) [] v rest (false :: (List.replicate j true ++ acc)) []) := by
  induction j generalizing acc with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun j ↦ by fin_cases j <;> rfl))
  | succ j ih =>
    have hstep : Turing.TM2.step diagProg
        (diagCfg (some 3) [] v (List.replicate (j + 1) true ++ false :: rest) acc []) =
        some (diagCfg (some 3) [] v (List.replicate j true ++ false :: rest) (true :: acc) []) :=
      congrArg some (cfg_ext rfl rfl fun j' ↦ by
        fin_cases j' <;> simp [diagProg, diagCfg, Turing.TM2.stepAux, List.replicate_succ])
    rcases exists_iterate_step hstep (ih (true :: acc)) with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans (by omega), ?_⟩
    rw [show List.replicate j true ++ true :: acc = List.replicate (j + 1) true ++ acc from by
      rw [List.replicate_succ', List.append_assoc, List.singleton_append]] at hev
    exact hev

private lemma diag_copy_block (u0 u1 : List Unit) (u2 u3 u4 : List Bool) :
    ∃ s ≤ u3.length + 1, (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 4) u0 u1 u2 u3 u4)) =
        some (diagCfg (some 5) u0 u1 (u3.reverse ++ u2) [] (u3.reverse ++ u4)) := by
  induction u3 generalizing u2 u4 with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun j ↦ by fin_cases j <;> rfl))
  | cons b bs ih =>
    have hstep : Turing.TM2.step diagProg (diagCfg (some 4) u0 u1 u2 (b :: bs) u4) =
        some (diagCfg (some 4) u0 u1 (b :: u2) bs (b :: u4)) :=
      congrArg some (cfg_ext rfl rfl fun j ↦ by fin_cases j <;> rfl)
    rcases exists_iterate_step hstep (ih (b :: u2) (b :: u4)) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by simp), by simpa [List.reverse_cons, List.append_assoc] using hev⟩

private lemma diag_restore_block (u0 u1 : List Unit) (u2 u3 u4 : List Bool) :
    ∃ s ≤ u4.length + 1, (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 5) u0 u1 u2 u3 u4)) =
        some (diagCfg (some 6) u0 u1 u2 (u4.reverse ++ u3) []) := by
  induction u4 generalizing u3 with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun j ↦ by fin_cases j <;> rfl))
  | cons b bs ih =>
    have hstep : Turing.TM2.step diagProg (diagCfg (some 5) u0 u1 u2 u3 (b :: bs)) =
        some (diagCfg (some 5) u0 u1 u2 (b :: u3) bs) :=
      congrArg some (cfg_ext rfl rfl fun j ↦ by fin_cases j <;> rfl)
    rcases exists_iterate_step hstep (ih (b :: u3)) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by simp), by simpa [List.reverse_cons, List.append_assoc] using hev⟩

private lemma diag_dup_loop (j v a : ℕ) (s' : List ℕ) :
    ∃ s ≤ (v + 1) * (2 * j + 5), (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 4) (List.replicate a ()) (List.replicate v ())
          (encStack s') (false :: List.replicate j true) [])) =
        some (diagCfg (some 7) (List.replicate (a + v) ()) []
          (encStack (List.replicate (v + 1) j ++ s')) (false :: List.replicate j true) []) := by
  have hrev : (false :: List.replicate j true).reverse = List.replicate j true ++ [false] := by
    simp [List.reverse_cons]
  have hlen : (false :: List.replicate j true).length = j + 1 := by simp
  have hpush : ∀ t, (false :: List.replicate j true).reverse ++ encStack t = encStack (j :: t) :=
    fun t ↦ by rw [hrev]; simp [encStack, List.append_assoc]
  induction v generalizing a s' with
  | zero =>
    have hp4 := diag_copy_block (List.replicate a ()) [] (encStack s')
      (false :: List.replicate j true) []
    rw [hpush s', List.append_nil] at hp4
    have hp5 := diag_restore_block (List.replicate a ()) [] (encStack (j :: s')) []
      (false :: List.replicate j true).reverse
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
    have hp6 : Turing.TM2.step diagProg (diagCfg (some 6) (List.replicate a ()) []
        (encStack (j :: s')) (false :: List.replicate j true) []) =
        some (diagCfg (some 7) (List.replicate a ()) []
          (encStack (j :: s')) (false :: List.replicate j true) []) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
    rcases exists_iterate_trans (exists_iterate_trans hp4 hp5) (stepOne hp6) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by rw [hlen]; omega), by simpa [List.replicate_one] using hev⟩
  | succ v ih =>
    have hp4 := diag_copy_block (List.replicate a ()) (List.replicate (v + 1) ()) (encStack s')
      (false :: List.replicate j true) []
    rw [hpush s', List.append_nil] at hp4
    have hp5 := diag_restore_block (List.replicate a ()) (List.replicate (v + 1) ())
      (encStack (j :: s')) [] (false :: List.replicate j true).reverse
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
    have hp6 : Turing.TM2.step diagProg (diagCfg (some 6) (List.replicate a ())
        (List.replicate (v + 1) ()) (encStack (j :: s')) (false :: List.replicate j true) []) =
        some (diagCfg (some 4) (List.replicate (a + 1) ()) (List.replicate v ())
          (encStack (j :: s')) (false :: List.replicate j true) []) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by
        fin_cases k <;> simp [diagProg, diagCfg, Turing.TM2.stepAux, List.replicate_succ])
    rcases exists_iterate_trans (exists_iterate_trans hp4 hp5)
      (exists_iterate_step hp6 (ih (a + 1) (j :: s'))) with ⟨s, hs, hev⟩
    refine ⟨s, hs.trans (by rw [hlen, Nat.add_one_mul (v + 1)]; omega), ?_⟩
    have hlist : List.replicate (v + 1) j ++ j :: s' = List.replicate (v + 2) j ++ s' := by
      rw [show List.replicate (v + 2) j = List.replicate (v + 1) j ++ [j] from
        List.replicate_succ' (n := v + 1) (a := j), List.append_assoc, List.singleton_append]
    rwa [show a + 1 + v = a + (v + 1) by omega, hlist] at hev

private lemma diag_drain_B (u0 : List Unit) (u2 u3 : List Bool) :
    ∃ s ≤ u3.length + 1, (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 7) u0 [] u2 u3 [])) = some (diagCfg (some 8) u0 [] u2 [] []) := by
  induction u3 with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl))
  | cons b bs ih =>
    have hstep : Turing.TM2.step diagProg (diagCfg (some 7) u0 [] u2 (b :: bs) []) =
        some (diagCfg (some 7) u0 [] u2 bs []) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
    rcases exists_iterate_step hstep ih with ⟨s, hs, hev⟩; exact ⟨s, hs.trans (by simp), hev⟩

private lemma diag_restore_v (k m : ℕ) (u2 : List Bool) :
    ∃ s ≤ k + 1, (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 8) (List.replicate k ()) (List.replicate m ()) u2 [] [])) =
        some (diagCfg (some 2) [] (List.replicate (k + m) ()) u2 [] []) := by
  induction k generalizing m with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by
      fin_cases k <;> simp [diagProg, diagCfg, Turing.TM2.stepAux]))
  | succ k ih =>
    have hstep : Turing.TM2.step diagProg
        (diagCfg (some 8) (List.replicate (k + 1) ()) (List.replicate m ()) u2 [] []) =
        some (diagCfg (some 8) (List.replicate k ()) (List.replicate (m + 1) ()) u2 [] []) :=
      congrArg some (cfg_ext rfl rfl fun k' ↦ by
        fin_cases k' <;> simp [diagProg, diagCfg, Turing.TM2.stepAux, List.replicate_succ])
    rcases exists_iterate_step hstep (ih (m + 1)) with ⟨s, hs, hev⟩
    rw [show k + (m + 1) = k + 1 + m by omega] at hev; exact ⟨s, hs.trans (by omega), hev⟩

private lemma diag_succ_step (j v : ℕ) (s' : List ℕ) :
    ∃ s ≤ (v + 2) * (2 * j + 8), (flip bind (Turing.TM2.step diagProg))^[s]
        (some (diagCfg (some 2) [] (List.replicate v ()) (encStack ((j + 1) :: s')) [] [])) =
        some (diagCfg (some 2) [] (List.replicate v ())
          (encStack (List.replicate (v + 1) j ++ s')) [] []) := by
  have h2 : Turing.TM2.step diagProg
      (diagCfg (some 2) [] (List.replicate v ()) (encStack ((j + 1) :: s')) [] []) =
      some (diagCfg (some 3) [] (List.replicate v ())
        (List.replicate j true ++ false :: encStack s') [] []) :=
    congrArg some (cfg_ext rfl rfl fun k ↦ by
      fin_cases k <;> simp [diagProg, diagCfg, Turing.TM2.stepAux, encStack, List.replicate_succ])
  have h3 := diag_read_block j (List.replicate v ()) (encStack s') []; rw [List.append_nil] at h3
  have h46 := diag_dup_loop j v 0 s'; rw [Nat.zero_add] at h46
  have h7 := diag_drain_B (List.replicate v ())
    (encStack (List.replicate (v + 1) j ++ s')) (false :: List.replicate j true)
  have h8 := diag_restore_v v 0 (encStack (List.replicate (v + 1) j ++ s'))
  rw [Nat.add_zero] at h8
  rcases exists_iterate_step h2
    (exists_iterate_trans h3 (exists_iterate_trans h46 (exists_iterate_trans h7 h8)))
    with ⟨s, hs, hev⟩
  refine ⟨s, hs.trans ?_, hev⟩; simp only [List.length_cons, List.length_replicate]; nlinarith

private lemma diag_eval_loop (N V : ℕ) (s : List ℕ) (v : ℕ)
    (hsN : ∀ m ∈ s, m ≤ N) (hval : evalStack s v = V) :
    ∃ t ≤ evalStackSteps s v * ((V + 2) * (2 * N + 8)) + 1,
      (flip bind (Turing.TM2.step diagProg))^[t]
        (some (diagCfg (some 2) [] (List.replicate v ()) (encStack s) [] [])) =
        some (diagCfg none [] (List.replicate V ()) [] [] []) := by
  match s with
  | [] =>
    rw [evalStack_nil] at hval; subst hval; rw [evalStackSteps_nil, Nat.zero_mul, Nat.zero_add]
    exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl))
  | 0 :: s' =>
    rw [evalStack_zero_cons] at hval
    have hstep : Turing.TM2.step diagProg
        (diagCfg (some 2) [] (List.replicate v ()) (encStack (0 :: s')) [] []) =
        some (diagCfg (some 2) [] (List.replicate (v + 1) ()) (encStack s') [] []) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by
        fin_cases k <;> simp [diagProg, diagCfg, Turing.TM2.stepAux, encStack, List.replicate_succ])
    rcases exists_iterate_step hstep
      (diag_eval_loop N V s' (v + 1) (fun m hm ↦ hsN m (List.mem_cons_of_mem 0 hm)) hval)
      with ⟨t, ht, hev⟩
    refine ⟨t, ht.trans ?_, hev⟩; rw [evalStackSteps_zero_cons]
    have hB : 1 ≤ (V + 2) * (2 * N + 8) := by nlinarith
    have hmul : (1 + evalStackSteps s' (v + 1)) * ((V + 2) * (2 * N + 8)) =
        (V + 2) * (2 * N + 8) + evalStackSteps s' (v + 1) * ((V + 2) * (2 * N + 8)) := by ring
    omega
  | (j + 1) :: s' =>
    have hjN : j + 1 ≤ N := hsN (j + 1) (List.mem_cons_self ..)
    have hvV : v ≤ V := by have hlen := add_length_le_evalStack ((j + 1) :: s') v; omega
    rw [evalStack_succ_cons] at hval
    have hsN' : ∀ m ∈ List.replicate (v + 1) j ++ s', m ≤ N := fun m hm ↦ by
      rcases List.mem_append.mp hm with hm | hm
      · rw [(List.mem_replicate.mp hm).2]; omega
      · exact hsN m (List.mem_cons_of_mem (j + 1) hm)
    rcases exists_iterate_trans (diag_succ_step j v s')
      (diag_eval_loop N V (List.replicate (v + 1) j ++ s') v hsN' hval) with ⟨t, ht, hev⟩
    refine ⟨t, ht.trans ?_, hev⟩; rw [evalStackSteps_succ_cons]
    have hstep_le : (v + 2) * (2 * j + 8) ≤ (V + 2) * (2 * N + 8) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul : (1 + evalStackSteps (List.replicate (v + 1) j ++ s') v) * ((V + 2) * (2 * N + 8)) =
        (V + 2) * (2 * N + 8) +
          evalStackSteps (List.replicate (v + 1) j ++ s') v * ((V + 2) * (2 * N + 8)) := by ring
    omega
termination_by evalStackSteps s v
decreasing_by
  · rw [evalStackSteps_zero_cons]; omega
  · rw [evalStackSteps_succ_cons]; omega

private lemma pow_two_ge_49_cube (y : ℕ) (hy : 23 ≤ y) :
    49 * (y + 1) ^ 3 + 1 ≤ 2 ^ (y + 1) := by
  induction y, hy using Nat.le_induction with
  | base => decide
  | succ y hy ih =>
    have hy2 : 23 * 23 ≤ y * y := Nat.mul_le_mul hy hy
    have hy3 : 23 * (23 * 23) ≤ y * (y * y) := Nat.mul_le_mul hy hy2
    have hmul : 49 * (y + 1 + 1) ^ 3 + 1 ≤ 2 * (49 * (y + 1) ^ 3 + 1) := by nlinarith
    have hpow : 2 ^ (y + 1 + 1) = 2 * 2 ^ (y + 1) := pow_succ' 2 (y + 1)
    omega

private lemma diag_time_le_fomega_succ (n : ℕ) (hn : 2 ≤ n) :
    (n + 2) + 2 ^ (n + 2) * fastGrowingHierarchy ω n *
        (fastGrowingHierarchy ω n + 2) * (2 * n + 10) + 1 ≤ fastGrowingHierarchy ω (n + 1) := by
  let y := fastGrowingHierarchy ω n
  have hF2_le : fastGrowingHierarchy 2 n ≤ y := by
    dsimp only [y]; rw [fastGrowingHierarchy_omega]
    simpa [Nat.cast_ofNat] using fastGrowingHierarchy_le_of_le (by omega : 2 ≤ n + 1) n
  have hF2_val := fastGrowingHierarchy_two n
  have h2pow_le : 2 ^ (n + 1) ≤ y := by
    have hmul : 2 ^ (n + 1) * 2 ≤ 2 ^ (n + 1) * (n + 1) := Nat.mul_le_mul_left _ (by omega)
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by decide); omega
  have hy23 : 23 ≤ y := by
    have hmono : fastGrowingHierarchy 2 2 ≤ fastGrowingHierarchy 2 n := by
      simpa [Nat.cast_ofNat] using fgh_mono_nat 2 hn
    have h22 : fastGrowingHierarchy 2 2 = 23 := by rw [fastGrowingHierarchy_two]; decide
    omega
  have hn_le_y : n ≤ y := by have := lt_fastGrowingHierarchy (Ordinal.omega0_lt_epsilon 0) n; omega
  have h2n2 : 2 ^ (n + 2) ≤ 2 * y := by rw [pow_succ']; omega
  have h2n10 : 2 * n + 10 ≤ 12 * y := by omega
  have h49 : (n + 2) + 2 ^ (n + 2) * y * (y + 2) * (2 * n + 10) + 1 ≤ 49 * (y + 1) ^ 4 := by
    have h1 := Nat.mul_le_mul_right y h2n2
    have h2 := Nat.mul_le_mul h1 (show y + 2 ≤ 2 * (y + 1) by omega)
    have hprod := Nat.mul_le_mul h2 h2n10
    have hcube : y ^ 3 ≤ (y + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ y) 3
    have h48 := Nat.mul_le_mul_right (48 * (y + 1)) hcube
    have hlhs : y ^ 3 * (48 * (y + 1)) = (2 * y) * y * (2 * (y + 1)) * (12 * y) := by ring
    have hrhs : (y + 1) ^ 3 * (48 * (y + 1)) = 48 * (y + 1) ^ 4 := by ring
    have hr1 : y + 1 ≤ (y + 1) ^ 4 := Nat.le_self_pow (by decide) (y + 1)
    have hr2 : (y + 1) ^ 4 ≥ 24 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have hr3 : (y + 1) ^ 2 ≤ (y + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have h49_le_F2 : 49 * (y + 1) ^ 4 ≤ fastGrowingHierarchy 2 y := by
    rw [fastGrowingHierarchy_two]
    have hmul := Nat.mul_le_mul_right (y + 1) (pow_two_ge_49_cube y hy23)
    have hring : (49 * (y + 1) ^ 3 + 1) * (y + 1) = 49 * (y + 1) ^ 4 + (y + 1) := by ring
    omega
  have hF2_le_next : fastGrowingHierarchy 2 y ≤ fastGrowingHierarchy ω (n + 1) := by
    have h1 : fastGrowingHierarchy 2 y ≤ fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}) y := by
      simpa [Nat.cast_ofNat] using fastGrowingHierarchy_le_of_le (by omega : 2 ≤ n + 1) y
    have hy_lt : y ≤ fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}) (n + 1) := by
      dsimp only [y]; rw [fastGrowingHierarchy_omega]; exact fgh_mono_nat (n + 1) (Nat.le_succ n)
    have h2 : fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}) y ≤
        (fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}))^[2] (n + 1) := by
      rw [Function.iterate_succ_apply', Function.iterate_one]; exact fgh_mono_nat (n + 1) hy_lt
    have h3 : (fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}))^[2] (n + 1) ≤
        fastGrowingHierarchy ((n + 2 : ℕ) : Ordinal.{0}) (n + 1) := by
      have hiter_le : ∀ m₁ m₂ z : ℕ, m₁ ≤ m₂ →
          (fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}))^[m₁] z ≤
            (fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}))^[m₂] z := fun m₁ m₂ z hm ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
        rw [Nat.add_comm m₁ r, Function.iterate_add_apply]
        have := add_le_fastGrowingHierarchy_iterate (n + 1) r
          ((fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}))^[m₁] z); omega
      have hle := hiter_le 2 (n + 2) (n + 1) (by omega)
      have hcast : ((n + 2 : ℕ) : Ordinal.{0}) = ((n + 1 : ℕ) : Ordinal.{0}) + 1 := by
        rw [show n + 2 = (n + 1) + 1 from rfl, Nat.cast_add, Nat.cast_one]
      rw [hcast, fastGrowingHierarchy_add_one]; exact hle
    rw [fastGrowingHierarchy_omega (n + 1)]; exact h1.trans (h2.trans h3)
  exact h49.trans (h49_le_F2.trans hF2_le_next)

/-- Ackermann-time computability of the fast-growing diagonal: there exists a constant $c_0 \in
\mathbb{N}$ such that $n \mapsto F_\omega(n)$ is computable on an explicit deterministic five-stack
Turing machine from unary to unary in time $n \mapsto c_0 \cdot F_\omega(n + 1) + c_0$. -/
theorem computableInTime_fastGrowingHierarchy_omega :
    ∃ c₀ : ℕ, ComputableInTime unaryUnit unaryUnit
      (fun n ↦ c₀ * fastGrowingHierarchy ω (n + 1) + c₀) (fastGrowingHierarchy ω) := by
  let Tdiag (n : ℕ) : ℕ :=
    (n + 2) + 2 ^ (n + 2) * fastGrowingHierarchy ω n *
      (fastGrowingHierarchy ω n + 2) * (2 * n + 10) + 1
  let c₀ : ℕ := max 1 (max (Tdiag 0) (Tdiag 1))
  have hbound : ∀ n : ℕ, Tdiag n ≤ c₀ * fastGrowingHierarchy ω (n + 1) + c₀ := fun n ↦ by
    match n with
    | 0 => have h0 : Tdiag 0 ≤ c₀ := le_trans (le_max_left _ _) (le_max_right 1 _); omega
    | 1 => have h1 : Tdiag 1 ≤ c₀ := le_trans (le_max_right _ _) (le_max_right 1 _); omega
    | n + 2 =>
      have hle := diag_time_le_fomega_succ (n + 2) (by omega)
      have hc₀_pos : 0 < c₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
      have hmul := Nat.le_mul_of_pos_left (fastGrowingHierarchy ω (n + 2 + 1)) hc₀_pos
      dsimp only [Tdiag] at hle ⊢; omega
  let M : Turing.TM2ComputableInTime unaryUnit unaryUnit (fastGrowingHierarchy ω) :=
    { tm := { K := Fin 5, k₀ := 0, k₁ := 1, Γ := diagΓ, Λ := Fin 9, main := 0,
              σ := Option Bool, initialState := none,
              Γk₀Fin := inferInstanceAs (Fintype Unit), m := diagProg }
      inputAlphabet := Equiv.refl Unit, outputAlphabet := Equiv.refl Unit
      time := fun n ↦ c₀ * fastGrowingHierarchy ω (n + 1) + c₀
      outputsFun := fun n ↦ by
        have hev' : ∃ s ≤ c₀ * fastGrowingHierarchy ω (n + 1) + c₀,
            (flip bind (Turing.TM2.step diagProg))^[s]
              (some (diagCfg (some 0) (List.replicate n ()) [] [] [] [])) =
              some (diagCfg none [] (List.replicate (fastGrowingHierarchy ω n) ()) [] [] []) := by
          have hval : evalStack [n + 1] n = fastGrowingHierarchy ω n := by
            simp [fastGrowingHierarchy_omega]
          have hsN : ∀ m ∈ ([n + 1] : List ℕ), m ≤ n + 1 := fun m hm ↦ by
            simp only [List.mem_singleton] at hm; omega
          rcases exists_iterate_trans (diag_init n)
            (diag_eval_loop (n + 1) (fastGrowingHierarchy ω n) [n + 1] n hsN hval)
            with ⟨t, ht, hev⟩
          have hsteps : evalStackSteps [n + 1] n ≤ 2 ^ (n + 2) * fastGrowingHierarchy ω n := by
            rw [fastGrowingHierarchy_omega]; exact evalStackSteps_singleton_le (n + 1) n
          have h1 := Nat.mul_le_mul_right ((fastGrowingHierarchy ω n + 2) * (2 * n + 10)) hsteps
          have hmul : evalStackSteps [n + 1] n *
                ((fastGrowingHierarchy ω n + 2) * (2 * (n + 1) + 8)) ≤
              2 ^ (n + 2) * fastGrowingHierarchy ω n *
                (fastGrowingHierarchy ω n + 2) * (2 * n + 10) := by
            rw [show 2 * (n + 1) + 8 = 2 * n + 10 by omega]; nlinarith
          exact ⟨t, (by dsimp only [Tdiag]; omega : t ≤ Tdiag n).trans (hbound n), hev⟩
        have hmi : List.map (Equiv.refl Unit).invFun (unaryUnit n) = List.replicate n () := by
          rw [unaryUnit_def]; exact List.map_id _
        have hmo : List.map (Equiv.refl Unit).invFun (unaryUnit (fastGrowingHierarchy ω n)) =
            List.replicate (fastGrowingHierarchy ω n) () := by
          rw [unaryUnit_def]; exact List.map_id _
        rw [length_unaryUnit]
        change Turing.TM2OutputsInTime _ (List.map _ (unaryUnit n))
          (some (List.map _ (unaryUnit (fastGrowingHierarchy ω n)))) _
        rw [hmi, hmo]
        exact @outputsInTimeOfExists (Fin 5) _ _ 0 1 diagΓ (inferInstanceAs (Fintype Unit))
          (Fin 9) _ 0 (Option Bool) _ none diagProg
          (List.replicate n ()) (List.replicate (fastGrowingHierarchy ω n) ())
          (c₀ * fastGrowingHierarchy ω (n + 1) + c₀)
          (diagCfg (some 0) (List.replicate n ()) [] [] [] [])
          (diagCfg none [] (List.replicate (fastGrowingHierarchy ω n) ()) [] [] [])
          ⟨rfl, rfl, rfl, fun k hk ↦ by fin_cases k <;> first | exact (hk rfl).elim | rfl⟩
          ⟨rfl, rfl, rfl, fun k hk ↦ by fin_cases k <;> first | exact (hk rfl).elim | rfl⟩ hev' }
  exact ⟨c₀, computableInTime_iff.mpr ⟨M, fun _ ↦ le_rfl⟩⟩

/-! ### Ackermann-Time Computability of $n \mapsto 1^{F_\omega(h(n))}$ -/

/-- Unconditional Ackermann-time computability of $n \mapsto F_\omega(h(n))$ for any primitive
recursive function $h : \mathbb{N} \to \mathbb{N}$: computable from unary to unary (and to
Boolean unary `m ↦ List.replicate m true`) in time $n \mapsto c \cdot F_\omega(\max(n, h(n)) + d)
+ c$, and hence also $n \mapsto c \cdot F_\omega(n + h(n) + d) + c$. -/
theorem computableInTime_fastGrowingHierarchy_omega_comp_primrec {h : ℕ → ℕ} (hh : Primrec h) :
    ∃ c d : ℕ,
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy ω (max n (h n) + d) + c)
        (fun n ↦ fastGrowingHierarchy ω (h n)) ∧
      ComputableInTime unaryUnit (fun m ↦ List.replicate m true)
        (fun n ↦ c * fastGrowingHierarchy ω (max n (h n) + d) + c)
        (fun n ↦ fastGrowingHierarchy ω (h n)) ∧
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy ω (n + h n + d) + c)
        (fun n ↦ fastGrowingHierarchy ω (h n)) := by
  obtain ⟨k, c₁, d₁, _hk, _hh_le, hMh⟩ := primrec_le_and_computableInTime_fgh hh
  obtain ⟨c₀, hMdiag⟩ := computableInTime_fastGrowingHierarchy_omega
  have hcomp := computableInTime_comp_with_bound (B := h) hMh hMdiag (fgh_omega_time_mono c₀ 1)
    (fun n ↦ by simp [length_unaryUnit])
  let d := max (max k d₁) 1; let c := c₁ + c₀ + 5
  have hcomp_un : ComputableInTime unaryUnit unaryUnit
      (fun n ↦ (c₁ + c₀ + 2) * fastGrowingHierarchy ω (max n (h n) + d) + (c₁ + c₀ + 2))
      (fun n ↦ fastGrowingHierarchy ω (h n)) := by
    refine hcomp.mono fun n ↦ ?_
    let M := max n (h n)
    have hFk_le : fastGrowingHierarchy k (n + d₁) ≤ fastGrowingHierarchy ω (M + d) := by
      have h1 := fgh_mono_nat k
        (Nat.add_le_add (le_max_left n (h n)) (le_trans (le_max_right k d₁) (le_max_left _ 1)))
      have hk_le : k ≤ M + d + 1 := by have := le_trans (le_max_left k d₁) (le_max_left _ 1); omega
      have h2 := fastGrowingHierarchy_le_of_le hk_le (M + d)
      rw [← fastGrowingHierarchy_omega (M + d)] at h2; exact h1.trans h2
    have hhn_le : h n ≤ fastGrowingHierarchy ω (M + d) := by
      have hlt := lt_fastGrowingHierarchy (Ordinal.omega0_lt_epsilon 0) (M + d)
      have := le_max_right n (h n); omega
    have hFω_le : fastGrowingHierarchy ω (h n + 1) ≤ fastGrowingHierarchy ω (M + d) := by
      have := le_max_right (max k d₁) 1; have := le_max_right n (h n)
      exact fgh_omega_mono (by omega)
    have hmul1 := Nat.mul_le_mul_left c₁ hFk_le; have hmul2 := Nat.mul_le_mul_left c₀ hFω_le
    nlinarith
  have hcomp_un_c : ComputableInTime unaryUnit unaryUnit
      (fun n ↦ c * fastGrowingHierarchy ω (max n (h n) + d) + c)
      (fun n ↦ fastGrowingHierarchy ω (h n)) :=
    hcomp_un.mono fun n ↦ by dsimp only [c]; nlinarith
  have htr : ComputableInTime unaryUnit (fun m ↦ List.replicate m true) (fun m ↦ m + 1) id :=
    computableInTime_constMap true (fun m ↦ by simp [length_unaryUnit])
  have hB_out : ∀ n : ℕ, (unaryUnit (fastGrowingHierarchy ω (h n))).length ≤
      fastGrowingHierarchy ω (max (unaryUnit n).length (h (unaryUnit n).length) + d) := by
    intro n; rw [length_unaryUnit, length_unaryUnit]
    exact fgh_omega_mono (le_trans (le_max_right n (h n)) (Nat.le_add_right _ d))
  have hcomp_bool : ComputableInTime unaryUnit (fun m ↦ List.replicate m true)
      (fun n ↦ c * fastGrowingHierarchy ω (max n (h n) + d) + c)
      (fun n ↦ fastGrowingHierarchy ω (h n)) := by
    refine (computableInTime_comp_with_bound
      (B := fun m ↦ fastGrowingHierarchy ω (max m (h m) + d))
      hcomp_un htr (fun _ _ h ↦ Nat.add_le_add_right h 1) hB_out).mono fun n ↦ ?_
    dsimp only [c]; nlinarith
  have hcomp_add : ComputableInTime unaryUnit unaryUnit
      (fun n ↦ c * fastGrowingHierarchy ω (n + h n + d) + c)
      (fun n ↦ fastGrowingHierarchy ω (h n)) :=
    hcomp_un_c.mono fun n ↦
      Nat.add_le_add_right (Nat.mul_le_mul_left c (fgh_omega_mono (by omega))) c
  exact ⟨c, d, hcomp_un_c, hcomp_bool, hcomp_add⟩

/-- Unconditional Ackermann-time computability of $n \mapsto F_\omega(h(n))$ for any unary
$\mathscr{F}_{<\omega}$ function $h : \mathbb{N} \to \mathbb{N}$. -/
theorem computableInTime_fastGrowingHierarchy_omega_comp_inExtGrzegorczykLt {h : ℕ → ℕ}
    (hh : InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h (v 0))) :
    ∃ c d : ℕ,
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy ω (max n (h n) + d) + c)
        (fun n ↦ fastGrowingHierarchy ω (h n)) ∧
      ComputableInTime unaryUnit (fun m ↦ List.replicate m true)
        (fun n ↦ c * fastGrowingHierarchy ω (max n (h n) + d) + c)
        (fun n ↦ fastGrowingHierarchy ω (h n)) ∧
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy ω (n + h n + d) + c)
        (fun n ↦ fastGrowingHierarchy ω (h n)) :=
  computableInTime_fastGrowingHierarchy_omega_comp_primrec
    ((inExtGrzegorczykLt_omega_unary_iff_primrec h).mp hh)

/-- Exact Ackermann-time bound $n \mapsto c \cdot F_\omega(h(n) + d) + c$ for any expansive
primitive recursive function $h : \mathbb{N} \to \mathbb{N}$ ($\forall n,\; n \le h(n)$). -/
theorem computableInTime_fastGrowingHierarchy_omega_comp_expansive_primrec {h : ℕ → ℕ}
    (hh : Primrec h) (hexp : ∀ n, n ≤ h n) :
    ∃ c d : ℕ,
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy ω (h n + d) + c) (fun n ↦ fastGrowingHierarchy ω (h n)) ∧
      ComputableInTime unaryUnit (fun m ↦ List.replicate m true)
        (fun n ↦ c * fastGrowingHierarchy ω (h n + d) + c)
        (fun n ↦ fastGrowingHierarchy ω (h n)) := by
  obtain ⟨c, d, h1, h2, _⟩ := computableInTime_fastGrowingHierarchy_omega_comp_primrec hh
  have hmax : ∀ n, max n (h n) = h n := fun n ↦ max_eq_right (hexp n)
  exact ⟨c, d, h1.mono fun n ↦ by rw [hmax n], h2.mono fun n ↦ by rw [hmax n]⟩

/-- Exact Ackermann-time bound $n \mapsto c \cdot F_\omega(h(n) + d) + c$ for any expansive
unary $\mathscr{F}_{<\omega}$ function $h : \mathbb{N} \to \mathbb{N}$
($\forall n,\; n \le h(n)$). -/
theorem computableInTime_fastGrowingHierarchy_omega_comp_expansive_inExtGrzegorczykLt {h : ℕ → ℕ}
    (hh : InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h (v 0))) (hexp : ∀ n, n ≤ h n) :
    ∃ c d : ℕ,
      ComputableInTime unaryUnit unaryUnit
        (fun n ↦ c * fastGrowingHierarchy ω (h n + d) + c) (fun n ↦ fastGrowingHierarchy ω (h n)) ∧
      ComputableInTime unaryUnit (fun m ↦ List.replicate m true)
        (fun n ↦ c * fastGrowingHierarchy ω (h n + d) + c) (fun n ↦ fastGrowingHierarchy ω (h n)) :=
  computableInTime_fastGrowingHierarchy_omega_comp_expansive_primrec
    ((inExtGrzegorczykLt_omega_unary_iff_primrec h).mp hh) hexp

/-! ### Explicit Four-Stack Binary-to-Unary Converter and Binary-Input Corollary -/

private abbrev binUnΓ : Fin 4 → Type | 0 => Bool | 1 => Unit | 2 => Bool | 3 => Unit

private def binUnProg : Fin 5 → Turing.TM2.Stmt binUnΓ (Fin 5) (Option Bool)
  | 0 => .pop 0 (fun _ o ↦ o) (.branch (fun o ↦ o.isSome)
      (.push 2 (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 => .pop 2 (fun _ o ↦ o) (.branch (fun o ↦ o.isSome)
      (.branch (fun o ↦ o.getD false)
        (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) .halt))
  | 2 => .pop 1 (fun _ o ↦ o.map fun _ ↦ true) (.branch (fun o ↦ o.isSome)
      (.push 3 (fun _ ↦ ()) (.push 3 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 4))))
  | 3 => .pop 1 (fun _ o ↦ o.map fun _ ↦ true) (.branch (fun o ↦ o.isSome)
      (.push 3 (fun _ ↦ ()) (.push 3 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 4 => .pop 3 (fun _ o ↦ o.map fun _ ↦ true) (.branch (fun o ↦ o.isSome)
      (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))

private def binUnCfg (l : Option (Fin 5)) (u0 : List Bool) (u1 : List Unit)
    (u2 : List Bool) (u3 : List Unit) : Turing.TM2.Cfg binUnΓ (Fin 5) (Option Bool) :=
  ⟨l, none, fun | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3⟩

private lemma binUn_rev (u acc : List Bool) :
    ∃ s ≤ u.length + 1, (flip bind (Turing.TM2.step binUnProg))^[s]
        (some (binUnCfg (some 0) u [] acc [])) =
        some (binUnCfg (some 1) [] [] (u.reverse ++ acc) []) := by
  induction u generalizing acc with
  | nil => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl))
  | cons b bs ih =>
    have hstep : Turing.TM2.step binUnProg (binUnCfg (some 0) (b :: bs) [] acc []) =
        some (binUnCfg (some 0) bs [] (b :: acc) []) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
    rcases exists_iterate_step hstep (ih (b :: acc)) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by simp), by simpa [List.reverse_cons, List.append_assoc] using hev⟩

private lemma binUn_double_true (v a : ℕ) (rest : List Bool) :
    ∃ s ≤ v + 1, (flip bind (Turing.TM2.step binUnProg))^[s]
        (some (binUnCfg (some 2) [] (List.replicate v ()) rest (List.replicate a ()))) =
        some (binUnCfg (some 4) [] [()] rest (List.replicate (a + 2 * v) ())) := by
  induction v generalizing a with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl))
  | succ v ih =>
    have hstep : Turing.TM2.step binUnProg
        (binUnCfg (some 2) [] (List.replicate (v + 1) ()) rest (List.replicate a ())) =
        some (binUnCfg (some 2) [] (List.replicate v ()) rest (List.replicate (a + 2) ())) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by
        fin_cases k <;> simp [binUnProg, binUnCfg, Turing.TM2.stepAux, List.replicate_succ])
    rcases exists_iterate_step hstep (ih (a + 2)) with ⟨s, hs, hev⟩
    rw [show a + 2 + 2 * v = a + 2 * (v + 1) by omega] at hev; exact ⟨s, hs.trans (by omega), hev⟩

private lemma binUn_double_false (v a : ℕ) (rest : List Bool) :
    ∃ s ≤ v + 1, (flip bind (Turing.TM2.step binUnProg))^[s]
        (some (binUnCfg (some 3) [] (List.replicate v ()) rest (List.replicate a ()))) =
        some (binUnCfg (some 4) [] [] rest (List.replicate (a + 2 * v) ())) := by
  induction v generalizing a with
  | zero => exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl))
  | succ v ih =>
    have hstep : Turing.TM2.step binUnProg
        (binUnCfg (some 3) [] (List.replicate (v + 1) ()) rest (List.replicate a ())) =
        some (binUnCfg (some 3) [] (List.replicate v ()) rest (List.replicate (a + 2) ())) :=
      congrArg some (cfg_ext rfl rfl fun k ↦ by
        fin_cases k <;> simp [binUnProg, binUnCfg, Turing.TM2.stepAux, List.replicate_succ])
    rcases exists_iterate_step hstep (ih (a + 2)) with ⟨s, hs, hev⟩
    rw [show a + 2 + 2 * v = a + 2 * (v + 1) by omega] at hev; exact ⟨s, hs.trans (by omega), hev⟩

private lemma binUn_copy_back (k m : ℕ) (rest : List Bool) :
    ∃ s ≤ k + 1, (flip bind (Turing.TM2.step binUnProg))^[s]
        (some (binUnCfg (some 4) [] (List.replicate m ()) rest (List.replicate k ()))) =
        some (binUnCfg (some 1) [] (List.replicate (k + m) ()) rest []) := by
  induction k generalizing m with
  | zero =>
    exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by
      fin_cases k <;> simp [binUnProg, binUnCfg, Turing.TM2.stepAux]))
  | succ k ih =>
    have hstep : Turing.TM2.step binUnProg
        (binUnCfg (some 4) [] (List.replicate m ()) rest (List.replicate (k + 1) ())) =
        some (binUnCfg (some 4) [] (List.replicate (m + 1) ()) rest (List.replicate k ())) :=
      congrArg some (cfg_ext rfl rfl fun k' ↦ by
        fin_cases k' <;> simp [binUnProg, binUnCfg, Turing.TM2.stepAux, List.replicate_succ])
    rcases exists_iterate_step hstep (ih (m + 1)) with ⟨s, hs, hev⟩
    rw [show k + (m + 1) = k + 1 + m by omega] at hev; exact ⟨s, hs.trans (by omega), hev⟩

private lemma binUn_loop (Lrem Ldone : List Bool) (V : ℕ)
    (hV : natOfBits (Lrem.reverse ++ Ldone) ≤ V) :
    ∃ s ≤ Lrem.length * (3 * V + 3) + 1, (flip bind (Turing.TM2.step binUnProg))^[s]
        (some (binUnCfg (some 1) [] (List.replicate (natOfBits Ldone) ()) Lrem [])) =
        some (binUnCfg none [] (List.replicate (natOfBits (Lrem.reverse ++ Ldone)) ()) [] []) := by
  induction Lrem generalizing Ldone with
  | nil =>
    rw [List.length_nil, Nat.zero_mul, Nat.zero_add, List.reverse_nil, List.nil_append]
    exact stepOne (congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl))
  | cons b bs ih =>
    have hnext_eq : (b :: bs).reverse ++ Ldone = bs.reverse ++ (b :: Ldone) := by
      simp [List.reverse_cons, List.append_assoc]
    have hV' : natOfBits (bs.reverse ++ (b :: Ldone)) ≤ V := by rwa [← hnext_eq]
    have hv_le : natOfBits Ldone ≤ V := by
      have h1 := natOfBits_append bs.reverse (b :: Ldone)
      have h2 := natOfBits_cons b Ldone
      have hmul := Nat.le_mul_of_pos_left (natOfBits (b :: Ldone))
        (Nat.one_le_pow bs.reverse.length 2 (by decide))
      omega
    have hround : ∃ s ≤ 3 * natOfBits Ldone + 3, (flip bind (Turing.TM2.step binUnProg))^[s]
          (some (binUnCfg (some 1) [] (List.replicate (natOfBits Ldone) ()) (b :: bs) [])) =
          some (binUnCfg (some 1) [] (List.replicate (natOfBits (b :: Ldone)) ()) bs []) := by
      cases b with
      | true =>
        have h1 : Turing.TM2.step binUnProg
            (binUnCfg (some 1) [] (List.replicate (natOfBits Ldone) ()) (true :: bs) []) =
            some (binUnCfg (some 2) [] (List.replicate (natOfBits Ldone) ()) bs []) :=
          congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
        have h2 := binUn_double_true (natOfBits Ldone) 0 bs; rw [Nat.zero_add] at h2
        rcases exists_iterate_step h1
          (exists_iterate_trans h2 (binUn_copy_back (2 * natOfBits Ldone) 1 bs)) with ⟨s, hs, hev⟩
        refine ⟨s, hs.trans (by omega), ?_⟩
        have hval : 2 * natOfBits Ldone + 1 = natOfBits (true :: Ldone) := by
          simp [natOfBits_cons]; omega
        simpa [hval, List.replicate_one] using hev
      | false =>
        have h1 : Turing.TM2.step binUnProg
            (binUnCfg (some 1) [] (List.replicate (natOfBits Ldone) ()) (false :: bs) []) =
            some (binUnCfg (some 3) [] (List.replicate (natOfBits Ldone) ()) bs []) :=
          congrArg some (cfg_ext rfl rfl fun k ↦ by fin_cases k <;> rfl)
        have h2 := binUn_double_false (natOfBits Ldone) 0 bs; rw [Nat.zero_add] at h2
        rcases exists_iterate_step h1
          (exists_iterate_trans h2 (binUn_copy_back (2 * natOfBits Ldone) 0 bs)) with ⟨s, hs, hev⟩
        refine ⟨s, hs.trans (by omega), ?_⟩
        simpa [show 2 * natOfBits Ldone + 0 = natOfBits (false :: Ldone) by simp [natOfBits_cons]]
          using hev
    rcases exists_iterate_trans hround (ih (b :: Ldone) hV') with ⟨s, hs, hev⟩
    rw [hnext_eq]; refine ⟨s, hs.trans ?_, hev⟩
    rw [List.length_cons, Nat.add_one_mul]; nlinarith [hv_le]

/-- Explicit deterministic four-stack Turing machine converting canonical LSB-first binary natural
numbers (`Computability.encodeBinaryNat`) to unary (`Computability.unaryUnit`) in time
$\ell \mapsto 9 F_3(\ell + 1)$. -/
theorem computableInTime_binary_to_unary :
    ComputableInTime encodeBinaryNat unaryUnit (fun ℓ ↦ 9 * fastGrowingHierarchy 3 (ℓ + 1)) id := by
  let M : Turing.TM2ComputableInTime encodeBinaryNat unaryUnit id :=
    { tm := { K := Fin 4, k₀ := 0, k₁ := 1, Γ := binUnΓ, Λ := Fin 5, main := 0,
              σ := Option Bool, initialState := none,
              Γk₀Fin := inferInstanceAs (Fintype Bool), m := binUnProg }
      inputAlphabet := Equiv.refl Bool, outputAlphabet := Equiv.refl Unit
      time := fun ℓ ↦ 9 * fastGrowingHierarchy 3 (ℓ + 1)
      outputsFun := fun n ↦ by
        let L := encodeBinaryNat n; let ℓ := L.length
        have hev' : ∃ s ≤ 9 * fastGrowingHierarchy 3 (ℓ + 1),
            (flip bind (Turing.TM2.step binUnProg))^[s] (some (binUnCfg (some 0) L [] [] [])) =
              some (binUnCfg none [] (List.replicate n ()) [] []) := by
          have h1 := binUn_rev L []; rw [List.append_nil] at h1
          have hlt : n < 2 ^ ℓ := by
            simpa [L, ℓ, natOfBits_encodeBinaryNat] using natOfBits_lt_two_pow L
          have hV : natOfBits (L.reverse.reverse ++ []) ≤ 2 ^ ℓ := by
            rw [List.reverse_reverse, List.append_nil, natOfBits_encodeBinaryNat]; exact hlt.le
          have h2 := binUn_loop L.reverse [] (2 ^ ℓ) hV
          rw [natOfBits_nil, List.reverse_reverse, List.append_nil, natOfBits_encodeBinaryNat,
            List.length_reverse] at h2
          rcases exists_iterate_trans h1 h2 with ⟨s, hs, hev⟩
          refine ⟨s, hs.trans ?_, hev⟩
          have h2pow_le_F2 : 2 ^ ℓ ≤ fastGrowingHierarchy 2 ℓ := by
            rw [fastGrowingHierarchy_two]
            have h1' : 2 ^ ℓ * 2 ≤ 2 ^ ℓ * 2 * (ℓ + 1) :=
              Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ)
            have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by decide); rw [← pow_succ] at h1'; omega
          have hℓ_le_F2 : ℓ ≤ fastGrowingHierarchy 2 ℓ := by
            have := lt_fastGrowingHierarchy (natCast_lt_eps 2) ℓ
            simpa [Nat.cast_ofNat] using this.le
          have hF2_pos : 1 ≤ fastGrowingHierarchy 2 ℓ := by simpa [Nat.cast_ofNat] using fgh_pos 2 ℓ
          have hsq : fastGrowingHierarchy 2 ℓ ^ 2 ≤ fastGrowingHierarchy 3 (ℓ + 1) := by
            have h := (sq_fastGrowingHierarchy_le (k := 2) le_rfl ℓ).1.trans
              (sq_fastGrowingHierarchy_le (k := 2) le_rfl ℓ).2
            rw [show ((2 : ℕ) : Ordinal.{0}) = 2 from Nat.cast_ofNat,
              show (2 + 1 : Ordinal.{0}) = 3 by norm_num] at h; exact h
          have hmul : ℓ * 2 ^ ℓ ≤ fastGrowingHierarchy 2 ℓ ^ 2 := by
            rw [sq]; exact Nat.mul_le_mul hℓ_le_F2 h2pow_le_F2
          have hlin : fastGrowingHierarchy 2 ℓ ≤ fastGrowingHierarchy 2 ℓ ^ 2 := by
            rw [sq]; exact Nat.le_mul_of_pos_right _ hF2_pos
          have h1_le_sq : 1 ≤ fastGrowingHierarchy 2 ℓ ^ 2 := by nlinarith
          have hexp : ℓ + 1 + (ℓ * (3 * 2 ^ ℓ + 3) + 1) = 3 * (ℓ * 2 ^ ℓ) + 4 * ℓ + 2 := by ring
          nlinarith
        have hmi : List.map (Equiv.refl Bool).invFun (encodeBinaryNat n) = L := List.map_id _
        have hmo : List.map (Equiv.refl Unit).invFun (unaryUnit (id n)) = List.replicate n () := by
          rw [id_eq, unaryUnit_def]; exact List.map_id _
        change Turing.TM2OutputsInTime _ (List.map _ (encodeBinaryNat n))
          (some (List.map _ (unaryUnit (id n)))) _
        rw [hmi, hmo]
        exact @outputsInTimeOfExists (Fin 4) _ _ 0 1 binUnΓ (inferInstanceAs (Fintype Bool))
          (Fin 5) _ 0 (Option Bool) _ none binUnProg L (List.replicate n ())
          (9 * fastGrowingHierarchy 3 (ℓ + 1)) (binUnCfg (some 0) L [] [] [])
          (binUnCfg none [] (List.replicate n ()) [] [])
          ⟨rfl, rfl, rfl, fun k hk ↦ by fin_cases k <;> first | exact (hk rfl).elim | rfl⟩
          ⟨rfl, rfl, rfl, fun k hk ↦ by fin_cases k <;> first | exact (hk rfl).elim | rfl⟩ hev' }
  exact computableInTime_iff.mpr ⟨M, fun _ ↦ le_rfl⟩

/-- Binary-input Ackermann-time computability of $n \mapsto 1^{F_\omega(h(n))}$: for any monotone
primitive recursive function $h : \mathbb{N} \to \mathbb{N}$, setting
$h'(\ell) = \max(\ell, h(2^\ell))$, the function $h'$ is monotone and belongs to
$\mathscr{F}_{<\omega}$, and $n \mapsto F_\omega(h(n))$ is computable from canonical LSB-first
binary input `Computability.encodeBinaryNat` to unary (`Computability.unaryUnit`) in time
$\ell \mapsto c \cdot F_\omega(h'(\ell) + d) + c$ for constants $c, d \in \mathbb{N}$. -/
theorem computableInTime_fastGrowingHierarchy_omega_comp_binary_primrec {h : ℕ → ℕ}
    (hh_mono : Monotone h) (hh : Primrec h) :
    let h' : ℕ → ℕ := fun ℓ ↦ max ℓ (h (2 ^ ℓ))
    Monotone h' ∧
      InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h' (v 0)) ∧
      ∃ c d : ℕ,
        ComputableInTime encodeBinaryNat unaryUnit
          (fun ℓ ↦ c * fastGrowingHierarchy ω (h' ℓ + d) + c)
          (fun n ↦ fastGrowingHierarchy ω (h n)) := by
  intro h'
  have hh'_mono : Monotone h' := fun _ _ hab ↦
    max_le_max hab (hh_mono (Nat.pow_le_pow_right (by decide) hab))
  have hh'_primrec : Primrec h' := by
    have hpow : Primrec (fun ℓ : ℕ ↦ 2 ^ ℓ) := (Primrec.nat_iff.mpr (Nat.Primrec.pow.comp
      (Nat.Primrec.pair (Nat.Primrec.const 2) Nat.Primrec.id))).of_eq fun ℓ ↦ by simp
    have hmax : Primrec (fun ℓ : ℕ ↦ ℓ + (h (2 ^ ℓ) - ℓ)) :=
      Primrec.nat_add.comp Primrec.id (Primrec.nat_sub.comp (hh.comp hpow) Primrec.id)
    exact hmax.of_eq fun ℓ ↦ by dsimp only [h']; omega
  refine ⟨hh'_mono, (inExtGrzegorczykLt_omega_unary_iff_primrec h').mpr hh'_primrec, ?_⟩
  obtain ⟨k, c₁, d₁, _hk, _hh_le, hMh⟩ := primrec_le_and_computableInTime_fgh hh
  obtain ⟨c₀, hMdiag⟩ := computableInTime_fastGrowingHierarchy_omega
  have hB1 : ∀ n : ℕ, (unaryUnit (id n)).length ≤ 2 ^ (encodeBinaryNat n).length := fun n ↦ by
    rw [length_unaryUnit, id_eq]
    have hlt := natOfBits_lt_two_pow (encodeBinaryNat n); rw [natOfBits_encodeBinaryNat] at hlt
    exact hlt.le
  have hMh_mono : Monotone (fun m ↦ c₁ * fastGrowingHierarchy k (m + d₁) + c₁) := fun _ _ hab ↦
    Nat.add_le_add_right (Nat.mul_le_mul_left c₁ (fgh_mono_nat k (Nat.add_le_add_right hab d₁))) c₁
  have h12 := computableInTime_comp_with_bound computableInTime_binary_to_unary hMh hMh_mono hB1
  let K := max k 3; have hK1 : 1 ≤ K := by dsimp only [K]; omega
  obtain ⟨r, hr⟩ := exists_pow_two_ge (1 + d₁ + 1)
  let d := max (K + 1) (r + 2); let c₂ := c₁ + 11
  have h12_bound : ComputableInTime encodeBinaryNat unaryUnit
      (fun ℓ ↦ c₂ * fastGrowingHierarchy ω (ℓ + d) + c₂) h := by
    refine h12.mono fun ℓ ↦ ?_
    have h2pow_le_F2 : 2 ^ ℓ ≤ fastGrowingHierarchy 2 ℓ := by
      rw [fastGrowingHierarchy_two]
      have h1' : 2 ^ ℓ * 2 ≤ 2 ^ ℓ * 2 * (ℓ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos ℓ)
      have hpos : 1 ≤ 2 ^ ℓ := Nat.one_le_pow _ _ (by decide); rw [← pow_succ] at h1'; omega
    have h2pow_le_FK := h2pow_le_F2.trans (by
      simpa [Nat.cast_ofNat] using fastGrowingHierarchy_le_of_le (by omega : 2 ≤ K) ℓ)
    have hFk_le : fastGrowingHierarchy k (2 ^ ℓ + d₁) ≤ fastGrowingHierarchy (K + 1) (ℓ + d) := by
      have h1 := fastGrowingHierarchy_le_of_le (le_max_left k 3) (2 ^ ℓ + d₁)
      have h2 := fgh_mono_nat K (show 2 ^ ℓ + d₁ ≤ 1 * fastGrowingHierarchy K ℓ + d₁ by
        rw [Nat.one_mul]; omega)
      have h3' : fastGrowingHierarchy K (1 * fastGrowingHierarchy K ℓ + d₁) ≤
          fastGrowingHierarchy (K + 1) (ℓ + r + 2) := by
        simpa [Nat.cast_add, Nat.cast_one] using (linear_mul_fastGrowingHierarchy_absorb hK1 hr ℓ).2
      exact h1.trans (h2.trans (h3'.trans (fgh_mono_nat (K + 1) (by dsimp only [d]; omega))))
    have hF3_le : fastGrowingHierarchy 3 (ℓ + 1) ≤ fastGrowingHierarchy (K + 1) (ℓ + d) := by
      have h1 : fastGrowingHierarchy 3 (ℓ + 1) ≤ fastGrowingHierarchy (K + 1) (ℓ + 1) := by
        simpa [Nat.cast_ofNat] using
          fastGrowingHierarchy_le_of_le (by dsimp only [K]; omega : 3 ≤ K + 1) (ℓ + 1)
      exact h1.trans (fgh_mono_nat (K + 1) (by dsimp only [d, K]; omega))
    have hFK1_le_Fω : fastGrowingHierarchy (K + 1) (ℓ + d) ≤ fastGrowingHierarchy ω (ℓ + d) := by
      rw [fastGrowingHierarchy_omega (ℓ + d)]
      exact fastGrowingHierarchy_le_of_le (show K + 1 ≤ ℓ + d + 1 by dsimp only [d]; omega) (ℓ + d)
    have h2pow_le_Fω := h2pow_le_FK.trans ((fastGrowingHierarchy_le_of_le (Nat.le_succ K) ℓ).trans
      ((fgh_mono_nat (K + 1) (Nat.le_add_right ℓ d)).trans hFK1_le_Fω))
    have hmul1 := Nat.mul_le_mul_left c₁ (hFk_le.trans hFK1_le_Fω)
    have hF3_Fω := hF3_le.trans hFK1_le_Fω
    dsimp only [c₂]; nlinarith
  have hB2 : ∀ n : ℕ, (unaryUnit (h n)).length ≤ h (2 ^ (encodeBinaryNat n).length) := fun n ↦ by
    rw [length_unaryUnit]
    have hlt := natOfBits_lt_two_pow (encodeBinaryNat n); rw [natOfBits_encodeBinaryNat] at hlt
    exact hh_mono hlt.le
  have hfull := computableInTime_comp_with_bound (B := fun ℓ ↦ h (2 ^ ℓ))
    h12_bound hMdiag (fgh_omega_time_mono c₀ 1) hB2
  let c := c₂ + c₀ + 4
  refine ⟨c, d, hfull.mono fun ℓ ↦ ?_⟩
  have hF1 := fgh_omega_mono (Nat.add_le_add_right (le_max_left ℓ (h (2 ^ ℓ))) d)
  have hF2 : fastGrowingHierarchy ω (h (2 ^ ℓ) + 1) ≤ fastGrowingHierarchy ω (h' ℓ + d) :=
    fgh_omega_mono (Nat.add_le_add (le_max_right ℓ (h (2 ^ ℓ))) (by dsimp only [d, K]; omega))
  have hh2_le : h (2 ^ ℓ) ≤ fastGrowingHierarchy ω (h' ℓ + d) := by
    have hlt := lt_fastGrowingHierarchy (Ordinal.omega0_lt_epsilon 0) (h' ℓ + d)
    dsimp only [h'] at hlt ⊢; have := le_max_right ℓ (h (2 ^ ℓ)); omega
  have hm1 := Nat.mul_le_mul_left c₂ hF1; have hm2 := Nat.mul_le_mul_left c₀ hF2
  dsimp only [c, h'] at *; nlinarith

/-- Binary-input Ackermann-time computability of $n \mapsto 1^{F_\omega(h(n))}$ for any monotone
unary $\mathscr{F}_{<\omega}$ function $h : \mathbb{N} \to \mathbb{N}$. -/
theorem computableInTime_fastGrowingHierarchy_omega_comp_binary_inExtGrzegorczykLt {h : ℕ → ℕ}
    (hh_mono : Monotone h) (hh : InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h (v 0))) :
    let h' : ℕ → ℕ := fun ℓ ↦ max ℓ (h (2 ^ ℓ))
    Monotone h' ∧
      InExtGrzegorczykLt ω (fun v : Fin 1 → ℕ ↦ h' (v 0)) ∧
      ∃ c d : ℕ,
        ComputableInTime encodeBinaryNat unaryUnit
          (fun ℓ ↦ c * fastGrowingHierarchy ω (h' ℓ + d) + c)
          (fun n ↦ fastGrowingHierarchy ω (h n)) :=
  computableInTime_fastGrowingHierarchy_omega_comp_binary_primrec hh_mono
    ((inExtGrzegorczykLt_omega_unary_iff_primrec h).mp hh)

/-! ### Sharpness Counterexample for Non-Expansive $h$ -/

private def stmtPopBound {K : Type*} {Γ : K → Type*} {Λ σ : Type*} :
    Turing.TM2.Stmt Γ Λ σ → ℕ
  | .pop _ _ q => stmtPopBound q + 1
  | .push _ _ q | .peek _ _ q | .load _ q => stmtPopBound q
  | .branch _ q₁ q₂ => max (stmtPopBound q₁) (stmtPopBound q₂)
  | .goto _ | .halt => 0

private lemma length_stk_le_stepAux_add_popBound {K : Type*} [DecidableEq K]
    {Γ : K → Type*} {Λ σ : Type*} (s : Turing.TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) (k : K) :
    (S k).length ≤ ((Turing.TM2.stepAux s v S).stk k).length + stmtPopBound s := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [Turing.TM2.stepAux, stmtPopBound]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; exact h
  | peek k' f q ih => simp only [Turing.TM2.stepAux, stmtPopBound]; exact ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [Turing.TM2.stepAux, stmtPopBound]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | load a q ih => simp only [Turing.TM2.stepAux, stmtPopBound]; exact ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [Turing.TM2.stepAux, stmtPopBound]
    cases c v <;> [exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _);
      exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)]
  | goto _ => simp [Turing.TM2.stepAux, stmtPopBound]
  | halt => simp [Turing.TM2.stepAux, stmtPopBound]

private def stepPopBound (tm : Turing.FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ stmtPopBound (tm.m l)

private lemma length_stk_le_step_add_popBound (tm : Turing.FinTM2) {c c' : tm.Cfg}
    (h : tm.step c = some c') (k : tm.K) :
    ((c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + stepPopBound tm := by
  let _ := tm.kDecidableEq; let _ := tm.ΛFin; rcases c with ⟨_ | l, v, stk⟩
  · simp [Turing.FinTM2.step, Turing.TM2.step] at h
  · simp only [Turing.FinTM2.step, Turing.TM2.step] at h; cases h
    have h1 := length_stk_le_stepAux_add_popBound (tm.m l) v stk k
    have h2 : stmtPopBound (tm.m l) ≤ stepPopBound tm :=
      Finset.le_sup (f := fun l' ↦ stmtPopBound (tm.m l')) (Finset.mem_univ l)
    dsimp only; omega

private lemma length_stk_le_iterate_step_add_popBound (tm : Turing.FinTM2) (t : ℕ)
    {c c' : tm.Cfg} (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c' : Turing.TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * stepPopBound tm := by
  induction t generalizing c with
  | zero => simp only [Function.iterate_zero, id_eq, Option.some.injEq] at h; subst h; simp
  | succ t ih =>
    rw [Function.iterate_succ_apply] at h
    cases hs : tm.step c with
    | none =>
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hs, iterate_bind_none] at h; simp at h
    | some c₁ =>
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h; rw [hs] at h
      have h1 := length_stk_le_step_add_popBound tm hs k; have h2 := ih h
      rw [Nat.add_one_mul]; omega

/-- Sharpness counterexample for non-expansive $h$: taking the constant zero function $h(n) = 0$
(which is monotone and belongs to $\mathscr{F}_0 \subseteq \mathscr{F}_{<\omega}$), for all
constants $c, d \in \mathbb{N}$, no deterministic finite-state multi-stack Turing machine computes
$n \mapsto F_\omega(h(n)) = 1$ from `Computability.unaryUnit` to `Computability.unaryUnit` in time
$n \mapsto c \cdot F_\omega(h(n) + d) + c$. -/
theorem not_computableInTime_fastGrowingHierarchy_omega_const_zero (c d : ℕ) :
    ¬ ComputableInTime unaryUnit unaryUnit
        (fun _ ↦ c * fastGrowingHierarchy ω (0 + d) + c)
        (fun _ ↦ fastGrowingHierarchy ω 0) := by
  intro h; obtain ⟨M, hM⟩ := computableInTime_iff.mp h
  let B := c * fastGrowingHierarchy ω (0 + d) + c
  let p := stepPopBound M.tm; let n := B * p + 2
  have hout := M.outputsFun n
  have hsteps : hout.steps ≤ B :=
    hout.steps_le_m.trans (by rw [length_unaryUnit] at *; exact hM n)
  have hpop := length_stk_le_iterate_step_add_popBound M.tm hout.steps hout.evals_in_steps M.tm.k₀
  have hinit_len : ((Turing.initList M.tm ((unaryUnit n).map M.inputAlphabet.invFun)).stk
      M.tm.k₀).length = n := by simp [Turing.initList, length_unaryUnit]
  have hhalt_aux : ∀ k' : M.tm.K, ((Turing.haltList M.tm
      ((unaryUnit (fastGrowingHierarchy ω 0)).map M.outputAlphabet.invFun)).stk k').length ≤ 1 := by
    intro k'; simp only [Turing.haltList]; split_ifs with hk
    · subst hk; simp [fastGrowingHierarchy_omega, fastGrowingHierarchy_one]
    · simp
  have hhalt_le := hhalt_aux M.tm.k₀; rw [hinit_len] at hpop
  have hmul := Nat.mul_le_mul_right p hsteps; dsimp only [n, p] at hpop hmul; omega

/-! ### Base-Case Non-Vacuity Witnesses -/

example : ∃ k c d : ℕ, 2 ≤ k ∧ (∀ n, n + 1 ≤ fastGrowingHierarchy k (n + d)) ∧
    ComputableInTime unaryUnit unaryUnit
      (fun n ↦ c * fastGrowingHierarchy k (n + d) + c) Nat.succ :=
  natPrimrec_le_and_computableInTime_fgh Nat.Primrec.succ

example : fastGrowingHierarchy ω 0 = 1 := by
  simp [fastGrowingHierarchy_omega, fastGrowingHierarchy_one]

example : ∃ c d : ℕ, ComputableInTime unaryUnit unaryUnit
    (fun n ↦ c * fastGrowingHierarchy ω (n + d) + c) (fastGrowingHierarchy ω) := by
  obtain ⟨c, d, h1, _⟩ :=
    computableInTime_fastGrowingHierarchy_omega_comp_expansive_primrec Primrec.id (fun _ ↦ le_rfl)
  exact ⟨c, d, h1⟩

example : ¬ ComputableInTime unaryUnit unaryUnit
    (fun _ ↦ 1 * fastGrowingHierarchy ω (0 + 0) + 1) (fun _ ↦ fastGrowingHierarchy ω 0) :=
  not_computableInTime_fastGrowingHierarchy_omega_const_zero 1 0

end PaperLib.Computability
