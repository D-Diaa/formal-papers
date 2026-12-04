module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import PaperLib.InformationTheory.Coding.BoundedDistanceDecoder

import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Foundations.Data.Code.FlipDecoding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotically Good Binary Linear Codes with Polynomial-Size Circuit Decoders

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that there exists a family of asymptotically good binary linear codes of constant
rate $\rho = 1 / 2$ and constant relative decoding radius $\delta > 0$ admitting polynomial-size
multi-output De Morgan Boolean circuit bounded-distance decoders.

The construction combines a self-contained finite-counting proof of unbalanced lossless bipartite
vertex expanders (`Cslib.Bipartite.IsVertexExpander`), Sipser–Spielman expander codes and flip
decoding (`Cslib.BitString.ExpanderCode.decode`), and explicit De Morgan circuit synthesis
(`Cslib.Circuits.Synthesis.sum`, `Cslib.Circuits.Synthesis.selected`, and
`Cslib.Circuits.complexity_comp_le`) for each flip-decoding round and message recovery map.

## Main definitions

None (uses `PaperLib.InformationTheory.IsBoundedDistanceDecoder` and
`PaperLib.InformationTheory.HasPolyCircuitDecoder` from
`PaperLib.InformationTheory.Coding.BoundedDistanceDecoder`).

## Main results

Inside `namespace PaperLib.InformationTheory`:
* `exists_rate_third_circuitDecoder_one`: $k = 1$ base-case witness achieving rate $1/3$, relative
  decoding radius $1/3$, and gate complexity at most $5$.
* `not_exists_family_boundedDistanceDecoder_of_half_le`: Plotkin sharpness barrier showing no
  family covering all dimensions $k \ge 1$ can achieve relative decoding radius $\delta \ge 1/2$.
* `exists_asymptotically_good_binary_code_circuit`: unconditional existence of constants
  $0 < \delta < 1 / 2$, $0 < \rho \le 1$, and $p \in \mathbb{N}[X]$ giving for every message
  dimension $k \ge 1$ a binary linear generator matrix $G \in \mathbb{F}_2^{k \times L}$ of rate
  at least $\rho$ and a size-$p(L)$ De Morgan Boolean circuit $\delta$-bounded-distance decoder.
* `exists_asymptotically_good_binary_code_minDist`: corollary upgrading the family so every code
  also satisfies the strict linear minimum-weight and minimum-distance bounds
  $2 \delta L < \mathrm{wt}_H(x G)$ and $2 \delta L < d_{\min}(G.\mathrm{generatedBy})$.

## References

* M. Sipser and D. A. Spielman (1996), "Expander Codes", *IEEE Transactions on Information Theory*
  **42**(6), 1710–1722, doi:10.1109/18.556667.
* V. Guruswami, A. Rudra, and M. Sudan (2025), *Essential Coding Theory*, Ch. 11 & Ch. 18.
* S. Jukna (2012), *Boolean Function Complexity: Advances and Frontiers*, Springer, Ch. 1,
  doi:10.1007/978-3-642-24508-4, ISBN 978-3-642-24507-7.
-/

public section

namespace PaperLib.InformationTheory

open Finset
open scoped Matrix

/-! ### Base Case and Plotkin Sharpness -/

/-- Base-case theorem at message dimension $k = 1$: block length $L = 3$ achieves rate
$1/3 \le k / L$ and a $5$-gate De Morgan Boolean circuit bounded-distance decoder of relative
radius $1/3$. -/
theorem exists_rate_third_circuitDecoder_one :
    ∃ (L : ℕ) (G : Matrix (Fin 1) (Fin L) (ZMod 2))
      (dec : (Fin L → ZMod 2) → (Fin 1 → ZMod 2)),
      1 ≤ L ∧ (1 / 3 : ℝ) * (L : ℝ) ≤ (1 : ℝ) ∧ HasPolyCircuitDecoder G dec (1 / 3) 5 := by
  obtain ⟨G, dec, hdec⟩ := exists_hasPolyCircuitDecoder_three
  exact ⟨3, G, dec, by decide, by norm_num, hdec⟩

/-- Sharpness counterexample: for $\delta \ge 1/2$, no code family covering all message dimensions
$k \ge 1$ can admit $\delta$-bounded-distance decoders (already failing at $k = 2$ by the binary
Plotkin bound). -/
theorem not_exists_family_boundedDistanceDecoder_of_half_le {δ : ℝ} (hδ : (1 : ℝ) / 2 ≤ δ) :
    ¬ ∀ k : ℕ, 1 ≤ k →
        ∃ (L : ℕ) (G : Matrix (Fin k) (Fin L) (ZMod 2))
          (dec : (Fin L → ZMod 2) → (Fin k → ZMod 2)),
          IsBoundedDistanceDecoder G dec δ := by
  intro hfam
  obtain ⟨L, G, dec, hdec⟩ := hfam 2 (by decide)
  exact not_isBoundedDistanceDecoder_half_of_two_le le_rfl G dec hδ hdec

/-! ### Circuit Complexity of Sipser–Spielman Flip Decoding -/

private lemma complexity_iterate_le {n : ℕ} (f : (Fin n → Bool) → Fin n → Bool) (t : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (f^[t]) ≤
      t * Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation f := by
  induction t with
  | zero =>
    have hid : (f^[0]) = fun x ↦ x ∘ id := rfl
    rw [hid, Cslib.Circuits.complexity_wiring, zero_mul]
  | succ t ih =>
    rw [Function.iterate_succ', Nat.succ_mul]
    exact (Cslib.Circuits.complexity_comp_le (f^[t]) f).trans
      (Nat.add_le_add ih le_rfl)

private lemma complexity_bool_matrix_mulVec_le {k L : ℕ} (R : Matrix (Fin k) (Fin L) (ZMod 2)) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (y : Fin L → Bool) (i : Fin k) ↦
        Cslib.BitString.bitEquiv ((R *ᵥ (fun j ↦ Cslib.BitString.bitEquiv.symm (y j))) i)) ≤
      k * (4 * L + 1) := by
  classical
  refine (Cslib.Circuits.complexity_pi_le (fun i y ↦
    Cslib.BitString.bitEquiv ((R *ᵥ (fun j ↦ Cslib.BitString.bitEquiv.symm (y j))) i))).trans ?_
  have hrow : ∀ i : Fin k,
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single fun y : Fin L → Bool ↦
          Cslib.BitString.bitEquiv ((R *ᵥ (fun j ↦ Cslib.BitString.bitEquiv.symm (y j))) i)) ≤
        4 * L + 1 := by
    intro i
    let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L ↦ R i j ≠ 0
    have hfun :
        (fun y : Fin L → Bool ↦
          Cslib.BitString.bitEquiv ((R *ᵥ (fun j ↦ Cslib.BitString.bitEquiv.symm (y j))) i)) =
        fun y : Fin L → Bool ↦ ∑ j ∈ S, y j := by
      funext y
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, RingEquiv.apply_symm_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : R i j ≠ 0 := (Finset.mem_filter.mp hj).2
        have h1 : Cslib.BitString.bitEquiv (R i j) = true := by
          cases hb : Cslib.BitString.bitEquiv (R i j)
          · exfalso
            exact hne (Cslib.BitString.bitEquiv.injective (hb.trans (map_zero _).symm))
          · rfl
        rw [h1]
        cases y j <;> rfl
      · intro j _ hjS
        have hz : R i j = 0 := by
          by_contra hne
          exact hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        rw [hz, map_zero, zero_mul]
    rw [hfun]
    have hsyn :
        Cslib.Circuits.Synthesis Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.inputs L) {fun y : Fin L → Bool ↦ ∑ j ∈ S, y j}
          ((∑ _j ∈ S, (0 + 4)) + 1) :=
      Cslib.Circuits.Synthesis.sum S (fun j y ↦ y j) (fun _ ↦ 0)
        (fun j _ ↦ Cslib.Circuits.Synthesis.of_mem ⟨j, rfl⟩)
    refine hsyn.complexity_le.trans ?_
    simp only [zero_add, Finset.sum_const, smul_eq_mul]
    have hcard : S.card ≤ L := by
      simpa using Finset.card_le_univ S
    omega
  calc
    (∑ i : Fin k, Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single fun y : Fin L → Bool ↦
        Cslib.BitString.bitEquiv ((R *ᵥ (fun j ↦ Cslib.BitString.bitEquiv.symm (y j))) i)))
      ≤ ∑ _i : Fin k, (4 * L + 1) := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = k * (4 * L + 1) := by simp

private lemma complexity_expander_syndrome_le {n m : ℕ} (G : Fin n → Fin m → Prop)
    [∀ i j, Decidable (G i j)] :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.BitString.ExpanderCode.syndrome G) ≤
      m * (4 * n + 1) := by
  refine (Cslib.Circuits.complexity_pi_le
    (fun j x ↦ Cslib.BitString.ExpanderCode.syndrome G x j)).trans ?_
  have hcol : ∀ j : Fin m,
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single fun x : Fin n → Bool ↦
          Cslib.BitString.ExpanderCode.syndrome G x j) ≤ 4 * n + 1 := by
    intro j
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ G i j
    have hfun :
        (fun x : Fin n → Bool ↦ Cslib.BitString.ExpanderCode.syndrome G x j) =
        fun x : Fin n → Bool ↦ ∑ i ∈ S, x i := by
      funext x
      simp only [Cslib.BitString.ExpanderCode.syndrome, Cslib.BitString.ExpanderCode.checkMatrix,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : G i j := (Finset.mem_filter.mp hi).2
        simp only [hij, decide_true]
        cases x i <;> rfl
      · intro i _ hiS
        have hnot : ¬ G i j := fun hij ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)
        simp only [hnot, decide_false]
        cases x i <;> rfl
    rw [hfun]
    have hsyn := Cslib.Circuits.Synthesis.sum (n := n)
      (s := Cslib.Circuits.inputs n) S (fun i x ↦ x i) (fun _ ↦ 0)
      (fun i _ ↦ Cslib.Circuits.Synthesis.of_mem ⟨i, rfl⟩)
    refine hsyn.complexity_le.trans ?_
    simp only [zero_add, Finset.sum_const, smul_eq_mul]
    have hcard : S.card ≤ n := by
      simpa using Finset.card_le_univ S
    omega
  calc
    (∑ j : Fin m, Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single fun x : Fin n → Bool ↦
        Cslib.BitString.ExpanderCode.syndrome G x j))
      ≤ ∑ _j : Fin m, (4 * n + 1) := Finset.sum_le_sum fun j _ ↦ hcol j
    _ = m * (4 * n + 1) := by simp

private def flippableFromSyn {n m : ℕ} (G : Fin n → Fin m → Prop) [∀ i j, Decidable (G i j)]
    (syn : Fin m → Bool) (i : Fin n) : Bool :=
  decide (#({j : Fin m | G i j ∧ syn j = false} : Finset (Fin m)) <
    #({j : Fin m | G i j ∧ syn j = true} : Finset (Fin m)))

private lemma flippableFromSyn_syndrome {n m : ℕ} (G : Fin n → Fin m → Prop)
    [∀ i j, Decidable (G i j)] (x : Fin n → Bool) (i : Fin n) :
    flippableFromSyn G (Cslib.BitString.ExpanderCode.syndrome G x) i =
      decide (Cslib.BitString.ExpanderCode.IsFlippable G x i) := rfl

private lemma complexity_flippableFromSyn_le {n m c : ℕ} (G : Fin n → Fin m → Prop)
    [∀ i j, Decidable (G i j)] (hG : Cslib.Bipartite.IsLeftBounded G c) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (flippableFromSyn G) ≤
      n * (2 ^ c * (2 * c + 2) + 1) := by
  refine (Cslib.Circuits.complexity_pi_le (fun i syn ↦ flippableFromSyn G syn i)).trans ?_
  have hvar : ∀ i : Fin n,
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single fun syn : Fin m → Bool ↦ flippableFromSyn G syn i) ≤
        2 ^ c * (2 * c + 2) + 1 := by
    intro i
    let N : Finset (Fin m) := Finset.univ.bipartiteAbove G i
    have hNle : N.card ≤ c := hG i
    rcases Nat.eq_zero_or_pos N.card with hN0 | hNpos
    · have hempty : N = ∅ := Finset.card_eq_zero.mp hN0
      have hfalse : ∀ syn : Fin m → Bool, flippableFromSyn G syn i = false := by
        intro syn
        have h0 : #({j : Fin m | G i j ∧ syn j = true} : Finset (Fin m)) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ ⟨hij, _⟩
          have hmem : j ∈ N := (Finset.mem_bipartiteAbove G).mpr ⟨Finset.mem_univ j, hij⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty j hmem
        simp [flippableFromSyn, h0]
      exact (Cslib.Circuits.Synthesis.of_forall_eq_const false hfalse).complexity_le.trans
        (by omega)
    · let e : Fin N.card ≃ N := N.equivFin.symm
      obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hNpos
      let wires : Fin c → Fin m := fun r ↦
        if hr : r.1 < N.card then (e ⟨r.1, hr⟩).1 else j₀
      let φ : (Fin c → Bool) → Bool := fun b ↦
        decide (
          (Finset.univ.filter fun r : Fin c ↦ r.1 < N.card ∧ b r = false).card <
          (Finset.univ.filter fun r : Fin c ↦ r.1 < N.card ∧ b r = true).card)
      have heq : (fun syn : Fin m → Bool ↦ flippableFromSyn G syn i) =
          fun syn : Fin m → Bool ↦ φ (syn ∘ wires) := by
        funext syn
        dsimp only [flippableFromSyn, φ, Function.comp_apply]
        congr 1
        have hbij : ∀ val : Bool,
            #({j : Fin m | G i j ∧ syn j = val} : Finset (Fin m)) =
            (Finset.univ.filter fun r : Fin c ↦ r.1 < N.card ∧ syn (wires r) = val).card := by
          intro val
          refine Finset.card_bij
            (fun j hj ↦
              have hjN : j ∈ N :=
                (Finset.mem_bipartiteAbove G).mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
              ⟨(e.symm ⟨j, hjN⟩).1, (e.symm ⟨j, hjN⟩).2.trans_le hNle⟩)
            (fun j hj ↦ ?_)
            (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
            (fun r hr ↦ ?_)
          · have hjN : j ∈ N :=
              (Finset.mem_bipartiteAbove G).mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
            have hlt : (e.symm ⟨j, hjN⟩).1 < N.card := (e.symm ⟨j, hjN⟩).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, ?_⟩
            dsimp only [wires]
            simp only [hlt, ↓reduceDIte]
            have heval : (e ⟨(e.symm ⟨j, hjN⟩).1, hlt⟩).1 = j := by
              simp
            rw [heval]
            exact (Finset.mem_filter.mp hj).2.2
          · have hj₁N : j₁ ∈ N :=
              (Finset.mem_bipartiteAbove G).mpr
                ⟨Finset.mem_univ j₁, (Finset.mem_filter.mp hj₁).2.1⟩
            have hj₂N : j₂ ∈ N :=
              (Finset.mem_bipartiteAbove G).mpr
                ⟨Finset.mem_univ j₂, (Finset.mem_filter.mp hj₂).2.1⟩
            have hfin : e.symm ⟨j₁, hj₁N⟩ = e.symm ⟨j₂, hj₂N⟩ :=
              Fin.ext (by simpa using congrArg Fin.val h)
            exact congrArg Subtype.val (e.symm.injective hfin)
          · have hr' := (Finset.mem_filter.mp hr).2
            have hlt : r.1 < N.card := hr'.1
            let j := (e ⟨r.1, hlt⟩).1
            have hjN : j ∈ N := (e ⟨r.1, hlt⟩).2
            have hij : G i j := ((Finset.mem_bipartiteAbove G).mp hjN).2
            have hw : wires r = j := by simp [wires, hlt, j]
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hw ▸ hr'.2⟩, ?_⟩
            apply Fin.ext
            simp [j]
        rw [hbij false, hbij true]
      rw [heq]
      exact (Cslib.Circuits.Synthesis.selected wires φ).complexity_le
  calc
    (∑ i : Fin n, Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single fun syn : Fin m → Bool ↦ flippableFromSyn G syn i))
      ≤ ∑ _i : Fin n, (2 ^ c * (2 * c + 2) + 1) := Finset.sum_le_sum fun i _ ↦ hvar i
    _ = n * (2 ^ c * (2 * c + 2) + 1) := by simp

private def applyFirstFlip {n : ℕ} (xf : Fin (n + n) → Bool) (i : Fin n) : Bool :=
  let x : Fin n → Bool := fun j ↦ xf (Fin.castAdd n j)
  let fl : Fin n → Bool := fun j ↦ xf (Fin.natAdd n j)
  x i ^^ (fl i && !decide (∃ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1), fl j = true))

private lemma complexity_applyFirstFlip_le (n : ℕ) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (applyFirstFlip (n := n)) ≤
      n * (n + 7) := by
  refine (Cslib.Circuits.complexity_pi_le (fun i xf ↦ applyFirstFlip xf i)).trans ?_
  have hi : ∀ i : Fin n,
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single fun xf : Fin (n + n) → Bool ↦ applyFirstFlip xf i) ≤ n + 7 := by
    intro i
    let prev : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < i.1
    have hcard : prev.card ≤ n := by
      simpa using Finset.card_le_univ prev
    obtain ⟨g, hg_iff, hg_syn⟩ := Cslib.Circuits.Synthesis.exists_exists_mem
      (s := Cslib.Circuits.inputs (n + n)) prev
      (fun j (xf : Fin (n + n) → Bool) ↦ xf (Fin.natAdd n j))
      (c := 0) (m := n) hcard
      (fun j _ ↦ Cslib.Circuits.Synthesis.of_mem ⟨Fin.natAdd n j, rfl⟩)
    have hg_eq : g = fun xf : Fin (n + n) → Bool ↦
        decide (∃ j ∈ prev, xf (Fin.natAdd n j) = true) := by
      funext xf
      rw [Bool.eq_iff_iff, hg_iff, decide_eq_true_iff]
    have hg_le :
        Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
          (Cslib.Circuits.single fun xf : Fin (n + n) → Bool ↦
            decide (∃ j ∈ prev, xf (Fin.natAdd n j) = true)) ≤ n + 1 := by
      rw [← hg_eq]
      exact hg_syn.complexity_le.trans (by omega)
    have hnot_le := Cslib.Circuits.Boolean.complexity_not_le
      (fun xf : Fin (n + n) → Bool ↦ decide (∃ j ∈ prev, xf (Fin.natAdd n j) = true))
    have hand_le := Cslib.Circuits.Boolean.complexity_and_le
      (fun xf : Fin (n + n) → Bool ↦ xf (Fin.natAdd n i))
      (fun xf : Fin (n + n) → Bool ↦ !decide (∃ j ∈ prev, xf (Fin.natAdd n j) = true))
    have hxor_le := Cslib.Circuits.Boolean.complexity_xor_le
      (fun xf : Fin (n + n) → Bool ↦ xf (Fin.castAdd n i))
      (fun xf : Fin (n + n) → Bool ↦
        xf (Fin.natAdd n i) && !decide (∃ j ∈ prev, xf (Fin.natAdd n j) = true))
    have hp1 := Cslib.Circuits.complexity_single_proj
      (I := Cslib.Circuits.Boolean.interpretation) (Fin.castAdd n i)
    have hp2 := Cslib.Circuits.complexity_single_proj
      (I := Cslib.Circuits.Boolean.interpretation) (Fin.natAdd n i)
    change Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single fun xf : Fin (n + n) → Bool ↦
        xf (Fin.castAdd n i) ^^
          (xf (Fin.natAdd n i) && !decide (∃ j ∈ prev, xf (Fin.natAdd n j) = true))) ≤ n + 7
    omega
  calc
    (∑ i : Fin n, Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single fun xf : Fin (n + n) → Bool ↦ applyFirstFlip xf i))
      ≤ ∑ _i : Fin n, (n + 7) := Finset.sum_le_sum fun i _ ↦ hi i
    _ = n * (n + 7) := by simp

private def flipStep {n m : ℕ} (G : Fin n → Fin m → Prop) [∀ i j, Decidable (G i j)]
    (x : Fin n → Bool) : Fin n → Bool :=
  match Cslib.BitString.ExpanderCode.firstFlippable G (List.finRange n) x with
  | none => x
  | some i => Cslib.BitString.flipOn {i} x

private lemma decode_eq_iterate_flipStep {n m : ℕ} (G : Fin n → Fin m → Prop)
    [∀ i j, Decidable (G i j)] (t : ℕ) :
    Cslib.BitString.ExpanderCode.decode
      (Cslib.BitString.ExpanderCode.firstFlippable G (List.finRange n)) t =
      (flipStep G)^[t] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    rw [Function.iterate_succ_apply]
    simp only [Cslib.BitString.ExpanderCode.decode, flipStep]
    cases h : Cslib.BitString.ExpanderCode.firstFlippable G (List.finRange n) x with
    | none =>
      have hfix : ∀ s, (flipStep G)^[s] x = x := by
        intro s
        induction s with
        | zero => rfl
        | succ s ihs =>
          rw [Function.iterate_succ_apply, flipStep, h, ihs]
      exact (hfix t).symm
    | some i =>
      exact congrFun ih (Cslib.BitString.flipOn {i} x)

private lemma flipStep_eq_applyFirstFlip {n m : ℕ} (G : Fin n → Fin m → Prop)
    [∀ i j, Decidable (G i j)] (x : Fin n → Bool) :
    flipStep G x = applyFirstFlip (Fin.append x
      (flippableFromSyn G (Cslib.BitString.ExpanderCode.syndrome G x))) := by
  funext i
  dsimp only [applyFirstFlip]
  simp only [Fin.append_left, Fin.append_right, flippableFromSyn_syndrome]
  simp only [flipStep, Cslib.BitString.ExpanderCode.firstFlippable]
  cases h : (List.finRange n).find?
      (fun j ↦ decide (Cslib.BitString.ExpanderCode.IsFlippable G x j)) with
  | none =>
    have hnone : ∀ j : Fin n, ¬ Cslib.BitString.ExpanderCode.IsFlippable G x j := by
      intro j hj
      have := List.find?_eq_none.mp h j (List.mem_finRange j)
      simp [hj] at this
    simp [hnone i]
  | some i₀ =>
    have hi₀_fl : Cslib.BitString.ExpanderCode.IsFlippable G x i₀ := by
      simpa using List.find?_some h
    have hmin : ∀ j : Fin n, j.1 < i₀.1 → ¬ Cslib.BitString.ExpanderCode.IsFlippable G x j := by
      intro j hjlt hfl
      obtain ⟨_, l₁, l₂, heq_list, hbefore⟩ := List.find?_eq_some_iff_append.mp h
      have hidx_len : l₁.length = i₀.1 := by
        have hlen := congrArg List.length heq_list
        simp only [List.length_finRange, List.length_append, List.length_cons] at hlen
        have hget : (List.finRange n)[l₁.length]'(by rw [List.length_finRange]; omega) = i₀ := by
          simp [heq_list]
        simpa [List.getElem_finRange] using congrArg Fin.val hget
      have hj_in_l1 : j ∈ l₁ := by
        have hlt_l1 : j.1 < l₁.length := by omega
        have hj_lt : j.1 < (List.finRange n).length := by rw [List.length_finRange]; exact j.2
        have hget : (List.finRange n)[j.1]'hj_lt = l₁[j.1]'hlt_l1 := by
          have := congrArg (fun l : List (Fin n) ↦ l[j.1]?) heq_list
          rw [List.getElem?_eq_getElem hj_lt, List.getElem?_append_left hlt_l1,
            List.getElem?_eq_getElem hlt_l1] at this
          exact Option.some.inj this
        have hj_eq : l₁[j.1]'hlt_l1 = j := by
          rw [← hget]
          exact Fin.ext (by simp)
        rw [← hj_eq]
        exact List.getElem_mem hlt_l1
      have hnot := hbefore j hj_in_l1
      simp [hfl] at hnot
    dsimp only
    rw [Cslib.BitString.flipOn_singleton_eq_add_single, Pi.add_apply, Bool.add_eq_xor]
    by_cases heq : i = i₀
    · subst heq
      have hno_prev :
          decide (∃ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
            decide (Cslib.BitString.ExpanderCode.IsFlippable G x j) = true) = false := by
        refine decide_eq_false ?_
        rintro ⟨j, hj, hfl⟩
        exact hmin j (Finset.mem_filter.mp hj).2 (decide_eq_true_eq.mp hfl)
      rw [Pi.single_eq_same, decide_eq_true hi₀_fl, hno_prev]
      rfl
    · rw [Pi.single_eq_of_ne heq]
      have hright_false :
          (decide (Cslib.BitString.ExpanderCode.IsFlippable G x i) &&
            !decide (∃ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
              decide (Cslib.BitString.ExpanderCode.IsFlippable G x j) = true)) = false := by
        by_cases hlt : i.1 < i₀.1
        · rw [decide_eq_false (hmin i hlt)]
          rfl
        · have hgt : i₀.1 < i.1 := lt_of_le_of_ne (Nat.not_lt.mp hlt)
            (fun h ↦ heq (Fin.ext h.symm))
          have hany :
              decide (∃ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < i.1),
                decide (Cslib.BitString.ExpanderCode.IsFlippable G x j) = true) = true :=
            decide_eq_true
              ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hgt⟩, decide_eq_true hi₀_fl⟩
          rw [hany]
          simp
      rw [hright_false]
      rfl

private lemma complexity_flipStep_le {n m c : ℕ} (G : Fin n → Fin m → Prop)
    [∀ i j, Decidable (G i j)] (hG : Cslib.Bipartite.IsLeftBounded G c) :
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation (flipStep G) ≤
      m * (4 * n + 1) + n * (2 ^ c * (2 * c + 2) + 1) + n * (n + 7) := by
  have hcomp : flipStep G =
      applyFirstFlip ∘ fun x ↦ Fin.append x
        ((flippableFromSyn G ∘ Cslib.BitString.ExpanderCode.syndrome G) x) := by
    funext x
    exact flipStep_eq_applyFirstFlip G x
  rw [hcomp]
  have h1 := Cslib.Circuits.complexity_comp_le
    (I := Cslib.Circuits.Boolean.interpretation)
    (fun x : Fin n → Bool ↦
      Fin.append x ((flippableFromSyn G ∘ Cslib.BitString.ExpanderCode.syndrome G) x))
    applyFirstFlip
  have h2 := Cslib.Circuits.complexity_append_le
    (I := Cslib.Circuits.Boolean.interpretation)
    (fun x : Fin n → Bool ↦ x ∘ id)
    (flippableFromSyn G ∘ Cslib.BitString.ExpanderCode.syndrome G)
  have h3 := Cslib.Circuits.complexity_comp_le
    (I := Cslib.Circuits.Boolean.interpretation)
    (Cslib.BitString.ExpanderCode.syndrome G) (flippableFromSyn G)
  have h4 := complexity_expander_syndrome_le G
  have h5 := complexity_flippableFromSyn_le G hG
  have h6 := complexity_applyFirstFlip_le n
  have h0 : Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun x : Fin n → Bool ↦ x ∘ id) = 0 := Cslib.Circuits.complexity_wiring id
  change Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
    (fun x : Fin n → Bool ↦
      Fin.append x ((flippableFromSyn G ∘ Cslib.BitString.ExpanderCode.syndrome G) x)) ≤ _ at h2
  omega

/-! ### Unbalanced Lossless Bipartite Vertex Expanders via Finite Counting -/

private lemma one_add_inv_pow_le_three {k : ℕ} (hk : 1 ≤ k) :
    (1 + 1 / (k : ℝ)) ^ k ≤ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (k : ℝ))]
  have h2 : (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (Real.exp (1 / (k : ℝ))) ^ k = Real.exp 1 := by
    rw [← Real.exp_nat_mul, mul_one_div_cancel (ne_of_gt hk_pos)]
  exact h2.trans (h3.trans_le (le_of_lt Real.exp_one_lt_three))

private lemma pow_le_factorial_mul_three_pow (k : ℕ) :
    (k : ℝ) ^ k ≤ (k.factorial : ℝ) * (3 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num [Nat.factorial_succ]
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hstep : ((k : ℝ) + 1) ^ k ≤ 3 * (k : ℝ) ^ k := by
        calc
          ((k : ℝ) + 1) ^ k = ((1 + 1 / (k : ℝ)) * (k : ℝ)) ^ k := by
            congr 1
            rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hk_pos)]
          _ = (1 + 1 / (k : ℝ)) ^ k * (k : ℝ) ^ k := mul_pow _ _ _
          _ ≤ 3 * (k : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right (one_add_inv_pow_le_three hk) (by positivity)
      calc
        ((k + 1 : ℕ) : ℝ) ^ (k + 1)
            = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by push_cast; rw [pow_succ']
        _ ≤ ((k : ℝ) + 1) * (3 * (k : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ ≤ ((k : ℝ) + 1) * (3 * ((k.factorial : ℝ) * (3 : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ih (by norm_num)) (by positivity)
        _ = (((k + 1) * k.factorial : ℕ) : ℝ) * (3 : ℝ) ^ (k + 1) := by
            push_cast; rw [pow_succ']; ring
        _ = ((k + 1).factorial : ℝ) * (3 : ℝ) ^ (k + 1) := by rw [Nat.factorial_succ]

private lemma choose_le_three_mul_div_pow (n s : ℕ) (hs : 1 ≤ s) :
    (Nat.choose n s : ℝ) ≤ (3 * (n : ℝ) / (s : ℝ)) ^ s := by
  have hnat : Nat.choose n s * s.factorial ≤ n ^ s := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact n.descFactorial_le_pow s
  have hreal : (Nat.choose n s : ℝ) * (s.factorial : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast hnat
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hmul : (Nat.choose n s : ℝ) * (s : ℝ) ^ s ≤ (3 * (n : ℝ)) ^ s := by
    calc
      (Nat.choose n s : ℝ) * (s : ℝ) ^ s
          ≤ (Nat.choose n s : ℝ) * ((s.factorial : ℝ) * (3 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left (pow_le_factorial_mul_three_pow s) (Nat.cast_nonneg _)
      _ = ((Nat.choose n s : ℝ) * (s.factorial : ℝ)) * (3 : ℝ) ^ s := by ring
      _ ≤ (n : ℝ) ^ s * (3 : ℝ) ^ s := mul_le_mul_of_nonneg_right hreal (by positivity)
      _ = (3 * (n : ℝ)) ^ s := by rw [← mul_pow]; ring
  rw [div_pow, le_div_iff₀ (by positivity)]
  exact hmul

private lemma descFactorial_mul_pow_le {r m d : ℕ} (hdr : d ≤ r) (hrm : r ≤ m) :
    r.descFactorial d * m ^ d ≤ r ^ d * m.descFactorial d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hdr' : d ≤ r := Nat.le_of_succ_le hdr
    have hdm' : d ≤ m := hdr'.trans hrm
    have hstep : (r - d) * m ≤ r * (m - d) := by
      have h1 : (r - d) * m + d * m = r * m := by rw [← Nat.add_mul, Nat.sub_add_cancel hdr']
      have h2 : r * (m - d) + r * d = r * m := by rw [← Nat.mul_add, Nat.sub_add_cancel hdm']
      have h3 : r * d ≤ d * m := by rw [Nat.mul_comm d m]; exact Nat.mul_le_mul_right d hrm
      omega
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ' m d, pow_succ' r d]
    calc
      (r - d) * r.descFactorial d * (m * m ^ d)
          = ((r - d) * m) * (r.descFactorial d * m ^ d) := by ring
      _ ≤ (r * (m - d)) * (r ^ d * m.descFactorial d) := Nat.mul_le_mul hstep (ih hdr')
      _ = r * r ^ d * ((m - d) * m.descFactorial d) := by ring

private lemma choose_mul_pow_le_pow_mul_choose {r m d : ℕ} (hrm : r ≤ m) :
    Nat.choose r d * m ^ d ≤ r ^ d * Nat.choose m d := by
  rcases lt_or_ge r d with hrd | hdr
  · rw [Nat.choose_eq_zero_of_lt hrd, zero_mul]
    exact Nat.zero_le _
  · refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos d)
    calc
      d.factorial * (Nat.choose r d * m ^ d)
          = (d.factorial * Nat.choose r d) * m ^ d := by ring
      _ = r.descFactorial d * m ^ d := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ r ^ d * m.descFactorial d := descFactorial_mul_pow_le hdr hrm
      _ = r ^ d * (d.factorial * Nat.choose m d) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = d.factorial * (r ^ d * Nat.choose m d) := by ring

private abbrev ExpConfig (n m d : ℕ) : Type :=
  Fin n → ↥((Finset.univ : Finset (Fin m)).powersetCard d)

private lemma card_expConfig (n m d : ℕ) :
    Fintype.card (ExpConfig n m d) = (Nat.choose m d) ^ n := by
  rw [Fintype.card_fun, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

private abbrev adjOf {n m d : ℕ} (f : ExpConfig n m d) : Fin n → Fin m → Prop :=
  fun u v ↦ v ∈ (f u).1

private lemma adjOf_isLeftBounded {n m d : ℕ} (f : ExpConfig n m d) :
    Cslib.Bipartite.IsLeftBounded (adjOf f) d := by
  intro u
  have heq : (Finset.univ : Finset (Fin m)).bipartiteAbove (adjOf f) u = (f u).1 := by
    ext v
    simp [Finset.mem_bipartiteAbove, adjOf]
  rw [heq, (Finset.mem_powersetCard.mp (f u).2).2]

private lemma exists_superset_card_eq {m r : ℕ} (A : Finset (Fin m)) (hAr : #A ≤ r)
    (hrm : r ≤ m) :
    ∃ T : Finset (Fin m), A ⊆ T ∧ #T = r := by
  have hdiff : r - #A ≤ #(Finset.univ \ A) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun x hxA hxB ↦ (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
  refine ⟨A ∪ B, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hBcard]
  omega

private noncomputable def badForST (n m d : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) :
    Finset (ExpConfig n m d) := by
  classical
  exact Finset.univ.filter (fun f ↦ ∀ u ∈ S, (f u).1 ⊆ T)

private lemma card_badForST (n m d : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) :
    #(badForST n m d S T) = (Nat.choose (#T) d) ^ (#S) * (Nat.choose m d) ^ (n - #S) := by
  classical
  let Um := (Finset.univ : Finset (Fin m)).powersetCard d
  let UT := T.powersetCard d
  let e : ↥(badForST n m d S T) ≃ (↥S → ↥UT) × (↥(Finset.univ \ S) → ↥Um) :=
    { toFun := fun x ↦
        (fun u ↦ ⟨(x.1 u.1).1, Finset.mem_powersetCard.mpr
          ⟨(Finset.mem_filter.mp x.2).2 u.1 u.2, (Finset.mem_powersetCard.mp (x.1 u.1).2).2⟩⟩,
         fun u ↦ x.1 u.1)
      invFun := fun p ↦
        ⟨fun u ↦
          if hu : u ∈ S then
            ⟨(p.1 ⟨u, hu⟩).1, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp (p.1 ⟨u, hu⟩).2).2⟩⟩
          else
            p.2 ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu ↦ by
           dsimp only; split_ifs
           exact (Finset.mem_powersetCard.mp (p.1 ⟨u, hu⟩).2).1⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; funext u; dsimp only
        split_ifs with hu
        · exact Subtype.ext rfl
        · rfl
      right_inv := fun p ↦ by
        rcases p with ⟨g, h⟩
        apply Prod.ext
        · funext ⟨u, hu⟩; apply Subtype.ext; dsimp only; split_ifs; rfl
        · funext ⟨u, hu⟩
          have hu' : u ∉ S := (Finset.mem_sdiff.mp hu).2
          dsimp only; split_ifs; rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

private lemma sum_Icc_half_pow_lt_one (K : ℕ) :
    ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s < 1 := by
  have hle : ∀ N : ℕ, ∑ s ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ s ≤ 1 - (1 / 2 : ℝ) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : N + 1 ∉ Finset.Icc 1 N := by simp
      rw [hIcc, Finset.sum_insert hnotMem]
      have hpow : (1 / 2 : ℝ) ^ (N + 1) = (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) := pow_succ _ N
      linarith
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
  linarith [hle K]

private lemma badTerm_le_half_pow {n m d s : ℕ} {β δ : ℝ}
    (hβ0 : 0 < β) (hd8 : 8 ≤ d) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hsn_delta : (s : ℝ) ≤ δ * (n : ℝ)) (hm_low : (β / 2) * (n : ℝ) < (m : ℝ))
    (hrm : (d - 2) * s ≤ m) (hδ_pos : 0 < δ)
    (hδ_eq : δ = β ^ 2 / (8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2)) :
    ((Nat.choose n s *
        (Nat.choose m ((d - 2) * s) *
          ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ s * ((Nat.choose m d : ℝ) ^ n) := by
  let r : ℕ := (d - 2) * s
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hs1.trans hsn)
  have hm_pos : (0 : ℝ) < (m : ℝ) := (by positivity : (0 : ℝ) < (β / 2) * (n : ℝ)).trans hm_low
  have hr1 : 1 ≤ r := Nat.mul_pos (by omega) hs1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hchoose_rd_le : (Nat.choose r d : ℝ) ≤ ((r : ℝ) / (m : ℝ)) ^ d * (Nat.choose m d : ℝ) := by
    have hnat : (Nat.choose r d : ℝ) * (m : ℝ) ^ d ≤ (r : ℝ) ^ d * (Nat.choose m d : ℝ) := by
      exact_mod_cast choose_mul_pow_le_pow_mul_choose hrm
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact hnat
  have hchoose_rd_pow :
      (Nat.choose r d : ℝ) ^ s ≤ ((r : ℝ) / (m : ℝ)) ^ (d * s) * (Nat.choose m d : ℝ) ^ s := by
    calc
      (Nat.choose r d : ℝ) ^ s
          ≤ (((r : ℝ) / (m : ℝ)) ^ d * (Nat.choose m d : ℝ)) ^ s :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hchoose_rd_le s
      _ = ((r : ℝ) / (m : ℝ)) ^ (d * s) * (Nat.choose m d : ℝ) ^ s := by
            rw [mul_pow, ← pow_mul]
  have hds_eq : d * s = r + 2 * s := by
    dsimp only [r]
    have hd_split : d = (d - 2) + 2 := by omega
    calc
      d * s = ((d - 2) + 2) * s := by rw [← hd_split]
      _ = (d - 2) * s + 2 * s := by ring
  let base : ℝ := (3 * (n : ℝ) / (s : ℝ)) * (3 : ℝ) ^ (d - 2) * ((r : ℝ) / (m : ℝ)) ^ 2
  have hprod_le_base :
      (Nat.choose n s : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose r d : ℝ) ^ s ≤
        base ^ s * (Nat.choose m d : ℝ) ^ s := by
    have h12 :
        (Nat.choose n s : ℝ) * (Nat.choose m r : ℝ) ≤
          (3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (m : ℝ) / (r : ℝ)) ^ r :=
      mul_le_mul (choose_le_three_mul_div_pow n s hs1) (choose_le_three_mul_div_pow m r hr1)
        (Nat.cast_nonneg _) (by positivity)
    have h123 :
        (Nat.choose n s : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose r d : ℝ) ^ s ≤
          ((3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (m : ℝ) / (r : ℝ)) ^ r) *
            (((r : ℝ) / (m : ℝ)) ^ (d * s) * (Nat.choose m d : ℝ) ^ s) :=
      mul_le_mul h12 hchoose_rd_pow (by positivity) (by positivity)
    have hcancel : (3 * (m : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) / (m : ℝ)) ^ r = (3 : ℝ) ^ r := by
      rw [← mul_pow]; congr 1; field_simp
    have hrearr :
        ((3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (m : ℝ) / (r : ℝ)) ^ r) *
          (((r : ℝ) / (m : ℝ)) ^ (d * s) * (Nat.choose m d : ℝ) ^ s) =
        base ^ s * (Nat.choose m d : ℝ) ^ s := by
      rw [hds_eq, pow_add ((r : ℝ) / (m : ℝ)) r (2 * s)]
      calc
        ((3 * (n : ℝ) / (s : ℝ)) ^ s * (3 * (m : ℝ) / (r : ℝ)) ^ r) *
            (((r : ℝ) / (m : ℝ)) ^ r * ((r : ℝ) / (m : ℝ)) ^ (2 * s) *
              (Nat.choose m d : ℝ) ^ s)
            = (3 * (n : ℝ) / (s : ℝ)) ^ s *
                ((3 * (m : ℝ) / (r : ℝ)) ^ r * ((r : ℝ) / (m : ℝ)) ^ r) *
                ((r : ℝ) / (m : ℝ)) ^ (2 * s) * (Nat.choose m d : ℝ) ^ s := by ring
        _ = (3 * (n : ℝ) / (s : ℝ)) ^ s * (3 : ℝ) ^ r *
              ((r : ℝ) / (m : ℝ)) ^ (2 * s) * (Nat.choose m d : ℝ) ^ s := by rw [hcancel]
        _ = (3 * (n : ℝ) / (s : ℝ)) ^ s * ((3 : ℝ) ^ (d - 2)) ^ s *
              (((r : ℝ) / (m : ℝ)) ^ 2) ^ s * (Nat.choose m d : ℝ) ^ s := by
              dsimp only [r]
              rw [pow_mul (3 : ℝ) (d - 2) s, pow_mul ((r : ℝ) / (m : ℝ)) 2 s]
        _ = base ^ s * (Nat.choose m d : ℝ) ^ s := by
              dsimp only [base]; rw [← mul_pow, ← mul_pow]
    exact h123.trans_eq hrearr
  have hbase_le : base ≤ 1 / 2 := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow3 : 3 * (3 : ℝ) ^ (d - 2) = (3 : ℝ) ^ (d - 1) := by
      have hd_sub : d - 1 = (d - 2) + 1 := by omega
      rw [hd_sub, pow_succ']
    have hbase_eq :
        base = (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2 *
          ((s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2) := by
      dsimp only [base, r]; rw [Nat.cast_mul, ← hpow3]; field_simp
    have hnum : (s : ℝ) * (n : ℝ) ≤ δ * (n : ℝ) ^ 2 := by
      calc
        (s : ℝ) * (n : ℝ) ≤ (δ * (n : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsn_delta (Nat.cast_nonneg n)
        _ = δ * (n : ℝ) ^ 2 := by ring
    have hden : (β ^ 2 / 4) * (n : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hsq : ((β / 2) * (n : ℝ)) ^ 2 ≤ (m : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hm_low) 2
      linarith [show ((β / 2) * (n : ℝ)) ^ 2 = (β ^ 2 / 4) * (n : ℝ) ^ 2 by ring]
    have hfrac : (s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2 ≤ 4 * δ / β ^ 2 := by
      calc
        (s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2
            ≤ (δ * (n : ℝ) ^ 2) / (m : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (δ * (n : ℝ) ^ 2) / ((β ^ 2 / 4) * (n : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 4 * δ / β ^ 2 := by field_simp
    rw [hbase_eq]
    calc
      (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2 * ((s : ℝ) * (n : ℝ) / (m : ℝ) ^ 2)
          ≤ (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2 * (4 * δ / β ^ 2) :=
            mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 1 / 2 := by rw [hδ_eq]; field_simp; ring
  have hbase_pow : base ^ s ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase_le s
  have hpow_n :
      (Nat.choose m d : ℝ) ^ n = (Nat.choose m d : ℝ) ^ s * (Nat.choose m d : ℝ) ^ (n - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsn]
  push_cast
  rw [hpow_n]
  calc
    (Nat.choose n s : ℝ) *
        ((Nat.choose m ((d - 2) * s) : ℝ) *
          ((Nat.choose ((d - 2) * s) d : ℝ) ^ s * (Nat.choose m d : ℝ) ^ (n - s)))
        = ((Nat.choose n s : ℝ) * (Nat.choose m r : ℝ) * (Nat.choose r d : ℝ) ^ s) *
            (Nat.choose m d : ℝ) ^ (n - s) := by dsimp only [r]; ring
    _ ≤ (base ^ s * (Nat.choose m d : ℝ) ^ s) * (Nat.choose m d : ℝ) ^ (n - s) :=
          mul_le_mul_of_nonneg_right hprod_le_base (by positivity)
    _ ≤ ((1 / 2 : ℝ) ^ s * (Nat.choose m d : ℝ) ^ s) * (Nat.choose m d : ℝ) ^ (n - s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbase_pow (by positivity)) (by positivity)
    _ = (1 / 2 : ℝ) ^ s * ((Nat.choose m d : ℝ) ^ s * (Nat.choose m d : ℝ) ^ (n - s)) := by ring

private lemma exists_vertexExpander_half {k : ℕ} (hk : 16 ≤ k) :
    ∃ f : ExpConfig (2 * k) k 16,
      Cslib.Bipartite.IsLeftBounded (adjOf f) 16 ∧
      Cslib.Bipartite.IsVertexExpander (adjOf f)
        ⌊((1 / 2 : ℝ) ^ 2 / (8 * (3 : ℝ) ^ 15 * (14 : ℝ) ^ 2)) * ((2 * k : ℕ) : ℝ)⌋₊ 14 := by
  classical
  let n : ℕ := 2 * k
  let m : ℕ := k
  let d : ℕ := 16
  let β : ℝ := 1 / 2
  let δ : ℝ := β ^ 2 / (8 * (3 : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) ^ 2)
  let K : ℕ := ⌊δ * (n : ℝ)⌋₊
  have hβ0 : 0 < β := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by norm_num [δ, β, d]
  have hm_low : (β / 2) * (n : ℝ) < (m : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [β, n, m]; push_cast; linarith
  have hδm : ((d - 2 : ℕ) : ℝ) * (δ * (n : ℝ)) ≤ (m : ℝ) := by
    have hcoeff : ((d - 2 : ℕ) : ℝ) * δ * 2 ≤ 1 := by norm_num [δ, β, d]
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hne : (n : ℝ) = 2 * (k : ℝ) := by dsimp only [n]; push_cast; ring
    rw [hne]
    nlinarith
  have hKm : (d - 2) * K ≤ m := by
    have hreal : (((d - 2) * K : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)).trans
        hδm
    exact Nat.cast_le.mp hreal
  by_contra hno
  push Not at hno
  have hall_bad : ∀ f : ExpConfig n m d,
      ¬ Cslib.Bipartite.IsVertexExpander (adjOf f) K ((d - 2 : ℕ) : ℝ) := fun f ↦ by
    have hd2 : ((d - 2 : ℕ) : ℝ) = 14 := by norm_num [d]
    rw [hd2]
    exact hno f (adjOf_isLeftBounded f)
  have hcover : (Finset.univ : Finset (ExpConfig n m d)) ⊆
      (Finset.Icc 1 K).biUnion fun s ↦
        ((Finset.univ : Finset (Fin n)).powersetCard s).biUnion fun S ↦
          ((Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s)).biUnion fun T ↦
            badForST n m d S T := by
    intro f _
    have hnot := hall_bad f
    unfold Cslib.Bipartite.IsVertexExpander at hnot
    push Not at hnot
    obtain ⟨S, hSK, hNlt⟩ := hnot
    have hNlt_nat : #(Cslib.Bipartite.neighbors (adjOf f) S) < (d - 2) * #S := by
      have hcast : (#(Cslib.Bipartite.neighbors (adjOf f) S) : ℝ) < (((d - 2) * #S : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact hNlt
      exact Nat.cast_lt.mp hcast
    have hs1 : 1 ≤ #S := by
      by_contra h0
      have hSz : #S = 0 := by omega
      rw [hSz, Nat.mul_zero] at hNlt_nat
      omega
    have hrm : (d - 2) * #S ≤ m := (Nat.mul_le_mul_left (d - 2) hSK).trans hKm
    obtain ⟨T, hNT, hTcard⟩ :=
      exists_superset_card_eq (Cslib.Bipartite.neighbors (adjOf f) S) (le_of_lt hNlt_nat) hrm
    refine Finset.mem_biUnion.mpr ⟨#S, Finset.mem_Icc.mpr ⟨hs1, hSK⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨T,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun u hu v hv ↦
      hNT (Cslib.Bipartite.mem_neighbors.mpr ⟨u, hu, hv⟩)⟩
  have hnat_raw :
      (Nat.choose m d) ^ n ≤
        ∑ s ∈ Finset.Icc 1 K,
          Nat.choose n s *
            (Nat.choose m ((d - 2) * s) *
              ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) := by
    calc
      (Nat.choose m d) ^ n = #(Finset.univ : Finset (ExpConfig n m d)) := by
        rw [Finset.card_univ, card_expConfig]
      _ ≤ _ := by
        refine (Finset.card_le_card hcover).trans ?_
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ ↦ ?_)
        refine Finset.card_biUnion_le.trans ?_
        have hS_term : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            #(((Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s)).biUnion
              (fun T ↦ badForST n m d S T)) ≤
            Nat.choose m ((d - 2) * s) *
              ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s)) := by
          intro S hS
          have hScard : #S = s := (Finset.mem_powersetCard.mp hS).2
          refine Finset.card_biUnion_le.trans_eq ?_
          calc
            ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s), #(badForST n m d S T)
                = ∑ _T ∈ (Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s),
                    ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s)) := by
                  refine Finset.sum_congr rfl fun T hT ↦ ?_
                  rw [card_badForST, hScard, (Finset.mem_powersetCard.mp hT).2]
            _ = Nat.choose m ((d - 2) * s) *
                  ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s)) := by
                  rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
                    Finset.card_univ, Fintype.card_fin]
        calc
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              #(((Finset.univ : Finset (Fin m)).powersetCard ((d - 2) * s)).biUnion
                (fun T ↦ badForST n m d S T))
              ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
                  (Nat.choose m ((d - 2) * s) *
                    ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) :=
                Finset.sum_le_sum hS_term
          _ = Nat.choose n s *
                (Nat.choose m ((d - 2) * s) *
                  ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard,
                  Finset.card_univ, Fintype.card_fin]
  have hsum_le :
      ((Nat.choose m d : ℝ) ^ n) ≤
        ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s * ((Nat.choose m d : ℝ) ^ n) := by
    have hnat :
        ((Nat.choose m d : ℝ) ^ n) ≤
          ((∑ s ∈ Finset.Icc 1 K,
            Nat.choose n s *
              (Nat.choose m ((d - 2) * s) *
                ((Nat.choose ((d - 2) * s) d) ^ s * (Nat.choose m d) ^ (n - s))) : ℕ) : ℝ) := by
      exact_mod_cast hnat_raw
    rw [Nat.cast_sum] at hnat
    refine hnat.trans (Finset.sum_le_sum fun s hs ↦ ?_)
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hsK : s ≤ K := (Finset.mem_Icc.mp hs).2
    have hsn_delta : (s : ℝ) ≤ δ * (n : ℝ) :=
      (Nat.cast_le.mpr hsK).trans (Nat.floor_le (by positivity))
    have hsn : s ≤ n := by
      have hsn_real : (s : ℝ) ≤ (n : ℝ) := by nlinarith
      exact Nat.cast_le.mp hsn_real
    have hrm : (d - 2) * s ≤ m := (Nat.mul_le_mul_left (d - 2) hsK).trans hKm
    exact badTerm_le_half_pow hβ0 (by omega) hs1 hsn hsn_delta hm_low hrm hδ_pos rfl
  have hchoose_md_pos : (0 : ℝ) < (Nat.choose m d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hΩ_pos : (0 : ℝ) < (Nat.choose m d : ℝ) ^ n := by positivity
  have hlt : ((Nat.choose m d : ℝ) ^ n) < (Nat.choose m d : ℝ) ^ n := by
    calc
      (Nat.choose m d : ℝ) ^ n
          ≤ ∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s * ((Nat.choose m d : ℝ) ^ n) := hsum_le
      _ = (∑ s ∈ Finset.Icc 1 K, (1 / 2 : ℝ) ^ s) * ((Nat.choose m d : ℝ) ^ n) := by
            rw [← Finset.sum_mul]
      _ < 1 * ((Nat.choose m d : ℝ) ^ n) :=
            mul_lt_mul_of_pos_right (sum_Icc_half_pow_lt_one K) hΩ_pos
      _ = (Nat.choose m d : ℝ) ^ n := one_mul _
  exact lt_irrefl _ hlt

/-! ### Unconditional Existence of Asymptotically Good Circuit-Decoded Binary Linear Codes -/

/-- **Unconditional Existence of Asymptotically Good Binary Linear Codes with Polynomial-Size
Circuit Decoders** (via Sipser–Spielman expander codes, lossless bipartite vertex expanders, and
flip decoding under standard Lean axioms):

There exist constants $0 < \delta < 1 / 2$, $0 < \rho \le 1$, and a polynomial $p \in \mathbb{N}[X]$
such that for every message dimension $k \ge 1$, there exist a block length $L \ge k$ with rate
$k / L \ge \rho$, a binary generator matrix $G \in \mathbb{F}_2^{k \times L}$, and a
$\delta$-bounded-distance decoder computable by a multi-output De Morgan Boolean circuit of gate
complexity at most $p(L)$. -/
theorem exists_asymptotically_good_binary_code_circuit :
    ∃ (δ ρ : ℝ) (p : Polynomial ℕ),
      0 < δ ∧ δ < 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        ∃ (L : ℕ) (G : Matrix (Fin k) (Fin L) (ZMod 2))
          (dec : (Fin L → ZMod 2) → (Fin k → ZMod 2)),
          k ≤ L ∧ ρ * (L : ℝ) ≤ (k : ℝ) ∧
          HasPolyCircuitDecoder G dec δ (p.eval L) := by
  classical
  let d : ℕ := 16
  let δ_e : ℝ := (1 / 2 : ℝ) ^ 2 / (8 * (3 : ℝ) ^ 15 * (14 : ℝ) ^ 2)
  have hδe_pos : 0 < δ_e := by positivity
  let K₀ : ℕ := max 16 (⌈8 / δ_e⌉₊ + 1)
  let δ : ℝ := min (δ_e / 8) (1 / (2 * (K₀ : ℝ)))
  have hK0_ge16 : 16 ≤ K₀ := le_max_left 16 _
  have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_half : δ < 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (K₀ : ℝ)) := min_le_right _ _
    have hK0R : (16 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK0_ge16
    have h2 : 1 / (2 * (K₀ : ℝ)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  let C_d : ℕ := 2 ^ d * (2 * d + 2) + 1
  let p : Polynomial ℕ :=
    Polynomial.C (C_d + 20) * Polynomial.X ^ 3 + Polynomial.C (C_d + 20)
  refine ⟨δ, 1 / 2, p, hδ_pos, hδ_lt_half, by norm_num, by norm_num, fun k hk ↦ ?_⟩
  by_cases hk_small : k < K₀
  · -- Small dimensions `1 ≤ k < K₀`: `δ * k < 1 / 2 < 1`, so `G = 1`, `dec = id` works!
    refine ⟨k, 1, id, le_rfl, by linarith, (hasPolyCircuitDecoder_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [isBoundedDistanceDecoder_iff]
      intro x e he
      have hδ_le : δ ≤ 1 / (2 * (K₀ : ℝ)) := min_le_right _ _
      have hk_lt_K0 : (k : ℝ) < (K₀ : ℝ) := by exact_mod_cast hk_small
      have he_lt1 : (hammingNorm e : ℝ) < 1 := by
        calc
          (hammingNorm e : ℝ) ≤ δ * (k : ℝ) := he
          _ ≤ (1 / (2 * (K₀ : ℝ))) * (k : ℝ) := mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg k)
          _ < (1 / (2 * (K₀ : ℝ))) * (K₀ : ℝ) := mul_lt_mul_of_pos_left hk_lt_K0 (by positivity)
          _ = 1 / 2 := by field_simp [hK0_pos.ne']
          _ < 1 := by norm_num
      have he_zero : hammingNorm e = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ (hammingNorm e : ℝ) := by exact_mod_cast (by omega : 1 ≤ hammingNorm e)
        linarith
      rw [hammingNorm_eq_zero.mp he_zero, add_zero, Matrix.vecMul_one]
      rfl
    · have hid :
          (fun (y : Fin k → Bool) (i : Fin k) ↦
            Cslib.BitString.bitEquiv (id (fun j ↦ Cslib.BitString.bitEquiv.symm (y j)) i)) =
          fun y ↦ y ∘ id := by
        funext y i
        simp
      rw [hid, Cslib.Circuits.complexity_wiring]
      exact Nat.zero_le _
  · -- Large dimensions `K₀ ≤ k`: use a `(1 / 2)`-unbalanced lossless expander on `L = 2 * k`!
    push Not at hk_small
    let L : ℕ := 2 * k
    have hk16 : 16 ≤ k := hK0_ge16.trans hk_small
    obtain ⟨f, hleftB, hve⟩ := exists_vertexExpander_half hk16
    let G : Fin L → Fin k → Prop := adjOf f
    let K_exp : ℕ := ⌊δ_e * (L : ℝ)⌋₊
    have hKexp_pos : 0 < K_exp := by
      have hk_ge : 8 / δ_e ≤ (k : ℝ) := by
        have h1 : ⌈8 / δ_e⌉₊ + 1 ≤ k := (le_max_right 16 _).trans hk_small
        have h2 : (⌈8 / δ_e⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (8 / δ_e)]
      have h8 : (8 : ℝ) ≤ δ_e * (k : ℝ) := by
        have := (div_le_iff₀ hδe_pos).mp hk_ge
        linarith
      have hL_eq : (L : ℝ) = 2 * (k : ℝ) := by dsimp [L]; push_cast; ring
      have hge1 : (1 : ℝ) ≤ δ_e * (L : ℝ) := by rw [hL_eq]; linarith
      exact Nat.floor_pos.mpr hge1
    have h34 : 3 * (d : ℝ) < 4 * (14 : ℝ) := by norm_num [d]
    -- Build the binary parity-check matrix `H_G : Matrix (Fin k) (Fin L) (ZMod 2)` and extract a
    -- full-row-rank `k × L` generator matrix `G_gen` inside its kernel `ker(H_G)`
    let H_G : Matrix (Fin k) (Fin L) (ZMod 2) :=
      Matrix.of fun j i ↦ if G i j then 1 else 0
    let C_sub : Submodule (ZMod 2) (Fin L → ZMod 2) := LinearMap.ker H_G.mulVecLin
    have hdim_ge : k ≤ Module.finrank (ZMod 2) C_sub := by
      have hdim := LinearMap.finrank_range_add_finrank_ker H_G.mulVecLin
      rw [Module.finrank_fin_fun] at hdim
      have hrange : Module.finrank (ZMod 2) (LinearMap.range H_G.mulVecLin) ≤ k := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range H_G.mulVecLin)
      change k ≤ Module.finrank (ZMod 2) (LinearMap.ker H_G.mulVecLin)
      omega
    let bC := Module.finBasis (ZMod 2) C_sub
    let embIdx : Fin k → Fin (Module.finrank (ZMod 2) C_sub) := Fin.castLE hdim_ge
    let G_gen : Matrix (Fin k) (Fin L) (ZMod 2) :=
      Matrix.of fun i j ↦ (bC (embIdx i)).1 j
    -- Every encoded codeword `x ᵥ* G_gen` lies in `C_sub`, hence its bit encoding lies in
    -- `ExpanderCode.code G`
    have hmem_code : ∀ x : Fin k → ZMod 2,
        (fun j : Fin L ↦ Cslib.BitString.bitEquiv ((x ᵥ* G_gen) j)) ∈
          Cslib.BitString.ExpanderCode.code G := by
      intro x
      have hcw_mem : x ᵥ* G_gen ∈ C_sub := by
        have hsum : x ᵥ* G_gen = ∑ i : Fin k, x i • (bC (embIdx i)).1 := by
          ext j
          simp [Matrix.vecMul, dotProduct, G_gen, Finset.sum_apply, smul_eq_mul]
        rw [hsum]
        exact Submodule.sum_mem C_sub fun i _ ↦ C_sub.smul_mem (x i) (bC (embIdx i)).2
      rw [Cslib.BitString.ExpanderCode.mem_code]
      ext j
      have hmul0 := congrFun (LinearMap.mem_ker.mp hcw_mem) j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, H_G, Matrix.of_apply,
        Pi.zero_apply] at hmul0
      have hmap := congrArg Cslib.BitString.bitEquiv hmul0
      rw [map_sum, map_zero] at hmap
      simp only [Cslib.BitString.ExpanderCode.syndrome, Cslib.BitString.ExpanderCode.checkMatrix,
        Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
      rw [← hmap]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      by_cases hij : G i j
      · simp only [hij, ite_true, decide_true, map_one]
        cases Cslib.BitString.bitEquiv ((x ᵥ* G_gen) i) <;> rfl
      · simp only [hij, ite_false, decide_false, map_zero]
        cases Cslib.BitString.bitEquiv ((x ᵥ* G_gen) i) <;> rfl
    -- Encoding `x ↦ x ᵥ* G_gen` is injective, hence admits a linear left-inverse matrix `R`
    let encLin : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin L → ZMod 2) :=
      { toFun := fun x ↦ x ᵥ* G_gen
        map_add' := fun x₁ x₂ ↦ by
          ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a x ↦ by
          ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc] }
    have henc_inj : Function.Injective encLin := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hsum : ∑ i : Fin k, x i • bC (embIdx i) = 0 := by
        apply Subtype.ext
        change C_sub.subtype (∑ i : Fin k, x i • bC (embIdx i)) = 0
        rw [map_sum]
        have hvec : x ᵥ* G_gen = ∑ i : Fin k, C_sub.subtype (x i • bC (embIdx i)) := by
          ext j; simp [Matrix.vecMul, dotProduct, G_gen, Finset.sum_apply, smul_eq_mul]
        exact hvec.symm.trans hx
      have hli : LinearIndependent (ZMod 2) (fun i : Fin k ↦ bC (embIdx i)) :=
        bC.linearIndependent.comp embIdx (Fin.castLE_injective hdim_ge)
      exact funext (Fintype.linearIndependent_iff.mp hli x hsum)
    obtain ⟨invLin, hinvLin⟩ := encLin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr henc_inj)
    let R : Matrix (Fin k) (Fin L) (ZMod 2) := LinearMap.toMatrix' invLin
    have hR_left : ∀ x : Fin k → ZMod 2, R *ᵥ (x ᵥ* G_gen) = x := fun x ↦ by
      have h := congrArg (fun f ↦ f x) hinvLin
      simpa [R, encLin, LinearMap.toMatrix'_mulVec] using h
    -- Assemble the flip-decoding + linear-inversion decoder
    let flipDec : (Fin L → Bool) → Fin L → Bool :=
      Cslib.BitString.ExpanderCode.decode
        (Cslib.BitString.ExpanderCode.firstFlippable G (List.finRange L)) k
    let dec : (Fin L → ZMod 2) → (Fin k → ZMod 2) := fun y ↦
      R *ᵥ (fun j ↦ Cslib.BitString.bitEquiv.symm
        (flipDec (fun r ↦ Cslib.BitString.bitEquiv (y r)) j))
    refine ⟨L, G_gen, dec, by omega, by dsimp [L]; push_cast; linarith,
      (hasPolyCircuitDecoder_iff _ _ _ _).mpr ⟨?_, ?_⟩⟩
    · -- Bounded-distance decoding correctness up to relative radius `δ`
      rw [isBoundedDistanceDecoder_iff]
      intro x e he
      set w : Fin L → Bool := fun j ↦ Cslib.BitString.bitEquiv ((x ᵥ* G_gen) j)
      set y : Fin L → Bool := fun j ↦ Cslib.BitString.bitEquiv ((x ᵥ* G_gen + e) j)
      have hdist : hammingDist y w = hammingNorm e := by
        simp only [hammingDist, hammingNorm]
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, y, w, Pi.add_apply]
        constructor
        · intro hne he0
          exact hne (by rw [he0, add_zero])
        · intro he0 heq
          have hinj := Cslib.BitString.bitEquiv.injective heq
          exact he0 (add_left_cancel (hinj.trans (add_zero _).symm))
      have h2dist : 2 * hammingDist y w ≤ K_exp := by
        rw [hdist]
        have hδ_le : δ ≤ δ_e / 8 := min_le_left _ _
        have h1 : 2 * (hammingNorm e : ℝ) ≤ (δ_e / 4) * (L : ℝ) := by
          have := mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg L)
          linarith
        have hL_ge : 8 / δ_e ≤ (k : ℝ) := by
          have h1' : ⌈8 / δ_e⌉₊ + 1 ≤ k := (le_max_right 16 _).trans hk_small
          have h2' : (⌈8 / δ_e⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1'
          linarith [Nat.le_ceil (8 / δ_e)]
        have h4 : (4 : ℝ) ≤ (δ_e / 4) * (L : ℝ) := by
          have h8 : (8 : ℝ) ≤ δ_e * (k : ℝ) := by
            have := (div_le_iff₀ hδe_pos).mp hL_ge
            linarith
          have hL_eq : (L : ℝ) = 2 * (k : ℝ) := by dsimp [L]; push_cast; ring
          rw [hL_eq]; linarith
        have h2 : (2 : ℝ) * (hammingNorm e : ℝ) ≤ (K_exp : ℝ) := by
          have hfl : δ_e * (L : ℝ) < (K_exp : ℝ) + 1 := Nat.lt_floor_add_one (δ_e * (L : ℝ))
          have hlt : (2 : ℝ) * (hammingNorm e : ℝ) + 12 < (K_exp : ℝ) + 1 := by
            calc
              (2 : ℝ) * (hammingNorm e : ℝ) + 12
                  ≤ (δ_e / 4) * (L : ℝ) + 3 * ((δ_e / 4) * (L : ℝ)) := by
                    have h3 : (12 : ℝ) ≤ 3 * ((δ_e / 4) * (L : ℝ)) := by linarith only [h4]
                    exact add_le_add h1 h3
              _ = δ_e * (L : ℝ) := by ring
              _ < (K_exp : ℝ) + 1 := hfl
          linarith only [hlt]
        exact_mod_cast h2
      have hunsat : #(Cslib.BitString.ExpanderCode.unsat G y) ≤ k := by
        simpa using Finset.card_le_univ (Cslib.BitString.ExpanderCode.unsat G y)
      have hpick : Cslib.BitString.ExpanderCode.IsFlipRule G
          (Cslib.BitString.ExpanderCode.firstFlippable G (List.finRange L)) :=
        Cslib.BitString.ExpanderCode.isFlipRule_firstFlippable (fun i ↦ List.mem_finRange i)
      have hcx : (d : ℝ) * (hammingDist y w : ℝ) <
          (2 * (14 : ℝ) - (d : ℝ)) * (K_exp : ℝ) := by
        have hK_posR : (0 : ℝ) < (K_exp : ℝ) := by exact_mod_cast hKexp_pos
        have h2R : 2 * (hammingDist y w : ℝ) ≤ (K_exp : ℝ) := by exact_mod_cast h2dist
        dsimp only [d]
        nlinarith
      have hdec_eq : flipDec y = w :=
        Cslib.BitString.ExpanderCode.decode_eq hleftB hve h34 (hmem_code x) hcx hpick hunsat
      dsimp only [dec]
      change R *ᵥ (fun j ↦ Cslib.BitString.bitEquiv.symm (flipDec y j)) = x
      rw [hdec_eq]
      have hback : (fun j ↦ Cslib.BitString.bitEquiv.symm (w j)) = x ᵥ* G_gen := by
        funext j
        simp [w]
      rw [hback]
      exact hR_left x
    · -- Polynomial De Morgan Boolean circuit complexity bound `≤ p.eval L`
      let linFn : (Fin L → Bool) → Fin k → Bool := fun z i ↦
        Cslib.BitString.bitEquiv ((R *ᵥ (fun j ↦ Cslib.BitString.bitEquiv.symm (z j))) i)
      have hfn_eq :
          (fun (y : Fin L → Bool) (i : Fin k) ↦
            Cslib.BitString.bitEquiv (dec (fun j ↦ Cslib.BitString.bitEquiv.symm (y j)) i)) =
          linFn ∘ flipDec := by
        funext y i
        simp [dec, linFn, Function.comp_apply]
      rw [hfn_eq]
      have hcomp := Cslib.Circuits.complexity_comp_le
        (I := Cslib.Circuits.Boolean.interpretation) flipDec linFn
      have hflip_le :
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation flipDec ≤
            k * (k * (4 * L + 1) + L * C_d + L * (L + 7)) := by
        dsimp only [flipDec]
        rw [decode_eq_iterate_flipStep]
        exact (complexity_iterate_le (flipStep G) k).trans
          (Nat.mul_le_mul_left k (complexity_flipStep_le G hleftB))
      have hlin_le :
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation linFn ≤
            k * (4 * L + 1) :=
        complexity_bool_matrix_mulVec_le R
      have hk_le_L : k ≤ L := by omega
      have hL1 : 1 ≤ L := by omega
      have hL2 : L ≤ L ^ 2 := by nlinarith
      have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith
      have hbound :
          k * (k * (4 * L + 1) + L * C_d + L * (L + 7)) + k * (4 * L + 1) ≤ p.eval L := by
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hk1 : k * (4 * L + 1) ≤ L * (4 * L + 1) := Nat.mul_le_mul_right _ hk_le_L
        have hstep : k * (4 * L + 1) + L * C_d + L * (L + 7) ≤ (C_d + 13) * L ^ 2 := by nlinarith
        have hiter : k * (k * (4 * L + 1) + L * C_d + L * (L + 7)) ≤ (C_d + 13) * L ^ 3 := by
          calc
            k * (k * (4 * L + 1) + L * C_d + L * (L + 7))
              ≤ L * ((C_d + 13) * L ^ 2) := Nat.mul_le_mul hk_le_L hstep
            _ = (C_d + 13) * L ^ 3 := by ring
        have hlin2 : k * (4 * L + 1) ≤ 5 * L ^ 2 := by nlinarith
        nlinarith
      omega

/-- Corollary (obtained by halving the relative decoding radius to $\delta' = \delta / 2$)
simultaneously guaranteeing the strict linear minimum-weight and minimum-distance bounds
$2 \delta' L < \mathrm{wt}_H(x G)$ for every nonzero $x \in \mathbb{F}_2^k$ and
$2 \delta' L < d_{\min}(G.\mathrm{generatedBy})$. -/
theorem exists_asymptotically_good_binary_code_minDist :
    ∃ (δ ρ : ℝ) (p : Polynomial ℕ),
      0 < δ ∧ δ < 1 / 2 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        ∃ (L : ℕ) (G : Matrix (Fin k) (Fin L) (ZMod 2))
          (dec : (Fin L → ZMod 2) → (Fin k → ZMod 2)),
          k ≤ L ∧ ρ * (L : ℝ) ≤ (k : ℝ) ∧
          HasPolyCircuitDecoder G dec δ (p.eval L) ∧
          (∀ x : Fin k → ZMod 2, x ≠ 0 → 2 * δ * (L : ℝ) < (hammingNorm (x ᵥ* G) : ℝ)) ∧
          2 * δ * (L : ℝ) <
            (Set.hammingMinDist (G.generatedBy : Set (Fin L → ZMod 2)) : ℝ) := by
  obtain ⟨δ₀, ρ, p, hδ₀pos, hδ₀lt, hρpos, hρle, hfam⟩ :=
    exists_asymptotically_good_binary_code_circuit
  refine ⟨δ₀ / 2, ρ, p, by linarith, by linarith, hρpos, hρle, fun k hk ↦ ?_⟩
  obtain ⟨L, G, dec, hkL, hρL, hpoly⟩ := hfam k hk
  refine ⟨L, G, dec, hkL, hρL, hpoly.mono (by linarith) le_rfl, ?_, ?_⟩
  · intro x hx
    have hlt := hpoly.isBoundedDistanceDecoder.mul_length_lt_hammingNorm hδ₀pos.le hx
    linarith
  · have hlt := hpoly.isBoundedDistanceDecoder.mul_length_lt_hammingMinDist hk hδ₀pos.le
    linarith

end PaperLib.InformationTheory
