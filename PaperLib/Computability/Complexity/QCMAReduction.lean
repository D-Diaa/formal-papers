module

public import PaperLib.Computability.Complexity.QCMA

import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD

/-!
# Closure of `PromiseQCMA` and `QCMA` under Polynomial-Time Many-One Reductions

This module proves that `PromiseQCMA` and `QCMA` are closed under polynomial-time many-one
reductions (`Cslib.Complexity.PromiseProblem.PolyTimeReducible` and
`Cslib.Complexity.PolyTimeReducible`) under standard Lean axioms.

Given a polynomial-time reduction `f : α → β` from `X` to `Y` and a uniform quantum verifier `V`
deciding `Y` against classical basis witnesses, a uniform quantum verifier for `X` compiles the
length and bits of `encB (f a)` into reversible classical circuits on disjoint scratch blocks,
executes `V` in parallel across all candidate output lengths `m' ≤ M(|encA a|)`, and selects the
unique active length block matching `|encB (f a)|`. Because unitarity preserves measurement
probabilities on untouched registers (`PaperLib.Complexity.measureProb_eval_mapWires_of_mem_iff`),
inactive candidate blocks trace out cleanly without affecting acceptance probability.

## Main results

* `PaperLib.Complexity.measureProb_eval_mapWires_of_mem_iff`: running a quantum circuit on wire
  subset `e` preserves the measurement probability of any event invariant on `e`.
* `PaperLib.Complexity.polyTimeReducible_mem_PromiseQCMA`: closure of `PromiseQCMA(2 / 3, 1 / 3)`
  under polynomial-time many-one reductions.
* `PaperLib.Complexity.polyTimeReducible_mem_QCMA`: closure of `QCMA` under polynomial-time
  many-one reductions.
* `PaperLib.Complexity.PromiseQCMAComplete.of_polyTimeReducible`: transferring
  `PromiseQCMA`-hardness to establish `PromiseQCMA`-completeness.

## References

* D. Aharonov and T. Naveh, *Quantum NP — a survey*, arXiv:quant-ph/0210077, 2002.
* J. Watrous, *Quantum Computational Complexity*, Encyclopedia of Complexity and Systems Science,
  Springer, 2009, doi:10.1007/978-0-387-30440-3_428.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press,
  2009, ISBN 978-0-521-42426-4.
-/

public section

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset

namespace PaperLib.Complexity

section ReductionClosure

private lemma eq_of_add_mul_eq {W m₁ m₂ a₁ a₂ : ℕ} (ha₁ : a₁ < W) (ha₂ : a₂ < W)
    (h : m₁ * W + a₁ = m₂ * W + a₂) : m₁ = m₂ := by
  nlinarith

private lemma wellFormed_false_one {N t c : ℕ} (ht : t < N) (hc : c < N) (hne : t ≠ c) :
    GateCode.WellFormed N (false, t, [c]) := by
  simp [GateCode.WellFormed, ht, hc, hne]

private lemma wellFormed_false_two {N t c₁ c₂ : ℕ} (ht : t < N) (hc₁ : c₁ < N) (hc₂ : c₂ < N)
    (h01 : t ≠ c₁) (h02 : t ≠ c₂) (h12 : c₁ ≠ c₂) :
    GateCode.WellFormed N (false, t, [c₁, c₂]) := by
  simp [GateCode.WellFormed, ht, hc₁, hc₂, h01, h02, h12]

private lemma length_filter_div2 (k : ℕ) :
    ((List.range (k + 1)).filter fun j ↦ decide (2 * j + 1 < k)).length = k / 2 := by
  have hsplit : List.range (k + 1) =
      List.range (k / 2) ++ (List.range (k + 1 - k / 2)).map (k / 2 + ·) := by
    rw [← List.range_add, show k / 2 + (k + 1 - k / 2) = k + 1 by omega]
  rw [hsplit, List.filter_append,
    List.filter_eq_self.mpr (fun j hj ↦ by have := List.mem_range.mp hj; simp; omega),
    List.filter_eq_nil_iff.mpr (fun j hj ↦ by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hj; simp; omega),
    List.append_nil, List.length_range]

@[local fun_prop]
private lemma computableInPolyTime_div2 {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ f a / 2) enc encUnary := by
  have heq : (fun a ↦ f a / 2) =
      fun a ↦ ((List.range (f a + 1)).filter fun j ↦ decide (2 * j + 1 < f a)).length :=
    funext fun a ↦ (length_filter_div2 (f a)).symm
  rw [heq]
  fun_prop

@[local fun_prop]
private lemma computableInPolyTime_mod2 {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ f a % 2) enc encUnary := by
  have heq : (fun a ↦ f a % 2) = fun a ↦ f a - 2 * (f a / 2) :=
    funext fun a ↦ by omega
  rw [heq]
  fun_prop

@[local fun_prop]
private lemma computableInPolyTime_gateCode_shift {α : Type} {enc : α ↪ List Bool}
    {o : α → ℕ} {g : α → GateCode}
    (ho : ComputableInPolyTime o enc encUnary)
    (hg : ComputableInPolyTime g enc encGateCode) :
    ComputableInPolyTime (fun a ↦ GateCode.shift (o a) (g a)) enc encGateCode := by
  have heq : (fun a ↦ GateCode.shift (o a) (g a)) =
      fun a ↦ ((g a).1, (g a).2.1 + o a, (g a).2.2.map (· + o a)) := by
    funext a; obtain ⟨b, t, cs⟩ := g a; rfl
  rw [heq]
  fun_prop

/-- Measuring a property `S` that does not depend on the qubits in `e` is invariant under running
any quantum circuit `C` on `e`. -/
theorem measureProb_eval_mapWires_of_mem_iff {w N : ℕ} (C : Circuit w) (e : Fin w ↪ Fin N)
    (S : Finset (Fin N → Bool)) (hS : ∀ y z, glue e z y ∈ S ↔ y ∈ S) (ψ : Qubits N) :
    measureProb ((C.mapWires e).eval ψ) S = measureProb ψ S := by
  let x_r : ({j // ¬∃ i, e i = j} → Bool) → (Fin N → Bool) :=
    fun r ↦ (splitEquiv e).symm (fun _ ↦ false, r)
  have hsymm_eq : ∀ (z : Fin w → Bool) (r : {j // ¬∃ i, e i = j} → Bool),
      (splitEquiv e).symm (z, r) = glue e z (x_r r) := fun z r ↦ by
    funext j
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [splitEquiv_symm_apply_wire, glue_apply_emb]
    · rw [splitEquiv_symm_apply_of_not _ _ _ _ hj, glue_of_not _ _ _ (forall_not_of_not_exists hj)]
      dsimp only [x_r]
      rw [splitEquiv_symm_apply_of_not _ _ _ _ hj]
  have hamp : ∀ (z : Fin w → Bool) (r : {j // ¬∃ i, e i = j} → Bool),
      ((C.mapWires e).eval ψ).ofLp (glue e z (x_r r)) =
        (C.eval (WithLp.toLp 2 fun z' ↦ ψ.ofLp (glue e z' (x_r r)))).ofLp z := fun z r ↦ by
    let ψ_r : Qubits w := WithLp.toLp 2 fun z' ↦ ψ.ofLp (glue e z' (x_r r))
    have hdiff : ((C.mapWires e).eval (ψ - embedState e (x_r r) ψ_r)).ofLp
        (glue e z (x_r r)) = 0 := by
      rw [← sum_smul_ket (ψ - embedState e (x_r r) ψ_r), map_sum, WithLp.ofLp_sum,
        Finset.sum_apply]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hy : AgreeOff e y (x_r r)
      · have hzero : (ψ - embedState e (x_r r) ψ_r).ofLp y = 0 := by
          simp [PiLp.sub_apply, embedState_apply, hy, ψ_r, glue_comp_of_agreeOff hy]
        rw [hzero, zero_mul]
      · have hnot : ¬ AgreeOff e (glue e z (x_r r)) y :=
          fun h ↦ hy ((agreeOff_glue e z (x_r r)).symm.trans h).symm
        rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ite_eq_right hnot, mul_zero]
    have heq : ((C.mapWires e).eval ψ).ofLp (glue e z (x_r r)) =
        ((C.mapWires e).eval (embedState e (x_r r) ψ_r)).ofLp (glue e z (x_r r)) := by
      rw [map_sub, PiLp.sub_apply, sub_eq_zero] at hdiff
      exact hdiff
    rw [heq, Circuit.eval_mapWires_embedState, embedState_apply,
      ite_eq_left (agreeOff_glue e z (x_r r)), glue_comp]
  have hmp_sum : ∀ ψ' : Qubits N,
      measureProb ψ' S = ∑ y : Fin N → Bool, if y ∈ S then ‖ψ'.ofLp y‖ ^ 2 else 0 := fun ψ' ↦ by
    rw [measureProb, ← Finset.univ_inter S, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
    simp
  rw [hmp_sum, hmp_sum]
  rw [← (splitEquiv e).symm.sum_comp, ← (splitEquiv e).symm.sum_comp]
  simp only [Fintype.sum_prod_type, hsymm_eq]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [hS (x_r r), hamp]
  by_cases hxr : x_r r ∈ S
  · simp only [hxr, ↓reduceIte, ← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map]
    rw [EuclideanSpace.norm_sq_eq]
  · simp [hxr]

private def frameUnaryCodes (n k o : ℕ) : List GateCode :=
  (List.range n).flatMap (fun i ↦ [(false, o + 2 * i, []), (false, o + 2 * i + 1, [i])]) ++
    (List.range k).map fun j ↦ (false, o + 2 * n + 1 + j, [])

private lemma mem_frameUnaryCodes {n k o : ℕ} {g : GateCode} :
    g ∈ frameUnaryCodes n k o ↔
      (∃ i < n, g = (false, o + 2 * i, []) ∨ g = (false, o + 2 * i + 1, [i])) ∨
      ∃ j < k, g = (false, o + 2 * n + 1 + j, []) := by
  simp only [frameUnaryCodes, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map, @eq_comm GateCode _ g]

private lemma nodup_frameUnaryCodes (n k o : ℕ) :
    ((frameUnaryCodes n k o).map GateCode.target).Nodup := by
  rw [frameUnaryCodes, List.map_append, List.map_flatMap, List.map_map]
  simp only [List.map_cons, List.map_nil, Function.comp_def]
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.nodup_flatMap.mpr ⟨fun _ _ ↦ by simp, ?_⟩
    refine (List.nodup_range).pairwise_of_forall_ne fun _ _ _ _ hij ↦ ?_
    simp only [List.Disjoint, List.mem_cons, List.not_mem_nil, or_false, GateCode.target]
    omega
  · exact (List.nodup_range).map fun _ _ h ↦ by simpa [GateCode.target] using h
  · simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, GateCode.target]
    rintro _ ⟨i, hi, rfl | rfl⟩ _ ⟨j, hj, h⟩ <;> omega

private lemma isClassical_frameUnaryCodes {n k o M : ℕ} (hM : o + 2 * n + 1 + k ≤ M)
    (ho : n ≤ o) : GateCode.IsClassical M (frameUnaryCodes n k o) := by
  intro g hg
  rcases mem_frameUnaryCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩
  · exact ⟨rfl, by simp [GateCode.WellFormed]; omega⟩

private lemma getD_frame_local (x : List Bool) (r : ℕ) :
    (frame x).getD r false =
      if r < 2 * x.length then (if r % 2 = 0 then true else x.getD (r / 2) false) else false := by
  induction x generalizing r with
  | nil => cases r <;> simp [frame_nil]
  | cons b x ih =>
    rw [frame_cons]
    match r with
    | 0 => simp
    | 1 => simp; omega
    | r + 2 =>
      rw [List.getD_cons_succ, List.getD_cons_succ, ih, show (r + 2) / 2 = r / 2 + 1 by omega,
        List.getD_cons_succ, Nat.add_mod_right, List.length_cons]
      exact if_congr ⟨fun h ↦ by omega, fun h ↦ by omega⟩ rfl rfl

private lemma readBit_classicalRun_frameUnaryCodes {n k o M : ℕ} (hM : o + 2 * n + 1 + k ≤ M)
    (ho : n ≤ o) {X : Fin M → Bool} {x : List Bool} (hx : x.length = n)
    (hXin : ∀ i < n, readBit X i = x.getD i false)
    (hXo : ∀ r < 2 * n + 1 + k, readBit X (o + r) = false) (r : ℕ)
    (hr : r < 2 * n + 1 + k) :
    readBit (GateCode.classicalRun (frameUnaryCodes n k o) X) (o + r) =
      (frame x ++ List.replicate k true).getD r false := by
  have hmem {g : GateCode} (hg : g ∈ frameUnaryCodes n k o) :
      readBit (GateCode.classicalRun (frameUnaryCodes n k o) X) g.2.1 =
        (readBit X g.2.1 ^^ g.2.2.all (readBit X)) :=
    GateCode.readBit_classicalRun_of_mem
      (fun g hg ↦ by
        rcases mem_frameUnaryCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> simp <;> omega)
      (nodup_frameUnaryCodes n k o)
      (fun g hg g' hg' ↦ by
        rcases mem_frameUnaryCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;>
        rcases mem_frameUnaryCodes.mp hg' with ⟨i', hi', rfl | rfl⟩ | ⟨j', hj', rfl⟩ <;>
        simp <;> omega)
      X hg
  by_cases hr2n : r < 2 * n
  · rw [List.getD_append _ _ _ _ (by simp [length_frame, hx]; omega), getD_frame_local, hx,
      ite_eq_left hr2n]
    by_cases hpar : r % 2 = 0
    · have hm := hmem (mem_frameUnaryCodes.mpr (.inl ⟨r / 2, by omega, .inl rfl⟩))
      simp only [List.all_nil, Bool.xor_true, show o + 2 * (r / 2) = o + r by omega,
        hXo r hr] at hm
      simp [hm, hpar]
    · have hm := hmem (mem_frameUnaryCodes.mpr (.inl ⟨r / 2, by omega, .inr rfl⟩))
      simp only [List.all_cons, List.all_nil, Bool.and_true,
        show o + 2 * (r / 2) + 1 = o + r by omega, hXo r hr, hXin (r / 2) (by omega),
        Bool.false_xor] at hm
      simp [hm, hpar]
  · by_cases heq2n : r = 2 * n
    · subst heq2n
      rw [List.getD_append _ _ _ _ (by simp [length_frame, hx]), getD_frame_local, hx,
        ite_eq_right (by omega), GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_),
          hXo _ hr]
      rcases mem_frameUnaryCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;> simp <;> omega
    · have hj : r - (2 * n + 1) < k := by omega
      have hm := hmem (mem_frameUnaryCodes.mpr (.inr ⟨r - (2 * n + 1), hj, rfl⟩))
      simp only [List.all_nil, Bool.xor_true,
        show o + 2 * n + 1 + (r - (2 * n + 1)) = o + r by omega, hXo r hr] at hm
      rw [hm, List.getD_append_right _ _ _ _ (by simp [length_frame, hx]; omega),
        length_frame, hx, List.getD_eq_getElem _ _ (by simp [hj]), List.getElem_replicate]
      rfl

private lemma readBit_classicalRun_shifted {M S o : ℕ} {gs : List GateCode}
    (hS : o + S ≤ M) (hgs : GateCode.IsClassical S gs) (X : Fin M → Bool) (p : ℕ) :
    readBit (GateCode.classicalRun (gs.map (GateCode.shift o)) X) p =
      if _ : o ≤ p ∧ p < o + S then
        readBit (GateCode.classicalRun gs (X ∘ blockEmb o hS)) (p - o)
      else readBit X p := by
  induction gs generalizing X with
  | nil =>
    split_ifs with hp
    · rw [List.map_nil, GateCode.classicalRun_nil, GateCode.classicalRun_nil,
        readBit_of_lt _ (by omega), readBit_of_lt _ (by omega), Function.comp_apply]
      exact congrArg X (Fin.ext (by rw [blockEmb_apply_val]; dsimp; omega))
    · rfl
  | cons g gs ih =>
    obtain ⟨⟨hg1, hwf⟩, hgs'⟩ := GateCode.IsClassical.cons.mp hgs
    obtain ⟨b, t, cs⟩ := g
    subst hg1
    have htS : t < S := hwf.2.2 t (List.mem_cons_self ..)
    let g₀ : GateCode := (false, t, cs)
    have hstep_sub : GateCode.classicalStep g₀ (X ∘ blockEmb o hS) =
        GateCode.classicalStep (g₀.shift o) X ∘ blockEmb o hS := by
      funext i
      rw [Function.comp_apply, ← readBit_fin (GateCode.classicalStep g₀ (X ∘ blockEmb o hS)) i,
        ← readBit_fin (GateCode.classicalStep (g₀.shift o) X) (blockEmb o hS i),
        GateCode.readBit_classicalStep, GateCode.readBit_classicalStep, blockEmb_apply_val]
      have hctrl : g₀.controls.all (readBit (X ∘ blockEmb o hS)) =
          (g₀.shift o).controls.all (readBit X) := by
        dsimp [g₀, GateCode.shift, GateCode.controls]
        rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall_congr' fun c ↦ imp_congr_right fun hc ↦ ?_
        have hcS : c < S := hwf.2.2 c (List.mem_cons_of_mem _ hc)
        rw [Function.comp_apply, readBit_of_lt _ hcS, Function.comp_apply,
          readBit_of_lt X (by omega)]
        exact Iff.of_eq (congrArg (· = true) (congrArg X (Fin.ext (by rw [blockEmb_apply_val]))))
      rw [hctrl]
      have hi : (i : ℕ) = t ∧ t < S ↔ (i : ℕ) + o = t + o ∧ t + o < M := by omega
      have hread_i : readBit (X ∘ blockEmb o hS) i = readBit X ((i : ℕ) + o) := by
        rw [readBit_fin, Function.comp_apply, readBit_of_lt X (by omega)]
        exact congrArg X (Fin.ext rfl)
      rw [hread_i]
      dsimp [g₀, GateCode.shift, GateCode.target]
      exact congrArg (readBit X ((i : ℕ) + o) ^^ ·) (congrArg (· && _) (decide_eq_decide.mpr hi))
    rw [List.map_cons, GateCode.classicalRun_cons, GateCode.classicalRun_cons, ih hgs', hstep_sub]
    split_ifs with hp
    · rfl
    · rw [GateCode.readBit_classicalStep]
      have hne : ¬ (p = t + o ∧ t + o < M) := by omega
      dsimp [GateCode.shift, GateCode.target]
      simp [hne]

private lemma isClassical_map_shift {M S o : ℕ} {gs : List GateCode} (hS : o + S ≤ M)
    (hgs : GateCode.IsClassical S gs) : GateCode.IsClassical M (gs.map (GateCode.shift o)) := by
  intro g' hg'
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
  exact ⟨(hgs g hg).1, (hgs g hg).2.shift hS⟩

/-- **`PromiseQCMA(2 / 3, 1 / 3)` is closed under polynomial-time many-one reductions**: given a
polynomial-time reduction `f : α → β` from `X` to `Y` and a `QCMA` verifier `V` for `Y`, a uniform
quantum verifier deterministically evaluates `(encB (f a)).length` and the bits of `encB (f a)` on
disjoint classical scratch blocks, runs `V` on each candidate length block in parallel, and selects
the unique block matching `(encB (f a)).length`. -/
theorem polyTimeReducible_mem_PromiseQCMA {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y)
    (hY : Y ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) encB) :
    X ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) encA := by
  obtain ⟨f, hf, hyes, hno⟩ := hXY
  obtain ⟨V, hV⟩ := mem_PromiseQCMA_iff.mp hY
  have hbits : ComputableInPolyTime (fun a ↦ encB (f a)) encA encBits := hf.encoding_comp
  obtain ⟨ct, dt, hlen_le⟩ := hbits.polyBounded_length.exists_le
  let M : ℕ → ℕ := fun n ↦ ct * (n + 1) ^ dt
  have hM_poly : PolynomiallyBounded (fun n ↦ M n + 1) := by unfold M; fun_prop
  have hM_cpt : ComputableInPolyTime M encUnary encUnary := by unfold M; fun_prop
  obtain ⟨cw, dw, hwit_le⟩ := ComputableInPolyTime.indexed_polynomial_bound
    (f := fun _ m' ↦ V.witnessLength m') (count := fun n ↦ M n + 1)
    (V.computableInPolyTime_witnessLength.comp (by fun_prop)) hM_poly
  obtain ⟨cb, db, hwid_le⟩ := ComputableInPolyTime.indexed_polynomial_bound
    (f := fun _ m' ↦ V.width m') (count := fun n ↦ M n + 1)
    (V.computableInPolyTime_width.comp (by fun_prop)) hM_poly
  let W_wit : ℕ → ℕ := fun n ↦ cw * (n + 1) ^ dw
  let B : ℕ → ℕ := fun n ↦ cb * (n + 1) ^ db + 1
  let prepFunc : α × ℕ → Bool := fun p ↦
    if p.2 % 2 == 0 then (encB (f p.1)).length == p.2 / 2
    else (encB (f p.1)).getD (p.2 / 2) false
  have hprep_cpt : ComputableInPolyTime prepFunc (encPair encA encUnary) encBool := by
    have hy : ComputableInPolyTime (fun p : α × ℕ ↦ encB (f p.1))
        (encPair encA encUnary) encBits := hbits.comp (by fun_prop)
    unfold prepFunc
    fun_prop
  obtain ⟨circuits, hcode, hcirc_eval⟩ := CircuitValue.exists_uniformCircuits hprep_cpt
  have hK_poly : PolynomiallyBounded (fun n ↦ 2 * M n + 2) := by unfold M; fun_prop
  obtain ⟨cs, ds, hscratch_le⟩ := ComputableInPolyTime.indexed_polynomial_bound
    (f := fun n k ↦ (2 * n + 1 + k) + (circuits (2 * n + 1 + k)).code.1.length + 1)
    (count := fun n ↦ 2 * M n + 2)
    (by
      have hL : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 * p.1 + 1 + p.2)
          (encPair encUnary encUnary) encUnary := by fun_prop
      have hc := hcode.comp hL
      fun_prop)
    hK_poly
  let S_max : ℕ → ℕ := fun n ↦ cs * (n + 1) ^ ds + 1
  let qAns : ℕ → ℕ := fun n ↦ n + W_wit n + 1
  let qFlag : ℕ → ℕ → ℕ := fun n m' ↦ qAns n + 1 + m'
  let scratchBase : ℕ → ℕ := fun n ↦ qAns n + 1 + (M n + 1)
  let scratchOff : ℕ → ℕ → ℕ := fun n k ↦ scratchBase n + k * S_max n
  let vBase : ℕ → ℕ := fun n ↦ scratchBase n + (2 * M n + 2) * S_max n
  let vOff : ℕ → ℕ → ℕ := fun n m' ↦ vBase n + m' * B n
  let totWidth : ℕ → ℕ := fun n ↦ vBase n + (M n + 1) * B n
  let scratchBlock : ℕ → ℕ → List GateCode := fun n k ↦
    let o := scratchOff n k
    let L := 2 * n + 1 + k
    frameUnaryCodes n k o ++
      (Reversible.circuitCodes L (circuits L).code).map (GateCode.shift o) ++
      if k % 2 == 0 then [(false, qFlag n (k / 2), [o])]
      else ((List.range (M n + 1)).filter fun m' ↦ decide (k / 2 < m')).map
        fun m' ↦ (false, vOff n m' + k / 2, [o])
  let witCopyCodes : ℕ → List GateCode := fun n ↦
    (List.range (M n + 1)).flatMap fun m' ↦
      (List.range (V.witnessLength m')).map fun j ↦
        (false, vOff n m' + m' + j, [n + j])
  let preCodes : ℕ → List GateCode := fun n ↦
    ((List.range (2 * M n + 2)).flatMap (scratchBlock n)) ++ witCopyCodes n
  let quantCodes : ℕ → List GateCode := fun n ↦
    (List.range (M n + 1)).flatMap fun m' ↦ (V.gates m').map (GateCode.shift (vOff n m'))
  let postCodes : ℕ → List GateCode := fun n ↦
    ((List.range (M n + 1)).map fun m' ↦ (false, qAns n, [qFlag n m', vOff n m'])) ++
      GateCode.swapCodes (qAns n)
  have hW_cpt : ComputableInPolyTime W_wit encUnary encUnary := by unfold W_wit; fun_prop
  have hB_cpt : ComputableInPolyTime B encUnary encUnary := by unfold B; fun_prop
  have hS_cpt : ComputableInPolyTime S_max encUnary encUnary := by unfold S_max; fun_prop
  have htot_cpt : ComputableInPolyTime totWidth encUnary encUnary := by
    dsimp only [totWidth, vBase, scratchBase, qAns]
    fun_prop
  have hscratchBlock_cpt : ComputableInPolyTime
      (fun p : ℕ × ℕ ↦ scratchBlock p.1 p.2)
      (encPair encUnary encUnary) (encList encGateCode) := by
    have hL : ComputableInPolyTime (fun p : ℕ × ℕ ↦ 2 * p.1 + 1 + p.2)
        (encPair encUnary encUnary) encUnary := by fun_prop
    have hfc : ComputableInPolyTime
        (fun p : ℕ × ℕ ↦ frameUnaryCodes p.1 p.2 (scratchOff p.1 p.2))
        (encPair encUnary encUnary) (encList encGateCode) := by
      dsimp only [frameUnaryCodes, scratchOff, scratchBase, qAns]
      fun_prop
    have hcc := Reversible.computableInPolyTime_circuitCodes hL (hcode.comp hL)
    dsimp only [scratchBlock, qFlag, vOff, vBase, scratchOff, scratchBase, qAns]
    fun_prop
  have hgates_cpt : ComputableInPolyTime
      (fun n ↦ preCodes n ++ quantCodes n ++ postCodes n)
      encUnary (encList encGateCode) := by
    have hpre : ComputableInPolyTime preCodes encUnary (encList encGateCode) := by
      have h1 : ComputableInPolyTime
          (fun n ↦ (List.range (2 * M n + 2)).flatMap (scratchBlock n))
          encUnary (encList encGateCode) := by fun_prop
      have h2 : ComputableInPolyTime witCopyCodes encUnary (encList encGateCode) := by
        have hVw := V.computableInPolyTime_witnessLength
        dsimp only [witCopyCodes, vOff, vBase, scratchBase, qAns]
        fun_prop
      unfold preCodes
      fun_prop
    have hquant : ComputableInPolyTime quantCodes encUnary (encList encGateCode) := by
      have hVg := V.computableInPolyTime_gates
      dsimp only [quantCodes, vOff, vBase, scratchBase, qAns]
      fun_prop
    have hpost : ComputableInPolyTime postCodes encUnary (encList encGateCode) := by
      dsimp only [postCodes, GateCode.swapCodes, GateCode.swapWireCodes, qFlag, vOff, vBase,
        scratchBase, qAns]
      fun_prop
    fun_prop
  have hS_bound : ∀ n k, k < 2 * M n + 2 →
      (2 * n + 1 + k) + (circuits (2 * n + 1 + k)).code.1.length + 1 ≤ S_max n := fun n k hk ↦
    (hscratch_le n k hk).trans (Nat.le_succ _)
  have hscratch_off_le : ∀ n k, k < 2 * M n + 2 →
      scratchOff n k + S_max n ≤ scratchBase n + (2 * M n + 2) * S_max n := fun n k hk ↦ by
    have hmul := Nat.mul_le_mul_right (S_max n) (show k + 1 ≤ 2 * M n + 2 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [scratchOff]
    omega
  have hvOff_le : ∀ n m', m' < M n + 1 → vOff n m' + B n ≤ totWidth n := fun n m' hm' ↦ by
    have hmul := Nat.mul_le_mul_right (B n) (show m' + 1 ≤ M n + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [vOff, totWidth]
    omega
  have hB_pos : ∀ n, 0 < B n := fun n ↦ by dsimp only [B]; omega
  have hV_le_B : ∀ n m', m' < M n + 1 → V.width m' ≤ B n := fun n m' hm' ↦
    (hwid_le n m' hm').trans (Nat.le_succ _)
  have hpre_class : ∀ n, GateCode.IsClassical (totWidth n) (preCodes n) := fun n ↦ by
    have hSp : 0 < S_max n := by dsimp only [S_max]; omega
    have hvBase_tot : vBase n ≤ totWidth n := Nat.le_add_right _ _
    refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.flatMap fun k hk ↦ ?_, ?_⟩
    · have hk_lt : k < 2 * M n + 2 := List.mem_range.mp hk
      have hSb := hS_bound n k hk_lt
      have ho_vBase : scratchOff n k + S_max n ≤ vBase n := hscratch_off_le n k hk_lt
      have ho_tot : scratchOff n k + S_max n ≤ totWidth n := ho_vBase.trans hvBase_tot
      refine GateCode.IsClassical.append.mpr ⟨GateCode.IsClassical.append.mpr ⟨?_, ?_⟩, ?_⟩
      · exact isClassical_frameUnaryCodes (Nat.le_trans (by omega) ho_tot)
          (by dsimp only [scratchOff, scratchBase, qAns]; omega)
      · exact isClassical_map_shift (S := (2 * n + 1 + k) +
            (circuits (2 * n + 1 + k)).code.1.length + 1)
          (Nat.le_trans (Nat.add_le_add_left hSb _) ho_tot)
          (Reversible.isClassical_circuitCodes _ _)
      · split_ifs with hpar
        · intro g hg
          obtain rfl := List.mem_singleton.mp hg
          have hq_sb : qFlag n (k / 2) < scratchBase n := by
            dsimp only [qFlag, scratchBase]; omega
          have hsb_off : scratchBase n ≤ scratchOff n k := Nat.le_add_right _ _
          exact ⟨rfl, wellFormed_false_one (by omega) (by omega) (by omega)⟩
        · intro g hg
          obtain ⟨m', hm', rfl⟩ := List.mem_map.mp hg
          obtain ⟨hm'_r, hlt_m⟩ := List.mem_filter.mp hm'
          have hm'_lt : m' < M n + 1 := List.mem_range.mp hm'_r
          have hk_lt_m : k / 2 < m' := of_decide_eq_true hlt_m
          have hm'_le_V := V.le_width m'
          have hVB := hV_le_B n m' hm'_lt
          have hv_le := hvOff_le n m' hm'_lt
          have hvBase_vOff : vBase n ≤ vOff n m' := Nat.le_add_right _ _
          exact ⟨rfl, wellFormed_false_one (by omega) (by omega) (by omega)⟩
    · refine GateCode.IsClassical.flatMap fun m' hm' ↦ ?_
      have hm'_lt : m' < M n + 1 := List.mem_range.mp hm'
      have hw_le_W : V.witnessLength m' ≤ W_wit n := hwit_le n m' hm'_lt
      have hadd_V := V.add_witnessLength_le m'
      have hVB := hV_le_B n m' hm'_lt
      have hv_le := hvOff_le n m' hm'_lt
      have hW_vOff : n + W_wit n < vOff n m' := by
        dsimp only [vOff, vBase, scratchBase, qAns]; omega
      intro g hg
      obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hg
      have hj_lt : j < V.witnessLength m' := List.mem_range.mp hj_r
      exact ⟨rfl, wellFormed_false_one (by omega) (by omega) (by omega)⟩
  have hpost_class : ∀ n, GateCode.IsClassical (totWidth n) (postCodes n) := fun n ↦ by
    refine GateCode.IsClassical.append.mpr ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨m', hm'_r, rfl⟩ := List.mem_map.mp hg
      have hm'_lt : m' < M n + 1 := List.mem_range.mp hm'_r
      have hv_le := hvOff_le n m' hm'_lt
      have hBp := hB_pos n
      have h1 : qAns n < qFlag n m' := by dsimp only [qFlag]; omega
      have h2 : qFlag n m' < vOff n m' := by
        dsimp only [qFlag, vOff, vBase, scratchBase]; omega
      exact ⟨rfl, wellFormed_false_two (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)⟩
    · exact GateCode.isClassical_swapCodes (by dsimp only [qAns]; omega)
        (by
          have hv0 := hvOff_le n 0 (by omega)
          have hBp := hB_pos n
          dsimp only [qAns, vOff, vBase, scratchBase, totWidth] at hv0 ⊢
          omega)
  let V_X : UniformVerifierFamily :=
    { width := totWidth
      gates := fun n ↦ preCodes n ++ quantCodes n ++ postCodes n
      computableInPolyTime_width := htot_cpt
      computableInPolyTime_gates := hgates_cpt
      le_width := fun n ↦ by
        have hv0 := hvOff_le n 0 (by omega)
        dsimp only [totWidth, vOff, vBase, scratchBase, qAns] at hv0 ⊢
        omega
      width_pos := fun n ↦ by
        have hv0 := hvOff_le n 0 (by omega)
        dsimp only [totWidth, vOff, vBase, scratchBase, qAns] at hv0 ⊢
        omega
      wellFormed := fun n g hg ↦ by
        rcases List.mem_append.mp hg with hg12 | hg3
        · rcases List.mem_append.mp hg12 with hg1 | hg2
          · exact (hpre_class n g hg1).2
          · obtain ⟨m', hm'_r, hg'⟩ := List.mem_flatMap.mp hg2
            obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg'
            have hm'_lt : m' < M n + 1 := List.mem_range.mp hm'_r
            have hVB := hV_le_B n m' hm'_lt
            have hv_le := hvOff_le n m' hm'_lt
            exact (V.wellFormed m' g0 hg0).shift (by omega)
        · exact (hpost_class n g hg3).2
      witnessLength := W_wit
      computableInPolyTime_witnessLength := hW_cpt
      add_witnessLength_le := fun n ↦ by
        have hv0 := hvOff_le n 0 (by omega)
        dsimp only [totWidth, vOff, vBase, scratchBase, qAns] at hv0 ⊢
        omega }
  have hVX_ket : ∀ (a : α) (z : Fin (W_wit (encA a).length) → Bool),
      let m := (encB (f a)).length
      have hm_le : m ≤ M (encA a).length := hlen_le a
      have hw_le : V.witnessLength m ≤ W_wit (encA a).length :=
        hwit_le (encA a).length m (Nat.lt_succ_of_le hm_le)
      V_X.acceptProb (encA a) (ket z) =
        V.acceptProb (encB (f a)) (ket fun j : Fin (V.witnessLength m) ↦
          z ⟨j.val, Nat.lt_of_lt_of_le j.isLt hw_le⟩) := by
    intro a z m hm_le hw_le
    let n := (encA a).length
    let x := encA a
    let y := encB (f a)
    have hx_len : x.length = n := rfl
    have hy_len : y.length = m := rfl
    have hm_le_n : m ≤ M n := hm_le
    have hw_le_n : V.witnessLength m ≤ W_wit n := hw_le
    let N := totWidth n
    have hN0 : 0 < N := V_X.width_pos n
    let X₀ : Fin N → Bool := inputState N (x ++ List.ofFn z)
    let X_pre : Fin N → Bool := GateCode.classicalRun (preCodes n) X₀
    have hX0_in : ∀ i < n, readBit X₀ i = x.getD i false := fun i hi ↦ by
      have hadd : n + W_wit n ≤ N := V_X.add_witnessLength_le n
      rw [readBit_inputState (by simp [hx_len]; omega),
        List.getD_append _ _ _ _ (by simp [hx_len]; omega)]
    have hX0_wit : ∀ j (hj : j < W_wit n), readBit X₀ (n + j) = z ⟨j, hj⟩ := fun j hj ↦ by
      have hadd : n + W_wit n ≤ N := V_X.add_witnessLength_le n
      have hj' : j < W_wit (encA a).length := hj
      rw [readBit_inputState (by simp [hx_len]; omega),
        List.getD_append_right _ _ _ _ (by simp [hx_len])]
      simp [hx_len, hj']
    have hX0_zero : ∀ q, n + W_wit n ≤ q → readBit X₀ q = false := fun q hq ↦
      readBit_inputState_of_le (by simp [hx_len]; omega)
    let X₁ : Fin N → Bool :=
      GateCode.classicalRun ((List.range (2 * M n + 2)).flatMap (scratchBlock n)) X₀
    have hX1_spec : ∀ K ≤ 2 * M n + 2,
        let XK := GateCode.classicalRun ((List.range K).flatMap (scratchBlock n)) X₀
        (∀ i < n, readBit XK i = x.getD i false) ∧
        (∀ j (hj : j < W_wit n), readBit XK (n + j) = z ⟨j, hj⟩) ∧
        readBit XK (qAns n) = false ∧
        (∀ m' ≤ M n, readBit XK (qFlag n m') =
          if 2 * m' < K then decide (m = m') else false) ∧
        (∀ k' < 2 * M n + 2, K ≤ k' → ∀ r < S_max n,
          readBit XK (scratchOff n k' + r) = false) ∧
        (∀ m' ≤ M n, ∀ q < B n, readBit XK (vOff n m' + q) =
          if q < m' ∧ 2 * q + 1 < K then y.getD q false else false) := by
      intro K
      induction K with
      | zero =>
        intro _
        simp only [List.range_zero, List.flatMap_nil, GateCode.classicalRun_nil]
        refine ⟨hX0_in, hX0_wit, hX0_zero _ (by dsimp only [qAns]; omega),
          fun m' _ ↦ hX0_zero _ (by dsimp only [qFlag, qAns]; omega),
          fun k' _ _ r _ ↦ hX0_zero _ (by dsimp only [scratchOff, scratchBase, qAns]; omega),
          fun m' _ q _ ↦ by
            rw [hX0_zero _ (by dsimp only [vOff, vBase, scratchBase, qAns]; omega)]; simp⟩
      | succ K ih =>
        intro hK_le
        obtain ⟨hIn, hWit, hAns, hFlag, hScr, hVblk⟩ := ih (Nat.le_of_succ_le hK_le)
        let XK := GateCode.classicalRun ((List.range K).flatMap (scratchBlock n)) X₀
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          GateCode.classicalRun_append]
        rw [show GateCode.classicalRun ((List.range K).flatMap (scratchBlock n)) X₀ = XK from rfl]
        let o := scratchOff n K
        let L := 2 * n + 1 + K
        let code := (circuits L).code
        have hK_lt : K < 2 * M n + 2 := hK_le
        have hLS : L + code.1.length + 1 ≤ S_max n := hS_bound n K hK_lt
        have hoS_vBase : o + S_max n ≤ vBase n := hscratch_off_le n K hK_lt
        have hoS_N : o + (L + code.1.length + 1) ≤ N := by
          dsimp only [N, totWidth]; omega
        let Y₁ := GateCode.classicalRun
          (frameUnaryCodes n K o ++ (Reversible.circuitCodes L code).map (GateCode.shift o)) XK
        have hY1_outside : ∀ p, ¬ (o ≤ p ∧ p < o + S_max n) → readBit Y₁ p = readBit XK p := by
          intro p hp
          dsimp only [Y₁]
          rw [GateCode.classicalRun_append, readBit_classicalRun_shifted hoS_N
            (Reversible.isClassical_circuitCodes L code), dite_eq_right (by omega)]
          refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_) XK
          rcases mem_frameUnaryCodes.mp hg with ⟨i, hi, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;>
            (dsimp; omega)
        have hY1_o : readBit Y₁ o = prepFunc (a, K) := by
          dsimp only [Y₁]
          rw [GateCode.classicalRun_append, readBit_classicalRun_shifted hoS_N
            (Reversible.isClassical_circuitCodes L code), dite_eq_left (by omega), Nat.sub_self]
          set Y₀ := GateCode.classicalRun (frameUnaryCodes n K o) XK
          have hlen_fK : (frame x ++ List.replicate K true).length = L := by
            rw [List.length_append, length_frame, List.length_replicate, hx_len]
          have hblock_in : Y₀ ∘ blockEmb o hoS_N =
              inputState (L + code.1.length + 1) (frame x ++ List.replicate K true) := by
            funext i
            rw [Function.comp_apply, ← readBit_fin Y₀ (blockEmb o hoS_N i),
              ← readBit_fin (inputState (L + code.1.length + 1) (frame x ++ List.replicate K true))
                  i,
              blockEmb_apply_val, Nat.add_comm (i : ℕ),
              readBit_inputState (by rw [hlen_fK]; omega)]
            by_cases hiL : (i : ℕ) < L
            · exact readBit_classicalRun_frameUnaryCodes (by omega)
                (by dsimp [o, scratchOff, scratchBase, qAns]; omega) rfl hIn
                (fun r hr ↦ hScr K hK_lt le_rfl r (by omega)) i hiL
            · rw [List.getD_eq_default _ _ (by rw [hlen_fK]; omega),
                GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_),
                hScr K hK_lt le_rfl i (i.isLt.trans_le hLS)]
              rcases mem_frameUnaryCodes.mp hg with ⟨j, hj, rfl | rfl⟩ | ⟨j, hj, rfl⟩ <;>
                (dsimp; omega)
          rw [hblock_in]
          have hprob := Reversible.acceptProb_circuitCodes (n := L) code
            (x := frame x ++ List.replicate K true) hlen_fK
          have h0_lt : 0 < L + code.1.length + 1 := by omega
          simp only [Quantum.acceptProb,
            Circuit.run_ofCodes (Reversible.isClassical_circuitCodes L code),
            measureProb_ket, mem_accepting h0_lt, ← readBit_fin _ ⟨0, h0_lt⟩] at hprob
          change (if readBit _ 0 = true then (1 : ℝ) else 0) = _ at hprob
          have heval_eq : Circuits.Boolean.evalOutput (frame x ++ List.replicate K true)
              code.1 (code.2.getD 0 0) = prepFunc (a, K) := by
            have hc := hcirc_eval (a, K)
            rw [Circuits.Circuit.eval_eq_evalOutput] at hc
            have hofFn : (List.ofFn fun i : Fin (encPair encA encUnary (a, K)).length ↦
                (encPair encA encUnary (a, K))[i]) = encPair encA encUnary (a, K) :=
              List.ofFn_getElem
            have hout : ∀ M : ℕ, ((circuits M).outputs 0).toNat = (circuits M).code.2.getD 0 0 :=
              fun M ↦ by simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD]
            rw [hofFn, hout] at hc
            have hpair : encPair encA encUnary (a, K) = frame x ++ List.replicate K true := rfl
            have hlen_p : (encPair encA encUnary (a, K)).length = L := hlen_fK
            dsimp only [code]
            rw [← hlen_p, ← hpair]
            exact hc
          rw [heval_eq] at hprob
          cases hr0 : readBit (GateCode.classicalRun (Reversible.circuitCodes L code)
              (inputState (L + code.1.length + 1) (frame x ++ List.replicate K true))) 0 <;>
            cases hp0 : prepFunc (a, K) <;> simp [hr0, hp0] at hprob <;> rfl
        dsimp only [scratchBlock]
        rw [GateCode.classicalRun_append]
        change (∀ i < n, readBit (GateCode.classicalRun _ Y₁) i = _) ∧ _
        by_cases hpar : (K % 2 == 0) = true
        · simp only [hpar, ↓reduceIte, GateCode.classicalRun_cons, GateCode.classicalRun_nil]
          have hpar_eq : K % 2 = 0 := of_decide_eq_true hpar
          have hdiv_le : K / 2 ≤ M n := by omega
          have hqF_lt : qFlag n (K / 2) < N := by
            have hv0 := hvOff_le n 0 (by omega)
            dsimp [qFlag, qAns, N, totWidth, vOff, vBase, scratchBase] at hv0 ⊢; omega
          have hval : prepFunc (a, K) = decide (m = K / 2) := by
            simp only [prepFunc, hpar_eq, ↓reduceIte, beq_iff_eq]
            exact decide_eq_decide.mpr Iff.rfl
          have hstep : ∀ p, readBit (GateCode.classicalStep (false, qFlag n (K / 2), [o]) Y₁) p =
              if p = qFlag n (K / 2) then (readBit Y₁ p ^^ readBit Y₁ o) else readBit Y₁ p := by
            intro p
            rw [GateCode.readBit_classicalStep]
            simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
              Bool.and_true, hqF_lt, and_true]
            by_cases hp : p = qFlag n (K / 2) <;> simp [hp]
          refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, ?_, fun m' hm' ↦ ?_, fun k' hk' hKk' r hr ↦ ?_,
            fun m' hm' q hq ↦ ?_⟩
          · rw [hstep, ite_eq_right (by dsimp [qFlag, qAns]; omega),
              hY1_outside _ (by dsimp [o, scratchOff, scratchBase, qAns]; omega), hIn i hi]
          · rw [hstep, ite_eq_right (by dsimp [qFlag, qAns]; omega),
              hY1_outside _ (by dsimp [o, scratchOff, scratchBase, qAns]; omega), hWit j hj]
          · rw [hstep, ite_eq_right (by dsimp [qFlag, qAns]; omega),
              hY1_outside _ (by dsimp [o, scratchOff, scratchBase, qAns]; omega), hAns]
          · by_cases hmK : m' = K / 2
            · subst hmK
              rw [hstep, ite_eq_left rfl,
                hY1_outside _ (by dsimp [qFlag, o, scratchOff, scratchBase]; omega),
                hFlag _ hdiv_le, ite_eq_right (by omega), Bool.false_xor, hY1_o, hval,
                ite_eq_left (by omega)]
            · rw [hstep, ite_eq_right (by dsimp [qFlag]; omega),
                hY1_outside _ (by dsimp [qFlag, o, scratchOff, scratchBase]; omega), hFlag m' hm']
              exact if_congr (by omega) rfl rfl
          · have hnot_in : ¬ (o ≤ scratchOff n k' + r ∧ scratchOff n k' + r < o + S_max n) := by
              intro h
              have hmul1 := Nat.mul_le_mul_right (S_max n) hKk'
              rw [Nat.add_mul, Nat.one_mul] at hmul1
              dsimp only [o, scratchOff] at h
              omega
            rw [hstep, ite_eq_right (by dsimp [qFlag, scratchOff, scratchBase]; omega),
              hY1_outside _ hnot_in, hScr k' hk' (by omega) r hr]
          · rw [hstep, ite_eq_right (by dsimp [qFlag, vOff, vBase, scratchBase]; omega),
              hY1_outside _ (by
                dsimp [o] at hoS_vBase; dsimp [vOff]; omega),
              hVblk m' hm' q hq]
            exact if_congr (by omega) rfl rfl
        · simp only [hpar, Bool.false_eq_true, ↓reduceIte]
          have hpar_ne : K % 2 = 1 := by simp at hpar; omega
          let copyList := ((List.range (M n + 1)).filter fun m' ↦ decide (K / 2 < m')).map
            fun m' ↦ ((false, vOff n m' + K / 2, [o]) : GateCode)
          have hval : prepFunc (a, K) = y.getD (K / 2) false := by simp [prepFunc, hpar_ne, y]
          have hcopy_cls : GateCode.IsClassical N copyList := by
            intro g hg
            obtain ⟨m', hm'_f, rfl⟩ := List.mem_map.mp hg
            obtain ⟨hm'_r, hlt_d⟩ := List.mem_filter.mp hm'_f
            have hm'_lt : m' < M n + 1 := List.mem_range.mp hm'_r
            have hk_lt_m : K / 2 < m' := of_decide_eq_true hlt_d
            have hm'_le_V := V.le_width m'
            have hVB := hV_le_B n m' hm'_lt
            have hv_le : vOff n m' + B n ≤ N := hvOff_le n m' hm'_lt
            have ho_lt_vOff : o < vOff n m' := by
              have hSp : 0 < S_max n := by dsimp only [S_max]; omega
              have hvB : vBase n ≤ vOff n m' := Nat.le_add_right _ _
              omega
            exact ⟨rfl, wellFormed_false_one (by omega) (by omega) (by omega)⟩
          have hcopy_ne : ∀ p, (∀ m' ≤ M n, K / 2 < m' → p ≠ vOff n m' + K / 2) →
              readBit (GateCode.classicalRun copyList Y₁) p = readBit Y₁ p := fun p hp ↦ by
            refine GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_) Y₁
            obtain ⟨m', hm'_f, rfl⟩ := List.mem_map.mp hg
            obtain ⟨hm'_r, hlt_d⟩ := List.mem_filter.mp hm'_f
            exact (hp m' (by have := List.mem_range.mp hm'_r; omega) (of_decide_eq_true hlt_d)).symm
          refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_, ?_, fun m' hm' ↦ ?_, fun k' hk' hKk' r hr ↦ ?_,
            fun m' hm' q hq ↦ ?_⟩
          · rw [hcopy_ne _ (fun m' _ _ ↦ by dsimp [vOff, vBase, scratchBase, qAns]; omega),
              hY1_outside _ (by dsimp [o, scratchOff, scratchBase, qAns]; omega), hIn i hi]
          · rw [hcopy_ne _ (fun m' _ _ ↦ by dsimp [vOff, vBase, scratchBase, qAns]; omega),
              hY1_outside _ (by dsimp [o, scratchOff, scratchBase, qAns]; omega), hWit j hj]
          · rw [hcopy_ne _ (fun m' _ _ ↦ by dsimp [vOff, vBase, scratchBase, qAns]; omega),
              hY1_outside _ (by dsimp [o, scratchOff, scratchBase, qAns]; omega), hAns]
          · rw [hcopy_ne _ (fun m'' _ _ ↦ by dsimp [qFlag, vOff, vBase, scratchBase]; omega),
              hY1_outside _ (by dsimp [qFlag, o, scratchOff, scratchBase]; omega), hFlag m' hm']
            exact if_congr (by omega) rfl rfl
          · have hnot_in : ¬ (o ≤ scratchOff n k' + r ∧ scratchOff n k' + r < o + S_max n) := by
              intro h
              have hmul1 := Nat.mul_le_mul_right (S_max n) hKk'
              rw [Nat.add_mul, Nat.one_mul] at hmul1
              dsimp only [o, scratchOff] at h
              omega
            have hlt_v : scratchOff n k' + r < vBase n := by
              have hoff := hscratch_off_le n k' hk'
              dsimp only [vBase]; omega
            rw [hcopy_ne _ (fun m' _ _ ↦ by dsimp [vOff]; omega),
              hY1_outside _ hnot_in, hScr k' hk' (by omega) r hr]
          · by_cases hqm : q = K / 2 ∧ K / 2 < m'
            · obtain ⟨rfl, hkm'⟩ := hqm
              have hnodup_c : (copyList.map GateCode.target).Nodup := by
                dsimp only [copyList]
                rw [List.map_map]
                refine ((List.nodup_range).filter _).map fun m₁ m₂ h ↦ ?_
                dsimp [vOff] at h
                have hB0 := hB_pos n
                exact Nat.eq_of_mul_eq_mul_right hB0 (by omega)
              have hmem_c : ((false, vOff n m' + K / 2, [o]) : GateCode) ∈ copyList :=
                List.mem_map.mpr ⟨m', List.mem_filter.mpr
                  ⟨List.mem_range.mpr (Nat.lt_succ_of_le hm'), decide_eq_true hkm'⟩, rfl⟩
              have hrun_c := GateCode.readBit_classicalRun_of_mem
                (fun g hg ↦ by
                  obtain ⟨m₁, _, rfl⟩ := List.mem_map.mp hg
                  exact (hcopy_cls _ hg).2.2.2 _ (List.mem_cons_self ..))
                hnodup_c
                (fun g hg g' hg' ↦ by
                  obtain ⟨m₁, _, rfl⟩ := List.mem_map.mp hg
                  obtain ⟨m₂, _, rfl⟩ := List.mem_map.mp hg'
                  dsimp [o] at hoS_vBase
                  simp [vOff]; omega)
                Y₁ hmem_c
              simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
                Bool.and_true] at hrun_c
              rw [hrun_c, hY1_outside _ (by dsimp [o] at hoS_vBase; dsimp [vOff]; omega),
                hVblk m' hm' (K / 2) hq, ite_eq_right (by omega), Bool.false_xor, hY1_o, hval,
                ite_eq_left ⟨hkm', by omega⟩]
            · rw [hcopy_ne _ (fun m'' hm'' hkm'' heq ↦ hqm ?_)]
              · rw [hY1_outside _ (by dsimp [o] at hoS_vBase; dsimp [vOff]; omega),
                  hVblk m' hm' q hq]
                exact if_congr (by omega) rfl rfl
              · have hkm_B : K / 2 < B n := by
                  have h1 := V.le_width m''
                  have h2 := hV_le_B n m'' (Nat.lt_succ_of_le hm'')
                  omega
                have hm_eq : m' = m'' :=
                  eq_of_add_mul_eq (W := B n) hq hkm_B
                    (by dsimp [vOff] at heq; omega)
                subst hm_eq
                exact ⟨by omega, hkm''⟩
    obtain ⟨_, hX1_wit, hX1_ans, hX1_flag, _, hX1_vblk⟩ := hX1_spec (2 * M n + 2) le_rfl
    have hwit_cls : GateCode.IsClassical N (witCopyCodes n) :=
      (GateCode.IsClassical.append.mp (hpre_class n)).2
    have hXpre_ans : readBit X_pre (qAns n) = false := by
      dsimp only [X_pre, preCodes]
      rw [GateCode.classicalRun_append, GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_),
        hX1_ans]
      obtain ⟨m', _, hg'⟩ := List.mem_flatMap.mp hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg'
      dsimp [vOff, vBase, scratchBase, qAns]; omega
    have hXpre_flag : ∀ m' ≤ M n, readBit X_pre (qFlag n m') = decide (m = m') := fun m' hm' ↦ by
      dsimp only [X_pre, preCodes]
      rw [GateCode.classicalRun_append, GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_),
        hX1_flag m' hm', ite_eq_left (by omega)]
      obtain ⟨m'', _, hg'⟩ := List.mem_flatMap.mp hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg'
      dsimp [vOff, vBase, scratchBase, qFlag]; omega
    have hXpre_block_m : ∀ q < V.width m,
        readBit X_pre (vOff n m + q) =
          (y ++ List.ofFn fun j : Fin (V.witnessLength m) ↦
            z ⟨j.val, Nat.lt_of_lt_of_le j.isLt hw_le⟩).getD q false := by
      intro q hq
      have hqB : q < B n := hq.trans_le (hV_le_B n m (Nat.lt_succ_of_le hm_le_n))
      dsimp only [X_pre, preCodes]
      rw [GateCode.classicalRun_append]
      by_cases hqm : q < m
      · rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_),
          hX1_vblk m hm_le_n q hqB, ite_eq_left ⟨hqm, by omega⟩,
          List.getD_append _ _ _ _ (by simp [hy_len]; omega)]
        obtain ⟨m', hm'_r, hg'⟩ := List.mem_flatMap.mp hg
        obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hg'
        have hm'_lt : m' < M n + 1 := List.mem_range.mp hm'_r
        have hj_lt : j < V.witnessLength m' := List.mem_range.mp hj_r
        have hadd_V := V.add_witnessLength_le m'
        have hVB := hV_le_B n m' hm'_lt
        intro heq
        dsimp only [vOff, GateCode.target] at heq
        have hm_eq := eq_of_add_mul_eq (W := B n) (m₁ := m') (m₂ := m) (a₁ := m' + j) (a₂ := q)
          (by omega) hqB (by omega)
        subst hm_eq
        omega
      · by_cases hqw : q < m + V.witnessLength m
        · have hnodup_w : ((witCopyCodes n).map GateCode.target).Nodup := by
            dsimp only [witCopyCodes]
            rw [List.map_flatMap]
            refine List.nodup_flatMap.mpr ⟨fun m' _ ↦ ?_, ?_⟩
            · rw [List.map_map]
              exact (List.nodup_range).map fun _ _ h ↦ by dsimp [GateCode.target] at h; omega
            · refine (List.nodup_range).pairwise_of_forall_ne fun m₁ hm₁ m₂ hm₂ hne ↦ ?_
              simp only [List.Disjoint, List.mem_map, List.mem_range, GateCode.target]
              rintro _ ⟨_, ⟨j₁, hj₁, rfl⟩, rfl⟩ ⟨_, ⟨j₂, hj₂, rfl⟩, heq⟩
              dsimp only at heq
              have h1 := (V.add_witnessLength_le m₁).trans (hV_le_B n m₁ (List.mem_range.mp hm₁))
              have h2 := (V.add_witnessLength_le m₂).trans (hV_le_B n m₂ (List.mem_range.mp hm₂))
              exact hne (eq_of_add_mul_eq (W := B n) (m₁ := m₂) (m₂ := m₁)
                (a₁ := m₂ + j₂) (a₂ := m₁ + j₁)
                (by omega) (by omega) (by dsimp [vOff] at heq; omega)).symm
          have hmem_w : ((false, vOff n m + m + (q - m), [n + (q - m)]) : GateCode) ∈
              witCopyCodes n :=
            List.mem_flatMap.mpr ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm_le_n),
              List.mem_map.mpr ⟨q - m, List.mem_range.mpr (by omega), rfl⟩⟩
          have hrun_w := GateCode.readBit_classicalRun_of_mem
            (fun g hg ↦ by
              obtain ⟨m₁, _, hg₁⟩ := List.mem_flatMap.mp hg
              obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hg₁
              exact (hwit_cls _ hg).2.2.2 _ (List.mem_cons_self ..))
            hnodup_w
            (fun g hg g' hg' ↦ by
              obtain ⟨m₁, _, hg₁⟩ := List.mem_flatMap.mp hg
              obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hg₁
              obtain ⟨m₂, hm₂_r, hg₂⟩ := List.mem_flatMap.mp hg'
              obtain ⟨j₂, hj₂_r, rfl⟩ := List.mem_map.mp hg₂
              have hj₂_lt : j₂ < V.witnessLength m₂ := List.mem_range.mp hj₂_r
              have hw₂_le : V.witnessLength m₂ ≤ W_wit n := hwit_le n m₂ (List.mem_range.mp hm₂_r)
              dsimp [vOff, vBase, scratchBase, qAns, GateCode.target, GateCode.controls]
              simp only [List.mem_cons, List.not_mem_nil, or_false]
              omega)
            X₁ hmem_w
          simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
            Bool.and_true, show vOff n m + m + (q - m) = vOff n m + q by omega] at hrun_w
          rw [hrun_w, hX1_vblk m hm_le_n q hqB, ite_eq_right (by omega), Bool.false_xor,
            hX1_wit (q - m) (by omega),
            List.getD_append_right _ _ _ _ (by simp [hy_len]; omega)]
          have hsub_lt : q - m < V.witnessLength m := by omega
          simp [hy_len, hsub_lt]
        · rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg ↦ ?_),
            hX1_vblk m hm_le_n q hqB, ite_eq_right (by omega),
            List.getD_eq_default _ _ (by simp [hy_len]; omega)]
          obtain ⟨m', hm'_r, hg'⟩ := List.mem_flatMap.mp hg
          obtain ⟨j, hj_r, rfl⟩ := List.mem_map.mp hg'
          have hm'_lt : m' < M n + 1 := List.mem_range.mp hm'_r
          have hj_lt : j < V.witnessLength m' := List.mem_range.mp hj_r
          have hadd_V := V.add_witnessLength_le m'
          have hVB := hV_le_B n m' hm'_lt
          intro heq
          dsimp only [vOff, GateCode.target] at heq
          have hm_eq := eq_of_add_mul_eq (W := B n) (m₁ := m') (m₂ := m) (a₁ := m' + j) (a₂ := q)
            (by omega) hqB (by omega)
          subst hm_eq
          omega
    let S_post : Finset (Fin N → Bool) :=
      univ.filter fun Y ↦ GateCode.classicalRun (postCodes n) Y ∈ accepting N
    have hpost_iff : ∀ Y : Fin N → Bool,
        readBit Y (qAns n) = false →
        (∀ m' ≤ M n, readBit Y (qFlag n m') = decide (m = m')) →
        (Y ∈ S_post ↔ readBit Y (vOff n m) = true) := fun Y hYA hYF ↦ by
      rw [mem_filter]
      simp only [mem_univ, true_and, mem_accepting hN0,
        ← readBit_fin (GateCode.classicalRun (postCodes n) Y) ⟨0, hN0⟩]
      dsimp only [postCodes]
      rw [GateCode.classicalRun_append,
        GateCode.readBit_classicalRun_swapCodes (by dsimp [qAns]; omega)
          (by have hv0 := hvOff_le n 0 (by omega)
              dsimp [qAns, N, totWidth, vOff, vBase, scratchBase] at hv0 ⊢; omega)]
      let toffList := (List.range (M n + 1)).map fun m' ↦
        ((false, qAns n, [qFlag n m', vOff n m']) : GateCode)
      have htof_cls : GateCode.IsClassical N toffList :=
        (GateCode.IsClassical.append.mp (hpost_class n)).1
      rw [GateCode.readBit_classicalRun_of_forall_notMem htof_cls (fun g hg g' hg' ↦ by
          obtain ⟨m₁, _, rfl⟩ := List.mem_map.mp hg
          obtain ⟨m₂, _, rfl⟩ := List.mem_map.mp hg'
          simp [qFlag, vOff, vBase, scratchBase, qAns]; omega),
        hYA, List.foldl_map]
      have hfold : (List.range (M n + 1)).foldl
          (fun b m' ↦ b ^^ (decide (qAns n = qAns n) &&
            [qFlag n m', vOff n m'].all (readBit Y))) false =
          (List.range (M n + 1)).foldl
            (fun b m' ↦ b ^^ (readBit Y (qFlag n m') && readBit Y (vOff n m'))) false := by
        simp
      rw [hfold, GateCode.foldl_xor_range (M n + 1) m
        (fun m' ↦ readBit Y (qFlag n m') && readBit Y (vOff n m')) false
        (fun m' hm'_lt hne ↦ by rw [hYF m' (by omega)]; simp [hne.symm])]
      simp [Nat.lt_succ_of_le hm_le_n, hYF m hm_le_n]
    change V_X.acceptProb x (ket (z : Fin (V_X.witnessLength x.length) → Bool)) = _
    rw [UniformVerifierFamily.acceptProb_ket]
    unfold Quantum.acceptProb Circuit.run
    change measureProb (Circuit.eval (Circuit.ofCodes N
      (preCodes n ++ quantCodes n ++ postCodes n)) (ket X₀)) (accepting N) = _
    rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append,
      Circuit.eval_ofCodes_ket (hpre_class n),
      Circuit.measureProb_eval_ofCodes (hpost_class n)]
    change (∑ Y, if GateCode.classicalRun (postCodes n) Y ∈ accepting N then
      ‖(Circuit.eval (Circuit.ofCodes N (quantCodes n)) (ket X_pre)).ofLp Y‖ ^ 2 else 0) = _
    have hmp_eq : (∑ Y, if GateCode.classicalRun (postCodes n) Y ∈ accepting N then
        ‖(Circuit.eval (Circuit.ofCodes N (quantCodes n)) (ket X_pre)).ofLp Y‖ ^ 2 else 0) =
        measureProb (Circuit.eval (Circuit.ofCodes N (quantCodes n)) (ket X_pre)) S_post := by
      rw [measureProb, Finset.sum_filter]
    rw [hmp_eq]
    let hVw_N : ∀ m' < M n + 1, vOff n m' + V.width m' ≤ N := fun m' hm' ↦ by
      have h1 := hV_le_B n m' hm'
      have h2 := hvOff_le n m' hm'
      dsimp only [N]; omega
    let S_target : Finset (Fin N → Bool) := univ.filter fun Y ↦ readBit Y (vOff n m) = true
    have hquant_eq_S : measureProb (Circuit.eval (Circuit.ofCodes N (quantCodes n)) (ket X_pre))
        S_post =
        measureProb (Circuit.eval (Circuit.ofCodes N (quantCodes n)) (ket X_pre)) S_target := by
      have untouched : ∀ (K : ℕ) (hK : K ≤ M n + 1) (Y : Fin N → Bool),
          (Circuit.eval (Circuit.ofCodes N
            ((List.range K).flatMap fun m' ↦ (V.gates m').map (GateCode.shift (vOff n m'))))
            (ket X_pre)).ofLp Y ≠ 0 →
          readBit Y (qAns n) = false ∧ ∀ m' ≤ M n, readBit Y (qFlag n m') = decide (m = m') := by
        intro K
        induction K with
        | zero =>
          intro _ Y hne
          simp only [List.range_zero, List.flatMap_nil, Circuit.ofCodes, List.filterMap_nil,
            Circuit.eval_nil, ket_apply] at hne
          have hY : Y = X_pre := by by_contra h; exact hne (ite_eq_right h)
          subst hY
          exact ⟨hXpre_ans, hXpre_flag⟩
        | succ K ih =>
          intro hK Y hne
          simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            Circuit.ofCodes_append, Circuit.eval_append] at hne
          rw [Circuit.ofCodes_map_shift (hVw_N K hK) (V.wellFormed K)] at hne
          let ψK := Circuit.eval (Circuit.ofCodes N
            ((List.range K).flatMap fun m' ↦ (V.gates m').map (GateCode.shift (vOff n m'))))
            (ket X_pre)
          change ((Circuit.mapWires (blockEmb (vOff n K) (hVw_N K hK))
            (Circuit.ofCodes (V.width K) (V.gates K))).eval ψK).ofLp Y ≠ 0 at hne
          rw [← sum_smul_ket ψK, map_sum, WithLp.ofLp_sum, Finset.sum_apply] at hne
          obtain ⟨Z, _, hZ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            Circuit.eval_ket_apply, Circuit.matrix_mapWires] at hZ
          have hZ_nz : ψK.ofLp Z ≠ 0 := left_ne_zero_of_mul hZ
          have hagr : AgreeOff (blockEmb (vOff n K) (hVw_N K hK)) Y Z := by
            by_contra hna; exact right_ne_zero_of_mul hZ (ite_eq_right hna)
          obtain ⟨hZA, hZF⟩ := ih (Nat.le_of_succ_le hK) Z hZ_nz
          have hqA_eq : readBit Y (qAns n) = readBit Z (qAns n) := by
            have hltN : qAns n < N := by
              have hv0 := hvOff_le n 0 (by omega)
              dsimp [qAns, N, totWidth, vOff, vBase, scratchBase] at hv0 ⊢; omega
            rw [readBit_of_lt _ hltN, readBit_of_lt _ hltN]
            exact hagr ⟨qAns n, hltN⟩ fun i hi ↦ by
              have hv := congrArg Fin.val hi; simp [vOff, vBase, scratchBase, qAns] at hv; omega
          have hqF_eq : ∀ m' ≤ M n, readBit Y (qFlag n m') = readBit Z (qFlag n m') :=
            fun m' hm' ↦ by
              have hltN : qFlag n m' < N := by
                have hv0 := hvOff_le n 0 (by omega)
                dsimp [qFlag, qAns, N, totWidth, vOff, vBase, scratchBase] at hv0 ⊢; omega
              rw [readBit_of_lt _ hltN, readBit_of_lt _ hltN]
              exact hagr ⟨qFlag n m', hltN⟩ fun i hi ↦ by
                have hv := congrArg Fin.val hi
                simp [vOff, vBase, scratchBase, qFlag] at hv; omega
          exact ⟨hqA_eq.trans hZA, fun m' hm' ↦ (hqF_eq m' hm').trans (hZF m' hm')⟩
      rw [measureProb, measureProb, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hnz : (Circuit.eval (Circuit.ofCodes N (quantCodes n)) (ket X_pre)).ofLp Y = 0
      · simp [hnz]
      · obtain ⟨hYA, hYF⟩ := untouched (M n + 1) le_rfl Y hnz
        have hiff : (GateCode.classicalRun (postCodes n) Y ∈ accepting N) ↔
            readBit Y (vOff n m) = true := by
          have hp := hpost_iff Y hYA hYF
          simpa [S_post] using hp
        exact if_congr hiff rfl rfl
    rw [hquant_eq_S]
    have hpeel : ∀ (K : ℕ) (hK : K ≤ M n + 1),
        measureProb (Circuit.eval (Circuit.ofCodes N
          ((List.range K).flatMap fun m' ↦ (V.gates m').map (GateCode.shift (vOff n m'))))
          (ket X_pre)) S_target =
        if hmK : m < K then
          measureProb (Circuit.eval (Circuit.ofCodes N
            ((V.gates m).map (GateCode.shift (vOff n m)))) (ket X_pre)) S_target
        else measureProb (ket X_pre) S_target := by
      intro K
      induction K with
      | zero =>
        intro _
        simp [Circuit.ofCodes]
      | succ K ih =>
        intro hK
        simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          Circuit.ofCodes_append, Circuit.eval_append]
        by_cases hKm : K = m
        · have hcomm_prev : ∀ (r : ℕ) (hr : r ≤ K),
              Circuit.eval (Circuit.ofCodes N ((V.gates K).map (GateCode.shift (vOff n K))))
                (Circuit.eval (Circuit.ofCodes N
                  ((List.range r).flatMap fun m' ↦
                    (V.gates m').map (GateCode.shift (vOff n m')))) (ket X_pre)) =
              Circuit.eval (Circuit.ofCodes N
                ((List.range r).flatMap fun m' ↦
                  (V.gates m').map (GateCode.shift (vOff n m'))))
                (Circuit.eval (Circuit.ofCodes N ((V.gates K).map (GateCode.shift (vOff n K))))
                  (ket X_pre)) := by
            intro r
            induction r with
            | zero => intro _; simp [Circuit.ofCodes]
            | succ r ihr =>
              intro hr
              have hr_lt_M : r < M n + 1 := Nat.lt_of_lt_of_le hr (Nat.le_of_succ_le hK)
              simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                Circuit.ofCodes_append, Circuit.eval_append]
              rw [← ihr (Nat.le_of_succ_le hr)]
              let eK := blockEmb (vOff n K) (hVw_N K hK)
              let er := blockEmb (vOff n r) (hVw_N r hr_lt_M)
              let CK := Circuit.ofCodes (V.width K) (V.gates K)
              let Cr := Circuit.ofCodes (V.width r) (V.gates r)
              rw [Circuit.ofCodes_map_shift (hVw_N K hK) (V.wellFormed K),
                Circuit.ofCodes_map_shift (hVw_N r hr_lt_M) (V.wellFormed r)]
              let ψ := Circuit.eval (Circuit.ofCodes N
                ((List.range r).flatMap fun m' ↦ (V.gates m').map (GateCode.shift (vOff n m'))))
                (ket X_pre)
              change (CK.mapWires eK).eval ((Cr.mapWires er).eval ψ) =
                (Cr.mapWires er).eval ((CK.mapWires eK).eval ψ)
              have hdisj_Kr : ∀ i j, eK i ≠ er j := fun i j hij ↦ by
                have hv := congrArg Fin.val hij
                have hir : (j : ℕ) < B n := j.isLt.trans_le (hV_le_B n r hr_lt_M)
                have hmul := Nat.mul_le_mul_right (B n) hr
                rw [Nat.add_mul, Nat.one_mul] at hmul
                simp [eK, er, vOff] at hv
                omega
              conv_lhs => rw [← Circuit.eval_append, ← sum_smul_ket ψ, map_sum]
              conv_rhs => rw [← Circuit.eval_append, ← sum_smul_ket ψ, map_sum]
              simp only [map_smul]
              refine Finset.sum_congr rfl fun Z _ ↦ congrArg (ψ.ofLp Z • ·) ?_
              ext Y
              rw [Circuit.eval_ket_apply, Circuit.eval_ket_apply,
                Circuit.matrix_append, Circuit.matrix_append, Submonoid.coe_mul, Submonoid.coe_mul,
                Matrix.mul_apply, Matrix.mul_apply]
              simp only [Circuit.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
              let z₁ : Fin N → Bool := fun q ↦ if ∃ i, er i = q then Y q else Z q
              let z₂ : Fin N → Bool := fun q ↦ if ∃ i, eK i = q then Y q else Z q
              rw [Finset.sum_eq_single z₁, Finset.sum_eq_single z₂]
              · have hz1K : z₁ ∘ eK = Z ∘ eK :=
                  funext fun i ↦ ite_eq_right fun ⟨j, hj⟩ ↦ hdisj_Kr i j hj.symm
                have hz1r : z₁ ∘ er = Y ∘ er := funext fun j ↦ ite_eq_left ⟨j, rfl⟩
                have hz2K : z₂ ∘ eK = Y ∘ eK := funext fun i ↦ ite_eq_left ⟨i, rfl⟩
                have hz2r : z₂ ∘ er = Z ∘ er :=
                  funext fun j ↦ ite_eq_right fun ⟨i, hi⟩ ↦ hdisj_Kr i j hi
                have hcond : (AgreeOff er z₁ Z ∧ AgreeOff eK Y z₁) ↔
                    (AgreeOff eK z₂ Z ∧ AgreeOff er Y z₂) := by
                  have h1_iff : (AgreeOff er z₁ Z ∧ AgreeOff eK Y z₁) ↔
                      ∀ q, (∀ i, eK i ≠ q) → (∀ j, er j ≠ q) → Y q = Z q :=
                    ⟨fun ⟨_, h1⟩ q hK' hr' ↦ (h1 q hK').trans
                        (ite_eq_right (not_exists.mpr hr')),
                      fun h ↦ ⟨fun q hr' ↦ ite_eq_right (not_exists.mpr hr'),
                        fun q hK' ↦ by
                          by_cases hr' : ∃ j, er j = q
                          · exact (ite_eq_left hr').symm
                          · exact (h q hK' (forall_not_of_not_exists hr')).trans
                              (ite_eq_right hr').symm⟩⟩
                  have h2_iff : (AgreeOff eK z₂ Z ∧ AgreeOff er Y z₂) ↔
                      ∀ q, (∀ i, eK i ≠ q) → (∀ j, er j ≠ q) → Y q = Z q :=
                    ⟨fun ⟨_, h1⟩ q hK' hr' ↦ (h1 q hr').trans
                        (ite_eq_right (not_exists.mpr hK')),
                      fun h ↦ ⟨fun q hK' ↦ ite_eq_right (not_exists.mpr hK'),
                        fun q hr' ↦ by
                          by_cases hK' : ∃ i, eK i = q
                          · exact (ite_eq_left hK').symm
                          · exact (h q (forall_not_of_not_exists hK') hr').trans
                              (ite_eq_right hK').symm⟩⟩
                  exact h1_iff.trans h2_iff.symm
                rw [if_congr hcond rfl rfl, hz1K, hz1r, hz2K, hz2r]
                split_ifs
                · exact mul_comm _ _
                · rfl
              · intro w _ hw
                refine ite_eq_right fun ⟨h2, h1⟩ ↦ hw (funext fun q ↦ ?_)
                by_cases hq : ∃ i, eK i = q
                · obtain ⟨i, rfl⟩ := hq
                  exact (h1 (eK i) fun j hj ↦ hdisj_Kr i j hj.symm).symm.trans
                    (ite_eq_left ⟨i, rfl⟩).symm
                · exact (h2 q (forall_not_of_not_exists hq)).trans (ite_eq_right hq).symm
              · exact fun h ↦ absurd (mem_univ _) h
              · intro w _ hw
                refine ite_eq_right fun ⟨h2, h1⟩ ↦ hw (funext fun q ↦ ?_)
                by_cases hq : ∃ j, er j = q
                · obtain ⟨j, rfl⟩ := hq
                  exact (h1 (er j) fun i hi ↦ hdisj_Kr i j hi).symm.trans
                    (ite_eq_left ⟨j, rfl⟩).symm
                · exact (h2 q (forall_not_of_not_exists hq)).trans (ite_eq_right hq).symm
              · exact fun h ↦ absurd (mem_univ _) h
          rw [hcomm_prev K le_rfl]
          have hpeel_prev : ∀ (r : ℕ) (hr : r ≤ K) (ψ₀ : Qubits N),
              measureProb (Circuit.eval (Circuit.ofCodes N
                ((List.range r).flatMap fun m' ↦
                  (V.gates m').map (GateCode.shift (vOff n m')))) ψ₀) S_target =
              measureProb ψ₀ S_target := by
            intro r
            induction r with
            | zero => intro _ _; simp [Circuit.ofCodes]
            | succ r ihr =>
              intro hr ψ₀
              have hr_lt_M : r < M n + 1 := Nat.lt_of_lt_of_le hr (Nat.le_of_succ_le hK)
              simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
                Circuit.ofCodes_append, Circuit.eval_append]
              rw [Circuit.ofCodes_map_shift (hVw_N r hr_lt_M) (V.wellFormed r),
                measureProb_eval_mapWires_of_mem_iff _ _ S_target (fun y z' ↦ ?_),
                ihr (Nat.le_of_succ_le hr)]
              simp only [S_target, mem_filter, mem_univ, true_and]
              have hv_lt : vOff n m < N := by
                have hvK := hvOff_le n K hK; have hBp := hB_pos n; dsimp [N]; subst hKm; omega
              rw [readBit_of_lt _ hv_lt, readBit_of_lt _ hv_lt,
                glue_of_not _ _ _ (fun j hj ↦ by
                  have hv := congrArg Fin.val hj
                  have hjB : (j : ℕ) < B n := j.isLt.trans_le (hV_le_B n r hr_lt_M)
                  have hmul := Nat.mul_le_mul_right (B n) hr
                  rw [Nat.succ_mul] at hmul
                  simp [vOff, hKm] at hv hmul; omega)]
          rw [hpeel_prev K le_rfl, hKm, dite_eq_left (Nat.lt_succ_self m)]
        · rw [Circuit.ofCodes_map_shift (hVw_N K hK) (V.wellFormed K),
            measureProb_eval_mapWires_of_mem_iff _ _ S_target (fun y z' ↦ ?_),
            ih (Nat.le_of_succ_le hK)]
          · by_cases hmK : m < K
            · rw [dite_eq_left hmK, dite_eq_left (Nat.lt_succ_of_lt hmK)]
            · rw [dite_eq_right hmK, dite_eq_right (by omega)]
          · simp only [S_target, mem_filter, mem_univ, true_and]
            have hv_lt : vOff n m < N := by
              have hvm := hvOff_le n m (Nat.lt_succ_of_le hm_le_n)
              have hBp := hB_pos n; dsimp [N]; omega
            rw [readBit_of_lt _ hv_lt, readBit_of_lt _ hv_lt,
              glue_of_not _ _ _ (fun j hj ↦ by
                have hv := congrArg Fin.val hj
                have hjB : (j : ℕ) < B n := j.isLt.trans_le (hV_le_B n K hK)
                rcases lt_or_gt_of_ne hKm with hlt | hgt
                · have hmul := Nat.mul_le_mul_right (B n) (Nat.succ_le_of_lt hlt)
                  rw [Nat.succ_mul] at hmul
                  simp [vOff] at hv; omega
                · have hmul := Nat.mul_le_mul_right (B n) (Nat.succ_le_of_lt hgt)
                  rw [Nat.succ_mul] at hmul
                  simp [vOff] at hv; omega)]
    rw [hpeel (M n + 1) le_rfl, dite_eq_left (Nat.lt_succ_of_le hm_le_n),
      Circuit.ofCodes_map_shift (hVw_N m (Nat.lt_succ_of_le hm_le_n)) (V.wellFormed m)]
    let em := blockEmb (vOff n m) (hVw_N m (Nat.lt_succ_of_le hm_le_n))
    let Cm := Circuit.ofCodes (V.width m) (V.gates m)
    have hXm_comp : X_pre ∘ em =
        inputState (V.width m) (y ++ List.ofFn fun j : Fin (V.witnessLength m) ↦
          z ⟨j.val, Nat.lt_of_lt_of_le j.isLt hw_le⟩) := by
      funext i
      rw [Function.comp_apply, ← readBit_fin X_pre (em i), blockEmb_apply_val,
        Nat.add_comm (i : ℕ), hXpre_block_m i i.isLt,
        ← readBit_inputState (by have := V.add_witnessLength_le m; simp [hy_len]; omega),
        readBit_fin]
    rw [measureProb, Finset.sum_filter]
    have hterm_m : ∀ Y : Fin N → Bool,
        (if readBit Y (vOff n m) = true then
          ‖(Cm.mapWires em).eval (ket X_pre) |>.ofLp Y‖ ^ 2 else 0) =
        if AgreeOff em Y X_pre then
          (if Y ∘ em ∈ accepting (V.width m) then
            ‖(Cm.eval (ket (X_pre ∘ em))).ofLp (Y ∘ em)‖ ^ 2 else 0)
        else 0 := fun Y ↦ by
      have hw0_m : 0 < V.width m := V.width_pos m
      have hv_lt : vOff n m < N := by
        have hvm := hvOff_le n m (Nat.lt_succ_of_le hm_le_n)
        have hBp := hB_pos n; dsimp [N]; omega
      have hacc : readBit Y (vOff n m) = true ↔ Y ∘ em ∈ accepting (V.width m) := by
        rw [mem_accepting hw0_m, readBit_of_lt _ hv_lt]
        exact Iff.of_eq (congrArg (· = true) (congrArg Y (Fin.ext (by simp [em]))))
      rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ← Circuit.eval_ket_apply]
      by_cases hA : AgreeOff em Y X_pre
      · simp only [hA, ↓reduceIte, hacc]
      · simp [hA]
    refine (Finset.sum_congr rfl fun Y _ ↦ hterm_m Y).trans ?_
    rw [sum_agreeOff_comp em X_pre fun u ↦
        if u ∈ accepting (V.width m) then ‖(Cm.eval (ket (X_pre ∘ em))).ofLp u‖ ^ 2 else 0,
      hXm_comp, V.acceptProb_ket]
    unfold Quantum.acceptProb measureProb Circuit.run
    rw [← Finset.univ_inter (accepting (V.width m)), ← Finset.filter_mem_eq_inter,
      Finset.sum_filter]
    simp [Cm, y, m]
  refine mem_PromiseQCMA_iff.mpr ⟨V_X, fun a ↦ ⟨fun ha ↦ ?_, fun ha z ↦ ?_⟩⟩
  · obtain ⟨zm, hzm⟩ := (hV (f a)).1 (hyes ha)
    have hm_le : (encB (f a)).length ≤ M (encA a).length := hlen_le a
    have hw_le : V.witnessLength (encB (f a)).length ≤ W_wit (encA a).length :=
      hwit_le (encA a).length _ (Nat.lt_succ_of_le hm_le)
    let z : Fin (W_wit (encA a).length) → Bool := fun k ↦
      if hk : k.val < V.witnessLength (encB (f a)).length then zm ⟨k.val, hk⟩ else false
    refine ⟨z, ?_⟩
    rw [hVX_ket a z]
    have hzm_eq : (fun j : Fin (V.witnessLength (encB (f a)).length) ↦
        z ⟨j.val, Nat.lt_of_lt_of_le j.isLt hw_le⟩) = zm := by
      funext j
      simp [z, j.isLt]
    rwa [hzm_eq]
  · rw [hVX_ket a z]
    exact (hV (f a)).2 (hno ha) _

/-- **`QCMA` is closed under polynomial-time many-one reductions**. -/
theorem polyTimeReducible_mem_QCMA {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hAB : Cslib.Complexity.PolyTimeReducible encA encB A B) (hB : B ∈ QCMA encB) :
    A ∈ QCMA encA :=
  mem_QCMA_iff_ofSet.mpr <|
    polyTimeReducible_mem_PromiseQCMA (PromiseProblem.polyTimeReducible_ofSet_iff.mpr hAB)
      (mem_QCMA_iff_ofSet.mp hB)

/-- If `X` is `PromiseQCMA`-hard, `X` reduces to `Y` in polynomial time, and
`Y ∈ PromiseQCMA(2 / 3, 1 / 3)`, then `Y` is `PromiseQCMA`-complete. -/
theorem PromiseQCMAComplete.of_polyTimeReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {X : PromiseProblem α} {Y : PromiseProblem β}
    (hX : PromiseQCMAHard encA X)
    (hXY : PromiseProblem.PolyTimeReducible encA encB X Y)
    (hY : Y ∈ PromiseQCMA (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 3) encB) :
    PromiseQCMAComplete encB Y :=
  promiseQCMAComplete_iff.mpr ⟨hY, hX.trans hXY⟩

private theorem exists_polyTimeReducible_mem_QCMA_witness :
    ∃ A B : Set Bool, Cslib.Complexity.PolyTimeReducible encBool encBool A B ∧
      A ∈ QCMA encBool ∧ B ∈ QCMA encBool ∧ A.Nonempty ∧ Aᶜ.Nonempty := by
  have hB : ({true} : Set Bool) ∈ QCMA encBool := by
    refine BQP_subset_QCMA (P_subset_BQP ?_)
    rw [mem_P]
    exact ⟨id, ComputableInPolyTime.id', fun b ↦ ⟨fun h ↦ h, fun h ↦ h⟩⟩
  have hred : Cslib.Complexity.PolyTimeReducible encBool encBool ({false} : Set Bool) {true} := by
    refine ⟨Bool.not, ?_, fun b ↦ ?_⟩
    · fun_prop
    · cases b <;> simp
  exact ⟨{false}, {true}, hred, polyTimeReducible_mem_QCMA hred hB, hB,
    ⟨false, rfl⟩, ⟨true, Bool.noConfusion⟩⟩

end ReductionClosure

end PaperLib.Complexity
