module

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.SharpSAT
public import PaperLib.Computability.Complexity.ApproximateCounting.Composition
public import PaperLib.Computability.Complexity.RPCollapse

import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Normalization
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith

/-!
# Downward Closure of `FPRAS` under `AP`-Reductions and Complexity Collapses

Establishes downward closure of `PromiseFPRAS` and `FPRAS` under approximation-preserving (`AP`)
reductions, `#P`-AP-hardness transfer from `SharpSAT`, and the complexity collapses `RP = NP`
(randomized) and `P = NP` (deterministic):

1. **Closure of `PromiseFPRAS` (`PromiseAPReducible.mem_PromiseFPRAS`)**: deduced by composing
   `(PA, f) ≤_AP (PB, g)` with the zero-query `AP`-reduction from any `PromiseFPRAS` problem to the
   constant-zero counting problem on `Unit`.
2. **Cook–Levin `#P`-AP Hardness (`sharpPHardPromiseAP_of_sharpSAT_promiseAPReducible`)**:
   `SharpSAT ≤_AP (PB, g)` implies `#P`-AP hardness via `CookLevin.SharpSAT_sharpPHard`.
3. **Complexity Collapses**:
   * `sat_mem_BPP_of_sharpSAT_mem_FPRAS`: `SharpSAT ∈ FPRAS encCNF` implies `SAT ∈ BPP encCNF`.
   * `rp_eq_np_of_sharpPHardPromiseAP_of_mem_PromiseFPRAS`: if `(PB, g)` is `#P`-hard under
     `AP`-reductions and admits a `PromiseFPRAS`, then `RP enc = NP enc` for every encoding `enc`.
   * `p_eq_np_of_sharpSAT_mem_FPTAS`: if `SharpSAT ∈ FPTAS encCNF`, then `P enc = NP enc` for every
     encoding `enc`.

## Main results

* `PaperLib.Computability.PromiseAPReducible.mem_PromiseFPRAS`,
  `PaperLib.Computability.APReducible.mem_FPRAS`.
* `PaperLib.Computability.SharpPHardPromiseAP.trans`,
  `PaperLib.Computability.sharpPHardPromiseAP_of_sharpSAT_promiseAPReducible`.
* `PaperLib.Computability.sat_mem_BPP_of_sharpSAT_mem_FPRAS`,
  `PaperLib.Computability.rp_eq_np_of_sharpPHardPromiseAP_of_mem_PromiseFPRAS`,
  `PaperLib.Computability.p_eq_np_of_sharpSAT_mem_FPTAS`.

## References

* Martin Dyer, Leslie Ann Goldberg, Catherine Greenhill, and Mark Jerrum, *The relative complexity
  of approximate counting problems*, Algorithmica 38(3):471–500, 2004,
  doi:10.1007/s00453-003-1073-y, Lemma 1 & Section 2.
* Rajeev Motwani and Prabhakar Raghavan, *Randomized Algorithms*, Cambridge University Press,
  1995, ISBN 978-0-521-47465-8, Exercise 1.15 & Chapter 11.
-/

public section

namespace PaperLib.Computability

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Probability Turing.MultiTapeTM

private def encUnit : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

/-- Every `PromiseFPRAS` problem `AP`-reduces (making zero oracle calls) to the constant-zero
counting problem on `Unit`. -/
private theorem promiseAPReducible_zero_of_mem_PromiseFPRAS {β : Type}
    {encB : β ↪ List Bool} {PB : Set β} {g : β → ℕ}
    (hg : g ∈ PromiseFPRAS encB PB) :
    PromiseAPReducible encB encUnit PB Set.univ g (fun _ => 0) := by
  obtain ⟨Z, hZ_ppt, hZ_prob⟩ := mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS.1 hg
  intro _B
  refine ⟨fun yq => ProbOracleComp.sample (Z yq.1 yq.2), hZ_ppt.isOraclePPTOn,
    fun y hy q hq => ⟨ProbOracleComp.QueriesSatisfy.sample _, fun _O _hO => ?_⟩⟩
  rw [ProbOracleComp.runWith_sample, _root_.PMF.map_comp]
  have hid : (Prod.fst ∘ fun p : ℕ × ℕ => (p, ())) = id := rfl
  rw [hid, _root_.PMF.map_id]
  exact hZ_prob y hy q hq

/-- Any problem `AP`-reducible to the constant-zero counting problem on `Unit` admits a
`PromiseFPRAS`. -/
private theorem mem_PromiseFPRAS_of_promiseAPReducible_zero {α : Type}
    {encA : α ↪ List Bool} {PA : Set α} {f : α → ℕ}
    (hred : PromiseAPReducible encA encUnit PA Set.univ f (fun _ => 0)) :
    f ∈ PromiseFPRAS encA PA := by
  obtain ⟨M, hM_ppt, hM_spec⟩ := hred (Polynomial.C 4)
  let rep0 : List Bool := encPair encNat encNat (0, 1)
  have hrep0_len : rep0.length ≤ 4 := by
    simp [rep0, encNat_apply]
  let Z (x : α) (p : ℕ) : ProbComp (ℕ × ℕ) :=
    OracleComp.interpret
      (OracleComp.sumHandler (fun n => ProbComp.unifFin n) (fun _ => pure rep0))
      (M (x, p))
  have hZ_ppt : IsPPTOn (encPair encA encUnary) (encPair encNat encNat) (Function.uncurry Z) := by
    have hopen : IsOraclePPTOn (Operation := Empty) (encPair encA encUnary) (encPair encNat encNat)
        (fun xp : α × ℕ => OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (fun _ => (pure rep0 : WordOracleComp Empty (List Bool))))
          (M xp)) :=
      hM_ppt.interpret_preprocess_open' (operationEncoding := encUnit)
        (handler := fun _ _ => pure rep0) (prepare := id) (resources := fun _ _ => 4)
        ComputableInPolyTime.id'
        ((ComputableInPolyTime.const rep0).isOraclePPTOn)
        (ComputableInPolyTime.const 4) fun _ _ _ hr => by
          rw [OracleComp.eq_of_mem_supportWith_pure hr]
          exact hrep0_len
    have hsample_eq :
        (fun xp : α × ℕ => ProbOracleComp.sample (Z xp.1 xp.2)) =
        (fun xp : α × ℕ => OracleComp.interpret
          (OracleComp.sumHandler (fun n => ProbOracleComp.sample (ProbComp.unifFin n))
            (fun _ => (pure rep0 : WordOracleComp Empty (List Bool))))
          (M xp)) := by
      funext ⟨x, p⟩
      dsimp only [Z, ProbOracleComp.sample]
      rw [OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
      congr 1
      funext q
      cases q <;> simp [OracleComp.sumHandler, OracleComp.substitute_eq_interpret]
    exact (hsample_eq ▸ hopen).isPPTOn
  refine mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS.2 ⟨Z, hZ_ppt, fun x hx p hp => ?_⟩
  have hO0_valid : IsBoundedValidOracle encUnit Set.univ (fun _ => 0)
      (Polynomial.C 4) (fun _ => rep0) := by
    intro _ _ q _
    refine ⟨0, 1, rfl, ⟨Nat.zero_lt_one, by simp⟩, ?_⟩
    rw [Polynomial.eval_C]
    exact hrep0_len
  have hprob := (hM_spec x hx p hp).2 (fun _ => rep0) hO0_valid
  have heval_eq :
      ProbComp.eval (Z x p) =
        (ProbOracleComp.runWith (fun _ _ => _root_.PMF.pure (rep0, ())) (M (x, p)) ()).map
          Prod.fst := by
    have hro := ProbOracleComp.runWith_readOnly (fun _ (_ : Unit) => _root_.PMF.pure rep0)
      (M (x, p)) ()
    have h1 := congrArg (_root_.PMF.map Prod.fst) hro
    simp only [_root_.PMF.map_comp, show (Prod.fst ∘ fun p : ℕ × ℕ => (p, ())) = id from rfl,
      _root_.PMF.map_id, OracleComp.evalWith_eq_interpret] at h1
    have h2 :
        ProbOracleComp.runWith (fun _ _ => _root_.PMF.pure (rep0, ())) (M (x, p)) () =
          ProbOracleComp.runWith (fun _ st => (_root_.PMF.pure rep0).map (·, st))
            (M (x, p)) () := by
      congr 1
      funext _ st
      cases st
      simp
    rw [h2, h1]
    dsimp only [Z]
    rw [ProbComp.eval_interpret]
    congr 1
    funext q
    cases q <;> simp [OracleComp.sumHandler, ProbComp.eval_unifFin, ProbComp.unifOracle]
  rwa [heval_eq]

/-- **`PromiseFPRAS` is closed downwards under `PromiseAPReducible`** (Dyer, Goldberg, Greenhill,
and Jerrum 2004, Lemma 1). -/
theorem PromiseAPReducible.mem_PromiseFPRAS {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {PA : Set α} {PB : Set β}
    {f : α → ℕ} {g : β → ℕ}
    (hfg : PromiseAPReducible encA encB PA PB f g)
    (hg : g ∈ PromiseFPRAS encB PB) :
    f ∈ PromiseFPRAS encA PA :=
  mem_PromiseFPRAS_of_promiseAPReducible_zero
    (hfg.trans (promiseAPReducible_zero_of_mem_PromiseFPRAS hg))

/-- Total `FPRAS` is closed downwards under `APReducible`. -/
theorem APReducible.mem_FPRAS {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : α → ℕ} {g : β → ℕ}
    (hfg : APReducible encA encB f g) (hg : g ∈ Cslib.Complexity.FPRAS encB) :
    f ∈ Cslib.Complexity.FPRAS encA := by
  rw [← promiseFPRAS_univ_eq] at hg ⊢
  exact PromiseAPReducible.mem_PromiseFPRAS hfg hg

/-- `#P`-hardness under `AP`-reductions transfers along `PromiseAPReducible`. -/
theorem SharpPHardPromiseAP.trans {β γ : Type}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} {PB : Set β} {PC : Set γ}
    {g : β → ℕ} {h : γ → ℕ}
    (hg : SharpPHardPromiseAP encB PB g)
    (hgh : PromiseAPReducible encB encC PB PC g h) :
    SharpPHardPromiseAP encC PC h :=
  fun encA f hf => (hg encA f hf).trans hgh

/-- **Cook–Levin criterion for `#P`-AP hardness**: if `SharpSAT` reduces to `(PB, g)` under
`PromiseAPReducible`, then `(PB, g)` is `#P`-hard under `AP`-reductions. -/
theorem sharpPHardPromiseAP_of_sharpSAT_promiseAPReducible {β : Type}
    {encB : β ↪ List Bool} {PB : Set β} {g : β → ℕ}
    (hSAT : PromiseAPReducible encCNF encB Set.univ PB SharpSAT g) :
    SharpPHardPromiseAP encB PB g := by
  intro α encA f hf
  exact PromiseAPReducible.trans
    (ParsimoniousReducible.apReducible (CookLevin.SharpSAT_sharpPHard encA f hf)) hSAT

/-- **From `SharpSAT ∈ FPRAS` to `SAT ∈ BPP`**: running an `FPRAS` for `SharpSAT` at `p = 2`
(`ε = 1 / 2`) and `t = 2` (`δ = 1 / 4`) and testing `0 < num` decides `SAT` with two-sided error
at most `1 / 4 ≤ 1 / 3`. -/
theorem sat_mem_BPP_of_sharpSAT_mem_FPRAS (hFPRAS : SharpSAT ∈ Cslib.Complexity.FPRAS encCNF) :
    SAT ∈ BPP encCNF := by
  rw [← promiseFPRAS_univ_eq] at hFPRAS
  obtain ⟨Z, hZ_ppt, hZ_prob⟩ := mem_PromiseFPRAS_iff_exists_isBoundedErrorFPRAS.1 hFPRAS
  let testPos : CNF ℕ → ProbComp Bool := fun φ =>
    (fun out : ℕ × ℕ => decide (0 < out.1)) <$> Z φ 2
  have htest_ppt : IsPPTOn encCNF encBool testPos := by
    have hprep : ComputableInPolyTime (fun φ : CNF ℕ => (φ, (2 : ℕ)))
        encCNF (encPair encCNF encUnary) :=
      ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2)
    have hpos_poly : ComputableInPolyTime (fun out : ℕ × ℕ => decide (0 < out.1))
        (encPair encNat encNat) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.fst encNat encNat)
    exact (hZ_ppt.preprocess hprep).map hpos_poly
  obtain ⟨c, d, evalB, hevalB, hlaw⟩ := htest_ppt.exists_seeded_evaluator
  let pPoly : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  refine mem_BPP.2 ⟨pPoly, fun x => evalB x.1 x.2, hevalB, fun φ => ⟨fun hφ => ?_, fun hφ => ?_⟩⟩
  · have hc_pos : 0 < SharpSAT φ := SharpSAT.mem_SAT_iff.1 hφ
    have hsub :
        {out : ℕ × ℕ | ApproxWithin (SharpSAT φ) 2 out.1 out.2} ⊆
          (fun out : ℕ × ℕ => decide (0 < out.1)) ⁻¹' {true} := by
      rintro ⟨num, den⟩ ⟨_, hle⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq]
      by_contra hnum0
      have hn0 : num = 0 := Nat.eq_zero_of_not_pos hnum0
      subst hn0
      have habs : |(SharpSAT φ : ℝ)| = (SharpSAT φ : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, habs] at hle
      have hcR : (1 : ℝ) ≤ (SharpSAT φ : ℝ) := by exact_mod_cast hc_pos
      linarith
    have hprob34 : (3 / 4 : ℝ) ≤ ((ProbComp.eval (testPos φ)).toOuterMeasure {true}).toReal := by
      dsimp only [testPos]
      rw [ProbComp.eval_map]
      refine (hZ_prob φ trivial 2 (by norm_num)).trans ?_
      have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono (ProbComp.eval (Z φ 2)) hsub
      simpa only [_root_.PMF.toOuterMeasure_map_apply] using hmono
    set W := c * ((encCNF φ).length + 1) ^ d
    have hp_eval : pPoly.eval (encCNF φ).length = W := by
      simp [pPoly, W]
    rw [BoundedErrorAt, hp_eval]
    have hlaw_φ : ProbComp.eval (testPos φ) = (BitString.uniformList W).map (evalB φ) := hlaw φ
    rw [hlaw_φ, BitString.toOuterMeasure_map_uniformList_toReal,
      le_div_iff₀ (by positivity)] at hprob34
    have hprob34' : (3 / 4 : ℝ) * (2 : ℝ) ^ W ≤
        ((Finset.univ.filter fun r : BitString W =>
          evalB φ (List.ofFn r) = true).card : ℝ) := by
      refine hprob34.trans_eq (congrArg Nat.cast ?_)
      refine Finset.card_bij (fun r _ => r) ?_ (fun _ _ _ _ h => h) ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hr ⊢
        exact hr
      · intro r hr
        refine ⟨r, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hr ⊢
        exact hr
    have hreal : (2 : ℝ) * (2 : ℝ) ^ W ≤
        3 * ((Finset.univ.filter fun r : BitString W =>
          evalB φ (List.ofFn r) = true).card : ℝ) := by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ W by positivity]
    exact_mod_cast hreal
  · have hc0 : SharpSAT φ = 0 := Nat.eq_zero_of_not_pos (mt SharpSAT.mem_SAT_iff.2 hφ)
    have hsub :
        {out : ℕ × ℕ | ApproxWithin (SharpSAT φ) 2 out.1 out.2} ⊆
          (fun out : ℕ × ℕ => decide (0 < out.1)) ⁻¹' {false} := by
      rintro ⟨num, den⟩ happ
      change ApproxWithin (SharpSAT φ) 2 num den at happ
      rw [hc0] at happ
      have hn0 : num = 0 := ApproxWithin.num_eq_zero happ
      simp [hn0]
    have hprob34 : (3 / 4 : ℝ) ≤ ((ProbComp.eval (testPos φ)).toOuterMeasure {false}).toReal := by
      dsimp only [testPos]
      rw [ProbComp.eval_map]
      refine (hZ_prob φ trivial 2 (by norm_num)).trans ?_
      have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono (ProbComp.eval (Z φ 2)) hsub
      simpa only [_root_.PMF.toOuterMeasure_map_apply] using hmono
    set W := c * ((encCNF φ).length + 1) ^ d
    have hp_eval : pPoly.eval (encCNF φ).length = W := by
      simp [pPoly, W]
    rw [BoundedErrorAt, hp_eval]
    have hlaw_φ : ProbComp.eval (testPos φ) = (BitString.uniformList W).map (evalB φ) := hlaw φ
    rw [hlaw_φ, BitString.toOuterMeasure_map_uniformList_toReal,
      le_div_iff₀ (by positivity)] at hprob34
    have hprob34' : (3 / 4 : ℝ) * (2 : ℝ) ^ W ≤
        ((Finset.univ.filter fun r : BitString W =>
          evalB φ (List.ofFn r) = false).card : ℝ) := by
      refine hprob34.trans_eq (congrArg Nat.cast ?_)
      refine Finset.card_bij (fun r _ => r) ?_ (fun _ _ _ _ h => h) ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hr ⊢
        exact hr
      · intro r hr
        refine ⟨r, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff] at hr ⊢
        exact hr
    have hreal : (2 : ℝ) * (2 : ℝ) ^ W ≤
        3 * ((Finset.univ.filter fun r : BitString W =>
          evalB φ (List.ofFn r) = false).card : ℝ) := by
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ W by positivity]
    exact_mod_cast hreal

/-- **Main Approximate-Counting Complexity Collapse (`#P`-AP-hard + `FPRAS` → `RP = NP`)**:
if a promise counting problem `(PB, g)` is `#P`-hard under `AP`-reductions and admits a
`PromiseFPRAS`, then `RP enc = NP enc` for every type `α` and injective encoding `enc`. -/
theorem rp_eq_np_of_sharpPHardPromiseAP_of_mem_PromiseFPRAS {β : Type}
    {encB : β ↪ List Bool} {PB : Set β} {g : β → ℕ}
    (hHard : SharpPHardPromiseAP encB PB g)
    (hFPRAS : g ∈ PromiseFPRAS encB PB)
    {α : Type} (enc : α ↪ List Bool) :
    RP enc = NP enc := by
  have hSAT_red : PromiseAPReducible encCNF encB Set.univ PB SharpSAT g :=
    hHard encCNF SharpSAT SharpSAT.mem_SharpP
  have hSAT_fpras : SharpSAT ∈ Cslib.Complexity.FPRAS encCNF := by
    rw [← promiseFPRAS_univ_eq]
    exact hSAT_red.mem_PromiseFPRAS hFPRAS
  exact RP_eq_NP_of_SAT_mem_BPP (sat_mem_BPP_of_sharpSAT_mem_FPRAS hSAT_fpras) enc

/-- **Deterministic `FPTAS` Collapse (`SharpSAT ∈ FPTAS → P = NP`)**: if `SharpSAT` admits a
deterministic `FPTAS`, then `SAT ∈ P encCNF` and `P enc = NP enc` for every encoding `enc`. -/
theorem p_eq_np_of_sharpSAT_mem_FPTAS (hFPTAS : SharpSAT ∈ FPTAS encCNF)
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  obtain ⟨A, hA_poly, hA_app⟩ := hFPTAS
  let D (φ : CNF ℕ) : Bool := decide (0 < (A φ 2).1)
  have hD_poly : ComputableInPolyTime D encCNF encBool := by
    have hprep : ComputableInPolyTime (fun φ : CNF ℕ => (φ, (2 : ℕ)))
        encCNF (encPair encCNF encUnary) :=
      ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2)
    have hpos : ComputableInPolyTime (fun out : ℕ × ℕ => decide (0 < out.1))
        (encPair encNat encNat) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.fst encNat encNat)
    exact hpos.comp (hA_poly.comp hprep)
  have hSAT_P : SAT ∈ P encCNF := by
    refine mem_P.2 ⟨D, hD_poly, fun φ => ?_⟩
    have happ := hA_app φ trivial 2 (by norm_num)
    dsimp only [D]
    rw [decide_eq_true_iff]
    constructor
    · intro hφ
      have hc_pos : 0 < SharpSAT φ := SharpSAT.mem_SAT_iff.1 hφ
      by_contra hn0
      have h0 : (A φ 2).1 = 0 := Nat.eq_zero_of_not_pos hn0
      rcases happ with ⟨_, hle⟩
      rw [h0] at hle
      have habs : |(SharpSAT φ : ℝ)| = (SharpSAT φ : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg, habs] at hle
      have hcR : (1 : ℝ) ≤ (SharpSAT φ : ℝ) := by exact_mod_cast hc_pos
      linarith
    · intro hpos_num
      rw [SharpSAT.mem_SAT_iff]
      by_contra hc0
      have h0 : SharpSAT φ = 0 := Nat.eq_zero_of_not_pos hc0
      rw [h0] at happ
      exact Nat.ne_of_gt hpos_num (ApproxWithin.num_eq_zero happ)
  refine Set.Subset.antisymm P_subset_NP fun S hS => ?_
  exact (CookLevin.SAT_npHard enc S hS).mem_P hSAT_P

-- Non-vacuity check: the constant-zero counting problem on `Bool` belongs to `PromiseFPRAS` and
-- pulls back along `PromiseAPReducible.refl`.
example : (fun _ : Bool => 0) ∈ PromiseFPRAS encBool Set.univ :=
  (PromiseAPReducible.refl encBool Set.univ (fun _ => 0)).mem_PromiseFPRAS
    (promiseFPTAS_subset_promiseFPRAS
      ⟨fun _ _ => (0, 1), ComputableInPolyTime.const (0, 1),
        fun _ _ _ _ => ⟨Nat.zero_lt_one, by simp⟩⟩)

end PaperLib.Computability
