module

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy
public import PaperLib.Computability.ParameterizedComplexity.LongestCommonSubsequence.PinchedGadget

import CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.ListsUpTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.Sublists

/-!
# `W[2]`-Hardness of Longest Common Subsequence Parameterized by Number of Strings

Bodlaender, Downey, Fellows, and Wareham (1995) proved that `LongestCommonSubsequence`
parameterized by the number of input strings `r = strings.length` is `W[2]`-hard (and hard for all
`W[t]`). Under standard Lean axioms, we formalize an fpt-reduction `wcsTwoToLCS` from bounded-depth
weft-`2` weighted circuit satisfiability `Cslib.Complexity.WCS 2 d` to `LongestCommonSubsequence`
using `PaperLib.Complexity.pinchedLCS`, producing at most `2 * (k + 1) ^ 2 ^ (d + 1) + 4` strings
and establishing `WHard 2 encLCSInstance (fun x ↦ x.strings.length) LongestCommonSubsequence`.

## Main definitions

* `PaperLib.Complexity.topClaimsValid`, `PaperLib.Complexity.subClaimsValid`,
  `PaperLib.Complexity.topCerts`, `PaperLib.Complexity.subCerts`,
  `PaperLib.Complexity.bracketsFor`: candidate weft-2 top certificates, weft-1 check
  sub-certificates, and index-projected gap brackets.
* `PaperLib.Complexity.wcsTwoCore`, `PaperLib.Complexity.wcsTwoToLCS`: fpt-reduction from
  `WCS 2 d` to `LongestCommonSubsequence`.

## Main results

* `PaperLib.Complexity.wcsTwoToLCS_strings_length_le`: parameter bound
  `(wcsTwoToLCS d x).strings.length ≤ 2 * (x.weight + 1) ^ 2 ^ (d + 1) + 4`.
* `PaperLib.Complexity.wcsTwoToLCS_mem_iff`: correctness of `wcsTwoToLCS`.
* `PaperLib.Complexity.computableInPolyTime_wcsTwoToLCS`: polynomial-time computability of
  `wcsTwoToLCS d` for each fixed depth `d`.
* `PaperLib.Complexity.fptReducible_WCS_two_LCS`: `WCS 2 d` fpt-reduces to
  `LongestCommonSubsequence` parameterized by `strings.length`.
* `PaperLib.Complexity.LongestCommonSubsequence_wTwoHard`: `LongestCommonSubsequence` is `W[2]`-hard
  for parameter `strings.length` (Bodlaender, Downey, Fellows, and Wareham 1995).

## References

* H. L. Bodlaender, R. G. Downey, M. R. Fellows, and H. T. Wareham, *The parameterized complexity
  of sequence alignment and consensus*, Theoretical Computer Science 147(1–2):31–54, 1995,
  `doi:10.1016/0304-3975(94)00251-D`.
* R. G. Downey and M. R. Fellows, *Fundamentals of Parameterized Complexity*, Springer, 2013,
  `doi:10.1007/978-1-4471-5559-1`.
-/

public section

namespace PaperLib

namespace Complexity

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.Unbounded
open Cslib.Complexity Turing.MultiTapeTM
open scoped List

/-! ### Weft-2 top certificates and weft-1 check sub-certificates -/

private theorem kleeneOp_of_claimable' {g : Unbounded.Op × List ℕ} {b : Bool}
    (hb : WeftOne.claimable g = some b) {l : List (Option Bool)} (hl : some (!b) ∈ l) :
    kleeneOp g.1 l = some (!b) := by
  rcases g with ⟨_ | m | m, args⟩
  · simp [WeftOne.claimable] at hb
  · obtain rfl := Option.some.inj hb
    exact kleeneAnd_of_mem hl
  · obtain rfl := Option.some.inj hb
    exact kleeneOr_of_mem hl

/-- Top-level certificate check for wire `o` (requiring Kleene output `some true` under
override). -/
def topClaimsValid (n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ)
    (claims : List (ℕ × Bool)) : Bool :=
  decide ((kleeneEval (WeftOne.claimInputs n claims)
    (WeftOne.overrideGates n claims gates)).getD o none = some true)

/-- Weft-1 sub-certificate check for wire-value check `e = (w, b)` (Kleene output `some b` and all
checks at small depth `≤ d`). -/
def subClaimsValid (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (e : ℕ × Bool)
    (claims : List (ℕ × Bool)) : Bool :=
  decide ((kleeneEval (WeftOne.claimInputs n claims)
      (WeftOne.overrideGates n claims gates)).getD e.1 none = some e.2) &&
    (claims.flatMap (WeftOne.claimChecks n gates)).all fun q ↦
      decide ((WeftOne.smallDepths d n gates).getD q.1 (d + 1) ≤ d)

/-- Candidate top-level certificates of size `≤ 2 ^ d` valid for output `o`. -/
def topCerts (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ) :
    List (List (ℕ × Bool)) :=
  ((WCS.ToClique.claimUniverse n gates.length).listsUpTo (2 ^ d)).filter
    (topClaimsValid n gates o)

/-- Candidate weft-1 sub-certificates of size `≤ 2 ^ d` valid for check `e`. -/
def subCerts (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (e : ℕ × Bool) :
    List (List (ℕ × Bool)) :=
  ((WCS.ToClique.claimUniverse n gates.length).listsUpTo (2 ^ d)).filter
    (subClaimsValid d n gates e)

/-- Candidate brackets in `brackets d n k` having index projection `C`. -/
def bracketsFor (d n k : ℕ) (C : List ℕ) : List (List (ℕ × ℕ)) :=
  (WCS.ToClique.brackets d n k).filter fun P ↦ P.map Prod.fst == C

private theorem eval_of_override_checks {n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {e : ℕ × Bool}
    {claims : List (ℕ × Bool)}
    (hk : (kleeneEval (WeftOne.claimInputs n claims)
      (WeftOne.overrideGates n claims gates)).getD e.1 none = some e.2)
    {x : List Bool} (hx : x.length = n)
    (hchecks : ∀ q ∈ claims.flatMap (WeftOne.claimChecks n gates),
      (evalCode Unbounded.interpretation false x gates).getD q.1 false = q.2) :
    (evalCode Unbounded.interpretation false x gates).getD e.1 false = e.2 := by
  have hcl : ∀ c ∈ claims, (c.1 < n ∨ WeftOne.claimable (WeftOne.gateAt n gates c.1) = some c.2) →
      (evalCode Unbounded.interpretation false x gates).getD c.1 false = c.2 := by
    intro c hc hcases
    rcases Nat.lt_or_ge c.1 n with hlt | hge
    · exact hchecks c (List.mem_flatMap.2 ⟨c, hc, by simp [WeftOne.claimChecks, hlt]⟩)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hge
      have hb := hcases.resolve_left hge.not_gt
      have hlt' : ¬n + j < n := by omega
      rcases hg : gates[j]? with _ | g
      · simp [WeftOne.gateAt, hj, List.getD_eq_getElem?_getD, hg, WeftOne.claimable] at hb
      rw [hj, WeftOne.gateAt_add hg] at hb
      rw [hj, WeftOne.getD_evalCode_eq_iff_of_claimable h hx hg hb]
      exact fun c' hc' ↦ hchecks (c', c.2)
        (List.mem_flatMap.2
          ⟨c, hc, by simp [WeftOne.claimChecks, hj, WeftOne.gateAt_add hg, hb, hlt', hc']⟩)
  exact (approx_some.1 (hk ▸ WeftOne.approx_override h hx hcl e.1)).symm

private theorem claimChecks_lt {n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {c e : ℕ × Bool}
    (hc : c.1 < n + gates.length) (he : e ∈ WeftOne.claimChecks n gates c) :
    e.1 < n + gates.length := by
  unfold WeftOne.claimChecks at he
  split_ifs at he with h1 h2
  · rw [List.mem_singleton] at he; subst he; omega
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h1)
    have hj_lt : j < gates.length := by omega
    have hg : gates[j]? = some gates[j] := List.getElem?_eq_getElem hj_lt
    rw [hj, WeftOne.gateAt_add hg] at he
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 he
    have := (h.getElem j hj_lt).2 w' hw'
    omega
  · simp at he

/-- **Completeness of top-level certificates for weft-2 wires**: every wire `w` of weft `≤ 2` and
depth `≤ d` has a list of at most `2 ^ depth` correct claims whose checks all have weft `≤ 1` and
depth `≤ d`, such that Kleene evaluation of `overrideGates` knows `w`. -/
private theorem exists_topClaims {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {w : ℕ} (hw : w < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
      (List.replicate n 0) gates).getD w 0 ≤ 2)
    (hdp : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate n 0) gates).getD w 0 ≤ d) :
    ∃ cl : List (ℕ × Bool),
      cl.length ≤ 2 ^ (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
        (List.replicate n 0) gates).getD w 0 ∧
      (∀ c ∈ cl, c.1 < n + gates.length ∧
        (evalCode Unbounded.interpretation false x gates).getD c.1 false = c.2) ∧
      (∀ e ∈ cl.flatMap (WeftOne.claimChecks n gates),
        e.1 < n + gates.length ∧
        (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
          (List.replicate n 0) gates).getD e.1 0 ≤ 1 ∧
        (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
          (List.replicate n 0) gates).getD e.1 0 ≤ d) ∧
      ∀ claims : List (ℕ × Bool), cl ⊆ claims →
        (∀ c ∈ claims, (evalCode Unbounded.interpretation false x gates).getD c.1 false = c.2) →
        (kleeneEval (WeftOne.claimInputs n claims)
          (WeftOne.overrideGates n claims gates)).getD w none ≠ none := by
  have hρ (claims : List (ℕ × Bool)) := WeftOne.length_claimInputs n claims
  have hd0 : ∀ i < n, ∀ (cost : Unbounded.Op → ℕ),
      (evalCode (depthInterpretation (σ := Unbounded.signature) cost) 0
        (List.replicate n 0) gates).getD i 0 = 0 := by
    intro i hi cost
    rw [getD_evalCode_of_lt (σ := Unbounded.signature)
        (depthInterpretation (σ := Unbounded.signature) cost) 0
        (List.replicate n 0) gates (by simpa using hi),
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
    simp
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    rcases Nat.lt_or_ge w n with hwn | hwn
    · refine ⟨[(w, (evalCode Unbounded.interpretation false x gates).getD w false)],
        by simpa using Nat.one_le_two_pow,
        fun c hc ↦ List.mem_singleton.1 hc ▸ ⟨hw, rfl⟩,
        fun e he ↦ ?_,
        fun claims hsub _ ↦ ?_⟩
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, WeftOne.claimChecks,
          hwn, ↓reduceIte, List.mem_singleton] at he
        subst he
        exact ⟨hw, (hd0 w hwn _).le.trans (Nat.zero_le _), (hd0 w hwn _).le.trans (Nat.zero_le _)⟩
      · have hmem := hsub (List.mem_singleton_self _)
        rw [getD_kleeneEval_of_lt _ _ (by rw [hρ]; exact hwn), WeftOne.getD_claimInputs _ hwn,
          WeftOne.claimInput]
        split_ifs <;> try exact Option.some_ne_none _
        cases hb : (evalCode Unbounded.interpretation false x gates).getD w false <;>
          rw [hb] at hmem <;> contradiction
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hwn
    have hj : j < gates.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gates[j]? = some g := ⟨_, List.getElem?_eq_getElem hj⟩
    have hgj : gates[j] = g := (List.getElem?_eq_some_iff.1 hg).2
    obtain ⟨hlen, hlt⟩ := h.getElem j hj
    rw [hgj] at hlen hlt
    have hwdc : ∀ c ∈ g.2,
        (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
          (List.replicate n 0) gates).getD c 0 + largeGateCost Unbounded.signature g.1 ≤ 2 :=
      fun c hc ↦ (getD_evalCode_depth_le _ h hg hc).trans hwd
    have hdpc : ∀ c ∈ g.2,
        (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
          (List.replicate n 0) gates).getD c 0 + 1 ≤
          (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
            (List.replicate n 0) gates).getD (n + j) 0 :=
      fun c hc ↦ getD_evalCode_depth_le 1 h hg hc
    have hcw : ∀ c ∈ g.2, c < n + j := fun c hc ↦ by have := hlt c hc; omega
    set v := evalCode Unbounded.interpretation false x gates
    by_cases hlarge : 2 < g.2.length
    · have hcost : largeGateCost Unbounded.signature g.1 = 1 := by
        unfold largeGateCost
        have har : 2 < Unbounded.signature.Arity g.1 := hlen ▸ hlarge
        simp [har]
      obtain ⟨b0, hb0⟩ : ∃ b0, WeftOne.claimable g = some b0 := by
        obtain ⟨_ | _ | _, args⟩ := g
        · exact absurd hlarge (by rw [show args.length = 1 from hlen]; decide)
        all_goals exact ⟨_, rfl⟩
      by_cases hvb : v.getD (n + j) false = b0
      · refine ⟨[(n + j, b0)], by simpa using Nat.one_le_two_pow,
          fun c hc ↦ List.mem_singleton.1 hc ▸ ⟨hw, hvb⟩,
          fun e he ↦ ?_,
          fun claims hsub _ ↦ ?_⟩
        · have hnj : ¬n + j < n := Nat.not_lt.2 (Nat.le_add_right n j)
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, WeftOne.claimChecks,
            hnj, WeftOne.gateAt_add hg, hb0, ↓reduceIte, List.mem_map] at he
          obtain ⟨c, hc, rfl⟩ := he
          have hc_lt : c < n + gates.length := by have := hcw c hc; omega
          have hc_wd : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
              (List.replicate n 0) gates).getD c 0 ≤ 1 := by
            have := hwdc c hc; omega
          have hc_dp : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
              (List.replicate n 0) gates).getD c 0 ≤ d := by
            have := hdpc c hc; omega
          exact ⟨hc_lt, hc_wd, hc_dp⟩
        · have hmem := hsub (List.mem_singleton_self _)
          rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
          cases b0 <;> simp [hb0, hmem]
      · obtain ⟨c, hc, hvc⟩ : ∃ c ∈ g.2, v.getD c false = !b0 := by
          by_contra! hcon
          exact hvb ((WeftOne.getD_evalCode_eq_iff_of_claimable h hx hg hb0).2 fun c hc ↦ by
            cases b0 <;> simpa using hcon c hc)
        obtain ⟨cl, hcl_len, hcl_corr, hcl_chk, hcl_fin⟩ := ih c (hcw c hc)
          (by have := hcw c hc; omega) (by have := hwdc c hc; omega)
          (by have := hdpc c hc; omega)
        refine ⟨cl,
          hcl_len.trans (Nat.pow_le_pow_right Nat.zero_lt_two (by have := hdpc c hc; omega)),
          hcl_corr, hcl_chk, fun claims hsub hcorr ↦ ?_⟩
        have hκc := WeftOne.getD_kleeneEval_overrideGates_eq h hx hcorr (hcl_fin claims hsub hcorr)
        rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
        split_ifs <;> try exact Option.some_ne_none _
        rw [kleeneOp_of_claimable' hb0 (List.mem_map.2 ⟨c, hc, hκc.trans (congrArg some hvc)⟩)]
        exact Option.some_ne_none _
    · rw [not_lt] at hlarge
      choose! CL hCL_len hCL_corr hCL_chk hCL_fin using fun c (hc : c ∈ g.2) ↦
        ih c (hcw c hc) (by have := hcw c hc; omega) (by have := hwdc c hc; omega)
          (by have := hdpc c hc; omega)
      refine ⟨g.2.flatMap CL, ?_, List.forall_mem_flatMap.2 hCL_corr, ?_,
        fun claims hsub hcorr ↦ ?_⟩
      · have hX := cost_le_getD_evalCode_depth 1 h hg
        simp only [Pi.one_apply] at hX
        rw [List.length_flatMap]
        refine (List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 fun c hc ↦ (hCL_len c hc).trans
          (Nat.pow_le_pow_right (by decide) (Nat.le_sub_one_of_lt (hdpc c hc))))).trans ?_
        rw [List.length_map, smul_eq_mul]
        exact (Nat.mul_le_mul_right _ hlarge).trans_eq (by rw [← pow_succ', Nat.sub_add_cancel hX])
      · rw [List.flatMap_assoc]
        exact List.forall_mem_flatMap.2 hCL_chk
      · have hkc : ∀ c ∈ g.2, (kleeneEval (WeftOne.claimInputs n claims)
            (WeftOne.overrideGates n claims gates)).getD c none = some (v.getD c false) :=
          fun c hc ↦ WeftOne.getD_kleeneEval_overrideGates_eq h hx hcorr (hCL_fin c hc claims
            (fun c' hc' ↦ hsub (List.mem_flatMap.2 ⟨c, hc, hc'⟩)) hcorr)
        rw [WeftOne.getD_kleeneEval_overrideGates h (hρ claims) claims hg]
        split_ifs <;> try exact Option.some_ne_none _
        have hmap : g.2.map (fun a ↦ some (v.getD a false)) =
            (g.2.map (v.getD · false)).map some := List.map_map.symm
        rw [List.map_congr_left hkc, hmap]
        exact kleeneOp_map_some_ne_none g.1 (by rw [List.length_map]; exact hlen)

private theorem exists_subCerts {d n : ℕ} {gates : List (Unbounded.Op × List ℕ)}
    (h : Program.IsCodeFrom Unbounded.signature n 0 gates) {x : List Bool} (hx : x.length = n)
    {e : ℕ × Bool} (he : e.1 < n + gates.length)
    (hwd : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
      (List.replicate n 0) gates).getD e.1 0 ≤ 1)
    (hdp : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
      (List.replicate n 0) gates).getD e.1 0 ≤ d)
    (hv : (evalCode Unbounded.interpretation false x gates).getD e.1 false = e.2) :
    ∃ cl ∈ subCerts d n gates e,
      ∀ c ∈ cl, c.1 < n + gates.length ∧
        (evalCode Unbounded.interpretation false x gates).getD c.1 false = c.2 := by
  obtain ⟨cl, hlen, hcorr, hchk, hfin⟩ := WeftOne.exists_claims h hx he hwd hdp
  refine ⟨cl, ?_, hcorr⟩
  simp only [subCerts, List.mem_filter, List.mem_listsUpTo, WCS.ToClique.mem_claimUniverse,
    subClaimsValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨hlen.trans (Nat.pow_le_pow_right (by decide) hdp), fun c hc ↦ (hcorr c hc).1⟩, ?_, hchk⟩
  exact (WeftOne.getD_kleeneEval_overrideGates_eq h hx (fun c hc ↦ (hcorr c hc).2)
    (hfin cl (.refl _) fun c hc ↦ (hcorr c hc).2)).trans (congrArg some hv)

/-! ### `fpt`-reduction `wcsTwoToLCS` and `W[2]`-hardness -/

private def selectedBits (n k : ℕ) (u : ℕ → ℕ) : BitString n :=
  fun i ↦ decide (∃ j < k, u j = i.1)

private theorem weight_selectedBits {n k : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio k))
    (hun : ∀ j < k, u j < n) : BitString.weight (selectedBits n k u) = k := by
  classical
  have himg : (Finset.univ.filter fun i : Fin n ↦ selectedBits n k u i = true).map
      Fin.valEmbedding = (Finset.range k).image u := by
    ext s
    simp only [selectedBits, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_image, Finset.mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨i, ⟨j, hj, hji⟩, his⟩ ↦ ⟨j, hj, hji.trans his⟩,
      fun ⟨j, hj, hjs⟩ ↦ ⟨⟨u j, hun j hj⟩, ⟨j, hj, rfl⟩, hjs⟩⟩
  have hinj : Set.InjOn u ↑(Finset.range k) := Finset.coe_range k ▸ hu.injOn
  rw [BitString.weight, ← Finset.card_map Fin.valEmbedding, himg,
    Finset.card_image_of_injOn hinj, Finset.card_range]

private theorem exists_eq_selectedBits {n k : ℕ} (x : BitString n) (hk : BitString.weight x = k) :
    ∃ u : ℕ → ℕ, StrictMonoOn u (Set.Iio k) ∧ (∀ j < k, u j < n) ∧ x = selectedBits n k u := by
  classical
  set T : Finset ℕ := (Finset.univ.filter fun i : Fin n ↦ x i = true).map Fin.valEmbedding
    with hTdef
  have hmemT : ∀ s, s ∈ T ↔ ∃ h : s < n, x ⟨s, h⟩ = true := by
    intro s
    simp only [hTdef, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨i, hi, his⟩ ↦ ⟨his ▸ i.2, by simpa [← his] using hi⟩,
      fun ⟨h, hs⟩ ↦ ⟨⟨s, h⟩, hs, rfl⟩⟩
  have hTcard : T.card = k := by
    rw [hTdef, Finset.card_map, ← hk]; rfl
  let e := T.orderEmbOfFin hTcard
  let u (j : ℕ) : ℕ := if hj : j < k then e ⟨j, hj⟩ else 0
  have hu : StrictMonoOn u (Set.Iio k) := by
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    simp only [u, hi, hj, dite_true]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)
  have hTu : ∀ s, s ∈ T ↔ ∃ j < k, u j = s := by
    intro s
    constructor
    · intro hs
      obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin T hTcard ▸ hs : s ∈ Set.range e)
      exact ⟨i.1, i.2, by simp only [u, i.2, dite_true, Fin.eta]; exact hi⟩
    · rintro ⟨j, hj, rfl⟩
      simp only [u, hj, dite_true]
      exact Finset.orderEmbOfFin_mem T hTcard _
  refine ⟨u, hu, fun j hj ↦ ((hmemT (u j)).1 ((hTu (u j)).2 ⟨j, hj, rfl⟩)).1, ?_⟩
  funext i
  simp only [selectedBits, ← hTu, hmemT, Fin.eta, exists_prop_of_true i.2]
  cases x i <;> rfl

private def wcsTwoCompat (n k : ℕ) (gates : List (Unbounded.Op × List ℕ))
    (topChecksTable : List (List (ℕ × Bool)))
    (brktsTable : List (List (List (ℕ × ℕ))))
    (checksUniv : List (ℕ × Bool))
    (subsTable : List (List (List (ℕ × Bool))))
    (M m u row val : ℕ) : Bool :=
  if decide (row < M) then
    if decide (m = 0) then true
    else
      WCS.ToClique.consistent ((brktsTable.getD (m - 1) []).getD u [])
        ((brktsTable.getD (row - 1) []).getD val [])
  else
    let r := row - M
    if decide (m = 0) then
      if decide (checksUniv.getD r (0, false) ∈ topChecksTable.getD u []) then
        decide (1 ≤ val)
      else true
    else
      if decide (val = 0) then true
      else
        !WCS.ToClique.refutes n k gates ((subsTable.getD r []).getD (val - 1) [])
          ((brktsTable.getD (m - 1) []).getD u [])

/-- Core `LCS` reduction on `(n, gates, o, weight)`. -/
def wcsTwoCore (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o weight : ℕ) : LCSInstance :=
  let k := min (n + 1) weight
  if decide (k ≤ n) then
    let topList := topCerts d n gates o
    let topChecksTable := topList.map fun cl ↦ cl.flatMap (WeftOne.claimChecks n gates)
    let idxLists := WCS.ToClique.indexLists d k
    let brktsTable := idxLists.map (bracketsFor d n k)
    let checksUniv := WCS.ToClique.claimUniverse n gates.length
    let subsTable := checksUniv.map (subCerts d n gates)
    let M := idxLists.length + 1
    let R := checksUniv.length
    let slotCount (m : ℕ) :=
      if decide (m = 0) then topList.length else (brktsTable.getD (m - 1) []).length
    let bodyCount (r : ℕ) := (subsTable.getD r []).length + 1
    pinchedLCS M R slotCount bodyCount
      (wcsTwoCompat n k gates topChecksTable brktsTable checksUniv subsTable M)
  else
    ⟨[[0], [1]], 1⟩

/-- **`fpt`-reduction from `WCS 2 d` to `LongestCommonSubsequence`** parameterized by
`strings.length`. -/
def wcsTwoToLCS (d : ℕ) (x : WCSInstance 2 d) : LCSInstance :=
  wcsTwoCore d x.circuit.toCircuit.1 x.circuit.toCircuit.2.code.1
    (x.circuit.toCircuit.2.code.2.getD 0 0) x.weight

/-- When the target weight exceeds the input length `n`, `wcsTwoCore` outputs the canonical
unsatisfiable `2`-string `LCS` instance. -/
@[simp]
theorem wcsTwoCore_of_lt (d n : ℕ) (gates : List (Unbounded.Op × List ℕ)) (o : ℕ)
    {weight : ℕ} (h : n < weight) :
    wcsTwoCore d n gates o weight = ⟨[[0], [1]], 1⟩ := by
  unfold wcsTwoCore
  have hk : ¬min (n + 1) weight ≤ n := by omega
  simp [hk]

private theorem noLCS_notMem : (⟨[[0], [1]], 1⟩ : LCSInstance) ∉ LongestCommonSubsequence := by
  rw [mem_LongestCommonSubsequence_iff]
  rintro ⟨s, hlen, hall⟩
  have h0 : s <+ [0] := hall [0] (by simp)
  have h1 : s <+ [1] := hall [1] (by simp)
  rcases List.sublist_singleton.1 h0 with rfl | rfl
  · simp at hlen
  · have : (0 : ℕ) ∈ ([1] : List ℕ) := h1.subset (by simp)
    simp at this

/-- Parameter bound for `wcsTwoToLCS`: at most `2 * (k + 1) ^ 2 ^ (d + 1) + 4` strings. -/
theorem wcsTwoToLCS_strings_length_le (d : ℕ) (x : WCSInstance 2 d) :
    (wcsTwoToLCS d x).strings.length ≤ 2 * (x.weight + 1) ^ 2 ^ (d + 1) + 4 := by
  unfold wcsTwoToLCS wcsTwoCore
  dsimp only
  split_ifs with hkn
  · rw [pinchedLCS_strings_length]
    set k := min (x.circuit.toCircuit.1 + 1) x.weight
    have hlen := List.length_listsUpTo_le (List.range k) (2 ^ (d + 1))
    rw [List.length_range] at hlen
    have hpow := Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.min_le_right (x.circuit.toCircuit.1 + 1) x.weight) 1)
      (2 ^ (d + 1))
    have hidx : (WCS.ToClique.indexLists d k).length ≤ (x.weight + 1) ^ 2 ^ (d + 1) :=
      hlen.trans hpow
    omega
  · simp

/-- **Correctness of `wcsTwoToLCS`**. -/
theorem wcsTwoToLCS_mem_iff (d : ℕ) (x : WCSInstance 2 d) :
    wcsTwoToLCS d x ∈ LongestCommonSubsequence ↔ x ∈ WCS 2 d := by
  obtain ⟨⟨⟨n, c⟩, hweft, hdepth⟩, weight⟩ := x
  have hout_eq : c.code.2.getD 0 0 = (c.outputs 0).toNat := by
    simp [Circuit.code]
  unfold wcsTwoToLCS wcsTwoCore
  dsimp only
  rw [hout_eq, mem_WCS]
  set gates := c.code.1
  set o := (c.outputs 0).toNat
  set k := min (n + 1) weight
  by_cases hkn : k ≤ n
  · have hkw : k = weight := by omega
    have hcond : decide (k ≤ n) = true := decide_eq_true hkn
    simp only [hcond, ↓reduceIte]
    set topList := topCerts d n gates o
    set topChecksTable := topList.map fun cl ↦ cl.flatMap (WeftOne.claimChecks n gates)
    set idxLists := WCS.ToClique.indexLists d k
    set brktsTable := idxLists.map (bracketsFor d n k)
    set checksUniv := WCS.ToClique.claimUniverse n gates.length
    set subsTable := checksUniv.map (subCerts d n gates)
    set M := idxLists.length + 1
    set R := checksUniv.length
    let slotCount (m : ℕ) :=
      if decide (m = 0) then topList.length else (brktsTable.getD (m - 1) []).length
    let bodyCount (r : ℕ) := (subsTable.getD r []).length + 1
    rw [pinchedLCS_mem_iff]
    constructor
    · -- Soundness: pinched LCS solution -> weight-`k` satisfying input of `c`.
      rintro ⟨uChoice, bChoice, hu, hb, hcompat_slots, hcompat_body⟩
      have hu0 : uChoice 0 < topList.length := by simpa [slotCount] using hu 0 (by omega)
      let topCl := topList[uChoice 0]
      have htop_mem : topCl ∈ topCerts d n gates o := List.getElem_mem hu0
      simp only [topCerts, List.mem_filter, List.mem_listsUpTo, WCS.ToClique.mem_claimUniverse,
        topClaimsValid, decide_eq_true_eq] at htop_mem
      obtain ⟨⟨_, htop_lt⟩, htop_kleene⟩ := htop_mem
      have hP_lt : ∀ idx (hidx : idx < idxLists.length),
          uChoice (idx + 1) < (bracketsFor d n k idxLists[idx]).length := by
        intro idx hidx
        have h1 := hu (idx + 1) (by omega)
        simpa [slotCount, brktsTable, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hidx] using h1
      let P (idx : ℕ) : List (ℕ × ℕ) :=
        (brktsTable.getD idx []).getD (uChoice (idx + 1)) []
      have hP_spec : ∀ idx (hidx : idx < idxLists.length),
          P idx ∈ WCS.ToClique.brackets d n k ∧ (P idx).map Prod.fst = idxLists[idx] := by
        intro idx hidx
        have hlt := hP_lt idx hidx
        have hmem : P idx ∈ bracketsFor d n k idxLists[idx] := by
          dsimp only [P]
          simp only [brktsTable, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some,
            List.getElem?_eq_getElem hlt]
          exact List.getElem_mem hlt
        simp only [bracketsFor, List.mem_filter, beq_iff_eq] at hmem
        exact hmem
      have hP_cons : ∀ idx₁ (h₁ : idx₁ < idxLists.length) idx₂ (h₂ : idx₂ < idxLists.length),
          idx₁ ≠ idx₂ → WCS.ToClique.consistent (P idx₁) (P idx₂) = true := by
        intro idx₁ h₁ idx₂ h₂ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hc := hcompat_slots (idx₁ + 1) (by omega) (idx₂ + 1) (by omega) (by omega)
          have hltM : idx₂ + 1 < M := by omega
          simpa [wcsTwoCompat, hltM, P] using hc
        · rw [WCS.ToClique.consistent_comm]
          have hc := hcompat_slots (idx₂ + 1) (by omega) (idx₁ + 1) (by omega) (by omega)
          have hltM : idx₁ + 1 < M := by omega
          simpa [wcsTwoCompat, hltM, P] using hc
      have hsing : ∀ j < k, ∃ idx : ℕ, ∃ (hidx : idx < idxLists.length) (s : ℕ),
          idxLists[idx] = [j] ∧ P idx = [(j, s)] ∧ s < n := by
        intro j hj
        have hmem_idx : [j] ∈ idxLists :=
          WCS.ToClique.mem_indexLists.2 ⟨by simp [Nat.one_le_two_pow], by simpa using hj⟩
        obtain ⟨idx, hidx, heq_idx⟩ := List.getElem_of_mem hmem_idx
        obtain ⟨hP_br, hP_fst⟩ := hP_spec idx hidx
        rw [heq_idx] at hP_fst
        obtain ⟨⟨j', s⟩, hp_eq, hj_eq⟩ := List.map_eq_singleton_iff.1 hP_fst
        dsimp only at hj_eq
        subst j'
        have hs_lt : s < n :=
          ((WCS.ToClique.mem_brackets.1 hP_br).2 (j, s) (hp_eq ▸ List.mem_cons_self)).2
        exact ⟨idx, hidx, s, heq_idx, hp_eq, hs_lt⟩
      classical
      choose! singIdx hsingIdx singPos hsingEq hsingP hsingLt using hsing
      have hsing_inj : ∀ i < k, ∀ j < k, i ≠ j → singIdx i ≠ singIdx j := by
        intro i hi j hj hij heq
        have h1 := hsingEq i hi
        have h2 := hsingEq j hj
        have : ([i] : List ℕ) = [j] := by
          rw [← h1, ← h2]; congr 1
        simp [hij] at this
      have hmono : StrictMonoOn singPos (Set.Iio k) := by
        intro i hi j hj hij
        simp only [Set.mem_Iio] at hi hj
        have hcons := hP_cons (singIdx i) (hsingIdx i hi) (singIdx j) (hsingIdx j hj)
          (hsing_inj i hi j hj (Nat.ne_of_lt hij))
        rw [hsingP i hi, hsingP j hj, WCS.ToClique.consistent_iff] at hcons
        have hok := hcons (i, singPos i) List.mem_cons_self (j, singPos j) List.mem_cons_self
        exact ((WCS.ToClique.pairOk_iff _ _).1 hok).2.1 hij
      have hP_correct : ∀ idx (hidx : idx < idxLists.length) p,
          p ∈ P idx → p.1 < k ∧ p.2 = singPos p.1 := by
        intro idx hidx p hp
        obtain ⟨hP_br, _⟩ := hP_spec idx hidx
        have hp1 : p.1 < k := ((WCS.ToClique.mem_brackets.1 hP_br).2 p hp).1
        refine ⟨hp1, ?_⟩
        by_cases heq_idx : idx = singIdx p.1
        · subst heq_idx
          rw [hsingP p.1 hp1, List.mem_singleton] at hp
          exact congrArg Prod.snd hp
        · have hcons := hP_cons idx hidx (singIdx p.1) (hsingIdx p.1 hp1) heq_idx
          rw [hsingP p.1 hp1, WCS.ToClique.consistent_iff] at hcons
          have hok := hcons p hp (p.1, singPos p.1) List.mem_cons_self
          exact ((WCS.ToClique.pairOk_iff _ _).1 hok).1.1 rfl
      let sel := selectedBits n k singPos
      have hsel_wt : BitString.weight sel = weight :=
        hkw ▸ weight_selectedBits hmono fun j hj ↦ hsingLt j hj
      refine ⟨sel, hsel_wt, ?_⟩
      rw [c.eval_eq_getD Unbounded.interpretation false]
      refine eval_of_override_checks c.isCodeFrom_code (e := (o, true)) htop_kleene
        List.length_ofFn fun e he ↦ ?_
      obtain ⟨c_top, hc_top, he_chk⟩ := List.mem_flatMap.1 he
      have he_lt : e.1 < n + gates.length :=
        claimChecks_lt c.isCodeFrom_code (htop_lt c_top hc_top) he_chk
      have he_mem_univ : e ∈ checksUniv := WCS.ToClique.mem_claimUniverse.2 he_lt
      obtain ⟨r, hr, he_r⟩ := List.getElem_of_mem he_mem_univ
      have hc0 := hcompat_body 0 (by omega) r hr
      have htop_chk_eq : topChecksTable.getD (uChoice 0) [] =
          topCl.flatMap (WeftOne.claimChecks n gates) := by
        simp [topChecksTable, topCl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu0]
      have hcu_r : checksUniv.getD r (0, false) = e := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, he_r]
      have h1_le : 1 ≤ bChoice r := by
        have hnotlt : ¬M + r < M := by omega
        have hsub : M + r - M = r := by omega
        unfold wcsTwoCompat at hc0
        simp only [decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte] at hc0
        rw [hsub, hcu_r, htop_chk_eq] at hc0
        have he' : e ∈ topCl.flatMap (WeftOne.claimChecks n gates) := he
        simp only [decide_true, decide_eq_true he', ↓reduceIte, decide_eq_true_eq] at hc0
        exact hc0
      have hb_lt := hb r hr
      have hv_lt : bChoice r - 1 < (subCerts d n gates e).length := by
        simp only [subsTable, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some, he_r] at hb_lt
        omega
      let subCl := (subCerts d n gates e)[bChoice r - 1]'hv_lt
      have hsub_mem : subCl ∈ subCerts d n gates e := List.getElem_mem hv_lt
      simp only [subCerts, List.mem_filter, subClaimsValid, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true] at hsub_mem
      obtain ⟨_, hsub_kleene, hsub_sd⟩ := hsub_mem
      have hnoref : ∀ idx (hidx : idx < idxLists.length),
          WCS.ToClique.refutes n k gates subCl (P idx) = false := by
        intro idx hidx
        have hci := hcompat_body (idx + 1) (by omega) r hr
        have hnotlt : ¬M + r < M := by omega
        have hsub : M + r - M = r := by omega
        have hval_ne0 : ¬bChoice r = 0 := by omega
        have hsubs_get : (subsTable.getD r []).getD (bChoice r - 1) [] = subCl := by
          simp [subsTable, subCl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr,
            he_r, List.getElem?_eq_getElem hv_lt]
        unfold wcsTwoCompat at hci
        simp only [decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte] at hci
        rw [hsub, hsubs_get] at hci
        simpa [hval_ne0, P] using hci
      refine eval_of_override_checks c.isCodeFrom_code hsub_kleene List.length_ofFn fun q hq ↦ ?_
      obtain ⟨S, hScard, hSlt, hSdet⟩ :=
        WeftOne.exists_determining c.isCodeFrom_code (hsub_sd q hq) le_rfl
      obtain ⟨J, hJcard, hJlt, hJknow⟩ := WCS.ToClique.exists_cover hmono S
      have hJlen : J.toList.length ≤ 2 ^ (d + 1) := by
        rw [Finset.length_toList, pow_succ, mul_comm]
        exact hJcard.trans (Nat.mul_le_mul_left 2 hScard)
      have hJ_mem : J.toList ∈ idxLists :=
        WCS.ToClique.mem_indexLists.2 ⟨hJlen, fun j hj ↦ hJlt j (Finset.mem_toList.1 hj)⟩
      obtain ⟨idx, hidx, hJ_eq⟩ := List.getElem_of_mem hJ_mem
      have hPC := (hP_spec idx hidx).2
      have hPu := hP_correct idx hidx
      have hJP : ∀ j ∈ J, (j, singPos j) ∈ P idx := by
        intro j hj
        have hj_map : j ∈ (P idx).map Prod.fst := by
          rw [hPC, hJ_eq]; exact Finset.mem_toList.2 hj
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hj_map
        rwa [← (hPu p hp).2]
      have hdet := hSdet (List.ofFn sel) (WCS.ToClique.knowList n k (P idx)) List.length_ofFn
        (WCS.ToClique.length_knowList n k (P idx)) fun s hs ↦ by
          rw [WCS.ToClique.getD_knowList (P idx) (hSlt s hs)]
          obtain ⟨b, hb_know⟩ := Option.ne_none_iff_exists'.1 (hJknow (P idx) hJP s hs)
          rw [hb_know, WCS.ToClique.know_sound hmono hPu hb_know]
          have hs_len : s < (List.ofFn sel).length := by simp [hSlt s hs]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs_len,
            Option.getD_some, List.getElem_ofFn]
          rfl
      have hnr := hnoref idx hidx
      rw [WCS.ToClique.refutes, List.any_eq_false] at hnr
      have hbad := hnr q hq
      rw [hdet] at hbad
      obtain ⟨wq, bq⟩ := q
      simp only at hbad ⊢
      generalize (evalCode Unbounded.interpretation false (List.ofFn sel) gates).getD wq false = vq
        at hbad ⊢
      cases vq <;> cases bq <;> simp at hbad ⊢
    · -- Completeness: weight-`k` satisfying input of `c` -> pinched LCS solution.
      rintro ⟨xBits, hx_wt, hx_eval⟩
      rw [← hkw] at hx_wt
      obtain ⟨u, hu_mono, hu_lt, rfl⟩ := exists_eq_selectedBits xBits hx_wt
      let xList := List.ofFn (selectedBits n k u)
      have hx_len : xList.length = n := List.length_ofFn
      rw [c.eval_eq_getD Unbounded.interpretation false] at hx_eval
      have ho_lt : o < n + gates.length := c.toNat_outputs_lt 0
      have ho_wd : (evalCode (depthInterpretation (largeGateCost Unbounded.signature)) 0
          (List.replicate n 0) gates).getD o 0 ≤ 2 := by
        simpa only [o, gates, Circuit.getD_evalCode_depthInterpretation] using
          c.weft_le_iff.1 hweft 0
      have ho_dp : (evalCode (depthInterpretation (σ := Unbounded.signature) 1) 0
          (List.replicate n 0) gates).getD o 0 ≤ d := by
        simpa only [o, gates, Circuit.getD_evalCode_depthInterpretation] using
          (c.wireDepthsWith_outputs_le_depthWith 1 0).trans (c.depthWith_one.trans_le hdepth)
      obtain ⟨topCl, htop_len, htop_corr, htop_chk, htop_fin⟩ :=
        exists_topClaims c.isCodeFrom_code hx_len ho_lt ho_wd ho_dp
      have htop_mem : topCl ∈ topList := by
        simp only [topList, topCerts, List.mem_filter, List.mem_listsUpTo,
          WCS.ToClique.mem_claimUniverse, topClaimsValid, decide_eq_true_eq]
        refine ⟨⟨htop_len.trans (Nat.pow_le_pow_right (by decide) ho_dp),
          fun p hp ↦ (htop_corr p hp).1⟩, ?_⟩
        exact (WeftOne.getD_kleeneEval_overrideGates_eq c.isCodeFrom_code hx_len
          (fun p hp ↦ (htop_corr p hp).2)
          (htop_fin topCl (.refl _) fun p hp ↦ (htop_corr p hp).2)).trans (congrArg some hx_eval)
      obtain ⟨u₀, hu₀, htop_eq⟩ := List.getElem_of_mem htop_mem
      let B (C : List ℕ) : List (ℕ × ℕ) := C.map fun j ↦ (j, u j)
      have hB_mem : ∀ idx (hidx : idx < idxLists.length),
          B idxLists[idx] ∈ bracketsFor d n k idxLists[idx] := by
        intro idx hidx
        obtain ⟨hlen_c, hlt_c⟩ := WCS.ToClique.mem_indexLists.1 (List.getElem_mem hidx)
        simp only [bracketsFor, List.mem_filter, WCS.ToClique.mem_brackets, beq_iff_eq]
        refine ⟨⟨by simpa [B] using hlen_c, fun p hp ↦ ?_⟩, ?_⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
          exact ⟨hlt_c j hj, hu_lt j (hlt_c j hj)⟩
        · simp [B, List.map_map, Function.comp_def]
      classical
      have hB_idx : ∀ idx < idxLists.length, ∃ bIdx : ℕ,
          ∃ hbIdx : bIdx < (bracketsFor d n k (idxLists.getD idx [])).length,
            (bracketsFor d n k (idxLists.getD idx []))[bIdx] = B (idxLists.getD idx []) := by
        intro idx hidx
        have hget : idxLists.getD idx [] = idxLists[idx] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
        rw [hget]
        obtain ⟨bIdx, hbIdx, heq⟩ := List.getElem_of_mem (hB_mem idx hidx)
        exact ⟨bIdx, hbIdx, heq⟩
      choose! brktChoice hbrkt_lt hbrkt_eq using hB_idx
      have htop_checks_corr := WeftOne.checks_correct c.isCodeFrom_code hx_len
        fun p hp ↦ (htop_corr p hp).2
      have hbody_ex : ∀ r < R, ∃ bVal : ℕ,
          bVal < bodyCount r ∧
          (checksUniv.getD r (0, false) ∈ topCl.flatMap (WeftOne.claimChecks n gates) →
            1 ≤ bVal ∧
            ∀ p ∈ (subsTable.getD r []).getD (bVal - 1) [],
              (evalCode Unbounded.interpretation false xList gates).getD p.1 false = p.2) ∧
          (bVal ≠ 0 →
            ∀ p ∈ (subsTable.getD r []).getD (bVal - 1) [],
              (evalCode Unbounded.interpretation false xList gates).getD p.1 false = p.2) := by
        intro r hr
        let e := checksUniv[r]
        have he_get : checksUniv.getD r (0, false) = e := by
          simp [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
        by_cases hact : e ∈ topCl.flatMap (WeftOne.claimChecks n gates)
        · obtain ⟨he_lt, he_wd, he_dp⟩ := htop_chk e hact
          have he_val := htop_checks_corr e hact
          have hex_sub : ∃ cl ∈ subCerts d n gates e,
              ∀ p ∈ cl, p.1 < n + gates.length ∧
                (evalCode Unbounded.interpretation false xList gates).getD p.1 false = p.2 :=
            exists_subCerts c.isCodeFrom_code hx_len he_lt he_wd he_dp he_val
          obtain ⟨subCl, hsub_mem, hsub_corr⟩ := hex_sub
          obtain ⟨vIdx, hvIdx, hsub_eq⟩ := List.getElem_of_mem hsub_mem
          have hsubs_r : subsTable.getD r [] = subCerts d n gates e := by
            simp [subsTable, e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
          have hsub_get : (subsTable.getD r []).getD vIdx [] = subCl := by
            rw [hsubs_r]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvIdx, hsub_eq]
          refine ⟨vIdx + 1, ?_, ?_, ?_⟩
          · dsimp only [bodyCount]; rw [hsubs_r]; omega
          · intro _
            refine ⟨by omega, ?_⟩
            rw [Nat.add_sub_cancel, hsub_get]
            exact fun p hp ↦ (hsub_corr p hp).2
          · intro _
            rw [Nat.add_sub_cancel, hsub_get]
            exact fun p hp ↦ (hsub_corr p hp).2
        · refine ⟨0, by simp [bodyCount], ?_, by simp⟩
          rw [he_get]
          intro hcon
          exact absurd hcon hact
      choose! bChoice hb_lt hb_act hb_corr using hbody_ex
      let uChoice (m : ℕ) : ℕ := if decide (m = 0) then u₀ else brktChoice (m - 1)
      refine ⟨uChoice, bChoice, ?_, hb_lt, ?_, ?_⟩
      · intro m hm
        rcases Nat.eq_zero_or_pos m with rfl | hmp
        · simpa [uChoice, slotCount] using hu₀
        · have hm1 : m - 1 < idxLists.length := by omega
          have hne0 : ¬m = 0 := by omega
          dsimp only [uChoice, slotCount]
          simp only [decide_eq_false hne0, Bool.false_eq_true, ↓reduceIte,
            brktsTable, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hm1, Option.map_some, Option.getD_some]
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm1] using
            hbrkt_lt (m - 1) hm1
      · intro m₁ hm₁ m₂ hm₂ hm₁₂
        have hm₂_lt : m₂ < M := hm₂
        by_cases hm₁0 : m₁ = 0
        · subst hm₁0
          simp [wcsTwoCompat, hm₂_lt]
        · have hne2 : ¬m₂ = 0 := by omega
          have hi1 : m₁ - 1 < idxLists.length := by omega
          have hi2 : m₂ - 1 < idxLists.length := by omega
          have hP1 : (brktsTable.getD (m₁ - 1) []).getD (uChoice m₁) [] = B idxLists[m₁ - 1] := by
            have hb1 := hbrkt_lt (m₁ - 1) hi1
            have he1 := hbrkt_eq (m₁ - 1) hi1
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
              Option.getD_some] at hb1 he1
            simp [uChoice, hm₁0, brktsTable, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hb1, he1]
          have hP2 : (brktsTable.getD (m₂ - 1) []).getD (uChoice m₂) [] = B idxLists[m₂ - 1] := by
            have hb2 := hbrkt_lt (m₂ - 1) hi2
            have he2 := hbrkt_eq (m₂ - 1) hi2
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
              Option.getD_some] at hb2 he2
            simp [uChoice, hne2, brktsTable, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hb2, he2]
          simp only [wcsTwoCompat, decide_eq_true hm₂_lt, ↓reduceIte, decide_eq_false hm₁0,
            Bool.false_eq_true, hP1, hP2, WCS.ToClique.consistent_iff]
          intro p hp q hq
          obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.1 hp
          obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.1 hq
          have hj₁_lt := (WCS.ToClique.mem_indexLists.1 (List.getElem_mem hi1)).2 j₁ hj₁
          have hj₂_lt := (WCS.ToClique.mem_indexLists.1 (List.getElem_mem hi2)).2 j₂ hj₂
          rw [WCS.ToClique.pairOk_iff]
          exact ⟨(hu_mono.injOn.eq_iff hj₁_lt hj₂_lt).symm,
            (hu_mono.lt_iff_lt (Set.mem_Iio.2 hj₁_lt) (Set.mem_Iio.2 hj₂_lt)).symm⟩
      · intro m hm r hr
        have hnotlt : ¬M + r < M := by omega
        have hsub : M + r - M = r := by omega
        rcases Nat.eq_zero_or_pos m with rfl | hmp
        · have htop_chk_eq : topChecksTable.getD (uChoice 0) [] =
              topCl.flatMap (WeftOne.claimChecks n gates) := by
            simp [uChoice, topChecksTable, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hu₀, htop_eq]
          simp only [wcsTwoCompat, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte,
            decide_true, hsub, htop_chk_eq]
          split_ifs with hmem_chk
          · simp only [decide_eq_true_eq] at hmem_chk ⊢
            exact (hb_act r hr hmem_chk).1
          · rfl
        · have hne0 : ¬m = 0 := by omega
          have hi : m - 1 < idxLists.length := by omega
          have hPm : (brktsTable.getD (m - 1) []).getD (uChoice m) [] = B idxLists[m - 1] := by
            have hbi := hbrkt_lt (m - 1) hi
            have hei := hbrkt_eq (m - 1) hi
            simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
              Option.getD_some] at hbi hei
            simp [uChoice, hne0, brktsTable, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hbi, hei]
          simp only [wcsTwoCompat, decide_eq_false hnotlt, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false hne0, hsub, hPm]
          by_cases hval0 : bChoice r = 0
          · simp [hval0]
          · simp only [decide_eq_false hval0, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
            have hcl_corr := hb_corr r hr hval0
            refine WCS.ToClique.refutes_eq_false c.isCodeFrom_code
              (WCS.ToClique.forall₂_knowList hx_len ?_)
              (WeftOne.checks_correct c.isCodeFrom_code hx_len hcl_corr)
            intro s hs b hb_know
            have hPu : ∀ p ∈ B idxLists[m - 1], p.1 < k ∧ p.2 = u p.1 := by
              intro p hp
              obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
              exact ⟨(WCS.ToClique.mem_indexLists.1 (List.getElem_mem hi)).2 j hj, rfl⟩
            rw [WCS.ToClique.know_sound hu_mono hPu hb_know]
            have hs_len : s < xList.length := by simpa [xList] using hs
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs_len, Option.getD_some]
            simp [xList, selectedBits]
  · have hcond : decide (k ≤ n) = false := decide_eq_false hkn
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine iff_of_false noLCS_notMem ?_
    rintro ⟨y, hy, -⟩
    have := hy ▸ BitString.weight_le_length y
    omega

/-! ### Polynomial-time computability of `wcsTwoToLCS` -/

section PolyTimeWCS2

variable {γ : Type} {encIn : γ ↪ List Bool}

private def claimFlag2 (op : Unbounded.Op) (b : Bool) : Bool :=
  !(op.toNat == 0) && ((op.toNat % 2 == 1) == b)

private theorem claimFlag2_eq (op : Unbounded.Op) (b : Bool) (args : List ℕ) :
    claimFlag2 op b = decide (WeftOne.claimable (op, args) = some b) := by
  cases op <;> cases b <;> simp [claimFlag2, WeftOne.claimable, Unbounded.Op.toNat, Nat.add_mod]

private theorem computableInPolyTime_claimInputs2
    {nf : γ → ℕ} {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hc : ComputableInPolyTime cf encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a ↦ WeftOne.claimInputs (nf a) (cf a)) encIn
      (encList (encOption encBool)) := by
  refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
  have heq : (fun p : γ × ℕ ↦ WeftOne.claimInput (cf p.1) p.2) =
      fun p ↦ if decide ((p.2, true) ∈ cf p.1) then some true
        else if decide ((p.2, false) ∈ cf p.1) then some false else none := by
    funext p; simp only [WeftOne.claimInput, decide_eq_true_eq]
  rw [heq]
  polytime

private theorem computableInPolyTime_overrideGates2
    {nf : γ → ℕ} {gf : γ → List (Unbounded.Op × List ℕ)} {cf : γ → List (ℕ × Bool)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hc : ComputableInPolyTime cf encIn (encList (encPair encUnary encBool))) :
    ComputableInPolyTime (fun a ↦ WeftOne.overrideGates (nf a) (cf a) (gf a)) encIn
      (encList (Circuit.encGate Unbounded.encOp)) := by
  have hopNat : ComputableInPolyTime (fun g : Unbounded.Op × List ℕ ↦ g.1.toNat)
      (Circuit.encGate Unbounded.encOp) encUnary :=
    (ComputableInPolyTime.fst _ _).of_enc_eq fun _ ↦ rfl
  have hover : ∀ b : Bool, ∀ {δ : Type} {encD : δ ↪ List Bool}
      {f : δ → Unbounded.Op × List ℕ}
      (hf : ComputableInPolyTime f encD (Circuit.encGate Unbounded.encOp)),
      ComputableInPolyTime (fun a ↦ claimFlag2 (f a).1 b) encD encBool := by
    intro b δ encD f hf
    have hop := hopNat.comp hf
    unfold claimFlag2
    polytime
  have heq_gate : ∀ (n : ℕ) (cl : List (ℕ × Bool)) (g : Unbounded.Op × List ℕ) (j : ℕ),
      WeftOne.overrideGate n cl g j =
        if claimFlag2 g.1 true && decide ((n + j, true) ∈ cl) then (.and 0, [])
        else if claimFlag2 g.1 false && decide ((n + j, false) ∈ cl) then (.or 0, [])
        else g := by
    intro n cl g j
    simp only [WeftOne.overrideGate, claimFlag2_eq g.1 _ g.2, Bool.and_eq_true, decide_eq_true_eq]
  simp only [WeftOne.overrideGates, heq_gate]
  refine ComputableInPolyTime.mapWithInput ((ComputableInPolyTime.zipIdx _).comp hg) ?_
  let encP := encPair encIn (encPair (Circuit.encGate Unbounded.encOp) encUnary)
  have hgP : ComputableInPolyTime
      (fun p : γ × ((Unbounded.Op × List ℕ) × ℕ) ↦ p.2.1)
      encP (Circuit.encGate Unbounded.encOp) := by
    fun_prop
  have hfT := hover true hgP
  have hfF := hover false hgP
  polytime

private theorem computableInPolyTime_smallDepths2 (d : ℕ)
    {nf : γ → ℕ} {gf : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime nf encIn encUnary)
    (hg : ComputableInPolyTime gf encIn (encList (Circuit.encGate Unbounded.encOp))) :
    ComputableInPolyTime (fun a ↦ WeftOne.smallDepths d (nf a) (gf a)) encIn
      (encList encUnary) := by
  have hop0 : ComputableInPolyTime (fun l : List ℕ ↦ WeftOne.smallDepthOp d Unbounded.Op.not l)
      (encList encUnary) encUnary := by
    fun_prop [WeftOne.smallDepthOp, WeftOne.maxTwo]
  have hstep : ComputableInPolyTime
      (fun p : List ℕ × (Unbounded.Op × List ℕ) ↦
        p.1 ++ [WeftOne.smallDepthOp d p.2.1 (p.2.2.map (p.1.getD · (d + 1)))])
      (encPair (encList encUnary) (Circuit.encGate Unbounded.encOp))
      (encList encUnary) := by
    refine ComputableInPolyTime.listAppend' (by fun_prop)
      (ComputableInPolyTime.cons' (hop0.comp
        (ComputableInPolyTime.mapWithInput (by fun_prop) ?_)) (by fun_prop))
    exact ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary)
      (d + 1) (by fun_prop) (by fun_prop)
  unfold WeftOne.smallDepths
  exact ComputableInPolyTime.foldl_of_bounded_growth hg
    (ComputableInPolyTime.replicate hn (ComputableInPolyTime.const 0)) hstep
    (growth := 2 * (d + 1) + 5) fun sd g ↦ by
      have hle : WeftOne.smallDepthOp d g.1 (g.2.map (sd.getD · (d + 1))) ≤ d + 1 := by
        unfold WeftOne.smallDepthOp
        split_ifs <;> simp
      simp only [encList_append, List.length_append, encList_cons, encList_nil, List.append_nil,
        length_frame, encUnary_apply, List.length_replicate]
      omega

private theorem computableInPolyTime_claimUniverse2 {n L : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hL : ComputableInPolyTime L encIn encUnary) :
    ComputableInPolyTime (fun a ↦ WCS.ToClique.claimUniverse (n a) (L a)) encIn
      (encList (encPair encUnary encBool)) := by
  unfold WCS.ToClique.claimUniverse
  fun_prop

private theorem computableInPolyTime_pairs2 {n kk : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary) (hkk : ComputableInPolyTime kk encIn encUnary) :
    ComputableInPolyTime (fun a ↦ WCS.ToClique.pairs (n a) (kk a)) encIn
      (encList (encPair encUnary encUnary)) := by
  unfold WCS.ToClique.pairs
  fun_prop

private theorem computableInPolyTime_topCerts (d : ℕ) {n o : γ → ℕ}
    {gates : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate Unbounded.encOp)))
    (ho : ComputableInPolyTime o encIn encNat) :
    ComputableInPolyTime (fun a ↦ topCerts d (n a) (gates a) (o a)) encIn
      (encList (encList (encPair encUnary encBool))) := by
  have hU := ComputableInPolyTime.listsUpTo
    (computableInPolyTime_claimUniverse2 hn ((ComputableInPolyTime.length_list _).comp hg))
    (2 ^ d)
  unfold topCerts topClaimsValid
  refine ComputableInPolyTime.filterWithInput hU ?_
  have hkleene := computableInPolyTime_kleeneEval
    (computableInPolyTime_claimInputs2 (hn.comp (.fst _ _)) (.snd _ _))
    (computableInPolyTime_overrideGates2 (hn.comp (.fst _ _)) (hg.comp (.fst _ _)) (.snd _ _))
  have hval := ComputableInPolyTime.listGetD_binary (encA := encOption encBool)
    (encL := encList (encOption encBool)) none hkleene (ho.comp (.fst _ _))
  exact ComputableInPolyTime.decide_eq' hval (ComputableInPolyTime.const (some true))

private theorem computableInPolyTime_subCerts (d : ℕ) {n : γ → ℕ}
    {gates : γ → List (Unbounded.Op × List ℕ)} {e : γ → ℕ × Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate Unbounded.encOp)))
    (he : ComputableInPolyTime e encIn (encPair encNat encBool)) :
    ComputableInPolyTime (fun a ↦ subCerts d (n a) (gates a) (e a)) encIn
      (encList (encList (encPair encUnary encBool))) := by
  have hU := ComputableInPolyTime.listsUpTo
    (computableInPolyTime_claimUniverse2 hn ((ComputableInPolyTime.length_list _).comp hg))
    (2 ^ d)
  unfold subCerts subClaimsValid
  refine ComputableInPolyTime.filterWithInput hU ?_
  let encQ := encPair encIn (encList (encPair encUnary encBool))
  have haQ : ComputableInPolyTime (fun q : γ × List (ℕ × Bool) ↦ q.1) encQ encIn := .fst _ _
  have hclQ : ComputableInPolyTime (fun q : γ × List (ℕ × Bool) ↦ q.2)
      encQ (encList (encPair encUnary encBool)) := .snd _ _
  have heQ := he.comp haQ
  have hkleene := computableInPolyTime_kleeneEval
    (computableInPolyTime_claimInputs2 (hn.comp haQ) hclQ)
    (computableInPolyTime_overrideGates2 (hn.comp haQ) (hg.comp haQ) hclQ)
  have hval := ComputableInPolyTime.listGetD_binary (encA := encOption encBool)
    (encL := encList (encOption encBool)) none hkleene heQ.fst'
  have hsome := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encOption encBool)
    some).comp heQ.snd'
  have hpart1 := ComputableInPolyTime.decide_eq' hval hsome
  have hsd := computableInPolyTime_smallDepths2 d (hn.comp haQ) (hg.comp haQ)
  have hpart2 : ComputableInPolyTime
      (fun q : γ × List (ℕ × Bool) ↦
        (q.2.flatMap (WeftOne.claimChecks (n q.1) (gates q.1))).all fun w ↦
          decide ((WeftOne.smallDepths d (n q.1) (gates q.1)).getD w.1 (d + 1) ≤ d))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput
      (WeftOne.computableInPolyTime_checks (hn.comp haQ) (hg.comp haQ) hclQ) ?_
    exact ComputableInPolyTime.unary_le'
      (ComputableInPolyTime.listGetD_binary (encA := encUnary) (encL := encList encUnary) (d + 1)
        (hsd.comp (.fst _ _)) (by fun_prop))
      (ComputableInPolyTime.const d)
  exact ComputableInPolyTime.bool_and' hpart1 hpart2

private theorem computableInPolyTime_bracketsFor (d : ℕ) {n k : γ → ℕ} {C : γ → List ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hC : ComputableInPolyTime C encIn (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ bracketsFor d (n a) (k a) (C a)) encIn
      (encList (encList (encPair encUnary encUnary))) := by
  have hall := ComputableInPolyTime.listsUpTo (computableInPolyTime_pairs2 hn hk) (2 ^ (d + 1))
  unfold bracketsFor
  refine ComputableInPolyTime.filterWithInput hall ?_
  let encQ := encPair encIn (encList (encPair encUnary encUnary))
  have hfstMap : ComputableInPolyTime
      (fun q : γ × List (ℕ × ℕ) ↦ q.2.map Prod.fst) encQ (encList encUnary) :=
    ComputableInPolyTime.mapWithInput (.snd _ _)
      ((ComputableInPolyTime.fst encUnary encUnary).comp (.snd _ _))
  exact (ComputableInPolyTime.decide_eq' hfstMap (hC.comp (.fst _ _))).of_enc_eq fun _ ↦ by
    simp [Bool.beq_eq_decide_eq]

private theorem computableInPolyTime_refutes2 {n kk : γ → ℕ}
    {gates : γ → List (Unbounded.Op × List ℕ)}
    {cl : γ → List (ℕ × Bool)} {P : γ → List (ℕ × ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hkk : ComputableInPolyTime kk encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate Unbounded.encOp)))
    (hcl : ComputableInPolyTime cl encIn (encList (encPair encUnary encBool)))
    (hP : ComputableInPolyTime P encIn (encList (encPair encUnary encUnary))) :
    ComputableInPolyTime (fun a ↦ WCS.ToClique.refutes (n a) (kk a) (gates a) (cl a) (P a))
      encIn encBool := by
  have hknow : ComputableInPolyTime
      (fun a ↦ WCS.ToClique.knowList (n a) (kk a) (P a)) encIn (encList (encOption encBool)) := by
    unfold WCS.ToClique.knowList
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hn) ?_
    exact WCS.ToClique.computableInPolyTime_know
      (hkk.comp (.fst _ _)) (hP.comp (.fst _ _)) (.snd _ _)
  have hbeq_not : ∀ (v : Option Bool) (b : Bool),
      (v == some (!b)) = decide (v = if b then some false else some true) := by
    intro v b; cases b <;> exact Bool.beq_eq_decide_eq _ _
  unfold WCS.ToClique.refutes
  simp only [hbeq_not]
  refine ComputableInPolyTime.anyWithInput (WeftOne.computableInPolyTime_checks hn hg hcl) ?_
  have hval := ComputableInPolyTime.listGetD_binary
    (encIn := encPair encIn (encPair encNat encBool)) (encA := encOption encBool)
    (encL := encList (encOption encBool)) (i := fun p ↦ p.2.1) none
    ((computableInPolyTime_kleeneEval hknow hg).comp (.fst _ _)) (by fun_prop)
  exact ComputableInPolyTime.decide_eq' hval
    (ComputableInPolyTime.ite' ((ComputableInPolyTime.snd encNat encBool).comp (.snd _ _))
      (ComputableInPolyTime.const (some false)) (ComputableInPolyTime.const (some true)))

private theorem computableInPolyTime_wcsTwoCompat
    {n k : γ → ℕ} {gates : γ → List (Unbounded.Op × List ℕ)}
    {topChecksTable : γ → List (List (ℕ × Bool))}
    {brktsTable : γ → List (List (List (ℕ × ℕ)))}
    {checksUniv : γ → List (ℕ × Bool)}
    {subsTable : γ → List (List (List (ℕ × Bool)))}
    {M m u row val : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate Unbounded.encOp)))
    (htopChk : ComputableInPolyTime topChecksTable encIn
      (encList (encList (encPair encNat encBool))))
    (hbrkts : ComputableInPolyTime brktsTable encIn
      (encList (encList (encList (encPair encUnary encUnary)))))
    (hchkU : ComputableInPolyTime checksUniv encIn (encList (encPair encNat encBool)))
    (hsubs : ComputableInPolyTime subsTable encIn
      (encList (encList (encList (encPair encUnary encBool)))))
    (hM : ComputableInPolyTime M encIn encUnary)
    (hm : ComputableInPolyTime m encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hrow : ComputableInPolyTime row encIn encUnary)
    (hval : ComputableInPolyTime val encIn encUnary) :
    ComputableInPolyTime
      (fun a ↦ wcsTwoCompat (n a) (k a) (gates a) (topChecksTable a) (brktsTable a)
        (checksUniv a) (subsTable a) (M a) (m a) (u a) (row a) (val a))
      encIn encBool := by
  have hm0 := ComputableInPolyTime.decide_eq' hm (ComputableInPolyTime.const 0)
  have hval0 := ComputableInPolyTime.decide_eq' hval (ComputableInPolyTime.const 0)
  have hr := ComputableInPolyTime.unary_sub' hrow hM
  have hbm1 := ComputableInPolyTime.listGetDWithInput
    (encA := encList (encList (encPair encUnary encUnary))) hbrkts
    (ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1)) []
  have hP_mu := ComputableInPolyTime.listGetDWithInput
    (encA := encList (encPair encUnary encUnary)) hbm1 hu []
  have hbrm1 := ComputableInPolyTime.listGetDWithInput
    (encA := encList (encList (encPair encUnary encUnary))) hbrkts
    (ComputableInPolyTime.unary_sub' hrow (ComputableInPolyTime.const 1)) []
  have hP_rv := ComputableInPolyTime.listGetDWithInput
    (encA := encList (encPair encUnary encUnary)) hbrm1 hval []
  have hcons := WCS.ToClique.computableInPolyTime_consistent hP_mu hP_rv
  have he_r := ComputableInPolyTime.listGetDWithInput (encA := encPair encNat encBool)
    hchkU hr (0, false)
  have htc_u := ComputableInPolyTime.listGetDWithInput
    (encA := encList (encPair encNat encBool)) htopChk hu []
  have hmem_chk := ComputableInPolyTime.decide_mem htc_u he_r
  have h1_le := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hval
  have hsr := ComputableInPolyTime.listGetDWithInput
    (encA := encList (encList (encPair encUnary encBool))) hsubs hr []
  have hsubCl := ComputableInPolyTime.listGetDWithInput
    (encA := encList (encPair encUnary encBool)) hsr
    (ComputableInPolyTime.unary_sub' hval (ComputableInPolyTime.const 1)) []
  have href := computableInPolyTime_refutes2 hn hk hg hsubCl hP_mu
  unfold wcsTwoCompat
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hrow hM)
    (ComputableInPolyTime.ite' hm0 (ComputableInPolyTime.const true) hcons)
    (ComputableInPolyTime.ite' hm0
      (ComputableInPolyTime.ite' hmem_chk h1_le (ComputableInPolyTime.const true))
      (ComputableInPolyTime.ite' hval0 (ComputableInPolyTime.const true)
        (ComputableInPolyTime.bool_not.comp href)))

private theorem computableInPolyTime_wcsTwoCore (d : ℕ) {n o weight : γ → ℕ}
    {gates : γ → List (Unbounded.Op × List ℕ)}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hg : ComputableInPolyTime gates encIn (encList (Circuit.encGate Unbounded.encOp)))
    (ho : ComputableInPolyTime o encIn encNat)
    (hw : ComputableInPolyTime weight encIn encNat) :
    ComputableInPolyTime (fun a ↦ wcsTwoCore d (n a) (gates a) (o a) (weight a))
      encIn encLCSInstance := by
  have hk := ComputableInPolyTime.binary_min_unary'
    (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.const 1)) hw
  have hcond := ComputableInPolyTime.unary_le' hk hn
  have htopList := computableInPolyTime_topCerts d hn hg ho
  have htopChecksTable : ComputableInPolyTime
      (fun a ↦ (topCerts d (n a) (gates a) (o a)).map fun cl ↦
        cl.flatMap (WeftOne.claimChecks (n a) (gates a)))
      encIn (encList (encList (encPair encNat encBool))) :=
    ComputableInPolyTime.mapWithInput
      (f := fun a cl ↦ cl.flatMap (WeftOne.claimChecks (n a) (gates a))) htopList
      (WeftOne.computableInPolyTime_checks
        (hn.comp (ComputableInPolyTime.fst encIn _))
        (hg.comp (ComputableInPolyTime.fst encIn _))
        (ComputableInPolyTime.snd encIn _))
  have hidxLists : ComputableInPolyTime
      (fun a ↦ WCS.ToClique.indexLists d (min (n a + 1) (weight a)))
      encIn (encList (encList encUnary)) :=
    ComputableInPolyTime.listsUpTo (ComputableInPolyTime.range.comp hk) (2 ^ (d + 1))
  have hbrktsTable : ComputableInPolyTime
      (fun a ↦ (WCS.ToClique.indexLists d (min (n a + 1) (weight a))).map
        (bracketsFor d (n a) (min (n a + 1) (weight a))))
      encIn (encList (encList (encList (encPair encUnary encUnary)))) :=
    ComputableInPolyTime.mapWithInput
      (f := fun a C ↦ bracketsFor d (n a) (min (n a + 1) (weight a)) C) hidxLists
      (computableInPolyTime_bracketsFor d
        (hn.comp (ComputableInPolyTime.fst encIn _))
        (hk.comp (ComputableInPolyTime.fst encIn _))
        (ComputableInPolyTime.snd encIn _))
  have hchecksU_u : ComputableInPolyTime
      (fun a ↦ WCS.ToClique.claimUniverse (n a) (gates a).length)
      encIn (encList (encPair encUnary encBool)) :=
    computableInPolyTime_claimUniverse2 hn ((ComputableInPolyTime.length_list _).comp hg)
  have hchecksU_b : ComputableInPolyTime
      (fun a ↦ WCS.ToClique.claimUniverse (n a) (gates a).length)
      encIn (encList (encPair encNat encBool)) := by
    have hm := ComputableInPolyTime.mapWithInput (f := fun _ (e : ℕ × Bool) ↦ (e.1, e.2))
      hchecksU_u
      ((ComputableInPolyTime.unary_to_binary.comp
          ((ComputableInPolyTime.fst encUnary encBool).comp
            (ComputableInPolyTime.snd encIn (encPair encUnary encBool)))).prod
        ((ComputableInPolyTime.snd encUnary encBool).comp
          (ComputableInPolyTime.snd encIn (encPair encUnary encBool))))
    have heq : (fun a ↦ (WCS.ToClique.claimUniverse (n a) (gates a).length).map
        fun e ↦ (e.1, e.2)) = fun a ↦ WCS.ToClique.claimUniverse (n a) (gates a).length := by
      funext a; simp
    rwa [heq] at hm
  have hsubsTable : ComputableInPolyTime
      (fun a ↦ (WCS.ToClique.claimUniverse (n a) (gates a).length).map
        (subCerts d (n a) (gates a)))
      encIn (encList (encList (encList (encPair encUnary encBool)))) :=
    ComputableInPolyTime.mapWithInput
      (f := fun a e ↦ subCerts d (n a) (gates a) e) hchecksU_b
      (computableInPolyTime_subCerts d
        (hn.comp (ComputableInPolyTime.fst encIn _))
        (hg.comp (ComputableInPolyTime.fst encIn _))
        (ComputableInPolyTime.snd encIn _))
  have hM : ComputableInPolyTime
      (fun a ↦ (WCS.ToClique.indexLists d (min (n a + 1) (weight a))).length + 1)
      encIn encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list _).comp hidxLists) (ComputableInPolyTime.const 1)
  have hR : ComputableInPolyTime
      (fun a ↦ (WCS.ToClique.claimUniverse (n a) (gates a).length).length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list _).comp hchecksU_b
  have hslot : ComputableInPolyTime
      (fun p : γ × ℕ ↦
        if decide (p.2 = 0) then (topCerts d (n p.1) (gates p.1) (o p.1)).length
        else (((WCS.ToClique.indexLists d (min (n p.1 + 1) (weight p.1))).map
          (bracketsFor d (n p.1) (min (n p.1 + 1) (weight p.1)))).getD (p.2 - 1) []).length)
      (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.decide_eq' (.snd _ _) (ComputableInPolyTime.const 0))
      ((ComputableInPolyTime.length_list _).comp (htopList.comp (.fst _ _)))
      ((ComputableInPolyTime.length_list _).comp
        (ComputableInPolyTime.listGetDWithInput
          (encA := encList (encList (encPair encUnary encUnary)))
          (hbrktsTable.comp (.fst _ _))
          (ComputableInPolyTime.unary_sub' (.snd _ _) (ComputableInPolyTime.const 1)) []))
  have hbody : ComputableInPolyTime
      (fun p : γ × ℕ ↦
        (((WCS.ToClique.claimUniverse (n p.1) (gates p.1).length).map
          (subCerts d (n p.1) (gates p.1))).getD p.2 []).length + 1)
      (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.length_list _).comp
        (ComputableInPolyTime.listGetDWithInput
          (encA := encList (encList (encPair encUnary encBool)))
          (hsubsTable.comp (.fst _ _)) (.snd _ _) []))
      (ComputableInPolyTime.const 1)
  let encZ := encPair (encPair (encPair (encPair encIn encUnary) encUnary) encUnary) encUnary
  have haZ : ComputableInPolyTime (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1) encZ encIn := by
    fun_prop
  have hmZ : ComputableInPolyTime (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.2) encZ encUnary := by
    fun_prop
  have huZ : ComputableInPolyTime (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.2) encZ encUnary := by
    fun_prop
  have hrowZ : ComputableInPolyTime (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.2) encZ encUnary := by
    fun_prop
  have hvalZ : ComputableInPolyTime (fun p : (((γ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.2) encZ encUnary := by
    fun_prop
  have hcompat := computableInPolyTime_wcsTwoCompat
    (hn.comp haZ) (hk.comp haZ) (hg.comp haZ) (htopChecksTable.comp haZ)
    (hbrktsTable.comp haZ) (hchecksU_b.comp haZ) (hsubsTable.comp haZ)
    (hM.comp haZ) hmZ huZ hrowZ hvalZ
  dsimp only [Function.comp_def] at hcompat
  have hyes := computableInPolyTime_pinchedLCS
    (slotCount := fun a m ↦
      if decide (m = 0) then (topCerts d (n a) (gates a) (o a)).length
      else (((WCS.ToClique.indexLists d (min (n a + 1) (weight a))).map
        (bracketsFor d (n a) (min (n a + 1) (weight a)))).getD (m - 1) []).length)
    (bodyCount := fun a r ↦
      (((WCS.ToClique.claimUniverse (n a) (gates a).length).map
        (subCerts d (n a) (gates a))).getD r []).length + 1)
    (compat := fun a m u row val ↦
      wcsTwoCompat (n a) (min (n a + 1) (weight a)) (gates a)
        ((topCerts d (n a) (gates a) (o a)).map fun cl ↦
          cl.flatMap (WeftOne.claimChecks (n a) (gates a)))
        ((WCS.ToClique.indexLists d (min (n a + 1) (weight a))).map
          (bracketsFor d (n a) (min (n a + 1) (weight a))))
        (WCS.ToClique.claimUniverse (n a) (gates a).length)
        ((WCS.ToClique.claimUniverse (n a) (gates a).length).map (subCerts d (n a) (gates a)))
        ((WCS.ToClique.indexLists d (min (n a + 1) (weight a))).length + 1)
        m u row val)
    hM hR hslot hbody hcompat
  exact ComputableInPolyTime.ite' hcond hyes
    (ComputableInPolyTime.const (⟨[[0], [1]], 1⟩ : LCSInstance))

/-- `wcsTwoToLCS d` is computable in polynomial time for every fixed depth `d`. -/
@[fun_prop]
theorem computableInPolyTime_wcsTwoToLCS (d : ℕ) :
    ComputableInPolyTime (wcsTwoToLCS d) (encWCS 2 d) encLCSInstance := by
  have hwc := encWCS_circuit_polyTime (t := 2) (d := d) .id'
  have hn := WeftCircuit.computableInPolyTime_numInputs hwc
  have hg := WeftCircuit.computableInPolyTime_gates hwc
  have houts := WeftCircuit.computableInPolyTime_outputs hwc
  have hw := encWCS_weight_polyTime (t := 2) (d := d) .id'
  have ho := ComputableInPolyTime.listGetDWithInput (encA := encNat) houts
    (ComputableInPolyTime.const 0) 0
  exact computableInPolyTime_wcsTwoCore d hn hg ho hw

end PolyTimeWCS2

/-- **`WCS 2 d` fpt-reduces to `LongestCommonSubsequence`** parameterized by `strings.length`. -/
theorem fptReducible_WCS_two_LCS (d : ℕ) :
    FPTReducible (encWCS 2 d) encLCSInstance WCSInstance.weight (fun x ↦ x.strings.length)
      (WCS 2 d) LongestCommonSubsequence :=
  FPTReducible.of_computableInPolyTime (computableInPolyTime_wcsTwoToLCS d)
    (h := fun k ↦ 2 * (k + 1) ^ 2 ^ (d + 1) + 4) (wcsTwoToLCS_strings_length_le d)
    fun x ↦ (wcsTwoToLCS_mem_iff d x).symm

/-- **`LongestCommonSubsequence` is `W[2]`-hard** when parameterized by the number of strings
`strings.length` (Bodlaender, Downey, Fellows, and Wareham 1995). -/
theorem LongestCommonSubsequence_wTwoHard :
    WHard 2 encLCSInstance (fun x ↦ x.strings.length) LongestCommonSubsequence :=
  wHard_iff.2 fptReducible_WCS_two_LCS

-- Non-vacuity benchmark: `wcsTwoCore` on a 1-input identity circuit of weight 1 vs weight 2.
example : wcsTwoCore 0 1 [] 0 1 ∈ LongestCommonSubsequence ∧
    wcsTwoCore 0 1 [] 0 2 ∉ LongestCommonSubsequence := by
  refine ⟨?_, noLCS_notMem⟩
  change (if true = true then _ else _) ∈ LongestCommonSubsequence
  simp only [↓reduceIte]
  rw [pinchedLCS_mem_iff]
  exact ⟨fun _ ↦ 0,
    fun r ↦ if (WCS.ToClique.claimUniverse 1 0).getD r (0, false) = (0, true) then 1 else 0,
    by decide +revert, by decide +revert, by decide +revert, by decide +revert⟩

end Complexity

end PaperLib
