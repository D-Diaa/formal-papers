/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Probability.Chernoff
public import CslibFrontier.Probability.StatisticalDistance
public import PaperLib.InformationTheory.Cryptography.AMDCode.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Non-Malleable Codes

Foundational definitions, impossibility for unrestricted tampering, the algebraic manipulation
detection (AMD) to additive non-malleable code bridge, and the Dziembowski–Pietrzak–Wichs
(ICS 2010 / JACM 2018) probabilistic existence theorem for arbitrary finite tampering families,
proved under standard Lean axioms.

## Main declarations

- `PaperLib.InformationTheory.Cryptography.NonMalleableCode.CodingScheme`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.toCodingScheme`: randomized coding schemes and
  their embedding from `AMDCode`.
- `PaperLib.InformationTheory.Cryptography.NonMalleableCode.tamperExp`,
  `PaperLib.InformationTheory.Cryptography.NonMalleableCode.evalSim`,
  `PaperLib.InformationTheory.Cryptography.NonMalleableCode.IsNonMalleableCode`: tampering
  experiments, simulator evaluation (`none` = `same*`, `some d` = fixed tampered output or `⊥`),
  and `ε`-non-malleability with respect to a tampering family `ℱ`.
- `PaperLib.InformationTheory.Cryptography.NonMalleableCode.not_isNonMalleableCode_allFunctions`:
  impossibility of `ε`-non-malleable codes against all functions `Set.univ` for `|S| ≥ 2` and
  `ε < 1 / 2` (DPW §3).
- `PaperLib.InformationTheory.Cryptography.NonMalleableCode.amdCode_isNonMalleableCode_additive`,
  `PaperLib.InformationTheory.Cryptography.NonMalleableCode.cdfpwAMD_isNonMalleableCode_additive`,
  and `cdfpwCubicAMD_isNonMalleableCode_additive`:
  bridge from strict non-`⊥` AMD codes (and CDFPW polynomial/cubic AMD codes) to non-malleable
  codes against all additive offsets `c ↦ c + Δ`.
- `PaperLib.InformationTheory.Cryptography.NonMalleableCode.exists_three_coloring_functional_graph`,
  `PaperLib.InformationTheory.Cryptography.NonMalleableCode.dpwThreshold`,
  `PaperLib.InformationTheory.Cryptography.NonMalleableCode.dpw_probabilistic_existence`:
  probabilistic existence of `ε`-non-malleable codes against any finite tampering family `ℱ`
  (DPW Theorem 3.1) via 3-coloring of loopless functional graphs and multiplicative Chernoff
  concentration.
-/

public section

namespace PaperLib.InformationTheory.Cryptography

open scoped BigOperators ENNReal Cslib.Probability.PMF
open Cslib.Probability.PMF

namespace NonMalleableCode

/-! ### 1. Coding Schemes and Non-Malleability Definitions -/

/-- A randomized coding scheme with message space `S` and codeword space `C`
(Dziembowski–Pietrzak–Wichs, ICS 2010 / JACM 2018, Definition 2.1). -/
structure CodingScheme (S C : Type*) where
  /-- Randomized encoding distribution on `C`. -/
  encode : S → PMF C
  /-- Deterministic decoding returning `some s` on valid codewords or `none` (`⊥`). -/
  decode : C → Option S
  /-- Completeness: every codeword in the support of `encode s` decodes to `some s`. -/
  correct : ∀ s : S, ∀ c ∈ (encode s).support, decode c = some s

/-- The real tampering experiment `Tamper_f(s)`: encode `s`, apply the tampering function `f`,
and decode the result. -/
@[expose] noncomputable def tamperExp {S C : Type*} (cs : CodingScheme S C) (f : C → C) (s : S) :
    PMF (Option S) :=
  (cs.encode s).map fun c => cs.decode (f c)

/-- Evaluate a message-independent simulator `sim : PMF (Option (Option S))` on a message `s`:
`none` represents the special symbol `same*` (replaced by `some s`), while `some d` represents a
fixed tampered output `d : Option S` (either `some s'` or `none` = `⊥`). -/
@[expose] noncomputable def evalSim {S : Type*} (sim : PMF (Option (Option S))) (s : S) :
    PMF (Option S) :=
  sim.map fun o => match o with
    | none => some s
    | some d => d

/-- A coding scheme `cs` is `ε`-non-malleable with respect to a family `ℱ` of tampering functions
if for every `f ∈ ℱ` there exists a message-independent simulator distribution `sim` whose
evaluation on every message `s` is within statistical distance `ε` of `tamperExp cs f s`
(Dziembowski–Pietrzak–Wichs, ICS 2010 / JACM 2018, Definition 3.1). -/
@[expose] def IsNonMalleableCode {S C : Type*} [Fintype S]
    (cs : CodingScheme S C) (ℱ : Set (C → C)) (ε : ℝ) : Prop :=
  ∀ f ∈ ℱ, ∃ sim : PMF (Option (Option S)), ∀ s : S,
    dist (tamperExp cs f s) (evalSim sim s) ≤ ε

/-- Monotonicity of `IsNonMalleableCode` in the error parameter `ε`. -/
theorem IsNonMalleableCode.mono {S C : Type*} [Fintype S]
    {cs : CodingScheme S C} {ℱ : Set (C → C)} {ε₁ ε₂ : ℝ}
    (h : IsNonMalleableCode cs ℱ ε₁) (hle : ε₁ ≤ ε₂) :
    IsNonMalleableCode cs ℱ ε₂ := fun f hf =>
  let ⟨sim, hsim⟩ := h f hf
  ⟨sim, fun s => (hsim s).trans hle⟩

/-- Antimonotonicity of `IsNonMalleableCode` in the tampering family `ℱ`. -/
theorem IsNonMalleableCode.anti {S C : Type*} [Fintype S]
    {cs : CodingScheme S C} {ℱ₁ ℱ₂ : Set (C → C)} {ε : ℝ}
    (h : IsNonMalleableCode cs ℱ₂ ε) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsNonMalleableCode cs ℱ₁ ε := fun f hf =>
  h f (hsub hf)

private theorem map_eq_pure_of_forall_support {α β : Type*} (p : PMF α) (g : α → β) (b : β)
    (h : ∀ a ∈ p.support, g a = b) :
    p.map g = PMF.pure b := by
  have hcongr : p.map g = p.map (Function.const α b) :=
    Cslib.Probability.PMF.map_congr_on_support p g (Function.const α b) h
  rw [hcongr]
  exact PMF.map_const p b

/-- Evaluating the `same*` point-mass simulator returns `some s`. -/
theorem evalSim_pure_none {S : Type*} (s : S) :
    evalSim (PMF.pure none) s = PMF.pure (some s) := by
  simp [evalSim]

/-- Evaluating a fixed-output point-mass simulator ignores `s`. -/
theorem evalSim_pure_some {S : Type*} (d : Option S) (s : S) :
    evalSim (PMF.pure (some d)) s = PMF.pure d := by
  simp [evalSim]

/-- The identity tampering function always decodes back to the original message. -/
theorem tamperExp_id {S C : Type*} (cs : CodingScheme S C) (s : S) :
    tamperExp cs id s = PMF.pure (some s) :=
  map_eq_pure_of_forall_support (cs.encode s) (fun c => cs.decode c) (some s) (cs.correct s)

/-- Every coding scheme is `0`-non-malleable against the identity tampering function. -/
theorem isNonMalleableCode_singleton_id {S C : Type*} [Fintype S] (cs : CodingScheme S C) :
    IsNonMalleableCode cs {id} 0 := by
  intro f hf
  rw [Set.mem_singleton_iff.mp hf]
  refine ⟨PMF.pure none, fun s => ?_⟩
  rw [tamperExp_id, evalSim_pure_none, dist_self]

/-- Every coding scheme is `0`-non-malleable against all constant tampering functions
(illustrating that non-malleability allows overwriting, unlike error detection). -/
theorem isNonMalleableCode_const {S C : Type*} [Fintype S] (cs : CodingScheme S C) :
    IsNonMalleableCode cs {f : C → C | ∃ c₀ : C, f = Function.const C c₀} 0 := by
  rintro f ⟨c₀, rfl⟩
  refine ⟨PMF.pure (some (cs.decode c₀)), fun s => ?_⟩
  have htamper : tamperExp cs (Function.const C c₀) s = PMF.pure (cs.decode c₀) :=
    map_eq_pure_of_forall_support (cs.encode s) _ (cs.decode c₀) fun _ _ => rfl
  rw [htamper, evalSim_pure_some, dist_self]

/-! ### 2. Distance from a Point Mass and Impossibility Against All Functions -/

/-- The statistical distance from a point mass `PMF.pure a` to `q` is `1 - (q a).toReal`. -/
theorem dist_pure_left {α : Type*} [Fintype α] (a : α) (q : PMF α) :
    dist (PMF.pure a) q = 1 - (q a).toReal := by
  classical
  have hle1 : (q a).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one q a)
    simpa using h
  rw [dist_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have ha : |((PMF.pure a) a).toReal - (q a).toReal| = 1 - (q a).toReal := by
    simp only [PMF.pure_apply_self, ENNReal.toReal_one]
    exact abs_of_nonneg (sub_nonneg.mpr hle1)
  have herase :
      ∑ x ∈ Finset.univ.erase a, |((PMF.pure a) x).toReal - (q x).toReal| =
        1 - (q a).toReal := by
    have hcongr :
        ∑ x ∈ Finset.univ.erase a, |((PMF.pure a) x).toReal - (q x).toReal| =
          ∑ x ∈ Finset.univ.erase a, (q x).toReal := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      simp only [PMF.pure_apply, hne, ↓reduceIte, ENNReal.toReal_zero, zero_sub, abs_neg,
        abs_of_nonneg ENNReal.toReal_nonneg]
    rw [hcongr]
    have hsum : (q a).toReal + ∑ x ∈ Finset.univ.erase a, (q x).toReal = 1 := by
      rw [Finset.add_sum_erase Finset.univ (fun x => (q x).toReal) (Finset.mem_univ a),
        Cslib.Probability.PMF.sum_toReal]
    linarith
  rw [ha, herase]
  ring

private theorem evalSim_apply_some_of_ne {S : Type*} (sim : PMF (Option (Option S)))
    {s t : S} (hst : s ≠ t) :
    evalSim sim s (some t) = sim (some (some t)) := by
  rw [evalSim, PMF.map_apply, tsum_eq_single (some (some t))]
  · simp
  · intro o ho
    cases o with
    | none =>
      have hne : some t ≠ some s := fun h => hst (Option.some.inj h).symm
      simp [hne]
    | some d =>
      have hne : some t ≠ d := fun h => ho (by rw [h])
      simp [hne]

/-- **DPW Impossibility Against Unrestricted Tampering** (Dziembowski–Pietrzak–Wichs, §3):
no coding scheme for `|S| ≥ 2` messages can be `ε`-non-malleable against all functions `Set.univ`
when `ε < 1 / 2`. The bound `1 / 2` is tight for `|S| = 2`. -/
theorem not_isNonMalleableCode_allFunctions {S C : Type*} [Fintype S]
    (cs : CodingScheme S C) (hS : 2 ≤ Fintype.card S) {ε : ℝ} (hε : ε < 1 / 2) :
    ¬ IsNonMalleableCode cs Set.univ ε := by
  classical
  intro hnmc
  have h1lt : 1 < Fintype.card S := by omega
  obtain ⟨s₀, s₁, hne⟩ := Fintype.one_lt_card_iff.mp h1lt
  obtain ⟨c₀, hc₀⟩ := (cs.encode s₀).support_nonempty
  obtain ⟨c₁, hc₁⟩ := (cs.encode s₁).support_nonempty
  have hdec₀ : cs.decode c₀ = some s₀ := cs.correct s₀ c₀ hc₀
  have hdec₁ : cs.decode c₁ = some s₁ := cs.correct s₁ c₁ hc₁
  let f : C → C := fun c =>
    if cs.decode c = some s₀ then c₁
    else if cs.decode c = some s₁ then c₀
    else c
  have hf₀ : tamperExp cs f s₀ = PMF.pure (some s₁) := by
    refine map_eq_pure_of_forall_support (cs.encode s₀) (fun c => cs.decode (f c)) (some s₁) ?_
    intro c hc
    have hd : cs.decode c = some s₀ := cs.correct s₀ c hc
    simp [f, hd, hdec₁]
  have hf₁ : tamperExp cs f s₁ = PMF.pure (some s₀) := by
    refine map_eq_pure_of_forall_support (cs.encode s₁) (fun c => cs.decode (f c)) (some s₀) ?_
    intro c hc
    have hd : cs.decode c = some s₁ := cs.correct s₁ c hc
    have hne' : some s₁ ≠ some s₀ := fun h => hne (Option.some.inj h).symm
    simp [f, hd, hne', hdec₀]
  obtain ⟨sim, hsim⟩ := hnmc f (Set.mem_univ f)
  have h0 := hsim s₀
  have h1 := hsim s₁
  rw [hf₀, dist_pure_left, evalSim_apply_some_of_ne sim hne] at h0
  rw [hf₁, dist_pure_left, evalSim_apply_some_of_ne sim hne.symm] at h1
  have hpair_ne : (some (some s₁) : Option (Option S)) ≠ some (some s₀) := fun h =>
    hne (Option.some.inj (Option.some.inj h)).symm
  have hpair_le :
      (sim (some (some s₁))).toReal + (sim (some (some s₀))).toReal ≤ 1 := by
    have hsub : ({some (some s₁), some (some s₀)} : Finset (Option (Option S))) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun o => (sim o).toReal) hsub
      (fun _ _ _ => ENNReal.toReal_nonneg)
    rw [Finset.sum_pair hpair_ne, Cslib.Probability.PMF.sum_toReal] at hsum
    exact hsum
  linarith

end NonMalleableCode

/-! ### 3. AMD Code to Additive Non-Malleable Code Bridge -/

/-- View an `AMDCode` over an additive group `G` as a `NonMalleableCode.CodingScheme`. -/
@[expose] def AMDCode.toCodingScheme {S G : Type*} [AddCommGroup G] (C : AMDCode S G) :
    NonMalleableCode.CodingScheme S G where
  encode := C.encode
  decode := C.decode
  correct := C.correct

namespace NonMalleableCode

/-- **AMD-to-NMC Bridge**: any strict non-`⊥` `ε`-strong AMD code over an additive group `G` is
an `ε`-non-malleable code against the family `{c ↦ c + Δ | Δ : G}` of all additive offsets. -/
theorem amdCode_isNonMalleableCode_additive {S G : Type*} [AddCommGroup G] [Fintype S]
    (C : AMDCode S G) {ε : ℝ} (hε : 0 ≤ ε)
    (hC : C.IsStrongAMDNonBot (ENNReal.ofReal ε)) :
    IsNonMalleableCode C.toCodingScheme {f : G → G | ∃ Δ : G, f = (· + Δ)} ε := by
  rintro f ⟨Δ, rfl⟩
  by_cases hΔ : Δ = 0
  · subst hΔ
    refine ⟨PMF.pure none, fun s => ?_⟩
    have ht : tamperExp C.toCodingScheme (· + (0 : G)) s = PMF.pure (some s) := by
      refine map_eq_pure_of_forall_support (C.encode s) _ (some s) fun c hc => ?_
      simpa only [AMDCode.toCodingScheme, add_zero] using C.correct s c hc
    rw [ht, evalSim_pure_none, dist_self]
    exact hε
  · refine ⟨PMF.pure (some none), fun s => ?_⟩
    rw [evalSim_pure_some, dist_comm, dist_pure_left]
    have hnone :
        tamperExp C.toCodingScheme (· + Δ) s none =
          (C.encode s).toOuterMeasure {c | C.decode (c + Δ) = none} := by
      rw [tamperExp, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hnone]
    have hcompl :
        1 - ((C.encode s).toOuterMeasure {c | C.decode (c + Δ) = none}).toReal =
          ((C.encode s).toOuterMeasure {c | C.decode (c + Δ) ≠ none}).toReal := by
      have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
        (C.encode s) {c | C.decode (c + Δ) = none}
      have hset : ({c | C.decode (c + Δ) = none} : Set G)ᶜ = {c | C.decode (c + Δ) ≠ none} := rfl
      rw [hset] at hadd
      linarith
    rw [hcompl]
    have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC s Δ hΔ)
    rwa [ENNReal.toReal_ofReal hε] at hbound

/-- Explicit additive non-malleable code from the CDFPW generalized polynomial AMD code
`cdfpwAMD F d` over any finite field `F` with `((d + 2 : ℕ) : F) ≠ 0`. -/
theorem cdfpwAMD_isNonMalleableCode_additive {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0) :
    IsNonMalleableCode (AMDCode.cdfpwAMD F d).toAMDCode.toCodingScheme
      {f | ∃ Δ : (Fin d → F) × F × F, f = (· + Δ)}
      (((d + 1 : ℕ) : ℝ) / Fintype.card F) := by
  have hnonneg : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / Fintype.card F := by positivity
  refine amdCode_isNonMalleableCode_additive (AMDCode.cdfpwAMD F d).toAMDCode hnonneg ?_
  have h := AMDCode.cdfpwAMD_isStrongAMDNonBot (F := F) d hchar
  have heq :
      (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) =
        ENNReal.ofReal (((d + 1 : ℕ) : ℝ) / Fintype.card F) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rwa [← heq]

/-- Explicit additive non-malleable code from the cubic CDFPW AMD code `cdfpwCubicAMD F`
over any finite field `F` of characteristic `≠ 3` (including all binary fields `GF(2^k)`). -/
theorem cdfpwCubicAMD_isNonMalleableCode_additive {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hchar : (3 : F) ≠ 0) :
    IsNonMalleableCode (AMDCode.cdfpwCubicAMD F).toAMDCode.toCodingScheme
      {f | ∃ Δ : F × F × F, f = (· + Δ)}
      ((2 : ℝ) / Fintype.card F) := by
  have hnonneg : (0 : ℝ) ≤ (2 : ℝ) / Fintype.card F := by positivity
  refine amdCode_isNonMalleableCode_additive (AMDCode.cdfpwCubicAMD F).toAMDCode hnonneg ?_
  have h := AMDCode.cdfpwCubicAMD_isStrongAMDNonBot (F := F) hchar
  have heq :
      ((2 : ℝ≥0∞) / Fintype.card F) = ENNReal.ofReal ((2 : ℝ) / Fintype.card F) := by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr Fintype.card_pos),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  rwa [← heq]

/-! ### 4. Probabilistic Existence of Non-Malleable Codes (DPW Theorem 3.1) -/

/-- Every loopless functional graph on a finite set is 3-colorable: there exists a coloring
`col : C → Fin 3` such that every non-fixed point `c` (`f c ≠ c`) receives a color distinct from
`col (f c)`. -/
theorem exists_three_coloring_functional_graph {C : Type*} [Finite C] (f : C → C) :
    ∃ col : C → Fin 3, ∀ c : C, f c ≠ c → col (f c) ≠ col c := by
  classical
  have : Fintype C := Fintype.ofFinite C
  suffices h : ∀ (n : ℕ) (S : Finset C), S.card = n →
      ∃ col : C → Fin 3, ∀ c ∈ S, f c ≠ c → f c ∈ S → col (f c) ≠ col c by
    obtain ⟨col, hcol⟩ := h (Fintype.card C) Finset.univ Finset.card_univ
    exact ⟨col, fun c hc => hcol c (Finset.mem_univ c) hc (Finset.mem_univ (f c))⟩
  intro n
  induction n with
  | zero =>
    intro S hS
    refine ⟨fun _ => 0, fun c hc => ?_⟩
    exact absurd (Finset.card_eq_zero.mp hS ▸ hc) (Finset.notMem_empty c)
  | succ n ih =>
    intro S hS
    by_cases hsrc : ∃ v ∈ S, ∀ u ∈ S, f u ≠ v
    · obtain ⟨v, hv, hnoin⟩ := hsrc
      have hcard : (S.erase v).card = n := by
        rw [Finset.card_erase_of_mem hv, hS]
        rfl
      obtain ⟨col', hcol'⟩ := ih (S.erase v) hcard
      refine ⟨Function.update col' v (col' (f v) + 1), fun c hc hfc hfcS => ?_⟩
      by_cases hcv : c = v
      · subst hcv
        rw [Function.update_self, Function.update_of_ne hfc]
        intro heq
        have h1 : (0 : Fin 3) = 1 := by
          have := congrArg (fun x => x - col' (f c)) heq
          simp at this
        exact absurd h1 (by decide)
      · have hfv : f c ≠ v := hnoin c hc
        rw [Function.update_of_ne hfv, Function.update_of_ne hcv]
        exact hcol' c (Finset.mem_erase.mpr ⟨hcv, hc⟩) hfc (Finset.mem_erase.mpr ⟨hfv, hfcS⟩)
    · push Not at hsrc
      have hsub : S ⊆ S.image f := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := hsrc v hv
        exact Finset.mem_image_of_mem f hu
      have hcard_eq : (S.image f).card = S.card :=
        le_antisymm Finset.card_image_le (Finset.card_le_card hsub)
      have hinj : Set.InjOn f S := Finset.injOn_of_card_image_eq hcard_eq
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      obtain ⟨u, hu, hfu⟩ := hsrc v hv
      have hcard : (S.erase v).card = n := by
        rw [Finset.card_erase_of_mem hv, hS]
        rfl
      obtain ⟨col', hcol'⟩ := ih (S.erase v) hcard
      have hex : ∃ a : Fin 3, a ≠ col' u ∧ a ≠ col' (f v) := by
        have hlt : ({col' u, col' (f v)} : Finset (Fin 3)).card <
            (Finset.univ : Finset (Fin 3)).card := by
          calc ({col' u, col' (f v)} : Finset (Fin 3)).card
              ≤ 2 := Finset.card_le_two
            _ < 3 := by decide
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
        exact ⟨a, ha.1, ha.2⟩
      obtain ⟨a, hau, hafv⟩ := hex
      refine ⟨Function.update col' v a, fun c hc hfc hfcS => ?_⟩
      by_cases hcv : c = v
      · subst hcv
        rw [Function.update_self, Function.update_of_ne hfc]
        exact hafv.symm
      · by_cases hfv : f c = v
        · have hcu : c = u := hinj hc hu (hfv.trans hfu.symm)
          subst hcu
          rw [hfv, Function.update_self, Function.update_of_ne hcv]
          exact hau
        · rw [Function.update_of_ne hfv, Function.update_of_ne hcv]
          exact hcol' c (Finset.mem_erase.mpr ⟨hcv, hc⟩) hfc (Finset.mem_erase.mpr ⟨hfv, hfcS⟩)

/-- One-sided additive-form Chernoff upper tail for sums of independent `[0, 1]`-valued scores
whose mean is at most `μ`: for `0 ≤ δ ≤ 1`,
`Pr[∑ i, score i (X i) ≥ mean + δ * μ] ≤ exp(-(δ² * μ / 3))`. -/
private theorem pi_sum_ge_mean_add_mul_of_mean_le {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ δ : ℝ} (hμ : ∑ i, ∑ a, (p i a).toReal * score i a ≤ μ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {outcome | (∑ i, ∑ a, (p i a).toReal * score i a) + δ * μ ≤
          ∑ i, score i (outcome i)}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / 3)) := by
  set mean := ∑ i, ∑ a, (p i a).toReal * score i a
  have hmean0 : 0 ≤ mean := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => ?_
    by_cases ha : a ∈ (p i).support
    · exact mul_nonneg ENNReal.toReal_nonneg (hscore i a ha).1
    · rw [(p i).apply_eq_zero_iff a |>.mpr ha, ENNReal.toReal_zero, zero_mul]
  have hμ0 : 0 ≤ μ := hmean0.trans hμ
  have hpos : 0 < 1 + δ := by linarith
  have hlog_le : Real.log (1 + δ) ≤ δ := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hlog_nonneg : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  refine (Cslib.Probability.PMF.pi_sum_ge_le_exp p score hscore hlog_nonneg _).trans
    (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log hpos, add_sub_cancel_left]
  have hstep1 :
      -Real.log (1 + δ) * (mean + δ * μ) + mean * δ ≤
        μ * (δ - (1 + δ) * Real.log (1 + δ)) := by
    have hmul : mean * (δ - Real.log (1 + δ)) ≤ μ * (δ - Real.log (1 + δ)) :=
      mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hlog_le)
    linarith
  have hstep2 :
      μ * (δ - (1 + δ) * Real.log (1 + δ)) ≤ -(δ ^ 2 * μ / (2 + δ)) := by
    calc μ * (δ - (1 + δ) * Real.log (1 + δ))
        ≤ μ * (δ - (1 + δ) * (2 * δ / (δ + 2))) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left
            (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg hδ) (by linarith)) δ) hμ0
      _ = -(δ ^ 2 * μ / (2 + δ)) := by
          have : (0 : ℝ) < 2 + δ := by linarith
          field_simp
          ring
  have hstep3 : -(δ ^ 2 * μ / (2 + δ)) ≤ -(δ ^ 2 * μ / 3) := by
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  exact hstep1.trans (hstep2.trans hstep3)

private def combineSplit {C S : Type*} [DecidableEq C] (V : Finset C)
    (d_out : {c : C // c ∉ V} → S) (d_in : {c : C // c ∈ V} → S) : C → S :=
  fun c => if h : c ∈ V then d_in ⟨c, h⟩ else d_out ⟨c, h⟩

private theorem pi_uniform_eq_bind_split {C S : Type*} [Fintype C] [DecidableEq C]
    [Fintype S] [Nonempty S] (V : Finset C) :
    Cslib.Probability.PMF.pi (fun _ : C => uniformOfFintype S) =
      (Cslib.Probability.PMF.pi (fun _ : {c : C // c ∉ V} => uniformOfFintype S)).bind
        fun d_out =>
          (Cslib.Probability.PMF.pi (fun _ : {c : C // c ∈ V} => uniformOfFintype S)).map
            fun d_in => combineSplit V d_out d_in := by
  let e : (({c : C // c ∉ V} → S) × ({c : C // c ∈ V} → S)) ≃ (C → S) :=
    { toFun := fun p => combineSplit V p.1 p.2
      invFun := fun d => (fun c => d c.1, fun c => d c.1)
      left_inv := fun ⟨d_out, d_in⟩ => by
        ext c
        · simp [combineSplit, c.2]
        · simp [combineSplit, c.2]
      right_inv := fun d => by
        ext c
        by_cases h : c ∈ V <;> simp [combineSplit, h] }
  rw [Cslib.Probability.PMF.pi_uniformOfFintype,
    Cslib.Probability.PMF.pi_uniformOfFintype,
    Cslib.Probability.PMF.pi_uniformOfFintype,
    Cslib.Probability.PMF.uniformOfFintype_bind_map (combineSplit V)]
  exact (uniformOfFintype_map_equiv e).symm

/-- Explicit codeword-space size threshold for `dpw_probabilistic_existence`:
`75 * M / ε² * log (M * (1 + 4 * F * 2^M))`. -/
@[expose] noncomputable def dpwThreshold (M F : ℕ) (ε : ℝ) : ℝ :=
  75 * (M : ℝ) / ε ^ 2 * Real.log ((M : ℝ) * (1 + 4 * (F : ℝ) * (2 : ℝ) ^ M))

/-- **DPW Probabilistic Existence Theorem** (Dziembowski–Pietrzak–Wichs, ICS 2010 / JACM 2018,
Theorem 3.1): for any finite nonempty message space `S` and codeword space `C`, any finite family
`ℱ` of tampering functions `C → C`, and any `0 < ε ≤ 1`, if
`dpwThreshold (Fintype.card S) ℱ.card ε < Fintype.card C`, then there exists a coding scheme
`cs : CodingScheme S C` that is `ε`-non-malleable with respect to `ℱ`. -/
theorem dpw_probabilistic_existence {S C : Type*} [Fintype S] [Nonempty S]
    [Fintype C] [Nonempty C] (ℱ : Finset (C → C)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hN : dpwThreshold (Fintype.card S) ℱ.card ε < (Fintype.card C : ℝ)) :
    ∃ cs : CodingScheme S C, IsNonMalleableCode cs (ℱ : Set (C → C)) ε := by
  classical
  set M : ℕ := Fintype.card S
  set N : ℕ := Fintype.card C
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set δ : ℝ := ε / 5
  have hδ0 : 0 ≤ δ := by positivity
  have hδpos : 0 < δ := by positivity
  have hδ_lt_one : δ < 1 := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := hδ_lt_one.le
  set μ : ℝ := (N : ℝ) / (M : ℝ)
  have hμpos : 0 < μ := div_pos hNpos hMpos
  set P : PMF (C → S) := Cslib.Probability.PMF.pi (fun _ : C => uniformOfFintype S)
  set p₀ : ℝ := Real.exp (-(δ ^ 2 * μ / 3))
  have hp₀_eq : p₀ = Real.exp (-(ε ^ 2 * (N : ℝ) / (75 * (M : ℝ)))) := by
    simp only [p₀, δ, μ]
    congr 1
    ring
  -- Choose a 3-coloring for every tampering function `f : C → C`.
  choose col hcol using fun f : C → C => exists_three_coloring_functional_graph f
  let Fix (f : C → C) : Finset C := Finset.univ.filter fun c => f c = c
  let V (f : C → C) (k : Fin 3) : Finset C := Finset.univ.filter fun c => f c ≠ c ∧ col f c = k
  have hV_indep : ∀ (f : C → C) (k : Fin 3) (c : C), c ∈ V f k → f c ∉ V f k := by
    intro f k c hc hfc
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hc hfc
    exact hcol f c hc.1 (hfc.2.trans hc.2.symm)
  -- Define the three families of bad events for a random decoder `d : C → S`.
  let E₁ (s : S) : Set (C → S) :=
    {d | ((Finset.univ.filter fun c => d c = s).card : ℝ) ≤ (1 - δ) * μ}
  let E₂ (f : C → C) (s : S) : Set (C → S) :=
    {d | ((Fix f).card : ℝ) / (M : ℝ) + δ * μ ≤
      (((Fix f).filter fun c => d c = s).card : ℝ)}
  let E₃ (f : C → C) (k : Fin 3) (s : S) (T : Finset S) : Set (C → S) :=
    {d | (((V f k).filter fun c => d (f c) ∈ T).card : ℝ) / (M : ℝ) + δ * μ ≤
      (((V f k).filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)}
  -- Bound 1: Fiber lower tail via multiplicative Chernoff.
  have hE₁ : ∀ s : S, (P.toOuterMeasure (E₁ s)).toReal ≤ p₀ := by
    intro s
    let score : C → S → ℝ := fun _ a => if a = s then 1 else 0
    have hscore : ∀ c a, a ∈ (uniformOfFintype S).support → score c a ∈ Set.Icc 0 1 := by
      intro _ a _
      dsimp [score]
      split_ifs <;> norm_num
    have hmean : ∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a = μ := by
      have hinner :
          ∀ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a = (M : ℝ)⁻¹ := by
        intro c
        rw [Finset.sum_eq_single s]
        · simp [score, uniformOfFintype_apply, M]
        · intro a _ has
          simp [score, has]
        · intro hs
          exact absurd (Finset.mem_univ s) hs
      simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv, N, μ]
    have hset :
        E₁ s = {d : C → S | ∑ c : C, score c (d c) ≤ (1 - δ) * μ} := by
      ext d
      simp only [E₁, Set.mem_ofPred_eq, score, Finset.sum_boole]
    rw [hset]
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun _ : C => uniformOfFintype S) score hscore (le_of_eq hmean.symm) hδ0
    refine hch.trans (Real.exp_le_exp.mpr ?_)
    rw [neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  -- Bound 2: Fixed-point upper tail.
  have hE₂ : ∀ (f : C → C) (s : S), (P.toOuterMeasure (E₂ f s)).toReal ≤ p₀ := by
    intro f s
    let score : C → S → ℝ := fun c a => if c ∈ Fix f ∧ a = s then 1 else 0
    have hscore : ∀ c a, a ∈ (uniformOfFintype S).support → score c a ∈ Set.Icc 0 1 := by
      intro _ a _
      dsimp [score]
      split_ifs <;> norm_num
    have hmean :
        ∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
          ((Fix f).card : ℝ) / (M : ℝ) := by
      have hinner :
          ∀ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
            if c ∈ Fix f then (M : ℝ)⁻¹ else 0 := by
        intro c
        by_cases hc : c ∈ Fix f
        · rw [ite_eq_left hc, Finset.sum_eq_single s]
          · simp [score, hc, uniformOfFintype_apply, M]
          · intro a _ has
            simp [score, hc, has]
          · intro hs
            exact absurd (Finset.mem_univ s) hs
        · rw [ite_eq_right hc]
          exact Finset.sum_eq_zero fun a _ => by simp [score, hc]
      simp only [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        div_eq_mul_inv]
    have hmean_le : ∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a ≤ μ := by
      rw [hmean]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_univ (Fix f))) hMpos.le
    have hset :
        E₂ f s = {d : C → S | (∑ c : C, ∑ a : S, (uniformOfFintype S a).toReal * score c a) +
          δ * μ ≤ ∑ c : C, score c (d c)} := by
      ext d
      rw [hmean]
      simp only [E₂, Set.mem_ofPred_eq, score]
      have hsum :
          (∑ c : C, if c ∈ Fix f ∧ d c = s then (1 : ℝ) else 0) =
            (((Fix f).filter fun c => d c = s).card : ℝ) := by
        rw [Finset.sum_boole]
        congr 2
        ext c
        simp
      rw [hsum]
    rw [hset]
    exact pi_sum_ge_mean_add_mul_of_mean_le _ score hscore hmean_le hδ0 hδ1
  -- Bound 3: 3-colored moved-point upper tail, by conditioning on `d` outside `V f k`.
  have hE₃ : ∀ (f : C → C) (k : Fin 3) (s : S) (T : Finset S),
      (P.toOuterMeasure (E₃ f k s T)).toReal ≤ p₀ := by
    intro f k s T
    have hsplit := pi_uniform_eq_bind_split (S := S) (V f k)
    change (P.toOuterMeasure (E₃ f k s T)).toReal ≤ p₀
    dsimp only [P]
    rw [hsplit]
    have hstep :
        ∀ d_out : {c : C // c ∉ V f k} → S,
          (((Cslib.Probability.PMF.pi
                (fun _ : {c : C // c ∈ V f k} => uniformOfFintype S)).map
              (combineSplit (V f k) d_out)).toOuterMeasure (E₃ f k s T)).toReal ≤ p₀ := by
      intro d_out
      rw [PMF.toOuterMeasure_map_apply]
      let score : {c : C // c ∈ V f k} → S → ℝ := fun c a =>
        if d_out ⟨f c.1, hV_indep f k c.1 c.2⟩ ∈ T ∧ a = s then 1 else 0
      have hscore :
          ∀ c a, a ∈ (uniformOfFintype S).support → score c a ∈ Set.Icc 0 1 := by
        intro _ a _
        dsimp [score]
        split_ifs <;> norm_num
      let M_out : Finset {c : C // c ∈ V f k} :=
        Finset.univ.filter fun c => d_out ⟨f c.1, hV_indep f k c.1 c.2⟩ ∈ T
      have hmean :
          ∑ c : {c : C // c ∈ V f k}, ∑ a : S, (uniformOfFintype S a).toReal * score c a =
            (M_out.card : ℝ) / (M : ℝ) := by
        have hinner :
            ∀ c : {c : C // c ∈ V f k},
              ∑ a : S, (uniformOfFintype S a).toReal * score c a =
                if d_out ⟨f c.1, hV_indep f k c.1 c.2⟩ ∈ T then (M : ℝ)⁻¹ else 0 := by
          intro c
          by_cases hc : d_out ⟨f c.1, hV_indep f k c.1 c.2⟩ ∈ T
          · rw [ite_eq_left hc, Finset.sum_eq_single s]
            · simp [score, hc, uniformOfFintype_apply, M]
            · intro a _ has
              simp [score, hc, has]
            · intro hs
              exact absurd (Finset.mem_univ s) hs
          · rw [ite_eq_right hc]
            exact Finset.sum_eq_zero fun a _ => by simp [score, hc]
        simp only [hinner, M_out, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
          div_eq_mul_inv]
      have hmean_le :
          ∑ c : {c : C // c ∈ V f k}, ∑ a : S, (uniformOfFintype S a).toReal * score c a ≤
            μ := by
        rw [hmean]
        have hcard_le : M_out.card ≤ N := by
          calc M_out.card ≤ Fintype.card {c : C // c ∈ V f k} := Finset.card_le_univ M_out
            _ = (V f k).card := Fintype.card_coe (V f k)
            _ ≤ N := Finset.card_le_univ (V f k)
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hMpos.le
      have hpre :
          combineSplit (V f k) d_out ⁻¹' E₃ f k s T =
            {d_in | (∑ c : {c : C // c ∈ V f k},
                ∑ a : S, (uniformOfFintype S a).toReal * score c a) + δ * μ ≤
              ∑ c : {c : C // c ∈ V f k}, score c (d_in c)} := by
        ext d_in
        rw [hmean]
        simp only [Set.mem_preimage, E₃, Set.mem_ofPred_eq]
        have hcard_M :
            ((V f k).filter fun c => combineSplit (V f k) d_out d_in (f c) ∈ T).card =
              M_out.card := by
          refine Finset.card_bij (fun c hc => ⟨c, (Finset.mem_filter.mp hc).1⟩) ?_ ?_ ?_
          · intro c hc
            rcases Finset.mem_filter.mp hc with ⟨hcV, hfcT⟩
            have hnot : f c ∉ V f k := hV_indep f k c hcV
            simp only [M_out, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [combineSplit, hnot] using hfcT
          · intro c₁ _ c₂ _ h
            exact congrArg Subtype.val h
          · intro ⟨c, hcV⟩ hcM
            simp only [M_out, Finset.mem_filter, Finset.mem_univ, true_and] at hcM
            have hnot : f c ∉ V f k := hV_indep f k c hcV
            exact ⟨c, Finset.mem_filter.mpr ⟨hcV, by simpa [combineSplit, hnot] using hcM⟩, rfl⟩
        have hsum_B :
            (∑ c : {c : C // c ∈ V f k}, score c (d_in c)) =
              (((V f k).filter fun c =>
                combineSplit (V f k) d_out d_in c = s ∧
                  combineSplit (V f k) d_out d_in (f c) ∈ T).card : ℝ) := by
          rw [Finset.sum_boole]
          congr 1
          refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
          · intro ⟨c, hcV⟩ hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            have hnot : f c ∉ V f k := hV_indep f k c hcV
            exact ⟨hcV, by simp [combineSplit, hcV, hc.2], by simp [combineSplit, hnot, hc.1]⟩
          · intro c₁ _ c₂ _ h
            exact Subtype.ext h
          · intro c hc
            rcases Finset.mem_filter.mp hc with ⟨hcV, hcs, hfcT⟩
            have hnot : f c ∉ V f k := hV_indep f k c hcV
            refine ⟨⟨c, hcV⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨by simpa [combineSplit, hnot] using hfcT, by simpa [combineSplit, hcV] using hcs⟩
        rw [hcard_M, hsum_B]
      rw [hpre]
      exact pi_sum_ge_mean_add_mul_of_mean_le _ score hscore hmean_le hδ0 hδ1
    rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
    calc ∑ d_out, (Cslib.Probability.PMF.pi _ d_out).toReal * _
        ≤ ∑ d_out, (Cslib.Probability.PMF.pi _ d_out).toReal * p₀ :=
          Finset.sum_le_sum fun d_out _ =>
            mul_le_mul_of_nonneg_left (hstep d_out) ENNReal.toReal_nonneg
      _ = p₀ := by rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
  -- Union bound over all bad events.
  let Bad₁ : Set (C → S) := ⋃ s ∈ (Finset.univ : Finset S), E₁ s
  let Bad₂ : Set (C → S) := ⋃ f ∈ ℱ, ⋃ s ∈ (Finset.univ : Finset S), E₂ f s
  let Bad₃ : Set (C → S) :=
    ⋃ f ∈ ℱ, ⋃ k ∈ (Finset.univ : Finset (Fin 3)),
      ⋃ s ∈ (Finset.univ : Finset S), ⋃ T ∈ (Finset.univ : Finset (Finset S)), E₃ f k s T
  let Bad : Set (C → S) := Bad₁ ∪ (Bad₂ ∪ Bad₃)
  have hBad₁ : (P.toOuterMeasure Bad₁).toReal ≤ (M : ℝ) * p₀ := by
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ E₁).trans ?_
    calc ∑ s : S, (P.toOuterMeasure (E₁ s)).toReal
        ≤ ∑ _s : S, p₀ := Finset.sum_le_sum fun s _ => hE₁ s
      _ = (M : ℝ) * p₀ := by simp [M]
  have hBad₂ : (P.toOuterMeasure Bad₂).toReal ≤ (ℱ.card : ℝ) * (M : ℝ) * p₀ := by
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P ℱ _).trans ?_
    calc ∑ f ∈ ℱ, (P.toOuterMeasure (⋃ s ∈ (Finset.univ : Finset S), E₂ f s)).toReal
        ≤ ∑ f ∈ ℱ, ∑ s : S, (P.toOuterMeasure (E₂ f s)).toReal :=
          Finset.sum_le_sum fun f _ =>
            Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P Finset.univ (E₂ f)
      _ ≤ ∑ _f ∈ ℱ, ∑ _s : S, p₀ :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun s _ => hE₂ f s
      _ = (ℱ.card : ℝ) * (M : ℝ) * p₀ := by simp [M, mul_assoc]
  have hBad₃ :
      (P.toOuterMeasure Bad₃).toReal ≤ (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M * p₀ := by
    refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le P ℱ _).trans ?_
    calc ∑ f ∈ ℱ, (P.toOuterMeasure _).toReal
        ≤ ∑ f ∈ ℱ, ∑ k : Fin 3, ∑ s : S, ∑ T : Finset S,
            (P.toOuterMeasure (E₃ f k s T)).toReal := by
          refine Finset.sum_le_sum fun f _ => ?_
          refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
            P Finset.univ _).trans (Finset.sum_le_sum fun k _ => ?_)
          refine (Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
            P Finset.univ _).trans (Finset.sum_le_sum fun s _ => ?_)
          exact Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le
            P Finset.univ (E₃ f k s)
      _ ≤ ∑ _f ∈ ℱ, ∑ _k : Fin 3, ∑ _s : S, ∑ _T : Finset S, p₀ :=
          Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun T _ => hE₃ f k s T
      _ = (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M * p₀ := by
          simp [M, Fintype.card_finset, mul_assoc]
  have hBad_le :
      (P.toOuterMeasure Bad).toReal ≤
        ((M : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ M)) * p₀ := by
    have h12 :
        (P.toOuterMeasure Bad).toReal ≤
          (P.toOuterMeasure Bad₁).toReal + (P.toOuterMeasure (Bad₂ ∪ Bad₃)).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le Bad₁ (Bad₂ ∪ Bad₃))
        (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
    have h23 :
        (P.toOuterMeasure (Bad₂ ∪ Bad₃)).toReal ≤
          (P.toOuterMeasure Bad₂).toReal + (P.toOuterMeasure Bad₃).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le Bad₂ Bad₃)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
        (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
    have hcoeff :
        (M : ℝ) + (ℱ.card : ℝ) * (M : ℝ) +
          (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M ≤
            (M : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ M) := by
      have hFM : (ℱ.card : ℝ) * (M : ℝ) ≤ (ℱ.card : ℝ) * (M : ℝ) * (2 : ℝ) ^ M :=
        le_mul_of_one_le_right (by positivity) hpow
      linarith
    have hp₀_nonneg : 0 ≤ p₀ := (Real.exp_pos _).le
    calc (P.toOuterMeasure Bad).toReal
        ≤ (M : ℝ) * p₀ + (ℱ.card : ℝ) * (M : ℝ) * p₀ +
            (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M * p₀ := by linarith
      _ = ((M : ℝ) + (ℱ.card : ℝ) * (M : ℝ) +
            (ℱ.card : ℝ) * 3 * (M : ℝ) * (2 : ℝ) ^ M) * p₀ := by ring
      _ ≤ ((M : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ M)) * p₀ :=
          mul_le_mul_of_nonneg_right hcoeff hp₀_nonneg
  have hBad_lt : (P.toOuterMeasure Bad).toReal < 1 := by
    refine hBad_le.trans_lt ?_
    set A : ℝ := (M : ℝ) * (1 + 4 * (ℱ.card : ℝ) * (2 : ℝ) ^ M)
    have hApos : 0 < A := by positivity
    rw [hp₀_eq]
    have hlog_lt : Real.log A < ε ^ 2 * (N : ℝ) / (75 * (M : ℝ)) := by
      have hN' : 75 * (M : ℝ) / ε ^ 2 * Real.log A < (N : ℝ) := hN
      have hpos1 : (0 : ℝ) < ε ^ 2 / (75 * (M : ℝ)) := by positivity
      have hmul := mul_lt_mul_of_pos_left hN' hpos1
      have hcancel :
          ε ^ 2 / (75 * (M : ℝ)) * (75 * (M : ℝ) / ε ^ 2 * Real.log A) = Real.log A := by
        field_simp
      rw [hcancel, div_mul_eq_mul_div] at hmul
      exact hmul
    have hexp_lt : Real.exp (Real.log A + -(ε ^ 2 * (N : ℝ) / (75 * (M : ℝ)))) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_add, Real.exp_log hApos] at hexp_lt
  -- Extract a deterministic good decoder `d ∉ Bad`.
  have hGood_pos : 0 < (P.toOuterMeasure Badᶜ).toReal := by
    have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P Bad
    linarith
  obtain ⟨d, hd_good, _⟩ :=
    (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff P Badᶜ).mp hGood_pos
  have hd₁ : ∀ s : S, (1 - δ) * μ < ((Finset.univ.filter fun c => d c = s).card : ℝ) := by
    intro s
    by_contra hle
    push Not at hle
    exact hd_good (Or.inl (Set.mem_biUnion (Finset.mem_univ s) hle))
  have hd₂ : ∀ f ∈ ℱ, ∀ s : S,
      (((Fix f).filter fun c => d c = s).card : ℝ) <
        ((Fix f).card : ℝ) / (M : ℝ) + δ * μ := by
    intro f hf s
    by_contra hle
    push Not at hle
    exact hd_good (Or.inr (Or.inl
      (Set.mem_biUnion hf (Set.mem_biUnion (Finset.mem_univ s) hle))))
  have hd₃ : ∀ f ∈ ℱ, ∀ (k : Fin 3) (s : S) (T : Finset S),
      (((V f k).filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) <
        (((V f k).filter fun c => d (f c) ∈ T).card : ℝ) / (M : ℝ) + δ * μ := by
    intro f hf k s T
    by_contra hle
    push Not at hle
    exact hd_good (Or.inr (Or.inr
      (Set.mem_biUnion hf (Set.mem_biUnion (Finset.mem_univ k)
        (Set.mem_biUnion (Finset.mem_univ s) (Set.mem_biUnion (Finset.mem_univ T) hle))))))
  -- Build the coding scheme from the fibers of `d`.
  let F (s : S) : Finset C := Finset.univ.filter fun c => d c = s
  have hF_nonempty : ∀ s : S, (F s).Nonempty := by
    intro s
    have hpos : (0 : ℝ) < ((F s).card : ℝ) := lt_trans (by
      have h1d : (0 : ℝ) < 1 - δ := by linarith [hδ_lt_one]
      exact mul_pos h1d hμpos) (hd₁ s)
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  let cs : CodingScheme S C :=
    { encode := fun s => uniformOfFinset (F s) (hF_nonempty s)
      decode := fun c => some (d c)
      correct := fun s c hc => by
        have hmem : c ∈ F s := (mem_support_uniformOfFinset_iff (hF_nonempty s) c).mp hc
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rw [hmem] }
  refine ⟨cs, fun f hf => ?_⟩
  -- Canonical DPW simulator: sample `c ← U(C)`, output `same*` if `f c = c`, else `d (f c)`.
  let sim : PMF (Option (Option S)) :=
    (uniformOfFintype C).map fun c => if f c = c then none else some (some (d (f c)))
  refine ⟨sim, fun s => ?_⟩
  set p : PMF (Option S) := tamperExp cs f s
  set q : PMF (Option S) := evalSim sim s
  have hq_eq : q = (uniformOfFintype C).map fun c =>
      some (if f c = c then s else d (f c)) := by
    simp only [q, evalSim, sim, PMF.map_comp]
    congr 1
    funext c
    by_cases hfc : f c = c <;> simp [hfc]
  have hp_none : p none = 0 := by
    simp [p, tamperExp, cs, PMF.map_apply]
  have hq_none : q none = 0 := by
    rw [hq_eq]
    simp [PMF.map_apply]
  -- Express `dist p q` via the maximizing subset `T ⊆ S`.
  let T : Finset S := Finset.univ.filter fun t : S => (q (some t)).toReal < (p (some t)).toReal
  have hdist : dist p q = (∑ t ∈ T, (p (some t)).toReal) - ∑ t ∈ T, (q (some t)).toReal := by
    rw [Cslib.Probability.PMF.dist_eq_sum_filter_lt]
    have hfilt :
        Finset.univ.filter (fun a : Option S => (q a).toReal < (p a).toReal) =
          T.image some := by
      ext a
      cases a with
      | none =>
        simp [hp_none, hq_none]
      | some t =>
        simp [T]
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), Finset.sum_sub_distrib]
  -- Evaluate the `p`-mass and `q`-mass of `T` as exact finset fractions.
  have hp_mass :
      ∑ t ∈ T, (p (some t)).toReal =
        (((F s).filter fun c => d (f c) ∈ T).card : ℝ) / ((F s).card : ℝ) := by
    have h1 :
        (p.toOuterMeasure ((some : S → Option S) '' (T : Set S))).toReal =
          ∑ t ∈ T, (p (some t)).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hcongr :
          (∑ a : Option S, if a ∈ (some : S → Option S) '' (T : Set S) then (p a).toReal else 0) =
            ∑ a ∈ T.image some, (p a).toReal := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext a
        simp
      rw [hcongr, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rw [← h1]
    simp only [p, tamperExp, cs, PMF.toOuterMeasure_map_apply]
    have hpre :
        (fun c : C => some (d (f c))) ⁻¹' ((some : S → Option S) '' (T : Set S)) =
          {c : C | d (f c) ∈ T} := by
      ext c
      simp
    rw [hpre, Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    rfl
  have hq_mass :
      ∑ t ∈ T, (q (some t)).toReal =
        ((Finset.univ.filter fun c : C => (if f c = c then s else d (f c)) ∈ T).card : ℝ) /
          (N : ℝ) := by
    have h1 :
        (q.toOuterMeasure ((some : S → Option S) '' (T : Set S))).toReal =
          ∑ t ∈ T, (q (some t)).toReal := by
      rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      have hcongr :
          (∑ a : Option S, if a ∈ (some : S → Option S) '' (T : Set S) then (q a).toReal else 0) =
            ∑ a ∈ T.image some, (q a).toReal := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext a
        simp
      rw [hcongr, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rw [← h1, hq_eq, PMF.toOuterMeasure_map_apply]
    have hpre :
        (fun c : C => some (if f c = c then s else d (f c))) ⁻¹'
            ((some : S → Option S) '' (T : Set S)) =
          {c : C | (if f c = c then s else d (f c)) ∈ T} := by
      ext c
      simp
    rw [hpre, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    rfl
  -- Partition `C` into `Fix f ⊔ V f 0 ⊔ V f 1 ⊔ V f 2`.
  have hpart_disj :
      ∀ (P_pred : C → Prop) [DecidablePred P_pred],
        (Finset.univ.filter P_pred).card =
          ((Fix f).filter P_pred).card + ∑ k : Fin 3, ((V f k).filter P_pred).card := by
    intro P_pred _
    have hunion :
        Finset.univ.filter P_pred =
          ((Fix f).filter P_pred) ∪
            (Finset.univ : Finset (Fin 3)).biUnion (fun k => (V f k).filter P_pred) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_biUnion, Fix, V]
      constructor
      · intro hP
        by_cases hfc : f c = c
        · exact Or.inl ⟨hfc, hP⟩
        · exact Or.inr ⟨col f c, ⟨hfc, rfl⟩, hP⟩
      · rintro (⟨_, hP⟩ | ⟨_, _, hP⟩) <;> exact hP
    have hdisj1 :
        Disjoint ((Fix f).filter P_pred)
          ((Finset.univ : Finset (Fin 3)).biUnion (fun k => (V f k).filter P_pred)) := by
      rw [Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fix, Finset.mem_biUnion, V]
        at hc1 hc2
      rcases hc2 with ⟨_, ⟨hfc, _⟩, _⟩
      exact hfc hc1.1
    have hdisj2 :
        ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
          (fun k => (V f k).filter P_pred) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro c hc1 hc2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, V] at hc1 hc2
      exact hne (hc1.1.2.symm.trans hc2.1.2)
    rw [hunion, Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]
  -- Apply the partition to the `p`-numerator and `q`-numerator.
  set C_T : ℝ := (((F s).filter fun c => d (f c) ∈ T).card : ℝ)
  set D_T : ℝ :=
    ((Finset.univ.filter fun c : C => (if f c = c then s else d (f c)) ∈ T).card : ℝ)
  have hC_T_eq :
      C_T = (if s ∈ T then (((Fix f).filter fun c => d c = s).card : ℝ) else 0) +
        ∑ k : Fin 3, (((V f k).filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) := by
    have h0 :
        ((F s).filter fun c => d (f c) ∈ T).card =
          (Finset.univ.filter fun c : C => d c = s ∧ d (f c) ∈ T).card := by
      congr 1
      ext c
      simp [F]
    have h1 := hpart_disj (fun c : C => d c = s ∧ d (f c) ∈ T)
    have hfix :
        ((Fix f).filter fun c => d c = s ∧ d (f c) ∈ T).card =
          if s ∈ T then ((Fix f).filter fun c => d c = s).card else 0 := by
      by_cases hsT : s ∈ T
      · rw [ite_eq_left hsT]
        congr 1
        ext c
        simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hfc, hcs, _⟩; exact ⟨hfc, hcs⟩
        · rintro ⟨hfc, hcs⟩; exact ⟨hfc, hcs, by rw [hfc, hcs]; exact hsT⟩
      · rw [ite_eq_right hsT, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc hcond
        simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        rw [hc, hcond.1] at hcond
        exact hsT hcond.2
    simp only [C_T, h0, h1, hfix, Nat.cast_add, Nat.cast_sum]
    split_ifs <;> simp
  have hD_T_eq :
      D_T = (if s ∈ T then ((Fix f).card : ℝ) else 0) +
        ∑ k : Fin 3, (((V f k).filter fun c => d (f c) ∈ T).card : ℝ) := by
    have h1 := hpart_disj (fun c : C => (if f c = c then s else d (f c)) ∈ T)
    have hfix :
        ((Fix f).filter fun c => (if f c = c then s else d (f c)) ∈ T).card =
          if s ∈ T then (Fix f).card else 0 := by
      by_cases hsT : s ∈ T
      · rw [ite_eq_left hsT]
        congr 1
        ext c
        simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact h.1
        · intro h; exact ⟨h, by simp [h, hsT]⟩
      · rw [ite_eq_right hsT, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro c hc
        simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp [hc, hsT]
    have hV_eq :
        ∀ k : Fin 3,
          ((V f k).filter fun c => (if f c = c then s else d (f c)) ∈ T).card =
            ((V f k).filter fun c => d (f c) ∈ T).card := by
      intro k
      congr 1
      ext c
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hfc, hcolc⟩, hT⟩
        exact ⟨⟨hfc, hcolc⟩, by simpa [hfc] using hT⟩
      · rintro ⟨⟨hfc, hcolc⟩, hT⟩
        exact ⟨⟨hfc, hcolc⟩, by simpa [hfc] using hT⟩
    simp only [D_T, h1, hfix, hV_eq, Nat.cast_add, Nat.cast_sum]
    split_ifs <;> simp
  -- Combine the fiber lower tail and fixed/moved upper tails to conclude `dist p q ≤ ε`.
  set m : ℝ := ((F s).card : ℝ)
  have hm_gt : (1 - δ) * μ < m := hd₁ s
  have hm_pos : 0 < m := lt_trans (mul_pos (by linarith [hδ_lt_one]) hμpos) hm_gt
  have hC_T_nonneg : 0 ≤ C_T := Nat.cast_nonneg _
  have hC_T_le : C_T ≤ m := Nat.cast_le.mpr (Finset.card_filter_le (F s) _)
  have hterm1 : C_T / m - C_T / μ ≤ δ := by
    have hfact : C_T / m - C_T / μ = (C_T / m) * (1 - m / μ) := by
      field_simp
    rw [hfact]
    have hfrac_nonneg : 0 ≤ C_T / m := div_nonneg hC_T_nonneg hm_pos.le
    have hfrac_le1 : C_T / m ≤ 1 := (div_le_one hm_pos).mpr hC_T_le
    have h1m : 1 - m / μ < δ := by
      have hdiv : 1 - δ < m / μ := (lt_div_iff₀ hμpos).mpr hm_gt
      linarith
    by_cases hsign : 0 ≤ 1 - m / μ
    · calc (C_T / m) * (1 - m / μ) ≤ 1 * (1 - m / μ) :=
            mul_le_mul_of_nonneg_right hfrac_le1 hsign
        _ ≤ δ := by linarith
    · push Not at hsign
      have hnonpos : (C_T / m) * (1 - m / μ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hfrac_nonneg hsign.le
      linarith
  have hterm2 : C_T / μ - D_T / (N : ℝ) ≤ 4 * δ := by
    have hD_div : D_T / (N : ℝ) = (D_T / (M : ℝ)) / μ := by
      simp only [μ]
      field_simp
    rw [hD_div, ← sub_div, div_le_iff₀ hμpos]
    have hfix_diff :
        (if s ∈ T then (((Fix f).filter fun c => d c = s).card : ℝ) else 0) -
          (if s ∈ T then ((Fix f).card : ℝ) else 0) / (M : ℝ) ≤ δ * μ := by
      by_cases hsT : s ∈ T
      · simp only [hsT, ↓reduceIte]
        linarith [hd₂ f hf s]
      · simp only [hsT, ↓reduceIte, zero_div, sub_self]
        exact mul_nonneg hδ0 hμpos.le
    have hmove_diff :
        (∑ k : Fin 3, (((V f k).filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ)) -
          (∑ k : Fin 3, (((V f k).filter fun c => d (f c) ∈ T).card : ℝ)) / (M : ℝ) ≤
            3 * (δ * μ) := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      calc ∑ k : Fin 3,
              ((((V f k).filter fun c => d c = s ∧ d (f c) ∈ T).card : ℝ) -
                (((V f k).filter fun c => d (f c) ∈ T).card : ℝ) / (M : ℝ))
          ≤ ∑ _k : Fin 3, δ * μ :=
            Finset.sum_le_sum fun k _ => by linarith [hd₃ f hf k s T]
        _ = 3 * (δ * μ) := by simp
    rw [hC_T_eq, hD_T_eq, add_div]
    linarith
  rw [hdist, hp_mass, hq_mass]
  change C_T / m - D_T / (N : ℝ) ≤ ε
  have h5δ : 5 * δ = ε := by dsimp [δ]; ring
  linarith

/-! ### 5. Non-Vacuity Examples -/

/-- Non-vacuity: the CDFPW polynomial AMD code over `ZMod 7` with `d = 1` gives an explicit
`(2 / 7)`-non-malleable code against all additive tampering offsets. -/
example :
    IsNonMalleableCode (AMDCode.cdfpwAMD (ZMod 7) 1).toAMDCode.toCodingScheme
      {f | ∃ Δ : (Fin 1 → ZMod 7) × ZMod 7 × ZMod 7, f = (· + Δ)}
      ((2 : ℝ) / 7) := by
  have h3 : ((1 + 2 : ℕ) : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  simpa [ZMod.card] using cdfpwAMD_isNonMalleableCode_additive (F := ZMod 7) 1 h3

/-- Non-vacuity: no coding scheme for `Bool` messages is `(1 / 3)`-non-malleable against all
functions `Set.univ`. -/
example {C : Type*} (cs : CodingScheme Bool C) :
    ¬ IsNonMalleableCode cs Set.univ (1 / 3) :=
  not_isNonMalleableCode_allFunctions cs (by decide) (by norm_num)

/-- Non-vacuity of `dpw_probabilistic_existence` strictly below the `1 / 2` impossibility barrier:
for `Bool` messages, `C = Fin 7000`, and a two-function tampering family `{id, (· + 1)}`, there
exists a `(1 / 3)`-non-malleable code. -/
example :
    ∃ cs : CodingScheme Bool (Fin 7000),
      IsNonMalleableCode cs
        (({id, fun x : Fin 7000 => x + 1} : Finset (Fin 7000 → Fin 7000)) :
          Set (Fin 7000 → Fin 7000)) (1 / 3) := by
  refine dpw_probabilistic_existence
    ({id, fun x : Fin 7000 => x + 1} : Finset (Fin 7000 → Fin 7000))
    (by norm_num) (by norm_num) ?_
  rw [dpwThreshold]
  simp only [Fintype.card_bool, Fintype.card_fin]
  have hcard_le :
      (({id, fun x : Fin 7000 => x + 1} : Finset (Fin 7000 → Fin 7000)).card : ℝ) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  have harg_pos :
      (0 : ℝ) < (2 : ℝ) *
        (1 + 4 * (({id, fun x : Fin 7000 => x + 1} :
          Finset (Fin 7000 → Fin 7000)).card : ℝ) * (2 : ℝ) ^ 2) := by
    positivity
  have harg_le :
      (2 : ℝ) * (1 + 4 * (({id, fun x : Fin 7000 => x + 1} :
          Finset (Fin 7000 → Fin 7000)).card : ℝ) * (2 : ℝ) ^ 2) ≤ 66 := by
    linarith
  have hlog_lt : Real.log 66 < 5 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.7 : ℝ) ^ 5 < Real.exp 1 ^ 5 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow ⊢
    linarith
  have hlog_le :
      Real.log ((2 : ℝ) * (1 + 4 * (({id, fun x : Fin 7000 => x + 1} :
          Finset (Fin 7000 → Fin 7000)).card : ℝ) * (2 : ℝ) ^ 2)) < 5 :=
    (Real.log_le_log harg_pos harg_le).trans_lt hlog_lt
  have hcoef : (75 * (2 : ℝ) / ((1 : ℝ) / 3) ^ 2) = 1350 := by norm_num
  push_cast
  rw [hcoef]
  linarith

end NonMalleableCode

end PaperLib.InformationTheory.Cryptography
