module

public import PaperLib.InformationTheory.Cryptography.VerifiableRandomFunction.DodisYampolskiy

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Dodis–Yampolskiy '05 VRF Security Reductions (`Q`-DBDHI)

This module proves selective and adaptive pseudorandomness of the Dodis–Yampolskiy '05 VRF
(`PaperLib.InformationTheory.Cryptography.VerifiableRandomFunction.DodisYampolskiy`) under the
asymmetric Decision `Q`-BDHI assumption via the exact degree-`Q` polynomial-division reduction
(requiring no `2Q` powers), together with concrete `ZMod 11` non-vacuity witnesses.

## Main definitions

- `fintypeGT`: canonical `Fintype` witness on `P.GT.Carrier d`.
- `dySelectiveAdvantage`, `dyAdaptiveAdvantage`: selective and adaptive VRF advantages on a finite
  domain `D : Finset (ZMod q)`.
- `dySelectiveToQDBDHI`: degree-`Q` polynomial-division reduction from selective VRF
  pseudorandomness to asymmetric Decision `Q`-BDHI.
- `dyAdaptiveToQDBDHI`: uniform-target guessing reduction from adaptive VRF pseudorandomness on
  polynomial-size domains `D` to asymmetric Decision `Q`-BDHI.

## Main results

- `advantage_dySelectiveReal_qDBDHIReal_le`, `advantage_dySelectiveRand_qDBDHIRand_le`: real-world
  and random-world simulation hops bounded by `|D| / q`.
- `dyVRF_selective_pr_of_qDBDHI`: selective pseudorandomness bound
  `dySelectiveAdvantage P d D x* A ≤ qDBDHIAdvantage P d Q (dySelectiveToQDBDHI ...) + 2 * |D| / q`.
- `dyVRF_adaptive_pr_of_polyDomain`: adaptive pseudorandomness bound
  `dyAdaptiveAdvantage P d D A ≤ |D| * (qDBDHIAdvantage P d Q (dyAdaptiveToQDBDHI ...) + 2*|D|/q)`.

## References

- Y. Dodis and A. Yampolskiy, *A Verifiable Random Function with Short Proofs and Keys*, PKC 2005,
  LNCS 3386, pp. 416–431, doi:10.1007/978-3-540-30580-4_28.
- S. Micali, M. O. Rabin, and S. P. Vadhan, *Verifiable Random Functions*, 40th Annual Symposium
  on Foundations of Computer Science (FOCS 1999), IEEE, pp. 120–130,
  doi:10.1109/SFFCS.1999.814584.
- D. Boneh and X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004, LNCS 3027, pp. 223–238, doi:10.1007/978-3-540-24676-3_14.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.VerifiableRandomFunction

open Cslib Cslib.Crypto Cslib.Probability Polynomial Finset Turing.MultiTapeTM
open PaperLib.InformationTheory.Cryptography.PolynomialCommitment
open scoped BigOperators ENNReal NNReal

/-! ## Selective and Adaptive Pseudorandomness Reductions -/

section DYSecurity

/-- Non-instance `Fintype` witness on `P.GT.Carrier d`, matching `ZMod (P.G₀.order d)` via
`P.GT.toFamily.smul_generator_bijective d` (mirrors `PairingGroupFamily.fintypeG₀`). -/
@[instance_reducible]
noncomputable def fintypeGT (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Fintype (P.GT.Carrier d) :=
  Fintype.ofBijective _ (P.GT.toFamily.smul_generator_bijective d)

/-- Selective VRF distinguishing advantage for `dyVRFOn P d D` at target `xStar : D`. -/
noncomputable def dySelectiveAdvantage (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) : ℝ≥0 :=
  letI := fintypeGT P d
  (dyVRFOn P d D).selectiveAdvantage xStar A

/-- Adaptive VRF distinguishing advantage for `dyVRFOn P d D`. -/
noncomputable def dyAdaptiveAdvantage (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d)))
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) : ℝ≥0 :=
  letI := fintypeGT P d
  (dyVRFOn P d D).adaptiveAdvantage A

/-- The Dodis–Yampolskiy '05 selective VRF-to-`Q`-DBDHI reduction (PKC 2005, Theorem 2) using the
degree-`Q` polynomial-division trick (no `2Q` powers needed):
re-bases `(g₀', g₁', pk')` by a uniform nonzero `μ ←$ (ZMod q)ˣ` and `f(X) = dyPoly D x*`,
answers queries `x ∈ D \ {x*}` via `dyQueryPoly D x* x`, and synthesizes the challenge
`y* = μ^2 • (e(commitPoly srs p, commitPolyG₂ srs f) + f(0) • e(commitPoly srs p, g₁) + f(0)^2•Z)`.
-/
noncomputable def dySelectiveToQDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (D : Finset (ZMod (P.G₀.order d))) (xStar : D)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    QDBDHIDistinguisher P d Q :=
  fun srs Z => do
    let μ ← $ᵗ (ZMod (P.G₀.order d))ˣ
    let f := dyPoly D xStar.1
    let p := dyChallengeQuot D xStar.1
    let c₀ := f.eval 0
    let g₀' := (μ : ZMod (P.G₀.order d)) • KZG.commitPoly srs f
    let g₁' := (μ : ZMod (P.G₀.order d)) • KZG.commitPolyG₂ srs f
    let pkU := (μ : ZMod (P.G₀.order d)) •
      KZG.commitPolyG₂ srs ((Polynomial.X - Polynomial.C xStar.1) * f)
    let pk' : DYPublicKey P d := ⟨g₀', g₁', pkU⟩
    let yStar := ((μ : ZMod (P.G₀.order d)) ^ 2) •
      (P.pair d (KZG.commitPoly srs p) (KZG.commitPolyG₂ srs f) +
        c₀ • P.pair d (KZG.commitPoly srs p) (P.G₁.generator d) +
        (c₀ ^ 2) • Z)
    let oracle : {x : D // x ≠ xStar} → ProbComp (P.GT.Carrier d × P.G₀.Carrier d) := fun x =>
      let π := (μ : ZMod (P.G₀.order d)) • KZG.commitPoly srs (dyQueryPoly D xStar.1 x.1.1)
      pure (P.pair d π g₁', π)
    VRF.runWithout xStar oracle (A pk' yStar)

/-- The Dodis–Yampolskiy '05 adaptive VRF-to-`Q`-DBDHI reduction on a finite nonempty domain `D`:
guesses the challenge input `x* ←$ D` uniformly and runs `dySelectiveToQDBDHI`. -/
noncomputable def dyAdaptiveToQDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc) {Q : ℕ}
    (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty)
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    QDBDHIDistinguisher P d Q :=
  letI : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
  fun srs Z => do
    let xStar ← $ᵗ D
    dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A) srs Z

/-- If two families of games over a finite nonempty type `α` agree outside a bad set `bad`, then
their uniform mixtures have distinguishing advantage at most `bad.card / |α|`. -/
private theorem advantage_bind_uniformOfFintype_of_not_mem_le {α : Type*}
    [Fintype α] [Nonempty α]
    (bad : Finset α) (g₁ g₂ : α → Game) (h : ∀ a, a ∉ bad → g₁ a = g₂ a) :
    Game.advantage ((PMF.uniformOfFintype α).bind g₁) ((PMF.uniformOfFintype α).bind g₂) ≤
      (bad.card : ℝ≥0) / (Fintype.card α : ℝ≥0) := by
  classical
  let err : α → Game := fun a => PMF.pure (decide (a ∈ bad))
  have hpt : ∀ a, g₁ a true ≤ g₂ a true + err a true ∧ g₂ a true ≤ g₁ a true + err a true := by
    intro a
    by_cases ha : a ∈ bad
    · simp only [err, PMF.pure_apply, decide_eq_true ha, ↓reduceIte]
      exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
    · rw [h a ha]
      exact ⟨le_self_add, le_self_add⟩
  have hle := Game.advantage_bind_le_succProbability_bind (PMF.uniformOfFintype α) g₁ g₂ err hpt
  refine hle.trans ?_
  have herr : ((PMF.uniformOfFintype α).bind err) true =
      (bad.card : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
    simp only [err, PMF.bind_pure_decide_apply_true]
    have hset : {a : α | a ∈ bad} = (bad : Set α) := rfl
    rw [hset, PMF.toOuterMeasure_uniformOfFintype]
    simp [ENNReal.div_eq_inv_mul, mul_comm]
  have hsucc : Game.succProbability ((PMF.uniformOfFintype α).bind err) =
      (bad.card : ℝ≥0) / (Fintype.card α : ℝ≥0) := by
    simp only [Game.succProbability, herr]
    rw [ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast]
  rw [hsucc]

/-- Pointwise simulation equivalence for the real world at every good trapdoor
`α ∉ D.image (x* - ·)`. -/
private theorem eval_dySelectiveReal_eq_qDBDHIReal_at (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.1 - x)) :
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind (fun r =>
      let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
      let g₁' := (r : ZMod (P.G₀.order d)) • P.G₁.generator d
      let pk' : DYPublicKey P d := ⟨g₀', g₁', (α - xStar.1) • g₁'⟩
      let sk' : DYSecretKey P d := ⟨g₀', g₁', α - xStar.1⟩
      ProbComp.eval (VRF.runWithout xStar
        (fun x => pure ((dyVRFOn P d D).eval sk' x.1))
        (A pk' ((dyVRFOn P d D).eval sk' xStar).1))) =
    ProbComp.eval (dySelectiveToQDBDHI P d D xStar A
      (KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α)
      (α⁻¹ • P.GT.generator d)) := by
  have hα_ne : α ≠ 0 := fun h0 =>
    hα (Finset.mem_image.mpr ⟨xStar.1, xStar.2, by rw [sub_self, h0]⟩)
  have hf_ne : (dyPoly D xStar.1).eval α ≠ 0 := eval_dyPoly_ne_zero_of_not_mem hα
  let fUnit : (ZMod (P.G₀.order d))ˣ := Units.mk0 ((dyPoly D xStar.1).eval α) hf_ne
  have hf_deg : (dyPoly D xStar.1).natDegree ≤ Q := natDegree_dyPoly_le xStar.2 hD
  have hpk_deg : ((Polynomial.X - Polynomial.C xStar.1) * dyPoly D xStar.1).natDegree ≤ Q + 1 :=
    natDegree_pkPoly_le xStar.2 hD
  have hp_deg : (dyChallengeQuot D xStar.1).natDegree ≤ Q :=
    natDegree_dyChallengeQuot_le xStar.2 hD
  simp only [dySelectiveToQDBDHI, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulRight fUnit)]
  congr 1; funext μ
  simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_mk0, fUnit]
  set srs := KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α
  have hg₀' : (μ : ZMod (P.G₀.order d)) • KZG.commitPoly srs (dyPoly D xStar.1) =
      ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₀.generator d := by
    rw [KZG.commitPoly_honestSRS _ _ α hf_deg, smul_smul]
  have hg₁' : (μ : ZMod (P.G₀.order d)) • KZG.commitPolyG₂ srs (dyPoly D xStar.1) =
      ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₁.generator d := by
    rw [KZG.commitPolyG₂_honestSRS _ _ α (hf_deg.trans (Nat.le_succ Q)), smul_smul]
  have hpkU : (μ : ZMod (P.G₀.order d)) •
      KZG.commitPolyG₂ srs ((Polynomial.X - Polynomial.C xStar.1) * dyPoly D xStar.1) =
      (α - xStar.1) • (((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) •
        P.G₁.generator d) := by
    rw [KZG.commitPolyG₂_honestSRS _ _ α hpk_deg, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, smul_smul, smul_smul]
    congr 1; ring
  have hyStar :
      ((μ : ZMod (P.G₀.order d)) ^ 2) •
        (P.pair d (KZG.commitPoly srs (dyChallengeQuot D xStar.1))
            (KZG.commitPolyG₂ srs (dyPoly D xStar.1)) +
          (dyPoly D xStar.1).eval 0 •
            P.pair d (KZG.commitPoly srs (dyChallengeQuot D xStar.1)) (P.G₁.generator d) +
          (dyPoly D xStar.1).eval 0 ^ 2 • (α⁻¹ • P.GT.generator d)) =
      ((α - xStar.1 + xStar.1)⁻¹ •
        P.pair d (((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₀.generator d)
          (((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₁.generator d)) := by
    rw [KZG.commitPoly_honestSRS _ _ α hp_deg,
      KZG.commitPolyG₂_honestSRS _ _ α (hf_deg.trans (Nat.le_succ Q)),
      P.pair_smul_generator_smul_generator, LinearMap.map_smul₂, P.pair_generator,
      smul_smul, smul_smul, ← add_smul, ← add_smul, smul_smul,
      dy_challenge_identity D xStar.1 hα_ne,
      P.pair_smul_generator_smul_generator, smul_smul, sub_add_cancel]
    congr 1; ring
  have horacle :
      (fun x : {x : D // x ≠ xStar} =>
        (pure ((dyVRFOn P d D).eval
          ⟨((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₀.generator d,
           ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₁.generator d,
           α - xStar.1⟩ x.1) : ProbComp (P.GT.Carrier d × P.G₀.Carrier d))) =
      (fun x : {x : D // x ≠ xStar} =>
        let π := (μ : ZMod (P.G₀.order d)) • KZG.commitPoly srs (dyQueryPoly D xStar.1 x.1.1)
        pure (P.pair d π ((μ : ZMod (P.G₀.order d)) •
          KZG.commitPolyG₂ srs (dyPoly D xStar.1)), π)) := by
    funext ⟨⟨x, hxD⟩, hxne⟩
    have hxErase : x ∈ D.erase xStar.1 :=
      Finset.mem_erase.mpr ⟨fun h => hxne (Subtype.ext h), hxD⟩
    have hdenom : α - xStar.1 + x ≠ 0 := by
      intro h0
      apply hα
      refine Finset.mem_image.mpr ⟨x, hxD, ?_⟩
      linear_combination -h0
    have hπ :
        (μ : ZMod (P.G₀.order d)) • KZG.commitPoly srs (dyQueryPoly D xStar.1 x) =
          (α - xStar.1 + x)⁻¹ •
            (((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₀.generator d) := by
      rw [KZG.commitPoly_honestSRS _ _ α (natDegree_dyQueryPoly_le x xStar.2 hD),
        eval_dyQueryPoly hxErase hdenom, smul_smul, smul_smul]
      congr 1; ring
    simp only [dyVRFOn, dyVRF, hg₁', hπ, LinearMap.map_smul₂]
  simp only [dyVRFOn, dyVRF] at *
  rw [← horacle, hg₀', hg₁', hpkU, hyStar]

/-- Pointwise simulation equivalence for the random world at every good trapdoor
`α ∉ D.image (x* - ·)`. -/
private theorem eval_dySelectiveRand_eq_qDBDHIRand_at (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d))
    {α : ZMod (P.G₀.order d)} (hα : α ∉ D.image (fun x => xStar.1 - x)) :
    letI := fintypeGT P d
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind (fun r =>
      let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
      let g₁' := (r : ZMod (P.G₀.order d)) • P.G₁.generator d
      let pk' : DYPublicKey P d := ⟨g₀', g₁', (α - xStar.1) • g₁'⟩
      let sk' : DYSecretKey P d := ⟨g₀', g₁', α - xStar.1⟩
      (PMF.uniformOfFintype (P.GT.Carrier d)).bind fun yStar =>
        ProbComp.eval (VRF.runWithout xStar
          (fun x => pure ((dyVRFOn P d D).eval sk' x.1))
          (A pk' yStar))) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun δ =>
      ProbComp.eval (dySelectiveToQDBDHI P d D xStar A
        (KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α)
        (δ • P.GT.generator d))) := by
  let _ := fintypeGT P d
  have hf_ne : (dyPoly D xStar.1).eval α ≠ 0 := eval_dyPoly_ne_zero_of_not_mem hα
  let fUnit : (ZMod (P.G₀.order d))ˣ := Units.mk0 ((dyPoly D xStar.1).eval α) hf_ne
  have hf_deg : (dyPoly D xStar.1).natDegree ≤ Q := natDegree_dyPoly_le xStar.2 hD
  have hpk_deg : ((Polynomial.X - Polynomial.C xStar.1) * dyPoly D xStar.1).natDegree ≤ Q + 1 :=
    natDegree_pkPoly_le xStar.2 hD
  have hp_deg : (dyChallengeQuot D xStar.1).natDegree ≤ Q :=
    natDegree_dyChallengeQuot_le xStar.2 hD
  have hc₀_ne : (dyPoly D xStar.1).eval 0 ≠ 0 := eval_dyPoly_zero_ne_zero D xStar.1
  simp only [dySelectiveToQDBDHI, ProbComp.eval_bind, ProbComp.eval_uniform]
  conv_rhs => rw [PMF.bind_comm]
  rw [← PMF.uniformOfFintype_bind_equiv (Equiv.mulRight fUnit)]
  congr 1; funext μ
  simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_mk0, fUnit]
  set srs := KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α
  have hg₀' : (μ : ZMod (P.G₀.order d)) • KZG.commitPoly srs (dyPoly D xStar.1) =
      ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₀.generator d := by
    rw [KZG.commitPoly_honestSRS _ _ α hf_deg, smul_smul]
  have hg₁' : (μ : ZMod (P.G₀.order d)) • KZG.commitPolyG₂ srs (dyPoly D xStar.1) =
      ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₁.generator d := by
    rw [KZG.commitPolyG₂_honestSRS _ _ α (hf_deg.trans (Nat.le_succ Q)), smul_smul]
  have hpkU : (μ : ZMod (P.G₀.order d)) •
      KZG.commitPolyG₂ srs ((Polynomial.X - Polynomial.C xStar.1) * dyPoly D xStar.1) =
      (α - xStar.1) • (((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) •
        P.G₁.generator d) := by
    rw [KZG.commitPolyG₂_honestSRS _ _ α hpk_deg, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, smul_smul, smul_smul]
    congr 1; ring
  have horacle :
      (fun x : {x : D // x ≠ xStar} =>
        (pure ((dyVRFOn P d D).eval
          ⟨((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₀.generator d,
           ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₁.generator d,
           α - xStar.1⟩ x.1) : ProbComp (P.GT.Carrier d × P.G₀.Carrier d))) =
      (fun x : {x : D // x ≠ xStar} =>
        let π := (μ : ZMod (P.G₀.order d)) • KZG.commitPoly srs (dyQueryPoly D xStar.1 x.1.1)
        pure (P.pair d π ((μ : ZMod (P.G₀.order d)) •
          KZG.commitPolyG₂ srs (dyPoly D xStar.1)), π)) := by
    funext ⟨⟨x, hxD⟩, hxne⟩
    have hxErase : x ∈ D.erase xStar.1 :=
      Finset.mem_erase.mpr ⟨fun h => hxne (Subtype.ext h), hxD⟩
    have hdenom : α - xStar.1 + x ≠ 0 := by
      intro h0
      apply hα
      refine Finset.mem_image.mpr ⟨x, hxD, ?_⟩
      linear_combination -h0
    have hπ :
        (μ : ZMod (P.G₀.order d)) • KZG.commitPoly srs (dyQueryPoly D xStar.1 x) =
          (α - xStar.1 + x)⁻¹ •
            (((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval α) • P.G₀.generator d) := by
      rw [KZG.commitPoly_honestSRS _ _ α (natDegree_dyQueryPoly_le x xStar.2 hD),
        eval_dyQueryPoly hxErase hdenom, smul_smul, smul_smul]
      congr 1; ring
    simp only [dyVRFOn, dyVRF, hg₁', hπ, LinearMap.map_smul₂]
  rw [← horacle, hg₀', hg₁', hpkU]
  let a : ZMod (P.G₀.order d) := ((μ : ZMod (P.G₀.order d)) * (dyPoly D xStar.1).eval 0) ^ 2
  have ha_ne : a ≠ 0 := pow_ne_zero 2 (mul_ne_zero μ.ne_zero hc₀_ne)
  let b : ZMod (P.G₀.order d) :=
    (μ : ZMod (P.G₀.order d)) ^ 2 *
      ((dyChallengeQuot D xStar.1).eval α * (dyPoly D xStar.1).eval α +
        (dyPoly D xStar.1).eval 0 * (dyChallengeQuot D xStar.1).eval α)
  let aff : ZMod (P.G₀.order d) ≃ ZMod (P.G₀.order d) :=
    (Equiv.mulLeft₀ a ha_ne).trans (Equiv.addLeft b)
  have hbij : Function.Bijective (fun c : ZMod (P.G₀.order d) => c • P.GT.generator d) :=
    P.GT.toFamily.smul_generator_bijective d
  rw [← PMF.uniformOfFintype_bind_bijective hbij (fun _ => rfl),
    ← PMF.uniformOfFintype_bind_equiv aff]
  congr 1; funext δ
  have hyδ :
      ((μ : ZMod (P.G₀.order d)) ^ 2) •
        (P.pair d (KZG.commitPoly srs (dyChallengeQuot D xStar.1))
            (KZG.commitPolyG₂ srs (dyPoly D xStar.1)) +
          (dyPoly D xStar.1).eval 0 •
            P.pair d (KZG.commitPoly srs (dyChallengeQuot D xStar.1)) (P.G₁.generator d) +
          (dyPoly D xStar.1).eval 0 ^ 2 • (δ • P.GT.generator d)) =
      aff δ • P.GT.generator d := by
    rw [KZG.commitPoly_honestSRS _ _ α hp_deg,
      KZG.commitPolyG₂_honestSRS _ _ α (hf_deg.trans (Nat.le_succ Q)),
      P.pair_smul_generator_smul_generator, LinearMap.map_smul₂, P.pair_generator,
      smul_smul, smul_smul, ← add_smul, ← add_smul, smul_smul]
    congr 1
    simp only [aff, Equiv.trans_apply, Equiv.mulLeft₀_apply, Equiv.coe_addLeft, a, b]
    ring
  rw [hyδ]

/-- Real-world game hop between the selective VRF real game and the real `Q`-DBDHI experiment:
their distinguishing advantage is at most `|D| / q`. -/
theorem advantage_dySelectiveReal_qDBDHIReal_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    letI := fintypeGT P d
    Game.advantage
        ((dyVRFOn P d D).SelectiveGame false xStar A)
        (ProbComp.eval (qDBDHIRealExperiment P d Q (dySelectiveToQDBDHI P d D xStar A))) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
  let _ := fintypeGT P d
  have hreal :
      (dyVRFOn P d D).SelectiveGame false xStar A =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun r =>
            let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
            let g₁' := (r : ZMod (P.G₀.order d)) • P.G₁.generator d
            let pk' : DYPublicKey P d := ⟨g₀', g₁', (α - xStar.1) • g₁'⟩
            let sk' : DYSecretKey P d := ⟨g₀', g₁', α - xStar.1⟩
            ProbComp.eval (VRF.runWithout xStar
              (fun x => pure ((dyVRFOn P d D).eval sk' x.1))
              (A pk' ((dyVRFOn P d D).eval sk' xStar).1)) := by
    simp only [VRF.SelectiveGame, VRF.selectiveExperiment, dyVRFOn, dyVRF, Bool.false_eq_true,
      ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm]
    exact (PMF.uniformOfFintype_bind_equiv (Equiv.subRight xStar.1) _).symm
  have hq :
      ProbComp.eval (qDBDHIRealExperiment P d Q (dySelectiveToQDBDHI P d D xStar A)) =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          ProbComp.eval (dySelectiveToQDBDHI P d D xStar A
            (KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α)
            (α⁻¹ • P.GT.generator d)) := by
    simp only [qDBDHIRealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [hreal, hq]
  let bad : Finset (ZMod (P.G₀.order d)) := D.image (fun x => xStar.1 - x)
  have hle := advantage_bind_uniformOfFintype_of_not_mem_le bad _ _
    fun α hα => eval_dySelectiveReal_eq_qDBDHIReal_at P d D xStar hD A hα
  refine hle.trans ?_
  rw [ZMod.card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (Nat.cast_nonneg _)

/-- Random-world game hop between the selective VRF random game and the random `Q`-DBDHI
experiment: their distinguishing advantage is at most `|D| / q`. -/
theorem advantage_dySelectiveRand_qDBDHIRand_le (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    letI := fintypeGT P d
    Game.advantage
        ((dyVRFOn P d D).SelectiveGame true xStar A)
        (ProbComp.eval (qDBDHIRandomExperiment P d Q (dySelectiveToQDBDHI P d D xStar A))) ≤
      (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
  let _ := fintypeGT P d
  have hrand :
      (dyVRFOn P d D).SelectiveGame true xStar A =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).bind fun r =>
            let g₀' := (r : ZMod (P.G₀.order d)) • P.G₀.generator d
            let g₁' := (r : ZMod (P.G₀.order d)) • P.G₁.generator d
            let pk' : DYPublicKey P d := ⟨g₀', g₁', (α - xStar.1) • g₁'⟩
            let sk' : DYSecretKey P d := ⟨g₀', g₁', α - xStar.1⟩
            (PMF.uniformOfFintype (P.GT.Carrier d)).bind fun yStar =>
              ProbComp.eval (VRF.runWithout xStar
                (fun x => pure ((dyVRFOn P d D).eval sk' x.1))
                (A pk' yStar)) := by
    simp only [VRF.SelectiveGame, VRF.selectiveExperiment, dyVRFOn, dyVRF, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
    rw [PMF.bind_comm]
    exact (PMF.uniformOfFintype_bind_equiv (Equiv.subRight xStar.1) _).symm
  have hq :
      ProbComp.eval (qDBDHIRandomExperiment P d Q (dySelectiveToQDBDHI P d D xStar A)) =
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
            ProbComp.eval (dySelectiveToQDBDHI P d D xStar A
              (KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α)
              (δ • P.GT.generator d)) := by
    simp only [qDBDHIRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
  rw [hrand, hq]
  let bad : Finset (ZMod (P.G₀.order d)) := D.image (fun x => xStar.1 - x)
  have hle := advantage_bind_uniformOfFintype_of_not_mem_le bad _ _
    fun α hα => eval_dySelectiveRand_eq_qDBDHIRand_at P d D xStar hD A hα
  refine hle.trans ?_
  rw [ZMod.card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) (Nat.cast_nonneg _)

/-- **Dodis–Yampolskiy '05 Theorem 2 (Selective Pseudorandomness from Asymmetric `Q`-DBDHI)**:
for any finite domain `D : Finset (ZMod q)` with `|D| ≤ Q + 1`, any target `x* ∈ D`, and any
selective distinguisher `A`,
`dySelectiveAdvantage P d D x* A ≤ qDBDHIAdvantage P d Q (dySelectiveToQDBDHI ...) + 2 * |D| / q`.
-/
theorem dyVRF_selective_pr_of_qDBDHI (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (xStar : D) (hD : D.card ≤ Q + 1)
    (A : VRF.SelectiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    dySelectiveAdvantage P d D xStar A ≤
      qDBDHIAdvantage P d Q (dySelectiveToQDBDHI P d D xStar A) +
        2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
  let _ := fintypeGT P d
  have h1 := advantage_dySelectiveReal_qDBDHIReal_le P d D xStar hD A
  have h2 := advantage_dySelectiveRand_qDBDHIRand_le P d D xStar hD A
  unfold dySelectiveAdvantage VRF.selectiveAdvantage qDBDHIAdvantage Experiment.advantage
  set gReal := (dyVRFOn P d D).SelectiveGame false xStar A
  set gRand := (dyVRFOn P d D).SelectiveGame true xStar A
  set qReal := ProbComp.eval (qDBDHIRealExperiment P d Q (dySelectiveToQDBDHI P d D xStar A))
  set qRand := ProbComp.eval (qDBDHIRandomExperiment P d Q (dySelectiveToQDBDHI P d D xStar A))
  have h2' : Game.advantage qRand gRand ≤ (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
    rw [Game.advantage_comm]; exact h2
  calc
    Game.advantage gReal gRand
      ≤ Game.advantage gReal qReal + Game.advantage qReal gRand :=
          Game.advantage_triangle gReal qReal gRand
    _ ≤ Game.advantage gReal qReal + (Game.advantage qReal qRand + Game.advantage qRand gRand) :=
          add_le_add le_rfl (Game.advantage_triangle qReal qRand gRand)
    _ ≤ (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) +
          (Game.advantage qReal qRand + (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0)) :=
          add_le_add h1 (add_le_add le_rfl h2')
    _ = Game.advantage qReal qRand + 2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by ring

/-- **Dodis–Yampolskiy '05 Adaptive Pseudorandomness on Polynomial-Size Domains**:
for any nonempty finite domain `D : Finset (ZMod q)` with `|D| ≤ Q + 1` and any adaptive
distinguisher `A`, guessing `x* ←$ D` uniformly yields
`dyAdaptiveAdvantage P d D A ≤ |D| * (qDBDHIAdvantage P d Q (dyAdaptiveToQDBDHI ...) + 2*|D|/q)`.
-/
theorem dyVRF_adaptive_pr_of_polyDomain (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Q : ℕ} (D : Finset (ZMod (P.G₀.order d))) (hDne : D.Nonempty) (hD : D.card ≤ Q + 1)
    (A : VRF.AdaptiveAdversary (DYPublicKey P d) D (P.GT.Carrier d) (P.G₀.Carrier d)) :
    dyAdaptiveAdvantage P d D A ≤
      (D.card : ℝ≥0) *
        (qDBDHIAdvantage P d Q (dyAdaptiveToQDBDHI P d D hDne A) +
          2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0)) := by
  let _ := fintypeGT P d
  let _ : Nonempty D := Finset.nonempty_coe_sort.mpr hDne
  have hreal_comm :
      ProbComp.eval (qDBDHIRealExperiment P d Q (dyAdaptiveToQDBDHI P d D hDne A)) =
        (PMF.uniformOfFintype D).bind fun xStar =>
          ProbComp.eval (qDBDHIRealExperiment P d Q
            (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A))) := by
    simp only [qDBDHIRealExperiment, dyAdaptiveToQDBDHI, ProbComp.eval_bind, ProbComp.eval_uniform]
    exact PMF.bind_comm _ _ _
  have hrand_comm :
      ProbComp.eval (qDBDHIRandomExperiment P d Q (dyAdaptiveToQDBDHI P d D hDne A)) =
        (PMF.uniformOfFintype D).bind fun xStar =>
          ProbComp.eval (qDBDHIRandomExperiment P d Q
            (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A))) := by
    simp only [qDBDHIRandomExperiment, dyAdaptiveToQDBDHI, ProbComp.eval_bind,
      ProbComp.eval_uniform]
    calc
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun δ =>
          (PMF.uniformOfFintype D).bind fun xStar =>
            ProbComp.eval (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A)
              (KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α)
              (δ • P.GT.generator d))))
        = (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind (fun α =>
            (PMF.uniformOfFintype D).bind fun xStar =>
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
                ProbComp.eval (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A)
                  (KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α)
                  (δ • P.GT.generator d))) := by
            congr 1; funext α; exact PMF.bind_comm _ _ _
      _ = (PMF.uniformOfFintype D).bind fun xStar =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
              (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
                ProbComp.eval (dySelectiveToQDBDHI P d D xStar (VRF.adaptiveToSelective xStar A)
                  (KZG.honestSRS (P.G₀.generator d) (P.G₁.generator d) Q α)
                  (δ • P.GT.generator d)) := PMF.bind_comm _ _ _
  set avgReal := (PMF.uniformOfFintype D).bind fun xStar =>
    (dyVRFOn P d D).SelectiveGame false xStar (VRF.adaptiveToSelective xStar A)
  set avgRand := (PMF.uniformOfFintype D).bind fun xStar =>
    (dyVRFOn P d D).SelectiveGame true xStar (VRF.adaptiveToSelective xStar A)
  set qReal := ProbComp.eval (qDBDHIRealExperiment P d Q (dyAdaptiveToQDBDHI P d D hDne A))
  set qRand := ProbComp.eval (qDBDHIRandomExperiment P d Q (dyAdaptiveToQDBDHI P d D hDne A))
  have hhop1 : Game.advantage avgReal qReal ≤ (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
    rw [hreal_comm]
    exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype D) _ _ fun xStar =>
      advantage_dySelectiveReal_qDBDHIReal_le P d D xStar hD (VRF.adaptiveToSelective xStar A)
  have hhop2 : Game.advantage qRand avgRand ≤ (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by
    rw [Game.advantage_comm, hrand_comm]
    exact Game.advantage_bind_le_nnreal (PMF.uniformOfFintype D) _ _ fun xStar =>
      advantage_dySelectiveRand_qDBDHIRand_le P d D xStar hD (VRF.adaptiveToSelective xStar A)
  unfold dyAdaptiveAdvantage
  rw [VRF.adaptiveAdvantage_eq_card_mul_avg_selective, Fintype.card_coe]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  unfold qDBDHIAdvantage Experiment.advantage
  calc
    Game.advantage avgReal avgRand
      ≤ Game.advantage avgReal qReal + Game.advantage qReal avgRand :=
          Game.advantage_triangle avgReal qReal avgRand
    _ ≤ Game.advantage avgReal qReal +
          (Game.advantage qReal qRand + Game.advantage qRand avgRand) :=
          add_le_add le_rfl (Game.advantage_triangle qReal qRand avgRand)
    _ ≤ (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) +
          (Game.advantage qReal qRand + (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0)) :=
          add_le_add hhop1 (add_le_add le_rfl hhop2)
    _ = Game.advantage qReal qRand + 2 * (D.card : ℝ≥0) / (P.G₀.order d : ℝ≥0) := by ring

end DYSecurity

/-! ## Concrete `ZMod 11` Non-Vacuity Witnesses -/

section ConcreteWitnesses

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def dyEncUnit : Unit ↪ List Bool :=
  ⟨fun _ => [], fun _ _ _ => rfl⟩

private theorem dyComputableInPolyTime_bits_of_nat {α : Type} {inp : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f inp encNat) :
    ComputableInPolyTime (fun a => (f a).bits) inp encBits :=
  hf

private def dyZMod11GroupFamily : PrimeOrderGroupFamily where
  Desc := Unit
  encDesc := dyEncUnit
  order _ := 11
  prime_order _ := by decide
  Carrier _ := ZMod 11
  generator _ := 1
  card_carrier _ := by simp
  generator_ne_zero _ := by decide
  encode _ x := x.val.bits
  encode_injective _ x y h := ZMod.val_injective 11 (encNat.injective h)
  add p := ((ofBits p.2.1 + ofBits p.2.2) % 11).bits
  add_encode _ x y := by simp only [ofBits_bits, ZMod.val_add]
  smul p := ((p.2.1 * ofBits p.2.2) % 11).bits
  smul_encode _ a x := by
    simp only [ofBits_bits, smul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  computableInPolyTime_order := .const 11
  computableInPolyTime_generator := .const (1 : ZMod 11).val.bits
  computableInPolyTime_add := by
    have hx : ComputableInPolyTime
        (fun p : Unit × List Bool × List Bool => ofBits p.2.1)
        (encDescBitsPair dyEncUnit) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    have hy : ComputableInPolyTime
        (fun p : Unit × List Bool × List Bool => ofBits p.2.2)
        (encDescBitsPair dyEncUnit) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    exact dyComputableInPolyTime_bits_of_nat (.binary_mod' (.binary_add' hx hy) (.const 11))
  computableInPolyTime_smul := by
    have ha : ComputableInPolyTime
        (fun p : Unit × ℕ × List Bool => p.2.1)
        (encPair dyEncUnit (encPair encNat encBits)) encNat := by fun_prop
    have hx : ComputableInPolyTime
        (fun p : Unit × ℕ × List Bool => ofBits p.2.2)
        (encPair dyEncUnit (encPair encNat encBits)) encNat :=
      ComputableInPolyTime.bitsToNat.comp (by fun_prop)
    exact dyComputableInPolyTime_bits_of_nat (.binary_mod' (.binary_mul' ha hx) (.const 11))

private noncomputable def dyZMod11PairingFamily : PairingGroupFamily :=
  PairingGroupFamily.ofSmulGenerator dyZMod11GroupFamily dyZMod11GroupFamily.self
    dyZMod11GroupFamily.self
    (fun _ (x y : ZMod 11) => x * y)
    (fun _ (α β : ZMod 11) => by
      change (α * 1) * (β * 1) = (α * β) * 1
      ring)
    (fun p => ((ofBits p.2.1 * ofBits p.2.2) % 11).bits)
    (fun _ (x y : ZMod 11) => by
      dsimp only [dyZMod11GroupFamily, PrimeOrderGroupFamily.self]
      rw [ofBits_bits, ofBits_bits, ZMod.val_mul])
    (by
      have hx : ComputableInPolyTime
          (fun p : Unit × List Bool × List Bool => ofBits p.2.1)
          (encDescBitsPair dyEncUnit) encNat :=
        ComputableInPolyTime.bitsToNat.comp (by fun_prop)
      have hy : ComputableInPolyTime
          (fun p : Unit × List Bool × List Bool => ofBits p.2.2)
          (encDescBitsPair dyEncUnit) encNat :=
        ComputableInPolyTime.bitsToNat.comp (by fun_prop)
      exact dyComputableInPolyTime_bits_of_nat (.binary_mod' (.binary_mul' hx hy) (.const 11)))

private theorem dyConcreteWitness_of_family (P : PairingGroupFamily) (d : P.G₀.Desc)
    (D : Finset (ZMod (P.G₀.order d))) (xStar s α : ZMod (P.G₀.order d))
    (hsx : s + xStar ≠ 0) (hα : α ≠ 0) :
    dyVerify P d (s • P.G₁.generator d) xStar (dyEval P d s xStar).1 (dyEval P d s xStar).2 =
        true ∧
      (∀ pk x y₁ y₂ π₁ π₂,
        dyVerify P d pk x y₁ π₁ = true → dyVerify P d pk x y₂ π₂ = true →
          y₁ = y₂ ∧ π₁ = π₂) ∧
      (dyVRF P d).CompleteOn (fun sk x => sk.secret + x ≠ 0) ∧
      (dyVRF P d).UniqueOn (fun pk => pk.gen₀ ≠ 0 ∧ pk.gen₁ ≠ 0) ∧
      (dyChallengeQuot D xStar).eval α * (dyPoly D xStar).eval α +
          (dyPoly D xStar).eval 0 * (dyChallengeQuot D xStar).eval α +
          (dyPoly D xStar).eval 0 ^ 2 * α⁻¹ =
        (dyPoly D xStar).eval α ^ 2 * α⁻¹ :=
  ⟨dyVRF_complete P d s xStar hsx,
    fun pk x y₁ y₂ π₁ π₂ h₁ h₂ => dyVRF_unique P d pk x y₁ y₂ π₁ π₂ h₁ h₂,
    dyVRF_completeOn P d,
    dyVRF_uniqueOn P d,
    dy_challenge_identity D xStar hα⟩

/-- Non-vacuity witness over `ZMod 11` (`D = {0, 1, 2, 3}`, `Q = 3`, `x* = 2`): certifies
`dyVRF_complete`, `dyVRF_unique`, `dyVRF_completeOn`, `dyVRF_uniqueOn`, and the exact degree-`Q`
algebraic challenge identity `p(α) * f(α) + f(0) * p(α) + f(0)^2 * α⁻¹ = f(α)^2 * α⁻¹`. -/
example :
    let D : Finset (ZMod 11) := {0, 1, 2, 3}
    let xStar : ZMod 11 := 2
    let s : ZMod 11 := 4
    let α : ZMod 11 := 5
    dyVerify dyZMod11PairingFamily ()
        ((4 : ZMod 11) : dyZMod11PairingFamily.G₁.Carrier ())
        xStar (dyEval dyZMod11PairingFamily () s xStar).1
        (dyEval dyZMod11PairingFamily () s xStar).2 = true ∧
      (∀ pk x y₁ y₂ π₁ π₂,
        dyVerify dyZMod11PairingFamily () pk x y₁ π₁ = true →
          dyVerify dyZMod11PairingFamily () pk x y₂ π₂ = true → y₁ = y₂ ∧ π₁ = π₂) ∧
      (dyChallengeQuot D xStar).eval α * (dyPoly D xStar).eval α +
          (dyPoly D xStar).eval 0 * (dyChallengeQuot D xStar).eval α +
          (dyPoly D xStar).eval 0 ^ 2 * α⁻¹ =
        (dyPoly D xStar).eval α ^ 2 * α⁻¹ := by
  have h := dyConcreteWitness_of_family dyZMod11PairingFamily ()
    ({0, 1, 2, 3} : Finset (ZMod 11)) (2 : ZMod 11) (4 : ZMod 11) (5 : ZMod 11)
    (show (4 : ZMod 11) + 2 ≠ 0 by decide) (show (5 : ZMod 11) ≠ 0 by decide)
  have h1 := h.1
  change dyVerify dyZMod11PairingFamily ()
    (((4 : ZMod 11) * 1 : ZMod 11) : dyZMod11PairingFamily.G₁.Carrier ())
    2 (dyEval dyZMod11PairingFamily () 4 2).1 (dyEval dyZMod11PairingFamily () 4 2).2 = true at h1
  rw [mul_one] at h1
  exact ⟨h1, h.2.1, h.2.2.2.2⟩

/-- Non-vacuity witness for the selective and adaptive `Q`-DBDHI reductions over `ZMod 11` with
`D = {0, 1, 2, 3}`, `Q = 3`, and `x* = 2`, using oracle-querying selective and adaptive
distinguishers. -/
example :
    let P := dyZMod11PairingFamily
    let D : Finset (ZMod (P.G₀.order ())) := {0, 1, 2, 3}
    let hx0 : (0 : ZMod (P.G₀.order ())) ∈ D := by decide
    let hx1 : (1 : ZMod (P.G₀.order ())) ∈ D := by decide
    let hxStar : (2 : ZMod (P.G₀.order ())) ∈ D := by decide
    let x0 : D := ⟨0, hx0⟩
    let x1 : D := ⟨1, hx1⟩
    let xStar : D := ⟨2, hxStar⟩
    let hDne : D.Nonempty := ⟨2, hxStar⟩
    let Asel : VRF.SelectiveAdversary (DYPublicKey P ()) D (P.GT.Carrier ()) (P.G₀.Carrier ()) :=
      fun pk _ => do
        let res ← ProbOracleComp.query x0
        pure ((dyVRFOn P () D).verify pk x0 res.1 res.2)
    let Aadapt : VRF.AdaptiveAdversary (DYPublicKey P ()) D (P.GT.Carrier ()) (P.G₀.Carrier ()) :=
      { State := P.GT.Carrier () × P.G₀.Carrier ()
        phase1 := fun _ => do
          let res ← ProbOracleComp.query x0
          pure (xStar, res)
        phase2 := fun _ _ => do
          let _ ← ProbOracleComp.query x1
          pure true }
    dySelectiveAdvantage P () D xStar Asel ≤
        qDBDHIAdvantage P () 3 (dySelectiveToQDBDHI P () D xStar Asel) +
          2 * (D.card : ℝ≥0) / (P.G₀.order () : ℝ≥0) ∧
      dyAdaptiveAdvantage P () D Aadapt ≤
        (D.card : ℝ≥0) *
          (qDBDHIAdvantage P () 3 (dyAdaptiveToQDBDHI P () D hDne Aadapt) +
            2 * (D.card : ℝ≥0) / (P.G₀.order () : ℝ≥0)) := by
  intro P D hx0 hx1 hxStar x0 x1 xStar hDne Asel Aadapt
  have hD : D.card ≤ 3 + 1 := by decide
  exact ⟨dyVRF_selective_pr_of_qDBDHI P () D xStar hD Asel,
    dyVRF_adaptive_pr_of_polyDomain P () D hDne hD Aadapt⟩

end ConcreteWitnesses

end PaperLib.InformationTheory.Cryptography.VerifiableRandomFunction
