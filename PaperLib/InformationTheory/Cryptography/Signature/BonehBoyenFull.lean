/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CslibFrontier.Crypto.Computational.Signature.Scheme
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import PaperLib.InformationTheory.Cryptography.Signature.BonehBoyen

import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Presample
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# Full Boneh–Boyen Short Signatures (Adaptive EUF-CMA & sEUF-CMA Without ROM)

This module formalizes the **Full Boneh–Boyen (`fBB`)** short signature scheme without random
oracles (Boneh–Boyen, EUROCRYPT 2004 §4; *Journal of Cryptology* 2008 §4), building on the Weak
Boneh–Boyen (`wBB`) core in `PaperLib.InformationTheory.Cryptography.Signature.BonehBoyen`.

## Main definitions

- `fbbSign`, `fbbVerify`: randomized full Boneh–Boyen signing `((x + m + y * r)⁻¹ • g₀, r)` and
  verification `e σ (u + m • g₁ + r • v) = e g₀ g₁`.
- `fbbType1Extract`: algebraic trapdoor recovery `(1 - (m_i - m*) * (r* - r_i)⁻¹, g₀)` from a
  Type-1 collision `m* + α * r* = m_i + α * r_i` (`m* ≠ m_i`).
- `fbbSufCmaGame`, `fbbEufCmaGame`: adaptive strong and existential chosen-message-attack forgery
  games over a finite field `F` with exact uniform generator re-basing `γ ←$ Fˣ`, secret key
  `(x, y) ←$ F × F`, and uniform per-query nonces `r ←$ F`.
- `fbbType1ToTSDH`, `fbbType2ToTSDH`: the two `t`-SDH reductions (embedding `α` in `y` for Type-1
  and in `x` for Type-2 + secret-hit `x + m_i = 0`), using only `srs` without knowing `α`.

## Main results

- `fbbVerify_iff_wbbVerify`, `fbbVerify_sign`, `fbbVerify_eq_fbbSign`, `fbbVerify_unique_of_nonce`:
  correctness, exact characterization, and per-nonce uniqueness.
- `fbb_extract_type1`, `fbb_extract_type2`: exact algebraic Type-1 and Type-2 `t`-SDH extraction.
- `fbbType1SimSig_honestSRS`, `fbbType2SimSig_honestSRS`: exact signing-oracle simulation
  identities on honest SRS instances.
- `succProbability_fbbSufCmaGame_le_tSDH`, `succProbability_fbbEufCmaGame_le_tSDH`: adaptive
  sEUF-CMA and EUF-CMA reduction to `t`-SDH for every (even unbounded) `q_s`-query adaptive forger
  (`q_s ≤ t`), achieving the exact bound
  `succProb(fbbEufCmaGame) ≤ succProb(tSDH_type1) + succProb(tSDH_type2) + (2 * q_s + 1) / |F|`.
  Queries hitting `x + m_i = 0` are routed to `fbbType2ToTSDH` (where `x = α` yields an immediate
  `t`-SDH solution `(1 + m_i, g₀)` with probability `1`), so the bound holds even against
  computationally unbounded adversaries.

## References

- D. Boneh and X. Boyen, *Short Signatures Without Random Oracles*, EUROCRYPT 2004, LNCS 3027,
  pp. 56–73, doi:10.1007/978-3-540-24676-3_4; *Journal of Cryptology* 21(2), 149–177 (2008),
  doi:10.1007/s00145-007-9005-7.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.Signature.BonehBoyen

open Polynomial Finset Cslib Cslib.Crypto Cslib.Probability
open PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG
open scoped BigOperators ENNReal NNReal

/-! ## Algebraic Full Boneh–Boyen (`fBB`, BB04 §4 / BB08 §4) -/

section AlgebraicFBB

variable {F G₀ G₁ GT : Type*} [Field F]
variable [AddCommGroup G₀] [Module F G₀]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup GT] [Module F GT]

/-- Full Boneh–Boyen signing (BB04 §4 / BB08 §4): `((x + m + y * r)⁻¹ • g₀, r)`.
Totalized to `(0, r)` at the singular point `x + m + y * r = 0`; correctness (`fbbVerify_sign`)
requires `x + m + y * r ≠ 0`. -/
@[expose] def fbbSign (g₀ : G₀) (x y m r : F) : G₀ × F :=
  ((x + m + y * r)⁻¹ • g₀, r)

/-- Full Boneh–Boyen verification equation (BB04 §4 / BB08 §4):
`e sig.1 (u + m • g₁ + sig.2 • v) = e g₀ g₁`. -/
@[expose] def fbbVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (u v : G₁) (m : F)
    (sig : G₀ × F) : Prop :=
  e sig.1 (u + m • g₁ + sig.2 • v) = e g₀ g₁

/-- Under `v = y • g₁`, `fbbVerify` at `(m, (σ, r))` coincides with `wbbVerify` at
`(m + y * r, σ)`. -/
theorem fbbVerify_iff_wbbVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (u : G₁)
    (y m r : F) (σ : G₀) :
    fbbVerify e g₀ g₁ u (y • g₁) m (σ, r) ↔ wbbVerify e g₀ g₁ u (m + y * r) σ := by
  unfold fbbVerify wbbVerify; rw [smul_smul, mul_comm r y, add_assoc, ← add_smul]

/-- **Correctness of Full Boneh–Boyen** (`fBB`): whenever `x + m + y * r ≠ 0`, `fbbSign` passes
`fbbVerify` under `(u, v) = (x • g₁, y • g₁)`. -/
theorem fbbVerify_sign (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (x y m r : F)
    (h : x + m + y * r ≠ 0) :
    fbbVerify e g₀ g₁ (x • g₁) (y • g₁) m (fbbSign g₀ x y m r) := by
  unfold fbbSign; rw [fbbVerify_iff_wbbVerify]
  simpa [wbbSign, add_assoc] using wbbVerify_sign e g₀ g₁ x (m + y * r) (by rwa [← add_assoc])

/-- Exact characterization of accepting `fBB` signatures under left non-degeneracy: any accepting
`(σ, r)` forces `x + m + y * r ≠ 0` and `σ = (x + m + y * r)⁻¹ • g₀`. -/
theorem fbbVerify_eq_fbbSign {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₀ : G₀} {g₁ : G₁}
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {x y m r : F} {σ : G₀} (hv : fbbVerify e g₀ g₁ (x • g₁) (y • g₁) m (σ, r)) :
    x + m + y * r ≠ 0 ∧ σ = (x + m + y * r)⁻¹ • g₀ := by
  rw [fbbVerify_iff_wbbVerify] at hv
  obtain ⟨hne, hσ⟩ := wbbVerify_eq_wbbSign he hinj hv
  exact ⟨by rwa [add_assoc], by simpa [wbbSign, add_assoc] using hσ⟩

/-- Per-nonce uniqueness of Full Boneh–Boyen signatures: for a fixed nonce `r`, at most one group
element `σ` verifies for `m`. -/
theorem fbbVerify_unique_of_nonce {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₀ : G₀} {g₁ : G₁}
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {x y m r : F} {σ₁ σ₂ : G₀}
    (h₁ : fbbVerify e g₀ g₁ (x • g₁) (y • g₁) m (σ₁, r))
    (h₂ : fbbVerify e g₀ g₁ (x • g₁) (y • g₁) m (σ₂, r)) :
    σ₁ = σ₂ :=
  (fbbVerify_eq_fbbSign he hinj h₁).2.trans (fbbVerify_eq_fbbSign he hinj h₂).2.symm

/-- Type-1 `t`-SDH extractor for Full Boneh–Boyen: recovers `α = (m_i - m*) * (r* - r_i)⁻¹` from a
collision `m* + α * r* = m_i + α * r_i` (`m* ≠ m_i`) and outputs `(1 - α, g₀)`. -/
noncomputable def fbbType1Extract (mᵢ rᵢ mStar rStar : F) (g₀ : G₀) : F × G₀ :=
  (1 - (mᵢ - mStar) * (rStar - rᵢ)⁻¹, g₀)

/-- **Exact algebraic Type-1 extraction** (BB04 §4.2 / BB08 §4.2): any collision
`m* + α * r* = mᵢ + α * rᵢ` with `m* ≠ mᵢ` forces `r* ≠ rᵢ`, recovers `α` exactly, and produces
a valid `KZG.IsSDHSolution g₀ α`. -/
theorem fbb_extract_type1 {F G₀ : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    (g₀ : G₀) {α mᵢ rᵢ mStar rStar : F}
    (hne : mStar ≠ mᵢ) (hcoll : mStar + α * rStar = mᵢ + α * rᵢ) :
    rStar ≠ rᵢ ∧ (mᵢ - mStar) * (rStar - rᵢ)⁻¹ = α ∧
      IsSDHSolution g₀ α (fbbType1Extract mᵢ rᵢ mStar rStar g₀) := by
  have hmne : mᵢ - mStar ≠ 0 := sub_ne_zero.mpr hne.symm
  have hrel : α * (rStar - rᵢ) = mᵢ - mStar := by linear_combination hcoll
  have hrne : rStar - rᵢ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hrel; exact hmne hrel.symm
  have hα : (mᵢ - mStar) * (rStar - rᵢ)⁻¹ = α := by
    rw [← hrel, mul_assoc, mul_inv_cancel₀ hrne, mul_one]
  refine ⟨sub_ne_zero.mp hrne, hα, ?_⟩
  unfold fbbType1Extract
  rw [hα]
  have h1 : α + (1 - α) = 1 := by ring
  exact ⟨by rw [h1]; exact one_ne_zero, by rw [h1, inv_one, one_smul]⟩

/-- **Exact algebraic Type-2 extraction** (BB04 §4.2 / BB08 §4.2): any valid `fBB` forgery
`(m*, (σ*, r*))` with `m* + y * r* ∉ S` under `(g₀', g₁', α • g₁', y • g₁')` extracts an exact
`KZG.IsSDHSolution g₀ α` via `wbbExtractSDH`. -/
theorem fbb_extract_type2 {F G₀ : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    {G₁ GT : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup GT] [Module F GT]
    (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {t : ℕ} (α y : F) {S : Finset F} (hS : S.card ≤ t)
    (hnoRoot : ∀ w ∈ S, α + w ≠ 0) {μ : F} (hμ : μ ≠ 0)
    {mStar rStar : F} (hfresh : mStar + y * rStar ∉ S) {σStar : G₀}
    (hver : fbbVerify e (wbbSimG₀ (honestSRS g₀ g₁ t α) S μ)
      (wbbSimG₁ (honestSRS g₀ g₁ t α) S μ)
      (wbbSimVK (honestSRS g₀ g₁ t α) S μ)
      (y • wbbSimG₁ (honestSRS g₀ g₁ t α) S μ) mStar (σStar, rStar)) :
    IsSDHSolution g₀ α
      (wbbExtractSDH (honestSRS g₀ g₁ t α) S μ (mStar + y * rStar) σStar) := by
  rw [fbbVerify_iff_wbbVerify] at hver
  exact wbb_extract_tSDH e g₀ g₁ he hinj α hS hnoRoot hμ hfresh hver

/-- **Type-1 signing simulation identity**: embedding `α` in `y`, given `w ∈ S` (`w ≠ 0`,
`α + w ≠ 0`) and `x + m ≠ 0`, setting `r = (x + m) * w⁻¹` gives `r⁻¹ • wbbSimSig = fbbSign`. -/
theorem fbbType1SimSig_honestSRS [DecidableEq F] (g₀ : G₀) (g₁ : G₁) {t : ℕ} (α x : F)
    {S : Finset F} (hS : S.card ≤ t) (μ : F) {w m : F}
    (hw : w ∈ S) (hw0 : w ≠ 0) (hαw : α + w ≠ 0) :
    let srs := honestSRS g₀ g₁ t α
    let r := (x + m) * w⁻¹
    (r⁻¹ • wbbSimSig srs S μ w, r) = fbbSign (wbbSimG₀ srs S μ) x α m r := by
  dsimp only
  rw [wbbSimSig_honestSRS g₀ g₁ α hS μ hw hαw]
  unfold fbbSign wbbSign
  rw [smul_smul]
  congr 2
  have hden : x + m + α * ((x + m) * w⁻¹) = (α + w) * ((x + m) * w⁻¹) := by
    field_simp [hw0]; ring
  rw [hden, mul_inv_rev (α + w) ((x + m) * w⁻¹)]

/-- **Type-2 signing simulation identity**: embedding `α` in `x`, given `w ∈ S` (`α + w ≠ 0`) and
`y ≠ 0`, setting `r = (w - m) * y⁻¹` gives `wbbSimSig = fbbSign`. -/
theorem fbbType2SimSig_honestSRS [DecidableEq F] (g₀ : G₀) (g₁ : G₁) {t : ℕ} (α : F)
    {y : F} (hy : y ≠ 0) {S : Finset F} (hS : S.card ≤ t) (μ : F) {w m : F}
    (hw : w ∈ S) (hαw : α + w ≠ 0) :
    let srs := honestSRS g₀ g₁ t α
    let r := (w - m) * y⁻¹
    (wbbSimSig srs S μ w, r) = fbbSign (wbbSimG₀ srs S μ) α y m r := by
  dsimp only
  have hden : α + m + y * ((w - m) * y⁻¹) = α + w := by field_simp [hy]; ring
  rw [wbbSimSig_honestSRS g₀ g₁ α hS μ hw hαw]; unfold fbbSign wbbSign; congr 2; rw [hden]

end AlgebraicFBB

/-! ## Generic `ProbOracleComp` Helpers for Adaptive Reductions -/

section OracleHelpers

private noncomputable abbrev runPMF {Q R S α : Type}
    (O : Q → StateT S PMF R) (prog : ProbOracleComp (fun _ : Q => R) α) (s : S) :
    PMF (α × S) :=
  (OracleComp.interpret (OracleComp.sumHandler
    (fun m => StateT.lift (ProbComp.unifOracle m)) O) prog).run s

private theorem runPMF_pure {Q R S α : Type} (O : Q → StateT S PMF R) (a : α) (s : S) :
    runPMF O (pure a) s = PMF.pure (a, s) := rfl

private theorem runPMF_inl {Q R S α : Type} (O : Q → StateT S PMF R) (m : ℕ)
    (cont : Fin (m + 1) → ProbOracleComp (fun _ : Q => R) α) (s : S) :
    runPMF O (OracleComp.query (Sum.inl m) >>= cont) s =
      (ProbComp.unifOracle m).bind fun x => runPMF O (cont x) s := by
  unfold runPMF; rw [OracleComp.interpret_bind, OracleComp.interpret_query]
  change ((StateT.lift (ProbComp.unifOracle m)).run s).bind (fun p => runPMF O (cont p.1) p.2) = _
  simp [bind, pure]

private theorem runPMF_inr {Q R S α : Type} (O : Q → StateT S PMF R) (q : Q)
    (cont : R → ProbOracleComp (fun _ : Q => R) α) (s : S) :
    runPMF O (OracleComp.query (Sum.inr q) >>= cont) s =
      (O q s).bind fun p => runPMF O (cont p.1) p.2 := by
  unfold runPMF; rw [OracleComp.interpret_bind, OracleComp.interpret_query]; rfl

private theorem pmf_bind_const {α β : Type*} (μ : PMF α) (ν : PMF β) : μ.bind (fun _ => ν) = ν := by
  ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by simp [PMF.map, PMF.pure_bind]

private theorem pure_decide_le {P Q : Prop} {iP : Decidable P} {iQ : Decidable Q} (h : P → Q) :
    (PMF.pure (@decide P iP)) true ≤ (PMF.pure (@decide Q iQ)) true := by
  simp only [PMF.pure_apply]
  by_cases hp : P
  · have hq := h hp; simp [hp, hq]
  · simp [hp]

private theorem pure_decide_le_sum3 {P Q₁ Q₂ Q₃ : Prop}
    {iP : Decidable P} {i₁ : Decidable Q₁} {i₂ : Decidable Q₂} {i₃ : Decidable Q₃}
    (h : P → Q₁ ∨ Q₂ ∨ Q₃) :
    (PMF.pure (@decide P iP)) true ≤
      (PMF.pure (@decide Q₁ i₁)) true + (PMF.pure (@decide Q₂ i₂)) true +
        (PMF.pure (@decide Q₃ i₃)) true := by
  simp only [PMF.pure_apply]
  by_cases hp : P
  · simp only [hp, decide_true, ↓reduceIte]
    rcases h hp with h1 | h2 | h3
    · simp only [h1, decide_true, ↓reduceIte]; exact le_self_add.trans le_self_add
    · simp only [h2, decide_true, ↓reduceIte]; exact le_add_self.trans le_self_add
    · simp only [h3, decide_true, ↓reduceIte]; exact le_add_self
  · simp [hp]

private theorem runPMF_withSampleList_congr {Q R V S α : Type}
    (fb : V) (O₁ O₂ : V → Q → StateT S PMF R) (P : V → Prop)
    (h : ∀ v, P v → O₁ v = O₂ v) {p : ProbOracleComp (fun _ : Q => R) α} {k : ℕ}
    (hp : p.IsQueryBounded k) (s : S) (tp : List V)
    (htl : k ≤ tp.length) (hsub : ∀ v ∈ tp, P v) :
    runPMF (OracleComp.withSampleList fb O₁) p (s, tp) =
    runPMF (OracleComp.withSampleList fb O₂) p (s, tp) := by
  induction hp generalizing s tp with
  | pure _ _ => rfl
  | liftBind q cont _ _ ih =>
    cases q with
    | inl _ => rw [runPMF_inl, runPMF_inl]; congr 1; funext b; exact ih b s tp htl hsub
    | inr q' =>
      cases tp with
      | nil => simp at htl
      | cons v rest =>
        rw [runPMF_inr, runPMF_inr]
        simp only [OracleComp.withSampleList, List.headD_cons, List.tail_cons,
          h v (hsub v (List.mem_cons_self ..))]
        change (PMF.map _ _).bind _ = (PMF.map _ _).bind _
        rw [PMF.bind_map, PMF.bind_map]
        congr 1; funext ⟨r, s'⟩
        exact ih r s' rest (by simp at htl; omega) fun w hw => hsub w (List.mem_cons_of_mem v hw)

private theorem bind_apply_true_le_const {α : Type*} (μ : PMF α) (f : α → Game) {c : ℝ≥0∞}
    (h : ∀ a, f a true ≤ c) : (μ.bind f) true ≤ c := by
  calc (μ.bind f) true = ∑' a, μ a * f a true := PMF.bind_apply μ f true
    _ ≤ ∑' a, μ a * c := tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ = (∑' a, μ a) * c := ENNReal.tsum_mul_right
    _ = c := by rw [μ.tsum_coe, one_mul]

private theorem bind_apply_true_le_add {α : Type*} (μ : PMF α) (f g : α → Game) {c : ℝ≥0∞}
    (h : ∀ a, f a true ≤ g a true + c) : (μ.bind f) true ≤ (μ.bind g) true + c := by
  calc (μ.bind f) true = ∑' a, μ a * f a true := PMF.bind_apply μ f true
    _ ≤ ∑' a, μ a * (g a true + c) := tsum_le_tsum fun a => mul_le_mul' le_rfl (h a)
    _ = (∑' a, μ a * g a true) + (∑' a, μ a * c) := by simp only [mul_add]; exact tsum_add
    _ = (μ.bind g) true + c := by
        rw [← PMF.bind_apply, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem bind_pull_third {α β γ δ : Type*} (μ₁ : PMF α) (μ₂ : PMF β) (μ₃ : PMF γ)
    (f : α → β → γ → PMF δ) :
    (μ₁.bind fun a => μ₂.bind fun b => μ₃.bind fun c => f a b c) =
      (μ₃.bind fun c => μ₁.bind fun a => μ₂.bind fun b => f a b c) := by
  have h : ∀ a, (μ₂.bind fun b => μ₃.bind fun c => f a b c) =
      (μ₃.bind fun c => μ₂.bind fun b => f a b c) := fun a => PMF.bind_comm μ₂ μ₃ (f a)
  simp_rw [h]
  exact PMF.bind_comm μ₁ μ₃ _

private theorem runPMF_badFlag_le {Q R V S α : Type}
    (source : PMF V) (step : V → Q → S → R × S) (isBad : V → Bool) {δ : ℝ≥0∞}
    (hδ : (source.bind fun v => PMF.pure (isBad v)) true ≤ δ)
    {prog : ProbOracleComp (fun _ : Q => R) α} {k : ℕ}
    (hq : prog.IsQueryBounded k) (s : S) :
    let O : Q → StateT (S × Bool) PMF R := fun q st =>
      source.bind fun v =>
        let p := step v q st.1
        PMF.pure (p.1, (p.2, st.2 || isBad v))
    (runPMF O prog (s, false)).bind (fun x => PMF.pure x.2.2) true ≤ (k : ℝ≥0∞) * δ := by
  intro O
  induction hq generalizing s with
  | pure a n => rw [runPMF_pure, PMF.pure_bind]; simp [PMF.pure_apply]
  | liftBind q cont n _ ih =>
    cases q with
    | inl m =>
      simp only [Sum.elim_inl, add_zero]; rw [runPMF_inl, PMF.bind_bind]
      exact bind_apply_true_le_const _ _ fun x => ih x s
    | inr q =>
      simp only [Sum.elim_inr, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      rw [runPMF_inr, PMF.bind_bind]; dsimp only [O]; rw [PMF.bind_bind]
      simp_rw [PMF.pure_bind, Bool.false_or]
      calc (source.bind fun v =>
              (runPMF O (cont (step v q s).1) ((step v q s).2, isBad v)).bind
                fun x => PMF.pure x.2.2) true
          ≤ (source.bind fun v => PMF.pure (isBad v)) true + (n : ℝ≥0∞) * δ :=
            bind_apply_true_le_add source _ _ fun v => by
              cases hb : isBad v
              · simpa [PMF.pure_apply] using ih (step v q s).1 (step v q s).2
              · simp only [PMF.pure_apply, ↓reduceIte]
                exact (PMF.coe_le_one _ true).trans le_self_add
        _ ≤ δ + (n : ℝ≥0∞) * δ := add_le_add hδ le_rfl
        _ = (n : ℝ≥0∞) * δ + δ := add_comm _ _

private theorem runPMF_filter_units_le {F Q R α : Type} [Field F] [Fintype F] [DecidableEq F]
    (ans : Q → F → R) (keep : R → Bool) (hkeep0 : ∀ q, keep (ans q 0) = false)
    (pred : α → List (Q × R) → Bool)
    {prog : ProbOracleComp (fun _ : Q => R) α} {k : ℕ}
    (hq : prog.IsQueryBounded k) (log : List (Q × R))
    (hlog : ∀ p ∈ log, keep p.2 = true) :
    let O₁ : Q → StateT (List (Q × R)) PMF R := fun q l =>
      (PMF.uniformOfFintype F).bind fun r => PMF.pure (ans q r, l ++ [(q, ans q r)])
    let O₂ : Q → StateT (List (Q × R)) PMF R := fun q l =>
      (PMF.uniformOfFintype Fˣ).bind fun u => PMF.pure (ans q (u : F), l ++ [(q, ans q (u : F))])
    (runPMF O₁ prog log).bind
      (fun x => PMF.pure (x.2.all (fun p => keep p.2) && pred x.1 x.2)) true ≤
    (runPMF O₂ prog log).bind (fun x => PMF.pure (pred x.1 x.2)) true := by
  intro O₁ O₂
  have hinv_le : (Fintype.card F : ℝ≥0∞)⁻¹ ≤ (Fintype.card Fˣ : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_le_inv.mpr (by
      exact_mod_cast Fintype.card_le_of_injective (Units.val : Fˣ → F) Units.val_injective)
  have hzero : ∀ {p : ProbOracleComp (fun _ : Q => R) α} {m : ℕ},
      p.IsQueryBounded m → ∀ l, (∃ e ∈ l, keep e.2 = false) →
        (runPMF O₁ p l).bind
          (fun x => PMF.pure (x.2.all (fun e => keep e.2) && pred x.1 x.2)) true = 0 := by
    intro p m hp
    induction hp with
    | pure a _ =>
      intro l ⟨e, he, hke⟩; rw [runPMF_pure, PMF.pure_bind]
      have hall : l.all (fun e => keep e.2) = false := Bool.eq_false_iff.mpr fun h => by
        have := List.all_eq_true.mp h e he; simp [hke] at this
      simp [hall, PMF.pure_apply]
    | liftBind q cont _ _ ihp =>
      intro l hbad; cases q with
      | inl _ => rw [runPMF_inl, PMF.bind_bind]; simp [PMF.bind_apply, ihp _ l hbad]
      | inr q' =>
        rw [runPMF_inr, PMF.bind_bind]; dsimp only [O₁]; rw [PMF.bind_bind]
        simp_rw [PMF.pure_bind]; rw [PMF.bind_apply]
        obtain ⟨e, he, hke⟩ := hbad
        exact tsum_eq_zero_iff.mpr fun _ => by
          rw [ihp _ _ ⟨e, List.mem_append_left _ he, hke⟩, mul_zero]
  induction hq generalizing log with
  | pure a _ =>
    rw [runPMF_pure, runPMF_pure, PMF.pure_bind, PMF.pure_bind]; simp [List.all_eq_true.mpr hlog]
  | liftBind q cont _ hcont ih =>
    cases q with
    | inl _ =>
      rw [runPMF_inl, runPMF_inl, PMF.bind_bind, PMF.bind_bind]
      exact PMF.bind_apply_mono_on_support _ true fun x _ => ih x log hlog
    | inr q =>
      rw [runPMF_inr, runPMF_inr, PMF.bind_bind, PMF.bind_bind]; dsimp only [O₁, O₂]
      rw [PMF.bind_bind, PMF.bind_bind]; simp_rw [PMF.pure_bind]
      rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
      simp only [PMF.uniformOfFintype_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)),
        hzero (hcont (ans q 0)) _ ⟨(q, ans q 0), by simp, hkeep0 q⟩, mul_zero, zero_add]
      have hbij : ∑ r ∈ Finset.univ.erase (0 : F), (Fintype.card F : ℝ≥0∞)⁻¹ *
            ((runPMF O₁ (cont (ans q r)) (log ++ [(q, ans q r)])).bind
              fun x => PMF.pure (x.2.all (fun p => keep p.2) && pred x.1 x.2)) true =
          ∑ u : Fˣ, (Fintype.card F : ℝ≥0∞)⁻¹ *
            ((runPMF O₁ (cont (ans q (u : F))) (log ++ [(q, ans q (u : F))])).bind
              fun x => PMF.pure (x.2.all (fun p => keep p.2) && pred x.1 x.2)) true :=
        Finset.sum_nbij' (fun r => if h : r ≠ 0 then Units.mk0 r h else 1) (fun u => (u : F))
          (fun _ _ => Finset.mem_univ _)
          (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
          (fun r hr => by simp [(Finset.mem_erase.mp hr).1])
          (fun u _ => by ext; simp [u.ne_zero])
          (fun r hr => by simp [(Finset.mem_erase.mp hr).1])
      rw [hbij]
      refine Finset.sum_le_sum fun u _ => mul_le_mul' hinv_le ?_
      by_cases hku : keep (ans q (u : F)) = true
      · exact ih (ans q (u : F)) (log ++ [(q, ans q (u : F))]) fun p hp =>
          (List.mem_append.mp hp).elim (hlog p) fun hs => by
            rw [List.mem_singleton.mp hs]; exact hku
      · rw [hzero (hcont (ans q (u : F))) _
            ⟨(q, ans q (u : F)), by simp, Bool.eq_false_iff.mpr hku⟩]
        exact zero_le

private theorem runPMF_congr_good_query {Q R α : Type}
    (O₁ O₂ : Q → PMF R) (good : Q → Bool) (hagree : ∀ q, good q = true → O₁ q = O₂ q)
    (pred : α → List (Q × R) → Bool)
    {prog : ProbOracleComp (fun _ : Q => R) α} {k : ℕ}
    (hq : prog.IsQueryBounded k) (log : List (Q × R))
    (hlog : ∀ p ∈ log, good p.1 = true) :
    (runPMF (fun q l => (O₁ q).map fun r => (r, l ++ [(q, r)])) prog log).bind
      (fun x => PMF.pure (x.2.all (fun p => good p.1) && pred x.1 x.2)) =
    (runPMF (fun q l => (O₂ q).map fun r => (r, l ++ [(q, r)])) prog log).bind
      (fun x => PMF.pure (x.2.all (fun p => good p.1) && pred x.1 x.2)) := by
  have hfalse : ∀ (O : Q → PMF R) {p : ProbOracleComp (fun _ : Q => R) α} {m : ℕ},
      p.IsQueryBounded m → ∀ l, (∃ e ∈ l, good e.1 = false) →
        (runPMF (fun q l => (O q).map fun r => (r, l ++ [(q, r)])) p l).bind
          (fun x => PMF.pure (x.2.all (fun e => good e.1) && pred x.1 x.2)) = PMF.pure false := by
    intro O p m hp
    induction hp with
    | pure a _ =>
      intro l ⟨e, he, hge⟩; rw [runPMF_pure, PMF.pure_bind]
      have hall : l.all (fun e => good e.1) = false := Bool.eq_false_iff.mpr fun h => by
        have := List.all_eq_true.mp h e he; simp [hge] at this
      simp [hall]
    | liftBind q cont _ _ ihp =>
      intro l hbad; cases q with
      | inl _ => rw [runPMF_inl, PMF.bind_bind]; simp_rw [ihp _ l hbad]; exact pmf_bind_const _ _
      | inr q' =>
        rw [runPMF_inr, PMF.bind_bind, PMF.bind_map]; obtain ⟨e, he, hge⟩ := hbad
        have hstep : ∀ r, (runPMF (fun q l => (O q).map fun r => (r, l ++ [(q, r)]))
            (cont r) (l ++ [(q', r)])).bind
            (fun x => PMF.pure (x.2.all (fun e => good e.1) && pred x.1 x.2)) = PMF.pure false :=
          fun r => ihp r _ ⟨e, List.mem_append_left _ he, hge⟩
        simp only [Function.comp_def, hstep]; exact pmf_bind_const _ _
  induction hq generalizing log with
  | pure a _ => rfl
  | liftBind q cont _ hcont ih =>
    cases q with
    | inl _ =>
      rw [runPMF_inl, runPMF_inl, PMF.bind_bind, PMF.bind_bind]
      congr 1; funext x; exact ih x log hlog
    | inr q =>
      rw [runPMF_inr, runPMF_inr, PMF.bind_bind, PMF.bind_bind, PMF.bind_map, PMF.bind_map]
      simp only [Function.comp_def]
      by_cases hg : good q = true
      · rw [hagree q hg]; congr 1; funext r
        exact ih r (log ++ [(q, r)]) fun p hp =>
          (List.mem_append.mp hp).elim (hlog p) fun hs => by rw [List.mem_singleton.mp hs]; exact hg
      · have hgf : good q = false := Bool.eq_false_iff.mpr hg
        have hl : ∀ r, (runPMF (fun q l => (O₁ q).map fun r => (r, l ++ [(q, r)]))
            (cont r) (log ++ [(q, r)])).bind
            (fun x => PMF.pure (x.2.all (fun e => good e.1) && pred x.1 x.2)) = PMF.pure false :=
          fun r => hfalse O₁ (hcont r) _ ⟨(q, r), by simp, hgf⟩
        have hr : ∀ r, (runPMF (fun q l => (O₂ q).map fun r => (r, l ++ [(q, r)]))
            (cont r) (log ++ [(q, r)])).bind
            (fun x => PMF.pure (x.2.all (fun e => good e.1) && pred x.1 x.2)) = PMF.pure false :=
          fun r => hfalse O₂ (hcont r) _ ⟨(q, r), by simp, hgf⟩
        simp only [hl, hr, pmf_bind_const]

private theorem runPMF_withSampleList_eq_online_suffix {Q R V S α : Type}
    (source : PMF V) (fallback : V) (oracle : V → Q → StateT S PMF R)
    {prog : ProbOracleComp (fun _ : Q => R) α} {k : ℕ}
    (hq : prog.IsQueryBounded k) (s : S) (used : List V) :
    ((PMF.iid source k).map List.ofFn).bind (fun tape =>
      (runPMF (OracleComp.withSampleList fallback oracle) prog (s, tape)).map
        fun x => (x.1, x.2.1, used ++ tape)) =
    (runPMF (fun (q : Q) (st : S × List V) =>
      source.bind fun v =>
        (oracle v q st.1).map fun p => (p.1, (p.2, st.2 ++ [v]))) prog (s, used)).bind
      fun x =>
        ((PMF.iid source (used.length + k - x.2.2.length)).map List.ofFn).map
          fun rem => (x.1, x.2.1, x.2.2 ++ rem) := by
  induction hq generalizing s used with
  | pure a n =>
    simp only [runPMF_pure, PMF.pure_bind, pmf_map_pure]
    rw [Nat.add_sub_cancel_left]
    rfl
  | liftBind q cont n _ ih =>
    cases q with
    | inl _ =>
      have hl : ∀ tape, (runPMF (OracleComp.withSampleList fallback oracle)
            (OracleComp.query (Sum.inl _) >>= cont) (s, tape)).map
            (fun x => (x.1, x.2.1, used ++ tape)) =
          (ProbComp.unifOracle _).bind fun b =>
            (runPMF (OracleComp.withSampleList fallback oracle) (cont b) (s, tape)).map
              fun x => (x.1, x.2.1, used ++ tape) := fun tape => by
        rw [runPMF_inl, PMF.map_bind]
      simp_rw [hl]
      rw [PMF.bind_comm, runPMF_inl, PMF.bind_bind]
      congr 1; funext x; exact ih x s used
    | inr q =>
      have hiid : (PMF.iid source (n + 1)).map List.ofFn =
          source.bind fun v => ((PMF.iid source n).map List.ofFn).map (v :: ·) := by
        simp only [PMF.iid, bind, PMF.map_bind, PMF.map_comp]
        congr 1; funext v; congr 1; funext f
        simp [List.ofFn_succ]
      simp only [Sum.elim_inr]
      rw [hiid, PMF.bind_bind, runPMF_inr, PMF.bind_bind, PMF.bind_bind]
      congr 1; funext v
      conv_lhs => rw [PMF.bind_map]
      conv_rhs => rw [PMF.bind_map]
      simp only [Function.comp_def]
      have hstep : ∀ rest,
          (runPMF (OracleComp.withSampleList fallback oracle)
            (OracleComp.query (Sum.inr q) >>= cont) (s, v :: rest)).map
            (fun x => (x.1, x.2.1, used ++ (v :: rest))) =
          (oracle v q s).bind fun p =>
            (runPMF (OracleComp.withSampleList fallback oracle) (cont p.1) (p.2, rest)).map
              fun x => (x.1, x.2.1, (used ++ [v]) ++ rest) := fun rest => by
        rw [runPMF_inr]
        simp only [OracleComp.withSampleList, List.headD_cons, List.tail_cons, List.append_assoc,
          List.singleton_append]
        change ((PMF.map _ (oracle v q s)).bind _).map _ = _
        rw [PMF.bind_map, PMF.map_bind]; rfl
      simp_rw [hstep]
      rw [PMF.bind_comm]
      congr 1; funext ⟨r, s'⟩
      have hlen : (used ++ [v]).length + n = used.length + (n + 1) := by simp; omega
      rw [← hlen]; exact ih r s' (used ++ [v])

private theorem mem_ofFn_iid_uniform_le {F : Type*} [Fintype F] [Nonempty F] [DecidableEq F]
    (wStar : F) (m : ℕ) :
    ((PMF.iid (PMF.uniformOfFintype F) m).bind fun f =>
      PMF.pure (decide (wStar ∈ List.ofFn f))) true ≤
      (m : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  induction m with
  | zero => simp [PMF.iid, PMF.pure_apply]
  | succ m ih =>
    simp only [PMF.iid, bind, PMF.bind_bind, PMF.bind_map, Nat.cast_add, Nat.cast_one,
      ENNReal.add_div]
    have h1 : ((PMF.uniformOfFintype F).bind fun v => PMF.pure (decide (wStar = v))) true =
        1 / (Fintype.card F : ℝ≥0∞) := by
      rw [PMF.bind_apply, tsum_eq_single wStar (fun v hv => by simp [Ne.symm hv, PMF.pure_apply])]
      simp [PMF.uniformOfFintype_apply, PMF.pure_apply, one_div]
    calc ((PMF.uniformOfFintype F).bind fun v =>
            (PMF.iid (PMF.uniformOfFintype F) m).bind fun f =>
              PMF.pure (decide (wStar ∈ List.ofFn (Fin.cons v f)))) true
        ≤ ((PMF.uniformOfFintype F).bind fun v => PMF.pure (decide (wStar = v))) true +
            (m : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
          refine bind_apply_true_le_add _ _ _ fun v => ?_
          by_cases hv : wStar = v
          · simp only [hv, decide_true, PMF.pure_apply, ↓reduceIte]
            exact (PMF.coe_le_one _ true).trans le_self_add
          · simpa [hv, PMF.pure_apply, List.ofFn_succ] using ih
      _ = (m : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) + 1 / (Fintype.card F : ℝ≥0∞) := by
          rw [h1, add_comm]

end OracleHelpers

/-! ## Adaptive EUF-CMA and sEUF-CMA Security Games and Reductions -/

section AdaptiveFBBReduction

variable {F G₀ G₁ GT : Type} [Field F] [Fintype F] [DecidableEq F]
variable [AddCommGroup G₀] [Module F G₀]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup GT] [Module F GT]

/-- Adaptive chosen-message-attack forger against Full Boneh–Boyen: receives `(g₀', g₁', u, v)`
and interacts adaptively with a signing oracle `F → G₀ × F` before outputting `(m*, (σ*, r*))`. -/
abbrev FBBForger (F G₀ G₁ : Type) : Type :=
  (G₀ × G₁ × G₁ × G₁) → ProbOracleComp (fun _ : F => G₀ × F) (F × (G₀ × F))

private noncomputable abbrev fbbRealRun (g₀ : G₀) (g₁ : G₁) (A : FBBForger F G₀ G₁)
    (γ : Fˣ) (x y : F) :=
  let g₀' := (γ : F) • g₀
  let g₁' := (γ : F) • g₁
  runPMF (fun m l =>
    (PMF.uniformOfFintype F).map fun r =>
      let sig := fbbSign g₀' x y m r
      (sig, l ++ [(m, sig)])) (A (g₀', g₁', x • g₁', y • g₁')) []

/-- Adaptive **strong** existential unforgeability game (`sEUF-CMA`) for Full Boneh–Boyen
(BB04 §4.4 / BB08 §4): draws uniform `γ ←$ Fˣ` and `(x, y) ←$ F × F`, sets `g₀' = γ • g₀`,
`g₁' = γ • g₁`, `u = x • g₁'`, `v = y • g₁'`, answers each adaptive query `m` with
`fbbSign g₀' x y m r` for fresh uniform `r ←$ F`, and accepts a valid pair `(m*, (σ*, r*))` not
present in the signing log. -/
noncomputable def fbbSufCmaGame (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (A : FBBForger F G₀ G₁) : Game := do
  let γ ← PMF.uniformOfFintype Fˣ
  let x ← PMF.uniformOfFintype F
  let y ← PMF.uniformOfFintype F
  let ((mStar, sigStar), log) ← fbbRealRun g₀ g₁ A γ x y
  letI := Classical.propDecidable
  return decide (fbbVerify e ((γ : F) • g₀) ((γ : F) • g₁) (x • ((γ : F) • g₁))
    (y • ((γ : F) • g₁)) mStar sigStar ∧ (mStar, sigStar) ∉ log)

/-- Adaptive **existential** unforgeability game (`EUF-CMA`) for Full Boneh–Boyen
(BB04 §4 / BB08 §4): as `fbbSufCmaGame`, requiring message freshness `m* ∉ log.map Prod.fst`. -/
noncomputable def fbbEufCmaGame (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (A : FBBForger F G₀ G₁) : Game := do
  let γ ← PMF.uniformOfFintype Fˣ
  let x ← PMF.uniformOfFintype F
  let y ← PMF.uniformOfFintype F
  let ((mStar, sigStar), log) ← fbbRealRun g₀ g₁ A γ x y
  letI := Classical.propDecidable
  return decide (fbbVerify e ((γ : F) • g₀) ((γ : F) • g₁) (x • ((γ : F) • g₁))
    (y • ((γ : F) • g₁)) mStar sigStar ∧ mStar ∉ log.map Prod.fst)

/-- **Type-1 `t`-SDH reduction** for Full Boneh–Boyen (BB04 §4.2): embeds `α` in `y`, draws known
uniform `x ←$ F`, unit `μ ←$ Fˣ`, and `qₛ` uniform units `ws`, answers queries with `x + m ≠ 0`
via `r = (x + m) * w⁻¹` and `σ = r⁻¹ • σ_w`, and recovers `α` directly from any Type-1 collision
`m* + α * r* = mᵢ + α * rᵢ` (`m* ≠ mᵢ`) using `srs.powersG₂ 0` and `srs.powersG₂ 1`. -/
noncomputable def fbbType1ToTSDH [DecidableEq G₁] (t qₛ : ℕ) (A : FBBForger F G₀ G₁)
    (srs : SRS G₀ G₁ t) : PMF (F × G₀) := do
  if srs.powersG₂ 1 = 0 then return (1, srs.powersG₁ 0)
  else
    let ws ← (PMF.iid (PMF.uniformOfFintype Fˣ) qₛ).map List.ofFn
    let wVals := ws.map (Units.val : Fˣ → F)
    match wVals.find? fun w => decide (srs.powersG₂ 1 + w • srs.powersG₂ 0 = 0) with
    | some w => return (1 + w, srs.powersG₁ 0)
    | none =>
      let x ← PMF.uniformOfFintype F
      let μ ← PMF.uniformOfFintype Fˣ
      let S := wVals.toFinset
      let g₀' := wbbSimG₀ srs S (μ : F)
      let g₁' := wbbSimG₁ srs S (μ : F)
      let ((mStar, (_, rStar)), log, _) ← runPMF
        (OracleComp.withSampleList (1 : Fˣ) fun w m l =>
          let sig : G₀ × F :=
            if x + m = 0 then (0, 0)
            else let r := (x + m) * (w : F)⁻¹; (r⁻¹ • wbbSimSig srs S (μ : F) (w : F), r)
          PMF.pure (sig, l ++ [(m, sig)]))
        (A (g₀', g₁', x • g₁', wbbSimVK srs S (μ : F))) ([], ws)
      match log.find? fun p =>
          decide (rStar ≠ p.2.2 ∧
            ((p.1 - mStar) * (rStar - p.2.2)⁻¹) • srs.powersG₂ 0 = srs.powersG₂ 1) with
      | some p => return fbbType1Extract p.1 p.2.2 mStar rStar (srs.powersG₁ 0)
      | none => return (0, 0)

/-- **Type-2 `t`-SDH reduction** for Full Boneh–Boyen (BB04 §4.2): embeds `α` in `x`, draws known
uniform `y ←$ Fˣ`, unit `μ ←$ Fˣ`, and `qₛ` uniform scalars `ws`, answers query `mᵢ` via
`rᵢ = (wᵢ - mᵢ) * y⁻¹`, catches any root hit `α + wᵢ = 0` or secret-key query hit `α + mᵢ = 0`
with probability `1`, and otherwise extracts from `(m* + y * r*, σ*)` via `wbbExtractSDH`. -/
noncomputable def fbbType2ToTSDH [DecidableEq G₁] (t qₛ : ℕ) (A : FBBForger F G₀ G₁)
    (srs : SRS G₀ G₁ t) : PMF (F × G₀) := do
  let ws ← (PMF.iid (PMF.uniformOfFintype F) qₛ).map List.ofFn
  match ws.find? fun w => decide (srs.powersG₂ 1 + w • srs.powersG₂ 0 = 0) with
  | some w => return (1 + w, srs.powersG₁ 0)
  | none =>
    let y ← PMF.uniformOfFintype Fˣ
    let μ ← PMF.uniformOfFintype Fˣ
    let S := ws.toFinset
    let g₀' := wbbSimG₀ srs S (μ : F)
    let g₁' := wbbSimG₁ srs S (μ : F)
    let ((mStar, (σStar, rStar)), log, _) ← runPMF
      (OracleComp.withSampleList (0 : F) fun w m l =>
        let r := (w - m) * (y : F)⁻¹
        let sig := (wbbSimSig srs S (μ : F) w, r)
        PMF.pure (sig, l ++ [(m, sig)]))
      (A (g₀', g₁', wbbSimVK srs S (μ : F), (y : F) • g₁')) ([], ws)
    match log.find? fun p => decide (srs.powersG₂ 1 + p.1 • srs.powersG₂ 0 = 0) with
    | some p => return (1 + p.1, srs.powersG₁ 0)
    | none => return wbbExtractSDH srs S (μ : F) (mStar + (y : F) * rStar) σStar

/-- Strong EUF-CMA dominates existential EUF-CMA for Full Boneh–Boyen. -/
theorem succProbability_fbbEufCmaGame_le_fbbSufCmaGame
    (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (A : FBBForger F G₀ G₁) :
    Game.succProbability (fbbEufCmaGame e g₀ g₁ A) ≤
      Game.succProbability (fbbSufCmaGame e g₀ g₁ A) := by
  refine Game.succProbability_mono ?_; unfold fbbEufCmaGame fbbSufCmaGame
  refine PMF.bind_apply_mono_on_support _ true fun _ _ =>
    PMF.bind_apply_mono_on_support _ true fun _ _ =>
    PMF.bind_apply_mono_on_support _ true fun _ _ =>
    PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, sigStar⟩, log⟩ _ => ?_
  classical
  simp only [pure, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact (h₂ ⟨h₁.1, fun hm => h₁.2 (List.mem_map.mpr ⟨(mStar, sigStar), hm, rfl⟩)⟩).elim
  · exact zero_le
  · exact le_rfl

private abbrev isT2Win (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (γ : Fˣ) (x y : F)
    (out : F × (G₀ × F)) (log : List (F × (G₀ × F))) : Prop :=
  (∃ p ∈ log, x + p.1 = 0) ∨
    (fbbVerify e ((γ : F) • g₀) ((γ : F) • g₁) (x • ((γ : F) • g₁)) (y • ((γ : F) • g₁))
      out.1 out.2 ∧ ∀ p ∈ log, out.1 + y * out.2.2 ≠ p.1 + y * p.2.2)

private abbrev isT2TapeWin (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (γ : Fˣ) (x y : F)
    (ws : List F) (out : F × (G₀ × F)) (log : List (F × (G₀ × F))) : Prop :=
  (∃ p ∈ log, x + p.1 = 0) ∨
    (fbbVerify e ((γ : F) • g₀) ((γ : F) • g₁) (x • ((γ : F) • g₁)) (y • ((γ : F) • g₁))
      out.1 out.2 ∧ out.1 + y * out.2.2 ∉ ws)

private abbrev isT1Win (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (γ : Fˣ) (x y : F)
    (out : F × (G₀ × F)) (log : List (F × (G₀ × F))) : Prop :=
  (∀ p ∈ log, x + p.1 ≠ 0) ∧
    fbbVerify e ((γ : F) • g₀) ((γ : F) • g₁) (x • ((γ : F) • g₁)) (y • ((γ : F) • g₁))
      out.1 out.2 ∧ out ∉ log ∧ ∃ p ∈ log, out.1 + y * out.2.2 = p.1 + y * p.2.2

omit [Fintype F] [DecidableEq F] [AddCommGroup GT] [Module F GT] in
private theorem le_pure_decide_sdh_root {g₀ : G₀} {g₁ : G₁}
    (hg₁ : g₁ ≠ 0) {t : ℕ} {α w : F} (p : Game)
    (h : (honestSRS g₀ g₁ t α).powersG₂ 1 + w • (honestSRS g₀ g₁ t α).powersG₂ 0 = 0) :
    p true ≤ (letI := Classical.propDecidable
      PMF.pure (decide (IsSDHSolution g₀ α (1 + w, (honestSRS g₀ g₁ t α).powersG₁ 0)))) true := by
  have hsol : IsSDHSolution g₀ α (1 + w, (honestSRS g₀ g₁ t α).powersG₁ 0) := by
    simpa using wbb_extract_tSDH_of_root g₀ ((honestSRS_root_iff hg₁ α w).mp h)
  classical
  simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hsol, ↓reduceIte]
  exact PMF.coe_le_one p true

private theorem type2_bound [DecidableEq G₁] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {t qₛ : ℕ} (hq : qₛ ≤ t) {A : FBBForger F G₀ G₁}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    ((PMF.uniformOfFintype F).bind fun x =>
      (PMF.uniformOfFintype Fˣ).bind fun y =>
        (PMF.uniformOfFintype Fˣ).bind fun γ =>
          (fbbRealRun g₀ g₁ A γ x (y : F)).bind fun z =>
            letI := Classical.propDecidable
            PMF.pure (decide (isT2Win e g₀ g₁ γ x (y : F) z.1 z.2))) true ≤
      (algTSDHGame g₀ g₁ t (fbbType2ToTSDH t qₛ A)) true +
        (qₛ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  have hg₁ : g₁ ≠ 0 := fun h => he (by simp [h])
  have hlog_inv : ∀ (g₀' : G₀) (x : F) (y : Fˣ)
      {p : ProbOracleComp (fun _ : F => G₀ × F) (F × (G₀ × F))} {m : ℕ}, p.IsQueryBounded m →
      ∀ l u, (∀ w ∈ u, ∃ c ∈ l, c.1 + (y : F) * c.2.2 = w) →
        ∀ z ∈ (runPMF (fun (q : F) (st : List (F × (G₀ × F)) × List F) =>
          (PMF.uniformOfFintype F).bind fun w =>
            let sig := fbbSign g₀' x (y : F) q ((w - q) * (y : F)⁻¹)
            PMF.pure (sig, (st.1 ++ [(q, sig)], st.2 ++ [w]))) p (l, u)).support,
          ∀ w ∈ z.2.2, ∃ c ∈ z.2.1, c.1 + (y : F) * c.2.2 = w := by
    intro g₀' x y p m hp
    induction hp with
    | pure _ _ => intro l u hu z hz; rw [runPMF_pure, PMF.mem_support_pure_iff] at hz; exact hz ▸ hu
    | liftBind q cont _ _ ihp =>
      intro l u hu z hz
      cases q with
      | inl _ =>
        rw [runPMF_inl, PMF.mem_support_bind_iff] at hz
        obtain ⟨b, _, hb⟩ := hz; exact ihp b l u hu z hb
      | inr q' =>
        rw [runPMF_inr, PMF.bind_bind, PMF.mem_support_bind_iff] at hz
        obtain ⟨w, _, hw⟩ := hz; rw [PMF.pure_bind] at hw
        refine ihp _ _ _ (fun w' hw' => ?_) z hw
        rcases List.mem_append.mp hw' with hm | hs
        · obtain ⟨c, hc, heq⟩ := hu w' hm; exact ⟨c, List.mem_append_left _ hc, heq⟩
        · rw [List.mem_singleton.mp hs]
          exact ⟨(q', fbbSign g₀' x (y : F) q' ((w - q') * (y : F)⁻¹)), by simp,
            by unfold fbbSign; dsimp only; field_simp [y.ne_zero]; ring⟩
  unfold algTSDHGame fbbType2ToTSDH
  refine bind_apply_true_le_add (PMF.uniformOfFintype F) _ _ fun α => ?_
  set srs := honestSRS g₀ g₁ t α
  let tapeGame (y γ : Fˣ) (ws : List F) : Game :=
    (runPMF (OracleComp.withSampleList (0 : F) fun w m l =>
      let sig := fbbSign ((γ : F) • g₀) α (y : F) m ((w - m) * (y : F)⁻¹)
      PMF.pure (sig, l ++ [(m, sig)]))
      (A ((γ : F) • g₀, (γ : F) • g₁, α • ((γ : F) • g₁), (y : F) • ((γ : F) • g₁)))
      ([], ws)).bind fun z =>
        letI := Classical.propDecidable
        PMF.pure (decide (isT2TapeWin e g₀ g₁ γ α (y : F) ws z.1 z.2.1))
  have hsplit : ∀ (y γ : Fˣ),
      ((fbbRealRun g₀ g₁ A γ α (y : F)).bind fun z =>
        letI := Classical.propDecidable
        PMF.pure (decide (isT2Win e g₀ g₁ γ α (y : F) z.1 z.2))) true ≤
      (((PMF.iid (PMF.uniformOfFintype F) qₛ).map List.ofFn).bind (tapeGame y γ)) true +
        (qₛ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    intro y γ
    let g₀' := (γ : F) • g₀; let g₁' := (γ : F) • g₁
    let pk := (g₀', g₁', α • g₁', (y : F) • g₁')
    let μOn := runPMF (fun (q : F) (st : List (F × (G₀ × F)) × List F) =>
      (PMF.uniformOfFintype F).bind fun w =>
        let sig := fbbSign g₀' α (y : F) q ((w - q) * (y : F)⁻¹)
        PMF.pure (sig, (st.1 ++ [(q, sig)], st.2 ++ [w]))) (A pk) ([], [])
    have hreidx : ∀ m l,
        ((PMF.uniformOfFintype F).map fun r =>
          (fbbSign g₀' α (y : F) m r, l ++ [(m, fbbSign g₀' α (y : F) m r)])) =
        ((PMF.uniformOfFintype F).bind fun w =>
          let sig := fbbSign g₀' α (y : F) m ((w - m) * (y : F)⁻¹)
          PMF.pure (sig, l ++ [(m, sig)])) := by
      intro m l; rw [← PMF.bind_pure_comp]
      let bij : F ≃ F :=
        ⟨fun w => (w - m) * (y : F)⁻¹, fun r => m + (y : F) * r,
          fun w => by field_simp [y.ne_zero]; ring, fun r => by field_simp [y.ne_zero]; ring⟩
      exact (Cslib.Probability.PMF.uniformOfFintype_bind_equiv bij _).symm
    have hforget : ∀ {p : ProbOracleComp (fun _ : F => G₀ × F) (F × (G₀ × F))} {m : ℕ},
        p.IsQueryBounded m → ∀ l us,
        (runPMF (fun (q : F) (st : List (F × (G₀ × F)) × List F) =>
          (PMF.uniformOfFintype F).bind fun w =>
            let sig := fbbSign g₀' α (y : F) q ((w - q) * (y : F)⁻¹)
            PMF.pure (sig, (st.1 ++ [(q, sig)], st.2 ++ [w]))) p (l, us)).map
          (fun x => (x.1, x.2.1)) =
        runPMF (fun q l =>
          (PMF.uniformOfFintype F).map fun r =>
            (fbbSign g₀' α (y : F) q r, l ++ [(q, fbbSign g₀' α (y : F) q r)])) p l := by
      intro p m hp
      induction hp with
      | pure _ _ => intro _ _; simp
      | liftBind q cont _ _ ihp =>
        intro l us
        cases q with
        | inl _ => rw [runPMF_inl, runPMF_inl, PMF.map_bind]; congr 1; funext b; exact ihp b l us
        | inr q' =>
          rw [runPMF_inr, runPMF_inr, hreidx, PMF.map_bind, PMF.bind_bind, PMF.bind_bind]
          congr 1; funext w; simp only [PMF.pure_bind]; exact ihp _ _ _
    have hpres := runPMF_withSampleList_eq_online_suffix (PMF.uniformOfFintype F) (0 : F)
      (fun w m l =>
        let sig := fbbSign g₀' α (y : F) m ((w - m) * (y : F)⁻¹)
        PMF.pure (sig, l ++ [(m, sig)])) (hA pk) [] []
    simp only [List.nil_append, List.length_nil] at hpres
    have hL : (fbbRealRun g₀ g₁ A γ α (y : F)).bind
        (fun z => letI := Classical.propDecidable
          PMF.pure (decide (isT2Win e g₀ g₁ γ α (y : F) z.1 z.2))) =
        μOn.bind fun z => letI := Classical.propDecidable
          PMF.pure (decide (isT2Win e g₀ g₁ γ α (y : F) z.1 z.2.1)) := by
      have hfm : fbbRealRun g₀ g₁ A γ α (y : F) = μOn.map (fun x => (x.1, x.2.1)) :=
        (hforget (hA pk) [] []).symm
      rw [hfm, PMF.bind_map]; rfl
    have hR : ((PMF.iid (PMF.uniformOfFintype F) qₛ).map List.ofFn).bind (tapeGame y γ) =
        μOn.bind fun z =>
          (PMF.iid (PMF.uniformOfFintype F) (qₛ - z.2.2.length)).bind fun rem =>
            letI := Classical.propDecidable
            PMF.pure (decide (isT2TapeWin e g₀ g₁ γ α (y : F)
              (z.2.2 ++ List.ofFn rem) z.1 z.2.1)) := by
      have h := congrArg (fun ν => ν.bind fun z => letI := Classical.propDecidable
        PMF.pure (decide (isT2TapeWin e g₀ g₁ γ α (y : F) z.2.2 z.1 z.2.1))) hpres
      have hL' : (((PMF.iid (PMF.uniformOfFintype F) qₛ).map List.ofFn).bind fun tape =>
            (runPMF (OracleComp.withSampleList (0 : F) fun w m l =>
              let sig := fbbSign g₀' α (y : F) m ((w - m) * (y : F)⁻¹)
              PMF.pure (sig, l ++ [(m, sig)])) (A pk) ([], tape)).map
              fun x => (x.1, x.2.1, tape)).bind
            (fun z => letI := Classical.propDecidable
              PMF.pure (decide (isT2TapeWin e g₀ g₁ γ α (y : F) z.2.2 z.1 z.2.1))) =
          ((PMF.iid (PMF.uniformOfFintype F) qₛ).map List.ofFn).bind (tapeGame y γ) := by
        rw [PMF.bind_bind]; congr 1; funext ws; dsimp only [tapeGame]; rw [PMF.bind_map]; rfl
      have hstep_eq : (fun (q : F) (st : List (F × (G₀ × F)) × List F) =>
          (PMF.uniformOfFintype F).bind fun w =>
            (PMF.pure (fbbSign g₀' α (y : F) q ((w - q) * (y : F)⁻¹),
              st.1 ++ [(q, fbbSign g₀' α (y : F) q ((w - q) * (y : F)⁻¹))])).map
              fun p => (p.1, p.2, st.2 ++ [w])) =
          (fun (q : F) (st : List (F × (G₀ × F)) × List F) =>
            (PMF.uniformOfFintype F).bind fun w =>
              let sig := fbbSign g₀' α (y : F) q ((w - q) * (y : F)⁻¹)
              PMF.pure (sig, (st.1 ++ [(q, sig)], st.2 ++ [w]))) := by
        funext q st; congr 1; funext w; exact pmf_map_pure _ _
      rw [hL', hstep_eq, PMF.bind_bind] at h
      refine h.trans ?_
      congr 1; funext z; rw [PMF.bind_map, PMF.bind_map, zero_add]; rfl
    rw [hL, hR]
    calc (μOn.bind fun z => letI := Classical.propDecidable
            PMF.pure (decide (isT2Win e g₀ g₁ γ α (y : F) z.1 z.2.1))) true
        = ∑' z, μOn z * (letI := Classical.propDecidable
            PMF.pure (decide (isT2Win e g₀ g₁ γ α (y : F) z.1 z.2.1))) true :=
          PMF.bind_apply _ _ _
      _ ≤ ∑' z, μOn z *
            (((PMF.iid (PMF.uniformOfFintype F) (qₛ - z.2.2.length)).bind fun rem =>
              letI := Classical.propDecidable
              PMF.pure (decide (isT2TapeWin e g₀ g₁ γ α (y : F)
                (z.2.2 ++ List.ofFn rem) z.1 z.2.1))) true +
              (qₛ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) := by
          refine tsum_le_tsum fun z => ?_
          by_cases hz : μOn z = 0
          · simp [hz]
          · refine mul_le_mul' le_rfl ?_
            have hus := hlog_inv g₀' α y (hA pk) [] [] (by simp) z
              ((PMF.mem_support_iff μOn z).mpr hz)
            by_cases hwin : isT2Win e g₀ g₁ γ α (y : F) z.1 z.2.1
            · simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hwin, ↓reduceIte]
              rcases hwin with hbx | ⟨hv, hfr⟩
              · have h1 : ((PMF.iid (PMF.uniformOfFintype F) (qₛ - z.2.2.length)).bind fun rem =>
                    letI := Classical.propDecidable
                    PMF.pure (decide (isT2TapeWin e g₀ g₁ γ α (y : F)
                      (z.2.2 ++ List.ofFn rem) z.1 z.2.1))) true = 1 := by
                  simp [isT2TapeWin, hbx]
                rw [h1]; exact le_self_add
              · have hnu : z.1.1 + (y : F) * z.1.2.2 ∉ z.2.2 := fun hin => by
                  obtain ⟨c, hc, heq⟩ := hus _ hin; exact hfr c hc heq.symm
                have hcov : (1 : ℝ≥0∞) ≤
                    ((PMF.iid (PMF.uniformOfFintype F) (qₛ - z.2.2.length)).bind fun rem =>
                      letI := Classical.propDecidable
                      PMF.pure (decide (isT2TapeWin e g₀ g₁ γ α (y : F)
                        (z.2.2 ++ List.ofFn rem) z.1 z.2.1))) true +
                    ((PMF.iid (PMF.uniformOfFintype F) (qₛ - z.2.2.length)).bind fun rem =>
                      PMF.pure (decide (z.1.1 + (y : F) * z.1.2.2 ∈ List.ofFn rem))) true := by
                  rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add,
                    ← (PMF.iid (PMF.uniformOfFintype F) (qₛ - z.2.2.length)).tsum_coe]
                  refine tsum_le_tsum fun rem => ?_
                  rw [← mul_add]
                  refine le_mul_of_one_le_right zero_le ?_
                  by_cases hmr : z.1.1 + (y : F) * z.1.2.2 ∈ List.ofFn rem
                  · simp [hmr, PMF.pure_apply]
                  · simp [isT2TapeWin, hv, hnu, hmr, PMF.pure_apply]
                have hbd := (mem_ofFn_iid_uniform_le (z.1.1 + (y : F) * z.1.2.2)
                  (qₛ - z.2.2.length)).trans
                  (ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.sub_le qₛ _)) _)
                exact hcov.trans (add_le_add le_rfl hbd)
            · simp [hwin, PMF.pure_apply]
      _ = _ := by
          simp only [mul_add]
          rw [tsum_add, ← PMF.bind_apply, ENNReal.tsum_mul_right, μOn.tsum_coe, one_mul]
  have havg :
      ((PMF.uniformOfFintype Fˣ).bind fun y =>
        (PMF.uniformOfFintype Fˣ).bind fun γ =>
          (fbbRealRun g₀ g₁ A γ α (y : F)).bind fun z =>
            letI := Classical.propDecidable
            PMF.pure (decide (isT2Win e g₀ g₁ γ α (y : F) z.1 z.2))) true ≤
      (((PMF.iid (PMF.uniformOfFintype F) qₛ).map List.ofFn).bind fun ws =>
        (PMF.uniformOfFintype Fˣ).bind fun y =>
          (PMF.uniformOfFintype Fˣ).bind fun γ => tapeGame y γ ws) true +
        (qₛ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    rw [← bind_pull_third (PMF.uniformOfFintype Fˣ) (PMF.uniformOfFintype Fˣ)
      ((PMF.iid (PMF.uniformOfFintype F) qₛ).map List.ofFn) (fun y γ ws => tapeGame y γ ws)]
    exact bind_apply_true_le_add _ _ _ fun y => bind_apply_true_le_add _ _ _ fun γ => hsplit y γ
  refine havg.trans (add_le_add ?_ le_rfl)
  simp only [bind, pure, PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ true fun ws hws => ?_
  rw [PMF.mem_support_map_iff] at hws; obtain ⟨f, _, rfl⟩ := hws
  have hlen : (List.ofFn f).length = qₛ := List.length_ofFn
  cases hfind : (List.ofFn f).find? fun w => decide (srs.powersG₂ 1 + w • srs.powersG₂ 0 = 0) with
  | some w =>
    rw [PMF.pure_bind]
    have hp := List.find?_some hfind; rw [decide_eq_true_eq] at hp
    exact le_pure_decide_sdh_root hg₁ _ hp
  | none =>
    have hS : (List.ofFn f).toFinset.card ≤ t := (List.toFinset_card_le _).trans (by omega)
    have hnoRoot : ∀ w ∈ (List.ofFn f).toFinset, α + w ≠ 0 := fun w hw h0 => by
      have hnp := List.find?_eq_none.mp hfind w (List.mem_toFinset.mp hw)
      rw [decide_eq_true_eq] at hnp
      exact hnp ((honestSRS_root_iff (t := t) (g₀ := g₀) hg₁ α w).mpr h0)
    have hfα : (wbbPoly (List.ofFn f).toFinset).eval α ≠ 0 := eval_wbbPoly_ne_zero hnoRoot
    let uUnit : Fˣ := Units.mk0 _ hfα
    simp only [PMF.bind_bind]
    refine PMF.bind_apply_mono_on_support _ true fun y _ => ?_
    rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight uUnit)]
    refine PMF.bind_apply_mono_on_support _ true fun μ _ => ?_
    have hg₀ : ((μ * uUnit : Fˣ) : F) • g₀ = wbbSimG₀ srs (List.ofFn f).toFinset (μ : F) := by
      simp [srs, uUnit, wbbSimG₀_honestSRS g₀ g₁ α hS (μ : F)]
    have hg₁' : ((μ * uUnit : Fˣ) : F) • g₁ = wbbSimG₁ srs (List.ofFn f).toFinset (μ : F) := by
      simp [srs, uUnit, wbbSimG₁_honestSRS g₀ g₁ α hS (μ : F)]
    have hu' : α • wbbSimG₁ srs (List.ofFn f).toFinset (μ : F) =
        wbbSimVK srs (List.ofFn f).toFinset (μ : F) :=
      (wbbSimVK_honestSRS g₀ g₁ α hS (μ : F)).symm
    dsimp only [tapeGame]
    simp only [Equiv.coe_mulRight, hg₀, hg₁', hu']
    rw [runPMF_withSampleList_congr (0 : F)
      (fun w m l =>
        let sig := fbbSign (wbbSimG₀ srs (List.ofFn f).toFinset (μ : F)) α (y : F) m
          ((w - m) * (y : F)⁻¹)
        PMF.pure (sig, l ++ [(m, sig)]))
      (fun w m l =>
        let r := (w - m) * (y : F)⁻¹
        PMF.pure ((wbbSimSig srs (List.ofFn f).toFinset (μ : F) w, r),
          l ++ [(m, (wbbSimSig srs (List.ofFn f).toFinset (μ : F) w, r))]))
      (· ∈ (List.ofFn f).toFinset)
      (fun w hw => by
        funext m l
        rw [← fbbType2SimSig_honestSRS g₀ g₁ α y.ne_zero hS (μ : F) (m := m) hw (hnoRoot w hw)])
      (hA _) [] (List.ofFn f) (by omega) (fun _ hw => List.mem_toFinset.mpr hw)]
    refine PMF.bind_apply_mono_on_support _ true fun ⟨⟨mStar, σStar, rStar⟩, log, _⟩ _ => ?_
    dsimp only
    cases hfl : log.find? fun p => decide (srs.powersG₂ 1 + p.1 • srs.powersG₂ 0 = 0) with
    | some p =>
      rw [PMF.pure_bind]
      have hp := List.find?_some hfl; rw [decide_eq_true_eq] at hp
      exact le_pure_decide_sdh_root hg₁ _ hp
    | none =>
      rw [PMF.pure_bind]
      refine pure_decide_le fun h₁ => ?_
      rcases h₁ with ⟨p, hp, hp0⟩ | ⟨hver, hfr⟩
      · have hnp := List.find?_eq_none.mp hfl p hp; rw [decide_eq_true_eq] at hnp
        exact (hnp ((honestSRS_root_iff (t := t) (g₀ := g₀) hg₁ α p.1).mpr hp0)).elim
      · have hver' : fbbVerify e (wbbSimG₀ srs (List.ofFn f).toFinset (μ : F))
            (wbbSimG₁ srs (List.ofFn f).toFinset (μ : F))
            (wbbSimVK srs (List.ofFn f).toFinset (μ : F))
            ((y : F) • wbbSimG₁ srs (List.ofFn f).toFinset (μ : F)) mStar (σStar, rStar) := by
          simpa only [hg₀, hg₁', hu'] using hver
        exact fbb_extract_type2 e g₀ g₁ he hinj α (y : F) hS hnoRoot μ.ne_zero
          (by simpa [List.mem_toFinset] using hfr) hver'

private theorem type1_bound [DecidableEq G₁] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {t qₛ : ℕ} (hq : qₛ ≤ t) {A : FBBForger F G₀ G₁}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    ((PMF.uniformOfFintype F).bind fun y =>
      (PMF.uniformOfFintype F).bind fun x =>
        (PMF.uniformOfFintype Fˣ).bind fun γ =>
          (runPMF (fun m l =>
            (PMF.uniformOfFintype Fˣ).bind fun r =>
              let sig := fbbSign ((γ : F) • g₀) x y m (r : F)
              PMF.pure (sig, l ++ [(m, sig)]))
            (A ((γ : F) • g₀, (γ : F) • g₁, x • ((γ : F) • g₁), y • ((γ : F) • g₁))) []).bind
            fun z =>
              letI := Classical.propDecidable
              PMF.pure (decide (y ≠ 0 ∧ isT1Win e g₀ g₁ γ x y z.1 z.2))) true ≤
      (algTSDHGame g₀ g₁ t (fbbType1ToTSDH t qₛ A)) true := by
  have hg₁ : g₁ ≠ 0 := fun h => he (by simp [h])
  have hpow1 : ∀ α : F, (honestSRS g₀ g₁ t α).powersG₂ 1 = α • g₁ := fun α => by
    simp [honestSRS_powersG₂]
  unfold algTSDHGame fbbType1ToTSDH
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  set srs := honestSRS g₀ g₁ t α
  simp only [bind, pure]
  by_cases hα0 : α = 0
  · have hp0 : srs.powersG₂ 1 = 0 := by rw [hpow1, hα0, zero_smul]
    simp only [hp0, ↓reduceIte, PMF.pure_bind]
    have hsol : IsSDHSolution g₀ α (1, srs.powersG₁ 0) := by
      simpa [srs, hα0] using wbb_extract_tSDH_of_root g₀ (α := (0 : F)) (m := 0) (by simp)
    classical
    simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hsol, ↓reduceIte]
    exact PMF.coe_le_one _ true
  · have hpne : srs.powersG₂ 1 ≠ 0 := by rw [hpow1]; exact smul_ne_zero hα0 hg₁
    simp only [hpne, ↓reduceIte, PMF.bind_bind]
    let tapeGame (x : F) (γ : Fˣ) (ws : List Fˣ) : Game :=
      (runPMF (OracleComp.withSampleList (1 : Fˣ) fun w m l =>
        let sig : G₀ × F :=
          if x + m = 0 then (0, 0) else fbbSign ((γ : F) • g₀) x α m ((x + m) * (w : F)⁻¹)
        PMF.pure (sig, l ++ [(m, sig)]))
        (A ((γ : F) • g₀, (γ : F) • g₁, x • ((γ : F) • g₁), α • ((γ : F) • g₁)))
        ([], ws)).bind fun z =>
          letI := Classical.propDecidable
          PMF.pure (decide (isT1Win e g₀ g₁ γ x α z.1 z.2.1))
    have hstep_xγ : ∀ (x : F) (γ : Fˣ),
        (runPMF (fun m l =>
          (PMF.uniformOfFintype Fˣ).bind fun r =>
            let sig := fbbSign ((γ : F) • g₀) x α m (r : F)
            PMF.pure (sig, l ++ [(m, sig)]))
          (A ((γ : F) • g₀, (γ : F) • g₁, x • ((γ : F) • g₁), α • ((γ : F) • g₁))) []).bind
          (fun z => letI := Classical.propDecidable
            PMF.pure (decide (α ≠ 0 ∧ isT1Win e g₀ g₁ γ x α z.1 z.2))) =
        ((PMF.iid (PMF.uniformOfFintype Fˣ) qₛ).map List.ofFn).bind (tapeGame x γ) := by
      intro x γ
      let g₀' := (γ : F) • g₀; let g₁' := (γ : F) • g₁
      let pred : (F × (G₀ × F)) → List (F × (G₀ × F)) → Bool := fun out log =>
        letI := Classical.propDecidable
        decide (fbbVerify e g₀' g₁' (x • g₁') (α • g₁') out.1 out.2 ∧ out ∉ log ∧
          ∃ p ∈ log, out.1 + α * out.2.2 = p.1 + α * p.2.2)
      let O₁ : F → PMF (G₀ × F) := fun m =>
        (PMF.uniformOfFintype Fˣ).map fun r => fbbSign g₀' x α m (r : F)
      let O₂ : F → PMF (G₀ × F) := fun m =>
        (PMF.uniformOfFintype Fˣ).map fun w =>
          if x + m = 0 then (0, 0) else fbbSign g₀' x α m ((x + m) * (w : F)⁻¹)
      have hagree : ∀ m, decide (x + m ≠ 0) = true → O₁ m = O₂ m := by
        intro m hm; have hxm := decide_eq_true_eq.mp hm
        let ux : Fˣ := Units.mk0 (x + m) hxm
        let bij : Fˣ ≃ Fˣ := ⟨fun w => ux * w⁻¹, fun r => ux * r⁻¹,
          fun w => by simp [mul_comm, mul_left_comm],
          fun r => by simp [mul_comm, mul_left_comm]⟩
        have h1 : O₁ m = (PMF.uniformOfFintype Fˣ).bind fun r =>
            PMF.pure (fbbSign g₀' x α m (r : F)) := by simp [O₁, PMF.map]
        have h2 : O₂ m = (PMF.uniformOfFintype Fˣ).bind fun w =>
            PMF.pure (fbbSign g₀' x α m ((x + m) * (w : F)⁻¹)) := by
          simp [O₂, hxm, PMF.map]
        rw [h1, h2, ← Cslib.Probability.PMF.uniformOfFintype_bind_equiv bij]
        congr 1; funext w; simp [bij, ux]
      have hcg := runPMF_congr_good_query O₁ O₂ (fun m => decide (x + m ≠ 0)) hagree pred
        (hA (g₀', g₁', x • g₁', α • g₁')) [] (by simp)
      have hpres := ProbOracleComp.IsQueryBounded.run_interpret_presample
        (hA (g₀', g₁', x • g₁', α • g₁')) (PMF.uniformOfFintype Fˣ) (1 : Fˣ)
        (fun w m l =>
          let sig : G₀ × F :=
            if x + m = 0 then (0, 0) else fbbSign g₀' x α m ((x + m) * (w : F)⁻¹)
          PMF.pure (sig, l ++ [(m, sig)])) []
      have hO1 : (fun m l => (PMF.uniformOfFintype Fˣ).bind fun r =>
          PMF.pure (fbbSign g₀' x α m (r : F), l ++ [(m, fbbSign g₀' x α m (r : F))])) =
          (fun m l => (O₁ m).map fun r => (r, l ++ [(m, r)])) := by
        funext m l; simp [O₁, PMF.map, PMF.bind_bind, PMF.pure_bind]
      have hO2 : (fun m l => (O₂ m).map fun r => (r, l ++ [(m, r)])) =
          (fun m l => (PMF.uniformOfFintype Fˣ).bind fun w =>
            let sig : G₀ × F :=
              if x + m = 0 then (0, 0) else fbbSign g₀' x α m ((x + m) * (w : F)⁻¹)
            PMF.pure (sig, l ++ [(m, sig)])) := by
        funext m l; simp [O₂, PMF.map, PMF.bind_bind, PMF.pure_bind]
      have hb1 : ∀ z : (F × (G₀ × F)) × List (F × (G₀ × F)),
          (letI := Classical.propDecidable; decide (α ≠ 0 ∧ isT1Win e g₀ g₁ γ x α z.1 z.2)) =
          (z.2.all (fun p => decide (x + p.1 ≠ 0)) && pred z.1 z.2) := fun z =>
        Bool.eq_iff_iff.mpr (by
          classical simp [isT1Win, pred, g₀', g₁', hα0, List.all_eq_true])
      have hb2 : ∀ z : (F × (G₀ × F)) × List (F × (G₀ × F)),
          (z.2.all (fun p => decide (x + p.1 ≠ 0)) && pred z.1 z.2) =
          (letI := Classical.propDecidable; decide (isT1Win e g₀ g₁ γ x α z.1 z.2)) := fun z =>
        Bool.eq_iff_iff.mpr (by
          classical simp [isT1Win, pred, g₀', g₁', List.all_eq_true])
      dsimp only; rw [hO1]; simp_rw [hb1]
      rw [hcg, hO2]
      unfold runPMF at hpres ⊢
      rw [← hpres, PMF.bind_bind]
      congr 1; funext ws
      dsimp only [tapeGame]; rw [PMF.bind_map]
      congr 1; funext ⟨out, log, _⟩; exact congrArg PMF.pure (hb2 (out, log))
    simp_rw [hstep_xγ]
    rw [bind_pull_third]
    refine PMF.bind_apply_mono_on_support _ true fun ws hws => ?_
    rw [PMF.mem_support_map_iff] at hws; obtain ⟨f, _, rfl⟩ := hws
    set wVals := (List.ofFn f).map (Units.val : Fˣ → F)
    dsimp only
    cases hfind : wVals.find? fun w => decide (srs.powersG₂ 1 + w • srs.powersG₂ 0 = 0) with
    | some w =>
      rw [PMF.pure_bind]
      have hp := List.find?_some hfind; rw [decide_eq_true_eq] at hp
      exact le_pure_decide_sdh_root hg₁ _ hp
    | none =>
      have hS : wVals.toFinset.card ≤ t := (List.toFinset_card_le _).trans (by simp [wVals, hq])
      have hnoRoot : ∀ w ∈ wVals.toFinset, α + w ≠ 0 := fun w hw h0 => by
        have hnp := List.find?_eq_none.mp hfind w (List.mem_toFinset.mp hw)
        rw [decide_eq_true_eq] at hnp
        exact hnp ((honestSRS_root_iff (t := t) (g₀ := g₀) hg₁ α w).mpr h0)
      have hfα : (wbbPoly wVals.toFinset).eval α ≠ 0 := eval_wbbPoly_ne_zero hnoRoot
      let uUnit : Fˣ := Units.mk0 _ hfα
      simp only [PMF.bind_bind]
      refine PMF.bind_apply_mono_on_support _ true fun x _ => ?_
      rw [← Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight uUnit)]
      refine PMF.bind_apply_mono_on_support _ true fun μ _ => ?_
      have hg₀ : ((μ * uUnit : Fˣ) : F) • g₀ = wbbSimG₀ srs wVals.toFinset (μ : F) := by
        simp [srs, uUnit, wbbSimG₀_honestSRS g₀ g₁ α hS (μ : F)]
      have hg₁' : ((μ * uUnit : Fˣ) : F) • g₁ = wbbSimG₁ srs wVals.toFinset (μ : F) := by
        simp [srs, uUnit, wbbSimG₁_honestSRS g₀ g₁ α hS (μ : F)]
      have hv' : α • wbbSimG₁ srs wVals.toFinset (μ : F) =
          wbbSimVK srs wVals.toFinset (μ : F) :=
        (wbbSimVK_honestSRS g₀ g₁ α hS (μ : F)).symm
      have hlog_sig : ∀ {p : ProbOracleComp (fun _ : F => G₀ × F) (F × (G₀ × F))} {k : ℕ},
          p.IsQueryBounded k → ∀ l tp,
          (∀ c ∈ l, x + c.1 ≠ 0 →
            c.2 = fbbSign (wbbSimG₀ srs wVals.toFinset (μ : F)) x α c.1 c.2.2) →
          ∀ z ∈ (runPMF (OracleComp.withSampleList (1 : Fˣ) fun w m l =>
            let sig : G₀ × F :=
              if x + m = 0 then (0, 0)
              else fbbSign (wbbSimG₀ srs wVals.toFinset (μ : F)) x α m ((x + m) * (w : F)⁻¹)
            PMF.pure (sig, l ++ [(m, sig)])) p (l, tp)).support,
          ∀ c ∈ z.2.1, x + c.1 ≠ 0 →
            c.2 = fbbSign (wbbSimG₀ srs wVals.toFinset (μ : F)) x α c.1 c.2.2 := by
        intro p k hp
        induction hp with
        | pure _ _ =>
          intro l _ hl z hz; rw [runPMF_pure, PMF.mem_support_pure_iff] at hz; exact hz ▸ hl
        | liftBind q cont _ _ ihp =>
          intro l tp hl z hz; cases q with
          | inl _ =>
            rw [runPMF_inl, PMF.mem_support_bind_iff] at hz
            obtain ⟨b, _, hb⟩ := hz; exact ihp b l tp hl z hb
          | inr q' =>
            rw [runPMF_inr] at hz; simp only [OracleComp.withSampleList] at hz
            change z ∈ ((PMF.map _ (PMF.pure _)).bind _).support at hz
            rw [pmf_map_pure, PMF.pure_bind] at hz
            refine ihp _ _ _ (fun c hc hxc => ?_) z hz
            rcases List.mem_append.mp hc with h1 | h2
            · exact hl c h1 hxc
            · rw [List.mem_singleton.mp h2] at hxc ⊢; simp [hxc, fbbSign]
      simp only [Equiv.coe_mulRight, hg₀, hg₁', hv']
      rw [← runPMF_withSampleList_congr (1 : Fˣ)
        (fun w m l =>
          let sig : G₀ × F := if x + m = 0 then (0, 0)
            else fbbSign (wbbSimG₀ srs wVals.toFinset (μ : F)) x α m ((x + m) * (w : F)⁻¹)
          PMF.pure (sig, l ++ [(m, sig)]))
        (fun w m l =>
          let sig : G₀ × F := if x + m = 0 then (0, 0)
            else let r := (x + m) * (w : F)⁻¹
              (r⁻¹ • wbbSimSig srs wVals.toFinset (μ : F) (w : F), r)
          PMF.pure (sig, l ++ [(m, sig)]))
        (fun w : Fˣ => (w : F) ∈ wVals.toFinset)
        (fun w hw => by
          funext m l
          have hsig := fbbType1SimSig_honestSRS g₀ g₁ α x hS (μ : F) (m := m) hw w.ne_zero
            (hnoRoot _ hw)
          by_cases hxm : x + m = 0
          · simp [hxm]
          · simp only [hxm, ↓reduceIte]
            exact congrArg (fun sig => PMF.pure (sig, l ++ [(m, sig)])) hsig.symm)
        (hA _) [] (List.ofFn f) (by simp)
        (fun w hw => List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, hw, rfl⟩))]
      refine PMF.bind_apply_mono_on_support _ true fun z hz => ?_
      rcases z with ⟨⟨mStar, σStar, rStar⟩, log, _⟩
      have hls := hlog_sig (hA _) [] (List.ofFn f) (by simp) _ hz
      cases hfl : log.find? fun p =>
          decide (rStar ≠ p.2.2 ∧
            ((p.1 - mStar) * (rStar - p.2.2)⁻¹) • srs.powersG₂ 0 = srs.powersG₂ 1) with
      | some p =>
        rw [PMF.pure_bind]
        have hpred := List.find?_some hfl
        rw [decide_eq_true_eq, hpow1] at hpred
        simp only [honestSRS_powersG₂, Fin.val_zero, pow_zero, one_smul, srs] at hpred
        have hαeq : (p.1 - mStar) * (rStar - p.2.2)⁻¹ = α := smul_left_injective F hg₁ hpred.2
        have hsol :
            IsSDHSolution g₀ α (fbbType1Extract p.1 p.2.2 mStar rStar (srs.powersG₁ 0)) := by
          unfold fbbType1Extract; rw [hαeq]
          have h1 : α + (1 - α) = 1 := by ring
          exact ⟨by rw [h1]; exact one_ne_zero, by simp [srs, h1]⟩
        exact pure_decide_le fun _ => hsol
      | none =>
        rw [PMF.pure_bind]
        refine pure_decide_le fun ⟨hnoX, hver, hfreshPair, p, hp, hcoll⟩ => False.elim ?_
        have hmne : mStar ≠ p.1 := fun hmeq => by
          have hr0 : α * (rStar - p.2.2) = 0 := by linear_combination hcoll - hmeq
          have hreq : rStar = p.2.2 := sub_eq_zero.mp ((mul_eq_zero.mp hr0).resolve_left hα0)
          have hσ := (fbbVerify_eq_fbbSign (pair_rebased_ne_zero he (μ * uUnit).ne_zero)
            (pair_left_injective_rebased hinj (μ * uUnit).ne_zero) hver).2
          have hp_sig := hls p hp (hnoX p hp)
          apply hfreshPair; rcases p with ⟨pm, pσ, pr⟩
          simp only [hmeq, hreq] at hσ ⊢; rw [← hg₀] at hp_sig
          have hfst := congrArg Prod.fst hp_sig; simp [fbbSign] at hfst
          rwa [show (pm, (σStar, pr)) = (pm, (pσ, pr)) from
            Prod.ext rfl (Prod.ext (hσ.trans hfst.symm) rfl)]
        obtain ⟨hrne, hαeq, _⟩ := fbb_extract_type1 g₀ hmne hcoll
        have hnp := List.find?_eq_none.mp hfl p hp
        rw [decide_eq_true_eq, hpow1] at hnp
        simp only [honestSRS_powersG₂, Fin.val_zero, pow_zero, one_smul, srs, not_and] at hnp
        exact hnp hrne (by rw [hαeq])

/-- **Adaptive `sEUF-CMA` reduction for Full Boneh–Boyen** (BB04 §4 / BB08 §4, Theorem 1):
for every (even unbounded) adaptive forger `A` making at most `qₛ ≤ t` signing queries,
`succProb(fbbSufCmaGame) ≤ succProb(tSDH_type1) + succProb(tSDH_type2) + (2 * qₛ + 1) / |F|`. -/
theorem succProbability_fbbSufCmaGame_le_tSDH [DecidableEq G₁]
    (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {t qₛ : ℕ} (hq : qₛ ≤ t) {A : FBBForger F G₀ G₁}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fbbSufCmaGame e g₀ g₁ A) ≤
      Game.succProbability (algTSDHGame g₀ g₁ t (fbbType1ToTSDH t qₛ A)) +
        Game.succProbability (algTSDHGame g₀ g₁ t (fbbType2ToTSDH t qₛ A)) +
        ((2 * qₛ + 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) := by
  have hcard_ne_zero : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hmass :
      (fbbSufCmaGame e g₀ g₁ A) true ≤
        (algTSDHGame g₀ g₁ t (fbbType1ToTSDH t qₛ A)) true +
          (algTSDHGame g₀ g₁ t (fbbType2ToTSDH t qₛ A)) true +
          ((2 * qₛ + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    let g1 (_ : Fˣ) (_ y : F) : Game := PMF.pure (decide (y = 0))
    let g2 (γ : Fˣ) (x y : F) : Game :=
      (fbbRealRun g₀ g₁ A γ x y).bind fun z => PMF.pure (decide (∃ p ∈ z.2, p.2.2 = 0))
    let g3 (γ : Fˣ) (x y : F) : Game :=
      (fbbRealRun g₀ g₁ A γ x y).bind fun z =>
        letI := Classical.propDecidable
        PMF.pure (decide ((∀ p ∈ z.2, p.2.2 ≠ 0) ∧ y ≠ 0 ∧ isT1Win e g₀ g₁ γ x y z.1 z.2))
    let g4 (γ : Fˣ) (x y : F) : Game :=
      (fbbRealRun g₀ g₁ A γ x y).bind fun z =>
        letI := Classical.propDecidable
        PMF.pure (decide (y ≠ 0 ∧ isT2Win e g₀ g₁ γ x y z.1 z.2))
    let avg (h : Fˣ → F → F → Game) : Game :=
      (PMF.uniformOfFintype Fˣ).bind fun γ =>
        (PMF.uniformOfFintype F).bind fun x => (PMF.uniformOfFintype F).bind (h γ x)
    have hpt : ∀ γ x y,
        ((fbbRealRun g₀ g₁ A γ x y).bind fun z =>
          letI := Classical.propDecidable
          PMF.pure (decide (fbbVerify e ((γ : F) • g₀) ((γ : F) • g₁) (x • ((γ : F) • g₁))
            (y • ((γ : F) • g₁)) z.1.1 z.1.2 ∧ z.1 ∉ z.2))) true ≤
        g1 γ x y true + g2 γ x y true + g3 γ x y true + g4 γ x y true := by
      intro γ x y
      by_cases hy0 : y = 0
      · simp only [g1, hy0, decide_true, PMF.pure_apply, ↓reduceIte]
        exact (PMF.coe_le_one _ true).trans (le_self_add.trans (le_self_add.trans le_self_add))
      · have hg10 : g1 γ x y true = 0 := by simp [g1, hy0, PMF.pure_apply]
        rw [hg10, zero_add]
        simp only [g2, g3, g4, PMF.bind_apply, ← tsum_add]
        refine tsum_le_tsum fun ⟨out, log⟩ => ?_
        simp only [← mul_add]
        refine mul_le_mul' le_rfl (pure_decide_le_sum3 fun hwin => ?_)
        by_cases hr0 : ∃ p ∈ log, p.2.2 = 0
        · exact Or.inl hr0
        · have hnr0 : ∀ p ∈ log, p.2.2 ≠ 0 := fun p hp h0 => hr0 ⟨p, hp, h0⟩
          by_cases hx0 : ∃ p ∈ log, x + p.1 = 0
          · exact Or.inr (Or.inr ⟨hy0, Or.inl hx0⟩)
          · have hnx0 : ∀ p ∈ log, x + p.1 ≠ 0 := fun p hp h0 => hx0 ⟨p, hp, h0⟩
            by_cases hcol : ∃ p ∈ log, out.1 + y * out.2.2 = p.1 + y * p.2.2
            · exact Or.inr (Or.inl ⟨hnr0, hy0, hnx0, hwin.1, hwin.2, hcol⟩)
            · exact Or.inr (Or.inr ⟨hy0, Or.inr ⟨hwin.1, fun p hp h => hcol ⟨p, hp, h⟩⟩⟩)
    have hcomb : (fbbSufCmaGame e g₀ g₁ A) true ≤
        avg g1 true + avg g2 true + avg g3 true + avg g4 true := by
      unfold fbbSufCmaGame
      simp only [avg, bind, pure, PMF.bind_apply, ← tsum_add, ← mul_add]
      refine tsum_le_tsum fun γ => mul_le_mul' le_rfl ?_
      refine tsum_le_tsum fun x => mul_le_mul' le_rfl ?_
      refine tsum_le_tsum fun y => mul_le_mul' le_rfl (hpt γ x y)
    have hterm1 : avg g1 true = 1 / (Fintype.card F : ℝ≥0∞) := by
      have inner : ((PMF.uniformOfFintype F).bind fun y => PMF.pure (decide (y = 0))) true =
          1 / (Fintype.card F : ℝ≥0∞) := by
        rw [PMF.bind_apply, tsum_eq_single (0 : F) (fun y hy => by simp [hy, PMF.pure_apply])]
        simp [PMF.uniformOfFintype_apply, PMF.pure_apply, one_div]
      simp [avg, g1, inner]
    have hterm2 : avg g2 true ≤ (qₛ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      refine bind_apply_true_le_const _ _ fun γ =>
        bind_apply_true_le_const _ _ fun x => bind_apply_true_le_const _ _ fun y => ?_
      have hδ : ((PMF.uniformOfFintype F).bind fun r => PMF.pure (decide (r = 0))) true ≤
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [PMF.bind_apply, tsum_eq_single (0 : F) (fun r hr => by simp [hr, PMF.pure_apply])]
        simp [PMF.uniformOfFintype_apply, PMF.pure_apply]
      have hflag := runPMF_badFlag_le (PMF.uniformOfFintype F)
        (fun r m l => let sig := fbbSign ((γ : F) • g₀) x y m r; (sig, l ++ [(m, sig)]))
        (fun r => decide (r = 0)) hδ
        (hA ((γ : F) • g₀, (γ : F) • g₁, x • ((γ : F) • g₁), y • ((γ : F) • g₁))) []
      have hgen : ∀ {p : ProbOracleComp (fun _ : F => G₀ × F) (F × (G₀ × F))} {m : ℕ},
          p.IsQueryBounded m → ∀ l,
          (runPMF (fun q l => (PMF.uniformOfFintype F).map fun r =>
            let sig := fbbSign ((γ : F) • g₀) x y q r; (sig, l ++ [(q, sig)])) p l).bind
            (fun z => PMF.pure (decide (∃ c ∈ z.2, c.2.2 = 0))) =
          (runPMF (fun q (st : List (F × (G₀ × F)) × Bool) =>
            (PMF.uniformOfFintype F).bind fun r =>
              let sig := fbbSign ((γ : F) • g₀) x y q r
              PMF.pure (sig, (st.1 ++ [(q, sig)], st.2 || decide (r = 0))))
            p (l, decide (∃ c ∈ l, c.2.2 = 0))).bind fun z => PMF.pure z.2.2 := by
        intro p m hp
        induction hp with
        | pure _ _ => intro _; simp
        | liftBind q cont _ _ ihp =>
          intro l; cases q with
          | inl _ =>
            rw [runPMF_inl, runPMF_inl, PMF.bind_bind, PMF.bind_bind]
            congr 1; funext b; exact ihp b l
          | inr q' =>
            rw [runPMF_inr, runPMF_inr, PMF.bind_bind, PMF.bind_bind, PMF.bind_map, PMF.bind_bind]
            congr 1; funext r; simp only [PMF.pure_bind]
            rw [show (decide (∃ c ∈ l, c.2.2 = 0) || decide (r = 0)) =
                decide (∃ c ∈ l ++ [(q', fbbSign ((γ : F) • g₀) x y q' r)], c.2.2 = 0) from by
              rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq,
                decide_eq_true_eq]
              simp [fbbSign]]
            exact ihp _ _
      dsimp only [g2, fbbRealRun]
      rw [hgen (hA _) [], div_eq_mul_inv]; exact hflag
    have hterm3 : avg g3 true ≤ (algTSDHGame g₀ g₁ t (fbbType1ToTSDH t qₛ A)) true := by
      refine le_trans ?_ (type1_bound e g₀ g₁ he hinj hq hA)
      dsimp only [avg]
      rw [bind_pull_third]
      refine PMF.bind_apply_mono_on_support _ true fun y _ => ?_
      rw [PMF.bind_comm]
      refine PMF.bind_apply_mono_on_support _ true fun x _ => ?_
      refine PMF.bind_apply_mono_on_support _ true fun γ _ => ?_
      have hf := runPMF_filter_units_le (fbbSign ((γ : F) • g₀) x y) (fun s => decide (s.2 ≠ 0))
        (fun _ => by simp [fbbSign])
        (fun out log => letI := Classical.propDecidable
          decide (y ≠ 0 ∧ isT1Win e g₀ g₁ γ x y out log))
        (hA ((γ : F) • g₀, (γ : F) • g₁, x • ((γ : F) • g₁), y • ((γ : F) • g₁))) [] (by simp)
      refine le_of_eq_of_le ?_ hf
      congr 2
      funext ⟨out, log⟩; congr 1
      exact Bool.eq_iff_iff.mpr (by classical simp [List.all_eq_true])
    have hterm4 : avg g4 true ≤
        (algTSDHGame g₀ g₁ t (fbbType2ToTSDH t qₛ A)) true +
          (qₛ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      refine le_trans ?_ (type2_bound e g₀ g₁ he hinj hq hA)
      have hinv : (Fintype.card F : ℝ≥0∞)⁻¹ ≤ (Fintype.card Fˣ : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.mpr (by
          exact_mod_cast Fintype.card_le_of_injective (Units.val : Fˣ → F) Units.val_injective)
      dsimp only [avg]; rw [PMF.bind_comm]
      refine PMF.bind_apply_mono_on_support _ true fun x _ => ?_
      rw [PMF.bind_comm]
      simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      have hz0 : (∑ γ : Fˣ, (Fintype.card Fˣ : ℝ≥0∞)⁻¹ * g4 γ x 0 true) = 0 := by
        simp [g4, PMF.pure_apply]
      rw [hz0, mul_zero, zero_add]
      have hbij : ∑ y ∈ Finset.univ.erase (0 : F), (Fintype.card F : ℝ≥0∞)⁻¹ *
            (∑ γ : Fˣ, (Fintype.card Fˣ : ℝ≥0∞)⁻¹ * g4 γ x y true) =
          ∑ y : Fˣ, (Fintype.card F : ℝ≥0∞)⁻¹ *
            (∑ γ : Fˣ, (Fintype.card Fˣ : ℝ≥0∞)⁻¹ *
              ((fbbRealRun g₀ g₁ A γ x (y : F)).bind fun z =>
                letI := Classical.propDecidable
                PMF.pure (decide (isT2Win e g₀ g₁ γ x (y : F) z.1 z.2))) true) :=
        Finset.sum_nbij' (fun y => if h : y ≠ 0 then Units.mk0 y h else 1) (fun u => (u : F))
          (fun _ _ => Finset.mem_univ _)
          (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
          (fun y hy => by simp [(Finset.mem_erase.mp hy).1])
          (fun u _ => by ext; simp [u.ne_zero])
          (fun y hy => by
            have hyne : y ≠ 0 := (Finset.mem_erase.mp hy).1
            have hval : ((if h : y ≠ 0 then Units.mk0 y h else 1 : Fˣ) : F) = y := by
              split_ifs; rfl
            rw [hval]
            refine congrArg _ (Finset.sum_congr rfl fun γ _ => congrArg _ ?_)
            simp only [g4]; congr 2; funext z; congr 1
            exact Bool.eq_iff_iff.mpr (by classical simp [hyne]))
      rw [hbij]
      exact Finset.sum_le_sum fun _ _ => mul_le_mul' hinv le_rfl
    have hsum4 := hcomb.trans (add_le_add (add_le_add (add_le_add hterm1.le hterm2) hterm3) hterm4)
    refine hsum4.trans (le_of_eq ?_)
    have hfrac : 1 / (Fintype.card F : ℝ≥0∞) + (qₛ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        (qₛ : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) =
        ((2 * qₛ + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      rw [← ENNReal.add_div, ← ENNReal.add_div]; congr 1; push_cast; ring
    rw [← hfrac]; ring
  have hfin :
      (algTSDHGame g₀ g₁ t (fbbType1ToTSDH t qₛ A)) true +
        (algTSDHGame g₀ g₁ t (fbbType2ToTSDH t qₛ A)) true +
        ((2 * qₛ + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩,
        ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hcard_ne_zero⟩
  have hto := ENNReal.toNNReal_mono hfin hmass
  rw [ENNReal.toNNReal_add
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hcard_ne_zero),
    ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    ENNReal.toNNReal_div, ENNReal.toNNReal_natCast, ENNReal.toNNReal_natCast] at hto
  exact hto

/-- **Adaptive `EUF-CMA` reduction for Full Boneh–Boyen** (BB04 §4 / BB08 §4, Theorem 1):
for every (even unbounded) adaptive `qₛ`-query forger (`qₛ ≤ t`),
`succProb(fbbEufCmaGame) ≤ succProb(tSDH_type1) + succProb(tSDH_type2) + (2 * qₛ + 1) / |F|`. -/
theorem succProbability_fbbEufCmaGame_le_tSDH [DecidableEq G₁]
    (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {t qₛ : ℕ} (hq : qₛ ≤ t) {A : FBBForger F G₀ G₁}
    (hA : ∀ pk, (A pk).IsQueryBounded qₛ) :
    Game.succProbability (fbbEufCmaGame e g₀ g₁ A) ≤
      Game.succProbability (algTSDHGame g₀ g₁ t (fbbType1ToTSDH t qₛ A)) +
        Game.succProbability (algTSDHGame g₀ g₁ t (fbbType2ToTSDH t qₛ A)) +
        ((2 * qₛ + 1 : ℕ) : ℝ≥0) / (Fintype.card F : ℝ≥0) :=
  (succProbability_fbbEufCmaGame_le_fbbSufCmaGame e g₀ g₁ A).trans
    (succProbability_fbbSufCmaGame_le_tSDH e g₀ g₁ he hinj hq hA)

end AdaptiveFBBReduction

/-! ## Concrete `ZMod 11` Non-Vacuity Examples (`fBB`) -/

section ConcreteFBBExamples

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete non-vacuity example for Full Boneh–Boyen over `ZMod 11` with self-pairing
`LinearMap.mul (ZMod 11) (ZMod 11)`, `g₀ = 1`, `g₁ = 1`, `t = 3`, `α = 5`:
- verifies `fbbVerify_sign` and `fbbVerify_unique_of_nonce`;
- witnesses Type-1 simulation (`fbbType1SimSig_honestSRS`) and Type-1 trapdoor recovery
  (`fbb_extract_type1`) on `(m_i = 1, r_i = 2)` vs `(m* = 6, r* = 1)`
  (`6 + 5 * 1 = 0 = 1 + 5 * 2` in `ZMod 11`);
- witnesses Type-2 simulation (`fbbType2SimSig_honestSRS`) and Type-2 `t`-SDH extraction
  (`fbb_extract_type2`) for `S = {1, 2}`, `y = 2`, `μ = 3`, `(m* = 3, r* = 1)`
  (`3 + 2 * 1 = 5 ∉ S`, `5 + 3 + 2 * 1 = 10 ≠ 0` in `ZMod 11`). -/
example :
    let e := LinearMap.mul (ZMod 11) (ZMod 11)
    let srs := honestSRS (1 : ZMod 11) (1 : ZMod 11) 3 (5 : ZMod 11)
    let S : Finset (ZMod 11) := {1, 2}
    let g₀' : ZMod 11 := wbbSimG₀ srs S (3 : ZMod 11)
    let σStar2 : ZMod 11 := (fbbSign g₀' (5 : ZMod 11) (2 : ZMod 11) (3 : ZMod 11) (1 : ZMod 11)).1
    fbbVerify e 1 1 ((5 : ZMod 11) • 1) ((2 : ZMod 11) • 1) (3 : ZMod 11)
        (fbbSign (1 : ZMod 11) (5 : ZMod 11) (2 : ZMod 11) (3 : ZMod 11) (1 : ZMod 11)) ∧
      (∀ σ₁ σ₂ : ZMod 11,
        fbbVerify e 1 1 ((5 : ZMod 11) • 1) ((2 : ZMod 11) • 1) (3 : ZMod 11) (σ₁, 1) →
        fbbVerify e 1 1 ((5 : ZMod 11) • 1) ((2 : ZMod 11) • 1) (3 : ZMod 11) (σ₂, 1) →
        σ₁ = σ₂) ∧
      (((((3 : ZMod 11) + 1) * (2 : ZMod 11)⁻¹)⁻¹ • wbbSimSig srs S (3 : ZMod 11) (2 : ZMod 11),
          ((3 : ZMod 11) + 1) * (2 : ZMod 11)⁻¹) =
        fbbSign g₀' (3 : ZMod 11) (5 : ZMod 11) (1 : ZMod 11)
          (((3 : ZMod 11) + 1) * (2 : ZMod 11)⁻¹)) ∧
      ((1 : ZMod 11) ≠ 2 ∧ ((1 : ZMod 11) - 6) * ((1 : ZMod 11) - 2)⁻¹ = 5 ∧
        IsSDHSolution (1 : ZMod 11) (5 : ZMod 11)
          (fbbType1Extract (1 : ZMod 11) 2 6 1 (1 : ZMod 11))) ∧
      ((wbbSimSig srs S (3 : ZMod 11) (1 : ZMod 11), ((1 : ZMod 11) - 3) * (2 : ZMod 11)⁻¹) =
        fbbSign g₀' (5 : ZMod 11) (2 : ZMod 11) (3 : ZMod 11)
          (((1 : ZMod 11) - 3) * (2 : ZMod 11)⁻¹)) ∧
      IsSDHSolution (1 : ZMod 11) (5 : ZMod 11)
        (wbbExtractSDH (F := ZMod 11) srs S 3 ((3 : ZMod 11) + 2 * 1) σStar2) := by
  intro e srs S g₀' σStar2
  have he : e 1 1 ≠ 0 := by decide
  have hinj : Function.Injective fun σ : ZMod 11 => e σ 1 := fun a b h => by
    dsimp only at h; simpa [e] using h
  have hS : S.card ≤ 3 := by decide
  have hnoRoot : ∀ w ∈ S, (5 : ZMod 11) + w ≠ 0 := by decide
  have hvk : wbbSimVK srs S (3 : ZMod 11) = (5 : ZMod 11) • wbbSimG₁ srs S (3 : ZMod 11) :=
    wbbSimVK_honestSRS 1 1 5 hS (3 : ZMod 11)
  have hver2 : fbbVerify e g₀' (wbbSimG₁ srs S (3 : ZMod 11))
      (wbbSimVK srs S (3 : ZMod 11)) ((2 : ZMod 11) • wbbSimG₁ srs S (3 : ZMod 11))
      (3 : ZMod 11) (σStar2, 1) := by
    rw [hvk]
    exact fbbVerify_sign e g₀' (wbbSimG₁ srs S (3 : ZMod 11))
      (5 : ZMod 11) (2 : ZMod 11) (3 : ZMod 11) (1 : ZMod 11) (by decide)
  exact ⟨fbbVerify_sign e 1 1 (5 : ZMod 11) (2 : ZMod 11) (3 : ZMod 11) (1 : ZMod 11) (by decide),
    fun σ₁ σ₂ h₁ h₂ => fbbVerify_unique_of_nonce he hinj h₁ h₂,
    fbbType1SimSig_honestSRS 1 1 (5 : ZMod 11) (3 : ZMod 11) hS (3 : ZMod 11)
      (by decide) (by decide) (by decide),
    fbb_extract_type1 (1 : ZMod 11) (α := (5 : ZMod 11)) (mᵢ := 1) (rᵢ := 2) (mStar := 6)
      (rStar := 1) (by decide) (by decide),
    fbbType2SimSig_honestSRS 1 1 (5 : ZMod 11) (y := (2 : ZMod 11)) (by decide) hS (3 : ZMod 11)
      (w := 1) (m := 3) (by decide) (by decide),
    fbb_extract_type2 e 1 1 he hinj (5 : ZMod 11) (2 : ZMod 11) hS hnoRoot (by decide)
      (by decide) hver2⟩

end ConcreteFBBExamples

end PaperLib.InformationTheory.Cryptography.Signature.BonehBoyen
