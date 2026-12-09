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

public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
public import PaperLib.InformationTheory.Cryptography.PolynomialCommitment.KZG

import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Field.ZMod

/-!
# Weak Boneh–Boyen Short Signatures Without Random Oracles

This module formalizes the **Weak Boneh–Boyen (`wBB`)** short signature scheme without random
oracles (Boneh–Boyen, EUROCRYPT 2004 §3; *Journal of Cryptology* 2008 §3), including:

1. **Algebraic signing, verification, and uniqueness**: `wbbSign`, `wbbVerify`, `wbbVerify_sign`,
   `wbbVerify_eq_wbbSign`, and `wbbVerify_unique` (deriving `x + m ≠ 0` automatically from
   `e g₀ g₁ ≠ 0` and left non-degeneracy).
2. **Exact algebraic `t`-SDH simulation & extraction**: given a finite query set `S` of cardinality
   at most `t`, the shifted product polynomial `wbbPoly S = ∏_{m ∈ S} (X + m)`, re-based SRS
   generators and verification key (`wbbSimG₀`, `wbbSimG₁`, `wbbSimVK`), precomputed signatures
   (`wbbSimSig`), and exact algebraic extraction `wbbExtractSDH` (`wbb_extract_tSDH`) producing a
   `KZG.IsSDHSolution` via `KZG.quotPoly`.
3. **Zero-loss sEUF-wCMA reduction**: `WBBWcmaForger`, `wbbWcmaGame` (strong weak-CMA),
   `wbbEufWcmaGame` (existential weak-CMA), `algTSDHGame`, `wbbWcmaToTSDH`, and the exact zero-loss
   bound `succProbability_wbbWcmaGame_le_tSDH` (handling root hits `α + m = 0` directly with
   probability `1` and using uniform unit re-basing `μ ←$ Fˣ` for exact generator distribution).
4. **Uniform strict-PPT asymptotic security under `KZG.TSDH`**: formalized in the companion module
   `PaperLib.InformationTheory.Cryptography.Signature.BonehBoyenAsymptotic` (`wbbToSDHWord`,
   `isPPTOn_wbbToSDHWord`, `succProbability_wbbWordWcmaGame_le_tSDHGame`,
   `negligible_wbbWordWcmaGame_of_tSDH`).

For the **Full Boneh–Boyen (`fBB`)** adaptively secure EUF-CMA / sEUF-CMA scheme without random
oracles (BB04 §4 / BB08 §4), see `PaperLib.InformationTheory.Cryptography.Signature.BonehBoyenFull`.

## Main definitions

- `wbbSign`, `wbbVerify`: weak Boneh–Boyen signing and verification over an arbitrary bilinear map.
- `wbbPoly`, `wbbSimG₀`, `wbbSimG₁`, `wbbSimVK`, `wbbSimSig`, `wbbExtractSDH`: polynomial
  simulation and algebraic `t`-SDH extraction reusing `KZG.SRS`, `KZG.commitPoly`,
  `KZG.commitPolyG₂`, and `KZG.quotPoly`.
- `WBBWcmaForger`, `wbbWcmaGame`, `wbbEufWcmaGame`, `algTSDHGame`, `wbbWcmaToTSDH`: algebraic
  weak-CMA security games and zero-loss reduction.

## Main results

- `wbbVerify_sign`, `wbbVerify_eq_wbbSign`, `wbbVerify_unique`: correctness and uniqueness.
- `wbb_extract_tSDH_of_poly`, `wbb_extract_tSDH`, `wbb_extract_tSDH_of_root`: exact algebraic
  `t`-SDH extraction.
- `succProbability_wbbWcmaGame_le_tSDH`, `succProbability_wbbEufWcmaGame_le_tSDH`: exact zero-loss
  sEUF-wCMA and EUF-wCMA reductions over any finite field.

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

/-! ## Algebraic Weak Boneh–Boyen (`wBB`, BB04 §3 / BB08 §3) -/

section AlgebraicWBB

variable {F G₀ G₁ GT : Type*} [Field F]
variable [AddCommGroup G₀] [Module F G₀]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup GT] [Module F GT]

/-- Weak Boneh–Boyen signing (BB04 §3 / BB08 §3): `σ = (x + m)⁻¹ • g₀`.
Totalized to `0` at the singular point `x + m = 0`; correctness (`wbbVerify_sign`) requires
`x + m ≠ 0`. -/
@[expose] def wbbSign (g₀ : G₀) (x m : F) : G₀ :=
  (x + m)⁻¹ • g₀

/-- Weak Boneh–Boyen verification equation (BB04 §3 / BB08 §3):
`e σ (vk + m • g₁) = e g₀ g₁`. -/
@[expose] def wbbVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (vk : G₁) (m : F)
    (σ : G₀) : Prop :=
  e σ (vk + m • g₁) = e g₀ g₁

private theorem pair_smul_smul (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (a b : F) (u : G₀) (v : G₁) :
    e (a • u) (b • v) = (a * b) • e u v := by
  rw [LinearMap.map_smul₂, map_smul, smul_smul]

/-- **Correctness of Weak Boneh–Boyen** (`wBB`): for every key `x` and message `m` with
`x + m ≠ 0`, `wbbSign g₀ x m` passes `wbbVerify` under `vk = x • g₁`. -/
theorem wbbVerify_sign (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (x m : F)
    (hxm : x + m ≠ 0) :
    wbbVerify e g₀ g₁ (x • g₁) m (wbbSign g₀ x m) := by
  unfold wbbVerify wbbSign
  rw [← add_smul, pair_smul_smul, inv_mul_cancel₀ hxm, one_smul]

/-- Every accepting `wBB` signature under `vk = x • g₁` automatically forces `x + m ≠ 0` whenever
`e g₀ g₁ ≠ 0`. -/
theorem wbbVerify_add_ne_zero {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₀ : G₀} {g₁ : G₁}
    (he : e g₀ g₁ ≠ 0) {x m : F} {σ : G₀} (hv : wbbVerify e g₀ g₁ (x • g₁) m σ) :
    x + m ≠ 0 := by
  intro h0
  apply he
  rw [← hv, ← add_smul, h0, zero_smul, map_zero]

/-- Exact characterization of accepting `wBB` signatures under left non-degeneracy: if
`e g₀ g₁ ≠ 0` and `σ ↦ e σ g₁` is injective, then any verifying `σ` forces `x + m ≠ 0` and equals
`wbbSign g₀ x m`. -/
theorem wbbVerify_eq_wbbSign {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₀ : G₀} {g₁ : G₁}
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {x m : F} {σ : G₀} (hv : wbbVerify e g₀ g₁ (x • g₁) m σ) :
    x + m ≠ 0 ∧ σ = wbbSign g₀ x m := by
  have hxm : x + m ≠ 0 := wbbVerify_add_ne_zero he hv
  refine ⟨hxm, hinj ?_⟩
  have h1 : (x + m) • e σ g₁ = e g₀ g₁ := by
    simpa only [wbbVerify, ← add_smul, map_smul] using hv
  have h2 : (x + m) • e (wbbSign g₀ x m) g₁ = e g₀ g₁ := by
    simpa only [wbbVerify, ← add_smul, map_smul] using wbbVerify_sign e g₀ g₁ x m hxm
  exact smul_right_injective GT hxm (h1.trans h2.symm)

/-- **Uniqueness of Weak Boneh–Boyen signatures**: when `e g₀ g₁ ≠ 0` and `σ ↦ e σ g₁` is
injective, each message has at most one verifying signature under `vk = x • g₁` (automatically
deriving `x + m ≠ 0`). -/
theorem wbbVerify_unique {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₀ : G₀} {g₁ : G₁}
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {x m : F} {σ₁ σ₂ : G₀}
    (h₁ : wbbVerify e g₀ g₁ (x • g₁) m σ₁)
    (h₂ : wbbVerify e g₀ g₁ (x • g₁) m σ₂) :
    σ₁ = σ₂ :=
  (wbbVerify_eq_wbbSign he hinj h₁).2.trans (wbbVerify_eq_wbbSign he hinj h₂).2.symm

/-- Injectivity of `σ ↦ e σ g₁` follows from `e g₀ g₁ ≠ 0` whenever `g₀` generates `G₀` over `F`. -/
theorem pair_left_injective_of_surj {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₀ : G₀} {g₁ : G₁}
    (hsurj : Function.Surjective fun a : F => a • g₀) (he : e g₀ g₁ ≠ 0) :
    Function.Injective fun σ => e σ g₁ := by
  intro σ₁ σ₂ h
  dsimp only at h
  have h0 : e (σ₁ - σ₂) g₁ = 0 := by rw [map_sub, LinearMap.sub_apply, h, sub_self]
  exact sub_eq_zero.mp (pair_left_nondeg_of_surj hsurj he _ h0)

/-- Non-degeneracy of a pairing is preserved under nonzero scalar re-basing `(c • g₀, c • g₁)`. -/
theorem pair_rebased_ne_zero {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₀ : G₀} {g₁ : G₁}
    (he : e g₀ g₁ ≠ 0) {c : F} (hc : c ≠ 0) :
    e (c • g₀) (c • g₁) ≠ 0 := by
  rw [pair_smul_smul, smul_ne_zero_iff]
  exact ⟨mul_ne_zero hc hc, he⟩

/-- Left injectivity of a pairing is preserved under nonzero scalar re-basing `c • g₁`. -/
theorem pair_left_injective_rebased {e : G₀ →ₗ[F] G₁ →ₗ[F] GT} {g₁ : G₁}
    (hinj : Function.Injective fun σ => e σ g₁) {c : F} (hc : c ≠ 0) :
    Function.Injective fun σ => e σ (c • g₁) := by
  intro σ₁ σ₂ h
  dsimp only at h
  rw [map_smul, map_smul] at h
  exact hinj (smul_right_injective GT hc h)

end AlgebraicWBB

/-! ## Shifted Product Polynomial and Algebraic `t`-SDH Extraction -/

section WBBPolyAndExtraction

variable {F : Type*} [Field F]

/-- The shifted monic product polynomial `f_S(X) = ∏_{m ∈ S} (X + C m)` used in Boneh–Boyen
`t`-SDH simulations. -/
noncomputable def wbbPoly (S : Finset F) : Polynomial F :=
  ∏ m ∈ S, (Polynomial.X + Polynomial.C m)

/-- `wbbPoly S` is always monic. -/
theorem monic_wbbPoly (S : Finset F) : (wbbPoly S).Monic :=
  monic_prod_of_monic _ _ fun m _ => monic_X_add_C m

/-- `wbbPoly S` is always nonzero. -/
theorem wbbPoly_ne_zero (S : Finset F) : wbbPoly S ≠ 0 :=
  (monic_wbbPoly S).ne_zero

/-- The degree of `wbbPoly S` equals `S.card`. -/
theorem natDegree_wbbPoly (S : Finset F) : (wbbPoly S).natDegree = S.card := by
  unfold wbbPoly
  rw [natDegree_prod_of_monic _ _ fun m _ => monic_X_add_C m]
  simp

/-- Pointwise evaluation of `wbbPoly S`. -/
theorem eval_wbbPoly (S : Finset F) (x : F) : (wbbPoly S).eval x = ∏ m ∈ S, (x + m) := by
  simp [wbbPoly, eval_prod]

/-- `wbbPoly S` is nonzero at `x` whenever `x + m ≠ 0` for all `m ∈ S`. -/
theorem eval_wbbPoly_ne_zero {S : Finset F} {x : F} (hx : ∀ m ∈ S, x + m ≠ 0) :
    (wbbPoly S).eval x ≠ 0 := by
  rw [eval_wbbPoly]
  exact Finset.prod_ne_zero_iff.mpr hx

/-- `wbbPoly S` vanishes at `-m` for every `m ∈ S`. -/
theorem eval_wbbPoly_neg_eq_zero {S : Finset F} {m : F} (hm : m ∈ S) :
    (wbbPoly S).eval (-m) = 0 := by
  rw [eval_wbbPoly]
  exact Finset.prod_eq_zero hm (neg_add_cancel m)

/-- `wbbPoly S` is nonzero at `-m*` for every `m* ∉ S`. -/
theorem eval_wbbPoly_neg_ne_zero {S : Finset F} {mStar : F} (hm : mStar ∉ S) :
    (wbbPoly S).eval (-mStar) ≠ 0 :=
  eval_wbbPoly_ne_zero fun m hmem h0 => hm (by
    have heq : m = mStar := by linear_combination h0
    rwa [← heq])

/-- Removing `m ∈ S` divides `wbbPoly S` by `X + C m`. -/
theorem wbbPoly_erase_mul [DecidableEq F] {S : Finset F} {m : F} (hm : m ∈ S) :
    wbbPoly (S.erase m) * (Polynomial.X + Polynomial.C m) = wbbPoly S := by
  unfold wbbPoly
  rw [mul_comm, Finset.mul_prod_erase S (fun x => Polynomial.X + Polynomial.C x) hm]

/-- Removing `m ∈ S` equals `KZG.quotPoly (wbbPoly S) (-m)`. -/
theorem wbbPoly_erase_eq_quotPoly [DecidableEq F] {S : Finset F} {m : F} (hm : m ∈ S) :
    wbbPoly (S.erase m) = quotPoly (wbbPoly S) (-m) := by
  have hne : Polynomial.X - Polynomial.C (-m) ≠ 0 := Polynomial.X_sub_C_ne_zero (-m)
  apply mul_right_cancel₀ hne
  rw [quotPoly_mul_X_sub_C, eval_wbbPoly_neg_eq_zero hm, map_zero, sub_zero, map_neg,
    sub_neg_eq_add]
  exact wbbPoly_erase_mul hm

/-- Degree bound for `wbbPoly (S.erase m)`. -/
theorem natDegree_wbbPoly_erase_le [DecidableEq F] (S : Finset F) (m : F) :
    (wbbPoly (S.erase m)).natDegree ≤ S.card := by
  rw [natDegree_wbbPoly]
  exact Finset.card_erase_le

/-- Degree bound for `X * wbbPoly S`. -/
theorem natDegree_X_mul_wbbPoly_le (S : Finset F) :
    (Polynomial.X * wbbPoly S).natDegree ≤ S.card + 1 := by
  refine (natDegree_mul_le).trans ?_
  rw [natDegree_X, natDegree_wbbPoly, Nat.add_comm]

/-- Euclidean-division identity for `wbbPoly S` divided by `X + C m*` via `KZG.quotPoly`. -/
theorem quotPoly_neg_mul_X_add_C (p : Polynomial F) (m : F) :
    quotPoly p (-m) * (Polynomial.X + Polynomial.C m) + Polynomial.C (p.eval (-m)) = p := by
  have h := quotPoly_mul_X_sub_C p (-m)
  rw [map_neg, sub_neg_eq_add] at h
  linear_combination h

variable {G₀ G₁ GT : Type*}
variable [AddCommGroup G₀] [Module F G₀]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup GT] [Module F GT]

/-- Re-based `G₀` generator `μ • commitPoly srs (wbbPoly S)` for a `t`-SDH simulation. -/
noncomputable def wbbSimG₀ {t : ℕ} (srs : SRS G₀ G₁ t) (S : Finset F) (μ : F) : G₀ :=
  μ • commitPoly srs (wbbPoly S)

/-- Re-based `G₁` generator `μ • commitPolyG₂ srs (wbbPoly S)` for a `t`-SDH simulation. -/
noncomputable def wbbSimG₁ {t : ℕ} (srs : SRS G₀ G₁ t) (S : Finset F) (μ : F) : G₁ :=
  μ • commitPolyG₂ srs (wbbPoly S)

/-- Re-based verification key `μ • commitPolyG₂ srs (X * wbbPoly S)` for a `t`-SDH simulation. -/
noncomputable def wbbSimVK {t : ℕ} (srs : SRS G₀ G₁ t) (S : Finset F) (μ : F) : G₁ :=
  μ • commitPolyG₂ srs (Polynomial.X * wbbPoly S)

/-- Simulated `wBB` signature on `m ∈ S`: `μ • commitPoly srs (wbbPoly (S.erase m))`. -/
noncomputable def wbbSimSig [DecidableEq F] {t : ℕ} (srs : SRS G₀ G₁ t) (S : Finset F)
    (μ m : F) : G₀ :=
  μ • commitPoly srs (wbbPoly (S.erase m))

/-- On an honest SRS, `wbbSimG₀` equals `(μ * (wbbPoly S).eval α) • g₀`. -/
theorem wbbSimG₀_honestSRS (g₀ : G₀) (g₁ : G₁) {t : ℕ} (α : F) {S : Finset F}
    (hS : S.card ≤ t) (μ : F) :
    wbbSimG₀ (honestSRS g₀ g₁ t α) S μ = (μ * (wbbPoly S).eval α) • g₀ := by
  unfold wbbSimG₀
  rw [commitPoly_honestSRS g₀ g₁ α (by rwa [natDegree_wbbPoly]), smul_smul]

/-- On an honest SRS, `wbbSimG₁` equals `(μ * (wbbPoly S).eval α) • g₁`. -/
theorem wbbSimG₁_honestSRS (g₀ : G₀) (g₁ : G₁) {t : ℕ} (α : F) {S : Finset F}
    (hS : S.card ≤ t) (μ : F) :
    wbbSimG₁ (honestSRS g₀ g₁ t α) S μ = (μ * (wbbPoly S).eval α) • g₁ := by
  unfold wbbSimG₁
  rw [commitPolyG₂_honestSRS g₀ g₁ α (by rw [natDegree_wbbPoly]; omega), smul_smul]

/-- On an honest SRS, `wbbSimVK` equals `α • wbbSimG₁`. -/
theorem wbbSimVK_honestSRS (g₀ : G₀) (g₁ : G₁) {t : ℕ} (α : F) {S : Finset F}
    (hS : S.card ≤ t) (μ : F) :
    wbbSimVK (honestSRS g₀ g₁ t α) S μ = α • wbbSimG₁ (honestSRS g₀ g₁ t α) S μ := by
  unfold wbbSimVK
  rw [commitPolyG₂_honestSRS g₀ g₁ α ((natDegree_X_mul_wbbPoly_le S).trans (by omega)),
    wbbSimG₁_honestSRS g₀ g₁ α hS μ, eval_mul, eval_X, smul_smul, smul_smul]
  congr 1
  ring

/-- On an honest SRS, when `α + m ≠ 0`, `wbbSimSig` equals the honest signature
`wbbSign (wbbSimG₀ ...) α m` for every `m ∈ S`. -/
theorem wbbSimSig_honestSRS [DecidableEq F] (g₀ : G₀) (g₁ : G₁) {t : ℕ} (α : F) {S : Finset F}
    (hS : S.card ≤ t) (μ : F) {m : F} (hm : m ∈ S) (hαm : α + m ≠ 0) :
    wbbSimSig (honestSRS g₀ g₁ t α) S μ m =
      wbbSign (wbbSimG₀ (honestSRS g₀ g₁ t α) S μ) α m := by
  unfold wbbSimSig wbbSign
  rw [commitPoly_honestSRS g₀ g₁ α ((natDegree_wbbPoly_erase_le S m).trans hS),
    wbbSimG₀_honestSRS g₀ g₁ α hS μ, smul_smul, smul_smul]
  congr 1
  have hev := congrArg (Polynomial.eval α) (wbbPoly_erase_mul hm)
  simp only [eval_mul, eval_add, eval_X, eval_C] at hev
  apply mul_right_cancel₀ hαm
  calc μ * (wbbPoly (S.erase m)).eval α * (α + m)
      = μ * ((wbbPoly (S.erase m)).eval α * (α + m)) := by ring
    _ = μ * (wbbPoly S).eval α := by rw [hev]
    _ = (α + m)⁻¹ * (μ * (wbbPoly S).eval α) * (α + m) := by field_simp [hαm]

/-- Trivial `t`-SDH solution `(1 + m, g₀)` whenever a known scalar `m` satisfies `α + m = 0`. -/
theorem wbb_extract_tSDH_of_root {F G₀ : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    (g₀ : G₀) {α m : F} (hroot : α + m = 0) :
    IsSDHSolution g₀ α (1 + m, g₀) := by
  have h1 : α + (1 + m) = 1 := by linear_combination hroot
  refine ⟨by rw [h1]; exact one_ne_zero, by rw [h1, inv_one, one_smul]⟩

/-- Detecting `α + m = 0` directly from an honest SRS without knowing `α`. -/
theorem honestSRS_root_iff {t : ℕ} {g₀ : G₀} {g₁ : G₁} (hg₁ : g₁ ≠ 0) (α m : F) :
    (honestSRS g₀ g₁ t α).powersG₂ 1 + m • (honestSRS g₀ g₁ t α).powersG₂ 0 = 0 ↔
      α + m = 0 := by
  have hfin1 : ((1 : Fin (t + 2)) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  simp only [honestSRS_powersG₂, Fin.val_zero, pow_zero, one_smul, hfin1, pow_one,
    ← add_smul, smul_eq_zero, hg₁, or_false]

/-- Algebraic `t`-SDH extractor for Weak Boneh–Boyen: given `srs`, committed set `S`, unit scalar
`μ`, and fresh forgery `(m*, σ*)`, returns `(m*, r⁻¹ • (μ⁻¹ • σ* - commitPoly srs q))` where
`q = quotPoly (wbbPoly S) (-m*)` and `r = (wbbPoly S).eval (-m*)`. -/
noncomputable def wbbExtractSDH {t : ℕ} (srs : SRS G₀ G₁ t) (S : Finset F) (μ mStar : F)
    (σStar : G₀) : F × G₀ :=
  let f := wbbPoly S
  let q := quotPoly f (-mStar)
  let r := f.eval (-mStar)
  (mStar, r⁻¹ • (μ⁻¹ • σStar - commitPoly srs q))

/-- General algebraic `t`-SDH extraction for any degree-`≤ t` polynomial `f` with `f(α) ≠ 0` and
`f(-m*) ≠ 0`. Both the deduplicated `Finset` form (`wbb_extract_tSDH`) and the raw-list word-level
reduction (`wbbToSDHWord`) instantiate this single lemma. -/
theorem wbb_extract_tSDH_of_poly {F G₀ : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    {G₁ GT : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup GT] [Module F GT]
    (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {t : ℕ} (α : F) {f : Polynomial F} (hfdeg : f.natDegree ≤ t)
    (hfα : f.eval α ≠ 0) {μ : F} (hμ : μ ≠ 0)
    {mStar : F} (hrem : f.eval (-mStar) ≠ 0) {σStar : G₀}
    (hver : wbbVerify e (μ • commitPoly (honestSRS g₀ g₁ t α) f)
      (μ • commitPolyG₂ (honestSRS g₀ g₁ t α) f)
      (μ • commitPolyG₂ (honestSRS g₀ g₁ t α) (Polynomial.X * f)) mStar σStar) :
    IsSDHSolution g₀ α
      (mStar, (f.eval (-mStar))⁻¹ •
        (μ⁻¹ • σStar - commitPoly (honestSRS g₀ g₁ t α) (quotPoly f (-mStar)))) := by
  have hc : μ * f.eval α ≠ 0 := mul_ne_zero hμ hfα
  have hXdeg : (Polynomial.X * f).natDegree ≤ t + 1 :=
    natDegree_mul_le.trans (by rw [natDegree_X]; omega)
  have hg₀' : μ • commitPoly (honestSRS g₀ g₁ t α) f = (μ * f.eval α) • g₀ := by
    rw [commitPoly_honestSRS g₀ g₁ α hfdeg, smul_smul]
  have hg₁' : μ • commitPolyG₂ (honestSRS g₀ g₁ t α) f = (μ * f.eval α) • g₁ := by
    rw [commitPolyG₂_honestSRS g₀ g₁ α (by omega), smul_smul]
  have hvk' : μ • commitPolyG₂ (honestSRS g₀ g₁ t α) (Polynomial.X * f) =
      α • ((μ * f.eval α) • g₁) := by
    rw [commitPolyG₂_honestSRS g₀ g₁ α hXdeg, eval_mul, eval_X, smul_smul, smul_smul]
    congr 1; ring
  rw [hg₀', hg₁', hvk'] at hver
  obtain ⟨hαm, hσ⟩ := wbbVerify_eq_wbbSign (pair_rebased_ne_zero he hc)
    (pair_left_injective_rebased hinj hc) hver
  have hqev : (quotPoly f (-mStar)).eval α * (α + mStar) = f.eval α - f.eval (-mStar) := by
    simpa [sub_neg_eq_add] using eval_quotPoly_mul f (-mStar) α
  refine ⟨hαm, ?_⟩
  simp only [hσ, wbbSign,
    commitPoly_honestSRS g₀ g₁ α (natDegree_quotPoly_le (-mStar) hfdeg),
    smul_smul, ← sub_smul]
  congr 1
  apply mul_right_cancel₀ hαm
  apply mul_left_cancel₀ hrem
  calc f.eval (-mStar) *
        ((f.eval (-mStar))⁻¹ *
          (μ⁻¹ * ((α + mStar)⁻¹ * (μ * f.eval α)) -
            (quotPoly f (-mStar)).eval α) * (α + mStar))
      = (f.eval (-mStar) * (f.eval (-mStar))⁻¹) *
          ((μ⁻¹ * μ) * ((α + mStar)⁻¹ * (α + mStar)) * f.eval α -
            (quotPoly f (-mStar)).eval α * (α + mStar)) := by ring
    _ = 1 * (1 * 1 * f.eval α - (f.eval α - f.eval (-mStar))) := by
        rw [mul_inv_cancel₀ hrem, inv_mul_cancel₀ hμ, inv_mul_cancel₀ hαm, hqev]
    _ = f.eval (-mStar) * ((α + mStar)⁻¹ * (α + mStar)) := by
        rw [inv_mul_cancel₀ hαm]; ring

/-- **Exact algebraic `t`-SDH extraction for Weak Boneh–Boyen** (BB04 §3, Lemma 3.1 / BB08 §3):
from any valid forgery `(m*, σ*)` with `m* ∉ S` under re-based generators
`(wbbSimG₀ srs S μ, wbbSimG₁ srs S μ, wbbSimVK srs S μ)` (where `μ ≠ 0` and
`∀ m ∈ S, α + m ≠ 0`), `wbbExtractSDH` extracts an exact `KZG.IsSDHSolution g₀ α`. -/
theorem wbb_extract_tSDH {F G₀ : Type} [Field F] [AddCommGroup G₀] [Module F G₀]
    {G₁ GT : Type*} [AddCommGroup G₁] [Module F G₁] [AddCommGroup GT] [Module F GT]
    (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    {t : ℕ} (α : F) {S : Finset F} (hS : S.card ≤ t)
    (hnoRoot : ∀ m ∈ S, α + m ≠ 0) {μ : F} (hμ : μ ≠ 0)
    {mStar : F} (hfresh : mStar ∉ S) {σStar : G₀}
    (hver : wbbVerify e (wbbSimG₀ (honestSRS g₀ g₁ t α) S μ)
      (wbbSimG₁ (honestSRS g₀ g₁ t α) S μ)
      (wbbSimVK (honestSRS g₀ g₁ t α) S μ) mStar σStar) :
    IsSDHSolution g₀ α (wbbExtractSDH (honestSRS g₀ g₁ t α) S μ mStar σStar) :=
  wbb_extract_tSDH_of_poly e g₀ g₁ he hinj α (by rwa [natDegree_wbbPoly])
    (eval_wbbPoly_ne_zero hnoRoot) hμ (eval_wbbPoly_neg_ne_zero hfresh) hver

end WBBPolyAndExtraction

/-! ## Zero-Loss sEUF-wCMA Reduction to `t`-SDH -/

section AlgebraicWcmaGame

variable {F G₀ G₁ GT : Type} [Field F] [Fintype F] [DecidableEq F]
variable [AddCommGroup G₀] [Module F G₀]
variable [AddCommGroup G₁] [Module F G₁]
variable [AddCommGroup GT] [Module F GT]

/-- A two-stage weak chosen-message-attack (wCMA) forger against Weak Boneh–Boyen:
`commit` outputs a list of messages and internal state *before* seeing the public key, and `forge`
receives the re-randomized public key `(g₀', g₁', vk)` together with signatures on all committed
messages and outputs a candidate forgery `(m*, σ*)`. -/
structure WBBWcmaForger (F G₀ G₁ State : Type) where
  /-- Stage 1: commit to the message list `ms` and private state prior to seeing the public key. -/
  commit : ProbComp (List F × State)
  /-- Stage 2: given `(g₀', g₁', vk)`, the list of signatures on `ms`, and state, forge. -/
  forge : G₀ × G₁ × G₁ → List G₀ → State → ProbComp (F × G₀)

/-- Strong existential unforgeability game under weak chosen-message attack (`sEUF-wCMA`) for
Weak Boneh–Boyen (BB04 §3 / BB08 §3), with exact uniform generator re-basing `γ ←$ Fˣ` and
secret key `x ←$ F`. Enforces `ms.length ≤ t` and strong freshness `(m*, σ*) ∉ ms.zip sigs`. -/
noncomputable def wbbWcmaGame (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (t : ℕ)
    {State : Type} (A : WBBWcmaForger F G₀ G₁ State) : Game := do
  let (ms, st) ← ProbComp.eval A.commit
  let γ ← PMF.uniformOfFintype Fˣ
  let x ← PMF.uniformOfFintype F
  let g₀' := (γ : F) • g₀
  let g₁' := (γ : F) • g₁
  let vk := x • g₁'
  let sigs := ms.map (wbbSign g₀' x)
  let (mStar, σStar) ← ProbComp.eval (A.forge (g₀', g₁', vk) sigs st)
  letI := Classical.propDecidable
  return decide (ms.length ≤ t ∧ wbbVerify e g₀' g₁' vk mStar σStar ∧
    (mStar, σStar) ∉ ms.zip sigs)

/-- Existential unforgeability game under weak chosen-message attack (`EUF-wCMA`) for Weak
Boneh–Boyen: as `wbbWcmaGame`, requiring message freshness `m* ∉ ms`. -/
noncomputable def wbbEufWcmaGame (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁) (t : ℕ)
    {State : Type} (A : WBBWcmaForger F G₀ G₁ State) : Game := do
  let (ms, st) ← ProbComp.eval A.commit
  let γ ← PMF.uniformOfFintype Fˣ
  let x ← PMF.uniformOfFintype F
  let g₀' := (γ : F) • g₀
  let g₁' := (γ : F) • g₁
  let vk := x • g₁'
  let sigs := ms.map (wbbSign g₀' x)
  let (mStar, σStar) ← ProbComp.eval (A.forge (g₀', g₁', vk) sigs st)
  letI := Classical.propDecidable
  return decide (ms.length ≤ t ∧ wbbVerify e g₀' g₁' vk mStar σStar ∧ mStar ∉ ms)

/-- Fixed-field algebraic `t`-SDH game: draws uniform `α ←$ F`, passes `honestSRS g₀ g₁ t α` to
`B`, and accepts iff `B` outputs `IsSDHSolution g₀ α sol`. -/
@[expose] noncomputable def algTSDHGame (g₀ : G₀) (g₁ : G₁) (t : ℕ)
    (B : SRS G₀ G₁ t → PMF (F × G₀)) : Game := do
  let α ← PMF.uniformOfFintype F
  let sol ← B (honestSRS g₀ g₁ t α)
  letI := Classical.propDecidable
  return decide (IsSDHSolution g₀ α sol)

/-- Exact zero-loss reduction turning any `WBBWcmaForger` into an algebraic `t`-SDH solver
using only `srs` (without knowing `α`). -/
noncomputable def wbbWcmaToTSDH [DecidableEq G₁] (t : ℕ) {State : Type}
    (A : WBBWcmaForger F G₀ G₁ State) (srs : SRS G₀ G₁ t) : PMF (F × G₀) := do
  let (ms, st) ← ProbComp.eval A.commit
  match ms.find? fun m => decide (srs.powersG₂ 1 + m • srs.powersG₂ 0 = 0) with
  | some m => return (1 + m, srs.powersG₁ 0)
  | none =>
    let μ ← PMF.uniformOfFintype Fˣ
    let S := ms.toFinset
    let g₀' := wbbSimG₀ srs S (μ : F)
    let g₁' := wbbSimG₁ srs S (μ : F)
    let vk' := wbbSimVK srs S (μ : F)
    let sigs := ms.map (wbbSimSig srs S (μ : F))
    let (mStar, σStar) ← ProbComp.eval (A.forge (g₀', g₁', vk') sigs st)
    return wbbExtractSDH srs S (μ : F) mStar σStar

/-- Strong weak-CMA dominates existential weak-CMA (`EUF-wCMA ≤ sEUF-wCMA`). -/
theorem succProbability_wbbEufWcmaGame_le_wbbWcmaGame (e : G₀ →ₗ[F] G₁ →ₗ[F] GT)
    (g₀ : G₀) (g₁ : G₁) (t : ℕ) {State : Type} (A : WBBWcmaForger F G₀ G₁ State) :
    Game.succProbability (wbbEufWcmaGame e g₀ g₁ t A) ≤
      Game.succProbability (wbbWcmaGame e g₀ g₁ t A) := by
  refine Game.succProbability_mono ?_
  unfold wbbEufWcmaGame wbbWcmaGame
  refine PMF.bind_apply_mono_on_support _ true fun ⟨ms, st⟩ _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun γ _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun x _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun ⟨mStar, σStar⟩ _ => ?_
  classical
  simp only [pure, PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
  split_ifs with h₁ h₂
  · exact le_rfl
  · refine (h₂ ⟨h₁.1, h₁.2.1, fun hmem => h₁.2.2 ?_⟩).elim
    exact (List.of_mem_zip hmem).1
  · exact zero_le
  · exact le_rfl

/-- **Exact zero-loss `sEUF-wCMA` reduction for Weak Boneh–Boyen** (BB04 §3, Theorem 2 / BB08 §3):
for every (even unbounded) two-stage weak-CMA forger `A`, its strong weak-CMA success probability
is bounded above by `wbbWcmaToTSDH t A`'s `t`-SDH success probability with **zero additive or
multiplicative loss**. -/
theorem succProbability_wbbWcmaGame_le_tSDH [DecidableEq G₁]
    (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    (t : ℕ) {State : Type} (A : WBBWcmaForger F G₀ G₁ State) :
    Game.succProbability (wbbWcmaGame e g₀ g₁ t A) ≤
      Game.succProbability (algTSDHGame g₀ g₁ t (wbbWcmaToTSDH t A)) := by
  have hg₁ : g₁ ≠ 0 := fun h => he (by simp [h])
  refine Game.succProbability_mono ?_
  have hrhs : algTSDHGame g₀ g₁ t (wbbWcmaToTSDH t A) =
      (ProbComp.eval A.commit).bind fun ⟨ms, st⟩ =>
        (PMF.uniformOfFintype F).bind fun α =>
          let srs := honestSRS g₀ g₁ t α
          match ms.find? fun m => decide (srs.powersG₂ 1 + m • srs.powersG₂ 0 = 0) with
          | some m =>
            letI := Classical.propDecidable
            PMF.pure (decide (IsSDHSolution g₀ α (1 + m, srs.powersG₁ 0)))
          | none =>
            (PMF.uniformOfFintype Fˣ).bind fun μ =>
              let S := ms.toFinset
              let g₀' := wbbSimG₀ srs S (μ : F)
              let g₁' := wbbSimG₁ srs S (μ : F)
              let vk' := wbbSimVK srs S (μ : F)
              let sigs := ms.map (wbbSimSig srs S (μ : F))
              (ProbComp.eval (A.forge (g₀', g₁', vk') sigs st)).bind fun ⟨mStar, σStar⟩ =>
                letI := Classical.propDecidable
                PMF.pure (decide (IsSDHSolution g₀ α
                  (wbbExtractSDH srs S (μ : F) mStar σStar))) := by
    unfold algTSDHGame wbbWcmaToTSDH
    simp only [bind, PMF.bind_bind]
    rw [PMF.bind_comm]
    congr 1; funext ⟨ms, st⟩
    congr 1; funext α
    dsimp only
    cases ms.find? fun m =>
        decide ((honestSRS g₀ g₁ t α).powersG₂ 1 + m • (honestSRS g₀ g₁ t α).powersG₂ 0 = 0) with
    | some m => simp only [pure, PMF.pure_bind]
    | none => simp only [pure, PMF.bind_bind, PMF.pure_bind]
  have hlhs : wbbWcmaGame e g₀ g₁ t A =
      (ProbComp.eval A.commit).bind fun ⟨ms, st⟩ =>
        (PMF.uniformOfFintype F).bind fun α =>
          (PMF.uniformOfFintype Fˣ).bind fun γ =>
            let g₀' := (γ : F) • g₀
            let g₁' := (γ : F) • g₁
            let vk := α • g₁'
            let sigs := ms.map (wbbSign g₀' α)
            (ProbComp.eval (A.forge (g₀', g₁', vk) sigs st)).bind fun ⟨mStar, σStar⟩ =>
              letI := Classical.propDecidable
              PMF.pure (decide (ms.length ≤ t ∧ wbbVerify e g₀' g₁' vk mStar σStar ∧
                (mStar, σStar) ∉ ms.zip sigs)) := by
    unfold wbbWcmaGame
    congr 1; funext ⟨ms, st⟩
    exact PMF.bind_comm _ _ _
  rw [hlhs, hrhs]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨ms, st⟩ _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  set srs := honestSRS g₀ g₁ t α
  dsimp only
  cases hfind : ms.find? fun m => decide (srs.powersG₂ 1 + m • srs.powersG₂ 0 = 0) with
  | some m =>
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq, srs, honestSRS_root_iff hg₁] at hpred
    have hsol : IsSDHSolution g₀ α (1 + m, srs.powersG₁ 0) := by
      simpa [srs] using wbb_extract_tSDH_of_root g₀ hpred
    classical
    simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq, hsol, ↓reduceIte]
    exact PMF.coe_le_one _ true
  | none =>
    have hnoRoot : ∀ m ∈ ms.toFinset, α + m ≠ 0 := by
      intro m hm
      have hml : m ∈ ms := List.mem_toFinset.mp hm
      have hnp := List.find?_eq_none.mp hfind m hml
      rw [decide_eq_true_eq] at hnp
      exact fun h0 => hnp ((honestSRS_root_iff (t := t) (g₀ := g₀) hg₁ α m).mpr h0)
    by_cases hlen : ms.length ≤ t
    · have hS : ms.toFinset.card ≤ t := (List.toFinset_card_le ms).trans hlen
      have hfα : (wbbPoly ms.toFinset).eval α ≠ 0 := eval_wbbPoly_ne_zero hnoRoot
      let u : Fˣ := Units.mk0 ((wbbPoly ms.toFinset).eval α) hfα
      have hbij :
          (PMF.uniformOfFintype Fˣ).bind (fun γ =>
            let g₀' := (γ : F) • g₀
            let g₁' := (γ : F) • g₁
            let vk := α • g₁'
            let sigs := ms.map (wbbSign g₀' α)
            (ProbComp.eval (A.forge (g₀', g₁', vk) sigs st)).bind fun ⟨mStar, σStar⟩ =>
              letI := Classical.propDecidable
              PMF.pure (decide (ms.length ≤ t ∧ wbbVerify e g₀' g₁' vk mStar σStar ∧
                (mStar, σStar) ∉ ms.zip sigs))) =
          (PMF.uniformOfFintype Fˣ).bind (fun μ =>
            let g₀' := ((μ * u : Fˣ) : F) • g₀
            let g₁' := ((μ * u : Fˣ) : F) • g₁
            let vk := α • g₁'
            let sigs := ms.map (wbbSign g₀' α)
            (ProbComp.eval (A.forge (g₀', g₁', vk) sigs st)).bind fun ⟨mStar, σStar⟩ =>
              letI := Classical.propDecidable
              PMF.pure (decide (ms.length ≤ t ∧ wbbVerify e g₀' g₁' vk mStar σStar ∧
                (mStar, σStar) ∉ ms.zip sigs))) :=
        (Cslib.Probability.PMF.uniformOfFintype_bind_equiv (Equiv.mulRight u) _).symm
      rw [hbij]
      refine PMF.bind_apply_mono_on_support _ true fun μ _ => ?_
      have hg₀ : ((μ * u : Fˣ) : F) • g₀ = wbbSimG₀ srs ms.toFinset (μ : F) := by
        simp [srs, u, wbbSimG₀_honestSRS g₀ g₁ α hS (μ : F)]
      have hg₁' : ((μ * u : Fˣ) : F) • g₁ = wbbSimG₁ srs ms.toFinset (μ : F) := by
        simp [srs, u, wbbSimG₁_honestSRS g₀ g₁ α hS (μ : F)]
      have hvk : α • wbbSimG₁ srs ms.toFinset (μ : F) = wbbSimVK srs ms.toFinset (μ : F) :=
        (wbbSimVK_honestSRS g₀ g₁ α hS (μ : F)).symm
      have hsigs : ms.map (wbbSign (wbbSimG₀ srs ms.toFinset (μ : F)) α) =
          ms.map (wbbSimSig srs ms.toFinset (μ : F)) := by
        refine List.map_congr_left fun m hm => ?_
        have hmf : m ∈ ms.toFinset := List.mem_toFinset.mpr hm
        exact (wbbSimSig_honestSRS g₀ g₁ α hS (μ : F) hmf (hnoRoot m hmf)).symm
      simp only [hg₀, hg₁', hvk, hsigs]
      refine PMF.bind_apply_mono_on_support _ true fun ⟨mStar, σStar⟩ _ => ?_
      classical
      simp only [PMF.pure_apply, eq_comm (a := true), decide_eq_true_eq]
      split_ifs with h₁ h₂
      · exact le_rfl
      · exfalso
        apply h₂
        have hfresh : mStar ∉ ms.toFinset := by
          intro hmem
          have hml : mStar ∈ ms := List.mem_toFinset.mp hmem
          have hc : (μ : F) * (wbbPoly ms.toFinset).eval α ≠ 0 :=
            mul_ne_zero μ.ne_zero hfα
          have hσeq : σStar = wbbSign (((μ * u : Fˣ) : F) • g₀) α mStar :=
            (wbbVerify_eq_wbbSign (pair_rebased_ne_zero he hc)
              (pair_left_injective_rebased hinj hc) (by simpa [u] using h₁.2.1)).2
          apply h₁.2.2
          rw [hσeq]
          exact List.mem_iff_getElem.mpr (by
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hml
            exact ⟨i, by simp [hi], by simp⟩)
        have hver' : wbbVerify e (wbbSimG₀ srs ms.toFinset (μ : F))
            (wbbSimG₁ srs ms.toFinset (μ : F)) (wbbSimVK srs ms.toFinset (μ : F)) mStar σStar := by
          simpa only [hg₀, hg₁', hvk] using h₁.2.1
        exact wbb_extract_tSDH e g₀ g₁ he hinj α hS hnoRoot μ.ne_zero hfresh hver'
      · exact zero_le
      · exact le_rfl
    · have hzero :
          ((PMF.uniformOfFintype Fˣ).bind fun γ =>
            let g₀' := (γ : F) • g₀
            let g₁' := (γ : F) • g₁
            let vk := α • g₁'
            let sigs := ms.map (wbbSign g₀' α)
            (ProbComp.eval (A.forge (g₀', g₁', vk) sigs st)).bind fun ⟨mStar, σStar⟩ =>
              letI := Classical.propDecidable
              PMF.pure (decide (ms.length ≤ t ∧ wbbVerify e g₀' g₁' vk mStar σStar ∧
                (mStar, σStar) ∉ ms.zip sigs))) true = 0 := by
        simp [hlen]
      rw [hzero]
      exact zero_le

/-- **Exact zero-loss `EUF-wCMA` reduction for Weak Boneh–Boyen**. -/
theorem succProbability_wbbEufWcmaGame_le_tSDH [DecidableEq G₁]
    (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₀ : G₀) (g₁ : G₁)
    (he : e g₀ g₁ ≠ 0) (hinj : Function.Injective fun σ => e σ g₁)
    (t : ℕ) {State : Type} (A : WBBWcmaForger F G₀ G₁ State) :
    Game.succProbability (wbbEufWcmaGame e g₀ g₁ t A) ≤
      Game.succProbability (algTSDHGame g₀ g₁ t (wbbWcmaToTSDH t A)) :=
  (succProbability_wbbEufWcmaGame_le_wbbWcmaGame e g₀ g₁ t A).trans
    (succProbability_wbbWcmaGame_le_tSDH e g₀ g₁ he hinj t A)

end AlgebraicWcmaGame


/-! ## Concrete `ZMod 11` Non-Vacuity Examples (`wBB`) -/

section ConcreteWBBExamples

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Algebraic non-vacuity example for Weak Boneh–Boyen over `ZMod 11` with self-pairing
`LinearMap.mul (ZMod 11) (ZMod 11)`, `g₀ = 1`, `g₁ = 1`, `t = 3`, `α = 5`, committed query set
`S = {1, 2}`, re-basing unit `μ = 3`, and fresh forgery `m* = 4`: jointly exercises
`wbbVerify_sign`, `wbbVerify_unique`, simulated signatures `wbbSimSig_honestSRS`, root extraction
`wbb_extract_tSDH_of_root`, and exact `t`-SDH extraction `wbb_extract_tSDH`. -/
example :
    let e := LinearMap.mul (ZMod 11) (ZMod 11)
    let srs := honestSRS (1 : ZMod 11) (1 : ZMod 11) 3 (5 : ZMod 11)
    let S : Finset (ZMod 11) := {1, 2}
    let g₀' : ZMod 11 := wbbSimG₀ srs S (3 : ZMod 11)
    let σStar : ZMod 11 := wbbSign g₀' (5 : ZMod 11) (4 : ZMod 11)
    wbbVerify e 1 1 ((5 : ZMod 11) • 1) (4 : ZMod 11)
        (wbbSign (1 : ZMod 11) (5 : ZMod 11) (4 : ZMod 11)) ∧
      (∀ σ₁ σ₂ : ZMod 11, wbbVerify e 1 1 ((5 : ZMod 11) • 1) (4 : ZMod 11) σ₁ →
        wbbVerify e 1 1 ((5 : ZMod 11) • 1) (4 : ZMod 11) σ₂ → σ₁ = σ₂) ∧
      wbbSimSig srs S (3 : ZMod 11) (1 : ZMod 11) = wbbSign g₀' (5 : ZMod 11) (1 : ZMod 11) ∧
      IsSDHSolution (1 : ZMod 11) (5 : ZMod 11) (1 + 6, 1) ∧
      IsSDHSolution (1 : ZMod 11) (5 : ZMod 11)
        (wbbExtractSDH (F := ZMod 11) srs S 3 4 σStar) := by
  intro e srs S g₀' σStar
  have he : e 1 1 ≠ 0 := by decide
  have hinj : Function.Injective fun σ : ZMod 11 => e σ 1 := fun a b h => by
    dsimp only at h; simpa [e] using h
  have hS : S.card ≤ 3 := by decide
  have hnoRoot : ∀ m ∈ S, (5 : ZMod 11) + m ≠ 0 := by decide
  have hvk : wbbSimVK srs S (3 : ZMod 11) = (5 : ZMod 11) • wbbSimG₁ srs S (3 : ZMod 11) :=
    wbbSimVK_honestSRS 1 1 5 hS (3 : ZMod 11)
  have hver : wbbVerify e g₀' (wbbSimG₁ srs S (3 : ZMod 11))
      (wbbSimVK srs S (3 : ZMod 11)) (4 : ZMod 11) σStar := by
    rw [hvk]
    exact wbbVerify_sign e g₀' (wbbSimG₁ srs S (3 : ZMod 11)) (5 : ZMod 11) (4 : ZMod 11)
      (by decide)
  exact ⟨wbbVerify_sign e 1 1 (5 : ZMod 11) (4 : ZMod 11) (by decide),
    fun σ₁ σ₂ h₁ h₂ => wbbVerify_unique he hinj h₁ h₂,
    wbbSimSig_honestSRS 1 1 5 hS (3 : ZMod 11) (by decide) (by decide),
    wbb_extract_tSDH_of_root (1 : ZMod 11) (α := 5) (m := 6) (by decide),
    wbb_extract_tSDH e 1 1 he hinj (5 : ZMod 11) hS hnoRoot (by decide) (by decide) hver⟩

end ConcreteWBBExamples

end PaperLib.InformationTheory.Cryptography.Signature.BonehBoyen
