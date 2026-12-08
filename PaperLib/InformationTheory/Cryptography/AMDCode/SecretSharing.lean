/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import PaperLib.InformationTheory.Cryptography.AMDCode.Basic

import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Sources
import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Product
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Cheater-Detecting and Honest-Majority Robust Secret Sharing via AMD Codes

Generic compiler upgrading any additive linear secret sharing scheme (including Shamir threshold
secret sharing, arbitrary `MonotoneSpanProgram` linear secret sharing schemes, and upstream
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme`s with additive reconstruction) with a strong
AMD code into a cheater-detecting secret sharing scheme against randomized static-corruption,
share-dependent (non-rushing) adversaries, together with honest-majority (`2t < n`) robust Shamir
reconstruction (Cramer–Dodis–Fehr–Padró–Wichs, EUROCRYPT 2008, Theorems 3–4), proved under
standard Lean axioms.

The adversary corrupts a fixed coalition `I` chosen before sharing (static corruption), sees only
`I`'s shares, and outputs replacement shares for `I` as a randomized function of them
(share-dependent), without seeing any honest party's share first (non-rushing); honest parties'
shares are left unchanged.

All public declarations live in `PaperLib.InformationTheory.Cryptography.AMDCode`.

## Main declarations

- `PaperLib.InformationTheory.Cryptography.AMDCode.tamperShares`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.linearAMD_view_indist_core`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.linearAMD_tamperedJointDist_eq`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.linearAMD_cheaterDetecting_core`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.linearAMD_cheaterDetecting_nonBot_core`:
  abstract LSSS + AMD compiler proving perfect privacy, the joint shift/decoding factorization,
  cheater detection against randomized static-corruption, share-dependent (non-rushing)
  coalitions `I` (whether or not `I ⊆ A`), and the strict non-`⊥` refinement.
- `PaperLib.InformationTheory.Cryptography.AMDCode.shamirAMDShareDist`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.shamirAMDReconstruct`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.shamirAMD_correct`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.shamirAMD_view_indist`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.shamirAMD_cheaterDetecting`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.shamirCdfpwAMD_cheaterDetecting`:
  Shamir + AMD cheater-detecting secret sharing and CDFPW specialization.
- `PaperLib.InformationTheory.Cryptography.AMDCode.linearReconstruct_add`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.linearView_pi_eq_of_not_accepts`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.mspAMDShareDist`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.mspAMDReconstruct`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.mspAMD_correct`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.mspAMD_view_indist`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.mspAMD_cheaterDetecting`:
  general `MonotoneSpanProgram` + AMD cheater-detecting secret sharing.
- `PaperLib.InformationTheory.Cryptography.AMDCode.accessSchemeAMD_view_indist`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.accessSchemeAMD_cheaterDetecting`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.accessSchemeAMD_cheaterDetecting_nonBot`:
  bridge to upstream source-class `AccessScheme`s.
- `PaperLib.InformationTheory.Cryptography.AMDCode.robustShamirReconstructUnique`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.robustShamirReconstructUnique_honest`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.robustShamirReconstructUnique_honest_on_support`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.robustShamir_wrong_secret_immune`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.robustShamir_security_exact`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.robustShamir_security_sharp`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.robustShamir_security`,
  `PaperLib.InformationTheory.Cryptography.AMDCode.robustShamirCdfpw_security_sharp`:
  order-independent honest-majority (`2t < n`) robust Shamir reconstruction with honest
  correctness, deterministic wrong-secret immunity, and the 3-tier sharp union bound
  `(n.choose (t + 1) - (n - |I|).choose (t + 1)) * δ ≤
  (n.choose (t + 1) - (n - t).choose (t + 1)) * δ ≤ n.choose (t + 1) * δ`.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.AMDCode

open scoped BigOperators ENNReal
open Cslib.Probability
open Cslib.Probability.PMF
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Circuits

/-! ### 1. Generic LSSS + AMD Cheater-Detecting Core -/

/-- Replace coalition `I`'s shares in a full share profile `σ` with forged shares `v'`. -/
def tamperShares {Party : Type*} [DecidableEq Party] {Share : Party → Type*}
    (I : Finset Party) (σ : (i : Party) → Share i)
    (v' : (i : I) → Share i.1) (i : Party) : Share i :=
  if hi : i ∈ I then v' ⟨i, hi⟩ else σ i

/-- Additive share offset induced by replacing `v` on `I` with `v'`, extended by `0` outside `I`. -/
def shareOffset {Party : Type*} [DecidableEq Party] {Share : Party → Type*}
    [∀ i, AddCommGroup (Share i)]
    (I : Finset Party) (v v' : (i : I) → Share i.1) (i : Party) : Share i :=
  if hi : i ∈ I then v' ⟨i, hi⟩ - v ⟨i, hi⟩ else 0

/-- Tampering `σ` on `I` equals adding `shareOffset I (σ|_I) v'` pointwise. -/
theorem tamperShares_eq_add_shareOffset {Party : Type*} [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (I : Finset Party) (σ : (i : Party) → Share i) (v' : (i : I) → Share i.1) :
    tamperShares I σ v' = fun i => σ i + shareOffset I (fun j : I => σ j.1) v' i := by
  ext i
  by_cases hi : i ∈ I <;> simp [tamperShares, shareOffset, hi]

/-- Tampering on `I` leaves every party outside `I` unmodified. -/
theorem tamperShares_eq_of_notMem {Party : Type*} [DecidableEq Party] {Share : Party → Type*}
    (I : Finset Party) (σ : (i : Party) → Share i) (v' : (i : I) → Share i.1)
    {i : Party} (hi : i ∉ I) :
    tamperShares I σ v' i = σ i := by
  simp [tamperShares, hi]

/-- **Generic LSSS + AMD Perfect Privacy:** if unauthorized coalition `I`'s share view is
independent of the codeword `c`, then the compiled LSSS + AMD view is independent of `s`. -/
theorem linearAMD_view_indist_core
    {S G Rand Party : Type*} [AddCommGroup G] {Share : Party → Type*}
    (C : AMDCode S G) (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (I : Finset Party)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.1) =
        randDist.map (fun r (i : I) => share r 0 i.1))
    (s₀ s₁ : S) :
    ((C.encode s₀).bind fun c => randDist.map fun r => share r c).map (fun σ (i : I) => σ i.1) =
      ((C.encode s₁).bind fun c => randDist.map fun r => share r c).map
        (fun σ (i : I) => σ i.1) := by
  have hside : ∀ s : S,
      ((C.encode s).bind fun c => randDist.map fun r => share r c).map (fun σ (i : I) => σ i.1) =
        randDist.map (fun r (i : I) => share r 0 i.1) := by
    intro s
    rw [PMF.map_bind]
    have hfun : (fun c : G => (randDist.map fun r => share r c).map (fun σ (i : I) => σ i.1)) =
        fun _ => randDist.map (fun r (i : I) => share r 0 i.1) := by
      funext c
      rw [PMF.map_comp]
      exact hpriv c
    rw [hfun, PMF.bind_const]
  rw [hside s₀, hside s₁]

/-- **Joint-distribution factorization of LSSS + AMD tampering:** for an additive
reconstruction `reconstruct A`, a coalition `I` whose view is codeword-independent, and a
static-corruption, share-dependent (non-rushing) adversary `adv` on `I`, the joint law of the
induced codeword shift `Δ` and the tampered decoding factors as: sample `I`'s view `v` of a
sharing of `0`, sample `v' ← adv v`, then independently sample `c ← C.encode s` and output
`(Δ v v', C.decode (c + Δ v v'))`. -/
theorem linearAMD_tamperedJointDist_eq
    {S G Rand Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (C : AMDCode S G) (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (reconstruct : (A : Finset Party) → ((i : A) → Share i.1) → G)
    (A I : Finset Party)
    (hadd : ∀ v₁ v₂, reconstruct A (v₁ + v₂) = reconstruct A v₁ + reconstruct A v₂)
    (hrec : ∀ r c, reconstruct A (fun i : A => share r c i.1) = c)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.1) =
        randDist.map (fun r (i : I) => share r 0 i.1))
    (s : S)
    (adv : ((i : I) → Share i.1) → PMF ((i : I) → Share i.1)) :
    ((C.encode s).bind fun c => randDist.bind fun r =>
      (adv (fun j : I => share r c j.1)).map fun v' =>
        (reconstruct A (fun i : A => shareOffset I (fun j : I => share r c j.1) v' i.1),
          C.decode (reconstruct A (fun i : A =>
            tamperShares I (share r c) v' i.1)))) =
      (randDist.map (fun r (j : I) => share r 0 j.1)).bind fun v =>
        (adv v).bind fun v' =>
          (C.encode s).map fun c =>
            (reconstruct A (fun i : A => shareOffset I v v' i.1),
              C.decode (c + reconstruct A (fun i : A => shareOffset I v v' i.1))) := by
  let Δ : ((i : I) → Share i.1) → ((i : I) → Share i.1) → G :=
    fun v v' => reconstruct A (fun i : A => shareOffset I v v' i.1)
  have hshift : ∀ (c : G) (r : Rand) (v' : (i : I) → Share i.1),
      reconstruct A (fun i : A => tamperShares I (share r c) v' i.1) =
        c + Δ (fun j : I => share r c j.1) v' := by
    intro c r v'
    have hfun : (fun i : A => tamperShares I (share r c) v' i.1) =
        (fun i : A => share r c i.1) +
          (fun i : A => shareOffset I (fun j : I => share r c j.1) v' i.1) := by
      ext i
      exact congrFun (tamperShares_eq_add_shareOffset I (share r c) v') i.1
    rw [hfun, hadd, hrec]
  change ((C.encode s).bind fun c => randDist.bind fun r =>
      (adv (fun j : I => share r c j.1)).map fun v' =>
        (Δ (fun j : I => share r c j.1) v',
          C.decode (reconstruct A (fun i : A =>
            tamperShares I (share r c) v' i.1)))) =
      (randDist.map (fun r (j : I) => share r 0 j.1)).bind fun v =>
        (adv v).bind fun v' =>
          (C.encode s).map fun c => (Δ v v', C.decode (c + Δ v v'))
  have hinner : ∀ c : G,
      (randDist.bind fun r =>
          (adv (fun j : I => share r c j.1)).map fun v' =>
            (Δ (fun j : I => share r c j.1) v',
              C.decode (reconstruct A (fun i : A =>
                tamperShares I (share r c) v' i.1)))) =
        (randDist.map (fun r (j : I) => share r 0 j.1)).bind fun v =>
          (adv v).map fun v' => (Δ v v', C.decode (c + Δ v v')) := by
    intro c
    have heq :
        (randDist.bind fun r =>
            (adv (fun j : I => share r c j.1)).map fun v' =>
              (Δ (fun j : I => share r c j.1) v',
                C.decode (reconstruct A (fun i : A =>
                  tamperShares I (share r c) v' i.1)))) =
          (randDist.map (fun r (j : I) => share r c j.1)).bind fun v =>
            (adv v).map fun v' => (Δ v v', C.decode (c + Δ v v')) := by
      rw [PMF.bind_map]
      congr 1
      funext r
      congr 1
      funext v'
      rw [hshift]
    rw [heq, hpriv c]
  simp_rw [hinner]
  rw [PMF.bind_comm]
  congr 1
  funext v
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm]

/-- **Generic LSSS + Strong AMD Cheater Detection (CDFPW Thm. 3):** for any additive
reconstruction `reconstruct A`, unauthorized coalition `I` with codeword-independent view
distribution (not necessarily uniform, and not requiring `I ⊆ A`), strong `δ`-AMD code `C`,
secret `s`, and randomized static-corruption, share-dependent (non-rushing) adversary `adv`
observing only `I`'s shares, the tampered reconstruction outputs a forged secret with
probability at most `δ`. -/
theorem linearAMD_cheaterDetecting_core
    {S G Rand Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (C : AMDCode S G) {δ : ℝ≥0∞} (hC : C.IsStrongAMD δ)
    (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (reconstruct : (A : Finset Party) → ((i : A) → Share i.1) → G)
    (A I : Finset Party)
    (hadd : ∀ v₁ v₂, reconstruct A (v₁ + v₂) = reconstruct A v₁ + reconstruct A v₂)
    (hrec : ∀ r c, reconstruct A (fun i : A => share r c i.1) = c)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.1) =
        randDist.map (fun r (i : I) => share r 0 i.1))
    (s : S)
    (adv : ((i : I) → Share i.1) → PMF ((i : I) → Share i.1)) :
    ((C.encode s).bind fun c => randDist.bind fun r =>
      (adv (fun j : I => share r c j.1)).map fun v' =>
        C.decode (reconstruct A (fun i : A =>
          tamperShares I (share r c) v' i.1))).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ := by
  have h := congrArg (PMF.map Prod.snd)
    (linearAMD_tamperedJointDist_eq C randDist share reconstruct A I hadd hrec hpriv s adv)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  rw [h]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun v => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun v' => ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact hC s _

/-- Deterministic-adversary corollary of `linearAMD_cheaterDetecting_core`. -/
theorem linearAMD_cheaterDetecting_det_core
    {S G Rand Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (C : AMDCode S G) {δ : ℝ≥0∞} (hC : C.IsStrongAMD δ)
    (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (reconstruct : (A : Finset Party) → ((i : A) → Share i.1) → G)
    (A I : Finset Party)
    (hadd : ∀ v₁ v₂, reconstruct A (v₁ + v₂) = reconstruct A v₁ + reconstruct A v₂)
    (hrec : ∀ r c, reconstruct A (fun i : A => share r c i.1) = c)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.1) =
        randDist.map (fun r (i : I) => share r 0 i.1))
    (s : S)
    (adv : ((i : I) → Share i.1) → ((i : I) → Share i.1)) :
    ((C.encode s).bind fun c => randDist.map fun r =>
      C.decode (reconstruct A (fun i : A =>
        tamperShares I (share r c) (adv (fun j : I => share r c j.1)) i.1))).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ := by
  have h := linearAMD_cheaterDetecting_core C hC randDist share reconstruct A I hadd hrec hpriv s
    (fun v => PMF.pure (adv v))
  simpa only [PMF.map, Function.comp_def, PMF.pure_bind] using h

/-- **Non-`⊥` Refinement of Generic Cheater Detection:** when `C` is strong non-`⊥` `δ`-AMD,
the joint probability that the induced codeword shift `Δ` is nonzero and decoding fails to
reject is at most `δ`. -/
theorem linearAMD_cheaterDetecting_nonBot_core
    {S G Rand Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (C : AMDCode S G) {δ : ℝ≥0∞} (hC : C.IsStrongAMDNonBot δ)
    (randDist : PMF Rand)
    (share : Rand → G → (i : Party) → Share i)
    (reconstruct : (A : Finset Party) → ((i : A) → Share i.1) → G)
    (A I : Finset Party)
    (hadd : ∀ v₁ v₂, reconstruct A (v₁ + v₂) = reconstruct A v₁ + reconstruct A v₂)
    (hrec : ∀ r c, reconstruct A (fun i : A => share r c i.1) = c)
    (hpriv : ∀ c : G,
      randDist.map (fun r (i : I) => share r c i.1) =
        randDist.map (fun r (i : I) => share r 0 i.1))
    (s : S)
    (adv : ((i : I) → Share i.1) → PMF ((i : I) → Share i.1)) :
    ((C.encode s).bind fun c => randDist.bind fun r =>
      (adv (fun j : I => share r c j.1)).map fun v' =>
        (reconstruct A (fun i : A => shareOffset I (fun j : I => share r c j.1) v' i.1),
          C.decode (reconstruct A (fun i : A =>
            tamperShares I (share r c) v' i.1)))).toOuterMeasure
      {p | p.1 ≠ 0 ∧ p.2 ≠ none} ≤ δ := by
  rw [linearAMD_tamperedJointDist_eq C randDist share reconstruct A I hadd hrec hpriv s adv]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun v => ?_
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun v' => ?_
  rw [PMF.toOuterMeasure_map_apply]
  set Δ : G := reconstruct A (fun i : A => shareOffset I v v' i.1)
  by_cases hΔ : Δ = 0
  · have hempty :
        (fun c : G => (Δ, C.decode (c + Δ))) ⁻¹' {p | p.1 ≠ 0 ∧ p.2 ≠ none} = ∅ := by
      ext c
      simp [hΔ]
    simp [hempty]
  · have hsub :
        (fun c : G => (Δ, C.decode (c + Δ))) ⁻¹' {p | p.1 ≠ 0 ∧ p.2 ≠ none} ⊆
          {c | C.decode (c + Δ) ≠ none} := fun _ hc => hc.2
    exact (MeasureTheory.measure_mono (μ := (C.encode s).toOuterMeasure) hsub).trans
      (hC s Δ hΔ)

/-! ### 2. Shamir + AMD Cheater-Detecting Secret Sharing -/

/-- Coordinatewise Shamir sharing of a codeword `c : κ → F`. -/
noncomputable def shamirVecShare {F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (r : κ → Shamir.Randomness params)
    (c : κ → F) (i : Party) (k : κ) : F :=
  Shamir.share params (r k) (c k) i

/-- Coordinatewise Shamir reconstruction from coalition `A`. -/
noncomputable def shamirVecReconstruct {F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (A : Finset Party)
    (v : A → κ → F) (k : κ) : F :=
  Shamir.reconstruct params A (fun i : A => v i k)

/-- Additivity of coordinatewise Shamir reconstruction. -/
theorem shamirVecReconstruct_add {F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (A : Finset Party) (v₁ v₂ : A → κ → F) :
    shamirVecReconstruct params A (v₁ + v₂) =
      shamirVecReconstruct params A v₁ + shamirVecReconstruct params A v₂ := by
  ext k
  exact Shamir.reconstruct_add params A (fun i : A => v₁ i k) (fun i : A => v₂ i k)

/-- Correctness of coordinatewise Shamir reconstruction on authorized coalitions. -/
theorem shamirVecReconstruct_share {F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) {A : Finset Party} (hA : Shamir.authorized params A)
    (r : κ → Shamir.Randomness params) (c : κ → F) :
    shamirVecReconstruct params A (fun i : A => shamirVecShare params r c i.1) = c := by
  ext k
  exact Shamir.reconstruct_share_eq_secret params (r k) (c k) hA

/-- Shamir + AMD share distribution for secret `s : S`. -/
noncomputable def shamirAMDShareDist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) (s : S) :
    PMF (Party → κ → F) :=
  (C.encode s).bind fun c =>
    (uniformOfFintype (κ → Shamir.Randomness params)).map fun r =>
      shamirVecShare params r c

/-- Shamir + AMD deterministic reconstruction on coalition `A`. -/
noncomputable def shamirAMDReconstruct {S F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (A : Finset Party) (v : A → κ → F) : Option S :=
  C.decode (shamirVecReconstruct params A v)

/-- **Correctness** of Shamir + AMD on any authorized coalition `A`. -/
theorem shamirAMD_correct {S F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    {A : Finset Party} (hA : Shamir.authorized params A)
    (s : S) {c : κ → F} (hc : c ∈ (C.encode s).support)
    (r : κ → Shamir.Randomness params) :
    shamirAMDReconstruct params C A (fun i : A => shamirVecShare params r c i.1) = some s := by
  rw [shamirAMDReconstruct, shamirVecReconstruct_share params hA r c]
  exact C.correct s c hc

/-- **Perfect Privacy** of Shamir + AMD for every unauthorized coalition `I` (`|I| ≤ t`). -/
theorem shamirAMD_view_indist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s₀ s₁ : S) :
    (shamirAMDShareDist params C s₀).map (fun σ (i : I) => σ i.1) =
      (shamirAMDShareDist params C s₁).map (fun σ (i : I) => σ i.1) := by
  classical
  unfold shamirAMDShareDist
  refine linearAMD_view_indist_core C (uniformOfFintype (κ → Shamir.Randomness params))
    (shamirVecShare params) I (fun c => ?_) s₀ s₁
  change (uniformOfFintype (κ → Shamir.Randomness params)).map
      (fun r (i : I) k => Shamir.share params (r k) (c k) i.1) =
    (uniformOfFintype (κ → Shamir.Randomness params)).map
      (fun r (i : I) k => Shamir.share params (r k) ((0 : κ → F) k) i.1)
  rw [Shamir.uniformOfFintype_map_restrict_share_pi params I hI c,
    Shamir.uniformOfFintype_map_restrict_share_pi params I hI 0]

/-- **Shamir + AMD Cheater Detection (CDFPW Thm. 3):** for any `δ`-strong AMD code `C`,
authorized `A`, unauthorized `I` (`|I| ≤ t`), and randomized static-corruption, share-dependent
(non-rushing) adversary `adv`, tampered reconstruction outputs a forged secret with probability
at most `δ`. -/
theorem shamirAMD_cheaterDetecting {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {A I : Finset Party} (hA : Shamir.authorized params A)
    (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) :
    ((C.encode s).bind fun c =>
      (uniformOfFintype (κ → Shamir.Randomness params)).bind fun r =>
        (adv (fun j : I => shamirVecShare params r c j.1)).map fun v' =>
          shamirAMDReconstruct params C A (fun i : A =>
            tamperShares I (shamirVecShare params r c) v' i.1)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ := by
  refine linearAMD_cheaterDetecting_core C hC
    (uniformOfFintype (κ → Shamir.Randomness params))
    (shamirVecShare params) (shamirVecReconstruct params) A I
    (shamirVecReconstruct_add params A)
    (shamirVecReconstruct_share params hA)
    (fun c => ?_) s adv
  change (uniformOfFintype (κ → Shamir.Randomness params)).map
      (fun r (i : I) k => Shamir.share params (r k) (c k) i.1) =
    (uniformOfFintype (κ → Shamir.Randomness params)).map
      (fun r (i : I) k => Shamir.share params (r k) ((0 : κ → F) k) i.1)
  rw [Shamir.uniformOfFintype_map_restrict_share_pi params I hI c,
    Shamir.uniformOfFintype_map_restrict_share_pi params I hI 0]

/-- Deterministic-adversary corollary of `shamirAMD_cheaterDetecting`. -/
theorem shamirAMD_cheaterDetecting_det {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {A I : Finset Party} (hA : Shamir.authorized params A)
    (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → (I → κ → F)) :
    ((C.encode s).bind fun c =>
      (uniformOfFintype (κ → Shamir.Randomness params)).map fun r =>
        shamirAMDReconstruct params C A (fun i : A =>
          tamperShares I (shamirVecShare params r c)
            (adv (fun j : I => shamirVecShare params r c j.1)) i.1)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ := by
  have h := shamirAMD_cheaterDetecting params C hC hA hI s (fun v => PMF.pure (adv v))
  simpa only [PMF.map, Function.comp_def, PMF.pure_bind] using h

/-- Concrete specialization: Shamir + `cdfpwVecAMD` achieves cheater-detection error at most
`(d + 1) / |F|` whenever `((d + 2 : ℕ) : F) ≠ 0`. -/
theorem shamirCdfpwAMD_cheaterDetecting {F Party : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0)
    {A I : Finset Party} (hA : Shamir.authorized params A)
    (hI : I.card ≤ params.threshold) (s : Fin d → F)
    (adv : (I → (Fin d ⊕ Unit ⊕ Unit) → F) → PMF (I → (Fin d ⊕ Unit ⊕ Unit) → F)) :
    ((cdfpwVecAMD F d |>.encode s).bind fun c =>
      (uniformOfFintype ((Fin d ⊕ Unit ⊕ Unit) → Shamir.Randomness params)).bind fun r =>
        (adv (fun j : I => shamirVecShare params r c j.1)).map fun v' =>
          shamirAMDReconstruct params (cdfpwVecAMD F d) A (fun i : A =>
            tamperShares I (shamirVecShare params r c) v' i.1)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤
      (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  shamirAMD_cheaterDetecting params (cdfpwVecAMD F d) (cdfpwVecAMD_isStrongAMD d hchar) hA hI s adv

/-! ### 3. General LSSS (`MonotoneSpanProgram`) + AMD Cheater-Detecting Secret Sharing -/

/-- Additivity of `linearReconstruct` on arbitrary share profiles (needed for additive
tampering offsets, which are not valid sharings). -/
theorem linearReconstruct_add {F Party : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (A : Finset Party)
    (v₁ v₂ : (i : A) → LinearShare P i.1) :
    linearReconstruct P A (v₁ + v₂) =
      linearReconstruct P A v₁ + linearReconstruct P A v₂ := by
  classical
  simp only [linearReconstruct]
  split_ifs with hA
  · simp only [Pi.add_apply, dotProduct_add, Finset.sum_add_distrib]
  · simp

/-- Vector-valued unauthorized view privacy for `MonotoneSpanProgram` over `κ → F`, lifted
from `linearView_eq_of_not_accepts` via `PMF.pi`. -/
theorem linearView_pi_eq_of_not_accepts {F Party κ : Type*}
    [Field F] [Fintype F] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) {I : Finset Party} (hI : ¬ P.Accepts I)
    (c₀ c₁ : κ → F) :
    (uniformOfFintype (κ → LinearKey P)).map
        (fun r (i : I) (k : κ) => linearShare P (r k) (c₀ k) i.1) =
      (uniformOfFintype (κ → LinearKey P)).map
        (fun r (i : I) (k : κ) => linearShare P (r k) (c₁ k) i.1) := by
  have hpi :
      (uniformOfFintype (κ → LinearKey P)).map
          (fun r (k : κ) (i : I) => linearShare P (r k) (c₀ k) i.1) =
        (uniformOfFintype (κ → LinearKey P)).map
          (fun r (k : κ) (i : I) => linearShare P (r k) (c₁ k) i.1) := by
    rw [← Cslib.Probability.PMF.pi_uniformOfFintype,
      ← Cslib.Probability.PMF.pi_map _ (fun k r (i : I) => linearShare P r (c₀ k) i.1),
      ← Cslib.Probability.PMF.pi_map _ (fun k r (i : I) => linearShare P r (c₁ k) i.1)]
    congr 1
    funext k
    exact linearView_eq_of_not_accepts P
      (SourceClass.uniformOfFintype_mem_translationInvariant (LinearKey P)) hI (c₀ k) (c₁ k)
  let swap : (κ → (i : I) → LinearShare P i.1) → ((i : I) → κ → LinearShare P i.1) :=
    fun f i k => f k i
  have h0 :
      (uniformOfFintype (κ → LinearKey P)).map
          (fun r (i : I) (k : κ) => linearShare P (r k) (c₀ k) i.1) =
        ((uniformOfFintype (κ → LinearKey P)).map
          (fun r (k : κ) (i : I) => linearShare P (r k) (c₀ k) i.1)).map swap := by
    rw [PMF.map_comp]
    rfl
  have h1 :
      (uniformOfFintype (κ → LinearKey P)).map
          (fun r (i : I) (k : κ) => linearShare P (r k) (c₁ k) i.1) =
        ((uniformOfFintype (κ → LinearKey P)).map
          (fun r (k : κ) (i : I) => linearShare P (r k) (c₁ k) i.1)).map swap := by
    rw [PMF.map_comp]
    rfl
  rw [h0, h1, hpi]

/-- Coordinatewise MSP sharing of a codeword `c : κ → F`. -/
def mspVecShare {F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (r : κ → LinearKey P)
    (c : κ → F) (i : Party) (k : κ) : LinearShare P i :=
  linearShare P (r k) (c k) i

/-- Coordinatewise MSP reconstruction on coalition `A`. -/
noncomputable def mspVecReconstruct {F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (A : Finset Party)
    (v : (i : A) → κ → LinearShare P i.1) (k : κ) : F :=
  linearReconstruct P A (fun i : A => v i k)

/-- Additivity of coordinatewise MSP reconstruction. -/
theorem mspVecReconstruct_add {F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (A : Finset Party)
    (v₁ v₂ : (i : A) → κ → LinearShare P i.1) :
    mspVecReconstruct P A (v₁ + v₂) =
      mspVecReconstruct P A v₁ + mspVecReconstruct P A v₂ := by
  ext k
  exact linearReconstruct_add P A (fun i : A => v₁ i k) (fun i : A => v₂ i k)

/-- Correctness of coordinatewise MSP reconstruction on accepted coalitions. -/
theorem mspVecReconstruct_share {F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) {A : Finset Party} (hA : P.Accepts A)
    (r : κ → LinearKey P) (c : κ → F) :
    mspVecReconstruct P A (fun i : A => mspVecShare P r c i.1) = c := by
  ext k
  exact linearReconstruct_linearShare P (r k) (c k) hA

/-- MSP + AMD share distribution for secret `s : S`. -/
noncomputable def mspAMDShareDist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F)) (s : S) :
    PMF ((i : Party) → κ → LinearShare P i) :=
  (C.encode s).bind fun c =>
    (uniformOfFintype (κ → LinearKey P)).map fun r => mspVecShare P r c

/-- MSP + AMD deterministic reconstruction on coalition `A`. -/
noncomputable def mspAMDReconstruct {S F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F))
    (A : Finset Party) (v : (i : A) → κ → LinearShare P i.1) : Option S :=
  C.decode (mspVecReconstruct P A v)

/-- **Correctness** of MSP + AMD on any accepted coalition `A`. -/
theorem mspAMD_correct {S F Party κ : Type*} [Field F]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F))
    {A : Finset Party} (hA : P.Accepts A)
    (s : S) {c : κ → F} (hc : c ∈ (C.encode s).support)
    (r : κ → LinearKey P) :
    mspAMDReconstruct P C A (fun i : A => mspVecShare P r c i.1) = some s := by
  rw [mspAMDReconstruct, mspVecReconstruct_share P hA r c]
  exact C.correct s c hc

/-- **Perfect Privacy** of MSP + AMD for every unauthorized coalition `I` (`¬ P.Accepts I`). -/
theorem mspAMD_view_indist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F))
    {I : Finset Party} (hI : ¬ P.Accepts I) (s₀ s₁ : S) :
    (mspAMDShareDist P C s₀).map (fun σ (i : I) => σ i.1) =
      (mspAMDShareDist P C s₁).map (fun σ (i : I) => σ i.1) := by
  unfold mspAMDShareDist
  exact linearAMD_view_indist_core C (uniformOfFintype (κ → LinearKey P)) (mspVecShare P) I
    (fun c => linearView_pi_eq_of_not_accepts P hI c 0) s₀ s₁

/-- **General LSSS (`MonotoneSpanProgram`) + AMD Cheater Detection (CDFPW Thm. 3):**
for any monotone span program `P`, `δ`-strong AMD code `C`, accepted `A`, unauthorized `I`,
and randomized static-corruption, share-dependent (non-rushing) adversary `adv`, tampered
reconstruction outputs a forged secret with probability at most `δ`. -/
theorem mspAMD_cheaterDetecting {S F Party κ : Type*}
    [Field F] [Fintype F] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {A I : Finset Party} (hA : P.Accepts A) (hI : ¬ P.Accepts I) (s : S)
    (adv : ((i : I) → κ → LinearShare P i.1) → PMF ((i : I) → κ → LinearShare P i.1)) :
    ((C.encode s).bind fun c =>
      (uniformOfFintype (κ → LinearKey P)).bind fun r =>
        (adv (fun j : I => mspVecShare P r c j.1)).map fun v' =>
          mspAMDReconstruct P C A (fun i : A =>
            tamperShares I (mspVecShare P r c) v' i.1)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ :=
  linearAMD_cheaterDetecting_core C hC (uniformOfFintype (κ → LinearKey P))
    (mspVecShare P) (mspVecReconstruct P) A I
    (mspVecReconstruct_add P A) (mspVecReconstruct_share P hA)
    (fun c => linearView_pi_eq_of_not_accepts P hI c 0) s adv

/-- Deterministic-adversary corollary of `mspAMD_cheaterDetecting`. -/
theorem mspAMD_cheaterDetecting_det {S F Party κ : Type*}
    [Field F] [Fintype F] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (P : MonotoneSpanProgram F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {A I : Finset Party} (hA : P.Accepts A) (hI : ¬ P.Accepts I) (s : S)
    (adv : ((i : I) → κ → LinearShare P i.1) → ((i : I) → κ → LinearShare P i.1)) :
    ((C.encode s).bind fun c =>
      (uniformOfFintype (κ → LinearKey P)).map fun r =>
        mspAMDReconstruct P C A (fun i : A =>
          tamperShares I (mspVecShare P r c)
            (adv (fun j : I => mspVecShare P r c j.1)) i.1)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ := by
  have h := mspAMD_cheaterDetecting P C hC hA hI s (fun v => PMF.pure (adv v))
  simpa only [PMF.map, Function.comp_def, PMF.pure_bind] using h

/-! ### 4. Bridge to Upstream `AccessScheme` (Source-Class Secret Sharing) -/

/-- **`AccessScheme` + AMD Perfect Privacy:** composing any upstream
`Cslib.Crypto.Protocols.SecretSharing.AccessScheme` over the codeword group `G` with an AMD
code `C` yields secret-independent views for every unauthorized coalition `I`, under every
allowed key source `P ∈ scheme.sources`. -/
theorem accessSchemeAMD_view_indist
    {S G Key Party : Type*} [AddCommGroup G] {Share : Party → Type*}
    (scheme : AccessScheme G Key Party Share) (C : AMDCode S G)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {I : Finset Party} (hI : ¬ scheme.access.authorized I) (s₀ s₁ : S) :
    ((C.encode s₀).bind fun c => scheme.shareDist P c).map (fun σ (i : I) => σ i.1) =
      ((C.encode s₁).bind fun c => scheme.shareDist P c).map (fun σ (i : I) => σ i.1) :=
  linearAMD_view_indist_core C P scheme.share I
    (fun c => scheme.view_indist P hP I hI c 0) s₀ s₁

/-- **`AccessScheme` + Strong AMD Cheater Detection (CDFPW Thm. 3):** for any upstream
`AccessScheme` over `G` whose reconstruction on the authorized coalition `A` is additive, any
allowed key source `P`, unauthorized coalition `I`, strong `δ`-AMD code `C`, and randomized
static-corruption, share-dependent (non-rushing) adversary `adv` on `I`, the tampered
reconstruction outputs a forged secret with probability at most `δ`. -/
theorem accessSchemeAMD_cheaterDetecting
    {S G Key Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (scheme : AccessScheme G Key Party Share) (C : AMDCode S G) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {A I : Finset Party} (hA : scheme.access.authorized A)
    (hI : ¬ scheme.access.authorized I)
    (hadd : ∀ v₁ v₂, scheme.reconstruct A (v₁ + v₂) =
      scheme.reconstruct A v₁ + scheme.reconstruct A v₂)
    (s : S) (adv : ((i : I) → Share i.1) → PMF ((i : I) → Share i.1)) :
    ((C.encode s).bind fun c => P.bind fun k =>
      (adv (scheme.view I k c)).map fun v' =>
        C.decode (scheme.reconstruct A (fun i : A =>
          tamperShares I (scheme.share k c) v' i.1))).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ δ :=
  linearAMD_cheaterDetecting_core C hC P scheme.share scheme.reconstruct A I hadd
    (fun k c => scheme.correct k c A hA) (fun c => scheme.view_indist P hP I hI c 0) s adv

/-- **`AccessScheme` + Strong Non-`⊥` AMD:** the joint probability that the induced codeword
shift is nonzero and the tampered reconstruction fails to reject is at most `δ`. -/
theorem accessSchemeAMD_cheaterDetecting_nonBot
    {S G Key Party : Type*} [AddCommGroup G] [DecidableEq Party]
    {Share : Party → Type*} [∀ i, AddCommGroup (Share i)]
    (scheme : AccessScheme G Key Party Share) (C : AMDCode S G) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMDNonBot δ)
    {P : PMF Key} (hP : P ∈ scheme.sources)
    {A I : Finset Party} (hA : scheme.access.authorized A)
    (hI : ¬ scheme.access.authorized I)
    (hadd : ∀ v₁ v₂, scheme.reconstruct A (v₁ + v₂) =
      scheme.reconstruct A v₁ + scheme.reconstruct A v₂)
    (s : S) (adv : ((i : I) → Share i.1) → PMF ((i : I) → Share i.1)) :
    ((C.encode s).bind fun c => P.bind fun k =>
      (adv (scheme.view I k c)).map fun v' =>
        (scheme.reconstruct A (fun i : A =>
            shareOffset I (scheme.view I k c) v' i.1),
          C.decode (scheme.reconstruct A (fun i : A =>
            tamperShares I (scheme.share k c) v' i.1)))).toOuterMeasure
      {p | p.1 ≠ 0 ∧ p.2 ≠ none} ≤ δ :=
  linearAMD_cheaterDetecting_nonBot_core C hC P scheme.share scheme.reconstruct A I hadd
    (fun k c => scheme.correct k c A hA) (fun c => scheme.view_indist P hP I hI c 0) s adv

/-! ### 5. Honest-Majority (`2t < n`) Robust Shamir Secret Sharing (CDFPW Theorem 4) -/

/-- Return `some a` if `A = {a}` is a singleton set, and `none` otherwise (order-independent
and requiring no `DecidableEq`). -/
noncomputable def uniqueElement {α : Type*} (A : Set α) : Option α :=
  open Classical in
  if h : ∃ a, A = {a} then some (Classical.choose h) else none

/-- `uniqueElement A = some a` iff `A = {a}`. -/
theorem uniqueElement_eq_some_iff {α : Type*} (A : Set α) (a : α) :
    uniqueElement A = some a ↔ A = {a} := by
  classical
  unfold uniqueElement
  split_ifs with h
  · constructor
    · intro hEq
      have ha : Classical.choose h = a := Option.some.inj hEq
      simpa [ha] using Classical.choose_spec h
    · intro hA
      have hEq : ({Classical.choose h} : Set α) = {a} :=
        (Classical.choose_spec h).symm.trans hA
      exact congrArg some (Set.singleton_injective hEq)
  · constructor
    · intro hEq
      exact absurd hEq (by simp)
    · intro hA
      exact absurd ⟨a, hA⟩ h

/-- The set of all non-`⊥` secrets decoded by `(t + 1)`-subsets of `Party`. -/
def candidateSecrets {S F Party κ : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (σ : Party → κ → F) : Set S :=
  {s' | ∃ B ∈ Finset.powersetCard (params.threshold + 1) Finset.univ,
    shamirAMDReconstruct params C B (fun i : B => σ i.1) = some s'}

/-- **Canonical Order-Independent Honest-Majority Robust Shamir Reconstruction:**
returns `some s'` iff every non-`⊥` `(t + 1)`-subset agrees on the unique secret `s'`,
and `none` otherwise. -/
noncomputable def robustShamirReconstructUnique {S F Party κ : Type*}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (σ : Party → κ → F) : Option S :=
  uniqueElement (candidateSecrets params C σ)

/-- **Honest correctness of robust Shamir reconstruction:** on an untampered sharing of an
AMD codeword `c` of `s`, every `(t + 1)`-subset decodes to `some s` (and at least one such subset
exists since `t < n`), so `robustShamirReconstructUnique` outputs `some s`. -/
theorem robustShamirReconstructUnique_honest {S F Party κ : Type*}
    [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (s : S) {c : κ → F} (hc : c ∈ (C.encode s).support)
    (r : κ → Shamir.Randomness params) :
    robustShamirReconstructUnique params C (shamirVecShare params r c) = some s := by
  classical
  rw [robustShamirReconstructUnique, uniqueElement_eq_some_iff]
  ext s'
  constructor
  · rintro ⟨B, hB, hdec⟩
    have hAuth : Shamir.authorized params B := by
      rw [Shamir.authorized, (Finset.mem_powersetCard.mp hB).2]
    rw [shamirAMD_correct params C hAuth s hc r] at hdec
    exact Set.mem_singleton_iff.mpr (Option.some.inj hdec).symm
  · intro hs'
    rw [Set.mem_singleton_iff.mp hs']
    have hcard : params.threshold + 1 ≤ (Finset.univ : Finset Party).card := by
      rw [Finset.card_univ]
      exact params.threshold_lt_card
    rcases Finset.exists_subset_card_eq hcard with ⟨B, hBsub, hBcard⟩
    have hAuth : Shamir.authorized params B := by
      rw [Shamir.authorized, hBcard]
    exact ⟨B, Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩, shamirAMD_correct params C hAuth s hc r⟩

/-- Distributional form of `robustShamirReconstructUnique_honest`: every honestly generated
Shamir + AMD share profile reconstructs to `some s`. -/
theorem robustShamirReconstructUnique_honest_on_support {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (s : S) {σ : Party → κ → F} (hσ : σ ∈ (shamirAMDShareDist params C s).support) :
    robustShamirReconstructUnique params C σ = some s := by
  rcases (PMF.mem_support_bind_iff _ _ _).mp hσ with ⟨c, hc, hσ1⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp hσ1 with ⟨r, _, rfl⟩
  exact robustShamirReconstructUnique_honest params C s hc r

/-- Full tampered share distribution under a randomized static-corruption, share-dependent
(non-rushing) adversary `adv` on `I`. -/
noncomputable def tamperedShamirAMDDist {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (I : Finset Party) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) : PMF (Party → κ → F) :=
  (C.encode s).bind fun c =>
    (uniformOfFintype (κ → Shamir.Randomness params)).bind fun r =>
      (adv (fun j : I => shamirVecShare params r c j.1)).map fun v' =>
        tamperShares I (shamirVecShare params r c) v'

private theorem exists_honest_powersetCard {Party : Type*} [Fintype Party] [DecidableEq Party]
    {t : ℕ} (h2t : 2 * t < Fintype.card Party) {I : Finset Party} (hI : I.card ≤ t) :
    ∃ B ∈ Finset.powersetCard (t + 1) (Finset.univ \ I), True := by
  have hcard : t + 1 ≤ (Finset.univ \ I).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    omega
  rcases Finset.exists_subset_card_eq hcard with ⟨B, hBsub, hBcard⟩
  exact ⟨B, Finset.mem_powersetCard.mpr ⟨hBsub, hBcard⟩, trivial⟩

/-- On the support of `tamperedShamirAMDDist`, every purely honest `(t + 1)`-subset decodes
to `some s`, hence `s ∈ candidateSecrets`. -/
theorem robustShamir_mem_candidateSecrets_on_support {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F))
    {σ : Party → κ → F} (hσ : σ ∈ (tamperedShamirAMDDist params C I s adv).support) :
    s ∈ candidateSecrets params C σ := by
  rcases (PMF.mem_support_bind_iff _ _ _).mp hσ with ⟨c, hc, hσ1⟩
  rcases (PMF.mem_support_bind_iff _ _ _).mp hσ1 with ⟨r, _, hσ2⟩
  rcases (PMF.mem_support_map_iff _ _ _).mp hσ2 with ⟨v', _, rfl⟩
  rcases exists_honest_powersetCard h2t hI with ⟨B, hB, _⟩
  rw [Finset.mem_powersetCard] at hB
  refine ⟨B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ B, hB.2⟩, ?_⟩
  have hagree :
      (fun i : B => tamperShares I (shamirVecShare params r c) v' i.1) =
        fun i : B => shamirVecShare params r c i.1 := by
    ext i k
    have hi : i.1 ∉ I := (Finset.mem_sdiff.mp (hB.1 i.2)).2
    exact congrFun (tamperShares_eq_of_notMem I _ _ hi) k
  rw [hagree]
  have hAuth : Shamir.authorized params B := by
    rw [Shamir.authorized, hB.2]
  exact shamirAMD_correct params C hAuth s hc r

/-- **Deterministic Wrong-Secret Immunity:** on the support of `tamperedShamirAMDDist` under
`2t < n`, `robustShamirReconstructUnique` NEVER outputs a wrong secret `s' ≠ s`. -/
theorem robustShamir_wrong_secret_immune {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F))
    (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F))
    {σ : Party → κ → F} (hσ : σ ∈ (tamperedShamirAMDDist params C I s adv).support) :
    robustShamirReconstructUnique params C σ = none ∨
      robustShamirReconstructUnique params C σ = some s := by
  cases hrec : robustShamirReconstructUnique params C σ with
  | none => exact Or.inl rfl
  | some s' =>
    right
    have hsing : candidateSecrets params C σ = {s'} :=
      (uniqueElement_eq_some_iff _ _).mp hrec
    have hs : s ∈ ({s'} : Set S) :=
      hsing ▸ robustShamir_mem_candidateSecrets_on_support params C h2t hI s adv hσ
    have heq : s = s' := Set.mem_singleton_iff.mp hs
    exact congrArg some heq.symm

/-- **Exact Coalition-Size Honest-Majority Robustness (CDFPW Thm. 4, Tier 1):**
under `2t < n` and `|I| ≤ t`, `robustShamirReconstructUnique` fails to recover `some s` with
probability at most `(n.choose (t + 1) - (n - |I|).choose (t + 1)) * δ`. -/
theorem robustShamir_security_exact {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) :
    (tamperedShamirAMDDist params C I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique params C σ ≠ some s} ≤
      (((Fintype.card Party).choose (params.threshold + 1) -
        (Fintype.card Party - I.card).choose (params.threshold + 1) : ℕ) : ℝ≥0∞) * δ := by
  let μ := tamperedShamirAMDDist params C I s adv
  let allSub : Finset (Finset Party) := Finset.powersetCard (params.threshold + 1) Finset.univ
  let honSub : Finset (Finset Party) := Finset.powersetCard (params.threshold + 1) (Finset.univ \ I)
  let corSub : Finset (Finset Party) := allSub \ honSub
  have hsub_on_supp : ∀ σ ∈ μ.support,
      σ ∈ {σ | robustShamirReconstructUnique params C σ ≠ some s} →
        σ ∈ ⋃ B ∈ corSub,
          {σ | shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ none ∧
            shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ some s} := by
    intro σ hσ hne
    have hs_mem : s ∈ candidateSecrets params C σ :=
      robustShamir_mem_candidateSecrets_on_support params C h2t hI s adv hσ
    have hnot_sing : candidateSecrets params C σ ≠ {s} := by
      intro hsing
      exact hne ((uniqueElement_eq_some_iff _ _).mpr hsing)
    have hex_other : ∃ s' ∈ candidateSecrets params C σ, s' ≠ s := by
      by_contra hall
      push Not at hall
      apply hnot_sing
      ext s'
      exact ⟨fun hs' => Set.mem_singleton_iff.mpr (hall s' hs'),
        fun hs' => (Set.mem_singleton_iff.mp hs').symm ▸ hs_mem⟩
    rcases hex_other with ⟨s', ⟨B, hBall, hBdec⟩, hs'ne⟩
    have hBnotHon : B ∉ honSub := by
      intro hBhon
      rcases (PMF.mem_support_bind_iff _ _ _).mp hσ with ⟨c, hc, hσ1⟩
      rcases (PMF.mem_support_bind_iff _ _ _).mp hσ1 with ⟨r, _, hσ2⟩
      rcases (PMF.mem_support_map_iff _ _ _).mp hσ2 with ⟨v', _, rfl⟩
      have hBhon' := Finset.mem_powersetCard.mp hBhon
      have hagree :
          (fun i : B => tamperShares I (shamirVecShare params r c) v' i.1) =
            fun i : B => shamirVecShare params r c i.1 := by
        ext i k
        have hi : i.1 ∉ I := (Finset.mem_sdiff.mp (hBhon'.1 i.2)).2
        exact congrFun (tamperShares_eq_of_notMem I _ _ hi) k
      have hAuth : Shamir.authorized params B := by
        rw [Shamir.authorized, hBhon'.2]
      have hEq : shamirAMDReconstruct params C B
          (fun i : B => tamperShares I (shamirVecShare params r c) v' i.1) = some s := by
        rw [hagree]
        exact shamirAMD_correct params C hAuth s hc r
      rw [hEq] at hBdec
      exact hs'ne (Option.some.inj hBdec.symm)
    refine Set.mem_iUnion₂.mpr ⟨B, Finset.mem_sdiff.mpr ⟨hBall, hBnotHon⟩, ?_⟩
    rw [Set.mem_ofPred_eq, hBdec]
    exact ⟨by simp, fun h => hs'ne (Option.some.inj h)⟩
  have h1 :
      μ.toOuterMeasure {σ | robustShamirReconstructUnique params C σ ≠ some s} ≤
        ∑ B ∈ corSub,
          μ.toOuterMeasure
            {σ | shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ none ∧
              shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ some s} :=
    (AMDCode.toOuterMeasure_le_of_subset_on_support μ hsub_on_supp).trans
      (MeasureTheory.measure_biUnion_finset_le corSub _)
  have hterm : ∀ B ∈ corSub,
      μ.toOuterMeasure
        {σ | shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ none ∧
          shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ some s} ≤ δ := by
    intro B hB
    have hBall : B ∈ allSub := (Finset.mem_sdiff.mp hB).1
    have hAuth : Shamir.authorized params B := by
      rw [Shamir.authorized, (Finset.mem_powersetCard.mp hBall).2]
    have hmap :
        μ.toOuterMeasure
            {σ | shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ none ∧
              shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ some s} =
          ((C.encode s).bind fun c =>
            (uniformOfFintype (κ → Shamir.Randomness params)).bind fun r =>
              (adv (fun j : I => shamirVecShare params r c j.1)).map fun v' =>
                shamirAMDReconstruct params C B (fun i : B =>
                  tamperShares I (shamirVecShare params r c) v' i.1)).toOuterMeasure
            {o | o ≠ none ∧ o ≠ some s} := by
      have hdistB :
          μ.map (fun σ => shamirAMDReconstruct params C B (fun i : B => σ i.1)) =
            (C.encode s).bind fun c =>
              (uniformOfFintype (κ → Shamir.Randomness params)).bind fun r =>
                (adv (fun j : I => shamirVecShare params r c j.1)).map fun v' =>
                  shamirAMDReconstruct params C B (fun i : B =>
                    tamperShares I (shamirVecShare params r c) v' i.1) := by
        simp only [μ, tamperedShamirAMDDist, PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [← hdistB, PMF.toOuterMeasure_map_apply]
      rfl
    rw [hmap]
    exact shamirAMD_cheaterDetecting params C hC hAuth hI s adv
  have hsum :
      (∑ B ∈ corSub,
          μ.toOuterMeasure
            {σ | shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ none ∧
              shamirAMDReconstruct params C B (fun i : B => σ i.1) ≠ some s}) ≤
        (corSub.card : ℝ≥0∞) * δ := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul corSub _ δ hterm
  have hcard :
      corSub.card =
        (Fintype.card Party).choose (params.threshold + 1) -
          (Fintype.card Party - I.card).choose (params.threshold + 1) := by
    have hhon_sub : honSub ⊆ allSub :=
      Finset.powersetCard_mono (Finset.subset_univ _)
    rw [Finset.card_sdiff_of_subset hhon_sub, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  exact (h1.trans hsum).trans (by rw [hcard])

/-- **Uniform `t`-Threshold Sharp Honest-Majority Robustness (CDFPW Thm. 4, Tier 2):**
failure probability is at most `(n.choose (t + 1) - (n - t).choose (t + 1)) * δ`. -/
theorem robustShamir_security_sharp {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) :
    (tamperedShamirAMDDist params C I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique params C σ ≠ some s} ≤
      (((Fintype.card Party).choose (params.threshold + 1) -
        (Fintype.card Party - params.threshold).choose (params.threshold + 1) : ℕ) : ℝ≥0∞) * δ := by
  refine (robustShamir_security_exact params C hC h2t hI s adv).trans ?_
  gcongr

/-- **Classic Honest-Majority Robustness (CDFPW Thm. 4, Tier 3):**
failure probability is at most `n.choose (t + 1) * δ`. -/
theorem robustShamir_security {S F Party κ : Type*}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party] [Fintype κ] [DecidableEq κ]
    (params : Shamir.Params F Party) (C : AMDCode S (κ → F)) {δ : ℝ≥0∞}
    (hC : C.IsStrongAMD δ)
    (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s : S)
    (adv : (I → κ → F) → PMF (I → κ → F)) :
    (tamperedShamirAMDDist params C I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique params C σ ≠ some s} ≤
      ((Fintype.card Party).choose (params.threshold + 1) : ℝ≥0∞) * δ := by
  refine (robustShamir_security_sharp params C hC h2t hI s adv).trans ?_
  gcongr
  exact Nat.sub_le _ _

/-- End-to-end specialization: Robust Shamir + `cdfpwVecAMD` under `2t < n` has failure
probability at most `(n.choose (t + 1) - (n - t).choose (t + 1)) * ((d + 1) / |F|)`. -/
theorem robustShamirCdfpw_security_sharp {F Party : Type*}
    [Field F] [Fintype F] [DecidableEq F] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (d : ℕ) (hchar : ((d + 2 : ℕ) : F) ≠ 0)
    (h2t : 2 * params.threshold < Fintype.card Party)
    {I : Finset Party} (hI : I.card ≤ params.threshold) (s : Fin d → F)
    (adv : (I → (Fin d ⊕ Unit ⊕ Unit) → F) → PMF (I → (Fin d ⊕ Unit ⊕ Unit) → F)) :
    (tamperedShamirAMDDist params (cdfpwVecAMD F d) I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique params (cdfpwVecAMD F d) σ ≠ some s} ≤
      (((Fintype.card Party).choose (params.threshold + 1) -
        (Fintype.card Party - params.threshold).choose (params.threshold + 1) : ℕ) : ℝ≥0∞) *
        (((d + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) :=
  robustShamir_security_sharp params (cdfpwVecAMD F d) (cdfpwVecAMD_isStrongAMD d hchar)
    h2t hI s adv

/-! ### 6. Non-Vacuity Examples -/

private def zmod5ThreePartyParams : Shamir.Params (ZMod 5) (Fin 3) :=
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  { threshold := 1
    threshold_lt_card := by decide
    point := fun i => ((i.1 + 1 : ℕ) : ZMod 5)
    point_injective := by decide
    point_nonzero := by decide }

/-- Non-vacuity over `ZMod 5` (`n = 3, t = 1, d = 1`): the sharp bound yields a strictly
non-trivial failure probability `≤ (3 - 1) * (2 / 5) = 4 / 5 < 1` against any 1-party
static-corruption, share-dependent (non-rushing) adversary. -/
example (I : Finset (Fin 3)) (hI : I.card ≤ 1) (s : ZMod 5)
    (adv : (I → (Unit ⊕ Unit ⊕ Unit) → ZMod 5) → PMF (I → (Unit ⊕ Unit ⊕ Unit) → ZMod 5)) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (tamperedShamirAMDDist zmod5ThreePartyParams (cdfpwCubicVecAMD (ZMod 5)) I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique zmod5ThreePartyParams
        (cdfpwCubicVecAMD (ZMod 5)) σ ≠ some s} ≤ (4 : ℝ≥0∞) / 5 := by
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2t : 2 * zmod5ThreePartyParams.threshold < Fintype.card (Fin 3) := by decide
  have h := robustShamir_security_sharp zmod5ThreePartyParams (cdfpwCubicVecAMD (ZMod 5))
    (cdfpwCubicVecAMD_isStrongAMD h3) h2t hI s adv
  have hcalc :
      (((Fintype.card (Fin 3)).choose (zmod5ThreePartyParams.threshold + 1) -
        (Fintype.card (Fin 3) - zmod5ThreePartyParams.threshold).choose
          (zmod5ThreePartyParams.threshold + 1) : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) / Fintype.card (ZMod 5)) = (4 : ℝ≥0∞) / 5 := by
    have hc : (Fintype.card (Fin 3)).choose (zmod5ThreePartyParams.threshold + 1) -
        (Fintype.card (Fin 3) - zmod5ThreePartyParams.threshold).choose
          (zmod5ThreePartyParams.threshold + 1) = 2 := by decide
    rw [hc, ZMod.card 5]
    norm_num
    rw [← mul_div_assoc]
    norm_num
  exact h.trans_eq hcalc

private def zmod7ThreePartyParams : Shamir.Params (ZMod 7) (Fin 3) :=
  letI : Fact (Nat.Prime 7) := ⟨by decide⟩
  { threshold := 1
    threshold_lt_card := by decide
    point := fun i => ((i.1 + 1 : ℕ) : ZMod 7)
    point_injective := by decide
    point_nonzero := by decide }

/-- Non-vacuity over `ZMod 7` (`n = 3, t = 1, d = 1`): even the classic `n.choose (t + 1) * δ`
bound is strictly non-trivial (`≤ 6 / 7 < 1`). -/
example (I : Finset (Fin 3)) (hI : I.card ≤ 1) (s : ZMod 7)
    (adv : (I → (Unit ⊕ Unit ⊕ Unit) → ZMod 7) → PMF (I → (Unit ⊕ Unit ⊕ Unit) → ZMod 7)) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (tamperedShamirAMDDist zmod7ThreePartyParams (cdfpwCubicVecAMD (ZMod 7)) I s adv).toOuterMeasure
      {σ | robustShamirReconstructUnique zmod7ThreePartyParams
        (cdfpwCubicVecAMD (ZMod 7)) σ ≠ some s} ≤ (6 : ℝ≥0∞) / 7 := by
  have h3 : (3 : ZMod 7) ≠ 0 := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h2t : 2 * zmod7ThreePartyParams.threshold < Fintype.card (Fin 3) := by decide
  have h := robustShamir_security zmod7ThreePartyParams (cdfpwCubicVecAMD (ZMod 7))
    (cdfpwCubicVecAMD_isStrongAMD h3) h2t hI s adv
  have hcalc :
      ((Fintype.card (Fin 3)).choose (zmod7ThreePartyParams.threshold + 1) : ℝ≥0∞) *
        ((2 : ℝ≥0∞) / Fintype.card (ZMod 7)) = (6 : ℝ≥0∞) / 7 := by
    have hc : (Fintype.card (Fin 3)).choose (zmod7ThreePartyParams.threshold + 1) = 3 := by decide
    rw [hc, ZMod.card 7]
    norm_num
    rw [← mul_div_assoc]
    norm_num
  exact h.trans_eq hcalc


/-- A `2`-out-of-`2` monotone span program over `ZMod 5` with rows `(1, 1)` and `(0, -1)`:
the target `(1, 0)` is the sum of both rows, while `(1, -1)` is a null vector of row `0`. -/
private def zmod5TwoOfTwoMSP : MonotoneSpanProgram (ZMod 5) (Fin 2) where
  tailDim := 1
  rowDim := fun _ => 1
  matrix
    | 0 => !![1, 1]
    | 1 => !![0, -1]

section MSPNonVacuity

private local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem zmod5TwoOfTwoMSP_accepts_univ : zmod5TwoOfTwoMSP.Accepts Finset.univ := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun _ => ![1], ?_⟩
  ext j
  fin_cases j <;> decide

private theorem zmod5TwoOfTwoMSP_not_accepts_zero : ¬ zmod5TwoOfTwoMSP.Accepts {0} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector zmod5TwoOfTwoMSP ![1, -1] rfl ?_
  intro i hi
  fin_cases i <;> first | exact absurd hi (by decide) | decide

/-- Non-vacuity of `mspAMD_cheaterDetecting` (`2`-out-of-`2` MSP over `ZMod 5`, `A = {0, 1}`,
`I = {0}`, cubic CDFPW AMD): every static-corruption, share-dependent (non-rushing) adversary
corrupting party `0` forges with probability at most `2 / 5`. -/
example (s : ZMod 5)
    (adv : ((i : ({0} : Finset (Fin 2))) → (Unit ⊕ Unit ⊕ Unit) →
        LinearShare zmod5TwoOfTwoMSP i.1) →
      PMF ((i : ({0} : Finset (Fin 2))) → (Unit ⊕ Unit ⊕ Unit) →
        LinearShare zmod5TwoOfTwoMSP i.1)) :
    (((cdfpwCubicVecAMD (ZMod 5)).encode s).bind fun c =>
      (uniformOfFintype ((Unit ⊕ Unit ⊕ Unit) → LinearKey zmod5TwoOfTwoMSP)).bind fun r =>
        (adv (fun j => mspVecShare zmod5TwoOfTwoMSP r c j.1)).map fun v' =>
          mspAMDReconstruct zmod5TwoOfTwoMSP (cdfpwCubicVecAMD (ZMod 5)) Finset.univ
            (fun i => tamperShares {0} (mspVecShare zmod5TwoOfTwoMSP r c) v' i.1)).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ (2 : ℝ≥0∞) / 5 := by
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have h := mspAMD_cheaterDetecting zmod5TwoOfTwoMSP (cdfpwCubicVecAMD (ZMod 5))
    (cdfpwCubicVecAMD_isStrongAMD h3) zmod5TwoOfTwoMSP_accepts_univ
    zmod5TwoOfTwoMSP_not_accepts_zero s adv
  rwa [ZMod.card 5] at h

end MSPNonVacuity

/-- Non-vacuity of `accessSchemeAMD_cheaterDetecting` on the upstream `2`-out-of-`2` additive
`AccessScheme` over `ZMod 5 × ZMod 5 × ZMod 5` with uniform pads, composed with the cubic CDFPW
AMD code (`A = {0, 1}`, `I = {0}`): forgery probability at most `2 / 5`. -/
example (s : ZMod 5)
    (adv : ((i : ({0} : Finset (Fin 2))) → ZMod 5 × ZMod 5 × ZMod 5) →
      PMF ((i : ({0} : Finset (Fin 2))) → ZMod 5 × ZMod 5 × ZMod 5)) :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    (((cdfpwCubicAMD (ZMod 5)).toAMDCode.encode s).bind fun c =>
      (uniformOfFintype (Fin 1 → ZMod 5 × ZMod 5 × ZMod 5)).bind fun k =>
        (adv ((additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)).view {0} k c)).map
          fun v' => (cdfpwCubicAMD (ZMod 5)).toAMDCode.decode
            ((additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)).reconstruct Finset.univ
              (fun i => tamperShares {0}
                ((additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)).share k c) v'
                  i.1))).toOuterMeasure
      {o | o ≠ none ∧ o ≠ some s} ≤ (2 : ℝ≥0∞) / 5 := by
  have h3 : (3 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hA : (additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)).access.authorized
      Finset.univ := by
    simp
  have hI : ¬ (additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)).access.authorized
      {0} := by
    simp only [additiveUniformAccessScheme_access, additiveAccessStructure_authorized_iff]
    decide
  have hadd : ∀ v₁ v₂ : (i : (Finset.univ : Finset (Fin 2))) → ZMod 5 × ZMod 5 × ZMod 5,
      (additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)).reconstruct Finset.univ
          (v₁ + v₂) =
        (additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)).reconstruct Finset.univ v₁ +
          (additiveUniformAccessScheme 1 (ZMod 5 × ZMod 5 × ZMod 5)).reconstruct
            Finset.univ v₂ := by
    intro v₁ v₂
    simp only [additiveUniformAccessScheme, AccessScheme.monoSources, additiveAccessScheme,
      additiveReconstruct, Finset.mem_univ, implies_true, ↓reduceDIte, Pi.add_apply,
      Finset.sum_add_distrib]
  have h := accessSchemeAMD_cheaterDetecting (additiveUniformAccessScheme 1 _)
    (cdfpwCubicAMD (ZMod 5)).toAMDCode (cdfpwCubicAMD_isStrongAMD h3)
    (P := uniformOfFintype (Fin 1 → ZMod 5 × ZMod 5 × ZMod 5)) rfl hA hI hadd s adv
  rwa [ZMod.card 5] at h

end PaperLib.InformationTheory.Cryptography.AMDCode
