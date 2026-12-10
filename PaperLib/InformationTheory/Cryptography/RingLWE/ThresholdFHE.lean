module

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Languages.Probabilistic.Sharing
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import PaperLib.InformationTheory.Cryptography.RingLWE.BFV
public import PaperLib.InformationTheory.Cryptography.RingLWE.BGV
public import PaperLib.InformationTheory.Cryptography.SecretSharing.Replicated

import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AJLA+ '12 Threshold FHE and Polynomial Noise Smudging

Formalizes 1-round threshold decryption and statistical noise smudging (flooding) for Ring-LWE
BFV '12 and BGV '12 homomorphic encryption over `R_q = ℤ_q[X] / (X^d + 1)`, following
Asharov–Jain–López-Alt–Tromer–Vaikuntanathan–Wichs (EUROCRYPT '12) and its generalization to
arbitrary monotone access structures via CNF / replicated secret sharing (`replicatedAccessScheme`):

1. **Polynomial Noise Smudging / Flooding** (`intUniformPMF`, `polyUniformPMF`,
   `intUniform_shift_closeTo`, `intUniform_shift_tvDist_le`, `intUniform_shift_dist_le`,
   `polySmudging_closeTo`, `polySmudging_sub_closeTo`, `polySmudging_dist_le`,
   `polySmudging_castPoly_dist_le`): proves exact 1D shift statistical distance
   `≤ |δ| / (2 * B + 1)` and `d`-dimensional polynomial smudging distance
   `≤ (d * B_e) / (2 * B_sm + 1)` whenever `‖e‖_∞ ≤ B_e`.
2. **1-Round Threshold BFV & BGV Decryption** (`threshBFVPartial`, `threshBGVPartial`,
   `threshCombine`, `threshBFVDecrypt`, `threshBGVDecrypt`, `threshBFV_decrypt_correct`,
   `threshBGV_decrypt_correct`): exact threshold decryption over additive `n`-of-`n` secret
   sharing `s = ∑_i s_i` under `2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q` (BFV) and
   `2 * (B_e + n * t * B_sm) < q` (BGV), as well as over any monotone access structure `A` via
   `replicatedAccessScheme` (`replicatedOwner`, `replicatedEffectiveShare`,
   `threshBFV_replicated_decrypt_correct`, `threshBGV_replicated_decrypt_correct`).
3. **Unconditional Statistical Simulation of 1-Round Partial Decryption** (AJLA+ '12 Theorem 3.3,
   with ZERO computational assumptions):
   - Additive `n`-of-`n` sharing (`threshFHE_partialDecrypt_sim_dist_le`,
     `threshBFV_partialDecrypt_sim_dist_le`, `threshBGV_partialDecrypt_sim_dist_le`): for any
     proper corrupt coalition `C ≠ univ`, real and simulated transcripts (given only
     `(ct, m, {s_i | i ∈ C})`) have statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`.
   - General monotone access structure via `replicatedAccessScheme`
     (`threshFHE_replicated_partialDecrypt_sim_dist_le`,
     `threshBFV_replicated_partialDecrypt_sim_dist_le`,
     `threshBGV_replicated_partialDecrypt_sim_dist_le`): for any unauthorized corrupt coalition
     `C` (`¬ A.authorized C`) and any authorized decrypting coalition `S` (`A.authorized S`),
     real and simulated transcripts have statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`.
4. **Concrete Non-Vacuity Witness** (`witness_threshFHE_d4_n3_t2_q2048`): `d = 4, n = 3, t = 2,
   B_e = 1, B_sm = 64, q = 2048`, verifying exact 3-party additive threshold BFV & BGV decryption,
   `(2, 3)` replicated-SS threshold BFV decryption, and statistical distance `≤ 4 / 129`.

## References
* G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs,
  *Multiparty Computation with Low Communication, Computation and Interaction via Threshold FHE*,
  EUROCRYPT 2012, LNCS 7237, pp. 483–501 (doi:10.1007/978-3-642-29011-4_29).
* D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic Encryption*,
  CRYPTO 2018, LNCS 10991, pp. 565–596 (doi:10.1007/978-3-319-96884-1_19).
* Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*, ITCS 2012 (doi:10.1145/2090236.2090262).
* J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  IACR ePrint 2012/144 (https://eprint.iacr.org/2012/144).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.RingLWE

open Cslib Cslib.Probability Cslib.Probability.PMF
open Cslib.Crypto.Protocols.SecretSharing
open PaperLib.InformationTheory.Cryptography.SecretSharing
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ## Section 1: Polynomial Noise Smudging / Flooding -/

/-- Uniform distribution on the symmetric integer interval `[-B, B] = Finset.Icc (-B : ℤ) B`
of cardinality `2 * B + 1`. -/
@[expose] noncomputable def intUniformPMF (B : ℕ) : PMF ℤ :=
  PMF.uniformOfFinset (Finset.Icc (-(B : ℤ)) B) (Finset.nonempty_Icc.mpr (by omega))

/-- Uniform distribution on the integer polynomial box `[-B, B]^d ⊆ Negacyclic ℤ d`, sampled as
`d` independent draws from `intUniformPMF B`. -/
@[expose] noncomputable def polyUniformPMF (d B : ℕ) : PMF (Negacyclic ℤ d) :=
  (PMF.iid (intUniformPMF B) d).map Negacyclic.ofCoeffs

private theorem card_intBox1D (B : ℕ) :
    (Finset.Icc (-(B : ℤ)) B).card = 2 * B + 1 := by
  rw [Int.card_Icc]; omega

/-- Explicit pointwise probability mass of `intUniformPMF B`. -/
theorem intUniformPMF_apply (B : ℕ) (x : ℤ) :
    intUniformPMF B x =
      if x ∈ Finset.Icc (-(B : ℤ)) B then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [intUniformPMF, PMF.uniformOfFinset_apply, card_intBox1D]
  split_ifs <;> rfl

/-- Support characterization of `intUniformPMF B`: `x ∈ supp ↔ |x| ≤ B`. -/
theorem mem_support_intUniformPMF (B : ℕ) (x : ℤ) :
    x ∈ (intUniformPMF B).support ↔ |x| ≤ (B : ℤ) := by
  rw [intUniformPMF, PMF.mem_support_uniformOfFinset_iff, Finset.mem_Icc, abs_le]

/-- Support characterization of `polyUniformPMF d B`: `p ∈ supp ↔ ∀ i, |p.coeffs i| ≤ B`. -/
theorem mem_support_polyUniformPMF (d B : ℕ) (p : Negacyclic ℤ d) :
    p ∈ (polyUniformPMF d B).support ↔ ∀ i : Fin d, |p.coeffs i| ≤ (B : ℤ) := by
  simp only [polyUniformPMF, PMF.mem_support_map_iff, ← PMF.piFin_const,
    PMF.mem_support_piFin_iff, mem_support_intUniformPMF]
  refine ⟨?_, fun h => ⟨p.coeffs, h, rfl⟩⟩
  rintro ⟨v, hv, rfl⟩ i
  exact hv i

private theorem map_add_intUniformPMF_apply (B : ℕ) (δ x : ℤ) :
    ((intUniformPMF B).map (· + δ)) x = intUniformPMF B (x - δ) := by
  rw [PMF.map_apply, tsum_eq_single (x - δ)]
  · simp
  · intro y hy; exact ite_eq_right fun h => hy (by omega)

private theorem card_filter_shift_le (B : ℕ) (δ : ℤ) :
    ((Finset.Icc (-(B : ℤ)) B).filter fun x => x - δ ∉ Finset.Icc (-(B : ℤ)) B).card ≤
      δ.natAbs := by
  rcases le_or_gt 0 δ with hδ | hδ
  · have hsub : (Finset.Icc (-(B : ℤ)) B).filter (fun x => x - δ ∉ Finset.Icc (-(B : ℤ)) B) ⊆
        Finset.Ico (-(B : ℤ)) (-(B : ℤ) + δ) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and_or, not_le, Finset.mem_Ico] at hx ⊢
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ico]; omega)
  · have hsub : (Finset.Icc (-(B : ℤ)) B).filter (fun x => x - δ ∉ Finset.Icc (-(B : ℤ)) B) ⊆
        Finset.Ioc ((B : ℤ) + δ) (B : ℤ) := fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and_or, not_le, Finset.mem_Ioc] at hx ⊢
      omega
    exact (Finset.card_le_card hsub).trans (by rw [Int.card_Ioc]; omega)

/-- **1D integer smudging (`CloseTo`)**: shifting `intUniformPMF B` by `δ : ℤ` incurs statistical
distance at most `|δ| / (2 * B + 1)`. -/
theorem intUniform_shift_closeTo (B : ℕ) (δ : ℤ) :
    CloseTo (intUniformPMF B) ((intUniformPMF B).map (· + δ))
      (ENNReal.ofReal ((|δ| : ℝ) / (2 * (B : ℝ) + 1))) := by
  rw [closeTo_iff_tsum_tsub_le]
  let S : Finset ℤ := Finset.Icc (-(B : ℤ)) B
  let D : Finset ℤ := S.filter fun x => x - δ ∉ S
  have hpt (x : ℤ) :
      intUniformPMF B x - ((intUniformPMF B).map (· + δ)) x =
        if x ∈ D then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
    rw [map_add_intUniformPMF_apply, intUniformPMF_apply, intUniformPMF_apply]
    change (if x ∈ S then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) -
        (if x - δ ∈ S then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      if x ∈ D then ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ else 0
    by_cases hx : x ∈ S <;> by_cases hxd : x - δ ∈ S <;>
      simp only [D, Finset.mem_filter, hx, hxd, and_self, and_true, and_false, not_true_eq_false,
        not_false_eq_true, ↓reduceIte, tsub_self, tsub_zero, zero_tsub]
  have htsum :
      ∑' x : ℤ, (intUniformPMF B x - ((intUniformPMF B).map (· + δ)) x) =
        (D.card : ℝ≥0∞) * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    simp_rw [hpt]
    rw [tsum_eq_sum (s := D) (fun x hx => by simp [hx])]
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
  rw [htsum]
  have hcard : (D.card : ℝ≥0∞) ≤ (δ.natAbs : ℝ≥0∞) := Nat.cast_le.mpr (card_filter_shift_le B δ)
  have hle : (D.card : ℝ≥0∞) * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤
      (δ.natAbs : ℝ≥0∞) * ((2 * B + 1 : ℕ) : ℝ≥0∞)⁻¹ := by gcongr
  refine hle.trans_eq ?_
  have hden : (0 : ℝ) < 2 * (B : ℝ) + 1 := by positivity
  rw [ENNReal.ofReal_div_of_pos hden, div_eq_mul_inv]
  congr 1
  · rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ENNReal.ofReal_natCast]
  · rw [← ENNReal.ofReal_natCast (2 * B + 1)]; push_cast; rfl

/-- **1D integer smudging (total variation)**: half the Mathlib `tvDist` between `intUniformPMF B`
and its shift by `δ` is at most `|δ| / (2 * B + 1)`. -/
theorem intUniform_shift_tvDist_le (B : ℕ) (δ : ℤ) :
    MeasureTheory.tvDist (intUniformPMF B).toMeasure
        ((intUniformPMF B).map (· + δ)).toMeasure / 2 ≤
      (|δ| : ℝ) / (2 * (B : ℝ) + 1) := by
  have hnn : (0 : ℝ) ≤ (|δ| : ℝ) / (2 * (B : ℝ) + 1) := by positivity
  have h := (closeTo_ofReal_iff_tvDist_le hnn).mp (intUniform_shift_closeTo B δ)
  linarith

/-- **1D integer smudging (`dist` on any finite postprocessing)**: pushing `intUniformPMF B` and
its `δ`-shift through any map into a `Fintype` incurs statistical distance `≤ |δ| / (2 * B + 1)`. -/
theorem intUniform_shift_dist_le {β : Type*} [Fintype β] (B : ℕ) (δ : ℤ) (f : ℤ → β) :
    dist ((intUniformPMF B).map f) (((intUniformPMF B).map (· + δ)).map f) ≤
      (|δ| : ℝ) / (2 * (B : ℝ) + 1) :=
  (closeTo_ofReal_iff_dist_le (by positivity)).mp ((intUniform_shift_closeTo B δ).map f)

/-- **Polynomial smudging (`CloseTo`)**: for any `e : Negacyclic ℤ d` with `‖e‖_∞ ≤ B_e`,
shifting `polyUniformPMF d B_sm` by `+ e` incurs statistical distance at most
`(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_closeTo {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    CloseTo (polyUniformPMF d B_sm) ((polyUniformPMF d B_sm).map (· + e))
      (ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  have hcoord : ∀ j : Fin d,
      CloseTo (intUniformPMF B_sm) ((intUniformPMF B_sm).map (· + e.coeffs j))
        (ENNReal.ofReal ((B_e : ℝ) / (2 * (B_sm : ℝ) + 1))) := fun j =>
    (intUniform_shift_closeTo B_sm (e.coeffs j)).mono <|
      ENNReal.ofReal_le_ofReal <| div_le_div_of_nonneg_right
        (by exact_mod_cast he j) (by positivity)
  have hmap := (CloseTo.piFin hcoord).map Negacyclic.ofCoeffs
  have hlhs : (PMF.piFin fun _ : Fin d => intUniformPMF B_sm).map Negacyclic.ofCoeffs =
      polyUniformPMF d B_sm := by
    rw [PMF.piFin_const]; rfl
  have hrhs :
      (PMF.piFin fun j : Fin d => (intUniformPMF B_sm).map (· + e.coeffs j)).map
          Negacyclic.ofCoeffs =
        (polyUniformPMF d B_sm).map (· + e) := by
    rw [PMF.piFin_map, PMF.map_comp, polyUniformPMF, PMF.map_comp, PMF.piFin_const]
    congr 1
  rw [hlhs, hrhs] at hmap
  refine hmap.mono (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (Nat.cast_nonneg d), mul_div_assoc]

/-- **Polynomial smudging with subtraction (`CloseTo`)**: shifting `polyUniformPMF d B_sm` by `- e`
has the exact same statistical distance bound `(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_sub_closeTo {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    CloseTo (polyUniformPMF d B_sm) ((polyUniformPMF d B_sm).map (· - e))
      (ENNReal.ofReal (((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1))) := by
  have hneg : ∀ i : Fin d, |(-e).coeffs i| ≤ (B_e : ℤ) := fun i => by
    simpa [Negacyclic.coeffs_neg, abs_neg] using he i
  have hsub : (fun x : Negacyclic ℤ d => x - e) = (fun x => x + (-e)) :=
    funext fun x => sub_eq_add_neg x e
  rw [hsub]
  exact polySmudging_closeTo (-e) hneg

/-- **Polynomial smudging (`dist` on any finite postprocessing)**: pushing `polyUniformPMF d B_sm`
and its `e`-shift through any map `f : Negacyclic ℤ d → β` into a `Fintype` satisfies
`dist ≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_dist_le {β : Type*} [Fintype β] {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) (f : Negacyclic ℤ d → β) :
    dist ((polyUniformPMF d B_sm).map f) (((polyUniformPMF d B_sm).map (· + e)).map f) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  (closeTo_ofReal_iff_dist_le (by positivity)).mp ((polySmudging_closeTo e he).map f)

/-- **Modular polynomial smudging**: pushing `polyUniformPMF d B_sm` and its `e`-shift modulo `q`
via `castPoly` incurs statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem polySmudging_castPoly_dist_le {d q B_e B_sm : ℕ} [NeZero q] (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    dist ((polyUniformPMF d B_sm).map (castPoly (q := q)))
        (((polyUniformPMF d B_sm).map (· + e)).map (castPoly (q := q))) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  polySmudging_dist_le e he (castPoly (q := q))

/-! ## Section 2: 1-Round Threshold BFV & BGV Decryption -/

/-- Unified scaled partial decryption share `a * s_i + castPoly (scale • e_sm)`:
specializes to BFV at `scale = 1` and BGV at `scale = t`. -/
@[expose] def threshPartialScaled (scale : ℤ) {d q : ℕ} (ct : RLWECt d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  ct.1 * s_i + castPoly (scale • e_sm)

/-- 1-round threshold BFV partial decryption share `a * s_i + castPoly e_sm`. -/
@[expose] def threshBFVPartial {d q : ℕ} (ct : RLWECt d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  ct.1 * s_i + castPoly e_sm

/-- 1-round threshold BGV partial decryption share `a * s_i + castPoly (t • e_sm)`. -/
@[expose] def threshBGVPartial (t : ℕ) {d q : ℕ} (ct : RLWECt d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  ct.1 * s_i + castPoly ((t : ℤ) • e_sm)

theorem threshPartialScaled_one {d q : ℕ} (ct : RLWECt d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) :
    threshPartialScaled 1 ct s_i e_sm = threshBFVPartial ct s_i e_sm := by
  simp [threshPartialScaled, threshBFVPartial]

theorem threshPartialScaled_nat (t : ℕ) {d q : ℕ} (ct : RLWECt d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) :
    threshPartialScaled (t : ℤ) ct s_i e_sm = threshBGVPartial t ct s_i e_sm := rfl

/-- Combine partial decryption shares over a participating coalition `S`: `ct.2 - ∑ i ∈ S, p_i`. -/
@[expose] def threshCombine {d q : ℕ} {ι : Type*} (S : Finset ι) (ct : RLWECt d q)
    (partials : ι → Negacyclic (ZMod q) d) : Negacyclic (ZMod q) d :=
  ct.2 - ∑ i ∈ S, partials i

/-- Final threshold BFV decryption from combined partial decryptions (reusing `bfvDecrypt`). -/
@[expose] def threshBFVDecrypt (t : ℕ) {d q : ℕ} {ι : Type*} (S : Finset ι) (ct : RLWECt d q)
    (partials : ι → Negacyclic (ZMod q) d) : Negacyclic (ZMod t) d :=
  bfvDecrypt t 0 (0, threshCombine S ct partials)

/-- Final threshold BGV decryption from combined partial decryptions (reusing `bgvDecrypt`). -/
@[expose] def threshBGVDecrypt (t : ℕ) {d q : ℕ} {ι : Type*} (S : Finset ι) (ct : RLWECt d q)
    (partials : ι → Negacyclic (ZMod q) d) : Negacyclic (ZMod t) d :=
  bgvDecrypt t 0 (0, threshCombine S ct partials)

/-- Exact combined phase identity for `threshPartialScaled` whenever `∑ i ∈ S, s_share i = s`. -/
theorem threshCombine_scaled_eq {d q : ℕ} {ι : Type*} (S : Finset ι) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (s_share : ι → Negacyclic (ZMod q) d)
    (hs : ∑ i ∈ S, s_share i = s) (ct : RLWECt d q) (e_sm : ι → Negacyclic ℤ d) :
    threshCombine S ct (fun i => threshPartialScaled scale ct (s_share i) (e_sm i)) =
      rlwePhase s ct - castPoly (scale • ∑ i ∈ S, e_sm i) := by
  simp only [threshCombine, threshPartialScaled, rlwePhase, Finset.sum_add_distrib,
    ← Finset.mul_sum, hs, ← map_sum, ← Finset.smul_sum]
  abel

private theorem abs_sum_poly_le {d B : ℕ} {ι : Type*} (S : Finset ι)
    (e_sm : ι → Negacyclic ℤ d) (he : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B : ℤ))
    (k : Fin d) : |(∑ i ∈ S, e_sm i).coeffs k| ≤ (S.card : ℤ) * (B : ℤ) := by
  have hcoeff : (∑ i ∈ S, e_sm i).coeffs k = ∑ i ∈ S, (e_sm i).coeffs k := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha _ => simp [Finset.sum_cons]
  rw [hcoeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ S, |(e_sm i).coeffs k|
      ≤ ∑ _i ∈ S, (B : ℤ) := Finset.sum_le_sum fun i hi => he i hi k
    _ = (S.card : ℤ) * (B : ℤ) := by simp

/-- **General coalition threshold BFV decryption correctness**: any coalition `S` holding additive
shares `∑ i ∈ S, s_share i = s` recovers `m` whenever
`2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem threshBFV_decrypt_correct_of_sum {d t q B_e B_sm : ℕ} [NeZero t] [NeZero q]
    {ι : Type*} (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (e_sm : ι → Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q) :
    threshBFVDecrypt t S ct (fun i => threshBFVPartial ct (s_share i) (e_sm i)) = m := by
  let v_tot : Negacyclic ℤ d := e - ∑ i ∈ S, e_sm i
  have hph : rlwePhase 0
      (0, threshCombine S ct (fun i => threshBFVPartial ct (s_share i) (e_sm i))) =
      castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + v_tot) := by
    have hc := threshCombine_scaled_eq S 1 s s_share hs ct e_sm
    simp only [threshPartialScaled_one, one_smul] at hc
    rw [rlwePhase, mul_zero, sub_zero, hc, hphase, ← map_sub]
    simp only [v_tot, add_sub_assoc]
  refine bfvDecrypt_correct 0 _ m v_tot hph fun k => ?_
  have hv : |v_tot.coeffs k| ≤ (B_e : ℤ) + (S.card : ℤ) * (B_sm : ℤ) := by
    have htri := abs_sub (e.coeffs k) ((∑ i ∈ S, e_sm i).coeffs k)
    have h1 := he k
    have h2 := abs_sum_poly_le S e_sm hsm k
    simpa only [v_tot, Negacyclic.coeffs_sub, Pi.sub_apply] using htri.trans (add_le_add h1 h2)
  have hmul := mul_le_mul_of_nonneg_left hv (Int.natCast_nonneg t)
  have hq' : (2 : ℤ) * ((t : ℤ) * ((B_e : ℤ) + (S.card : ℤ) * (B_sm : ℤ)) +
      (bfvRem q t : ℤ) * (t - 1 : ℕ)) < (q : ℤ) := by
    unfold bfvRem; exact_mod_cast hq
  linarith

/-- **Additive `n`-of-`n` threshold BFV decryption correctness**: for `s = ∑ i : Fin n, s_share i`,
recovers `m` whenever `2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem threshBFV_decrypt_correct {d t q n B_e B_sm : ℕ} [NeZero t] [NeZero q]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : RLWECt d q)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i : Fin n, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (B_e + n * B_sm) + (q % t) * (t - 1)) < q) :
    threshBFVDecrypt t Finset.univ ct (fun i => threshBFVPartial ct (s_share i) (e_sm i)) = m :=
  threshBFV_decrypt_correct_of_sum Finset.univ s s_share hs ct m e e_sm hphase he
    (fun i _ => hsm i) (by simpa using hq)

/-- **Additive `n`-of-`n` threshold BFV decryption correctness when `t ∣ q`**: simplifies the noise
budget to `2 * (t * (B_e + n * B_sm)) < q`. -/
theorem threshBFV_decrypt_correct_of_dvd {d t q n B_e B_sm : ℕ} [NeZero t] [NeZero q]
    (hdvd : t ∣ q) (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : RLWECt d q)
    (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i : Fin n, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (B_e + n * B_sm)) < q) :
    threshBFVDecrypt t Finset.univ ct (fun i => threshBFVPartial ct (s_share i) (e_sm i)) = m :=
  threshBFV_decrypt_correct s s_share hs ct m e e_sm hphase he hsm
    (by rw [Nat.mod_eq_zero_of_dvd hdvd, zero_mul, add_zero]; exact hq)

/-- **General coalition threshold BGV decryption correctness**: any coalition `S` holding additive
shares `∑ i ∈ S, s_share i = s` recovers `m` whenever `2 * (B_e + S.card * t * B_sm) < q`. -/
theorem threshBGV_decrypt_correct_of_sum {d t q B_e B_sm : ℕ} [NeZero q]
    {ι : Type*} (S : Finset ι) (s : Negacyclic (ZMod q) d)
    (s_share : ι → Negacyclic (ZMod q) d) (hs : ∑ i ∈ S, s_share i = s)
    (ct : RLWECt d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : ι → Negacyclic ℤ d) (hphase : rlwePhase s ct = castPoly v)
    (hmod : castPoly (q := t) v = m) (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (B_e + S.card * t * B_sm) < q) :
    threshBGVDecrypt t S ct (fun i => threshBGVPartial t ct (s_share i) (e_sm i)) = m := by
  let v_tot : Negacyclic ℤ d := v - (t : ℤ) • ∑ i ∈ S, e_sm i
  have hph : rlwePhase 0
      (0, threshCombine S ct (fun i => threshBGVPartial t ct (s_share i) (e_sm i))) =
      castPoly v_tot := by
    have hc := threshCombine_scaled_eq S (t : ℤ) s s_share hs ct e_sm
    simp only [threshPartialScaled_nat] at hc
    rw [rlwePhase, mul_zero, sub_zero, hc, hphase, ← map_sub]
  have hmod' : castPoly (q := t) v_tot = m := by
    rw [map_sub, hmod, castPoly_smul_mod_self, sub_zero]
  refine bgvDecrypt_of_phase 0 _ v_tot m hph hmod' fun k => ?_
  have htri : |v_tot.coeffs k| ≤ |v.coeffs k| + (t : ℤ) * |(∑ i ∈ S, e_sm i).coeffs k| := by
    simpa only [v_tot, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg t)] using
      abs_sub (v.coeffs k) ((t : ℤ) * (∑ i ∈ S, e_sm i).coeffs k)
  have hsum := mul_le_mul_of_nonneg_left (abs_sum_poly_le S e_sm hsm k) (Int.natCast_nonneg t)
  have hq' : (2 : ℤ) * ((B_e : ℤ) + (S.card : ℤ) * (t : ℤ) * (B_sm : ℤ)) < (q : ℤ) := by
    exact_mod_cast hq
  have := hv k; linarith

/-- **Additive `n`-of-`n` threshold BGV decryption correctness**: for `s = ∑ i : Fin n, s_share i`,
recovers `m` whenever `2 * (B_e + n * t * B_sm) < q`. -/
theorem threshBGV_decrypt_correct {d t q n B_e B_sm : ℕ} [NeZero q]
    (s : Negacyclic (ZMod q) d) (s_share : Fin n → Negacyclic (ZMod q) d)
    (hs : ∑ i : Fin n, s_share i = s) (ct : RLWECt d q)
    (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d) (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly v) (hmod : castPoly (q := t) v = m)
    (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i : Fin n, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (B_e + n * t * B_sm) < q) :
    threshBGVDecrypt t Finset.univ ct (fun i => threshBGVPartial t ct (s_share i) (e_sm i)) = m :=
  threshBGV_decrypt_correct_of_sum Finset.univ s s_share hs ct v m e_sm hphase hmod hv
    (fun i _ => hsm i) (by simpa using hq)

/-! ### General Monotone Access Structure Threshold Decryption via `replicatedAccessScheme` -/

section ReplicatedThreshold

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- Canonical owner in an authorized coalition `S` for each maximal unqualified set
`T ∈ maxUnqual A`: a chosen party `i ∈ S` with `i ∉ T`, guaranteed to exist by
`exists_not_mem_of_authorized`. -/
@[expose] noncomputable def replicatedOwner (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (T : maxUnqual A) : Party :=
  Classical.choose (exists_not_mem_of_authorized A hS T.1 T.2)

theorem replicatedOwner_mem (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (T : maxUnqual A) :
    replicatedOwner A S hS T ∈ S :=
  (Classical.choose_spec (exists_not_mem_of_authorized A hS T.1 T.2)).1

theorem replicatedOwner_not_mem (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (T : maxUnqual A) :
    replicatedOwner A S hS T ∉ T.1 :=
  (Classical.choose_spec (exists_not_mem_of_authorized A hS T.1 T.2)).2

/-- Local conversion of party `i`'s replicated share into an additive share for authorized
coalition `S`: party `i` sums the replicated components `T` for which it is the canonical owner. -/
@[expose] noncomputable def replicatedEffectiveShare (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (S : Finset Party) (hS : A.authorized S) (i : Party) (sh : ReplicatedShare A G i) : G :=
  ∑ T : maxUnqual A,
    if h : replicatedOwner A S hS T = i then
      sh ⟨T.1, (mem_maxUnqualNotMem A i T.1).mpr ⟨T.2, h ▸ replicatedOwner_not_mem A S hS T⟩⟩
    else 0

/-- Summing `replicatedEffectiveShare` over an authorized coalition `S` recovers the exact sum of
the underlying additive shares `shares : maxUnqual A → G`. -/
theorem sum_replicatedEffectiveShare_ofAdditive (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} [AddCommGroup G]
    (S : Finset Party) (hS : A.authorized S) (shares : maxUnqual A → G) :
    ∑ i ∈ S, replicatedEffectiveShare A S hS i (replicatedShareOfAdditive A shares i) =
      ∑ T : maxUnqual A, shares T := by
  simp only [replicatedEffectiveShare, replicatedShareOfAdditive, dite_eq_ite, Subtype.eta]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_eq_single (replicatedOwner A S hS T)]
  · simp
  · intro i _ hne; simp [hne.symm]
  · intro h; exact absurd (replicatedOwner_mem A S hS T) h

/-- Summing `replicatedEffectiveShare` over an authorized coalition `S` for `replicatedAccessScheme`
recovers the shared secret `s` exactly. -/
theorem sum_replicatedEffectiveShare (A : AccessStructure Party) [DecidablePred A.authorized]
    {G : Type*} [AddCommGroup G] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (r : ReplicatedKey A G) (s : G) :
    ∑ i ∈ S, replicatedEffectiveShare A S hS i
        ((replicatedAccessScheme A G hempty).share r s i) = s := by
  change ∑ i ∈ S, replicatedEffectiveShare A S hS i
      (replicatedShareOfAdditive A (replicatedAllShares A r s) i) = s
  rw [sum_replicatedEffectiveShare_ofAdditive A S hS, sum_replicatedAllShares A hempty r s]

/-- **General monotone access structure threshold BFV decryption correctness**: any authorized
coalition `S` under `replicatedAccessScheme` recovers `m` in 1 round whenever
`2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q`. -/
theorem threshBFV_replicated_decrypt_correct {d t q B_e B_sm : ℕ} [NeZero t] [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (r : ReplicatedKey A (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (e_sm : Party → Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (B_e + S.card * B_sm) + (q % t) * (t - 1)) < q) :
    threshBFVDecrypt t S ct
        (fun i => threshBFVPartial ct
          (replicatedEffectiveShare A S hS i
            ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i))
          (e_sm i)) = m :=
  threshBFV_decrypt_correct_of_sum S s _
    (sum_replicatedEffectiveShare A hempty S hS r s) ct m e e_sm hphase he hsm hq

/-- **General monotone access structure threshold BGV decryption correctness**: any authorized
coalition `S` under `replicatedAccessScheme` recovers `m` in 1 round whenever
`2 * (B_e + S.card * t * B_sm) < q`. -/
theorem threshBGV_replicated_decrypt_correct {d t q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (r : ReplicatedKey A (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d)
    (ct : RLWECt d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : Party → Negacyclic ℤ d) (hphase : rlwePhase s ct = castPoly v)
    (hmod : castPoly (q := t) v = m) (hv : ∀ k : Fin d, |v.coeffs k| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ k : Fin d, |(e_sm i).coeffs k| ≤ (B_sm : ℤ))
    (hq : 2 * (B_e + S.card * t * B_sm) < q) :
    threshBGVDecrypt t S ct
        (fun i => threshBGVPartial t ct
          (replicatedEffectiveShare A S hS i
            ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i))
          (e_sm i)) = m :=
  threshBGV_decrypt_correct_of_sum S s _
    (sum_replicatedEffectiveShare A hempty S hS r s) ct v m e_sm hphase hmod hv hsm hq

end ReplicatedThreshold

/-! ## Section 3: Unconditional Statistical Simulation (AJLA+ '12 Theorem 3.3) -/

/-! ### Independent Product Sampling over a `Finset` -/

/-- Independent draws from `μ : PMF β` indexed by a finite set `I : Finset α` (requires no
`Fintype β`, so it applies directly to `polyUniformPMF d B_sm` over `Negacyclic ℤ d`). -/
@[expose] noncomputable def iidFinset {α : Type*} {β : Type} (I : Finset α) (μ : PMF β) :
    PMF (I → β) :=
  (PMF.iid μ I.card).map fun v i => v (I.equivFin i)

private theorem iidFinset_apply {α : Type*} {β : Type} (I : Finset α) (μ : PMF β) (f : I → β) :
    iidFinset I μ f = ∏ i : I, μ (f i) := by
  let e : (Fin I.card → β) ≃ (I → β) := Equiv.piCongrLeft' (fun _ => β) I.equivFin.symm
  have hfun : (fun (v : Fin I.card → β) (i : I) => v (I.equivFin i)) = e := by
    ext v i; simp [e]
  rw [iidFinset, hfun, PMF.map_apply, tsum_eq_single (e.symm f)]
  · rw [ite_eq_left (e.apply_symm_apply f).symm, ← PMF.piFin_const, PMF.piFin_apply]
    exact Fintype.prod_equiv I.equivFin.symm _ _ fun k => by simp [e]
  · intro v hv
    exact ite_eq_right fun h => hv (e.injective (h.symm.trans (e.apply_symm_apply f).symm))

/-- Insert a single value `y` at coordinate `x₀ ∈ I` into a tuple `rest` on `I.erase x₀`. -/
@[expose] def combineFinsetElem {α : Type*} [DecidableEq α] {β : Type*}
    {I : Finset α} (x₀ : I) (y : β) (rest : ↥(I.erase x₀.1) → β) : I → β :=
  fun i => if h : i = x₀ then y
    else rest ⟨i.1, Finset.mem_erase.mpr ⟨fun heq => h (Subtype.ext heq), i.2⟩⟩

private theorem iidFinset_eq_bind_erase {α : Type*} [DecidableEq α] {β : Type}
    {I : Finset α} (x₀ : I) (μ : PMF β) :
    iidFinset I μ =
      (iidFinset (I.erase x₀.1) μ).bind fun rest => μ.map fun y => combineFinsetElem x₀ y rest := by
  ext f
  let rest₀ : ↥(I.erase x₀.1) → β := fun i => f ⟨i.1, (Finset.mem_erase.mp i.2).2⟩
  have hcomb : combineFinsetElem x₀ (f x₀) rest₀ = f := by
    ext i; by_cases h : i = x₀ <;> simp [combineFinsetElem, rest₀, h]
  have huniq : ∀ (rest : ↥(I.erase x₀.1) → β) (y : β),
      combineFinsetElem x₀ y rest = f → rest = rest₀ ∧ y = f x₀ := fun rest y h => by
    refine ⟨funext fun ⟨i, hi⟩ => ?_, ?_⟩
    · have hi' := congrFun h ⟨i, (Finset.mem_erase.mp hi).2⟩
      have hne : (⟨i, (Finset.mem_erase.mp hi).2⟩ : I) ≠ x₀ :=
        fun heq => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val heq)
      simpa [combineFinsetElem, rest₀, hne] using hi'
    · simpa [combineFinsetElem] using congrFun h x₀
  rw [iidFinset_apply, PMF.bind_apply, tsum_eq_single rest₀]
  · rw [PMF.map_apply, tsum_eq_single (f x₀), ite_eq_left hcomb.symm, iidFinset_apply, mul_comm]
    · rw [← Finset.mul_prod_erase Finset.univ (fun i : I => μ (f i)) (Finset.mem_univ x₀)]
      congr 1
      refine (Finset.prod_bij
        (fun (i : ↥(I.erase x₀.1)) _ => (⟨i.1, (Finset.mem_erase.mp i.2).2⟩ : I))
        ?_ ?_ ?_ fun _ _ => rfl).symm
      · intro ⟨i, hi⟩ _
        exact Finset.mem_erase.mpr
          ⟨fun h => (Finset.mem_erase.mp hi).1 (congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro ⟨i₁, _⟩ _ ⟨i₂, _⟩ _ h
        exact Subtype.ext (congrArg (fun x : I => x.1) h)
      · intro ⟨i, hi⟩ hmem
        exact ⟨⟨i, Finset.mem_erase.mpr
          ⟨fun heq => (Finset.mem_erase.mp hmem).1 (Subtype.ext heq), hi⟩⟩, Finset.mem_univ _, rfl⟩
    · intro y hy; exact ite_eq_right fun h => hy (huniq rest₀ y h.symm).2
  · intro rest hrest
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y; exact ite_eq_right fun h => hrest (huniq rest y h.symm).1

/-! ### Part 3A: Additive `n`-of-`n` Threshold Partial-Decryption Simulation -/

/-- Adversary transcript space for additive `n`-of-`n` 1-round threshold decryption: corrupt shares
`(s_i)_{i ∈ C}` paired with honest partial decryptions `(p_i)_{i ∈ univ \ C}`. -/
abbrev ThreshAdditiveView (d q : ℕ) {n : ℕ} (C : Finset (Fin n)) : Type :=
  ((i : C) → Negacyclic (ZMod q) d) × ((i : ↥(Finset.univ \ C)) → Negacyclic (ZMod q) d)

/-- Canonical honest party `h* ∉ C` for any proper corrupt coalition `C ≠ Finset.univ`. -/
@[expose] def canonicalHonest {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : Fin n :=
  (Finset.univ \ C).min' (Finset.sdiff_nonempty.mpr fun h => hC (Finset.eq_univ_iff_forall.mpr
    fun i => h (Finset.mem_univ i)))

theorem canonicalHonest_mem_sdiff {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    canonicalHonest C hC ∈ Finset.univ \ C :=
  Finset.min'_mem _ _

theorem canonicalHonest_not_mem {n : ℕ} (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    canonicalHonest C hC ∉ C :=
  (Finset.mem_sdiff.mp (canonicalHonest_mem_sdiff C hC)).2

/-- Real 1-round threshold partial-decryption transcript under uniform additive `n`-of-`n` secret
sharing: adversary sees corrupt shares `(s_i)_{i ∈ C}` and honest partial decryptions
`(a * s_i + castPoly (scale • e_sm_i))_{i ∉ C}`. -/
@[expose] noncomputable def threshFHEAdditiveReal {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (C : Finset (Fin n)) : PMF (ThreshAdditiveView d q C) :=
  (ProbComp.eval (ProbComp.sampleAdditiveShares n s)).bind fun shares =>
    (iidFinset (Finset.univ \ C) (polyUniformPMF d B_sm)).map fun e_sm =>
      (fun i : C => shares i.1,
       fun i : ↥(Finset.univ \ C) => threshPartialScaled scale ct (shares i.1) (e_sm i))

/-- Simulator for honest partial decryptions given ONLY `(ct, target_pub, s_C)` (ZERO knowledge of
`s` or ciphertext error `e`): samples uniform shares for the non-canonical honest parties and
fresh smudging noise, setting the canonical honest party `h*`'s partial decryption via
`ct.2 - target_pub - ∑_{i ≠ h*} ct.1 * s_i + castPoly (scale • e_sm_{h*})`. -/
@[expose] noncomputable def threshFHEAdditiveSimOfCorrupt {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (ct : RLWECt d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (s_C : (i : C) → Negacyclic (ZMod q) d) :
    PMF ((i : ↥(Finset.univ \ C)) → Negacyclic (ZMod q) d) :=
  let hstar := canonicalHonest C hC
  (PMF.uniformOfFintype ((i : ↥((Finset.univ \ C).erase hstar)) → Negacyclic (ZMod q) d)).bind
    fun s_rem =>
      (iidFinset (Finset.univ \ C) (polyUniformPMF d B_sm)).map fun e_sm i =>
        if hi : i.1 = hstar then
          ct.2 - target_pub - (∑ j : C, ct.1 * s_C j) -
            (∑ j : ↥((Finset.univ \ C).erase hstar), ct.1 * s_rem j) +
            castPoly (scale • e_sm i)
        else
          threshPartialScaled scale ct
            (s_rem ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩) (e_sm i)

/-- Full simulated additive `n`-of-`n` partial-decryption transcript: samples corrupt shares
uniformly and runs `threshFHEAdditiveSimOfCorrupt`. -/
@[expose] noncomputable def threshFHEAdditiveSim {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (ct : RLWECt d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (ThreshAdditiveView d q C) :=
  (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
    (threshFHEAdditiveSimOfCorrupt scale B_sm ct target_pub C hC s_C).map (s_C, ·)

/-- Real additive `n`-of-`n` BFV partial-decryption transcript (`scale = 1`). -/
@[expose] noncomputable def threshBFVAdditiveReal {d q n : ℕ} [NeZero q]
    (B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (C : Finset (Fin n)) :
    PMF (ThreshAdditiveView d q C) :=
  threshFHEAdditiveReal 1 B_sm s ct C

/-- Simulated additive `n`-of-`n` BFV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def threshBFVAdditiveSim {d t q n : ℕ} [NeZero q]
    (B_sm : ℕ) (ct : RLWECt d q) (m : Negacyclic (ZMod t) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (ThreshAdditiveView d q C) :=
  threshFHEAdditiveSim 1 B_sm ct (castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m)) C hC

/-- Real additive `n`-of-`n` BGV partial-decryption transcript (`scale = t`). -/
@[expose] noncomputable def threshBGVAdditiveReal {d q n : ℕ} [NeZero q]
    (t B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (C : Finset (Fin n)) :
    PMF (ThreshAdditiveView d q C) :=
  threshFHEAdditiveReal (t : ℤ) B_sm s ct C

/-- Simulated additive `n`-of-`n` BGV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def threshBGVAdditiveSim {d q n : ℕ} [NeZero q]
    (t B_sm : ℕ) (ct : RLWECt d q) (m : Negacyclic (ZMod t) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) : PMF (ThreshAdditiveView d q C) :=
  threshFHEAdditiveSim (t : ℤ) B_sm ct (castPoly (centerLiftPoly m)) C hC

private def splitEraseEquiv {α : Type*} [DecidableEq α] {G : Type*} {U A : Finset α}
    (hAU : A ⊆ U) {x₀ : α} (hx₀A : x₀ ∉ A) :
    (((i : A) → G) × ((i : ↥((U \ A).erase x₀)) → G)) ≃ ((i : ↥(U.erase x₀)) → G) where
  toFun p i :=
    if hi : i.1 ∈ A then p.1 ⟨i.1, hi⟩
    else p.2 ⟨i.1, Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp i.2).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp i.2).2, hi⟩⟩⟩
  invFun f :=
    (fun i => f ⟨i.1, Finset.mem_erase.mpr ⟨fun h => hx₀A (h ▸ i.2), hAU i.2⟩⟩,
     fun i => f ⟨i.1, Finset.mem_erase.mpr
       ⟨(Finset.mem_erase.mp i.2).1, (Finset.mem_sdiff.mp (Finset.mem_erase.mp i.2).2).1⟩⟩)
  left_inv p := by
    ext ⟨i, hi⟩
    · simp [hi]
    · have hiA : i ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).2
      simp [hiA]
  right_inv f := by
    ext ⟨i, hi⟩; by_cases hiA : i ∈ A <;> simp [hiA]

private theorem sum_splitEraseEquiv {α : Type*} [DecidableEq α] {G : Type*} [AddCommMonoid G]
    {U A : Finset α} (hAU : A ⊆ U) {x₀ : α} (hx₀A : x₀ ∉ A)
    (p : ((i : A) → G) × ((i : ↥((U \ A).erase x₀)) → G)) :
    ∑ i : ↥(U.erase x₀), splitEraseEquiv hAU hx₀A p i =
      (∑ i : A, p.1 i) + ∑ i : ↥((U \ A).erase x₀), p.2 i := by
  classical
  have hpart : U.erase x₀ = A ∪ (U \ A).erase x₀ := by
    ext i; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun ⟨hne, hiU⟩ => by by_cases hiA : i ∈ A <;> simp [hiA, hne, hiU],
      fun h => h.elim (fun hiA => ⟨fun heq => hx₀A (heq ▸ hiA), hAU hiA⟩)
        (fun ⟨hne, hiU, _⟩ => ⟨hne, hiU⟩)⟩
  have hdisj : Disjoint A ((U \ A).erase x₀) :=
    Finset.disjoint_left.mpr fun i hiA hiR =>
      (Finset.mem_sdiff.mp (Finset.mem_erase.mp hiR).2).2 hiA
  let g : α → G := fun i =>
    if hi : i ∈ U.erase x₀ then splitEraseEquiv hAU hx₀A p ⟨i, hi⟩ else 0
  have h1 : ∑ i : ↥(U.erase x₀), splitEraseEquiv hAU hx₀A p i = ∑ i ∈ U.erase x₀, g i := by
    rw [← Finset.sum_attach (U.erase x₀)]
    exact Finset.sum_congr rfl fun ⟨i, hi⟩ _ => by simp only [g, dite_eq_left hi]
  rw [h1, hpart, Finset.sum_union hdisj]
  congr 1
  · rw [← Finset.sum_attach A]; refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
    have hi' : i ∈ U.erase x₀ := Finset.mem_erase.mpr ⟨fun h => hx₀A (h ▸ hi), hAU hi⟩
    simp only [g, dite_eq_left hi', splitEraseEquiv, Equiv.coe_fn_mk, dite_eq_left hi]
  · rw [← Finset.sum_attach ((U \ A).erase x₀)]; refine Finset.sum_congr rfl fun ⟨i, hi⟩ _ => ?_
    have hi' : i ∈ U.erase x₀ := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hi).1, (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).1⟩
    have hiA : i ∉ A := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).2
    simp only [g, dite_eq_left hi', splitEraseEquiv, Equiv.coe_fn_mk, dite_eq_right hiA]

private def additiveBuild {d q n : ℕ} (scale : ℤ) (ct : RLWECt d q)
    (target_pub : Negacyclic (ZMod q) d) (C : Finset (Fin n)) (hC : C ≠ Finset.univ)
    (s_C : (i : C) → Negacyclic (ZMod q) d)
    (s_rem : (i : ↥((Finset.univ \ C).erase (canonicalHonest C hC))) → Negacyclic (ZMod q) d)
    (e_rem : ↥((Finset.univ \ C).erase (canonicalHonest C hC)) → Negacyclic ℤ d)
    (z : Negacyclic ℤ d) : ThreshAdditiveView d q C :=
  let hstar := canonicalHonest C hC
  (s_C, fun i =>
    if hi : i.1 = hstar then
      ct.2 - target_pub - (∑ j : C, ct.1 * s_C j) -
        (∑ j : ↥((Finset.univ \ C).erase hstar), ct.1 * s_rem j) + castPoly (scale • z)
    else
      threshPartialScaled scale ct (s_rem ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩)
        (e_rem ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩))

private theorem threshFHEAdditiveReal_eq_bind {d q n : ℕ} [NeZero q] [NeZero n]
    (scale : ℤ) (B_sm : ℕ) (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = target_pub + castPoly (scale • e))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    threshFHEAdditiveReal scale B_sm s ct C =
      (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
        (PMF.uniformOfFintype
            ((i : ↥((Finset.univ \ C).erase (canonicalHonest C hC))) → Negacyclic (ZMod q) d)).bind
          fun s_rem =>
            (iidFinset ((Finset.univ \ C).erase (canonicalHonest C hC))
                (polyUniformPMF d B_sm)).bind fun e_rem =>
              ((polyUniformPMF d B_sm).map (· - e)).map
                (additiveBuild scale ct target_pub C hC s_C s_rem e_rem) := by
  let Rq := Negacyclic (ZMod q) d
  let hstar := canonicalHonest C hC
  let hstar_sdiff : ↥(Finset.univ \ C) := ⟨hstar, canonicalHonest_mem_sdiff C hC⟩
  let eqv := splitEraseEquiv (G := Rq) (Finset.subset_univ C) (canonicalHonest_not_mem C hC)
  rw [threshFHEAdditiveReal, ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase hstar s,
    ← PMF.uniformOfFintype_map_equiv eqv, ← PMF.uniformOfFintype_prod, PMF.bind_map,
    PMF.bind_map, PMF.bind_bind]
  refine congrArg _ (funext fun s_C => ?_)
  rw [PMF.bind_map]
  refine congrArg _ (funext fun s_rem => ?_)
  dsimp only [Function.comp_apply]
  rw [iidFinset_eq_bind_erase hstar_sdiff, PMF.map_bind]
  refine congrArg _ (funext fun e_rem => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1; funext z
  refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)
  · have hne : i ≠ canonicalHonest C hC := fun h => canonicalHonest_not_mem C hC (h ▸ hi)
    dsimp only [Function.comp_apply, additiveBuild]
    rw [ProbComp.completeSharesErase, dite_eq_right hne]
    simp only [eqv, splitEraseEquiv, Equiv.coe_fn_mk, dite_eq_left hi]
  · by_cases hih : i = canonicalHonest C hC
    · have hsum : ∑ k : ↥(Finset.univ.erase hstar), eqv (s_C, s_rem) k =
          (∑ j : C, s_C j) + ∑ j : ↥((Finset.univ \ C).erase hstar), s_rem j :=
        sum_splitEraseEquiv (Finset.subset_univ C) (canonicalHonest_not_mem C hC) (s_C, s_rem)
      have hct1s : ct.1 * s = ct.2 - target_pub - castPoly (scale • e) := by
        have := congrArg (ct.2 - ·) hphase
        simp only [rlwePhase] at this; linear_combination this
      have hsub_eq : (⟨i, hi⟩ : ↥(Finset.univ \ C)) = hstar_sdiff := Subtype.ext hih
      dsimp only [Function.comp_apply, additiveBuild]
      rw [dite_eq_left hih, hsub_eq, combineFinsetElem, dite_eq_left rfl, hih,
        threshPartialScaled, ProbComp.completeSharesErase, dite_eq_left rfl, hsum, mul_sub,
        mul_add, Finset.mul_sum, Finset.mul_sum, hct1s, smul_sub, map_sub]
      abel
    · have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
      have hsub_ne : (⟨i, hi⟩ : ↥(Finset.univ \ C)) ≠ hstar_sdiff :=
        fun h => hih (congrArg Subtype.val h)
      dsimp only [Function.comp_apply, additiveBuild]
      rw [dite_eq_right hih, combineFinsetElem, dite_eq_right hsub_ne,
        ProbComp.completeSharesErase, dite_eq_right hih]
      simp only [eqv, splitEraseEquiv, Equiv.coe_fn_mk, dite_eq_right hiC]

private theorem threshFHEAdditiveSim_eq_bind {d q n : ℕ} [NeZero q]
    (scale : ℤ) (B_sm : ℕ) (ct : RLWECt d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    threshFHEAdditiveSim scale B_sm ct target_pub C hC =
      (PMF.uniformOfFintype ((i : C) → Negacyclic (ZMod q) d)).bind fun s_C =>
        (PMF.uniformOfFintype
            ((i : ↥((Finset.univ \ C).erase (canonicalHonest C hC))) → Negacyclic (ZMod q) d)).bind
          fun s_rem =>
            (iidFinset ((Finset.univ \ C).erase (canonicalHonest C hC))
                (polyUniformPMF d B_sm)).bind fun e_rem =>
              (polyUniformPMF d B_sm).map
                (additiveBuild scale ct target_pub C hC s_C s_rem e_rem) := by
  let hstar := canonicalHonest C hC
  let hstar_sdiff : ↥(Finset.univ \ C) := ⟨hstar, canonicalHonest_mem_sdiff C hC⟩
  rw [threshFHEAdditiveSim]
  refine congrArg _ (funext fun s_C => ?_)
  rw [threshFHEAdditiveSimOfCorrupt, PMF.map_bind]
  refine congrArg _ (funext fun s_rem => ?_)
  rw [iidFinset_eq_bind_erase hstar_sdiff, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun e_rem => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1; funext z
  refine Prod.ext rfl (funext fun ⟨i, hi⟩ => ?_)
  by_cases hih : i = canonicalHonest C hC
  · subst hih; simp [additiveBuild, combineFinsetElem, hstar_sdiff, hstar]
  · have hsub_ne : (⟨i, hi⟩ : ↥(Finset.univ \ C)) ≠ hstar_sdiff :=
      fun h => hih (congrArg Subtype.val h)
    simp [additiveBuild, hih, combineFinsetElem, hsub_ne]

/-- **AJLA+ '12 Theorem 3.3 (Unified Additive `n`-of-`n` Statistical Simulation)**:
for any ciphertext with `rlwePhase s ct = target_pub + castPoly (scale • e)` (`‖e‖_∞ ≤ B_e`) and
any proper corrupt coalition `C ≠ univ`, the real and simulated 1-round partial-decryption
transcripts have statistical distance at most `(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem threshFHE_partialDecrypt_sim_dist_le {d q n B_e B_sm : ℕ} [NeZero q] [NeZero n]
    (scale : ℤ) (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (threshFHEAdditiveReal scale B_sm s ct C)
        (threshFHEAdditiveSim scale B_sm ct target_pub C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  refine (closeTo_ofReal_iff_dist_le (by positivity)).mp ?_
  rw [threshFHEAdditiveReal_eq_bind scale B_sm s ct target_pub e hphase C hC,
    threshFHEAdditiveSim_eq_bind scale B_sm ct target_pub C hC]
  refine CloseTo.bind_right _ fun s_C _ => CloseTo.bind_right _ fun s_rem _ =>
    CloseTo.bind_right _ fun e_rem _ => ?_
  exact ((polySmudging_sub_closeTo e he).map
    (additiveBuild scale ct target_pub C hC s_C s_rem e_rem)).symm

/-- **AJLA+ '12 Theorem 3.3 (Threshold BFV Additive Simulation)**: for any proper corrupt coalition
`C ≠ univ`, real and simulated BFV partial decryptions have statistical distance
`≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem threshBFV_partialDecrypt_sim_dist_le {d t q n B_e B_sm : ℕ} [NeZero q] [NeZero n]
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (threshBFVAdditiveReal B_sm s ct C) (threshBFVAdditiveSim B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  threshFHE_partialDecrypt_sim_dist_le 1 s ct (castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m)) e
    (by simpa only [map_add, one_smul] using hphase) he C hC

/-- **AJLA+ '12 Theorem 3.3 (Threshold BGV Additive Simulation)**: for any proper corrupt coalition
`C ≠ univ` and BGV phase `centerLiftPoly m + t • e` with `‖e‖_∞ ≤ B_e`, real and simulated BGV
partial decryptions have statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem threshBGV_partialDecrypt_sim_dist_le {d t q n B_e B_sm : ℕ} [NeZero q] [NeZero n]
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset (Fin n)) (hC : C ≠ Finset.univ) :
    dist (threshBGVAdditiveReal t B_sm s ct C) (threshBGVAdditiveSim t B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  threshFHE_partialDecrypt_sim_dist_le (t : ℤ) s ct (castPoly (centerLiftPoly m)) e
    (by simpa only [map_add] using hphase) he C hC

/-! ### Part 3B: General Monotone Access Structure Simulation via `replicatedAccessScheme` -/

section ReplicatedSimulation

variable {Party : Type*} [Fintype Party] [DecidableEq Party]

/-- Adversary transcript space for replicated-SS 1-round threshold decryption: `C`'s replicated
shares paired with the honest decryptors' partial decryptions over `S \ C`. -/
abbrev ThreshReplicatedView (A : AccessStructure Party) [DecidablePred A.authorized]
    (d q : ℕ) (S C : Finset Party) : Type _ :=
  ((i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.1) ×
    ((i : ↥(S \ C)) → Negacyclic (ZMod q) d)

/-- Canonical hidden maximal unqualified set `T* ∈ hiddenShares A C` for any unauthorized corrupt
coalition `C` (`¬ A.authorized C`). -/
@[expose] noncomputable def canonicalHiddenSet (A : AccessStructure Party)
    [DecidablePred A.authorized] (C : Finset Party) (hC : ¬ A.authorized C) : Finset Party :=
  Classical.choose (hiddenShares_nonempty A hC)

theorem canonicalHiddenSet_mem (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) :
    canonicalHiddenSet A C hC ∈ hiddenShares A C :=
  Classical.choose_spec (hiddenShares_nonempty A hC)

theorem canonicalHiddenSet_mem_maxUnqual (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) :
    canonicalHiddenSet A C hC ∈ maxUnqual A :=
  ((mem_hiddenShares A C _).mp (canonicalHiddenSet_mem A C hC)).1

theorem subset_canonicalHiddenSet (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) :
    C ⊆ canonicalHiddenSet A C hC :=
  ((mem_hiddenShares A C _).mp (canonicalHiddenSet_mem A C hC)).2

/-- Canonical honest party in an authorized coalition `S` owning the hidden set `T* ⊇ C`:
necessarily satisfies `h* ∈ S \ C`. -/
@[expose] noncomputable def replicatedCanonicalHonest (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C) : Party :=
  replicatedOwner A S hS ⟨canonicalHiddenSet A C hC, canonicalHiddenSet_mem_maxUnqual A C hC⟩

theorem replicatedCanonicalHonest_mem_sdiff (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C) :
    replicatedCanonicalHonest A S hS C hC ∈ S \ C :=
  Finset.mem_sdiff.mpr ⟨replicatedOwner_mem A S hS _, fun hiC =>
    replicatedOwner_not_mem A S hS _ (subset_canonicalHiddenSet A C hC hiC)⟩

/-- Extract the distinct visible shares `(T : visibleShares A C) → G` deterministically from
coalition `C`'s replicated share tuple `(i : C) → ReplicatedShare A G i.1`. -/
@[expose] noncomputable def extractVisibleShares (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} (C : Finset Party)
    (s_C : (i : C) → ReplicatedShare A G i.1) (T : visibleShares A C) : G :=
  let h := (mem_visibleShares_iff_exists A C T.1).mp T.2
  let i : Party := Classical.choose h.2
  have hi : i ∈ C ∧ i ∉ T.1 := Classical.choose_spec h.2
  s_C ⟨i, hi.1⟩ ⟨T.1, (mem_maxUnqualNotMem A i T.1).mpr ⟨h.1, hi.2⟩⟩

@[simp] theorem extractVisibleShares_replicateView (A : AccessStructure Party)
    [DecidablePred A.authorized] {G : Type*} (C : Finset Party)
    (vis : (T : visibleShares A C) → G) :
    extractVisibleShares A C (replicateView A C vis) = vis := by
  ext ⟨T, hT⟩; simp [extractVisibleShares, replicateView]

/-- Combine visible shares on `visibleShares A C` with remaining hidden shares outside `T*`
into a single assignment on `(maxUnqual A).erase T*`. -/
@[expose] noncomputable def replicatedVal {G : Type*} (A : AccessStructure Party)
    [DecidablePred A.authorized] (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (U : ↥((maxUnqual A).erase (canonicalHiddenSet A C hC))) : G :=
  if hvis : U.1 ∈ visibleShares A C then vis ⟨U.1, hvis⟩
  else
    hid_rem ⟨U.1, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp U.2).1,
      (mem_hiddenShares A C U.1).mpr ⟨(Finset.mem_erase.mp U.2).2,
        by_contra fun hnot => hvis ((mem_visibleShares A C U.1).mpr
          ⟨(Finset.mem_erase.mp U.2).2, hnot⟩)⟩⟩⟩

/-- Effective additive share of party `i` from maximal unqualified sets outside `T*`. -/
@[expose] noncomputable def replicatedEff {G : Type*} [AddCommGroup G] (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (i : Party) : G :=
  ∑ U : ↥((maxUnqual A).erase (canonicalHiddenSet A C hC)),
    if replicatedOwner A S hS ⟨U.1, (Finset.mem_erase.mp U.2).2⟩ = i then
      replicatedVal A C hC vis hid_rem U
    else 0

/-- Real 1-round threshold partial-decryption transcript under `replicatedUniformAccessScheme` for
arbitrary monotone access structure `A`, authorized decrypting coalition `S`, and corrupt coalition
`C`: adversary sees `(replicatedShare_i)_{i ∈ C}` and honest partial decryptions `(p_i)` over
`S \ C`. -/
@[expose] noncomputable def threshFHEReplicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (C : Finset Party) :
    PMF (ThreshReplicatedView A d q S C) :=
  (PMF.uniformOfFintype (ReplicatedKey A (Negacyclic (ZMod q) d))).bind fun r =>
    (iidFinset (S \ C) (polyUniformPMF d B_sm)).map fun e_sm =>
      (fun i : C => (replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.1,
       fun i : ↥(S \ C) =>
         threshPartialScaled scale ct
           (replicatedEffectiveShare A S hS i.1
             ((replicatedAccessScheme A (Negacyclic (ZMod q) d) hempty).share r s i.1))
           (e_sm i))

/-- Simulator for honest partial decryptions in `replicatedAccessScheme` given ONLY
`(ct, target_pub, s_C)` (ZERO knowledge of `s` or ciphertext error `e`): extracts `vis` from `s_C`,
samples remaining hidden shares outside `T*` uniformly, and sets `h*`'s partial decryption so that
the total combines to `ct.2 - target_pub + castPoly (scale • e_sm_{h*})`. -/
@[expose] noncomputable def threshFHEReplicatedSimOfCorrupt {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (ct : RLWECt d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (s_C : (i : C) → ReplicatedShare A (Negacyclic (ZMod q) d) i.1) :
    PMF ((i : ↥(S \ C)) → Negacyclic (ZMod q) d) :=
  let Tstar := canonicalHiddenSet A C hC
  let hstar := replicatedCanonicalHonest A S hS C hC
  let vis := extractVisibleShares A C s_C
  (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase Tstar)) → Negacyclic (ZMod q) d)).bind
    fun hid_rem =>
      let eff := replicatedEff A S hS C hC vis hid_rem
      (iidFinset (S \ C) (polyUniformPMF d B_sm)).map fun e_sm i =>
        if i.1 = hstar then
          ct.2 - target_pub - (∑ j ∈ S.erase hstar, ct.1 * eff j) + castPoly (scale • e_sm i)
        else
          threshPartialScaled scale ct (eff i.1) (e_sm i)

/-- Full simulated replicated-SS partial-decryption transcript: samples `C`'s corrupt view from its
exact secret-independent distribution `(uniformOfFintype _).map (replicateView A C)` and runs
`threshFHEReplicatedSimOfCorrupt`. -/
@[expose] noncomputable def threshFHEReplicatedSim {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (ct : RLWECt d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C) : PMF (ThreshReplicatedView A d q S C) :=
  ((PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).map
      (replicateView A C)).bind fun s_C =>
    (threshFHEReplicatedSimOfCorrupt A S hS scale B_sm ct target_pub C hC s_C).map (s_C, ·)

/-- Real replicated-SS threshold BFV partial-decryption transcript (`scale = 1`). -/
@[expose] noncomputable def threshBFVReplicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (C : Finset Party) :
    PMF (ThreshReplicatedView A d q S C) :=
  threshFHEReplicatedReal A hempty S hS 1 B_sm s ct C

/-- Simulated replicated-SS threshold BFV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def threshBFVReplicatedSim {d t q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (B_sm : ℕ)
    (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (C : Finset Party) (hC : ¬ A.authorized C) :
    PMF (ThreshReplicatedView A d q S C) :=
  threshFHEReplicatedSim A S hS 1 B_sm ct (castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m)) C hC

/-- Real replicated-SS threshold BGV partial-decryption transcript (`scale = t`). -/
@[expose] noncomputable def threshBGVReplicatedReal {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (t B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (C : Finset Party) :
    PMF (ThreshReplicatedView A d q S C) :=
  threshFHEReplicatedReal A hempty S hS (t : ℤ) B_sm s ct C

/-- Simulated replicated-SS threshold BGV partial-decryption transcript given `(ct, m)`. -/
@[expose] noncomputable def threshBGVReplicatedSim {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (t B_sm : ℕ)
    (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (C : Finset Party) (hC : ¬ A.authorized C) :
    PMF (ThreshReplicatedView A d q S C) :=
  threshFHEReplicatedSim A S hS (t : ℤ) B_sm ct (castPoly (centerLiftPoly m)) C hC

private theorem replicatedAllShares_uniform_eq_completeErase {G : Type} [AddCommGroup G] [Fintype G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) (s : G) :
    let Tstar := canonicalHiddenSet A C hC
    (PMF.uniformOfFintype (ReplicatedKey A G)).map (fun r => replicatedAllShares A r s) =
      (PMF.uniformOfFintype ((T : visibleShares A C) → G)).bind fun vis =>
        (PMF.uniformOfFintype ((T : ↥((hiddenShares A C).erase Tstar)) → G)).map fun hid_rem =>
          fun T : maxUnqual A =>
            if h : T.1 = Tstar then
              s - ∑ U : ↥((maxUnqual A).erase Tstar), replicatedVal A C hC vis hid_rem U
            else
              replicatedVal A C hC vis hid_rem ⟨T.1, Finset.mem_erase.mpr ⟨h, T.2⟩⟩ := by
  classical
  dsimp only
  let Tstar := canonicalHiddenSet A C hC
  let hTstar : Tstar ∈ maxUnqual A := canonicalHiddenSet_mem_maxUnqual A C hC
  have : NeZero (maxUnqual A).card := ⟨(Finset.card_pos.mpr ⟨Tstar, hTstar⟩).ne'⟩
  let eFin : maxUnqual A ≃ Fin (maxUnqual A).card := (maxUnqual A).equivFin
  let kstar : Fin (maxUnqual A).card := eFin ⟨Tstar, hTstar⟩
  have hvis_sub : visibleShares A C ⊆ maxUnqual A := Finset.filter_subset _ _
  have hTstar_nvis : Tstar ∉ visibleShares A C :=
    fun h => ((mem_visibleShares A C Tstar).mp h).2 (subset_canonicalHiddenSet A C hC)
  have hsdiff_eq : maxUnqual A \ visibleShares A C = hiddenShares A C := by
    ext T; simp only [Finset.mem_sdiff, mem_visibleShares, mem_hiddenShares]; tauto
  let eqErase : ↥((maxUnqual A).erase Tstar) ≃ ↥(Finset.univ.erase kstar) :=
    { toFun := fun T => ⟨eFin ⟨T.1, (Finset.mem_erase.mp T.2).2⟩, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp T.2).1 (congrArg Subtype.val (eFin.injective h)),
          Finset.mem_univ _⟩⟩
      invFun := fun k => ⟨(eFin.symm k.1).1, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp k.2).1 (by
          have : eFin.symm k.1 = ⟨Tstar, hTstar⟩ := Subtype.ext h
          exact eFin.symm.injective (this.trans (eFin.symm_apply_apply _).symm)),
          (eFin.symm k.1).2⟩⟩
      left_inv := fun ⟨T, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨k, _⟩ => Subtype.ext (by simp) }
  let eqSplit :
      (((T : visibleShares A C) → G) × ((T : ↥((hiddenShares A C).erase Tstar)) → G)) ≃
      ((k : ↥(Finset.univ.erase kstar)) → G) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrLeft' (fun _ => G)
      (Equiv.subtypeEquivRight fun T => by simp [hsdiff_eq]))).trans
      ((splitEraseEquiv hvis_sub hTstar_nvis).trans (Equiv.piCongrLeft' (fun _ => G) eqErase))
  have hsample :
      (PMF.uniformOfFintype (ReplicatedKey A G)).map (fun r => replicatedAllShares A r s) =
        (ProbComp.eval (ProbComp.sampleAdditiveShares (maxUnqual A).card s)).map
          (fun f T => f (eFin T)) := by
    rw [ProbComp.sampleAdditiveShares, ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp]; rfl
  rw [hsample, ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase kstar s,
    ← PMF.uniformOfFintype_map_equiv eqSplit, ← PMF.uniformOfFintype_prod,
    PMF.map_bind, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun vis => ?_)
  rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]
  congr 1; funext hid_rem; ext ⟨T, hT⟩
  have hval_eq : ∀ U : ↥((maxUnqual A).erase Tstar),
      eqSplit (vis, hid_rem) (eqErase U) = replicatedVal A C hC vis hid_rem U := fun U => by
    simp only [eqSplit, Equiv.trans_apply, Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply,
      splitEraseEquiv, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      replicatedVal]
    by_cases hvis : U.1 ∈ visibleShares A C
    · simp [hvis]
    · simp only [hvis, ↓reduceDIte]; rfl
  by_cases hEq : T = Tstar
  · subst hEq
    have hk : eFin ⟨Tstar, hT⟩ = kstar := rfl
    simp only [Function.comp_apply, ↓reduceDIte, ProbComp.completeSharesErase, hk, Tstar]
    congr 1
    exact (Fintype.sum_equiv eqErase _ _ fun U => (hval_eq U).symm).symm
  · have hkne : eFin ⟨T, hT⟩ ≠ kstar := fun h => hEq (congrArg Subtype.val (eFin.injective h))
    simp only [Tstar] at hEq
    simp only [Function.comp_apply, ProbComp.completeSharesErase, hkne, hEq, ↓reduceDIte]
    exact hval_eq ⟨T, Finset.mem_erase.mpr ⟨hEq, hT⟩⟩

private theorem replicated_eff_sum_erase {G : Type*} [AddCommGroup G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G) :
    let Tstar := canonicalHiddenSet A C hC
    let hstar := replicatedCanonicalHonest A S hS C hC
    ∑ U : ↥((maxUnqual A).erase Tstar), replicatedVal A C hC vis hid_rem U =
      replicatedEff A S hS C hC vis hid_rem hstar +
        ∑ j ∈ S.erase hstar, replicatedEff A S hS C hC vis hid_rem j := by
  dsimp only
  have hhstar : replicatedCanonicalHonest A S hS C hC ∈ S :=
    (Finset.mem_sdiff.mp (replicatedCanonicalHonest_mem_sdiff A S hS C hC)).1
  rw [Finset.add_sum_erase S (replicatedEff A S hS C hC vis hid_rem) hhstar]
  simp only [replicatedEff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_eq_single (replicatedOwner A S hS ⟨U.1, (Finset.mem_erase.mp U.2).2⟩)]
  · simp
  · intro j _ hne; simp [hne.symm]
  · intro h; exact absurd (replicatedOwner_mem A S hS _) h

private noncomputable def replicatedBuild {d q : ℕ} (A : AccessStructure Party)
    [DecidablePred A.authorized] (S : Finset Party) (hS : A.authorized S)
    (scale : ℤ) (ct : RLWECt d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C)
    (vis : (T : visibleShares A C) → Negacyclic (ZMod q) d)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) →
      Negacyclic (ZMod q) d)
    (e_rem : ↥((S \ C).erase (replicatedCanonicalHonest A S hS C hC)) → Negacyclic ℤ d)
    (z : Negacyclic ℤ d) : ThreshReplicatedView A d q S C :=
  let hstar := replicatedCanonicalHonest A S hS C hC
  let eff := replicatedEff A S hS C hC vis hid_rem
  (replicateView A C vis, fun i =>
    if hi : i.1 = hstar then
      ct.2 - target_pub - (∑ j ∈ S.erase hstar, ct.1 * eff j) + castPoly (scale • z)
    else
      threshPartialScaled scale ct (eff i.1) (e_rem ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩))

private noncomputable def replicatedFullShares {G : Type*} [AddCommGroup G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (C : Finset Party) (hC : ¬ A.authorized C) (s : G)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G)
    (T : maxUnqual A) : G :=
  let Tstar := canonicalHiddenSet A C hC
  if h : T.1 = Tstar then
    s - ∑ U : ↥((maxUnqual A).erase Tstar), replicatedVal A C hC vis hid_rem U
  else replicatedVal A C hC vis hid_rem ⟨T.1, Finset.mem_erase.mpr ⟨h, T.2⟩⟩

private theorem replicatedEffectiveShare_split_hidden {G : Type*} [AddCommGroup G]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (C : Finset Party) (hC : ¬ A.authorized C) (s : G)
    (vis : (T : visibleShares A C) → G)
    (hid_rem : (T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) → G) (i : Party) :
    let Tstar := canonicalHiddenSet A C hC
    let hTstar := canonicalHiddenSet_mem_maxUnqual A C hC
    let hstar := replicatedCanonicalHonest A S hS C hC
    replicatedEffectiveShare A S hS i
        (replicatedShareOfAdditive A (replicatedFullShares A C hC s vis hid_rem) i) =
      (if hstar = i then replicatedFullShares A C hC s vis hid_rem ⟨Tstar, hTstar⟩ else 0) +
        replicatedEff A S hS C hC vis hid_rem i := by
  dsimp only
  let Tstar := canonicalHiddenSet A C hC
  let hTstar : Tstar ∈ maxUnqual A := canonicalHiddenSet_mem_maxUnqual A C hC
  simp only [replicatedEffectiveShare, replicatedShareOfAdditive, dite_eq_ite, Subtype.eta,
    replicatedEff]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨Tstar, hTstar⟩ : maxUnqual A))]
  congr 1
  refine Finset.sum_bij (fun (U : maxUnqual A) hU =>
      (⟨U.1, Finset.mem_erase.mpr
        ⟨fun heq => (Finset.mem_erase.mp hU).1 (Subtype.ext heq), U.2⟩⟩ :
        ↥((maxUnqual A).erase Tstar)))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun x : ↥((maxUnqual A).erase Tstar) => x.1) h))
    (fun U _ => ⟨⟨U.1, (Finset.mem_erase.mp U.2).2⟩,
      Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp U.2).1 (congrArg Subtype.val heq),
        Finset.mem_univ _⟩, rfl⟩)
    fun U hU => by
      have hne : U.1 ≠ canonicalHiddenSet A C hC :=
        fun heq => (Finset.mem_erase.mp hU).1 (Subtype.ext heq)
      simp [replicatedFullShares, hne]

private theorem threshFHEReplicatedReal_eq_bind {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = target_pub + castPoly (scale • e))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    threshFHEReplicatedReal A hempty S hS scale B_sm s ct C =
      (PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).bind fun vis =>
        (PMF.uniformOfFintype
            ((T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) →
              Negacyclic (ZMod q) d)).bind fun hid_rem =>
          (iidFinset ((S \ C).erase (replicatedCanonicalHonest A S hS C hC))
              (polyUniformPMF d B_sm)).bind fun e_rem =>
            ((polyUniformPMF d B_sm).map (· - e)).map
              (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem) := by
  let Rq := Negacyclic (ZMod q) d
  let hstar := replicatedCanonicalHonest A S hS C hC
  let hstar_sdiff : ↥(S \ C) := ⟨hstar, replicatedCanonicalHonest_mem_sdiff A S hS C hC⟩
  have hfactor : threshFHEReplicatedReal A hempty S hS scale B_sm s ct C =
      ((PMF.uniformOfFintype (ReplicatedKey A Rq)).map (fun r => replicatedAllShares A r s)).bind
        fun shares => (iidFinset (S \ C) (polyUniformPMF d B_sm)).map fun e_sm =>
          (fun i : C => replicatedShareOfAdditive A shares i.1,
           fun i : ↥(S \ C) => threshPartialScaled scale ct
             (replicatedEffectiveShare A S hS i.1 (replicatedShareOfAdditive A shares i.1))
             (e_sm i)) := by rw [threshFHEReplicatedReal, PMF.bind_map]; rfl
  rw [hfactor, replicatedAllShares_uniform_eq_completeErase A C hC s, PMF.bind_bind]
  refine congrArg _ (funext fun vis => ?_)
  rw [PMF.bind_map]; refine congrArg _ (funext fun hid_rem => ?_)
  dsimp only [Function.comp_apply]; rw [iidFinset_eq_bind_erase hstar_sdiff, PMF.map_bind]
  refine congrArg _ (funext fun e_rem => ?_)
  rw [PMF.map_comp, PMF.map_comp]; congr 1; funext z
  let full := replicatedFullShares A C hC s vis hid_rem
  refine Prod.ext (funext fun ⟨i, hiC⟩ => funext fun ⟨T, hT⟩ => ?_)
    (funext fun ⟨i, hiSC⟩ => ?_)
  · have hTne : T ≠ canonicalHiddenSet A C hC := fun heq =>
      ((mem_maxUnqualNotMem A i T).mp hT).2 (heq ▸ subset_canonicalHiddenSet A C hC hiC)
    have hTvis : T ∈ visibleShares A C := (mem_visibleShares_iff_exists A C T).mpr
      ⟨((mem_maxUnqualNotMem A i T).mp hT).1, i, hiC, ((mem_maxUnqualNotMem A i T).mp hT).2⟩
    dsimp only [Function.comp_apply, replicatedBuild, replicateView, replicatedShareOfAdditive,
      replicatedVal]
    rw [dite_eq_right hTne, dite_eq_left hTvis]
  · by_cases hih : i = hstar
    · have heff_h : replicatedEffectiveShare A S hS hstar (replicatedShareOfAdditive A full hstar) =
          s - ∑ j ∈ S.erase hstar, replicatedEff A S hS C hC vis hid_rem j := by
        rw [replicatedEffectiveShare_split_hidden A S hS C hC s vis hid_rem hstar, ite_eq_left rfl]
        simp only [replicatedFullShares, ↓reduceDIte]
        rw [replicated_eff_sum_erase A S hS C hC vis hid_rem]; abel
      have hct1s : ct.1 * s = ct.2 - target_pub - castPoly (scale • e) := by
        have := congrArg (ct.2 - ·) hphase
        simp only [rlwePhase] at this; linear_combination this
      have hsub_eq : (⟨i, hiSC⟩ : ↥(S \ C)) = hstar_sdiff := Subtype.ext hih
      change threshPartialScaled scale ct
          (replicatedEffectiveShare A S hS i (replicatedShareOfAdditive A full i))
          (combineFinsetElem hstar_sdiff z e_rem ⟨i, hiSC⟩) =
        (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem (z - e)).2 ⟨i, hiSC⟩
      dsimp only [replicatedBuild]
      rw [dite_eq_left hih, hsub_eq, combineFinsetElem, dite_eq_left rfl, hih,
        threshPartialScaled, heff_h, mul_sub, Finset.mul_sum, hct1s, smul_sub, map_sub]; abel
    · have hsub_ne : (⟨i, hiSC⟩ : ↥(S \ C)) ≠ hstar_sdiff :=
        fun h => hih (congrArg Subtype.val h)
      have hfull_eq : replicatedEffectiveShare A S hS i (replicatedShareOfAdditive A full i) =
          replicatedEff A S hS C hC vis hid_rem i := by
        rw [replicatedEffectiveShare_split_hidden A S hS C hC s vis hid_rem i,
          ite_eq_right (Ne.symm hih), zero_add]
      change threshPartialScaled scale ct
          (replicatedEffectiveShare A S hS i (replicatedShareOfAdditive A full i))
          (combineFinsetElem hstar_sdiff z e_rem ⟨i, hiSC⟩) =
        (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem (z - e)).2 ⟨i, hiSC⟩
      dsimp only [replicatedBuild]
      rw [dite_eq_right hih, combineFinsetElem, dite_eq_right hsub_ne, hfull_eq]

private theorem threshFHEReplicatedSim_eq_bind {d q : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ) (B_sm : ℕ)
    (ct : RLWECt d q) (target_pub : Negacyclic (ZMod q) d)
    (C : Finset Party) (hC : ¬ A.authorized C) :
    threshFHEReplicatedSim A S hS scale B_sm ct target_pub C hC =
      (PMF.uniformOfFintype ((T : visibleShares A C) → Negacyclic (ZMod q) d)).bind fun vis =>
        (PMF.uniformOfFintype
            ((T : ↥((hiddenShares A C).erase (canonicalHiddenSet A C hC))) →
              Negacyclic (ZMod q) d)).bind fun hid_rem =>
          (iidFinset ((S \ C).erase (replicatedCanonicalHonest A S hS C hC))
              (polyUniformPMF d B_sm)).bind fun e_rem =>
            (polyUniformPMF d B_sm).map
              (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem) := by
  let hstar := replicatedCanonicalHonest A S hS C hC
  let hstar_sdiff : ↥(S \ C) := ⟨hstar, replicatedCanonicalHonest_mem_sdiff A S hS C hC⟩
  rw [threshFHEReplicatedSim, PMF.bind_map]
  refine congrArg _ (funext fun vis => ?_)
  dsimp only [Function.comp_apply, threshFHEReplicatedSimOfCorrupt]
  rw [extractVisibleShares_replicateView, PMF.map_bind]
  refine congrArg _ (funext fun hid_rem => ?_)
  rw [iidFinset_eq_bind_erase hstar_sdiff, PMF.map_bind, PMF.map_bind]
  refine congrArg _ (funext fun e_rem => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  congr 1; funext z
  refine Prod.ext rfl (funext fun ⟨i, hiSC⟩ => ?_)
  by_cases hih : i = replicatedCanonicalHonest A S hS C hC
  · subst hih; simp [replicatedBuild, combineFinsetElem, hstar_sdiff, hstar]
  · have hsub_ne : (⟨i, hiSC⟩ : ↥(S \ C)) ≠ hstar_sdiff :=
      fun h => hih (congrArg Subtype.val h)
    simp [replicatedBuild, hih, combineFinsetElem, hsub_ne]

/-- **AJLA+ '12 Theorem 3.3 (General Monotone Access Structure Statistical Simulation)**:
for ANY monotone access structure `A` (`¬ A.authorized ∅`), ANY authorized decrypting coalition
`S`, and ANY unauthorized corrupt coalition `C`, the real and simulated 1-round partial-decryption
transcripts under `replicatedUniformAccessScheme` have statistical distance at most
`(d * B_e : ℝ) / (2 * B_sm + 1)`. -/
theorem threshFHE_replicated_partialDecrypt_sim_dist_le {d q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S) (scale : ℤ)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q)
    (target_pub : Negacyclic (ZMod q) d) (e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = target_pub + castPoly (scale • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (threshFHEReplicatedReal A hempty S hS scale B_sm s ct C)
        (threshFHEReplicatedSim A S hS scale B_sm ct target_pub C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) := by
  refine (closeTo_ofReal_iff_dist_le (by positivity)).mp ?_
  rw [threshFHEReplicatedReal_eq_bind A hempty S hS scale B_sm s ct target_pub e hphase C hC,
    threshFHEReplicatedSim_eq_bind A S hS scale B_sm ct target_pub C hC]
  refine CloseTo.bind_right _ fun vis _ => CloseTo.bind_right _ fun hid_rem _ =>
    CloseTo.bind_right _ fun e_rem _ => ?_
  exact ((polySmudging_sub_closeTo e he).map
    (replicatedBuild A S hS scale ct target_pub C hC vis hid_rem e_rem)).symm

/-- **AJLA+ '12 Theorem 3.3 (Threshold BFV General Access Structure Simulation)**:
statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)` against any unauthorized coalition `C`. -/
theorem threshBFV_replicated_partialDecrypt_sim_dist_le {d t q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m + e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (threshBFVReplicatedReal A hempty S hS B_sm s ct C)
        (threshBFVReplicatedSim A S hS B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  threshFHE_replicated_partialDecrypt_sim_dist_le A hempty S hS 1 s ct
    (castPoly ((bfvDelta q t : ℤ) • bfvPlainLift m)) e
    (by simpa only [map_add, one_smul] using hphase) he C hC

/-- **AJLA+ '12 Theorem 3.3 (Threshold BGV General Access Structure Simulation)**:
statistical distance `≤ (d * B_e : ℝ) / (2 * B_sm + 1)` against any unauthorized coalition `C`. -/
theorem threshBGV_replicated_partialDecrypt_sim_dist_le {d t q B_e B_sm : ℕ} [NeZero q]
    (A : AccessStructure Party) [DecidablePred A.authorized] (hempty : ¬ A.authorized ∅)
    (S : Finset Party) (hS : A.authorized S)
    (s : Negacyclic (ZMod q) d) (ct : RLWECt d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (hphase : rlwePhase s ct = castPoly (centerLiftPoly m + (t : ℤ) • e))
    (he : ∀ k : Fin d, |e.coeffs k| ≤ (B_e : ℤ))
    (C : Finset Party) (hC : ¬ A.authorized C) :
    dist (threshBGVReplicatedReal A hempty S hS t B_sm s ct C)
        (threshBGVReplicatedSim A S hS t B_sm ct m C hC) ≤
      ((d : ℝ) * (B_e : ℝ)) / (2 * (B_sm : ℝ) + 1) :=
  threshFHE_replicated_partialDecrypt_sim_dist_le A hempty S hS (t : ℤ) s ct
    (castPoly (centerLiftPoly m)) e (by simpa only [map_add] using hphase) he C hC

end ReplicatedSimulation

/-! ## Section 4: Concrete Non-Vacuity Witness (`d = 4, n = 3, t = 2, q = 2048`) -/

/-- Concrete secret key `s ∈ Negacyclic (ZMod 2048) 4` for `witness_threshFHE_d4_n3_t2_q2048`. -/
@[expose] def threshWitnessS : Negacyclic (ZMod 2048) 4 :=
  castPoly (Negacyclic.ofCoeffs ![1, 0, -1, 1])

/-- Concrete 3-party additive secret shares summing to `threshWitnessS`. -/
@[expose] def threshWitnessShares : Fin 3 → Negacyclic (ZMod 2048) 4 :=
  ![Negacyclic.ofCoeffs ![317, 1024, 511, 888],
    Negacyclic.ofCoeffs ![705, 512, 999, 123],
    threshWitnessS - Negacyclic.ofCoeffs ![317, 1024, 511, 888] -
      Negacyclic.ofCoeffs ![705, 512, 999, 123]]

/-- Concrete plaintext `m ∈ Negacyclic (ZMod 2) 4`. -/
@[expose] def threshWitnessM : Negacyclic (ZMod 2) 4 := Negacyclic.ofCoeffs ![1, 1, 0, 1]

/-- Concrete ciphertext mask `a ∈ Negacyclic (ZMod 2048) 4`. -/
@[expose] def threshWitnessA : Negacyclic (ZMod 2048) 4 :=
  Negacyclic.ofCoeffs ![19, 211, 777, 1543]

/-- Concrete encryption noise `e ∈ Negacyclic ℤ 4` with `‖e‖_∞ ≤ 1`. -/
@[expose] def threshWitnessE : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]

/-- Concrete per-party smudging noise polynomials with `‖e_sm i‖_∞ ≤ 64` (attaining `±64`). -/
@[expose] def threshWitnessSmudge : Fin 3 → Negacyclic ℤ 4 :=
  ![Negacyclic.ofCoeffs ![64, -32, 17, -64],
    Negacyclic.ofCoeffs ![-45, 64, -64, 21],
    Negacyclic.ofCoeffs ![12, -19, 64, -55]]

/-- Concrete `(2, 3)` threshold access structure on `Fin 3` (`A.authorized S ↔ 2 ≤ S.card`). -/
abbrev threshWitnessAccess : AccessStructure (Fin 3) :=
  AccessStructure.threshold (Fin 3) 2

/-- **Non-vacuity witness** at `d = 4, n = 3, t = 2, B_e = 1, B_sm = 64, q = 2048`:
verifies exact 3-party additive threshold BFV decryption (`772 < 2048`),
exact 3-party additive threshold BGV decryption (`774 < 2048`),
exact `(2, 3)` replicated-SS threshold BFV decryption for authorized coalition `S = {0, 1}`,
polynomial smudging TV distance `≤ 4 / 129`, and unconditional statistical simulation distance
`≤ 4 / 129` for BOTH 3-party additive decryption (against corrupt `{0, 1}`) and `(2, 3)`
replicated-SS decryption (against corrupt `{2}` with authorized `{0, 1}`). -/
theorem witness_threshFHE_d4_n3_t2_q2048 :
    let ct_bfv := bfvEncrypt 2 threshWitnessS threshWitnessA threshWitnessE threshWitnessM
    let ct_bgv := bgvEncrypt 2 threshWitnessS threshWitnessA threshWitnessE threshWitnessM
    let S2 : Finset (Fin 3) := {0, 1}
    let C1 : Finset (Fin 3) := {2}
    let C2 : Finset (Fin 3) := {0, 1}
    have hEmpty : ¬ threshWitnessAccess.authorized ∅ := threshold_not_authorized_empty (Fin 3) 1
    have hS2 : threshWitnessAccess.authorized S2 := by simp [threshWitnessAccess, S2]
    have hC1 : ¬ threshWitnessAccess.authorized C1 := by simp [threshWitnessAccess, C1]
    have hC2 : C2 ≠ Finset.univ := by decide
    threshBFVDecrypt 2 Finset.univ ct_bfv
        (fun i => threshBFVPartial ct_bfv (threshWitnessShares i) (threshWitnessSmudge i)) =
        threshWitnessM ∧
    threshBGVDecrypt 2 Finset.univ ct_bgv
        (fun i => threshBGVPartial 2 ct_bgv (threshWitnessShares i) (threshWitnessSmudge i)) =
        threshWitnessM ∧
    (∀ r : ReplicatedKey threshWitnessAccess (Negacyclic (ZMod 2048) 4),
      threshBFVDecrypt 2 S2 ct_bfv
        (fun i => threshBFVPartial ct_bfv
          (replicatedEffectiveShare threshWitnessAccess S2 hS2 i
            ((replicatedAccessScheme threshWitnessAccess _ hEmpty).share r threshWitnessS i))
          (threshWitnessSmudge i)) = threshWitnessM) ∧
    dist ((polyUniformPMF 4 64).map (castPoly (q := 2048)))
        (((polyUniformPMF 4 64).map (· + threshWitnessE)).map (castPoly (q := 2048))) ≤
        (4 : ℝ) / 129 ∧
    dist (threshBFVAdditiveReal 64 threshWitnessS ct_bfv C2)
        (threshBFVAdditiveSim 64 ct_bfv threshWitnessM C2 hC2) ≤ (4 : ℝ) / 129 ∧
    dist (threshBFVReplicatedReal threshWitnessAccess hEmpty S2 hS2 64 threshWitnessS ct_bfv C1)
        (threshBFVReplicatedSim threshWitnessAccess S2 hS2 64 ct_bfv threshWitnessM C1 hC1) ≤
        (4 : ℝ) / 129 := by
  dsimp only
  set ct_bfv := bfvEncrypt 2 threshWitnessS threshWitnessA threshWitnessE threshWitnessM
  set ct_bgv := bgvEncrypt 2 threshWitnessS threshWitnessA threshWitnessE threshWitnessM
  let S2 : Finset (Fin 3) := {0, 1}
  let C1 : Finset (Fin 3) := {2}
  let C2 : Finset (Fin 3) := {0, 1}
  have hEmpty : ¬ threshWitnessAccess.authorized ∅ := threshold_not_authorized_empty (Fin 3) 1
  have hS2 : threshWitnessAccess.authorized S2 := by simp [threshWitnessAccess, S2]
  have hC1 : ¬ threshWitnessAccess.authorized C1 := by simp [threshWitnessAccess, C1]
  have hC2 : C2 ≠ Finset.univ := by decide
  have hS2_card : S2.card = 2 := by decide
  have hsum : ∑ i : Fin 3, threshWitnessShares i = threshWitnessS := by
    simp only [Fin.sum_univ_three, threshWitnessShares, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    abel
  have he : ∀ k : Fin 4, |threshWitnessE.coeffs k| ≤ (1 : ℤ) := fun k => by fin_cases k <;> decide
  have hsm : ∀ (i : Fin 3) (k : Fin 4), |(threshWitnessSmudge i).coeffs k| ≤ (64 : ℤ) :=
    fun i k => by fin_cases i <;> fin_cases k <;> decide
  have hph_bfv : rlwePhase threshWitnessS ct_bfv =
      castPoly ((bfvDelta 2048 2 : ℤ) • bfvPlainLift threshWitnessM + threshWitnessE) :=
    rlwePhase_bfvEncrypt 2 threshWitnessS threshWitnessA threshWitnessE threshWitnessM
  have hph_bgv : rlwePhase threshWitnessS ct_bgv =
      castPoly (centerLiftPoly threshWitnessM + ((2 : ℕ) : ℤ) • threshWitnessE) :=
    rlwePhase_bgvEncrypt 2 threshWitnessS threshWitnessA threshWitnessE threshWitnessM
  have hv_bgv : ∀ k : Fin 4,
      |(centerLiftPoly threshWitnessM + ((2 : ℕ) : ℤ) • threshWitnessE).coeffs k| ≤ (3 : ℤ) :=
    fun k => by fin_cases k <;> decide
  have hmod_bgv :
      castPoly (q := 2) (centerLiftPoly threshWitnessM + ((2 : ℕ) : ℤ) • threshWitnessE) =
        threshWitnessM := by
    rw [map_add, castPoly_centerLiftPoly, castPoly_smul_mod_self, add_zero]
  have h4129 : (((4 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)) / (2 * ((64 : ℕ) : ℝ) + 1) = (4 : ℝ) / 129 := by
    norm_num
  have hq_rep : 2 * (2 * (1 + S2.card * 64) + 2048 % 2 * (2 - 1)) < 2048 := by
    rw [hS2_card]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact threshBFV_decrypt_correct threshWitnessS threshWitnessShares hsum ct_bfv
      threshWitnessM threshWitnessE threshWitnessSmudge hph_bfv he hsm (by decide)
  · exact threshBGV_decrypt_correct threshWitnessS threshWitnessShares hsum ct_bgv
      (centerLiftPoly threshWitnessM + ((2 : ℕ) : ℤ) • threshWitnessE) threshWitnessM
      threshWitnessSmudge hph_bgv hmod_bgv hv_bgv hsm (by decide)
  · intro r
    exact threshBFV_replicated_decrypt_correct threshWitnessAccess hEmpty S2 hS2 r
      threshWitnessS ct_bfv threshWitnessM threshWitnessE threshWitnessSmudge hph_bfv he
      (fun i _ => hsm i) hq_rep
  · exact (polySmudging_castPoly_dist_le (q := 2048) (B_e := 1) (B_sm := 64)
      threshWitnessE he).trans_eq h4129
  · exact (threshBFV_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      threshWitnessS ct_bfv threshWitnessM threshWitnessE hph_bfv he C2 hC2).trans_eq h4129
  · exact (threshBFV_replicated_partialDecrypt_sim_dist_le (B_e := 1) (B_sm := 64)
      threshWitnessAccess hEmpty S2 hS2 threshWitnessS ct_bfv threshWitnessM threshWitnessE
      hph_bfv he C1 hC1).trans_eq h4129

end PaperLib.InformationTheory.Cryptography.RingLWE
