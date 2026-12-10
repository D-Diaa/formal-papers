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

public import PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE.Basic
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Uniform.Translate
import Mathlib.Tactic.NormNum.Prime

/-!
# Fuzzy Private Set Intersection from VOLE: Soundness, Privacy, and Non-Vacuity

This module proves the soundness, sender privacy, receiver privacy, and concrete non-vacuity
properties of the unified execution distribution `fuzzyVOLEExecDist` (`fuzzyVOLELinf` and
`fuzzyVOLELp`) defined in
`PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE.Basic`, following
van Baarsen and Pu ([vanBaarsenP2025], ePrint 2025/911 / ASIACRYPT 2025; building on
[vanBaarsenP2024], [RindalS2021], and [GarimellaPRTY2021]).

## Main definitions

* `PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE.activeKeys1D`,
  `ActiveKeysRowInj`, `HasOutOfBallKeyCollision`: active 1D key set, active-key row injectivity,
  and the out-of-ball VOLE key-collision event.
* `witnessX`, `witnessY`, `witnessG`, `witnessKeyHash`, `witnessOP`, `witnessOQ`, `witnessH`,
  `witnessKeys`: concrete `d = 2, δ = 1, F = ZMod 29` non-vacuity witness parameters.

## Main results

* `voleIdealDist_decode_sub_eq_prob`, `voleIdealDist_oprfKey_collision_prob`: exact `1 / |F|`
  VOLE-OPRF key collision probability for distinct-row keys over `voleIdealDist`.
* `fuzzyVOLEExecDist_outOfBall_uniform`, `fuzzyVOLELinf_outOfBall_uniform`,
  `fuzzyVOLELp_outOfBall_uniform`: out-of-ball evaluation is within statistical distance
  `(2 * δ + 1) / |F|` of uniform on `F`.
* `fuzzyVOLELinf_keyCollision_le`, `fuzzyVOLELinf_pair_falsePositive_le`,
  `fuzzyVOLELinf_falsePositive_le`, `fuzzyVOLELinf_falsePositive_le_mul`: VOLE key-collision
  union bound `≤ nX * nY * (2 * δ + 1) / |F|` and end-to-end PSI false-positive bounds.
* `fuzzyVOLE_sender_private`: exact zero-error uniformity of the receiver's Round-1 view
  `((Δ_j, w_j), A_j = P_j - u_j)` via `voleIdealDist_map_senderView`.
* `fuzzyVOLE_receiver_private_of_separated_cond`, `fuzzyVOLE_receiver_private_of_separated`,
  `exists_collision_without_separation`: receiver privacy for `2δ`-separated sender sets (exact
  conditional uniformity and full statistical-distance bound on `fuzzyVOLEExecDist`) together with
  a sharpness counterexample when `2δ`-separation is omitted.
* `witness_fuzzyVOLE_d2_delta1_F29`: concrete joint non-vacuity witness over `ZMod 29`.

## References

* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection from VOLE*, ASIACRYPT 2025,
  LNCS, pp. 327–360, ePrint 2025/911][vanBaarsenP2025]
* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection with Large Hyperballs*, EUROCRYPT 2024,
  LNCS 14655, pp. 340–369][vanBaarsenP2024]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from Vector-OLE*,
  EUROCRYPT 2021, LNCS, pp. 901–930][RindalS2021]
* [G. Garimella, B. Pinkas, M. Rosulek, N. Trieu, A. Yanai, *Oblivious Key-Value Stores and
  Amplification for Private Set Intersection*, CRYPTO 2021, LNCS, pp. 395–425][GarimellaPRTY2021]
-/

public section

open Matrix Cslib.Crypto.Protocols.VOLE Cslib.Probability
open PaperLib.InformationTheory.Cryptography.ObliviousKeyValueStore
open scoped ENNReal Cslib.Probability.PMF

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE

/-! ### 1. VOLE key collisions, out-of-ball uniformity, and false-positive bounds -/

section Soundness

variable {K F : Type*} [Field F] [Fintype F] {d m mP mQ nX nY : ℕ}

/-- **Master VOLE collision lemma**: for any two keys with distinct OKVS rows and any function `f`
of `Δ`, the difference `decode v k₁ - decode v k₂` hits `f Δ` with probability exactly `1 / |F|`
over `voleIdealDist F m`. -/
theorem voleIdealDist_decode_sub_eq_prob
    (O : LinearOKVS K F m) {k₁ k₂ : K} (hrow : O.row k₁ ≠ O.row k₂) (f : F → F) :
    (voleIdealDist F m).toOuterMeasure
        {c | O.decode c.v k₁ - O.decode c.v k₂ = f c.delta} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  let L : (Fin m → F) →+ F :=
    { toFun := fun v ↦ O.decode v k₁ - O.decode v k₂
      map_zero' := by simp [LinearOKVS.decode]
      map_add' := fun v₁ v₂ ↦ by simp only [LinearOKVS.decode_add]; ring }
  have hL : Function.Surjective L := by
    have hne : O.row k₁ - O.row k₂ ≠ 0 := sub_ne_zero.2 hrow
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin m, (O.row k₁ - O.row k₂) idx ≠ 0 :=
      Function.ne_iff.1 hne
    have hidx' : O.row k₁ idx - O.row k₂ idx ≠ 0 := by simpa using hidx
    intro y
    refine ⟨Pi.single idx (y / (O.row k₁ idx - O.row k₂ idx)), ?_⟩
    have hval : L (Pi.single idx (y / (O.row k₁ idx - O.row k₂ idx))) =
        (O.row k₁ idx - O.row k₂ idx) * (y / (O.row k₁ idx - O.row k₂ idx)) := by
      simp only [L, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearOKVS.decode_eq_dotProduct,
        dotProduct_single]
      ring
    rw [hval, mul_div_cancel₀ y hidx']
  have hprob : ∀ Δ : F, (PMF.uniformOfFintype (Fin m → F)).toOuterMeasure
      {v | L v = f Δ} = (Fintype.card F : ℝ≥0∞)⁻¹ := fun Δ ↦ by
    have hset : {v | L v = f Δ} = (⇑L) ⁻¹' {f Δ} := rfl
    rw [hset, ← PMF.toOuterMeasure_map_apply, addMonoidHom_map_uniform L hL,
      PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  have hmap : (voleIdealDist F m).map
      (fun c ↦ (O.decode c.v k₁ - O.decode c.v k₂ = f c.delta)) =
      (PMF.uniformOfFintype (Fin m → F)).bind fun _u ↦
        (PMF.uniformOfFintype F).bind fun Δ ↦
          (PMF.uniformOfFintype (Fin m → F)).map fun v ↦ (L v = f Δ) := by
    simp only [voleIdealDist, pmf_norm]
    refine congrArg _ (funext fun u ↦ ?_)
    rw [PMF.bind_comm]
    rfl
  have hpre : {c : VOLECorrelation F m | O.decode c.v k₁ - O.decode c.v k₂ = f c.delta} =
      (fun c : VOLECorrelation F m ↦ (O.decode c.v k₁ - O.decode c.v k₂ = f c.delta)) ⁻¹' {True} :=
    Set.ext fun c ↦ by simp
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  simp only [PMF.toOuterMeasure_bind_apply]
  have hinner : ∀ Δ : F,
      ((PMF.uniformOfFintype (Fin m → F)).map fun v ↦ (L v = f Δ)).toOuterMeasure {True} =
        (Fintype.card F : ℝ≥0∞)⁻¹ := fun Δ ↦ by
    rw [PMF.toOuterMeasure_map_apply]
    have hpre' : (fun v ↦ (L v = f Δ)) ⁻¹' {True} = {v | L v = f Δ} := Set.ext fun v ↦ by simp
    rw [hpre']
    exact hprob Δ
  simp only [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Exact `1 / |F|` collision probability between `senderOPRF` at `k₂` and `receiverOPRF` at `k₁`
over `voleIdealDist F m` whenever `O.row k₁ ≠ O.row k₂`. -/
theorem voleIdealDist_oprfKey_collision_prob
    (O : LinearOKVS K F m) (H : K → F) (P : Fin m → F)
    {k₁ k₂ : K} (hrow : O.row k₁ ≠ O.row k₂) :
    (voleIdealDist F m).toOuterMeasure
        {c | senderOPRF O H c P k₂ = receiverOPRF O c k₁} =
      (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  have hinter : ∀ S : Set (VOLECorrelation F m),
      (voleIdealDist F m).toOuterMeasure S =
        (voleIdealDist F m).toOuterMeasure {c | c.Valid ∧ c ∈ S} := fun S ↦ by
    simp only [PMF.toOuterMeasure_apply]
    refine tsum_congr fun c ↦ ?_
    by_cases hmem : c ∈ (voleIdealDist F m).support
    · have hc : c.Valid := valid_of_mem_support_voleIdealDist hmem
      by_cases hS : c ∈ S <;> simp [hc, hS]
    · have h0 : voleIdealDist F m c = 0 := (PMF.apply_eq_zero_iff _ _).2 hmem
      rw [Set.indicator_apply, Set.indicator_apply]
      simp [h0]
  have hsub : {c : VOLECorrelation F m |
        c.Valid ∧ c ∈ {c | senderOPRF O H c P k₂ = receiverOPRF O c k₁}} =
      {c : VOLECorrelation F m | c.Valid ∧ c ∈
        {c | O.decode c.v k₂ - O.decode c.v k₁ = -(c.delta * (O.decode P k₂ - H k₂))}} := by
    ext c
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hc, heq⟩ ↦ ⟨hc, ?_⟩, fun ⟨hc, heq⟩ ↦ ⟨hc, ?_⟩⟩
    · rw [senderOPRF_eq O H hc, receiverOPRF, receiverOPRF] at heq
      linear_combination heq
    · rw [senderOPRF_eq O H hc, receiverOPRF, receiverOPRF]
      linear_combination heq
  rw [hinter, hsub, ← hinter]
  exact voleIdealDist_decode_sub_eq_prob O hrow.symm fun Δ ↦ -(Δ * (O.decode P k₂ - H k₂))

/-- The finite set of all 1D keys active in coordinate `j` across sender points `X` and receiver
queries `(Y, G)`. -/
@[expose] def activeKeys1D (δ : ℕ) (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ))
    (j : Fin d) : Finset (Key1D d) :=
  Finset.univ.image (senderKeys δ X j) ∪
    Finset.univ.biUnion fun k : Fin nY ↦
      Finset.univ.image fun i : Fin (2 * δ + 1) ↦ (G k, interval1D δ (Y k j) i)

/-- The first-layer OKVS `O_P` assigns distinct row vectors to distinct active keys in every
coordinate `j`. -/
@[expose] def ActiveKeysRowInj (O_P : LinearOKVS (Key1D d) F mP) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ)) : Prop :=
  ∀ j : Fin d, Set.InjOn O_P.row (activeKeys1D δ X Y G j : Set (Key1D d))

/-- Every non-matching pair `(a, k)` admits a coordinate `j*` in which `senderKey1D δ (X a) j*`
is disjoint from all `2 * δ + 1` receiver keys `(G k, interval1D δ (Y k j*) i)`. -/
theorem exists_miss_coord_of_not_match [NeZero d] {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} {a : Fin nX} {k : Fin nY}
    (hnot : ¬ (gridCell (2 * δ + 1) (X a) = G k ∧ X a ∈ ballLinf δ (Y k))) :
    ∃ j : Fin d, ∀ i : Fin (2 * δ + 1),
      senderKey1D δ (X a) j ≠ (G k, interval1D δ (Y k j) i) := by
  by_cases hcell : gridCell (2 * δ + 1) (X a) = G k
  · have hnb : ¬ X a ∈ ballLinf δ (Y k) := fun hb ↦ hnot ⟨hcell, hb⟩
    rw [mem_ballLinf_iff, not_forall] at hnb
    obtain ⟨j, hj⟩ := hnb
    refine ⟨j, fun i hi ↦ ?_⟩
    exact hj ((exists_interval1D_eq_iff δ (Y k j) (X a j)).1 ⟨i, (congrArg Prod.snd hi).symm⟩)
  · exact ⟨0, fun i hi ↦ hcell (congrArg Prod.fst hi)⟩

/-- Marginalizing `fuzzyVOLEExecDist` to a single query `k` retains `(P, c)` and query `k`'s
Phase-2 `(s_k, Q_k)`. -/
private theorem fuzzyVOLEExecDist_map_query [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ))
    (targets : Fin nY → F) (payload : Fin nY → Fin d → ℤ → F) (k : Fin nY) :
    (fuzzyVOLEExecDist O_P H O_Q δ X Y G targets payload).map
        (fun e ↦ ((e.storeP, e.vole), (e.shares k, e.storeQ k))) =
      (fuzzyVOLERound1Dist O_P H δ X).bind fun pc ↦
        (receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (targets k) (payload k) pc.1 pc.2).map
          fun sq ↦ (pc, sq) := by
  rw [fuzzyVOLEExecDist, PMF.map_bind]
  refine congrArg _ (funext fun pc ↦ ?_)
  rw [PMF.map_comp]
  have hfun : ((fun e : FuzzyVOLEExec F d mP mQ nY ↦
        ((e.storeP, e.vole), (e.shares k, e.storeQ k))) ∘
      (fun sq : Fin nY → (Fin d → F) × (Fin d → Fin mQ → F) ↦
        ⟨pc.1, pc.2, fun k' ↦ (sq k').1, fun k' ↦ (sq k').2⟩)) =
      ((pc, ·) ∘ (fun sq : Fin nY → (Fin d → F) × (Fin d → Fin mQ → F) ↦ sq k)) := rfl
  rw [hfun, ← PMF.map_comp, PMF.pi_map_eval]

/-- Replacing one coordinate `jStar` of a product `PMF.pi` by `PMF.pure a` equals updating that
coordinate after sampling with `PMF.pure b` at `jStar`. -/
private theorem pi_update_pure {α : Type*} [Finite α]
    (p : Fin d → PMF α) (jStar : Fin d) (a b : α) :
    PMF.pi (Function.update p jStar (PMF.pure a)) =
      (PMF.pi (Function.update p jStar (PMF.pure b))).map
        (fun f ↦ Function.update f jStar a) := by
  let g : Fin d → α → α := fun j x ↦ if j = jStar then a else x
  have hfun : (fun f : Fin d → α ↦ Function.update f jStar a) = fun f j ↦ g j (f j) := by
    funext f j
    by_cases hj : j = jStar
    · subst hj; simp [g]
    · simp [g, hj]
  rw [hfun, ← PMF.pi_map]
  congr 1
  funext j
  by_cases hj : j = jStar
  · subst hj
    simp only [Function.update_self, g, ↓reduceIte]
    exact (PMF.map_const (PMF.pure b) a).symm
  · simp only [Function.update_of_ne hj, g, hj, ↓reduceIte]
    exact (PMF.map_id (p j)).symm

/-- If one coordinate `jStar` of a product `PMF.pi` decodes to a uniform field element, then the
sum of coordinatewise decodings over all `j : Fin d` is exactly uniform in `F`. -/
private theorem pi_sum_decode_uniform
    (qDist : Fin d → PMF (Fin mQ → F)) (key : Fin d → F) (O_Q : LinearOKVS F F mQ)
    (jStar : Fin d) (hunif : (qDist jStar).map (fun Q ↦ O_Q.decode Q (key jStar)) =
      PMF.uniformOfFintype F) :
    (PMF.pi qDist).map (fun Q ↦ ∑ j : Fin d, O_Q.decode (Q j) (key j)) =
      PMF.uniformOfFintype F := by
  rw [(PMF.pi_bind_update qDist jStar).symm, PMF.map_bind]
  have hrest : (fun Qstar : Fin mQ → F ↦
        (PMF.pi (Function.update qDist jStar (PMF.pure Qstar))).map
          fun Q ↦ ∑ j : Fin d, O_Q.decode (Q j) (key j)) =
      fun Qstar : Fin mQ → F ↦
        (PMF.pi (Function.update qDist jStar (PMF.pure (0 : Fin mQ → F)))).map
          ((fun Q : Fin d → Fin mQ → F ↦ ∑ j : Fin d, O_Q.decode (Q j) (key j)) ∘
            fun f ↦ Function.update f jStar Qstar) :=
    funext fun Qstar ↦ by rw [pi_update_pure qDist jStar Qstar 0, PMF.map_comp]
  rw [hrest]
  simp_rw [PMF.map]
  rw [PMF.bind_comm]
  have hQstar : ∀ Qrest : Fin d → Fin mQ → F,
      ((qDist jStar).bind fun Qstar ↦
        PMF.pure (((fun Q : Fin d → Fin mQ → F ↦ ∑ j : Fin d, O_Q.decode (Q j) (key j)) ∘
          fun f ↦ Function.update f jStar Qstar) Qrest)) =
        PMF.uniformOfFintype F := fun Qrest ↦ by
    set off := ∑ j ∈ Finset.univ.erase jStar, O_Q.decode (Qrest j) (key j)
    have hsum : ∀ Qstar : Fin mQ → F,
        (((fun Q : Fin d → Fin mQ → F ↦ ∑ j : Fin d, O_Q.decode (Q j) (key j)) ∘
          fun f ↦ Function.update f jStar Qstar) Qrest) =
        O_Q.decode Qstar (key jStar) + off := fun Qstar ↦ by
      rw [Function.comp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ jStar),
        Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
    simp_rw [hsum]
    change (qDist jStar).map ((· + off) ∘ fun Qstar ↦ O_Q.decode Qstar (key jStar)) = _
    rw [← PMF.map_comp, hunif, show (· + off) = (Equiv.addRight off : F → F) from rfl,
      PMF.uniformOfFintype_map_equiv]
  simp only [Function.comp_apply] at hQstar ⊢
  simp only [hQstar, PMF.bind_const]

/-- Conditioned on a fixed `(P, c)` where `senderOPRFKey` misses all `2 * δ + 1` keys
`receiverOPRFKeys` in coordinate `j*`, the summed evaluation `fuzzyVOLEEval` is exactly uniform in
`F`. -/
private theorem receiverQueryPhase2Dist_eval_uniform [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ) {δ : ℕ}
    (hOQ : SeparatesNonMember O_Q (2 * δ + 1))
    (x y g : Fin d → ℤ) (target : F) (payload : Fin d → ℤ → F)
    (P : Fin d → Fin mP → F) (c : Fin d → VOLECorrelation F mP)
    {jStar : Fin d}
    (hmiss : ∀ i : Fin (2 * δ + 1),
      receiverOPRFKeys O_P H δ (c jStar) (P jStar) g (y jStar) i ≠
        senderOPRFKey O_P δ (c jStar) x jStar) :
    (receiverQueryPhase2Dist O_P H O_Q δ y g target payload P c).map
        (fun sq ↦ ∑ j : Fin d, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (c j) x j)) =
      PMF.uniformOfFintype F := by
  rw [receiverQueryPhase2Dist, PMF.map_bind]
  have hinner : ∀ s : Fin d → F,
      (((PMF.pi fun j : Fin d ↦
          let r := receiverOPRFKeys O_P H δ (c j) (P j) g (y j)
          let M := O_Q.rowMatrix r
          encodeDist M (rightInvOrZero M)
            (fun i ↦ payload j (interval1D δ (y j) i) + s j)).map fun Q ↦ (s, Q)).map
        fun sq ↦ ∑ j : Fin d, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (c j) x j)) =
        PMF.uniformOfFintype F := fun s ↦ by
    rw [PMF.map_comp]
    exact pi_sum_decode_uniform _ (fun j ↦ senderOPRFKey O_P δ (c j) x j) O_Q jStar
      (encodeDist_decode_uniform O_Q hOQ _ _ _ hmiss)
  simp only [hinner, PMF.bind_const]

/-- Probability over `fuzzyVOLERound1Dist` that `senderOPRFKey` collides with at least one of the
`2 * δ + 1` keys `receiverOPRFKeys` in coordinate `j*`. -/
private theorem round1_keyHit_prob_le
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (g : Fin d → ℤ) (y_j : ℤ) (a : Fin nX) (jStar : Fin d)
    (hrow : ∀ i : Fin (2 * δ + 1),
      O_P.row (senderKey1D δ (X a) jStar) ≠ O_P.row (g, interval1D δ y_j i)) :
    (fuzzyVOLERound1Dist O_P H δ X).toOuterMeasure
        {pc | ∃ i : Fin (2 * δ + 1),
          receiverOPRFKeys O_P H δ (pc.2 jStar) (pc.1 jStar) g y_j i =
            senderOPRFKey O_P δ (pc.2 jStar) (X a) jStar} ≤
      ((2 * δ + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  rw [fuzzyVOLERound1Dist]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun P ↦ ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun c : Fin d → VOLECorrelation F mP ↦ (P, c)) ⁻¹'
      {pc | ∃ i : Fin (2 * δ + 1),
        receiverOPRFKeys O_P H δ (pc.2 jStar) (pc.1 jStar) g y_j i =
          senderOPRFKey O_P δ (pc.2 jStar) (X a) jStar} =
      (fun c : Fin d → VOLECorrelation F mP ↦ c jStar) ⁻¹'
        (⋃ i : Fin (2 * δ + 1),
          {cj | senderOPRF O_P H cj (P jStar) (g, interval1D δ y_j i) =
            receiverOPRF O_P cj (senderKey1D δ (X a) jStar)}) := by
    ext c; simp [receiverOPRFKeys, receiverOPRFKey, senderOPRFKey]
  rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
  calc (voleIdealDist F mP).toOuterMeasure
        (⋃ i : Fin (2 * δ + 1),
          {cj | senderOPRF O_P H cj (P jStar) (g, interval1D δ y_j i) =
            receiverOPRF O_P cj (senderKey1D δ (X a) jStar)})
      ≤ ∑ i : Fin (2 * δ + 1), (voleIdealDist F mP).toOuterMeasure
          {cj | senderOPRF O_P H cj (P jStar) (g, interval1D δ y_j i) =
            receiverOPRF O_P cj (senderKey1D δ (X a) jStar)} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ = ∑ _i : Fin (2 * δ + 1), (Fintype.card F : ℝ≥0∞)⁻¹ :=
        Finset.sum_congr rfl fun i _ ↦
          voleIdealDist_oprfKey_collision_prob O_P H (P jStar) (hrow i)
    _ = ((2 * δ + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, div_eq_mul_inv]

/-- **Unified out-of-ball uniformity** (for arbitrary payload and targets): when `(X a, Y k, G k)`
is not a cell-aligned match, the evaluation distribution under `fuzzyVOLEExecDist` is within
statistical distance `(2 * δ + 1) / |F|` of uniform on `F`. -/
theorem fuzzyVOLEExecDist_outOfBall_uniform [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ : ℕ} {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)}
    (targets : Fin nY → F) (payload : Fin nY → Fin d → ℤ → F)
    (hOP : ActiveKeysRowInj O_P δ X Y G) (hOQ : SeparatesNonMember O_Q (2 * δ + 1))
    {a : Fin nX} {k : Fin nY}
    (hnot : ¬ (gridCell (2 * δ + 1) (X a) = G k ∧ X a ∈ ballLinf δ (Y k))) :
    dist ((fuzzyVOLEExecDist O_P H O_Q δ X Y G targets payload).map
        fun e ↦ fuzzyVOLEEval O_P O_Q δ e (X a) k) (PMF.uniformOfFintype F) ≤
      ((2 * δ + 1 : ℕ) : ℝ) / Fintype.card F := by
  classical
  obtain ⟨jStar, hjStar⟩ := exists_miss_coord_of_not_match hnot
  have hrow : ∀ i : Fin (2 * δ + 1),
      O_P.row (senderKey1D δ (X a) jStar) ≠ O_P.row (G k, interval1D δ (Y k jStar) i) := fun i h ↦
    hjStar i (hOP jStar
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) h)
  have hmap : (fuzzyVOLEExecDist O_P H O_Q δ X Y G targets payload).map
        (fun e ↦ fuzzyVOLEEval O_P O_Q δ e (X a) k) =
      (fuzzyVOLERound1Dist O_P H δ X).bind fun pc ↦
        (receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (targets k) (payload k) pc.1 pc.2).map
          fun sq ↦ ∑ j : Fin d, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j) := by
    have hcomp : (fun e : FuzzyVOLEExec F d mP mQ nY ↦ fuzzyVOLEEval O_P O_Q δ e (X a) k) =
        (fun p : ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) ×
            ((Fin d → F) × (Fin d → Fin mQ → F)) ↦
          ∑ j : Fin d, O_Q.decode (p.2.2 j) (senderOPRFKey O_P δ (p.1.2 j) (X a) j)) ∘
        (fun e ↦ ((e.storeP, e.vole), (e.shares k, e.storeQ k))) := rfl
    rw [hcomp, ← PMF.map_comp, fuzzyVOLEExecDist_map_query, PMF.map_bind]
    refine congrArg _ (funext fun pc ↦ ?_)
    rw [PMF.map_comp]; rfl
  rw [hmap]
  set bad : Set ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :=
    {pc | ∃ i : Fin (2 * δ + 1),
      receiverOPRFKeys O_P H δ (pc.2 jStar) (pc.1 jStar) (G k) (Y k jStar) i =
        senderOPRFKey O_P δ (pc.2 jStar) (X a) jStar}
  calc dist _ (PMF.uniformOfFintype F)
      ≤ ∑ pc, ((fuzzyVOLERound1Dist O_P H δ X) pc).toReal *
          dist ((receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (targets k) (payload k)
              pc.1 pc.2).map fun sq ↦
            ∑ j : Fin d, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j))
            (PMF.uniformOfFintype F) := PMF.dist_bind_left_le _ _ _
    _ ≤ ∑ pc, if pc ∈ bad then ((fuzzyVOLERound1Dist O_P H δ X) pc).toReal else 0 := by
        refine Finset.sum_le_sum fun pc _ ↦ ?_
        by_cases hpc : pc ∈ bad
        · simp only [hpc, ite_true]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF.dist_le_one _ _)
        · simp only [hpc, ite_false]
          have hmiss : ∀ i, receiverOPRFKeys O_P H δ (pc.2 jStar) (pc.1 jStar) (G k) (Y k jStar) i ≠
              senderOPRFKey O_P δ (pc.2 jStar) (X a) jStar := not_exists.1 hpc
          rw [receiverQueryPhase2Dist_eval_uniform O_P H O_Q hOQ (X a) (Y k) (G k)
            (targets k) (payload k) pc.1 pc.2 hmiss, dist_self, mul_zero]
    _ = ((fuzzyVOLERound1Dist O_P H δ X).toOuterMeasure bad).toReal := by
        rw [PMF.toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun pc _ ↦ ?_
        by_cases hpc : pc ∈ bad <;> simp [hpc]
    _ ≤ (((2 * δ + 1 : ℕ) : ℝ≥0∞) / Fintype.card F).toReal :=
        ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
          (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
          (round1_keyHit_prob_le O_P H δ X (G k) (Y k jStar) a jStar hrow)
    _ = ((2 * δ + 1 : ℕ) : ℝ) / Fintype.card F := by
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- **Out-of-ball uniformity for `fuzzyVOLELinf`**: when `(X a, Y k, G k)` is not a cell-aligned
match, the $L_\infty$ evaluation is within `(2 * δ + 1) / |F|` of uniform. -/
theorem fuzzyVOLELinf_outOfBall_uniform [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ : ℕ} {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} (keys : Fin nY → F)
    (hOP : ActiveKeysRowInj O_P δ X Y G) (hOQ : SeparatesNonMember O_Q (2 * δ + 1))
    {a : Fin nX} {k : Fin nY}
    (hnot : ¬ (gridCell (2 * δ + 1) (X a) = G k ∧ X a ∈ ballLinf δ (Y k))) :
    dist ((fuzzyVOLELinf O_P H O_Q δ X Y G keys).map
        fun e ↦ fuzzyVOLEEval O_P O_Q δ e (X a) k) (PMF.uniformOfFintype F) ≤
      ((2 * δ + 1 : ℕ) : ℝ) / Fintype.card F :=
  fuzzyVOLEExecDist_outOfBall_uniform O_P H O_Q keys (linfPayload nY d) hOP hOQ hnot

/-- **Out-of-ball uniformity for `fuzzyVOLELp`**: outside `ballLinf δ (Y k)`, the $L_p$ distance
share output is within `(2 * δ + 1) / |F|` of uniform. -/
theorem fuzzyVOLELp_outOfBall_uniform [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ p : ℕ} {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} (masks : Fin nY → F)
    (hOP : ActiveKeysRowInj O_P δ X Y G) (hOQ : SeparatesNonMember O_Q (2 * δ + 1))
    {a : Fin nX} {k : Fin nY}
    (hnot : ¬ (gridCell (2 * δ + 1) (X a) = G k ∧ X a ∈ ballLinf δ (Y k))) :
    dist ((fuzzyVOLELp O_P H O_Q δ p X Y G masks).map
        fun e ↦ fuzzyVOLEEval O_P O_Q δ e (X a) k) (PMF.uniformOfFintype F) ≤
      ((2 * δ + 1 : ℕ) : ℝ) / Fintype.card F :=
  fuzzyVOLEExecDist_outOfBall_uniform O_P H O_Q masks (lpPayload p Y) hOP hOQ hnot

/-- The bad key-collision event: some non-matching pair `(a, k)` hits at least one encoded
VOLE-OPRF key in every coordinate `j`. -/
@[expose] def HasOutOfBallKeyCollision (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F)
    (δ : ℕ) (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ))
    (e : FuzzyVOLEExec F d mP mQ nY) : Prop :=
  ∃ a : Fin nX, ∃ k : Fin nY,
    ¬ (gridCell (2 * δ + 1) (X a) = G k ∧ X a ∈ ballLinf δ (Y k)) ∧
    ∀ j : Fin d, ∃ i : Fin (2 * δ + 1),
      receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j) i =
        senderOPRFKey O_P δ (e.vole j) (X a) j

/-- Projecting `fuzzyVOLEExecDist` to `(e.storeP, e.vole)` recovers `fuzzyVOLERound1Dist`. -/
private theorem fuzzyVOLEExecDist_map_round1 [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ))
    (targets : Fin nY → F) (payload : Fin nY → Fin d → ℤ → F) :
    (fuzzyVOLEExecDist O_P H O_Q δ X Y G targets payload).map (fun e ↦ (e.storeP, e.vole)) =
      fuzzyVOLERound1Dist O_P H δ X := by
  rw [fuzzyVOLEExecDist, PMF.map_bind]
  have hconst : ∀ pc : (Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP),
      ((PMF.pi fun k : Fin nY ↦
          receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (targets k) (payload k) pc.1 pc.2).map
        fun sq ↦ (⟨pc.1, pc.2, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩ :
          FuzzyVOLEExec F d mP mQ nY)).map (fun e ↦ (e.storeP, e.vole)) =
        PMF.pure pc := fun pc ↦ by
    rw [PMF.map_comp]
    exact PMF.map_const _ pc
  simp only [hconst, PMF.bind_pure]

/-- **VOLE key-collision union bound (`fuzzyVOLELinf_keyCollision_le`)**: over the unified
execution `fuzzyVOLELinf`, the probability that any out-of-ball pair suffers a VOLE-OPRF key hit in
all coordinates is at most `nX * nY * (2 * δ + 1) / |F|`. -/
theorem fuzzyVOLELinf_keyCollision_le [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ : ℕ} (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ)) (keys : Fin nY → F)
    (hOP : ActiveKeysRowInj O_P δ X Y G) :
    (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
        {e | HasOutOfBallKeyCollision O_P H δ X Y G e} ≤
      ((nX * nY * (2 * δ + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hset : {e : FuzzyVOLEExec F d mP mQ nY | HasOutOfBallKeyCollision O_P H δ X Y G e} =
      ⋃ p : Fin nX × Fin nY,
        {e : FuzzyVOLEExec F d mP mQ nY |
          ¬ (gridCell (2 * δ + 1) (X p.1) = G p.2 ∧ X p.1 ∈ ballLinf δ (Y p.2)) ∧
          ∀ j : Fin d, ∃ i : Fin (2 * δ + 1),
            receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G p.2) (Y p.2 j) i =
              senderOPRFKey O_P δ (e.vole j) (X p.1) j} := by
    ext e; simp [HasOutOfBallKeyCollision]
  have hpair : ∀ p : Fin nX × Fin nY,
      (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
          {e | ¬ (gridCell (2 * δ + 1) (X p.1) = G p.2 ∧ X p.1 ∈ ballLinf δ (Y p.2)) ∧
            ∀ j : Fin d, ∃ i : Fin (2 * δ + 1),
              receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G p.2) (Y p.2 j) i =
                senderOPRFKey O_P δ (e.vole j) (X p.1) j} ≤
        ((2 * δ + 1 : ℕ) : ℝ≥0∞) / Fintype.card F := fun ⟨a, k⟩ ↦ by
    by_cases hnot : ¬ (gridCell (2 * δ + 1) (X a) = G k ∧ X a ∈ ballLinf δ (Y k))
    · obtain ⟨jStar, hjStar⟩ := exists_miss_coord_of_not_match hnot
      have hrow : ∀ i : Fin (2 * δ + 1),
          O_P.row (senderKey1D δ (X a) jStar) ≠ O_P.row (G k, interval1D δ (Y k jStar) i) :=
        fun i h ↦ hjStar i (hOP jStar
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          (Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) h)
      have hmono : (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
            {e | ¬ (gridCell (2 * δ + 1) (X a) = G k ∧ X a ∈ ballLinf δ (Y k)) ∧
              ∀ j : Fin d, ∃ i : Fin (2 * δ + 1),
                receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G k) (Y k j) i =
                  senderOPRFKey O_P δ (e.vole j) (X a) j} ≤
          (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
            ((fun e : FuzzyVOLEExec F d mP mQ nY ↦ (e.storeP, e.vole)) ⁻¹'
              {pc | ∃ i : Fin (2 * δ + 1),
                receiverOPRFKeys O_P H δ (pc.2 jStar) (pc.1 jStar) (G k) (Y k jStar) i =
                  senderOPRFKey O_P δ (pc.2 jStar) (X a) jStar}) :=
        (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure.mono fun e he ↦ he.2 jStar
      refine hmono.trans ?_
      rw [← PMF.toOuterMeasure_map_apply, fuzzyVOLELinf, fuzzyVOLEExecDist_map_round1]
      exact round1_keyHit_prob_le O_P H δ X (G k) (Y k jStar) a jStar hrow
    · simp [hnot]
  rw [hset]
  calc _ ≤ ∑ p : Fin nX × Fin nY, (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
          {e | ¬ (gridCell (2 * δ + 1) (X p.1) = G p.2 ∧ X p.1 ∈ ballLinf δ (Y p.2)) ∧
            ∀ j : Fin d, ∃ i : Fin (2 * δ + 1),
              receiverOPRFKeys O_P H δ (e.vole j) (e.storeP j) (G p.2) (Y p.2 j) i =
                senderOPRFKey O_P δ (e.vole j) (X p.1) j} :=
        MeasureTheory.measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin nX × Fin nY, ((2 * δ + 1 : ℕ) : ℝ≥0∞) / Fintype.card F :=
        Finset.sum_le_sum fun p _ ↦ hpair p
    _ = ((nX * nY * (2 * δ + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, div_eq_mul_inv, mul_assoc]

/-- Single-pair false-positive probability: if `(X a, Y k, G k)` is not a cell-aligned match,
`fuzzyVOLEEval = keys k` with probability at most `(2 * δ + 2) / |F|`. -/
theorem fuzzyVOLELinf_pair_falsePositive_le [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ : ℕ} {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)} (keys : Fin nY → F)
    (hOP : ActiveKeysRowInj O_P δ X Y G) (hOQ : SeparatesNonMember O_Q (2 * δ + 1))
    {a : Fin nX} {k : Fin nY}
    (hnot : ¬ (gridCell (2 * δ + 1) (X a) = G k ∧ X a ∈ ballLinf δ (Y k))) :
    (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
        {e | fuzzyVOLEEval O_P O_Q δ e (X a) k = keys k} ≤
      ((2 * δ + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  obtain ⟨jStar, hjStar⟩ := exists_miss_coord_of_not_match hnot
  have hrow : ∀ i : Fin (2 * δ + 1),
      O_P.row (senderKey1D δ (X a) jStar) ≠ O_P.row (G k, interval1D δ (Y k jStar) i) := fun i h ↦
    hjStar i (hOP jStar
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) h)
  have hmap : (fuzzyVOLELinf O_P H O_Q δ X Y G keys).map
        (fun e ↦ fuzzyVOLEEval O_P O_Q δ e (X a) k) =
      (fuzzyVOLERound1Dist O_P H δ X).bind fun pc ↦
        (receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (keys k) (linfPayload nY d k)
          pc.1 pc.2).map fun sq ↦
          ∑ j : Fin d, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j) := by
    have hcomp : (fun e : FuzzyVOLEExec F d mP mQ nY ↦ fuzzyVOLEEval O_P O_Q δ e (X a) k) =
        (fun p : ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) ×
            ((Fin d → F) × (Fin d → Fin mQ → F)) ↦
          ∑ j : Fin d, O_Q.decode (p.2.2 j) (senderOPRFKey O_P δ (p.1.2 j) (X a) j)) ∘
        (fun e ↦ ((e.storeP, e.vole), (e.shares k, e.storeQ k))) := rfl
    rw [hcomp, ← PMF.map_comp, fuzzyVOLELinf, fuzzyVOLEExecDist_map_query, PMF.map_bind]
    refine congrArg _ (funext fun pc ↦ ?_)
    rw [PMF.map_comp]; rfl
  have hpre : {e | fuzzyVOLEEval O_P O_Q δ e (X a) k = keys k} =
      (fun e ↦ fuzzyVOLEEval O_P O_Q δ e (X a) k) ⁻¹' {keys k} := rfl
  rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  set good : Set ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :=
    {pc | ∀ i : Fin (2 * δ + 1),
      receiverOPRFKeys O_P H δ (pc.2 jStar) (pc.1 jStar) (G k) (Y k jStar) i ≠
        senderOPRFKey O_P δ (pc.2 jStar) (X a) jStar}
  have hstep : ∀ pc ∈ (fuzzyVOLERound1Dist O_P H δ X).support, pc ∈ good →
      ((receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (keys k) (linfPayload nY d k)
          pc.1 pc.2).map fun sq ↦
        ∑ j : Fin d, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)).toOuterMeasure
          {keys k} ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := fun pc _ hpc ↦ by
    rw [receiverQueryPhase2Dist_eval_uniform O_P H O_Q hOQ (X a) (Y k) (G k)
      (keys k) (linfPayload nY d k) pc.1 pc.2 hpc, PMF.toOuterMeasure_apply_singleton,
      PMF.uniformOfFintype_apply]
  have hcompl : goodᶜ = {pc | ∃ i : Fin (2 * δ + 1),
      receiverOPRFKeys O_P H δ (pc.2 jStar) (pc.1 jStar) (G k) (Y k jStar) i =
        senderOPRFKey O_P δ (pc.2 jStar) (X a) jStar} := by
    ext pc; simp [good]
  calc _ ≤ (fuzzyVOLERound1Dist O_P H δ X).toOuterMeasure goodᶜ + (Fintype.card F : ℝ≥0∞)⁻¹ :=
        PMF.toOuterMeasure_bind_failure_le _ _ good {keys k} _ hstep
    _ ≤ ((2 * δ + 1 : ℕ) : ℝ≥0∞) / Fintype.card F + (Fintype.card F : ℝ≥0∞)⁻¹ := by
        rw [hcompl]
        exact add_le_add (round1_keyHit_prob_le O_P H δ X (G k) (Y k jStar) a jStar hrow) le_rfl
    _ = ((2 * δ + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
        rw [← one_div, ← ENNReal.add_div]
        norm_cast

/-- **Tight end-to-end PSI false-positive bound (`fuzzyVOLELinf_falsePositive_le`)**: the
probability over the unified execution `fuzzyVOLELinf` that any non-matching pair appears in
`fuzzyVOLELinfPSIOutput` is at most `#(fuzzyMatchesᶜ) * (2 * δ + 2) / |F|`. -/
theorem fuzzyVOLELinf_falsePositive_le [DecidableEq F] [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ : ℕ} (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ)) (keys : Fin nY → F)
    (hOP : ActiveKeysRowInj O_P δ X Y G) (hOQ : SeparatesNonMember O_Q (2 * δ + 1)) :
    (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
        {e | ∃ p ∈ fuzzyVOLELinfPSIOutput O_P O_Q δ e X keys, p ∉ fuzzyMatches δ X Y G} ≤
      (((fuzzyMatches δ X Y G)ᶜ.card * (2 * δ + 2) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  have hset : {e | ∃ p ∈ fuzzyVOLELinfPSIOutput O_P O_Q δ e X keys, p ∉ fuzzyMatches δ X Y G} =
      ⋃ p ∈ (fuzzyMatches δ X Y G)ᶜ,
        {e | fuzzyVOLEEval O_P O_Q δ e (X p.1) p.2 = keys p.2} := by
    ext e
    simp [fuzzyVOLELinfPSIOutput, and_comm]
  rw [hset]
  calc _ ≤ ∑ p ∈ (fuzzyMatches δ X Y G)ᶜ,
          (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
            {e | fuzzyVOLEEval O_P O_Q δ e (X p.1) p.2 = keys p.2} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ (fuzzyMatches δ X Y G)ᶜ, ((2 * δ + 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hnot : ¬ (gridCell (2 * δ + 1) (X p.1) = G p.2 ∧ X p.1 ∈ ballLinf δ (Y p.2)) := by
          simpa [fuzzyMatches, ballLinf] using hp
        exact fuzzyVOLELinf_pair_falsePositive_le O_P H O_Q keys hOP hOQ hnot
    _ = (((fuzzyMatches δ X Y G)ᶜ.card * (2 * δ + 2) : ℕ) : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, div_eq_mul_inv, mul_assoc]

/-- Coarse end-to-end PSI false-positive bound `≤ nX * nY * (2 * δ + 2) / |F|`. -/
theorem fuzzyVOLELinf_falsePositive_le_mul [DecidableEq F] [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ : ℕ} (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ)) (keys : Fin nY → F)
    (hOP : ActiveKeysRowInj O_P δ X Y G) (hOQ : SeparatesNonMember O_Q (2 * δ + 1)) :
    (fuzzyVOLELinf O_P H O_Q δ X Y G keys).toOuterMeasure
        {e | ∃ p ∈ fuzzyVOLELinfPSIOutput O_P O_Q δ e X keys, p ∉ fuzzyMatches δ X Y G} ≤
      ((nX * nY * (2 * δ + 2) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine (fuzzyVOLELinf_falsePositive_le O_P H O_Q X Y G keys hOP hOQ).trans ?_
  have hle : (fuzzyMatches δ X Y G)ᶜ.card ≤ nX * nY := by
    calc (fuzzyMatches δ X Y G)ᶜ.card ≤ Fintype.card (Fin nX × Fin nY) := Finset.card_le_univ _
      _ = nX * nY := by simp
  exact ENNReal.div_le_div_right (by exact_mod_cast Nat.mul_le_mul_right (2 * δ + 2) hle) _

end Soundness

/-! ### 2. Sender privacy and receiver privacy -/

section Privacy

variable {F : Type*} [Field F] [Fintype F] {d mP mQ nX nY : ℕ}

/-- **Exact zero-error sender privacy (`fuzzyVOLE_sender_private`)**: in the unified execution
`fuzzyVOLEExecDist`, the receiver's entire Round-1 view `((Δ_j, w_j), A_j = P_j - u_j)_{j : Fin d}`
is exactly uniform and independent of the sender's set `X` (via `voleIdealDist_map_senderView`). -/
theorem fuzzyVOLE_sender_private [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (Y G : Fin nY → (Fin d → ℤ))
    (targets : Fin nY → F) (payload : Fin nY → Fin d → ℤ → F) :
    (fuzzyVOLEExecDist O_P H O_Q δ X Y G targets payload).map receiverRound1View =
      PMF.uniformOfFintype (Fin d → (F × (Fin mP → F)) × (Fin mP → F)) := by
  have hcomp : receiverRound1View =
      (fun pc : (Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP) ↦
        fun j : Fin d ↦ ((pc.2 j).receiverView, voleReceiverMessage (pc.2 j) (pc.1 j))) ∘
      (fun e : FuzzyVOLEExec F d mP mQ nY ↦ (e.storeP, e.vole)) := rfl
  rw [hcomp, ← PMF.map_comp, fuzzyVOLEExecDist_map_round1, fuzzyVOLERound1Dist, PMF.map_bind]
  have hinner : ∀ P : Fin d → Fin mP → F,
      ((PMF.pi fun _j : Fin d ↦ voleIdealDist F mP).map fun c ↦ (P, c)).map
        (fun pc j ↦ ((pc.2 j).receiverView, voleReceiverMessage (pc.2 j) (pc.1 j))) =
        PMF.uniformOfFintype (Fin d → (F × (Fin mP → F)) × (Fin mP → F)) := fun P ↦ by
    rw [PMF.map_comp]
    have hpi : ((PMF.pi fun _j : Fin d ↦ voleIdealDist F mP).map
        fun c j ↦ ((c j).receiverView, voleReceiverMessage (c j) (P j))) =
        PMF.pi fun j : Fin d ↦
          (voleIdealDist F mP).map fun c ↦ (c.receiverView, voleReceiverMessage c (P j)) :=
      (PMF.pi_map (fun _ ↦ voleIdealDist F mP)
        (fun j c ↦ (c.receiverView, voleReceiverMessage c (P j)))).symm
    change ((PMF.pi fun _j : Fin d ↦ voleIdealDist F mP).map
      fun c j ↦ ((c j).receiverView, voleReceiverMessage (c j) (P j))) = _
    rw [hpi]
    simp_rw [voleIdealDist_map_senderView]
    exact PMF.pi_uniformOfFintype
  simp only [hinner, PMF.bind_const]

/-- Helper: pasting a uniform element at `a₀` and an independent uniform vector on `{a // a ≠ a₀}`
yields the uniform distribution on `Fin nX → F`. -/
private theorem uniform_update_split (a₀ : Fin nX) :
    ((PMF.uniformOfFintype F).bind fun v ↦
      (PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F)).map
        fun w a ↦ if h : a = a₀ then v else w ⟨a, h⟩) =
      PMF.uniformOfFintype (Fin nX → F) := by
  let e : (F × ({a : Fin nX // a ≠ a₀} → F)) ≃ (Fin nX → F) :=
    { toFun := fun p a ↦ if h : a = a₀ then p.1 else p.2 ⟨a, h⟩
      invFun := fun f ↦ (f a₀, fun a ↦ f a.1)
      left_inv := fun ⟨v, w⟩ ↦ Prod.ext (by simp) (funext fun ⟨a, ha⟩ ↦ by simp [ha])
      right_inv := fun f ↦ funext fun a ↦ by by_cases h : a = a₀ <;> simp [h] }
  exact (PMF.uniformOfFintype_bind_map
      (fun (v : F) (w : {a : Fin nX // a ≠ a₀} → F) (a : Fin nX) ↦
        if h : a = a₀ then v else w ⟨a, h⟩)).trans
    (PMF.uniformOfFintype_map_equiv e)

/-- Helper for a hit coordinate `j`: when `a₀` is the unique sender point in cell `g` and
`|(X a₀ j - y j)| ≤ δ`, the `a₀`-entry decodes deterministically to `payload j (X a₀ j) + s_j`
while all other entries `a ≠ a₀` are jointly uniform. -/
private theorem phase2_coord_in_uniform
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ : ℕ} (hOQ : SeparatesBatch O_Q (2 * δ + 1) nX)
    {X : Fin nX → (Fin d → ℤ)} {y g : Fin d → ℤ} (payload_j : ℤ → F) (s_j : F)
    (P_j : Fin mP → F) (c_j : VOLECorrelation F mP) (j : Fin d) {a₀ : Fin nX}
    (ha₀ : gridCell (2 * δ + 1) (X a₀) = g) (huniq : ∀ a, a ≠ a₀ → gridCell (2 * δ + 1) (X a) ≠ g)
    (hdist : (X a₀ j - y j).natAbs ≤ δ) (hV : c_j.Valid)
    (hPenc : ∀ a, O_P.decode P_j (senderKeys δ X j a) = H (senderKeys δ X j a))
    (hQ_rank : Function.Surjective
      (O_Q.rowMatrix (receiverOPRFKeys O_P H δ c_j P_j g (y j))).mulVec)
    (hmiss_inj : Function.Injective fun a : Fin nX ↦ senderOPRFKey O_P δ c_j (X a) j)
    (hcross : ∀ a i, senderKey1D δ (X a) j ≠ (g, interval1D δ (y j) i) →
      receiverOPRFKeys O_P H δ c_j P_j g (y j) i ≠ senderOPRFKey O_P δ c_j (X a) j) :
    (encodeDist (O_Q.rowMatrix (receiverOPRFKeys O_P H δ c_j P_j g (y j)))
        (rightInvOrZero (O_Q.rowMatrix (receiverOPRFKeys O_P H δ c_j P_j g (y j))))
        (fun i ↦ payload_j (interval1D δ (y j) i) + s_j)).map
      (fun Qj a ↦ O_Q.decode Qj (senderOPRFKey O_P δ c_j (X a) j)) =
      (PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F)).map
        fun w a ↦ if h : a = a₀ then payload_j (X a₀ j) + s_j else w ⟨a, h⟩ := by
  obtain ⟨i₀, hi₀⟩ := (exists_interval1D_eq_iff δ (y j) (X a₀ j)).2 hdist
  have hoprf : receiverOPRFKeys O_P H δ c_j P_j g (y j) i₀ =
      senderOPRFKey O_P δ c_j (X a₀) j := by
    have hk : (g, interval1D δ (y j) i₀) = senderKeys δ X j a₀ := Prod.ext ha₀.symm hi₀
    simp only [receiverOPRFKeys, receiverOPRFKey, senderOPRFKey, hk]
    exact voleOPRF_eq_on_mem O_P H hV hPenc a₀
  have hmiss_sub : (encodeDist (O_Q.rowMatrix (receiverOPRFKeys O_P H δ c_j P_j g (y j)))
      (rightInvOrZero (O_Q.rowMatrix (receiverOPRFKeys O_P H δ c_j P_j g (y j))))
      (fun i ↦ payload_j (interval1D δ (y j) i) + s_j)).map
      (fun Qj (a : {a : Fin nX // a ≠ a₀}) ↦ O_Q.decode Qj (senderOPRFKey O_P δ c_j (X a.1) j)) =
      PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F) := by
    refine encodeDist_batchDecode_uniform O_Q hOQ _ _ _ _
      (by simp)
      (fun a b hab ↦ Subtype.ext (hmiss_inj hab)) fun i a ↦ ?_
    exact hcross a.1 i fun heq ↦ huniq a.1 a.2 (congrArg Prod.fst heq)
  rw [← hmiss_sub, PMF.map_comp]
  refine PMF.map_congr_on_support _ _ _ fun Qj hQj ↦ funext fun a ↦ ?_
  by_cases ha : a = a₀
  · subst ha
    simp only [Function.comp_apply, ↓reduceDIte, ← hoprf]
    rw [encodeDist_correct O_Q _ (mul_rightInvOrZero_of_surjective hQ_rank) _ Qj hQj i₀, hi₀]
  · simp [ha]

/-- Helper: binding uniform values on `S ⊆ Fin d` shifted by `off` into per-coordinate
`a₀`-pasted distributions yields the uniform distribution on `Fin d → Fin nX → F`. -/
private theorem bind_restrict_shift_uniform (S : Finset (Fin d)) (a₀ : Fin nX)
    (off : Fin d → F) :
    ((PMF.uniformOfFintype (S → F)).bind fun sS ↦
      PMF.pi fun j : Fin d ↦
        if hj : j ∈ S then
          (PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F)).map
            fun w a ↦ if h : a = a₀ then off j + sS ⟨j, hj⟩ else w ⟨a, h⟩
        else PMF.uniformOfFintype (Fin nX → F)) =
      PMF.uniformOfFintype (Fin d → Fin nX → F) := by
  let shift : (S → F) ≃ (S → F) := Equiv.addLeft (fun j : S ↦ off j.1)
  rw [← PMF.uniformOfFintype_bind_equiv shift.symm]
  have hshifted : ((PMF.uniformOfFintype (S → F)).bind fun v ↦
      PMF.pi fun j : Fin d ↦
        if hj : j ∈ S then
          (PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F)).map
            fun w a ↦ if h : a = a₀ then off j + (shift.symm v) ⟨j, hj⟩ else w ⟨a, h⟩
        else PMF.uniformOfFintype (Fin nX → F)) =
      (PMF.uniformOfFintype (Fin d → F)).bind fun v ↦
        PMF.pi fun j : Fin d ↦
          if j ∈ S then
            (PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F)).map
              fun w a ↦ if h : a = a₀ then v j else w ⟨a, h⟩
          else PMF.uniformOfFintype (Fin nX → F) := by
    rw [← PMF.uniformOfFintype_pi_map_restrict (ι := Fin d) (π := fun _ ↦ F) S, PMF.bind_map]
    refine congrArg _ (funext fun v ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1; funext j
    by_cases hj : j ∈ S
    · simp [hj, shift, Finset.restrict]
    · simp [hj]
  rw [hshifted, ← PMF.pi_uniformOfFintype (α := fun _ : Fin d ↦ F)]
  rw [← PMF.pi_bind (kernel := fun j vj ↦
    if j ∈ S then
      (PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F)).map
        fun w a ↦ if h : a = a₀ then vj else w ⟨a, h⟩
    else PMF.uniformOfFintype (Fin nX → F))]
  have hfinal : ∀ j : Fin d,
      ((PMF.uniformOfFintype F).bind fun vj ↦
        if j ∈ S then
          (PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F)).map
            fun w a ↦ if h : a = a₀ then vj else w ⟨a, h⟩
        else PMF.uniformOfFintype (Fin nX → F)) =
        PMF.uniformOfFintype (Fin nX → F) := fun j ↦ by
    by_cases hj : j ∈ S
    · simpa [hj] using uniform_update_split a₀
    · simp [hj]
  simp_rw [hfinal]
  exact PMF.pi_uniformOfFintype

/-- **Exact conditional zero-error receiver privacy** for a `2δ`-separated sender `X`: when no
sender point lies in `ballLinf δ y`, conditioned on any valid Round-1 state `(P, c)` without
accidental cross-key collisions, Sender's entire `d × nX` query decoding table is **exactly
uniform** on `Fin d → Fin nX → F` (independent of `y`, `g`, `target`, and `payload`). -/
theorem fuzzyVOLE_receiver_private_of_separated_cond [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (O_Q : LinearOKVS F F mQ)
    {δ : ℕ} (hOQ : SeparatesBatch O_Q (2 * δ + 1) nX)
    {X : Fin nX → (Fin d → ℤ)} (hsep : IsSeparated δ X)
    {y g : Fin d → ℤ} (hno : ∀ a : Fin nX, X a ∉ ballLinf δ y)
    (target : F) (payload : Fin d → ℤ → F)
    (P : Fin d → Fin mP → F) (c : Fin d → VOLECorrelation F mP)
    (hV : ∀ j, (c j).Valid)
    (hPenc : ∀ j a, O_P.decode (P j) (senderKeys δ X j a) = H (senderKeys δ X j a))
    (hQ_rank : ∀ j, Function.Surjective
      (O_Q.rowMatrix (receiverOPRFKeys O_P H δ (c j) (P j) g (y j))).mulVec)
    (hmiss_inj : ∀ j, Function.Injective fun a : Fin nX ↦ senderOPRFKey O_P δ (c j) (X a) j)
    (hcross : ∀ j a i, senderKey1D δ (X a) j ≠ (g, interval1D δ (y j) i) →
      receiverOPRFKeys O_P H δ (c j) (P j) g (y j) i ≠ senderOPRFKey O_P δ (c j) (X a) j) :
    (receiverQueryPhase2Dist O_P H O_Q δ y g target payload P c).map
        (fun sq j a ↦ O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (c j) (X a) j)) =
      PMF.uniformOfFintype (Fin d → Fin nX → F) := by
  classical
  let qDist : (Fin d → F) → Fin d → PMF (Fin mQ → F) := fun s j ↦
    let r := receiverOPRFKeys O_P H δ (c j) (P j) g (y j)
    let M := O_Q.rowMatrix r
    encodeDist M (rightInvOrZero M) (fun i ↦ payload j (interval1D δ (y j) i) + s j)
  have hunwrap : (receiverQueryPhase2Dist O_P H O_Q δ y g target payload P c).map
      (fun sq j a ↦ O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (c j) (X a) j)) =
      (additiveSharesDist d target).bind fun s ↦
        PMF.pi fun j : Fin d ↦
          (qDist s j).map fun Qj a ↦ O_Q.decode Qj (senderOPRFKey O_P δ (c j) (X a) j) := by
    rw [receiverQueryPhase2Dist, PMF.map_bind]
    refine congrArg _ (funext fun s ↦ ?_)
    rw [PMF.map_comp]
    exact (PMF.pi_map (qDist s)
      (fun j Qj a ↦ O_Q.decode Qj (senderOPRFKey O_P δ (c j) (X a) j))).symm
  rw [hunwrap]
  by_cases hcell : ∃ a₀ : Fin nX, gridCell (2 * δ + 1) (X a₀) = g
  · obtain ⟨a₀, ha₀⟩ := hcell
    have huniq : ∀ a, a ≠ a₀ → gridCell (2 * δ + 1) (X a) ≠ g := fun a hne heq ↦
      hne (gridCell_injective_of_separated hsep (heq.trans ha₀.symm))
    have hnb : ¬ X a₀ ∈ ballLinf δ y := hno a₀
    rw [mem_ballLinf_iff, not_forall] at hnb
    obtain ⟨jStar, hjStar⟩ := hnb
    set S : Finset (Fin d) := Finset.univ.filter fun j ↦ (X a₀ j - y j).natAbs ≤ δ
    have hjStarS : jStar ∉ S := by simp [S, hjStar]
    have hfactor : (fun s : Fin d → F ↦ PMF.pi fun j : Fin d ↦
        (qDist s j).map fun Qj a ↦ O_Q.decode Qj (senderOPRFKey O_P δ (c j) (X a) j)) =
        (fun sS : S → F ↦ PMF.pi fun j : Fin d ↦
          if hj : j ∈ S then
            (PMF.uniformOfFintype ({a : Fin nX // a ≠ a₀} → F)).map
              fun w a ↦ if h : a = a₀ then payload j (X a₀ j) + sS ⟨j, hj⟩ else w ⟨a, h⟩
          else PMF.uniformOfFintype (Fin nX → F)) ∘ S.restrict := funext fun s ↦ by
      congr 1; funext j
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceDIte, Finset.restrict]
        exact phase2_coord_in_uniform O_P H O_Q hOQ (payload j) (s j) (P j) (c j) j ha₀ huniq
          (Finset.mem_filter.1 hj).2 (hV j) (hPenc j) (hQ_rank j) (hmiss_inj j) (hcross j)
      · simp only [hj, ↓reduceDIte]
        refine encodeDist_batchDecode_uniform O_Q hOQ _ _ _ _ (by simp) (hmiss_inj j) fun i a ↦
          hcross j a i fun heq ↦ ?_
        by_cases ha : a = a₀
        · subst ha
          have hnj : ¬ (X a j - y j).natAbs ≤ δ := by simpa [S] using hj
          exact hnj ((exists_interval1D_eq_iff δ (y j) (X a j)).1 ⟨i, (congrArg Prod.snd heq).symm⟩)
        · exact huniq a ha (congrArg Prod.fst heq)
    rw [hfactor, ← PMF.bind_map, additiveSharesDist_map_restrict_uniform target hjStarS]
    exact bind_restrict_shift_uniform S a₀ (fun j ↦ payload j (X a₀ j))
  · have hcoord : ∀ (s : Fin d → F) (j : Fin d),
        ((qDist s j).map fun Qj a ↦ O_Q.decode Qj (senderOPRFKey O_P δ (c j) (X a) j)) =
          PMF.uniformOfFintype (Fin nX → F) := fun s j ↦
      encodeDist_batchDecode_uniform O_Q hOQ _ _ _ _ (by simp) (hmiss_inj j) fun i a ↦
        hcross j a i fun heq ↦ hcell ⟨a, congrArg Prod.fst heq⟩
    simp_rw [hcoord, PMF.pi_uniformOfFintype, PMF.bind_const]

/-- Number of strictly ordered pairs `(i, j)` in `Fin N × Fin N` is `N.choose 2`. -/
private theorem card_lt_pairs (N : ℕ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card = N.choose 2 := by
  have h1 : (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card =
      ∑ j : Fin N, (Finset.univ.filter fun i : Fin N ↦ i < j).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.card_filter _ _).symm
  have h2 : ∀ j : Fin N, (Finset.univ.filter fun i : Fin N ↦ i < j).card = j.val := fun j ↦ by
    have hset : Finset.univ.filter (fun i : Fin N ↦ i < j) =
        (Finset.range j.val).attach.image
          (fun k ↦ ⟨k.1, lt_trans (Finset.mem_range.1 k.2) j.isLt⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hij ↦ ⟨i.val, hij, rfl⟩, fun ⟨k, hkj, hk⟩ ↦ hk ▸ hkj⟩
    rw [hset, Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  rw [h1]
  simp_rw [h2, Fin.sum_univ_eq_sum_range (fun k ↦ k) N, Finset.sum_range_id, Nat.choose_two_right]

/-- Receiver-key self-collision bound over `voleIdealDist F mP` for fixed `P_j`: at most
`(2 * δ + 1).choose 2 / |F|`. -/
private theorem vole_receiverKey_collision_le
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)}
    (hOP : ActiveKeysRowInj O_P δ X Y G) (k : Fin nY) (j : Fin d) (P_j : Fin mP → F) :
    (voleIdealDist F mP).toOuterMeasure
        (⋃ p ∈ Finset.univ.filter (fun p : Fin (2 * δ + 1) × Fin (2 * δ + 1) ↦ p.1 < p.2),
          {cj | receiverOPRFKeys O_P H δ cj P_j (G k) (Y k j) p.1 =
            receiverOPRFKeys O_P H δ cj P_j (G k) (Y k j) p.2}) ≤
      (((2 * δ + 1).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
  calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin (2 * δ + 1) × Fin (2 * δ + 1) ↦ p.1 < p.2),
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun ⟨i₁, i₂⟩ hp ↦ ?_
        have hne : i₁ ≠ i₂ := ne_of_lt (Finset.mem_filter.1 hp).2
        have hk : (G k, interval1D δ (Y k j) i₁) ≠ (G k, interval1D δ (Y k j) i₂) :=
          fun h ↦ hne (interval1D_injective δ (Y k j) (congrArg Prod.snd h))
        have hrow : O_P.row (G k, interval1D δ (Y k j) i₁) ≠
            O_P.row (G k, interval1D δ (Y k j) i₂) := fun h ↦ hk (hOP j
          (Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ i₁)⟩))
          (Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ i₂)⟩)) h)
        have hle : (voleIdealDist F mP).toOuterMeasure
            {cj | receiverOPRFKeys O_P H δ cj P_j (G k) (Y k j) i₁ =
              receiverOPRFKeys O_P H δ cj P_j (G k) (Y k j) i₂} ≤
            (voleIdealDist F mP).toOuterMeasure
              {cj | O_P.decode cj.v (G k, interval1D δ (Y k j) i₁) -
                O_P.decode cj.v (G k, interval1D δ (Y k j) i₂) =
                cj.delta * ((O_P.decode P_j (G k, interval1D δ (Y k j) i₂) -
                    H (G k, interval1D δ (Y k j) i₂)) -
                  (O_P.decode P_j (G k, interval1D δ (Y k j) i₁) -
                    H (G k, interval1D δ (Y k j) i₁)))} := by
          classical
          simp only [PMF.toOuterMeasure_apply]
          refine tsum_le_tsum fun cj ↦ ?_
          by_cases hmem : cj ∈ (voleIdealDist F mP).support
          · have hV := valid_of_mem_support_voleIdealDist hmem
            by_cases hcond : receiverOPRFKeys O_P H δ cj P_j (G k) (Y k j) i₁ =
                receiverOPRFKeys O_P H δ cj P_j (G k) (Y k j) i₂
            · have heq := hcond
              simp only [receiverOPRFKeys, receiverOPRFKey, senderOPRF_eq O_P H hV,
                receiverOPRF] at heq
              have hlin : O_P.decode cj.v (G k, interval1D δ (Y k j) i₁) -
                  O_P.decode cj.v (G k, interval1D δ (Y k j) i₂) =
                  cj.delta * ((O_P.decode P_j (G k, interval1D δ (Y k j) i₂) -
                      H (G k, interval1D δ (Y k j) i₂)) -
                    (O_P.decode P_j (G k, interval1D δ (Y k j) i₁) -
                      H (G k, interval1D δ (Y k j) i₁))) := by linear_combination heq
              simp [hcond, hlin]
            · simp [hcond]
          · have h0 : voleIdealDist F mP cj = 0 := (PMF.apply_eq_zero_iff _ _).2 hmem
            rw [Set.indicator_apply, Set.indicator_apply]; simp [h0]
        exact hle.trans_eq (voleIdealDist_decode_sub_eq_prob O_P hrow fun Δ ↦
          Δ * ((O_P.decode P_j (G k, interval1D δ (Y k j) i₂) -
              H (G k, interval1D δ (Y k j) i₂)) -
            (O_P.decode P_j (G k, interval1D δ (Y k j) i₁) -
              H (G k, interval1D δ (Y k j) i₁))))
    _ = (((2 * δ + 1).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
        rw [Finset.sum_const, card_lt_pairs, nsmul_eq_mul, div_eq_mul_inv]

/-- Sender-key self-collision bound over `voleIdealDist F mP`: at most `nX.choose 2 / |F|`. -/
private theorem vole_senderKey_collision_le
    (O_P : LinearOKVS (Key1D d) F mP) {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)}
    (hsep : IsSeparated δ X) (hOP : ActiveKeysRowInj O_P δ X Y G) (j : Fin d) :
    (voleIdealDist F mP).toOuterMeasure
        (⋃ p ∈ Finset.univ.filter (fun p : Fin nX × Fin nX ↦ p.1 < p.2),
          {cj | senderOPRFKey O_P δ cj (X p.1) j = senderOPRFKey O_P δ cj (X p.2) j}) ≤
      ((nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ?_
  calc _ ≤ ∑ _p ∈ Finset.univ.filter (fun p : Fin nX × Fin nX ↦ p.1 < p.2),
          (Fintype.card F : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun ⟨a₁, a₂⟩ hp ↦ ?_
        have hne : a₁ ≠ a₂ := ne_of_lt (Finset.mem_filter.1 hp).2
        have hk : senderKey1D δ (X a₁) j ≠ senderKey1D δ (X a₂) j := fun h ↦
          hne (senderKeys_injective_of_separated hsep j h)
        have hrow : O_P.row (senderKey1D δ (X a₁) j) ≠ O_P.row (senderKey1D δ (X a₂) j) :=
          fun h ↦ hk (hOP j
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a₁)))
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a₂))) h)
        have hle : (voleIdealDist F mP).toOuterMeasure
            {cj | senderOPRFKey O_P δ cj (X a₁) j = senderOPRFKey O_P δ cj (X a₂) j} ≤
            (voleIdealDist F mP).toOuterMeasure
              {cj | O_P.decode cj.v (senderKey1D δ (X a₁) j) -
                O_P.decode cj.v (senderKey1D δ (X a₂) j) = 0} :=
          (voleIdealDist F mP).toOuterMeasure.mono fun cj hcj ↦ sub_eq_zero.2 hcj
        exact hle.trans_eq (voleIdealDist_decode_sub_eq_prob O_P hrow fun _ ↦ 0)
    _ = ((nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F := by
        rw [Finset.sum_const, card_lt_pairs, nsmul_eq_mul, div_eq_mul_inv]

/-- Cross-key collision bound over `voleIdealDist F mP` for fixed `P_j`. -/
private theorem vole_crossKey_collision_le
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)}
    (hOP : ActiveKeysRowInj O_P δ X Y G) (k : Fin nY) (j : Fin d) (P_j : Fin mP → F) :
    (voleIdealDist F mP).toOuterMeasure
        (⋃ p : Fin nX × Fin (2 * δ + 1),
          {cj | senderKey1D δ (X p.1) j ≠ (G k, interval1D δ (Y k j) p.2) ∧
            receiverOPRFKeys O_P H δ cj P_j (G k) (Y k j) p.2 =
              senderOPRFKey O_P δ cj (X p.1) j}) ≤
      ((nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_
  calc _ ≤ ∑ _p : Fin nX × Fin (2 * δ + 1), (Fintype.card F : ℝ≥0∞)⁻¹ := by
        refine Finset.sum_le_sum fun ⟨a, i⟩ _ ↦ ?_
        by_cases hk : senderKey1D δ (X a) j = (G k, interval1D δ (Y k j) i)
        · simp [hk]
        · have hrow : O_P.row (senderKey1D δ (X a) j) ≠
              O_P.row (G k, interval1D δ (Y k j) i) := fun h ↦ hk (hOP j
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
            (Finset.mem_union_right _ (Finset.mem_biUnion.2
              ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) h)
          have hle : (voleIdealDist F mP).toOuterMeasure
              {cj | senderKey1D δ (X a) j ≠ (G k, interval1D δ (Y k j) i) ∧
                receiverOPRFKeys O_P H δ cj P_j (G k) (Y k j) i =
                  senderOPRFKey O_P δ cj (X a) j} ≤
              (voleIdealDist F mP).toOuterMeasure
                {cj | senderOPRF O_P H cj P_j (G k, interval1D δ (Y k j) i) =
                  receiverOPRF O_P cj (senderKey1D δ (X a) j)} :=
            (voleIdealDist F mP).toOuterMeasure.mono fun cj hcj ↦ hcj.2
          exact hle.trans_eq (voleIdealDist_oprfKey_collision_prob O_P H P_j hrow)
    _ = ((nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
        simp [Finset.sum_const, div_eq_mul_inv]

/-- Coordinatewise collision event on Round-1 state `(P, c)` for query `k` and coordinate `j`. -/
private def round1BadCoord (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) (δ : ℕ)
    (X : Fin nX → (Fin d → ℤ)) (y g : Fin d → ℤ) (j : Fin d) :
    Set ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :=
  {pc | (∃ i₁ i₂ : Fin (2 * δ + 1), i₁ < i₂ ∧
      receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j) i₁ =
        receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j) i₂) ∨
    (∃ a₁ a₂ : Fin nX, a₁ < a₂ ∧
      senderOPRFKey O_P δ (pc.2 j) (X a₁) j = senderOPRFKey O_P δ (pc.2 j) (X a₂) j) ∨
    (∃ a : Fin nX, ∃ i : Fin (2 * δ + 1),
      senderKey1D δ (X a) j ≠ (g, interval1D δ (y j) i) ∧
      receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j) i =
        senderOPRFKey O_P δ (pc.2 j) (X a) j)}

/-- Probability over `fuzzyVOLERound1Dist` that any distinct pair of active keys in coordinate `j`
collides in OPRF output for query `k`. -/
private theorem round1_coord_collision_prob_le
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) {δ : ℕ}
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)}
    (hsep : IsSeparated δ X) (hOP : ActiveKeysRowInj O_P δ X Y G)
    (k : Fin nY) (j : Fin d) :
    (fuzzyVOLERound1Dist O_P H δ X).toOuterMeasure
        (round1BadCoord O_P H δ X (Y k) (G k) j) ≤
      (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
  rw [fuzzyVOLERound1Dist]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun P ↦ ?_
  rw [PMF.toOuterMeasure_map_apply]
  let B1 : Set (VOLECorrelation F mP) :=
    ⋃ p ∈ Finset.univ.filter (fun p : Fin (2 * δ + 1) × Fin (2 * δ + 1) ↦ p.1 < p.2),
      {cj | receiverOPRFKeys O_P H δ cj (P j) (G k) (Y k j) p.1 =
        receiverOPRFKeys O_P H δ cj (P j) (G k) (Y k j) p.2}
  let B2 : Set (VOLECorrelation F mP) :=
    ⋃ p ∈ Finset.univ.filter (fun p : Fin nX × Fin nX ↦ p.1 < p.2),
      {cj | senderOPRFKey O_P δ cj (X p.1) j = senderOPRFKey O_P δ cj (X p.2) j}
  let B3 : Set (VOLECorrelation F mP) :=
    ⋃ p : Fin nX × Fin (2 * δ + 1),
      {cj | senderKey1D δ (X p.1) j ≠ (G k, interval1D δ (Y k j) p.2) ∧
        receiverOPRFKeys O_P H δ cj (P j) (G k) (Y k j) p.2 =
          senderOPRFKey O_P δ cj (X p.1) j}
  have hpre : (fun c : Fin d → VOLECorrelation F mP ↦ (P, c)) ⁻¹'
      (round1BadCoord O_P H δ X (Y k) (G k) j) =
      (fun c : Fin d → VOLECorrelation F mP ↦ c j) ⁻¹' (B1 ∪ B2 ∪ B3) := by
    ext c; simp [round1BadCoord, B1, B2, B3, or_assoc]
  rw [hpre, ← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
  calc (voleIdealDist F mP).toOuterMeasure (B1 ∪ B2 ∪ B3)
      ≤ (voleIdealDist F mP).toOuterMeasure (B1 ∪ B2) + (voleIdealDist F mP).toOuterMeasure B3 :=
        MeasureTheory.measure_union_le _ _
    _ ≤ (voleIdealDist F mP).toOuterMeasure B1 + (voleIdealDist F mP).toOuterMeasure B2 +
          (voleIdealDist F mP).toOuterMeasure B3 :=
        add_le_add (MeasureTheory.measure_union_le _ _) le_rfl
    _ ≤ (((2 * δ + 1).choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F +
          ((nX.choose 2 : ℕ) : ℝ≥0∞) / Fintype.card F +
          ((nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) / Fintype.card F :=
        add_le_add (add_le_add (vole_receiverKey_collision_le O_P H hOP k j (P j))
          (vole_senderKey_collision_le O_P hsep hOP j))
          (vole_crossKey_collision_le O_P H hOP k j (P j))
    _ = (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) /
          Fintype.card F := by
        rw [← ENNReal.add_div, ← ENNReal.add_div, Nat.cast_add, Nat.cast_add]

/-- On a collision-free Round-1 sample `pc` in the support of `fuzzyVOLERound1Dist`, the Phase-2
sender query view for `k` is exactly uniform. -/
private theorem phase2_senderQueryView_uniform_of_good [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) {δ mQ : ℕ}
    (hmQ : 2 * δ + 1 + nX ≤ mQ)
    {X : Fin nX → (Fin d → ℤ)} {y g : Fin d → ℤ}
    (target : F) (payload : Fin d → ℤ → F)
    (hsep : IsSeparated δ X)
    (hP_rank : ∀ j, Function.Surjective (O_P.rowMatrix (senderKeys δ X j)).mulVec)
    (hno : ∀ a : Fin nX, X a ∉ ballLinf δ y)
    {pc : (Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)}
    (hsupp : pc ∈ (fuzzyVOLERound1Dist O_P H δ X).support)
    (hgood : ∀ j, pc ∉ round1BadCoord O_P H δ X y g j) :
    (receiverQueryPhase2Dist O_P H (vandermondeOKVS F mQ) δ y g target payload pc.1 pc.2).map
        (fun sq j a ↦ (vandermondeOKVS F mQ).decode (sq.2 j)
          (senderOPRFKey O_P δ (pc.2 j) (X a) j)) =
      PMF.uniformOfFintype (Fin d → Fin nX → F) := by
  simp only [fuzzyVOLERound1Dist, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
    PMF.mem_support_pi_iff] at hsupp
  obtain ⟨P', hP', c', hc', hpc_eq⟩ := hsupp
  have hV : ∀ j, (pc.2 j).Valid := fun j ↦ by
    rw [(congrArg Prod.snd hpc_eq).symm]
    exact valid_of_mem_support_voleIdealDist (hc' j)
  have hPenc : ∀ j a, O_P.decode (pc.1 j) (senderKeys δ X j a) = H (senderKeys δ X j a) :=
    fun j a ↦ by
      rw [(congrArg Prod.fst hpc_eq).symm]
      exact encodeDist_correct O_P (senderKeys δ X j)
        (mul_rightInvOrZero_of_surjective (hP_rank j)) _ (P' j) (hP' j) a
  have hQ_rank : ∀ j, Function.Surjective
      ((vandermondeOKVS F mQ).rowMatrix
        (receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j))).mulVec := fun j ↦
    vandermondeOKVS_surjective_of_le (le_trans (Nat.le_add_right _ nX) hmQ) fun i₁ i₂ h ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hgood j (.inl ⟨i₁, i₂, hlt, h⟩)
      · exact hgood j (.inl ⟨i₂, i₁, hgt, h.symm⟩)
  have hmiss_inj : ∀ j,
      Function.Injective fun a : Fin nX ↦ senderOPRFKey O_P δ (pc.2 j) (X a) j := fun j a₁ a₂ h ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hgood j (.inr (.inl ⟨a₁, a₂, hlt, h⟩))
    · exact hgood j (.inr (.inl ⟨a₂, a₁, hgt, h.symm⟩))
  have hcross : ∀ j a i, senderKey1D δ (X a) j ≠ (g, interval1D δ (y j) i) →
      receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j) i ≠
        senderOPRFKey O_P δ (pc.2 j) (X a) j :=
    fun j a i hne h ↦ hgood j (.inr (.inr ⟨a, i, hne, h⟩))
  exact fuzzyVOLE_receiver_private_of_separated_cond O_P H (vandermondeOKVS F mQ)
    (vandermondeOKVS_separatesBatch hmQ) hsep hno target payload pc.1 pc.2 hV hPenc hQ_rank
    hmiss_inj hcross

/-- **End-to-end receiver privacy for `2δ`-separated sender sets
(`fuzzyVOLE_receiver_private_of_separated`)**: directly on the unified execution distribution
`fuzzyVOLEExecDist` with `O_Q = vandermondeOKVS F mQ` (`2 * δ + 1 + nX ≤ mQ`), whenever `X` is
`2δ`-separated and no sender point lies in `ballLinf δ (Y k)`, Sender's entire `d × nX` query view
is statistically close to uniform on `Fin d → Fin nX → F` with sharp birthday bound
`d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|`. -/
theorem fuzzyVOLE_receiver_private_of_separated [NeZero d]
    (O_P : LinearOKVS (Key1D d) F mP) (H : Key1D d → F) {δ mQ : ℕ}
    (hmQ : 2 * δ + 1 + nX ≤ mQ)
    {X : Fin nX → (Fin d → ℤ)} {Y G : Fin nY → (Fin d → ℤ)}
    (targets : Fin nY → F) (payload : Fin nY → Fin d → ℤ → F)
    (hsep : IsSeparated δ X) (hOP : ActiveKeysRowInj O_P δ X Y G)
    (hP_rank : ∀ j, Function.Surjective (O_P.rowMatrix (senderKeys δ X j)).mulVec)
    {k : Fin nY} (hno : ∀ a : Fin nX, X a ∉ ballLinf δ (Y k)) :
    dist ((fuzzyVOLEExecDist O_P H (vandermondeOKVS F mQ) δ X Y G targets payload).map
        fun e ↦ senderQueryView O_P (vandermondeOKVS F mQ) δ e X k)
        (PMF.uniformOfFintype (Fin d → Fin nX → F)) ≤
      ((d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) : ℕ) : ℝ) /
        Fintype.card F := by
  classical
  set O_Q := vandermondeOKVS F mQ
  have hmap : (fuzzyVOLEExecDist O_P H O_Q δ X Y G targets payload).map
        (fun e ↦ senderQueryView O_P O_Q δ e X k) =
      (fuzzyVOLERound1Dist O_P H δ X).bind fun pc ↦
        (receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (targets k) (payload k) pc.1 pc.2).map
          fun sq j a ↦ O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j) := by
    have hcomp : (fun e : FuzzyVOLEExec F d mP mQ nY ↦ senderQueryView O_P O_Q δ e X k) =
        (fun p : ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) ×
            ((Fin d → F) × (Fin d → Fin mQ → F)) ↦
          fun j a ↦ O_Q.decode (p.2.2 j) (senderOPRFKey O_P δ (p.1.2 j) (X a) j)) ∘
        (fun e ↦ ((e.storeP, e.vole), (e.shares k, e.storeQ k))) := rfl
    rw [hcomp, ← PMF.map_comp, fuzzyVOLEExecDist_map_query, PMF.map_bind]
    refine congrArg _ (funext fun pc ↦ ?_)
    rw [PMF.map_comp]; rfl
  rw [hmap]
  set bad := ⋃ j : Fin d, round1BadCoord O_P H δ X (Y k) (G k) j
  have hbad_prob : (fuzzyVOLERound1Dist O_P H δ X).toOuterMeasure bad ≤
      ((d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) : ℕ) : ℝ≥0∞) /
        Fintype.card F := by
    calc (fuzzyVOLERound1Dist O_P H δ X).toOuterMeasure bad
        ≤ ∑ j : Fin d, (fuzzyVOLERound1Dist O_P H δ X).toOuterMeasure
            (round1BadCoord O_P H δ X (Y k) (G k) j) :=
          MeasureTheory.measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : Fin d, (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) /
            Fintype.card F :=
          Finset.sum_le_sum fun j _ ↦ round1_coord_collision_prob_le O_P H hsep hOP k j
      _ = ((d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) : ℕ) : ℝ≥0∞) /
            Fintype.card F := by
          simp [Finset.sum_const, div_eq_mul_inv, mul_assoc]
  calc dist _ (PMF.uniformOfFintype (Fin d → Fin nX → F))
      ≤ ∑ pc, ((fuzzyVOLERound1Dist O_P H δ X) pc).toReal *
          dist ((receiverQueryPhase2Dist O_P H O_Q δ (Y k) (G k) (targets k) (payload k)
              pc.1 pc.2).map
            fun sq j a ↦ O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j))
            (PMF.uniformOfFintype (Fin d → Fin nX → F)) := PMF.dist_bind_left_le _ _ _
    _ ≤ ∑ pc, if pc ∈ bad then ((fuzzyVOLERound1Dist O_P H δ X) pc).toReal else 0 := by
        refine Finset.sum_le_sum fun pc _ ↦ ?_
        by_cases hpc : pc ∈ bad
        · simp only [hpc, ite_true]
          exact mul_le_of_le_one_right ENNReal.toReal_nonneg (PMF.dist_le_one _ _)
        · by_cases hsupp : pc ∈ (fuzzyVOLERound1Dist O_P H δ X).support
          · simp only [hpc, ite_false]
            have hgood : ∀ j, pc ∉ round1BadCoord O_P H δ X (Y k) (G k) j := by
              simpa [bad] using hpc
            rw [phase2_senderQueryView_uniform_of_good O_P H hmQ (targets k) (payload k)
              hsep hP_rank hno hsupp hgood, dist_self, mul_zero]
          · simp only [hpc, ite_false, (PMF.apply_eq_zero_iff _ _).2 hsupp, ENNReal.toReal_zero,
              zero_mul, le_refl]
    _ = ((fuzzyVOLERound1Dist O_P H δ X).toOuterMeasure bad).toReal :=
        (PMF.toOuterMeasure_apply_toReal _ bad).symm
    _ ≤ (((d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) : ℕ) : ℝ≥0∞) /
          Fintype.card F).toReal :=
        ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
          (Nat.cast_ne_zero.2 Fintype.card_ne_zero)) hbad_prob
    _ = ((d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) : ℕ) : ℝ) /
          Fintype.card F := by
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Non-separated sender points `(0, 0), (0, 2)` sharing cell `(0, 0)` for `δ = 1`. -/
abbrev nonSepX : Fin 2 → (Fin 2 → ℤ) := ![![0, 0], ![0, 2]]

/-- Receiver query point `(1, 10)` outside `ballLinf 1` of both `nonSepX 0` and `nonSepX 1`. -/
abbrev nonSepY : Fin 1 → (Fin 2 → ℤ) := ![![1, 10]]

/-- Target cell `(0, 0)` for the non-separated sharpness counterexample. -/
abbrev nonSepG : Fin 1 → (Fin 2 → ℤ) := ![![0, 0]]

/-- **Sharpness guard (without `2δ`-separation)**: two non-separated sender points in the same
cell `(0, 0)` that both lie outside `ballLinf 1 (1, 10)` yet share coordinate `0` always produce
identical decodings of `Q_{0, 0}`, breaking uniformity of the sender's query view. -/
theorem exists_collision_without_separation
    {O_P : LinearOKVS (Key1D 2) F mP} {H : Key1D 2 → F} {O_Q : LinearOKVS F F mQ}
    (keys : Fin 1 → F) :
    (¬ IsSeparated 1 nonSepX) ∧ (∀ a : Fin 2, nonSepX a ∉ ballLinf 1 (nonSepY 0)) ∧
      ∀ e ∈ (fuzzyVOLELinf O_P H O_Q 1 nonSepX nonSepY nonSepG keys).support,
        senderCoordDecode O_P O_Q 1 e (nonSepX 0) 0 0 =
          senderCoordDecode O_P O_Q 1 e (nonSepX 1) 0 0 := by
  refine ⟨fun hsep ↦ ?_, fun a ↦ ?_, fun e _ ↦ ?_⟩
  · have h := hsep 0 1 (by decide)
    have hval : distLinf (nonSepX 0) (nonSepX 1) = 2 := by decide
    omega
  · fin_cases a <;>
    · simp only [mem_ballLinf_iff, not_forall]
      exact ⟨1, by decide⟩
  · have hsame : senderKey1D 1 (nonSepX 0) 0 = senderKey1D 1 (nonSepX 1) 0 := by decide
    simp only [senderCoordDecode, senderOPRFKey, hsame]

end Privacy

/-! ### 3. Concrete non-vacuity witness -/

section Witness

local instance fact_prime_twenty_nine : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- Concrete `2δ`-separated sender set `X = [(0, 0), (4, 4)]` for `d = 2, δ = 1`. -/
@[expose] def witnessX : Fin 2 → (Fin 2 → ℤ) := ![![0, 0], ![4, 4]]

/-- Concrete receiver set `Y = [(1, 1), (2, 2)]` for `d = 2, δ = 1`. -/
@[expose] def witnessY : Fin 2 → (Fin 2 → ℤ) := ![![1, 1], ![2, 2]]

/-- Cell targets `G k = gridCell 3 (Y k)` for the concrete witness. -/
@[expose] def witnessG : Fin 2 → (Fin 2 → ℤ) := fun k ↦ gridCell 3 (witnessY k)

/-- Public key hash into `ZMod 29` separating all active witness keys. -/
@[expose] def witnessKeyHash : Key1D 2 → ZMod 29 :=
  fun p ↦ (5 * p.1 0 + 11 * p.1 1 + p.2 : ZMod 29)

/-- First-layer `2`-slot Vandermonde OKVS over `ZMod 29` pulled back along `witnessKeyHash`. -/
@[expose] def witnessOP : LinearOKVS (Key1D 2) (ZMod 29) 2 :=
  comapOKVS (vandermondeOKVS (ZMod 29) 2) witnessKeyHash

/-- Second-layer `5`-slot Vandermonde OKVS over `ZMod 29` (`3 + 2 = 5`, separating non-members
and size-2 batches). -/
@[expose] def witnessOQ : LinearOKVS (ZMod 29) (ZMod 29) 5 :=
  vandermondeOKVS (ZMod 29) 5

/-- Public key embedding `H k = (witnessKeyHash k)^3` for the concrete witness. -/
@[expose] def witnessH : Key1D 2 → ZMod 29 :=
  fun k ↦ witnessKeyHash k ^ 3

/-- Concrete target keys / masks `![7, 13]` in `ZMod 29`. -/
@[expose] def witnessKeys : Fin 2 → ZMod 29 := ![7, 13]

private theorem witnessX_separated : IsSeparated 1 witnessX := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide

private theorem witnessOP_activeInj : ActiveKeysRowInj witnessOP 1 witnessX witnessY witnessG := by
  intro j k₁ hk₁ k₂ hk₂ hrow
  have hhash : witnessKeyHash k₁ = witnessKeyHash k₂ := by
    have h1 := congrFun hrow 1
    simpa [witnessOP, comapOKVS, vandermondeOKVS] using h1
  have hfin : ∀ a ∈ activeKeys1D 1 witnessX witnessY witnessG j,
      ∀ b ∈ activeKeys1D 1 witnessX witnessY witnessG j,
      witnessKeyHash a = witnessKeyHash b → a = b := by
    fin_cases j <;> decide
  exact hfin k₁ (Finset.mem_coe.1 hk₁) k₂ (Finset.mem_coe.1 hk₂) hhash

private theorem witnessOP_rank :
    ∀ j : Fin 2, Function.Surjective (witnessOP.rowMatrix (senderKeys 1 witnessX j)).mulVec := by
  intro j
  rw [witnessOP, comapOKVS_rowMatrix]
  refine vandermondeOKVS_surjective_of_le (le_refl 2) ?_
  fin_cases j <;> decide

private theorem witnessMatches_eq : fuzzyMatches 1 witnessX witnessY witnessG = {(0, 0)} := by
  decide

private theorem witness_exists_fullRank_exec (payload : Fin 2 → Fin 2 → ℤ → ZMod 29) :
    ∃ e ∈ (fuzzyVOLEExecDist witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG
        witnessKeys payload).support,
      ∀ k j, Function.Surjective (witnessOQ.rowMatrix
        (receiverOPRFKeys witnessOP witnessH 1 (e.vole j) (e.storeP j)
          (witnessG k) (witnessY k j))).mulVec := by
  have hP0_nonempty := (PMF.pi fun j : Fin 2 ↦
    let M := witnessOP.rowMatrix (senderKeys 1 witnessX j)
    encodeDist M (rightInvOrZero M) (witnessH ∘ senderKeys 1 witnessX j)).support_nonempty
  obtain ⟨P, hP⟩ := hP0_nonempty
  let c0 : Fin 2 → VOLECorrelation (ZMod 29) 2 := fun _ ↦ voleSample ![0, 0] ![0, 1] 0
  have hc0 : c0 ∈ (PMF.pi fun _j : Fin 2 ↦ voleIdealDist (ZMod 29) 2).support := by
    rw [PMF.mem_support_pi_iff]
    intro j
    rw [mem_support_voleIdealDist_iff]
    exact valid_voleSample _ _ _
  have hpc : (P, c0) ∈ (fuzzyVOLERound1Dist witnessOP witnessH 1 witnessX).support := by
    rw [fuzzyVOLERound1Dist, PMF.mem_support_bind_iff]
    exact ⟨P, hP, by rw [PMF.mem_support_map_iff]; exact ⟨c0, hc0, rfl⟩⟩
  have hsq_nonempty := (PMF.pi fun k : Fin 2 ↦
    receiverQueryPhase2Dist witnessOP witnessH witnessOQ 1 (witnessY k) (witnessG k)
      (witnessKeys k) (payload k) P c0).support_nonempty
  obtain ⟨sq, hsq⟩ := hsq_nonempty
  refine ⟨⟨P, c0, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩, ?_, fun k j ↦ ?_⟩
  · rw [fuzzyVOLEExecDist, PMF.mem_support_bind_iff]
    exact ⟨(P, c0), hpc, by rw [PMF.mem_support_map_iff]; exact ⟨sq, hsq, rfl⟩⟩
  · refine vandermondeOKVS_surjective_of_le (by norm_num) ?_
    intro i₁ i₂ heq
    have hval : ∀ i : Fin 3,
        receiverOPRFKeys witnessOP witnessH 1 (c0 j) (P j) (witnessG k) (witnessY k j) i =
          witnessKeyHash (witnessG k, interval1D 1 (witnessY k j) i) := fun i ↦ by
      rw [receiverOPRFKeys, receiverOPRFKey,
        senderOPRF_eq witnessOP witnessH (valid_voleSample _ _ _)]
      simp [receiverOPRF, witnessOP, comapOKVS, vandermondeOKVS, LinearOKVS.decode,
        Fin.sum_univ_two]
    rw [hval i₁, hval i₂] at heq
    fin_cases k <;> fin_cases j <;> fin_cases i₁ <;> fin_cases i₂ <;>
      first | rfl | exact absurd heq (by decide)

/-- **Concrete non-vacuity witness (`witness_fuzzyVOLE_d2_delta1_F29`)**: jointly verifies for
`d = 2, δ = 1, F = ZMod 29`, `X = [(0, 0), (4, 4)]`, `Y = [(1, 1), (2, 2)]`:
1. `X` is `2δ`-separated and `witnessOP` is injective on all active keys;
2. `witnessOQ` separates non-members (`3 < 5`) and batches of size `2` (`3 + 2 ≤ 5`);
3. Exact $L_\infty$ match on `((0, 0), (1, 1))`, exact non-match on `((0, 0), (2, 2))` and
   `(4, 4)`, with a supported full-rank execution achieving `fuzzyVOLEEval = keys 0`;
4. Exact $L_2$ distance-share recovery `((eval - masks 0).val) = 2 = distLpPow 2 (0, 0) (1, 1)`
   under the no-wraparound guard `2 * 1 ^ 2 < 29`;
5. Both the key-collision bound and the tight end-to-end PSI false-positive bound are at most
   `12 / 29 < 1 / 2`, while single-pair out-of-ball statistical distance is `≤ 3 / 29`;
6. Exact zero-error sender privacy (`receiverRound1View = uniform`) and non-trivial receiver
   privacy on `Y 1 = (2, 2)` (`dist ≤ 20 / 29 < 1`). -/
theorem witness_fuzzyVOLE_d2_delta1_F29 :
    IsSeparated 1 witnessX ∧
    ActiveKeysRowInj witnessOP 1 witnessX witnessY witnessG ∧
    SeparatesNonMember witnessOQ 3 ∧
    SeparatesBatch witnessOQ 3 2 ∧
    fuzzyMatches 1 witnessX witnessY witnessG = {(0, 0)} ∧
    (∃ e ∈ (fuzzyVOLELinf witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG
        witnessKeys).support,
      fuzzyVOLEEval witnessOP witnessOQ 1 e (witnessX 0) 0 = witnessKeys 0) ∧
    (∃ e ∈ (fuzzyVOLELp witnessOP witnessH witnessOQ 1 2 witnessX witnessY witnessG
        witnessKeys).support,
      (fuzzyVOLEEval witnessOP witnessOQ 1 e (witnessX 0) 0 - witnessKeys 0).val = 2 ∧
      distLpPow 2 (witnessX 0) (witnessY 0) = 2) ∧
    dist ((fuzzyVOLELinf witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG
        witnessKeys).map fun e ↦ fuzzyVOLEEval witnessOP witnessOQ 1 e (witnessX 0) 1)
        (PMF.uniformOfFintype (ZMod 29)) ≤ 3 / 29 ∧
    ((fuzzyVOLELinf witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG
        witnessKeys).toOuterMeasure
      {e | HasOutOfBallKeyCollision witnessOP witnessH 1 witnessX witnessY witnessG e}).toReal <
      1 / 2 ∧
    ((fuzzyVOLELinf witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG
        witnessKeys).toOuterMeasure
      {e | ∃ p ∈ fuzzyVOLELinfPSIOutput witnessOP witnessOQ 1 e witnessX witnessKeys,
        p ∉ fuzzyMatches 1 witnessX witnessY witnessG}).toReal < 1 / 2 ∧
    (fuzzyVOLELinf witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG witnessKeys).map
        receiverRound1View =
      PMF.uniformOfFintype (Fin 2 → (ZMod 29 × (Fin 2 → ZMod 29)) × (Fin 2 → ZMod 29)) ∧
    dist ((fuzzyVOLELinf witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG
        witnessKeys).map fun e ↦ senderQueryView witnessOP witnessOQ 1 e witnessX 1)
        (PMF.uniformOfFintype (Fin 2 → Fin 2 → ZMod 29)) ≤ 20 / 29 := by
  have hsep := witnessX_separated
  have hinj := witnessOP_activeInj
  have hOQ1 : SeparatesNonMember witnessOQ 3 := vandermondeOKVS_separatesNonMember (by norm_num)
  have hOQ2 : SeparatesBatch witnessOQ 3 2 := vandermondeOKVS_separatesBatch (by norm_num)
  have hmatch := witnessMatches_eq
  obtain ⟨eLinf, heLinf, hQ_Linf⟩ := witness_exists_fullRank_exec (linfPayload 2 2)
  obtain ⟨eL2, heL2, hQ_L2⟩ := witness_exists_fullRank_exec (lpPayload 2 witnessY)
  have hcell0 : gridCell 3 (witnessX 0) = witnessG 0 := by decide
  have hball0 : witnessX 0 ∈ ballLinf 1 (witnessY 0) := by rw [mem_ballLinf_iff]; decide
  have hno1 : ∀ a : Fin 2, witnessX a ∉ ballLinf 1 (witnessY 1) := fun a hb ↦ by
    rw [mem_ballLinf_iff] at hb
    fin_cases a <;> exact absurd (hb 0) (by decide)
  have hkc : ((fuzzyVOLELinf witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG
      witnessKeys).toOuterMeasure
    {e | HasOutOfBallKeyCollision witnessOP witnessH 1 witnessX witnessY witnessG e}).toReal <
      1 / 2 := by
    have h := fuzzyVOLELinf_keyCollision_le witnessOP witnessH witnessOQ witnessX witnessY witnessG
      witnessKeys hinj
    have h' := ENNReal.toReal_mono
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp [ZMod.card])) h
    refine lt_of_le_of_lt h' ?_
    simp only [ZMod.card, ENNReal.toReal_div, ENNReal.toReal_natCast]; norm_num
  have hfp : ((fuzzyVOLELinf witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG
      witnessKeys).toOuterMeasure
    {e | ∃ p ∈ fuzzyVOLELinfPSIOutput witnessOP witnessOQ 1 e witnessX witnessKeys,
      p ∉ fuzzyMatches 1 witnessX witnessY witnessG}).toReal < 1 / 2 := by
    have h := fuzzyVOLELinf_falsePositive_le witnessOP witnessH witnessOQ witnessX witnessY witnessG
      witnessKeys hinj hOQ1
    have hcard : (fuzzyMatches 1 witnessX witnessY witnessG)ᶜ.card = 3 := by rw [hmatch]; decide
    rw [hcard] at h
    have h' := ENNReal.toReal_mono
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp [ZMod.card])) h
    refine lt_of_le_of_lt h' ?_
    simp only [ZMod.card, ENNReal.toReal_div, ENNReal.toReal_natCast]; norm_num
  refine ⟨hsep, hinj, hOQ1, hOQ2, hmatch,
    ⟨eLinf, heLinf, fuzzyVOLELinf_correct heLinf hcell0 hball0 witnessOP_rank (hQ_Linf 0)⟩,
    ⟨eL2, heL2, ?_, by decide⟩, ?_, hkc, hfp,
    fuzzyVOLE_sender_private witnessOP witnessH witnessOQ 1 witnessX witnessY witnessG witnessKeys
      (linfPayload 2 2), ?_⟩
  · have hv := fuzzyVOLELp_zmod_val_eq_distLpPow (q := 29) (by norm_num) heL2 hcell0 hball0
      witnessOP_rank (hQ_L2 0)
    have hd : distLpPow 2 (witnessX 0) (witnessY 0) = 2 := by decide
    omega
  · have h := fuzzyVOLELinf_outOfBall_uniform witnessOP witnessH witnessOQ witnessKeys hinj hOQ1
      (fun h ↦ hno1 0 h.2)
    simpa [ZMod.card] using h
  · have h := fuzzyVOLE_receiver_private_of_separated witnessOP witnessH (mQ := 5) (by norm_num)
      witnessKeys (linfPayload 2 2) hsep hinj witnessOP_rank hno1
    simpa [ZMod.card, fuzzyVOLELinf, witnessOQ] using h

end Witness

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.FuzzyVOLE
