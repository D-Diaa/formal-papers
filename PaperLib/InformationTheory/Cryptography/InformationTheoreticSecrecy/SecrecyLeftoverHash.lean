module

public import PaperLib.Computability.Complexity.Distributions
public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.PerfectSecrecy
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.Defs
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.LeftoverHash
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.UniversalHash
public import PaperLib.InformationTheory.Renyi.Entropy
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange

import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shannon Perfect Secrecy, Shamir Secret Sharing, and Leftover Hash Lemma

Unified information-theoretic secrecy and randomness extraction in
`InformationTheory.NetworkCrypto`, proved under standard Lean axioms:

1. **Shannon Perfect Secrecy & One-Time Pad Tightness**:
   - `HasPerfectSecrecy`, `shannon_perfectSecrecy_keyCard_ge`,
     `shannon_perfectSecrecy_entropy_ge`, `hasPerfectSecrecy_groupOTP`,
     `hasPerfectSecrecy_addGroupOTP`,
     `hasPerfectSecrecy_iff_uniform_and_bijective_of_card_eq`, and concrete witnesses.
2. **Shamir `(t, n)` Threshold Secret Sharing**:
   - `exists_shamirEvalPoints`, `shamirPoly`, `shamirShare`, `shamirReconstruct`,
     `shamirReconstruct_eq`, `shamirShare_restrict_uniform`, `shamirShare_hasPerfectSecrecy`,
     `shamirSecretSharing_perfectThreshold`, and `(2, 3)`-threshold witnesses over `ZMod 5`.
3. **Impagliazzo–Levin–Luby Leftover Hash Lemma**:
   - `IsTwoUniversalHash`, `IsStronglyTwoUniversalHash`,
     `pmfL1Dist_eq_two_mul_statisticalDistance`, `pmfCollisionProb_eq_exp_neg_renyiTwo`,
     `pmfMinEntropy_le_pmfRenyiTwo`, `leftoverHashLemma_l1_collision_le`,
     `leftoverHashLemma_l1_renyiTwo_le`, `leftoverHashLemma_tv_renyiTwo_le`,
     `leftoverHashLemma_l1_minEntropy_le`, `leftoverHashLemma_sideInfo_l1_le`,
     and concrete witnesses.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory PaperLib.InformationTheory

namespace InformationTheory.NetworkCrypto

/-! ### Section 1: Shannon Perfect Secrecy, Key-Size Impossibility & One-Time-Pad Tightness -/

section PerfectSecrecy

/-- Shannon's perfect secrecy condition for deterministic-key encryption `enc : K → M → C`:
for every positive-probability plaintext `m` and every ciphertext `c`, the joint mass
`cipherJointPMF pM pK enc (m, c)` factors as `pM m * cipherPMF pM pK enc c`. -/
def HasPerfectSecrecy {M K C : Type*} (pM : PMF M) (pK : PMF K) (enc : K → M → C) : Prop :=
  InformationTheory.HasPerfectSecrecy pM pK enc

/-- Definitional unfolding of `HasPerfectSecrecy`. -/
lemma hasPerfectSecrecy_def {M K C : Type*} (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m : M, pM m ≠ 0 → ∀ c : C,
        cipherJointPMF pM pK enc (m, c) = pM m * cipherPMF pM pK enc c :=
  InformationTheory.hasPerfectSecrecy_iff pM pK enc

/-- Characterization of `HasPerfectSecrecy` via joint probability factorization. -/
@[simp, grind =]
theorem hasPerfectSecrecy_iff {M K C : Type*} (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m : M, pM m ≠ 0 → ∀ c : C,
        cipherJointPMF pM pK enc (m, c) = pM m * cipherPMF pM pK enc c :=
  InformationTheory.hasPerfectSecrecy_iff pM pK enc

/-- Mutual-information characterization of `HasPerfectSecrecy`. -/
theorem hasPerfectSecrecy_iff_mutualInfo_eq_zero {M K C : Type*}
    [MeasurableSpace M] [MeasurableSingletonClass M]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      mutualInfo (cipherJointPMF pM pK enc).toMeasure = 0 :=
  InformationTheory.hasPerfectSecrecy_iff_mutualInfo_eq_zero pM pK enc

/-- Bayes posterior invariance characterization of `HasPerfectSecrecy`. -/
theorem hasPerfectSecrecy_iff_posterior_eq_prior {M K C : Type*}
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ c : C, cipherPMF pM pK enc c ≠ 0 → ∀ m : M,
        cipherJointPMF pM pK enc (m, c) / cipherPMF pM pK enc c = pM m :=
  InformationTheory.hasPerfectSecrecy_iff_posterior_eq_prior pM pK enc

/-- Shannon's likelihood-constancy criterion for `HasPerfectSecrecy`. -/
theorem hasPerfectSecrecy_iff_likelihood_const {M K C : Type*}
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) :
    HasPerfectSecrecy pM pK enc ↔
      ∀ m₁ m₂ : M, pM m₁ ≠ 0 → pM m₂ ≠ 0 →
        pK.map (fun k ↦ enc k m₁) = pK.map (fun k ↦ enc k m₂) :=
  InformationTheory.hasPerfectSecrecy_iff_likelihood_const pM pK enc

/-- **Shannon's Key-Size Impossibility Theorem**: for finite message, key, and ciphertext
alphabets, if `pM` has full support, `dec : K → C → M` satisfies `dec k (enc k m) = m`, and
`(pM, pK, enc)` has perfect secrecy, then `|M| ≤ |K|` and `|M| ≤ |C|`. -/
theorem shannon_perfectSecrecy_keyCard_ge {M K C : Type*}
    [Fintype M] [Fintype K] [Fintype C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (dec : K → C → M)
    (hsupp : ∀ m : M, pM m ≠ 0)
    (hdec : ∀ k m, dec k (enc k m) = m)
    (hsec : HasPerfectSecrecy pM pK enc) :
    Fintype.card M ≤ Fintype.card K ∧ Fintype.card M ≤ Fintype.card C := by
  have hinj : ∀ k : K, Function.Injective (enc k) := fun k m₁ m₂ hm ↦ by
    have h := congrArg (dec k) hm
    rwa [hdec k m₁, hdec k m₂] at h
  exact (card_le_card_of_hasPerfectSecrecy pM pK enc hsupp hsec hinj).symm

/-- **Shannon's Entropic Key-Size Bound**: for any finite message, key, and ciphertext alphabets,
if `dec : K → C → M` recovers every plaintext (`∀ k m, dec k (enc k m) = m`) and
`HasPerfectSecrecy pM pK enc` holds (with no full-support assumption), then
`H(pM) ≤ H(pK)`. -/
theorem shannon_perfectSecrecy_entropy_ge {M K C : Type*}
    [Fintype M] [Fintype K] [Finite C]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C) (dec : K → C → M)
    (hdec : ∀ k m, dec k (enc k m) = m)
    (hsec : HasPerfectSecrecy pM pK enc) :
    pmfShannonEntropyReal pM ≤ pmfShannonEntropyReal pK := by
  classical
  have : Fintype C := Fintype.ofFinite C
  obtain ⟨m₀, _⟩ := pM.support_nonempty
  obtain ⟨k₀, _⟩ := pK.support_nonempty
  have : Nonempty C := ⟨enc k₀ m₀⟩
  let mM : MeasurableSpace M := ⊤
  let msM : MeasurableSingletonClass M := ⟨fun _ ↦ trivial⟩
  let mK : MeasurableSpace K := ⊤
  let msK : MeasurableSingletonClass K := ⟨fun _ ↦ trivial⟩
  let mC : MeasurableSpace C := ⊤
  let msC : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let P : Measure (M × K) := (pM.prod pK).toMeasure
  let rvM : M × K → M := Prod.fst
  let rvK : M × K → K := Prod.snd
  let rvC : M × K → C := fun mk ↦ enc mk.2 mk.1
  have hM_meas : AEMeasurable rvM P := Measurable.of_discrete.aemeasurable
  have hK_meas : AEMeasurable rvK P := Measurable.of_discrete.aemeasurable
  have hC_meas : AEMeasurable rvC P := Measurable.of_discrete.aemeasurable
  have hmap_MC : P.map (fun mk ↦ (rvM mk, rvC mk)) = (cipherJointPMF pM pK enc).toMeasure := by
    rw [cipherJointPMF_def]
    exact PMF.toMeasure_map (fun mk : M × K ↦ (mk.1, enc mk.2 mk.1)) (pM.prod pK)
      Measurable.of_discrete
  have hmap_K : P.map rvK = pK.toMeasure := by
    rw [PMF.toMeasure_map Prod.snd (pM.prod pK) Measurable.of_discrete]
    congr 1
    ext k
    rw [PMF.map_snd_apply]
    simp_rw [PMF.prod_apply, ENNReal.tsum_mul_right, pM.tsum_coe, one_mul]
  have hHM_eq : pmfShannonEntropyReal pM = condEntropyRVReal rvM rvC P := by
    rw [condEntropyRVReal_def, hmap_MC]
    exact ((hasPerfectSecrecy_iff_condEntropyReal_eq pM pK enc).1 hsec).symm
  have hHK_eq : pmfShannonEntropyReal pK = shannonEntropyRVReal rvK P := by
    rw [shannonEntropyRVReal_def, hmap_K, shannonEntropyReal_toMeasure]
  have hchain₁ : condEntropyRVReal (fun mk ↦ (rvM mk, rvK mk)) rvC P =
      condEntropyRVReal rvK rvC P + condEntropyRVReal rvM (fun mk ↦ (rvK mk, rvC mk)) P :=
    condEntropyRVReal_prod_left hM_meas hK_meas hC_meas
  have hchain₂ : condEntropyRVReal (fun mk ↦ (rvK mk, rvM mk)) rvC P =
      condEntropyRVReal rvM rvC P + condEntropyRVReal rvK (fun mk ↦ (rvM mk, rvC mk)) P :=
    condEntropyRVReal_prod_left hK_meas hM_meas hC_meas
  have hswap : condEntropyRVReal (fun mk ↦ (rvK mk, rvM mk)) rvC P =
      condEntropyRVReal (fun mk ↦ (rvM mk, rvK mk)) rvC P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun mk ↦ (rvM mk, rvK mk)) rvC P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
      (hM_meas.prodMk hK_meas) hC_meas
  have hnn : 0 ≤ condEntropyRVReal rvK (fun mk ↦ (rvM mk, rvC mk)) P :=
    condEntropyRVReal_nonneg rvK (fun mk ↦ (rvM mk, rvC mk)) P
  have hM_given_KC : condEntropyRVReal rvM (fun mk ↦ (rvK mk, rvC mk)) P = 0 := by
    let g : K × C → M := fun kc ↦ dec kc.1 kc.2
    have hg_comp : rvM = g ∘ (fun mk ↦ (rvK mk, rvC mk)) := by
      ext ⟨m, k⟩
      exact (hdec k m).symm
    rw [hg_comp]
    exact condEntropyRVReal_comp_self Measurable.of_discrete (hK_meas.prodMk hC_meas)
  have hK_le : condEntropyRVReal rvK rvC P ≤ shannonEntropyRVReal rvK P :=
    condEntropyRVReal_le_shannonEntropyRVReal hK_meas hC_meas
  linarith

/-- **General Finite-Group One-Time Pad**: over any finite group `(G, *)`, encrypting via
`enc k m := m * k` and decrypting via `dec k c := c * k⁻¹` satisfies `dec k (enc k m) = m`,
achieves perfect secrecy with uniform key `PMF.uniformFintype G` for every message law `pM`,
and attains tight key entropy `H(U_G) = log |G|`. -/
theorem hasPerfectSecrecy_groupOTP {G : Type*} [Group G] [Fintype G] :
    (∀ k m : G, (m * k) * k⁻¹ = m) ∧
      (∀ pM : PMF G, HasPerfectSecrecy pM (PMF.uniformFintype G) (fun k m ↦ m * k)) ∧
      pmfShannonEntropyReal (PMF.uniformFintype G) = Real.log (Fintype.card G) := by
  refine ⟨fun k m ↦ mul_inv_cancel_right m k, fun pM ↦ ?_,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype G)).mpr rfl⟩
  refine hasPerfectSecrecy_of_uniformFintype_bijective pM (fun k m ↦ m * k) fun m _ ↦ ?_
  exact ⟨fun k₁ k₂ h ↦ mul_left_cancel h, fun c ↦ ⟨m⁻¹ * c, mul_inv_cancel_left m c⟩⟩

/-- **General Finite Additive-Group One-Time Pad**: over any finite additive group `(G, +)`,
encrypting via `enc k m := m + k` and decrypting via `dec k c := c - k` satisfies
`dec k (enc k m) = m`, achieves perfect secrecy with uniform key `PMF.uniformFintype G` for every
message law `pM`, and attains tight key entropy `H(U_G) = log |G|`. -/
theorem hasPerfectSecrecy_addGroupOTP {G : Type*} [AddGroup G] [Fintype G] :
    (∀ k m : G, (m + k) - k = m) ∧
      (∀ pM : PMF G, HasPerfectSecrecy pM (PMF.uniformFintype G) (fun k m ↦ m + k)) ∧
      pmfShannonEntropyReal (PMF.uniformFintype G) = Real.log (Fintype.card G) := by
  refine ⟨fun k m ↦ add_sub_cancel_right m k, fun pM ↦ ?_,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype G)).mpr rfl⟩
  refine hasPerfectSecrecy_of_uniformFintype_bijective pM (fun k m ↦ m + k) fun m _ ↦ ?_
  exact ⟨fun k₁ k₂ h ↦ add_left_cancel h, fun c ↦ ⟨-m + c, add_neg_cancel_left m c⟩⟩

/-- **Shannon's Latin-Square / Tightness Characterization**: when `|K| = |M|` and `|C| = |M|`,
every message has positive prior probability (`∀ m, pM m ≠ 0`), and every key induces an
injective map (`∀ k, Injective (enc k)`), `HasPerfectSecrecy pM pK enc` holds if and only if
`pK` is uniform on `K` and `fun k ↦ enc k m` is bijective for every `m : M`. -/
theorem hasPerfectSecrecy_iff_uniform_and_bijective_of_card_eq {M K C : Type*}
    [Fintype M] [Fintype K] [Fintype C] [Nonempty K]
    (pM : PMF M) (pK : PMF K) (enc : K → M → C)
    (hKM : Fintype.card K = Fintype.card M)
    (hCM : Fintype.card C = Fintype.card M)
    (hsupp : ∀ m : M, pM m ≠ 0)
    (hinj : ∀ k : K, Function.Injective (enc k)) :
    HasPerfectSecrecy pM pK enc ↔
      pK = PMF.uniformFintype K ∧ ∀ m : M, Function.Bijective (fun k ↦ enc k m) := by
  classical
  constructor
  · intro hsec
    have hM_pos : 0 < Fintype.card M := hKM ▸ Fintype.card_pos
    have hM_ne : Nonempty M := Fintype.card_pos_iff.mp hM_pos
    obtain ⟨m₀⟩ := hM_ne
    have hKC : Fintype.card K = Fintype.card C := hKM.trans hCM.symm
    have hMC : Fintype.card M = Fintype.card C := hCM.symm
    have henc_bij : ∀ k : K, Function.Bijective (enc k) := fun k ↦
      (Fintype.bijective_iff_injective_and_card (enc k)).2 ⟨hinj k, hMC⟩
    have hcol_bij : ∀ m : M, Function.Bijective (fun k ↦ enc k m) := by
      intro m
      refine (Fintype.bijective_iff_injective_and_card (fun k ↦ enc k m)).2 ⟨?_, hKC⟩
      intro k₁ k₂ hk12
      by_contra hne
      let c₀ := enc k₁ m
      have hc₀_pos : cipherPMF pM pK enc c₀ ≠ 0 := by
        obtain ⟨k_act, hk_act⟩ := pK.support_nonempty
        have hk_act_ne : pK k_act ≠ 0 := (pK.mem_support_iff k_act).1 hk_act
        obtain ⟨m_act, hm_act⟩ := (henc_bij k_act).surjective c₀
        have hle : pM m_act * pK k_act ≤ cipherPMF pM pK enc c₀ := by
          rw [cipherPMF_apply_fintype]
          refine le_trans ?_
            (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ m_act))
          refine mul_le_mul_right ?_ (pM m_act)
          refine le_trans ?_
            (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k_act))
          simp [hm_act]
        exact fun hc0 ↦ mul_ne_zero (hsupp m_act) hk_act_ne
          (le_antisymm (hle.trans_eq hc0) zero_le)
      have hex_key : ∀ m' : M, ∃ k : K, enc k m' = c₀ := fun m' ↦ by
        have hj_ne : cipherJointPMF pM pK enc (m', c₀) ≠ 0 := by
          rw [(hasPerfectSecrecy_iff pM pK enc).1 hsec m' (hsupp m') c₀]
          exact mul_ne_zero (hsupp m') hc₀_pos
        rw [cipherJointPMF_apply_fintype, mul_ne_zero_iff] at hj_ne
        by_contra hnone
        push Not at hnone
        apply hj_ne.2
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        simp [hnone k]
      let S : M → Finset K := fun m' ↦ Finset.univ.filter fun k : K ↦ enc k m' = c₀
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset M) S := by
        intro m₁ _ m₂ _ hm12
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro k hk₁ hk₂
        rw [Finset.mem_filter] at hk₁ hk₂
        exact hm12 (hinj k (hk₁.2.trans hk₂.2.symm))
      have hsum_le : ∑ m' : M, (S m').card ≤ Fintype.card K := by
        rw [← Finset.card_biUnion hdisj]
        exact Finset.card_le_univ _
      have hcard_ge_one : ∀ m' : M, 1 ≤ (S m').card := fun m' ↦ by
        obtain ⟨k, hk⟩ := hex_key m'
        exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
      have hcard_ge_two : 2 ≤ (S m).card := by
        have hsub : ({k₁, k₂} : Finset K) ⊆ S m := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with hk | hk
          · rw [hk]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k₁, rfl⟩
          · rw [hk]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ k₂, hk12.symm⟩
        simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      have hsum_ge : Fintype.card M + 1 ≤ ∑ m' : M, (S m').card := by
        have hsplit : ∑ m' : M, (S m').card =
            (S m).card + ∑ m' ∈ Finset.univ.erase m, (S m').card :=
          (Finset.add_sum_erase Finset.univ (fun m' ↦ (S m').card) (Finset.mem_univ m)).symm
        have herase : Fintype.card M - 1 ≤ ∑ m' ∈ Finset.univ.erase m, (S m').card := by
          calc
            Fintype.card M - 1 = (Finset.univ.erase m).card • 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, smul_eq_mul,
                mul_one]
            _ ≤ ∑ m' ∈ Finset.univ.erase m, (S m').card :=
              Finset.card_nsmul_le_sum (Finset.univ.erase m) (fun m' ↦ (S m').card) 1
                (fun m' _ ↦ hcard_ge_one m')
        omega
      omega
    have hpK_unif : pK = PMF.uniformFintype K := by
      obtain ⟨c₀⟩ : Nonempty C := ⟨enc (Classical.arbitrary K) m₀⟩
      have hpK_const : ∀ k : K, pK k = cipherPMF pM pK enc c₀ := by
        intro k
        have hcol_m : ∀ m : M, (pK.map (fun k' ↦ enc k' m)) c₀ = cipherPMF pM pK enc c₀ :=
          fun m ↦ congrArg (fun q : PMF C ↦ q c₀)
            ((hasPerfectSecrecy_iff_map_eq pM pK enc).1 hsec m (hsupp m))
        obtain ⟨m, hm⟩ := (henc_bij k).surjective c₀
        rw [← hcol_m m, PMF.map_apply, tsum_eq_single k]
        · simp [hm]
        · intro k' hk'
          exact ite_eq_right_iff.mpr fun h ↦ absurd ((hcol_bij m).injective (hm.trans h)).symm hk'
      have hsum : (Fintype.card K : ℝ≥0∞) * cipherPMF pM pK enc c₀ = 1 := by
        calc
          (Fintype.card K : ℝ≥0∞) * cipherPMF pM pK enc c₀
              = ∑ _ : K, cipherPMF pM pK enc c₀ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = ∑ k : K, pK k := Finset.sum_congr rfl fun k _ ↦ (hpK_const k).symm
          _ = 1 := by rw [← tsum_fintype (L := SummationFilter.unconditional K), pK.tsum_coe]
      have hc₀_val : cipherPMF pM pK enc c₀ = (Fintype.card K : ℝ≥0∞)⁻¹ := by
        have hne0 : (Fintype.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have hneTop : (Fintype.card K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
        have hmul := congrArg ((Fintype.card K : ℝ≥0∞)⁻¹ * ·) hsum
        rwa [← mul_assoc, ENNReal.inv_mul_cancel hne0 hneTop, one_mul, mul_one] at hmul
      ext k
      rw [hpK_const k, hc₀_val, PMF.uniformFintype_apply]
    exact ⟨hpK_unif, hcol_bij⟩
  · rintro ⟨rfl, hbij⟩
    exact hasPerfectSecrecy_of_uniformFintype_bijective pM enc (fun m _ ↦ hbij m)

/-- Non-vacuity and sharpness witnesses for Shannon's perfect secrecy theory:
1. The additive one-time pad over `ZMod 3` achieves perfect secrecy for every plaintext
   distribution.
2. No decryptable encryption with key space `Fin 2` can protect the uniform distribution on
   `Fin 3`. -/
theorem exists_zmod3_otp_and_fin2_impossibility :
    (∀ pM : PMF (ZMod 3),
      HasPerfectSecrecy pM (PMF.uniformFintype (ZMod 3)) (fun k m : ZMod 3 ↦ m + k)) ∧
    (∀ (pK : PMF (Fin 2)) (enc : Fin 2 → Fin 3 → Fin 3) (dec : Fin 2 → Fin 3 → Fin 3),
      (∀ k m, dec k (enc k m) = m) →
      ¬ HasPerfectSecrecy (PMF.uniformFintype (Fin 3)) pK enc) := by
  refine ⟨hasPerfectSecrecy_addGroupOTP.2.1, fun pK enc dec hdec hsec ↦ ?_⟩
  have hcard := (shannon_perfectSecrecy_keyCard_ge (PMF.uniformFintype (Fin 3)) pK enc dec
    (fun m ↦ by simp [PMF.uniformFintype_apply]) hdec hsec).1
  simp at hcard

end PerfectSecrecy

/-! ### Section 2: Shamir `(t, n)` Polynomial Threshold Secret Sharing over `𝔽_q` -/

section ShamirSecretSharing

open Polynomial

/-- Over any finite field `F` with `n < Fintype.card F`, there exist `n` pairwise distinct
nonzero evaluation points `α : Fin n → F`. -/
theorem exists_shamirEvalPoints {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : n < Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ ∀ i : Fin n, α i ≠ 0 := by
  classical
  let nonzeroSet : Finset F := Finset.univ.erase 0
  have hcard : n ≤ nonzeroSet.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin n ≃ ↥S := (finCongr hS_card.symm).trans (Finset.equivFin S).symm
  refine ⟨fun i ↦ (e i).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun i h0 ↦ ?_⟩
  have hmem : (0 : F) ∈ nonzeroSet := hS_sub (h0 ▸ (e i).2)
  exact (Finset.mem_erase.mp hmem).1 rfl

/-- Shamir secret-sharing polynomial `f(X) = s + ∑_{j=0}^{t-2} r_j X^{j+1}` of degree `< t`
with constant term `s` (for `t ≥ 1`). -/
def shamirPoly {F : Type*} [Semiring F] {t : ℕ} (s : F) (r : Fin (t - 1) → F) : Polynomial F :=
  C s + ∑ j : Fin (t - 1), C (r j) * X ^ (j.1 + 1)

/-- Definitional unfolding of `shamirPoly`. -/
lemma shamirPoly_def {F : Type*} [Semiring F] {t : ℕ} (s : F) (r : Fin (t - 1) → F) :
    shamirPoly s r = C s + ∑ j : Fin (t - 1), C (r j) * X ^ (j.1 + 1) := by
  rw [shamirPoly]

private lemma eval_finset_sum_poly {F ι : Type*} [CommSemiring F] (s : Finset ι)
    (g : ι → Polynomial F) (x : F) :
    (∑ i ∈ s, g i).eval x = ∑ i ∈ s, (g i).eval x :=
  map_sum (Polynomial.evalRingHom x) g s

private lemma coeff_finset_sum_poly {F ι : Type*} [Semiring F] (s : Finset ι)
    (g : ι → Polynomial F) (n : ℕ) :
    (∑ i ∈ s, g i).coeff n = ∑ i ∈ s, (g i).coeff n :=
  map_sum (Polynomial.lcoeff F n) g s

/-- Evaluating `shamirPoly s r` at `0` recovers the secret `s`. -/
@[simp]
theorem shamirPoly_eval_zero {F : Type*} [CommRing F] {t : ℕ}
    (s : F) (r : Fin (t - 1) → F) :
    (shamirPoly s r).eval 0 = s := by
  rw [shamirPoly_def, eval_add, eval_C, eval_finset_sum_poly]
  simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero _), mul_zero,
    Finset.sum_const_zero, add_zero]

/-- Degree bound for `shamirPoly s r`: `(shamirPoly s r).degree < t` whenever `1 ≤ t`. -/
theorem shamirPoly_degree_lt {F : Type*} [CommRing F] {t : ℕ} (ht : 1 ≤ t)
    (s : F) (r : Fin (t - 1) → F) :
    (shamirPoly s r).degree < t := by
  rw [shamirPoly_def]
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr ht)
  · refine lt_of_le_of_lt (degree_sum_le Finset.univ fun k : Fin (t - 1) ↦ C (r k) * X ^ (k.1 + 1))
      ?_
    have hbot : (⊥ : WithBot ℕ) < (t : WithBot ℕ) := WithBot.bot_lt_coe t
    rw [Finset.sup_lt_iff hbot]
    intro k _
    have hk : k.1 + 1 < t := by have := k.isLt; omega
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le (k.1 + 1) (r k)) (WithBot.coe_lt_coe.mpr hk)

/-- Constant coefficient of `shamirPoly s r` equals `s`. -/
@[simp]
theorem shamirPoly_coeff_zero {F : Type*} [CommRing F] {t : ℕ}
    (s : F) (r : Fin (t - 1) → F) :
    (shamirPoly s r).coeff 0 = s := by
  rw [shamirPoly_def, coeff_add, coeff_C_zero, coeff_finset_sum_poly]
  simp only [coeff_C_mul_X_pow]
  have hzero : (∑ k : Fin (t - 1), if (0 : ℕ) = k.1 + 1 then r k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Nat.succ_ne_zero k.1)
  rw [hzero, add_zero]

/-- Higher coefficients of `shamirPoly s r`: for `j : Fin (t - 1)`,
`(shamirPoly s r).coeff (j.1 + 1) = r j`. -/
@[simp]
theorem shamirPoly_coeff_succ {F : Type*} [CommRing F] {t : ℕ}
    (s : F) (r : Fin (t - 1) → F) (j : Fin (t - 1)) :
    (shamirPoly s r).coeff (j.1 + 1) = r j := by
  rw [shamirPoly_def, coeff_add, coeff_C_succ, zero_add, coeff_finset_sum_poly]
  have hterm : ∀ k : Fin (t - 1),
      (C (r k) * X ^ (k.1 + 1)).coeff (j.1 + 1) = if j = k then r k else 0 := fun k ↦ by
    rw [coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : j.1 + 1 ≠ k.1 + 1 := fun h ↦ hjk (Fin.ext (by omega))
      simp only [hne, ↓reduceIte, hjk]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq Finset.univ j r, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h)]

/-- Representation theorem for polynomials of degree `< t`: every `f : Polynomial F` with
`f.degree < t` equals `shamirPoly (f.eval 0) (fun j ↦ f.coeff (j.1 + 1))`. -/
theorem shamirPoly_ext {F : Type*} [CommRing F] {t : ℕ} (ht : 1 ≤ t)
    {f : Polynomial F} (hf : f.degree < t) :
    f = shamirPoly (f.eval 0) (fun j : Fin (t - 1) ↦ f.coeff (j.1 + 1)) := by
  ext n
  rcases n with _ | m
  · rw [shamirPoly_coeff_zero, ← coeff_zero_eq_eval_zero]
  · by_cases hm : m < t - 1
    · exact (shamirPoly_coeff_succ (f.eval 0) (fun j : Fin (t - 1) ↦ f.coeff (j.1 + 1))
        ⟨m, hm⟩).symm
    · have hm_ge : t ≤ m + 1 := by omega
      have hle_t : (t : WithBot ℕ) ≤ ↑(m + 1) := WithBot.coe_le_coe.mpr hm_ge
      have hdeg_f : f.degree < ↑(m + 1) := lt_of_lt_of_le hf hle_t
      have hdeg_s : (shamirPoly (f.eval 0) (fun j : Fin (t - 1) ↦ f.coeff (j.1 + 1))).degree <
          ↑(m + 1) :=
        lt_of_lt_of_le (shamirPoly_degree_lt ht _ _) hle_t
      rw [coeff_eq_zero_of_degree_lt hdeg_f, coeff_eq_zero_of_degree_lt hdeg_s]

/-- Shamir share generated for party `i : Fin n` from evaluation points `α : Fin n → F`,
secret `s : F`, and random coefficients `r : Fin (t - 1) → F`. -/
def shamirShare {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (s : F) (r : Fin (t - 1) → F) (i : Fin n) : F :=
  (shamirPoly s r).eval (α i)

/-- Definitional unfolding of `shamirShare`. -/
@[simp, grind =]
lemma shamirShare_def {F : Type*} [Semiring F] {n t : ℕ}
    (α : Fin n → F) (s : F) (r : Fin (t - 1) → F) (i : Fin n) :
    shamirShare α s r i = (shamirPoly s r).eval (α i) := by
  rw [shamirShare]

/-- Shamir secret reconstruction from a coalition `S : Finset (Fin n)` of shares via
Lagrange interpolation evaluated at `0`. -/
def shamirReconstruct {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) (shares : Fin n → F) : F :=
  (Lagrange.interpolate S α shares).eval 0

/-- Definitional unfolding of `shamirReconstruct`. -/
@[simp, grind =]
lemma shamirReconstruct_def {F : Type*} [Field F] {n : ℕ}
    (α : Fin n → F) (S : Finset (Fin n)) (shares : Fin n → F) :
    shamirReconstruct α S shares = (Lagrange.interpolate S α shares).eval 0 := by
  rw [shamirReconstruct]

/-- **Exact `t`-Reconstruction Theorem**: for any `1 ≤ t`, injective evaluation points
`α : Fin n → F`, and coalition `S : Finset (Fin n)` of size `t ≤ S.card`, Lagrange interpolation
on `S` recovers the exact secret `s` for every randomness vector `r : Fin (t - 1) → F`. -/
theorem shamirReconstruct_eq {F : Type*} [Field F] {n t : ℕ} (ht : 1 ≤ t)
    {α : Fin n → F} (hα : Function.Injective α)
    {S : Finset (Fin n)} (hS : t ≤ S.card)
    (s : F) (r : Fin (t - 1) → F) :
    shamirReconstruct α S (shamirShare α s r) = s := by
  rw [shamirReconstruct_def]
  have hdeg : (shamirPoly s r).degree < S.card :=
    lt_of_lt_of_le (shamirPoly_degree_lt ht s r) (WithBot.coe_le_coe.mpr hS)
  have hinterp : shamirPoly s r = Lagrange.interpolate S α (shamirShare α s r) :=
    Lagrange.eq_interpolate hα.injOn hdeg
  rw [← hinterp, shamirPoly_eval_zero]

private noncomputable def shamirFiberEquiv {F : Type*} [Field F] [Fintype F]
    {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ Fintype.card F)
    (α : Fin n → F) (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (U : Finset (Fin n)) (hU : U.card < t) (s : F) (y : U → F) :
    {r : Fin (t - 1) → F // (fun i : U ↦ shamirShare α s r i) = y} ≃
      (Fin (t - 1 - U.card) → F) := by
  classical
  let B : Finset F := insert 0 (U.image α)
  have h0_not_mem : (0 : F) ∉ U.image α := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hi⟩
    exact hα_ne i hi
  have hB_card : B.card = U.card + 1 := by
    rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective U hα_inj]
  have hcompl_card : t - 1 - U.card ≤ (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, hB_card]
    omega
  let E : Finset F := (Finset.exists_subset_card_eq hcompl_card).choose
  have hE_sub : E ⊆ Finset.univ \ B := (Finset.exists_subset_card_eq hcompl_card).choose_spec.1
  have hE_card : E.card = t - 1 - U.card := (Finset.exists_subset_card_eq hcompl_card).choose_spec.2
  have hBE_disj : Disjoint B E :=
    Finset.disjoint_of_subset_right hE_sub Finset.disjoint_sdiff
  let nodes : Finset F := B ∪ E
  have hnodes_card : nodes.card = t := by
    rw [Finset.card_union_of_disjoint hBE_disj, hB_card, hE_card]
    omega
  let eE : Fin (t - 1 - U.card) ≃ ↥E :=
    (finCongr hE_card.symm).trans (Finset.equivFin E).symm
  let valsOf : (Fin (t - 1 - U.card) → F) → F → F := fun z x ↦
    if x = 0 then s
    else if hxU : ∃ i : U, α i.1 = x then y hxU.choose
    else if hxE : x ∈ E then z (eE.symm ⟨x, hxE⟩)
    else 0
  let polyOf : (Fin (t - 1 - U.card) → F) → Polynomial F :=
    fun z ↦ Lagrange.interpolate nodes id (valsOf z)
  have hdeg_polyOf : ∀ z, (polyOf z).degree < t := fun z ↦ by
    have hlt := Lagrange.degree_interpolate_lt (valsOf z)
      (Set.injOn_id (nodes : Set F))
    rwa [hnodes_card] at hlt
  have heval_zero : ∀ z, (polyOf z).eval 0 = s := fun z ↦ by
    have h0_mem : (0 : F) ∈ nodes :=
      Finset.mem_union_left E (Finset.mem_insert_self 0 (U.image α))
    have h0 := Lagrange.eval_interpolate_at_node (valsOf z) (Set.injOn_id (nodes : Set F)) h0_mem
    dsimp only [id_eq] at h0
    rw [h0]
    simp [valsOf]
  have heval_U : ∀ z (i : U), (polyOf z).eval (α i.1) = y i := fun z i ↦ by
    have hi_mem : α i.1 ∈ nodes :=
      Finset.mem_union_left E (Finset.mem_insert_of_mem (Finset.mem_image_of_mem α i.2))
    have hi := Lagrange.eval_interpolate_at_node (valsOf z) (Set.injOn_id (nodes : Set F)) hi_mem
    dsimp only [id_eq] at hi
    rw [hi]
    have hne0 : α i.1 ≠ 0 := hα_ne i.1
    have hex : ∃ j : U, α j.1 = α i.1 := ⟨i, rfl⟩
    simp only [valsOf, hne0, ↓reduceIte, hex, ↓reduceDIte]
    exact congrArg y (Subtype.ext (hα_inj hex.choose_spec))
  have heval_E : ∀ z (k : Fin (t - 1 - U.card)), (polyOf z).eval (eE k).1 = z k := fun z k ↦ by
    have hk_mem : (eE k).1 ∈ nodes := Finset.mem_union_right B (eE k).2
    have hk := Lagrange.eval_interpolate_at_node (valsOf z) (Set.injOn_id (nodes : Set F)) hk_mem
    dsimp only [id_eq] at hk
    rw [hk]
    have hnotB : (eE k).1 ∉ B := Finset.disjoint_right.mp hBE_disj (eE k).2
    have hne0 : (eE k).1 ≠ 0 := fun h0 ↦ hnotB (h0 ▸ Finset.mem_insert_self 0 _)
    have hnotU : ¬ ∃ i : U, α i.1 = (eE k).1 := by
      rintro ⟨i, hi⟩
      exact hnotB (Finset.mem_insert_of_mem (hi ▸ Finset.mem_image_of_mem α i.2))
    have hkE : (eE k).1 ∈ E := (eE k).2
    simp only [valsOf, hne0, ↓reduceIte, hnotU, ↓reduceDIte, hkE]
    have hsub_eq : (⟨(eE k).1, hkE⟩ : ↥E) = eE k := Subtype.ext rfl
    rw [hsub_eq, eE.symm_apply_apply]
  refine
    { toFun := fun ⟨r, _⟩ k ↦ (shamirPoly s r).eval (eE k).1
      invFun := fun z ↦ ⟨fun j ↦ (polyOf z).coeff (j.1 + 1), by
        ext i
        rw [shamirShare_def, ← heval_zero z, ← shamirPoly_ext ht (hdeg_polyOf z)]
        exact heval_U z i⟩
      left_inv := fun ⟨r, hr⟩ ↦ by
        ext j
        have hpoly_eq : polyOf (fun k ↦ (shamirPoly s r).eval (eE k).1) = shamirPoly s r := by
          have hdeg_lt : (shamirPoly s r).degree < (nodes.card : WithBot ℕ) := by
            rw [hnodes_card]
            exact shamirPoly_degree_lt ht s r
          refine (Lagrange.eq_interpolate_of_eval_eq (valsOf fun k ↦ (shamirPoly s r).eval (eE k).1)
            (Set.injOn_id (nodes : Set F)) hdeg_lt fun x hx ↦ ?_).symm
          dsimp only [id_eq]
          rcases Finset.mem_union.mp hx with hxB | hxE
          · rcases Finset.mem_insert.mp hxB with rfl | hxU
            · simp [valsOf, shamirPoly_eval_zero]
            · obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hxU
              have hne0 : α i ≠ 0 := hα_ne i
              have hex : ∃ u : U, α u.1 = α i := ⟨⟨i, hiU⟩, rfl⟩
              simp only [valsOf, hne0, ↓reduceIte, hex, ↓reduceDIte]
              have hu_eq : hex.choose = ⟨i, hiU⟩ := Subtype.ext (hα_inj hex.choose_spec)
              rw [hu_eq, ← hr]
              rfl
          · have hnotB : x ∉ B := Finset.disjoint_right.mp hBE_disj hxE
            have hne0 : x ≠ 0 := fun h0 ↦ hnotB (h0 ▸ Finset.mem_insert_self 0 _)
            have hnotU : ¬ ∃ u : U, α u.1 = x := by
              rintro ⟨u, hu⟩
              exact hnotB (Finset.mem_insert_of_mem (hu ▸ Finset.mem_image_of_mem α u.2))
            simp only [valsOf, hne0, ↓reduceIte, hnotU, ↓reduceDIte, hxE]
            have hcoe : (eE (eE.symm ⟨x, hxE⟩)).1 = x :=
              congrArg Subtype.val (eE.apply_symm_apply ⟨x, hxE⟩)
            rw [hcoe]
        dsimp only
        rw [hpoly_eq, shamirPoly_coeff_succ]
      right_inv := fun z ↦ by
        ext k
        dsimp only
        rw [← heval_zero z, ← shamirPoly_ext ht (hdeg_polyOf z)]
        exact heval_E z k }

private lemma ite_eq_ite_symm {α : Type*} {P Q : Prop} [dP : Decidable P] [dQ : Decidable Q]
    (hPQ : P ↔ Q) {a b c : α} (hac : a = c) :
    @ite α P dP a b = @ite α Q dQ c b := by
  cases dP with
  | isFalse hp =>
    cases dQ with
    | isFalse _ => rfl
    | isTrue hq => exact False.elim (hp (hPQ.mpr hq))
  | isTrue hp =>
    cases dQ with
    | isFalse hq => exact False.elim (hq (hPQ.mp hp))
    | isTrue _ => exact hac

private lemma pmf_uniformFintype_map_apply {A B : Type*} [Fintype A] [Nonempty A] (f : A → B)
    (b : B) [DecidablePred fun a ↦ f a = b] :
    ((PMF.uniformFintype A).map f) b =
      ((Finset.univ.filter fun a : A ↦ f a = b).card : ℝ≥0∞) *
        (Fintype.card A : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, tsum_fintype]
  have hsum :
      (∑ a : A, if b = f a then (PMF.uniformFintype A) a else 0) =
      ∑ a : A, (if f a = b then (1 : ℝ≥0∞) else 0) * (Fintype.card A : ℝ≥0∞)⁻¹ := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ite_eq_ite_symm (P := b = f a) (Q := f a = b) eq_comm (PMF.uniformFintype_apply a)]
    split_ifs <;> simp
  rw [hsum, ← Finset.sum_mul, Finset.sum_boole]

/-- **Uniformity of `(t - 1)`-Share Marginals**: for any `1 ≤ t ≤ Fintype.card F`, injective
nonzero evaluation points `α : Fin n → F`, coalition `U : Finset (Fin n)` with `U.card < t`, and
any secret `s : F`, pushing the uniform randomness `PMF.uniformFintype (Fin (t - 1) → F)`
forward along `r ↦ (shamirShare α s r)|_U` yields `PMF.uniformFintype (U → F)` — independent of
`s`. -/
theorem shamirShare_restrict_uniform {F : Type*} [Field F] [Fintype F]
    {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ Fintype.card F)
    (α : Fin n → F) (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (U : Finset (Fin n)) (hU : U.card < t) (s : F) :
    (PMF.uniformFintype (Fin (t - 1) → F)).map (fun r (i : U) ↦ shamirShare α s r i) =
      PMF.uniformFintype (U → F) := by
  classical
  ext y
  rw [pmf_uniformFintype_map_apply, PMF.uniformFintype_apply]
  have hcard_fiber :
      (Finset.univ.filter fun r : Fin (t - 1) → F ↦
        (fun i : U ↦ shamirShare α s r i) = y).card =
        Fintype.card F ^ (t - 1 - U.card) := by
    rw [← Fintype.card_subtype]
    have e := shamirFiberEquiv ht htn α hα_inj hα_ne U hU s y
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  have hcard_dom : Fintype.card (Fin (t - 1) → F) = Fintype.card F ^ (t - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hcard_cod : Fintype.card (U → F) = Fintype.card F ^ U.card := by
    rw [Fintype.card_fun, Fintype.card_coe]
  have hpow_split : Fintype.card F ^ (t - 1) =
      Fintype.card F ^ (t - 1 - U.card) * Fintype.card F ^ U.card := by
    rw [← pow_add]
    congr 1
    omega
  rw [hcard_fiber, hcard_dom, hcard_cod, hpow_split, Nat.cast_mul]
  have hF_ne0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have ha0 : ((Fintype.card F ^ (t - 1 - U.card) : ℕ) : ℝ≥0∞) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ hF_ne0
  have haTop : ((Fintype.card F ^ (t - 1 - U.card) : ℕ) : ℝ≥0∞) ≠ ∞ :=
    ENNReal.natCast_ne_top _
  rw [ENNReal.mul_inv (Or.inl ha0) (Or.inl haTop), ← mul_assoc,
    ENNReal.mul_inv_cancel ha0 haTop, one_mul]

/-- **Perfect `(t - 1)`-Privacy of Shamir Secret Sharing**: for every secret prior `pS : PMF F`
and every unauthorized coalition `U : Finset (Fin n)` with `U.card < t`, observing the restricted
shares `(shamirShare α s r)|_U` has `HasPerfectSecrecy` (equivalently, zero mutual information
with the secret `s`). -/
theorem shamirShare_hasPerfectSecrecy {F : Type*} [Field F] [Fintype F]
    {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ Fintype.card F)
    (α : Fin n → F) (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (U : Finset (Fin n)) (hU : U.card < t) (pS : PMF F) :
    HasPerfectSecrecy pS (PMF.uniformFintype (Fin (t - 1) → F))
      (fun r s (i : U) ↦ shamirShare α s r i) := by
  rw [hasPerfectSecrecy_iff_likelihood_const]
  intro s₁ s₂ _ _
  rw [shamirShare_restrict_uniform ht htn α hα_inj hα_ne U hU s₁,
    shamirShare_restrict_uniform ht htn α hα_inj hα_ne U hU s₂]

/-- **Shamir `(t, n)` Perfect Threshold Secret Sharing Theorem**:
Over any finite field `F` with `1 ≤ t ≤ n < |F|`, there exists a valid evaluation vector
`α : Fin n → F` (and for any injective nonzero `α : Fin n → F`) such that:
1. (**Exact `t`-reconstruction**): every coalition `S : Finset (Fin n)` with `t ≤ S.card`
   recovers `shamirReconstruct α S (shamirShare α s r) = s` for all `s` and `r`.
2. (**Perfect `(t - 1)`-privacy**): every coalition `U : Finset (Fin n)` with `U.card < t`
   induces a uniform share distribution independent of `s` and achieves `HasPerfectSecrecy`
   for every secret prior `pS : PMF F`. -/
theorem shamirSecretSharing_perfectThreshold {F : Type*} [Field F] [Fintype F]
    {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hnF : n < Fintype.card F) :
    ∃ α : Fin n → F, Function.Injective α ∧ (∀ i : Fin n, α i ≠ 0) ∧
      (∀ (S : Finset (Fin n)), t ≤ S.card → ∀ (s : F) (r : Fin (t - 1) → F),
        shamirReconstruct α S (shamirShare α s r) = s) ∧
      (∀ (U : Finset (Fin n)), U.card < t →
        (∀ s : F,
          (PMF.uniformFintype (Fin (t - 1) → F)).map (fun r (i : U) ↦ shamirShare α s r i) =
            PMF.uniformFintype (U → F)) ∧
        (∀ pS : PMF F,
          HasPerfectSecrecy pS (PMF.uniformFintype (Fin (t - 1) → F))
            (fun r s (i : U) ↦ shamirShare α s r i))) := by
  obtain ⟨α, hα_inj, hα_ne⟩ := exists_shamirEvalPoints hnF
  have htF : t ≤ Fintype.card F := le_trans htn hnF.le
  refine ⟨α, hα_inj, hα_ne, fun S hS s r ↦ shamirReconstruct_eq ht hα_inj hS s r,
    fun U hU ↦ ⟨shamirShare_restrict_uniform ht htF α hα_inj hα_ne U hU,
      shamirShare_hasPerfectSecrecy ht htF α hα_inj hα_ne U hU⟩⟩

/-- Concrete non-vacuity and sharpness witness for `(2, 3)`-threshold Shamir secret sharing over
`ZMod 5` with evaluation points `α = ![1, 2, 3]`:
1. Any 2-party coalition `{0, 1}` reconstructs the secret exactly.
2. Any 1-party coalition `{0}` satisfies `HasPerfectSecrecy` for the uniform secret on `ZMod 5`.
3. Any 2-party coalition `{0, 1}` fails `HasPerfectSecrecy` for the uniform secret on `ZMod 5`
   because two shares uniquely determine the secret. -/
theorem exists_shamir_zmod5_two_three_witness :
    let α : Fin 3 → ZMod 5 := ![1, 2, 3]
    (∀ (s : ZMod 5) (r : Fin 1 → ZMod 5),
      @shamirReconstruct (ZMod 5) (@ZMod.instField 5 ⟨by decide⟩) 3 α ({0, 1} : Finset (Fin 3))
        (shamirShare (t := 2) α s r) = s) ∧
    HasPerfectSecrecy (PMF.uniformFintype (ZMod 5))
      (PMF.uniformFintype (Fin 1 → ZMod 5))
      (fun (r : Fin 1 → ZMod 5) (s : ZMod 5) (i : ({0} : Finset (Fin 3))) ↦
        shamirShare (t := 2) α s r i) ∧
    ¬ HasPerfectSecrecy (PMF.uniformFintype (ZMod 5))
        (PMF.uniformFintype (Fin 1 → ZMod 5))
        (fun (r : Fin 1 → ZMod 5) (s : ZMod 5) (i : ({0, 1} : Finset (Fin 3))) ↦
          shamirShare (t := 2) α s r i) := by
  let instF5 : Field (ZMod 5) := @ZMod.instField 5 ⟨by decide⟩
  intro α
  have hα_inj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · rfl
  have hα_ne : ∀ i : Fin 3, α i ≠ 0 := by
    intro i
    fin_cases i
    · exact by decide
    · exact by decide
    · exact by decide
  have hU01_card : 2 ≤ ({0, 1} : Finset (Fin 3)).card := by decide
  have hU0_card : ({0} : Finset (Fin 3)).card < 2 := by decide
  refine ⟨fun s r ↦ @shamirReconstruct_eq (ZMod 5) instF5 3 2 (by decide) α hα_inj
      ({0, 1} : Finset (Fin 3)) hU01_card s r,
    @shamirShare_hasPerfectSecrecy (ZMod 5) instF5 _ 3 2 (by decide) (by simp [ZMod.card])
      α hα_inj hα_ne ({0} : Finset (Fin 3)) hU0_card (PMF.uniformFintype (ZMod 5)), ?_⟩
  intro hsec
  have hlik := (hasPerfectSecrecy_iff_likelihood_const (PMF.uniformFintype (ZMod 5))
    (PMF.uniformFintype (Fin 1 → ZMod 5))
    (fun (r : Fin 1 → ZMod 5) (s : ZMod 5) (i : ({0, 1} : Finset (Fin 3))) ↦
      shamirShare (t := 2) α s r i)).1 hsec 0 1
    (by simp [PMF.uniformFintype_apply]) (by simp [PMF.uniformFintype_apply])
  have heval := congrArg
    (fun q : PMF (({0, 1} : Finset (Fin 3)) → ZMod 5) ↦ q (fun _ ↦ 0)) hlik
  have h0_pos : ((PMF.uniformFintype (Fin 1 → ZMod 5)).map
      (fun (r : Fin 1 → ZMod 5) (i : ({0, 1} : Finset (Fin 3))) ↦
        shamirShare (t := 2) α 0 r i)) (fun _ ↦ 0) ≠ 0 := by
    rw [← PMF.mem_support_iff, PMF.support_map]
    refine ⟨fun _ ↦ 0, ?_, ?_⟩
    · simp
    · ext ⟨i, hi⟩
      fin_cases hi <;> simp [shamirShare_def, shamirPoly_def, α]
  have h1_zero : ((PMF.uniformFintype (Fin 1 → ZMod 5)).map
      (fun (r : Fin 1 → ZMod 5) (i : ({0, 1} : Finset (Fin 3))) ↦
        shamirShare (t := 2) α 1 r i)) (fun _ ↦ 0) = 0 := by
    by_contra hne
    have hne' : ((PMF.uniformFintype (Fin 1 → ZMod 5)).map
        (fun (r : Fin 1 → ZMod 5) (i : ({0, 1} : Finset (Fin 3))) ↦
          shamirShare (t := 2) α 1 r i)) (fun _ ↦ 0) ≠ 0 := hne
    rw [← PMF.mem_support_iff, PMF.support_map] at hne'
    obtain ⟨r, -, hEq⟩ := hne'
    have ha : (1 : ZMod 5) + r 0 * 1 = 0 := by
      simpa [shamirShare_def, shamirPoly_def, α] using
        congrArg (fun f : ({0, 1} : Finset (Fin 3)) → ZMod 5 ↦ f ⟨0, by decide⟩) hEq
    have hb : (1 : ZMod 5) + r 0 * 2 = 0 := by
      simpa [shamirShare_def, shamirPoly_def, α] using
        congrArg (fun f : ({0, 1} : Finset (Fin 3)) → ZMod 5 ↦ f ⟨1, by decide⟩) hEq
    have h10 : (1 : ZMod 5) = 0 := by linear_combination 2 * ha - hb
    exact absurd h10 (by decide)
  exact h0_pos (heval.trans h1_zero)

end ShamirSecretSharing

/-! ### Section 3: Impagliazzo–Levin–Luby Leftover Hash Lemma -/

section LeftoverHash

/-- A family of hash functions `H : S → U → V` is `2`-universal if for all distinct inputs
`x ≠ y`, the collision count `|{s ∈ S : H s x = H s y}|` is at most `|S| / |V|`
(equivalently `|{s ∈ S : H s x = H s y}| * |V| ≤ |S|`). -/
@[expose]
def IsTwoUniversalHash {S U V : Type*} [Fintype S] [Fintype V] (H : S → U → V) : Prop :=
  IsUniversalHashFamily H

/-- Definitional unfolding of `IsTwoUniversalHash`. -/
lemma isTwoUniversalHash_def {S U V : Type*} [Fintype S] [Fintype V] (H : S → U → V) :
    IsTwoUniversalHash H = IsUniversalHashFamily H := rfl

/-- Characterization of `2`-universality via collision count `|{s : H s x = H s y}| * |V| ≤ |S|`.
-/
@[simp]
theorem isTwoUniversalHash_iff {S U V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    {H : S → U → V} :
    IsTwoUniversalHash H ↔
      ∀ x y : U, x ≠ y →
        (Finset.univ.filter fun s : S ↦ H s x = H s y).card * Fintype.card V ≤ Fintype.card S :=
  isUniversalHashFamily_iff

/-- Rational collision-probability characterization of `2`-universality:
`Pr_s[H s x = H s y] ≤ 1 / |V|` for all distinct `x ≠ y`. -/
theorem isTwoUniversalHash_iff_div_le {S U V : Type*} [Fintype S] [Nonempty S]
    [Fintype V] [DecidableEq V] {H : S → U → V} :
    IsTwoUniversalHash H ↔
      ∀ x y : U, x ≠ y →
        ((Finset.univ.filter fun s : S ↦ H s x = H s y).card : ℝ) / Fintype.card S ≤
          1 / Fintype.card V :=
  isUniversalHashFamily_iff_div_le

/-- A family of hash functions `H : S → U → V` is strongly `2`-universal (pairwise independent)
if for all distinct inputs `x ≠ y` and all outputs `a, b : V`,
`|{s ∈ S : H s x = a ∧ H s y = b}| * |V| ^ 2 = |S|`. -/
@[expose]
def IsStronglyTwoUniversalHash {S U V : Type*} [Fintype S] [Fintype V] (H : S → U → V) : Prop :=
  let _ := Classical.decEq V
  ∀ x y : U, x ≠ y → ∀ a b : V,
    (Finset.univ.filter fun s : S ↦ H s x = a ∧ H s y = b).card * Fintype.card V ^ 2 =
      Fintype.card S

/-- Definitional unfolding of `IsStronglyTwoUniversalHash`. -/
lemma isStronglyTwoUniversalHash_def {S U V : Type*} [Fintype S] [Fintype V] (H : S → U → V) :
    IsStronglyTwoUniversalHash H =
      (let _ := Classical.decEq V
      ∀ x y : U, x ≠ y → ∀ a b : V,
        (Finset.univ.filter fun s : S ↦ H s x = a ∧ H s y = b).card * Fintype.card V ^ 2 =
          Fintype.card S) := rfl

/-- Characterization of strong `2`-universality with an explicit `[DecidableEq V]` instance. -/
@[simp]
theorem isStronglyTwoUniversalHash_iff {S U V : Type*} [Fintype S] [Fintype V] [DecidableEq V]
    {H : S → U → V} :
    IsStronglyTwoUniversalHash H ↔
      ∀ x y : U, x ≠ y → ∀ a b : V,
        (Finset.univ.filter fun s : S ↦ H s x = a ∧ H s y = b).card * Fintype.card V ^ 2 =
          Fintype.card S := by
  dsimp only [IsStronglyTwoUniversalHash]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun _ ↦
    forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  rw [Finset.filter_congr_decidable]

/-- Every strongly `2`-universal hash family is `2`-universal. -/
theorem IsStronglyTwoUniversalHash.isTwoUniversalHash {S U V : Type*} [Fintype S] [Fintype V]
    {H : S → U → V} (hH : IsStronglyTwoUniversalHash H) : IsTwoUniversalHash H := by
  classical
  rw [isTwoUniversalHash_iff]
  rw [isStronglyTwoUniversalHash_iff] at hH
  intro x y hxy
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV0 | hVpos
  · simp [hV0]
  · have hpart :
        (Finset.univ.filter fun s : S ↦ H s x = H s y) =
          Finset.univ.biUnion fun a : V ↦ Finset.univ.filter fun s : S ↦ H s x = a ∧ H s y = a := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h ↦ ⟨H s x, rfl, h.symm⟩, fun ⟨a, ha1, ha2⟩ ↦ ha1.trans ha2.symm⟩
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset V)
          (fun a : V ↦ Finset.univ.filter fun s : S ↦ H s x = a ∧ H s y = a) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hsa hsb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsa hsb
      exact hab (hsa.1.symm.trans hsb.1)
    have hcard_eq :
        (Finset.univ.filter fun s : S ↦ H s x = H s y).card * Fintype.card V =
          Fintype.card S := by
      rw [hpart, Finset.card_biUnion hdisj, Finset.sum_mul]
      have hterm :
          ∑ a : V, (Finset.univ.filter fun s : S ↦ H s x = a ∧ H s y = a).card * Fintype.card V =
            ∑ _a : V, Fintype.card S / Fintype.card V := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have ha := hH x y hxy a a
        have hsq : Fintype.card V ^ 2 = Fintype.card V * Fintype.card V := sq (Fintype.card V)
        rw [hsq, ← mul_assoc] at ha
        exact Nat.eq_div_of_mul_eq_left hVpos.ne' ha
      rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      have hdvd : Fintype.card V ∣ Fintype.card S := by
        obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hVpos
        have ha₀ := hH x y hxy a₀ a₀
        refine ⟨(Finset.univ.filter fun s : S ↦ H s x = a₀ ∧ H s y = a₀).card * Fintype.card V, ?_⟩
        rw [← ha₀, sq]
        ring
      exact Nat.mul_div_cancel' hdvd
    exact le_of_eq hcard_eq

/-- The pairwise-independent affine hash family `H (a, b) x := a * x + b` over any finite field
`F` is strongly `2`-universal (and hence `2`-universal). -/
theorem isStronglyTwoUniversalHash_affineField {F : Type*} [Field F] [Fintype F] :
    IsStronglyTwoUniversalHash (fun (ab : F × F) (x : F) ↦ ab.1 * x + ab.2) := by
  classical
  rw [isStronglyTwoUniversalHash_iff]
  intro x y hxy a b
  let e : {ab : F × F // ab.1 * x + ab.2 = a ∧ ab.1 * y + ab.2 = b} ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦
        ⟨((a - b) * (x - y)⁻¹, a - (a - b) * (x - y)⁻¹ * x), by
          have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
          refine ⟨by ring, ?_⟩
          have hcalc : (a - b) * (x - y)⁻¹ * y + (a - (a - b) * (x - y)⁻¹ * x) =
              a - (a - b) * ((x - y) * (x - y)⁻¹) := by ring
          rw [hcalc, mul_inv_cancel₀ hxy0, mul_one, sub_sub_cancel]⟩
      left_inv := fun ⟨⟨a₀, b₀⟩, ha₀, hb₀⟩ ↦ by
        have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
        have hdiff : a₀ * (x - y) = a - b := by
          rw [← ha₀, ← hb₀]
          ring
        have ha_eq : (a - b) * (x - y)⁻¹ = a₀ := by
          rw [← hdiff, mul_assoc, mul_inv_cancel₀ hxy0, mul_one]
        ext
        · exact ha_eq
        · dsimp only
          rw [ha_eq, ← ha₀, add_sub_cancel_left]
      right_inv := fun _ ↦ rfl }
  have hfilter :
      (Finset.univ.filter fun ab : F × F ↦ ab.1 * x + ab.2 = a ∧ ab.1 * y + ab.2 = b).card = 1 := by
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_unit]
  rw [hfilter, one_mul, Fintype.card_prod, sq]

/-- Total `L¹` distance (`InformationTheory.pmfL1Dist`) equals twice the total variation
(`Computability.statisticalDistance`). -/
theorem pmfL1Dist_eq_two_mul_statisticalDistance {α : Type*} [Fintype α] (P Q : PMF α) :
    pmfL1Dist P Q = 2 * Computability.statisticalDistance P Q := by
  rw [pmfL1Dist_def, Computability.statisticalDistance_def]
  ring

/-- **Rényi `H₂` Collision-Probability Identity**: for any finite type `U` and `p : PMF U`,
`pmfCollisionProb p = exp (-(pmfRenyiEntropy 2 p).toReal)`. -/
theorem pmfCollisionProb_eq_exp_neg_renyiTwo {U : Type*} [Fintype U] (p : PMF U) :
    pmfCollisionProb p = Real.exp (-(pmfRenyiEntropy 2 p).toReal) := by
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h1 : (2 : ℝ≥0∞) ≠ 1 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hrenyi := pmfRenyiEntropy_fintype h0 h1 htop p
  have h2real : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  have hsum_sq : ∑ x : U, (p x).toReal ^ ((2 : ℝ≥0∞).toReal) = pmfCollisionProb p := by
    rw [pmfCollisionProb_def, h2real]
    refine Finset.sum_congr rfl fun x _ ↦ Real.rpow_two (p x).toReal
  have hsum_pos : 0 < pmfCollisionProb p := by
    obtain ⟨u₀, hu₀⟩ := p.support_nonempty
    have hu₀_pos : 0 < (p u₀).toReal :=
      ENNReal.toReal_pos ((p.mem_support_iff u₀).1 hu₀) (p.apply_ne_top u₀)
    rw [pmfCollisionProb_def]
    exact lt_of_lt_of_le (sq_pos_of_pos hu₀_pos)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg (p x).toReal) (Finset.mem_univ u₀))
  have hsum_le_one : pmfCollisionProb p ≤ 1 := pmfCollisionProb_le_one p
  have hlog_nonpos : Real.log (pmfCollisionProb p) ≤ 0 :=
    Real.log_nonpos hsum_pos.le hsum_le_one
  have hinv : (1 - (2 : ℝ≥0∞).toReal)⁻¹ = (-1 : ℝ) := by norm_num
  have hval_nonneg : 0 ≤ (1 - (2 : ℝ≥0∞).toReal)⁻¹ * Real.log (pmfCollisionProb p) := by
    rw [hinv]
    linarith
  rw [hrenyi, hsum_sq, ENNReal.toReal_ofReal hval_nonneg, hinv]
  have hneg : -((-1 : ℝ) * Real.log (pmfCollisionProb p)) = Real.log (pmfCollisionProb p) := by
    ring
  rw [hneg, Real.exp_log hsum_pos]

/-- **Monotonicity Between Min-Entropy and Rényi `H₂` Entropy**:
`(pmfMinEntropy p).toReal ≤ (pmfRenyiEntropy 2 p).toReal`. -/
theorem pmfMinEntropy_le_pmfRenyiTwo {U : Type*} (p : PMF U) :
    (pmfMinEntropy p).toReal ≤ (pmfRenyiEntropy 2 p).toReal := by
  have hle : pmfMinEntropy p ≤ pmfRenyiEntropy 2 p := by
    simpa [pmfRenyiEntropy_top] using pmfRenyiEntropy_anti p (show (2 : ℝ≥0∞) ≤ ∞ from le_top)
  exact ENNReal.toReal_mono (pmfRenyiEntropy_ne_top_of_one_lt (by norm_num) p) hle

/-- **Collision Probability Bound via Min-Entropy**:
`pmfCollisionProb p ≤ Real.exp (-(pmfMinEntropy p).toReal)` and
`pmfCollisionProb p ≤ (2 : ℝ) ^ (-pmfMinEntropyBits p)`. -/
theorem pmfCollisionProb_le_exp_neg_minEntropy {U : Type*} [Fintype U] [Nonempty U] (p : PMF U) :
    pmfCollisionProb p ≤ Real.exp (-(pmfMinEntropy p).toReal) ∧
      pmfCollisionProb p ≤ (2 : ℝ) ^ (-pmfMinEntropyBits p) := by
  refine ⟨?_, pmfCollisionProb_le_two_rpow_neg_minEntropy p⟩
  rw [pmfCollisionProb_eq_exp_neg_renyiTwo]
  exact Real.exp_le_exp.mpr (neg_le_neg (pmfMinEntropy_le_pmfRenyiTwo p))

/-- **Impagliazzo–Levin–Luby Leftover Hash Lemma (`L¹` / Collision Form)**:
For any `2`-universal hash family `H : S → U → V` and any source distribution `p : PMF U`,
`‖(H_S(X), S) - (U_V × U_S)‖₁ ≤ √((|V| - 1) * pmfCollisionProb p)`. -/
theorem leftoverHashLemma_l1_collision_le {U S V : Type*}
    [Fintype U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsTwoUniversalHash H) (p : PMF U) :
    pmfL1Dist (extractorJointPMF (hashExtractor H) p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤
      Real.sqrt (((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) := by
  let J := extractorJointPMF (hashExtractor H) p
  let UVS := (PMF.uniformFintype V).prod (PMF.uniformFintype S)
  have hUVS_eq : UVS = PMF.uniformFintype (V × S) := by
    ext ⟨v, s⟩
    rw [PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
      PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) (Or.inl (ENNReal.natCast_ne_top _))]
  have hcs :
      (∑ z : V × S, |(J z).toReal - (UVS z).toReal| * (1 : ℝ)) ^ 2 ≤
        (∑ z : V × S, |(J z).toReal - (UVS z).toReal| ^ 2) * ∑ _z : V × S, (1 : ℝ) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z : V × S ↦ |(J z).toReal - (UVS z).toReal|) (fun _ : V × S ↦ (1 : ℝ))
  have hL1_sq :
      (pmfL1Dist J UVS) ^ 2 ≤
        ((Fintype.card V : ℝ) * Fintype.card S) *
          (pmfCollisionProb J - ((Fintype.card V : ℝ) * Fintype.card S)⁻¹) := by
    have hlhs :
        (∑ z : V × S, |(J z).toReal - (UVS z).toReal| * (1 : ℝ)) ^ 2 = (pmfL1Dist J UVS) ^ 2 := by
      simp [pmfL1Dist_def]
    have hrhs1 :
        ∑ z : V × S, |(J z).toReal - (UVS z).toReal| ^ 2 =
          pmfCollisionProb J - ((Fintype.card V : ℝ) * Fintype.card S)⁻¹ := by
      rw [hUVS_eq]
      have hsub := sum_sq_sub_inv_card_eq_pmfCollisionProb_sub J
      simp only [sq_abs]
      simpa [Fintype.card_prod, Nat.cast_mul] using hsub
    have hrhs2 : ∑ _z : V × S, (1 : ℝ) ^ 2 = (Fintype.card V : ℝ) * Fintype.card S := by
      simp [Fintype.card_prod, Nat.cast_mul]
    rw [hlhs, hrhs1, hrhs2] at hcs
    linarith
  have hcoll := pmfCollisionProb_extractorJointPMF_hashExtractor_le hH p
  have hVS_pos : (0 : ℝ) < (Fintype.card V : ℝ) * Fintype.card S := by positivity
  have hVS_ne : (Fintype.card V : ℝ) * Fintype.card S ≠ 0 := hVS_pos.ne'
  have hprod_le :
      ((Fintype.card V : ℝ) * Fintype.card S) *
        (pmfCollisionProb J - ((Fintype.card V : ℝ) * Fintype.card S)⁻¹) ≤
      ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p := by
    have h1 :
        ((Fintype.card V : ℝ) * Fintype.card S) *
          (pmfCollisionProb J - ((Fintype.card V : ℝ) * Fintype.card S)⁻¹) ≤
        ((Fintype.card V : ℝ) * Fintype.card S) *
          ((1 + ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) /
            ((Fintype.card S : ℝ) * Fintype.card V) -
            ((Fintype.card V : ℝ) * Fintype.card S)⁻¹) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hcoll _) hVS_pos.le
    have h2 :
        ((Fintype.card V : ℝ) * Fintype.card S) *
          ((1 + ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) /
            ((Fintype.card S : ℝ) * Fintype.card V) -
            ((Fintype.card V : ℝ) * Fintype.card S)⁻¹) =
        ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p := by
      field_simp [hVS_ne]
      ring
    exact h1.trans_eq h2
  have hsq_final :
      (pmfL1Dist J UVS) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p :=
    hL1_sq.trans hprod_le
  have hsqrt := Real.sqrt_le_sqrt hsq_final
  rwa [Real.sqrt_sq (pmfL1Dist_nonneg J UVS)] at hsqrt

/-- **Leftover Hash Lemma (`L¹` / Rényi `H₂` Entropy Form)**:
`‖(H_S(X), S) - (U_V × U_S)‖₁ ≤ √(|V| * exp(-H₂(X)))`. -/
theorem leftoverHashLemma_l1_renyiTwo_le {U S V : Type*}
    [Finite U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsTwoUniversalHash H) (p : PMF U) :
    pmfL1Dist (extractorJointPMF (hashExtractor H) p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤
      Real.sqrt ((Fintype.card V : ℝ) * Real.exp (-(pmfRenyiEntropy 2 p).toReal)) := by
  have : Fintype U := Fintype.ofFinite U
  refine (leftoverHashLemma_l1_collision_le hH p).trans (Real.sqrt_le_sqrt ?_)
  rw [pmfCollisionProb_eq_exp_neg_renyiTwo p]
  have hexp : 0 ≤ Real.exp (-(pmfRenyiEntropy 2 p).toReal) := (Real.exp_pos _).le
  nlinarith

/-- **Leftover Hash Lemma (Total Variation / Rényi `H₂` Form)**:
`statisticalDistance (H_S(X), S) (U_V × U_S) ≤ (1 / 2) * √((|V| - 1) * exp(-H₂(X)))`. -/
theorem leftoverHashLemma_tv_renyiTwo_le {U S V : Type*}
    [Finite U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsTwoUniversalHash H) (p : PMF U) :
    Computability.statisticalDistance (extractorJointPMF (hashExtractor H) p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤
      (1 / 2 : ℝ) * Real.sqrt (((Fintype.card V : ℝ) - 1) *
        Real.exp (-(pmfRenyiEntropy 2 p).toReal)) := by
  have : Fintype U := Fintype.ofFinite U
  have hl1 := leftoverHashLemma_l1_collision_le hH p
  rw [pmfL1Dist_eq_two_mul_statisticalDistance, pmfCollisionProb_eq_exp_neg_renyiTwo p] at hl1
  linarith

/-- **Leftover Hash Lemma (`L¹` / Min-Entropy Form)**:
`‖(H_S(X), S) - (U_V × U_S)‖₁ ≤ √(|V| * 2 ^ (-H_∞(X)))`. -/
theorem leftoverHashLemma_l1_minEntropy_le {U S V : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsTwoUniversalHash H) (p : PMF U) :
    pmfL1Dist (extractorJointPMF (hashExtractor H) p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤
      Real.sqrt ((Fintype.card V : ℝ) * (2 : ℝ) ^ (-pmfMinEntropyBits p)) := by
  have htv := hH.statisticalDistance_hashExtractor_le p
  rw [pmfL1Dist_eq_two_mul_statisticalDistance]
  linarith

/-- Joint distribution `(H_S(X), S, E)` induced by a source-side-information pair `(X, E) ~ q`
and independent uniform seed `S ~ U_S`. -/
@[expose]
def sideInfoHashJointPMF {U S V E : Type*} [Fintype S] [Nonempty S]
    (H : S → U → V) (q : PMF (U × E)) : PMF (V × (S × E)) :=
  (q.prod (PMF.uniformFintype S)).map fun xse ↦ (H xse.2 xse.1.1, (xse.2, xse.1.2))

/-- Definitional unfolding of `sideInfoHashJointPMF`. -/
lemma sideInfoHashJointPMF_def {U S V E : Type*} [Fintype S] [Nonempty S]
    (H : S → U → V) (q : PMF (U × E)) :
    sideInfoHashJointPMF H q =
      (q.prod (PMF.uniformFintype S)).map fun xse ↦ (H xse.2 xse.1.1, (xse.2, xse.1.2)) := rfl

/-- Marginal distribution of side information `E` from `q : PMF (U × E)`. -/
@[expose]
def sideInfoMarginalPMF {U E : Type*} (q : PMF (U × E)) : PMF E :=
  q.map Prod.snd

/-- Definitional unfolding of `sideInfoMarginalPMF`. -/
lemma sideInfoMarginalPMF_def {U E : Type*} (q : PMF (U × E)) :
    sideInfoMarginalPMF q = q.map Prod.snd := rfl

/-- Pointwise mass of `sideInfoMarginalPMF q` on a finite type `U`. -/
@[simp]
theorem sideInfoMarginalPMF_apply {U E : Type*} [Fintype U] (q : PMF (U × E)) (e : E) :
    sideInfoMarginalPMF q e = ∑ u : U, q (u, e) := by
  rw [sideInfoMarginalPMF_def, PMF.map_snd_apply, tsum_fintype]

/-- Conditional distribution `X | E = e` when `Pr[E = e] ≠ 0` (and arbitrary `PMF.pure u₀` on
null events). -/
@[expose]
def condSourceGivenSideInfo {U E : Type*} [Fintype U] [Nonempty U]
    (q : PMF (U × E)) (e : E) : PMF U :=
  let _ := Classical.decEq E
  if he : (sideInfoMarginalPMF q e) = 0 then
    PMF.pure (Classical.arbitrary U)
  else
    PMF.ofFintype (fun u : U ↦ q (u, e) / sideInfoMarginalPMF q e) (by
      have hsum : (∑ u : U, q (u, e)) = sideInfoMarginalPMF q e :=
        (sideInfoMarginalPMF_apply q e).symm
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, hsum]
      exact ENNReal.mul_inv_cancel he (PMF.apply_ne_top (sideInfoMarginalPMF q) e))

/-- Definitional unfolding of `condSourceGivenSideInfo`. -/
lemma condSourceGivenSideInfo_def {U E : Type*} [Fintype U] [Nonempty U]
    (q : PMF (U × E)) (e : E) :
    condSourceGivenSideInfo q e =
      let _ := Classical.decEq E
      if he : (sideInfoMarginalPMF q e) = 0 then
        PMF.pure (Classical.arbitrary U)
      else
        PMF.ofFintype (fun u : U ↦ q (u, e) / sideInfoMarginalPMF q e) (by
          have hsum : (∑ u : U, q (u, e)) = sideInfoMarginalPMF q e :=
            (sideInfoMarginalPMF_apply q e).symm
          simp only [div_eq_mul_inv]
          rw [← Finset.sum_mul, hsum]
          exact ENNReal.mul_inv_cancel he (PMF.apply_ne_top (sideInfoMarginalPMF q) e)) := rfl

/-- Pointwise mass of `condSourceGivenSideInfo` on positive-probability side-information events. -/
theorem condSourceGivenSideInfo_apply_of_ne_zero {U E : Type*} [Fintype U] [Nonempty U]
    {q : PMF (U × E)} {e : E} (he : sideInfoMarginalPMF q e ≠ 0) (u : U) :
    condSourceGivenSideInfo q e u = q (u, e) / sideInfoMarginalPMF q e := by
  rw [condSourceGivenSideInfo_def]
  dsimp only
  rw [dite_eq_right_of_eq_false (eq_false he), PMF.ofFintype_apply]

/-- On zero-probability side-information events, `condSourceGivenSideInfo` defaults to a pure
point mass. -/
theorem condSourceGivenSideInfo_apply_of_eq_zero {U E : Type*} [Fintype U] [Nonempty U]
    {q : PMF (U × E)} {e : E} (he : sideInfoMarginalPMF q e = 0) :
    condSourceGivenSideInfo q e = PMF.pure (Classical.arbitrary U) := by
  rw [condSourceGivenSideInfo_def]
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true he)]

/-- Average conditional collision probability `∑_e Pr[E = e] * pmfCollisionProb(X | E = e)`. -/
@[expose]
def avgCondCollisionProb {U E : Type*} [Fintype U] [Nonempty U] [Fintype E]
    (q : PMF (U × E)) : ℝ :=
  ∑ e : E, (sideInfoMarginalPMF q e).toReal * pmfCollisionProb (condSourceGivenSideInfo q e)

/-- Definitional unfolding of `avgCondCollisionProb`. -/
lemma avgCondCollisionProb_def {U E : Type*} [Fintype U] [Nonempty U] [Fintype E]
    (q : PMF (U × E)) :
    avgCondCollisionProb q =
      ∑ e : E, (sideInfoMarginalPMF q e).toReal * pmfCollisionProb (condSourceGivenSideInfo q e) :=
  rfl

private lemma sideInfoHashJointPMF_apply_eq {U S V E : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Finite E]
    (H : S → U → V) (q : PMF (U × E)) (v : V) (s : S) (e : E) :
    sideInfoHashJointPMF H q (v, (s, e)) =
      sideInfoMarginalPMF q e *
        extractorJointPMF (hashExtractor H) (condSourceGivenSideInfo q e) (v, s) := by
  have : Fintype E := Fintype.ofFinite E
  rw [sideInfoHashJointPMF_def, PMF.map_apply, extractorJointPMF_apply, PMF.map_apply]
  have htsum_eq :
      (∑' b : (U × E) × S,
        @ite ℝ≥0∞ ((v, (s, e)) = (H b.2 b.1.1, (b.2, b.1.2))) (Classical.propDecidable _)
          ((q.prod (PMF.uniformFintype S)) b) 0) =
      sideInfoMarginalPMF q e *
        ((∑' x : U,
          @ite ℝ≥0∞ (v = hashExtractor H x s) (Classical.propDecidable _)
            (condSourceGivenSideInfo q e x) 0) *
          (Fintype.card S : ℝ≥0∞)⁻¹) := by
    let decV : DecidableEq V := Classical.decEq V
    let decS : DecidableEq S := Classical.decEq S
    let decE : DecidableEq E := Classical.decEq E
    rw [tsum_fintype, tsum_fintype]
    have hL :
        (∑ b : (U × E) × S,
          @ite ℝ≥0∞ ((v, (s, e)) = (H b.2 b.1.1, (b.2, b.1.2))) (Classical.propDecidable _)
            ((q.prod (PMF.uniformFintype S)) b) 0) =
        ∑ u : U,
          if v = H s u then q (u, e) * (Fintype.card S : ℝ≥0∞)⁻¹ else 0 := by
      rw [Fintype.sum_prod_type]
      have h1 :
          (∑ x : U × E, ∑ y : S,
            @ite ℝ≥0∞ ((v, (s, e)) = (H (x, y).2 (x, y).1.1, ((x, y).2, (x, y).1.2)))
              (Classical.propDecidable _) ((q.prod (PMF.uniformFintype S)) (x, y)) 0) =
          ∑ u : U, ∑ e' : E, ∑ s' : S,
            if (v, (s, e)) = (H s' u, (s', e')) then
              (q.prod (PMF.uniformFintype S)) ((u, e'), s') else 0 := by
        have hstep1 :
            (∑ x : U × E, ∑ y : S,
              @ite ℝ≥0∞ ((v, (s, e)) = (H y x.1, (y, x.2)))
                (Classical.propDecidable _) ((q.prod (PMF.uniformFintype S)) (x, y)) 0) =
            ∑ u : U, ∑ e' : E, ∑ s' : S,
              @ite ℝ≥0∞ ((v, (s, e)) = (H s' u, (s', e')))
                (Classical.propDecidable _) ((q.prod (PMF.uniformFintype S)) ((u, e'), s')) 0 :=
          Fintype.sum_prod_type _
        refine hstep1.trans ?_
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e' _ ↦
          Finset.sum_congr rfl fun s' _ ↦ ?_
        exact @ite_eq_ite_symm ℝ≥0∞ ((v, (s, e)) = (H s' u, (s', e')))
          ((v, (s, e)) = (H s' u, (s', e'))) (Classical.propDecidable _)
          (instDecidableEqProd _ _) Iff.rfl _ _ _ rfl
      refine Eq.trans h1 ?_
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single e
        (fun e' _ hee' ↦ Finset.sum_eq_zero fun s' _ ↦ ite_eq_right_iff.mpr fun hEq ↦
          False.elim (hee' (congrArg (fun x : V × (S × E) ↦ x.2.2) hEq).symm))
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ e)))]
      rw [Finset.sum_eq_single s
        (fun s' _ hss' ↦ ite_eq_right_iff.mpr fun hEq ↦
          False.elim (hss' (congrArg (fun x : V × (S × E) ↦ x.2.1) hEq).symm))
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ s)))]
      by_cases hv : v = H s u
      · simp [hv, PMF.prod_apply, PMF.uniformFintype_apply]
      · have hEq : (v, (s, e)) ≠ (H s u, (s, e)) := fun h ↦ hv (congrArg Prod.fst h)
        simp [hv, hEq]
    have hR :
        (∑ x : U,
          @ite ℝ≥0∞ (v = hashExtractor H x s) (Classical.propDecidable _)
            (condSourceGivenSideInfo q e x) 0) =
        ∑ u : U, if v = H s u then condSourceGivenSideInfo q e u else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact ite_eq_ite_symm (by rw [hashExtractor_apply]) rfl
    refine Eq.trans (by rw [hL]) ?_
    rw [hR]
    by_cases he0 : sideInfoMarginalPMF q e = 0
    · have hq0 : ∀ u : U, q (u, e) = 0 := by
        intro u
        have hle : q (u, e) ≤ sideInfoMarginalPMF q e := by
          rw [sideInfoMarginalPMF_def, PMF.map_snd_apply, tsum_fintype]
          exact Finset.single_le_sum (f := fun b : U ↦ q (b, e)) (fun _ _ ↦ zero_le)
            (Finset.mem_univ u)
        rw [he0] at hle
        exact le_antisymm hle zero_le
      simp [he0, hq0]
    · have hcond_apply : ∀ u : U,
          condSourceGivenSideInfo q e u = q (u, e) / sideInfoMarginalPMF q e := by
        intro u
        dsimp only [condSourceGivenSideInfo]
        split_ifs
        exact PMF.ofFintype_apply _ u
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hcond_apply u]
      by_cases hv : v = H s u
      · have heTop : sideInfoMarginalPMF q e ≠ ∞ := PMF.apply_ne_top _ _
        simp only [hv, ↓reduceIte]
        calc
          q (u, e) * (Fintype.card S : ℝ≥0∞)⁻¹
              = (sideInfoMarginalPMF q e * (q (u, e) / sideInfoMarginalPMF q e)) *
                  (Fintype.card S : ℝ≥0∞)⁻¹ := by
                rw [ENNReal.mul_div_cancel' (fun h ↦ False.elim (he0 h))
                  (fun h ↦ False.elim (heTop h))]
          _ = sideInfoMarginalPMF q e *
                ((q (u, e) / sideInfoMarginalPMF q e) * (Fintype.card S : ℝ≥0∞)⁻¹) := by
                ring
      · simp [hv]
  exact htsum_eq

/-- **Side-Information / Average-Case Leftover Hash Lemma**:
Given a source `X` and eavesdropper side information `E` with joint distribution `q : PMF (U × E)`,
and a `2`-universal hash family `H : S → U → V`, the joint distribution `(H_S(X), S, E)` is close
in `L¹` distance to `(U_V × U_S × E)`:
`‖(H_S(X), S, E) - (U_V × U_S × E)‖₁ ≤ √((|V| - 1) * avgCondCollisionProb q)`. -/
theorem leftoverHashLemma_sideInfo_l1_le {U S V E : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V] [Fintype E]
    {H : S → U → V} (hH : IsTwoUniversalHash H) (q : PMF (U × E)) :
    pmfL1Dist (sideInfoHashJointPMF H q)
        ((PMF.uniformFintype V).prod ((PMF.uniformFintype S).prod (sideInfoMarginalPMF q))) ≤
      Real.sqrt (((Fintype.card V : ℝ) - 1) * avgCondCollisionProb q) := by
  let UVS := (PMF.uniformFintype V).prod (PMF.uniformFintype S)
  let UVSE := (PMF.uniformFintype V).prod ((PMF.uniformFintype S).prod (sideInfoMarginalPMF q))
  have hL1_decomp :
      pmfL1Dist (sideInfoHashJointPMF H q) UVSE =
        ∑ e : E, (sideInfoMarginalPMF q e).toReal *
          pmfL1Dist (extractorJointPMF (hashExtractor H) (condSourceGivenSideInfo q e)) UVS := by
    rw [pmfL1Dist_def, Fintype.sum_prod_type]
    have hcomm :
        (∑ x : V, ∑ y : S × E,
          |(sideInfoHashJointPMF H q (x, y)).toReal - (UVSE (x, y)).toReal|) =
        ∑ e : E, ∑ v : V, ∑ s : S,
          |(sideInfoHashJointPMF H q (v, (s, e))).toReal - (UVSE (v, (s, e))).toReal| := by
      have h1 :
          (∑ x : V, ∑ y : S × E,
            |(sideInfoHashJointPMF H q (x, y)).toReal - (UVSE (x, y)).toReal|) =
          ∑ x : V, ∑ s : S, ∑ e : E,
            |(sideInfoHashJointPMF H q (x, (s, e))).toReal - (UVSE (x, (s, e))).toReal| := by
        refine Finset.sum_congr rfl fun v _ ↦ Fintype.sum_prod_type _
      rw [h1]
      calc
        (∑ v : V, ∑ s : S, ∑ e : E,
          |(sideInfoHashJointPMF H q (v, (s, e))).toReal - (UVSE (v, (s, e))).toReal|)
            = ∑ v : V, ∑ e : E, ∑ s : S,
                |(sideInfoHashJointPMF H q (v, (s, e))).toReal - (UVSE (v, (s, e))).toReal| := by
              refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
        _ = ∑ e : E, ∑ v : V, ∑ s : S,
              |(sideInfoHashJointPMF H q (v, (s, e))).toReal - (UVSE (v, (s, e))).toReal| :=
            Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [pmfL1Dist_def, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [sideInfoHashJointPMF_apply_eq]
    have hUVSE_eq :
        UVSE (v, (s, e)) = sideInfoMarginalPMF q e * UVS (v, s) := by
      dsimp only [UVSE, UVS]
      simp only [PMF.prod_apply]
      ring
    rw [hUVSE_eq, ENNReal.toReal_mul, ENNReal.toReal_mul, ← mul_sub, abs_mul,
      abs_of_nonneg ENNReal.toReal_nonneg]
  have hcond_bound :
      ∀ e : E,
        (sideInfoMarginalPMF q e).toReal *
          pmfL1Dist (extractorJointPMF (hashExtractor H) (condSourceGivenSideInfo q e)) UVS ≤
        Real.sqrt ((sideInfoMarginalPMF q e).toReal) *
          Real.sqrt ((sideInfoMarginalPMF q e).toReal *
            (((Fintype.card V : ℝ) - 1) * pmfCollisionProb (condSourceGivenSideInfo q e))) := by
    intro e
    have hpe_nonneg : 0 ≤ (sideInfoMarginalPMF q e).toReal := ENNReal.toReal_nonneg
    have hl1_e := leftoverHashLemma_l1_collision_le hH (condSourceGivenSideInfo q e)
    calc
      (sideInfoMarginalPMF q e).toReal *
          pmfL1Dist (extractorJointPMF (hashExtractor H) (condSourceGivenSideInfo q e)) UVS
          ≤ (sideInfoMarginalPMF q e).toReal *
              Real.sqrt (((Fintype.card V : ℝ) - 1) *
                pmfCollisionProb (condSourceGivenSideInfo q e)) :=
            mul_le_mul_of_nonneg_left hl1_e hpe_nonneg
      _ = (Real.sqrt ((sideInfoMarginalPMF q e).toReal) *
            Real.sqrt ((sideInfoMarginalPMF q e).toReal)) *
            Real.sqrt (((Fintype.card V : ℝ) - 1) *
              pmfCollisionProb (condSourceGivenSideInfo q e)) := by
            rw [Real.mul_self_sqrt hpe_nonneg]
      _ = Real.sqrt ((sideInfoMarginalPMF q e).toReal) *
            (Real.sqrt ((sideInfoMarginalPMF q e).toReal) *
              Real.sqrt (((Fintype.card V : ℝ) - 1) *
                pmfCollisionProb (condSourceGivenSideInfo q e))) := by
            ring
      _ = Real.sqrt ((sideInfoMarginalPMF q e).toReal) *
            Real.sqrt ((sideInfoMarginalPMF q e).toReal *
              (((Fintype.card V : ℝ) - 1) * pmfCollisionProb (condSourceGivenSideInfo q e))) := by
            rw [← Real.sqrt_mul hpe_nonneg]
  have hsum_le :
      pmfL1Dist (sideInfoHashJointPMF H q) UVSE ≤
        ∑ e : E, Real.sqrt ((sideInfoMarginalPMF q e).toReal) *
          Real.sqrt ((sideInfoMarginalPMF q e).toReal *
            (((Fintype.card V : ℝ) - 1) * pmfCollisionProb (condSourceGivenSideInfo q e))) := by
    rw [hL1_decomp]
    exact Finset.sum_le_sum fun e _ ↦ hcond_bound e
  have hcs :
      (∑ e : E, Real.sqrt ((sideInfoMarginalPMF q e).toReal) *
        Real.sqrt ((sideInfoMarginalPMF q e).toReal *
          (((Fintype.card V : ℝ) - 1) * pmfCollisionProb (condSourceGivenSideInfo q e)))) ^ 2 ≤
      (∑ e : E, (Real.sqrt ((sideInfoMarginalPMF q e).toReal)) ^ 2) *
        ∑ e : E, (Real.sqrt ((sideInfoMarginalPMF q e).toReal *
          (((Fintype.card V : ℝ) - 1) * pmfCollisionProb (condSourceGivenSideInfo q e)))) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsum_pe :
      ∑ e : E, (Real.sqrt ((sideInfoMarginalPMF q e).toReal)) ^ 2 = 1 := by
    have hterm :
        ∑ e : E, (Real.sqrt ((sideInfoMarginalPMF q e).toReal)) ^ 2 =
          ∑ e : E, (sideInfoMarginalPMF q e).toReal :=
      Finset.sum_congr rfl fun e _ ↦ Real.sq_sqrt ENNReal.toReal_nonneg
    have htsum_eq : ∑ e : E, (sideInfoMarginalPMF q e).toReal =
        (∑ e : E, sideInfoMarginalPMF q e).toReal :=
      (ENNReal.toReal_sum fun e _ ↦ PMF.apply_ne_top (sideInfoMarginalPMF q) e).symm
    have hsum1 : ∑ e : E, sideInfoMarginalPMF q e = 1 := by
      have hts : (∑ e : E, sideInfoMarginalPMF q e) = ∑' e : E, sideInfoMarginalPMF q e :=
        (tsum_fintype (L := SummationFilter.unconditional E)
          (fun e : E ↦ sideInfoMarginalPMF q e)).symm
      rw [hts]
      exact (sideInfoMarginalPMF q).tsum_coe
    rw [hterm, htsum_eq, hsum1, ENNReal.toReal_one]
  have hsum_coll :
      ∑ e : E, (Real.sqrt ((sideInfoMarginalPMF q e).toReal *
        (((Fintype.card V : ℝ) - 1) * pmfCollisionProb (condSourceGivenSideInfo q e)))) ^ 2 =
      ((Fintype.card V : ℝ) - 1) * avgCondCollisionProb q := by
    have hV1 : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr Fintype.card_pos
      linarith
    have hterm :
        ∑ e : E, (Real.sqrt ((sideInfoMarginalPMF q e).toReal *
          (((Fintype.card V : ℝ) - 1) * pmfCollisionProb (condSourceGivenSideInfo q e)))) ^ 2 =
        ∑ e : E, (sideInfoMarginalPMF q e).toReal *
          (((Fintype.card V : ℝ) - 1) * pmfCollisionProb (condSourceGivenSideInfo q e)) := by
      refine Finset.sum_congr rfl fun e _ ↦ Real.sq_sqrt ?_
      exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg hV1 (pmfCollisionProb_nonneg _))
    rw [hterm, avgCondCollisionProb_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hsum_pe, one_mul, hsum_coll] at hcs
  have hsqrt_cs := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun e _ ↦ mul_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))] at hsqrt_cs
  exact hsum_le.trans hsqrt_cs

/-- Concrete non-vacuity and sharpness witness for the Leftover Hash Lemma over `ZMod 5`:
1. The affine hash family `H (a, b) x := a * x + b` over `ZMod 5` is strongly `2`-universal and
   `2`-universal, and satisfies the concrete Leftover Hash Lemma `L¹` bound for any
   `p : PMF (ZMod 5)`.
2. The constant hash family `H_const _ _ := (0 : ZMod 5)` fails `IsTwoUniversalHash` because
   `5 * 5 ≤ 5` is false. -/
theorem exists_zmod5_leftoverHash_and_nonUniversal_witness :
    let H_aff : (ZMod 5 × ZMod 5) → ZMod 5 → ZMod 5 := fun ab x ↦ ab.1 * x + ab.2
    let H_const : ZMod 5 → ZMod 5 → ZMod 5 := fun _ _ ↦ 0
    IsStronglyTwoUniversalHash H_aff ∧
      IsTwoUniversalHash H_aff ∧
      (∀ p : PMF (ZMod 5),
        pmfL1Dist (extractorJointPMF (hashExtractor H_aff) p)
            ((PMF.uniformFintype (ZMod 5)).prod (PMF.uniformFintype (ZMod 5 × ZMod 5))) ≤
          Real.sqrt (4 * pmfCollisionProb p)) ∧
      ¬ IsTwoUniversalHash H_const := by
  let instF5 : Field (ZMod 5) := @ZMod.instField 5 ⟨by decide⟩
  intro H_aff H_const
  have hstrong : IsStronglyTwoUniversalHash H_aff :=
    @isStronglyTwoUniversalHash_affineField (ZMod 5) instF5 _
  have htwo : IsTwoUniversalHash H_aff := hstrong.isTwoUniversalHash
  refine ⟨hstrong, htwo, fun p ↦ ?_, ?_⟩
  · have hlhl := leftoverHashLemma_l1_collision_le htwo p
    rw [ZMod.card] at hlhl
    have h4 : ((5 : ℕ) : ℝ) - 1 = 4 := by norm_num
    rwa [h4] at hlhl
  · intro hbad
    rw [isTwoUniversalHash_iff] at hbad
    have h01 := hbad (0 : ZMod 5) (1 : ZMod 5) (by decide)
    have hcard_filter :
        (Finset.univ.filter fun s : ZMod 5 ↦ H_const s 0 = H_const s 1).card = 5 := by
      simp [H_const, ZMod.card]
    rw [hcard_filter, ZMod.card] at h01
    omega

end LeftoverHash

end InformationTheory.NetworkCrypto

end
