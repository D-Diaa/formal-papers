module

public import PaperLib.Dynamics.NilfactorGowers.FullGaussMult
public import PaperLib.Dynamics.NilfactorGowers.RoughAvgMult

import Mathlib.Data.Nat.Totient

/-!
# Prime Gauss Inclusion–Exclusion, Sub-`PrimeGrid` Möbius Inversion, and Layer Bounds

This module builds on `FullGaussMult` and `RoughAvgMult` to complete
`MeasureTheory.PrimeGaussSplit`:
1. `subPrimeSystem`, `layerFreqs`, `layerUnionWith` (and `iwLayer_eq_layerFreqs`,
   `layerUnionWith_empty`).
2. Exact prime Gauss inclusion–exclusion on a `PrimeGrid`
   (`arithGaussAt_true_eq_sum_roughAvgMult`, `sum_layerFreqs_arithGaussAt_true`).
3. Block-modulus monotonicity (`subPrimeSystem_blockMod_le`) and Möbius inversion on
   `layerUnionWith` (`sum_layerUnionWith_eq_mobius`).
4. Harmonic weight sum bound (`sum_disjoint_prime_inv_le`) and Ionescu–Wainger frequency-set
   cardinality and lcm denominator bounds (`exists_iwSet_card_bound`,
   `exists_iwSet_lcm_qDen_bound`).
-/

open MeasureTheory Set Filter Real
open MeasureTheory.IonescuWainger MeasureTheory.GaussSampling
open MeasureTheory.PolyArcBridge MeasureTheory.DiscDensity
open MeasureTheory.MajorArcApprox MeasureTheory.WeylPrimeArcs
open scoped ENNReal NNReal BigOperators Topology

namespace MeasureTheory.PrimeGaussSplit

@[expose] public section

/-- Sub-system obtained from `ps : PrimeGrid` by removing `V ⊆ ps.P` and absorbing `W ⊆ V`
into the base modulus `Q₀`. -/
def subPrimeSystem (ps : PrimeGrid) (V W : Finset ℕ) (hV : V ⊆ ps.P)
    (hW : W ⊆ V) : PrimeGrid where
  Q₀ := ps.Q₀ * ∏ p ∈ W, ps.q p
  hQ₀ := Nat.mul_pos ps.hQ₀ (Finset.prod_pos fun _ hp ↦ ps.q_pos (hV (hW hp)))
  P := ps.P \ V
  q := ps.q
  hprime := fun p hp ↦ ps.hprime p (Finset.mem_sdiff.mp hp).1
  hcop₀ := fun p hp hdvd ↦ by
    have hpP : p ∈ ps.P := (Finset.mem_sdiff.mp hp).1
    have hpW : p ∉ W := fun h ↦ (Finset.mem_sdiff.mp hp).2 (hW h)
    exact ps.not_prime_dvd_blockMod_of_notMem (hW.trans hV) hpP hpW hdvd
  hq_pow := fun p hp ↦ ps.hq_pow p (Finset.mem_sdiff.mp hp).1

@[simp]
theorem subPrimeSystem_Q₀ (ps : PrimeGrid) (V W : Finset ℕ) (hV : V ⊆ ps.P) (hW : W ⊆ V) :
    (subPrimeSystem ps V W hV hW).Q₀ = ps.Q₀ * ∏ p ∈ W, ps.q p := rfl

@[simp]
theorem subPrimeSystem_P (ps : PrimeGrid) (V W : Finset ℕ) (hV : V ⊆ ps.P) (hW : W ⊆ V) :
    (subPrimeSystem ps V W hV hW).P = ps.P \ V := rfl

@[simp]
theorem subPrimeSystem_q (ps : PrimeGrid) (V W : Finset ℕ) (hV : V ⊆ ps.P) (hW : W ⊆ V) :
    (subPrimeSystem ps V W hV hW).q = ps.q := rfl

/-- The `k`-th layer of frequencies attached to a `PrimeGrid`. -/
def layerFreqs (d : ℕ) (ps : PrimeGrid) (k : ℕ) : Finset (Fin d → ℚ) :=
  (ps.P.powersetCard k).biUnion (blockFreqs d ps)

@[simp]
theorem iwLayer_eq_layerFreqs (d N : ℕ) (ρ : ℝ) (k : ℕ) :
    iwLayer d N ρ k = layerFreqs d (iwPrimeSystem N ρ) k := rfl

/-- Layer frequencies whose large-prime support contains a fixed subset `V ⊆ ps.P`. -/
def layerUnionWith (d : ℕ) (ps : PrimeGrid) (l : ℕ) (V : Finset ℕ) :
    Finset (Fin d → ℚ) :=
  ((ps.P \ V).powersetCard (l - V.card)).biUnion (fun S₁ ↦ blockFreqs d ps (S₁ ∪ V))

@[simp]
theorem layerUnionWith_empty (d : ℕ) (ps : PrimeGrid) (l : ℕ) :
    layerUnionWith d ps l ∅ = layerFreqs d ps l := by
  simp [layerUnionWith, layerFreqs]

end

/-! ### 1. Prime Gauss Inclusion–Exclusion and `subPrimeSystem` Möbius Inversion -/

private lemma totient_blockMod_eq (ps : PrimeGrid) {S : Finset ℕ} (hSP : S ⊆ ps.P) :
    ((ps.blockMod S).totient : ℂ) * (∏ p ∈ S, (p : ℂ)) =
      (((∏ p ∈ S, ps.q p) * ps.Q₀.totient : ℕ) : ℂ) *
        ∏ p ∈ S, (((p - 1 : ℕ) : ℂ)) := by
  have hcop_prod : Nat.Coprime ps.Q₀ (∏ p ∈ S, ps.q p) := by
    refine Nat.Coprime.prod_right fun p hp ↦ ?_
    obtain ⟨e, _, heq⟩ := ps.hq_pow p (hSP hp)
    rw [heq]
    exact ((ps.hprime p (hSP hp)).coprime_iff_not_dvd.mpr (ps.hcop₀ p (hSP hp))).symm.pow_right e
  have htot_prod : ∀ T ⊆ ps.P,
      (∏ p ∈ T, ps.q p).totient = ∏ p ∈ T, (ps.q p).totient := by
    classical
    intro T; induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T ha ih =>
      intro hTP
      have haP : a ∈ ps.P := hTP (Finset.mem_insert_self a T)
      have hTP' : T ⊆ ps.P := fun x hx ↦ hTP (Finset.mem_insert_of_mem hx)
      have hcop_a : Nat.Coprime (ps.q a) (∏ p ∈ T, ps.q p) := by
        refine Nat.Coprime.prod_right fun p hp ↦ ?_
        obtain ⟨ea, _, hea⟩ := ps.hq_pow a haP
        obtain ⟨ep, _, hep⟩ := ps.hq_pow p (hTP' hp)
        have hne : a ≠ p := fun h ↦ ha (h ▸ hp)
        rw [hea, hep]
        exact ((Nat.coprime_primes (ps.hprime a haP) (ps.hprime p (hTP' hp))).mpr hne).pow ea ep
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul hcop_a, ih hTP']
  have hnat : (ps.blockMod S).totient * (∏ p ∈ S, p) =
      ((∏ p ∈ S, ps.q p) * ps.Q₀.totient) * ∏ p ∈ S, (p - 1) := by
    change (ps.Q₀ * ∏ p ∈ S, ps.q p).totient * (∏ p ∈ S, p) = _
    rw [Nat.totient_mul hcop_prod, htot_prod S hSP,
      mul_assoc ps.Q₀.totient, ← Finset.prod_mul_distrib,
      mul_comm (∏ p ∈ S, ps.q p), mul_assoc ps.Q₀.totient, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    obtain ⟨e, he1, heq⟩ := ps.hq_pow p (hSP hp)
    rw [heq, Nat.totient_prime_pow (ps.hprime p (hSP hp)) (by omega)]
    have hp_pow : p ^ (e - 1) * p = p ^ e := by rw [← pow_succ, Nat.sub_add_cancel he1]
    calc p ^ (e - 1) * (p - 1) * p = (p ^ (e - 1) * p) * (p - 1) := by ring
      _ = p ^ e * (p - 1) := by rw [hp_pow]
  have hcast : (((ps.blockMod S).totient * ∏ p ∈ S, p : ℕ) : ℂ) =
      ((((∏ p ∈ S, ps.q p) * ps.Q₀.totient) * ∏ p ∈ S, (p - 1) : ℕ) : ℂ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_mul, Nat.cast_prod] using hcast

/-- Exact inclusion–exclusion decomposition of `arithGaussAt d true θ` into `roughAvgMult` sums
over subsets of `S ⊆ ps.P`. -/
public theorem arithGaussAt_true_eq_sum_roughAvgMult {d : ℕ} (ps : PrimeGrid)
    {S : Finset ℕ} (hSP : S ⊆ ps.P) {θ : Fin d → ℚ}
    (hdvd : qDen θ ∣ ps.blockMod S) :
    arithGaussAt d true θ =
      ∑ T ∈ S.powerset, ∑ U ∈ (S \ T).powerset,
        ((-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹)) *
          roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
            ((∏ p ∈ S, ps.q p) / (∏ p ∈ T, p)) (fun i ↦ (θ i : ℝ)) := by
  classical
  let Q := ps.blockMod S
  let QS := ∏ p ∈ S, ps.q p
  have hQ_pos : 0 < Q := ps.blockMod_pos hSP
  let F : ℕ → ℂ := fun r ↦ Complex.exp (2 * Real.pi * Complex.I *
    ∑ j : Fin d, (((r : ℝ) ^ (j.1 + 1)) * (θ j : ℝ) : ℝ))
  have hcop_iff : ∀ r : ℕ,
      Nat.Coprime r Q ↔ Nat.Coprime r ps.Q₀ ∧ ∀ p ∈ S, ¬ p ∣ r := fun r ↦ by
    constructor
    · intro hc
      refine ⟨hc.coprime_dvd_right (dvd_mul_right _ _), fun p hp hpr ↦ ?_⟩
      have hpQ : p ∣ Q :=
        (ps.prime_dvd_q (hSP hp)).trans ((Finset.dvd_prod_of_mem _ hp).trans (dvd_mul_left _ _))
      exact (ps.hprime p (hSP hp)).not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpr hpQ)
    · rintro ⟨hc0, hall⟩
      refine Nat.Coprime.mul_right hc0 (Nat.Coprime.prod_right fun p hp ↦ ?_)
      obtain ⟨e, _, heq⟩ := ps.hq_pow p (hSP hp)
      rw [heq]
      exact ((ps.hprime p (hSP hp)).coprime_iff_not_dvd.mpr (hall p hp)).symm.pow_right e
  have hind : ∀ r : ℕ, (if ∀ p ∈ S, ¬ p ∣ r then (1 : ℂ) else 0) =
      ∑ T ∈ S.powerset,
        (-1 : ℂ) ^ T.card * (if (∏ p ∈ T, p) ∣ r then (1 : ℂ) else 0) :=
    fun r ↦ by
      have h1 : (if ∀ p ∈ S, ¬ p ∣ r then (1 : ℂ) else 0) =
          ∏ p ∈ S, (1 + if p ∣ r then (-1 : ℂ) else 0) := by
        by_cases hall : ∀ p ∈ S, ¬ p ∣ r
        · rw [ite_eq_left hall]
          exact (Finset.prod_eq_one fun p hp ↦ by simp [hall p hp]).symm
        · rw [ite_eq_right hall]
          push Not at hall; obtain ⟨p₀, hp₀S, hp₀r⟩ := hall
          exact (Finset.prod_eq_zero hp₀S (by simp [hp₀r])).symm
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hdvd_iff : (∏ p ∈ T, p) ∣ r ↔ ∀ p ∈ T, p ∣ r :=
        ⟨fun h p hp ↦ (Finset.dvd_prod_of_mem _ hp).trans h,
          fun h ↦ Finset.prod_primes_dvd r (fun p hp ↦ (ps.hprime p (hSP (hTS hp))).prime) h⟩
      by_cases hallT : ∀ p ∈ T, p ∣ r
      · rw [ite_eq_left (hdvd_iff.mpr hallT), mul_one]
        rw [Finset.prod_congr rfl (g := fun _ ↦ (-1 : ℂ)) fun p hp ↦ by simp [hallT p hp],
          Finset.prod_const]
      · have hnot : ¬ (∏ p ∈ T, p) ∣ r := mt hdvd_iff.mp hallT
        simp only [hnot, ↓reduceIte, mul_zero]
        push Not at hallT; obtain ⟨p₀, hp₀T, hp₀r⟩ := hallT
        exact Finset.prod_eq_zero hp₀T (by simp [hp₀r])
  have hsum_ie : ∑ r ∈ (Finset.range Q).filter (fun r ↦ Nat.Coprime r Q), F r =
      ∑ T ∈ S.powerset, (-1 : ℂ) ^ T.card *
        (((QS / ∏ p ∈ T, p) * ps.Q₀.totient : ℕ) : ℂ) *
        roughAvgMult d ps.Q₀ (∏ p ∈ T, p) (QS / ∏ p ∈ T, p) (fun i ↦ (θ i : ℝ)) := by
    have hfilt : ∑ r ∈ (Finset.range Q).filter (fun r ↦ Nat.Coprime r Q), F r =
        ∑ r ∈ (Finset.range Q).filter (fun r ↦ Nat.Coprime r ps.Q₀),
          (if ∀ p ∈ S, ¬ p ∣ r then (1 : ℂ) else 0) * F r := by
      simp_rw [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [Finset.mem_filter, Finset.mem_range, hcop_iff]; tauto
    rw [hfilt]; simp_rw [hind, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    set mT := ∏ p ∈ T, p
    set KT := QS / mT
    have hmT_dvd : mT ∣ QS :=
      (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ps.prime_dvd_q (hSP (hTS hp))).trans
        (Finset.prod_dvd_prod_of_subset T S ps.q hTS)
    have hmT_pos : 0 < mT := Finset.prod_pos fun p hp ↦ (ps.hprime p (hSP (hTS hp))).pos
    have hKT_pos : 0 < KT :=
      Nat.div_pos (Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ ps.q_pos (hSP hp)) hmT_dvd) hmT_pos
    have hQ_fac : mT * (KT * ps.Q₀) = Q := by
      change mT * (KT * ps.Q₀) = ps.Q₀ * QS
      rw [← mul_assoc, Nat.mul_div_cancel' hmT_dvd, mul_comm]
    have hmT_cop : Nat.Coprime mT ps.Q₀ :=
      Nat.Coprime.prod_left fun p hp ↦
        (ps.hprime p (hSP (hTS hp))).coprime_iff_not_dvd.mpr (ps.hcop₀ p (hSP (hTS hp)))
    have hbij : ∑ r ∈ (Finset.range Q).filter (fun r ↦ Nat.Coprime r ps.Q₀),
        (-1 : ℂ) ^ T.card * (if mT ∣ r then (1 : ℂ) else 0) * F r =
        (-1 : ℂ) ^ T.card *
          ∑ u ∈ (Finset.range (KT * ps.Q₀)).filter (fun u ↦ Nat.Coprime u ps.Q₀),
            F (mT * u) := by
      rw [Finset.mul_sum]
      have h1 : ∑ r ∈ (Finset.range Q).filter (fun r ↦ Nat.Coprime r ps.Q₀),
          (-1 : ℂ) ^ T.card * (if mT ∣ r then (1 : ℂ) else 0) * F r =
          ∑ r ∈ ((Finset.range Q).filter (fun r ↦ Nat.Coprime r ps.Q₀)).filter (mT ∣ ·),
            (-1 : ℂ) ^ T.card * F r := by
        rw [Finset.sum_filter (s := (Finset.range Q).filter (fun r ↦ Nat.Coprime r ps.Q₀))]
        refine Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> ring
      rw [h1]
      refine (Finset.sum_bij (fun u _ ↦ mT * u) ?_ ?_ ?_ ?_).symm
      · intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu', hc⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
          hmT_cop.mul_left hc⟩, dvd_mul_right mT u⟩
        rw [← hQ_fac]; exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hu') hmT_pos
      · intro u₁ _ u₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left hmT_pos hEq
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨hr1, ⟨u, rfl⟩⟩
        rcases Finset.mem_filter.mp hr1 with ⟨hr_lt, hc⟩
        refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
          hc.coprime_mul_left⟩, rfl⟩
        have hlt := Finset.mem_range.mp hr_lt
        rw [← hQ_fac] at hlt; exact lt_of_mul_lt_mul_left hlt (Nat.zero_le mT)
      · intro _ _; rfl
    rw [hbij, roughAvgMult_apply]
    have hKTφ : (((KT * ps.Q₀.totient : ℕ) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.mul_pos hKT_pos (Nat.totient_pos.mpr ps.hQ₀)).ne'
    dsimp only [F]
    field_simp [hKTφ]
  rw [arithGaussAt_eq_primeGaussSum_of_dvd hQ_pos hdvd, hsum_ie, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  set mT := ∏ p ∈ T, p
  set KT := QS / mT
  have hmT_dvd : mT ∣ QS :=
    (Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ps.prime_dvd_q (hSP (hTS hp))).trans
      (Finset.prod_dvd_prod_of_subset T S ps.q hTS)
  have hQ_tot_ne : (Q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hQ_pos).ne'
  have hQSφ_ne : ((QS * ps.Q₀.totient : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (Finset.prod_pos fun p hp ↦ ps.q_pos (hSP hp))
      (Nat.totient_pos.mpr ps.hQ₀)).ne'
  have hp_ne : ∀ p ∈ S, (p : ℂ) ≠ 0 := fun p hp ↦
    Nat.cast_ne_zero.mpr (ps.hprime p (hSP hp)).ne_zero
  have hpm1_ne : ∀ p ∈ S, (((p - 1 : ℕ) : ℂ)) ≠ 0 := fun p hp ↦
    Nat.cast_ne_zero.mpr (by have := (ps.hprime p (hSP hp)).two_le; omega)
  have hinv_tot : (Q.totient : ℂ)⁻¹ = ((QS * ps.Q₀.totient : ℕ) : ℂ)⁻¹ *
      (∏ p ∈ S, (p : ℂ)) * (∏ p ∈ S, (((p - 1 : ℕ) : ℂ)⁻¹)) := by
    have htot := totient_blockMod_eq ps hSP
    have hprod_p_ne : (∏ p ∈ S, (p : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
    have hprod_pm1_ne : (∏ p ∈ S, (((p - 1 : ℕ) : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hpm1_ne
    rw [Finset.prod_inv_distrib]
    field_simp [hQ_tot_ne, hQSφ_ne, hprod_p_ne, hprod_pm1_ne]
    linear_combination htot.symm
  have hcoeff :
      (Q.totient : ℂ)⁻¹ * (((-1 : ℂ) ^ T.card) * ((KT * ps.Q₀.totient : ℕ) : ℂ)) =
      ∑ U ∈ (S \ T).powerset,
        (-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹) := by
    have hQS_eq : (QS : ℂ) = (mT : ℂ) * (KT : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hmT_dvd).symm
    have hmT_pos : 0 < mT := Finset.prod_pos fun p hp ↦ (ps.hprime p (hSP (hTS hp))).pos
    have hmT_ne : (mT : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hmT_pos.ne'
    have hKT_ne : (KT : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr
      (Nat.div_pos (Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ ps.q_pos (hSP hp)) hmT_dvd)
        hmT_pos).ne'
    have hφ0_ne : (ps.Q₀.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr ps.hQ₀).ne'
    have hfrac : ((QS * ps.Q₀.totient : ℕ) : ℂ)⁻¹ * ((KT * ps.Q₀.totient : ℕ) : ℂ) =
        (mT : ℂ)⁻¹ := by
      push_cast; rw [hQS_eq]; field_simp [hmT_ne, hKT_ne, hφ0_ne]
    have hsplit_p : (∏ p ∈ S, (p : ℂ)) = (mT : ℂ) * ∏ p ∈ S \ T, (p : ℂ) := by
      rw [← Finset.prod_sdiff hTS, mul_comm]; congr 1; simp [mT]
    have hsplit_pm1 : (∏ p ∈ S, (((p - 1 : ℕ) : ℂ)⁻¹)) =
        (∏ p ∈ T, (((p - 1 : ℕ) : ℂ)⁻¹)) *
          ∏ p ∈ S \ T, (((p - 1 : ℕ) : ℂ)⁻¹) := by
      rw [← Finset.prod_sdiff hTS, mul_comm]
    have hprod_ST : (∏ p ∈ S \ T, (p : ℂ)) * (∏ p ∈ S \ T, (((p - 1 : ℕ) : ℂ)⁻¹)) =
        ∑ U ∈ (S \ T).powerset, ∏ p ∈ U, (((p - 1 : ℕ) : ℂ)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      have h1 : ∀ p ∈ S \ T, (p : ℂ) * (((p - 1 : ℕ) : ℂ)⁻¹) =
          1 + (((p - 1 : ℕ) : ℂ)⁻¹) := fun p hp ↦ by
        have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
        have hp2 : 2 ≤ p := (ps.hprime p (hSP hpS)).two_le
        have hsub : (((p - 1 : ℕ) : ℂ)) + 1 = (p : ℂ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ p)
        rw [← hsub, add_mul, mul_inv_cancel₀ (hpm1_ne p hpS), one_mul]
      rw [Finset.prod_congr rfl h1, Finset.prod_one_add]
    calc (Q.totient : ℂ)⁻¹ * (((-1 : ℂ) ^ T.card) * ((KT * ps.Q₀.totient : ℕ) : ℂ))
        = (-1 : ℂ) ^ T.card * (((QS * ps.Q₀.totient : ℕ) : ℂ)⁻¹ *
            ((KT * ps.Q₀.totient : ℕ) : ℂ)) * (∏ p ∈ S, (p : ℂ)) *
            (∏ p ∈ S, (((p - 1 : ℕ) : ℂ)⁻¹)) := by rw [hinv_tot]; ring
      _ = (-1 : ℂ) ^ T.card * (∏ p ∈ T, (((p - 1 : ℕ) : ℂ)⁻¹)) *
            ((∏ p ∈ S \ T, (p : ℂ)) * ∏ p ∈ S \ T, (((p - 1 : ℕ) : ℂ)⁻¹)) := by
          rw [hfrac, hsplit_p, hsplit_pm1]; field_simp [hmT_ne]
      _ = ∑ U ∈ (S \ T).powerset,
            (-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹) := by
          rw [hprod_ST, Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          have hdisj : Disjoint T U :=
            Disjoint.mono_right (Finset.mem_powerset.mp hU) Finset.disjoint_sdiff
          rw [Finset.prod_union hdisj, mul_assoc]
  rw [← mul_assoc, hcoeff, Finset.sum_mul]

/-- Swapped layer sum identity for `arithGaussAt d true` over `layerFreqs d ps l`. -/
public theorem sum_layerFreqs_arithGaussAt_true {d : ℕ} (ps : PrimeGrid) (l : ℕ)
    (g : (Fin d → ℚ) → ℂ) :
    ∑ θ ∈ layerFreqs d ps l, arithGaussAt d true θ * g θ =
      ∑ T ∈ ps.P.powerset.filter (fun T ↦ T.card ≤ l),
        ∑ U ∈ (ps.P \ T).powerset.filter (fun U ↦ T.card + U.card ≤ l),
          ((-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹)) *
            ∑ S₁ ∈ (ps.P \ (T ∪ U)).powersetCard (l - (T ∪ U).card),
              ∑ θ ∈ blockFreqs d ps (S₁ ∪ (T ∪ U)),
                roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
                  ((∏ p ∈ S₁ ∪ (T ∪ U), ps.q p) / (∏ p ∈ T, p))
                  (fun i ↦ (θ i : ℝ)) * g θ := by
  classical
  have hdisj_layer : Set.PairwiseDisjoint (ps.P.powersetCard l : Set (Finset ℕ))
      (blockFreqs d ps) := fun S₁ h₁ S₂ h₂ hne ↦
    disjoint_blockFreqs (Finset.mem_powersetCard.mp h₁).1 (Finset.mem_powersetCard.mp h₂).1 hne
  rw [layerFreqs, Finset.sum_biUnion hdisj_layer]
  have hstep : ∀ S ∈ ps.P.powersetCard l,
      ∑ θ ∈ blockFreqs d ps S, arithGaussAt d true θ * g θ =
        ∑ T ∈ S.powerset, ∑ U ∈ (S \ T).powerset,
          ((-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹)) *
            ∑ θ ∈ blockFreqs d ps S, roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
              ((∏ p ∈ S, ps.q p) / (∏ p ∈ T, p)) (fun i ↦ (θ i : ℝ)) * g θ :=
    fun S hS ↦ by
    have hSP : S ⊆ ps.P := (Finset.mem_powersetCard.mp hS).1
    have hrew : ∀ θ ∈ blockFreqs d ps S, arithGaussAt d true θ * g θ =
        ∑ T ∈ S.powerset, ∑ U ∈ (S \ T).powerset,
          ((-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹)) *
            (roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
              ((∏ p ∈ S, ps.q p) / (∏ p ∈ T, p)) (fun i ↦ (θ i : ℝ)) * g θ) :=
      fun θ hθ ↦ by
      have hdvd : qDen θ ∣ ps.blockMod S := qDen_dvd_of_forall_dvd fun i ↦
        ((mem_unitFracSet (ps.blockMod_pos hSP)).mp (Finset.mem_filter.mp hθ).1 i).2.2
      rw [arithGaussAt_true_eq_sum_roughAvgMult ps hSP hdvd, Finset.sum_mul]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun U _ ↦ by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun U _ ↦ (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hstep]
  let LHS_idx := (ps.P.powersetCard l).sigma fun S ↦ S.powerset.sigma fun T ↦ (S \ T).powerset
  let RHS_idx := (ps.P.powerset.filter (fun T ↦ T.card ≤ l)).sigma fun T ↦
    ((ps.P \ T).powerset.filter (fun U ↦ T.card + U.card ≤ l)).sigma fun U ↦
      (ps.P \ (T ∪ U)).powersetCard (l - (T ∪ U).card)
  let Φ : Finset ℕ → Finset ℕ → Finset ℕ → ℂ := fun S T U ↦
    ((-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹)) *
      ∑ θ ∈ blockFreqs d ps S, roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
        ((∏ p ∈ S, ps.q p) / (∏ p ∈ T, p)) (fun i ↦ (θ i : ℝ)) * g θ
  have hL :
      (∑ S ∈ ps.P.powersetCard l, ∑ T ∈ S.powerset, ∑ U ∈ (S \ T).powerset, Φ S T U) =
      ∑ x ∈ LHS_idx, Φ x.1 x.2.1 x.2.2 := by simp only [LHS_idx, Finset.sum_sigma]
  have hR : (∑ T ∈ ps.P.powerset.filter (fun T ↦ T.card ≤ l),
      ∑ U ∈ (ps.P \ T).powerset.filter (fun U ↦ T.card + U.card ≤ l),
        ((-1 : ℂ) ^ T.card * ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℂ)⁻¹)) *
          ∑ S₁ ∈ (ps.P \ (T ∪ U)).powersetCard (l - (T ∪ U).card),
            ∑ θ ∈ blockFreqs d ps (S₁ ∪ (T ∪ U)), roughAvgMult d ps.Q₀ (∏ p ∈ T, p)
              ((∏ p ∈ S₁ ∪ (T ∪ U), ps.q p) / (∏ p ∈ T, p))
              (fun i ↦ (θ i : ℝ)) * g θ) =
      ∑ y ∈ RHS_idx, Φ (y.2.2 ∪ (y.1 ∪ y.2.1)) y.1 y.2.1 := by
    simp only [RHS_idx, Φ, Finset.sum_sigma, Finset.mul_sum]
  change (∑ S ∈ ps.P.powersetCard l,
      ∑ T ∈ S.powerset, ∑ U ∈ (S \ T).powerset, Φ S T U) = _
  rw [hL, hR]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.2.1, ⟨x.2.2, x.1 \ (x.2.1 ∪ x.2.2)⟩⟩) ?_ ?_ ?_ ?_
  · rintro ⟨S, T, U⟩ hx
    simp only [LHS_idx, RHS_idx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
      Finset.mem_filter] at hx ⊢
    rcases hx with ⟨⟨hSP, hSc⟩, hTS, hUS⟩
    have hdisj : Disjoint T U := Disjoint.mono_right hUS Finset.disjoint_sdiff
    have hTUS : T ∪ U ⊆ S := Finset.union_subset hTS (hUS.trans Finset.sdiff_subset)
    have hcard_TU : (T ∪ U).card = T.card + U.card := Finset.card_union_of_disjoint hdisj
    refine ⟨⟨hTS.trans hSP, (Finset.card_le_card hTS).trans_eq hSc⟩,
      ⟨Finset.subset_sdiff.mpr ⟨(hUS.trans Finset.sdiff_subset).trans hSP, hdisj.symm⟩,
        hcard_TU ▸ (Finset.card_le_card hTUS).trans_eq hSc⟩,
      Finset.sdiff_subset_sdiff hSP Finset.Subset.rfl,
      by rw [Finset.card_sdiff_of_subset hTUS, hSc]⟩
  · rintro ⟨S₁, T₁, U₁⟩ h₁ ⟨S₂, T₂, U₂⟩ h₂ hEq
    simp only [LHS_idx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at h₁ h₂
    have hT : T₁ = T₂ := congrArg Sigma.fst hEq; subst hT
    have hU : U₁ = U₂ := by simpa using congrArg (fun z ↦ z.2.1) hEq
    subst hU
    have hS : S₁ \ (T₁ ∪ U₁) = S₂ \ (T₁ ∪ U₁) := by
      simpa using congrArg (fun z ↦ z.2.2) hEq
    have h1 : T₁ ∪ U₁ ⊆ S₁ :=
      Finset.union_subset h₁.2.1 (h₁.2.2.trans Finset.sdiff_subset)
    have h2 : T₁ ∪ U₁ ⊆ S₂ :=
      Finset.union_subset h₂.2.1 (h₂.2.2.trans Finset.sdiff_subset)
    have hSe : S₁ = S₂ := by
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hS]
    subst hSe; rfl
  · rintro ⟨T, U, S₁⟩ hy
    simp only [RHS_idx, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
      Finset.mem_powersetCard] at hy
    rcases hy with ⟨⟨hTP, hTl⟩, ⟨hUPT, hTUl⟩, hS₁P, hS₁c⟩
    have hdisjTU : Disjoint T U := (Finset.subset_sdiff.mp hUPT).2.symm
    have hdisjS : Disjoint S₁ (T ∪ U) := (Finset.subset_sdiff.mp hS₁P).2
    have hTU_card : (T ∪ U).card = T.card + U.card := Finset.card_union_of_disjoint hdisjTU
    refine ⟨⟨S₁ ∪ (T ∪ U), ⟨T, U⟩⟩, ?_, ?_⟩
    · simp only [LHS_idx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset]
      refine ⟨⟨Finset.union_subset (hS₁P.trans Finset.sdiff_subset)
          (Finset.union_subset hTP (hUPT.trans Finset.sdiff_subset)), ?_⟩,
        Finset.subset_union_left.trans Finset.subset_union_right,
        Finset.subset_sdiff.mpr ⟨Finset.subset_union_right.trans Finset.subset_union_right,
          hdisjTU.symm⟩⟩
      rw [Finset.card_union_of_disjoint hdisjS, hS₁c]; omega
    · simp only [Finset.union_sdiff_cancel_right hdisjS]
  · rintro ⟨S, T, U⟩ hx
    simp only [LHS_idx, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset] at hx
    have hTUS : T ∪ U ⊆ S := Finset.union_subset hx.2.1 (hx.2.2.trans Finset.sdiff_subset)
    simp only [Finset.sdiff_union_of_subset hTUS]

private lemma subPrimeSystem_blockMod_eq (ps : PrimeGrid) {V W : Finset ℕ}
    (hV : V ⊆ ps.P) (hW : W ⊆ V) {S₁ : Finset ℕ} (hS₁ : S₁ ⊆ ps.P \ V) :
    (subPrimeSystem ps V W hV hW).blockMod S₁ = ps.blockMod (S₁ ∪ W) := by
  have hdisj : Disjoint S₁ W := Disjoint.mono_right hW (Finset.subset_sdiff.mp hS₁).2
  change (ps.Q₀ * ∏ p ∈ W, ps.q p) * ∏ p ∈ S₁, ps.q p =
    ps.Q₀ * ∏ p ∈ S₁ ∪ W, ps.q p
  rw [mul_assoc, mul_comm (∏ p ∈ W, ps.q p), ← Finset.prod_union hdisj]

/-- Block-modulus monotonicity for `subPrimeSystem`. -/
public theorem subPrimeSystem_blockMod_le (ps : PrimeGrid) {V W : Finset ℕ}
    (hV : V ⊆ ps.P) (hW : W ⊆ V) {S₁ : Finset ℕ} (hS₁ : S₁ ⊆ ps.P \ V) :
    (subPrimeSystem ps V W hV hW).blockMod S₁ ≤ ps.blockMod (S₁ ∪ V) := by
  rw [subPrimeSystem_blockMod_eq ps hV hW hS₁]
  exact Nat.le_of_dvd (ps.blockMod_pos (Finset.union_subset (hS₁.trans Finset.sdiff_subset) hV))
    (ps.blockMod_dvd_of_subset (Finset.union_subset_union_right hW))

/-- Möbius inversion expressing `∑ θ ∈ layerUnionWith d ps l V, g θ` as an alternating sum
over sub-systems `subPrimeSystem ps V W`. -/
public theorem sum_layerUnionWith_eq_mobius {d : ℕ} (ps : PrimeGrid) (l : ℕ)
    {V : Finset ℕ} (hV : V ⊆ ps.P) (_hVl : V.card ≤ l) (g : (Fin d → ℚ) → ℂ) :
    ∑ θ ∈ layerUnionWith d ps l V, g θ =
      ∑ W ∈ V.powerset.attach, (-1 : ℂ) ^ (V.card - W.1.card) *
        ∑ θ ∈ layerFreqs d (subPrimeSystem ps V W.1 hV (Finset.mem_powerset.mp W.2))
          (l - V.card), g θ := by
  classical
  let k := l - V.card
  let F : Finset ℕ → ℂ := fun W' ↦
    ∑ S₁ ∈ (ps.P \ V).powersetCard k, ∑ θ ∈ blockFreqs d ps (S₁ ∪ W'), g θ
  have hLHS : ∑ θ ∈ layerUnionWith d ps l V, g θ = F V := by
    rw [layerUnionWith, Finset.sum_biUnion]
    intro S₁ h₁ S₂ h₂ hne
    have h₁' := (Finset.mem_powersetCard.mp h₁).1
    have h₂' := (Finset.mem_powersetCard.mp h₂).1
    refine disjoint_blockFreqs (Finset.union_subset (h₁'.trans Finset.sdiff_subset) hV)
      (Finset.union_subset (h₂'.trans Finset.sdiff_subset) hV) fun hEq ↦ hne ?_
    have h1 := congrArg (· \ V) hEq
    rwa [Finset.union_sdiff_cancel_right (Finset.subset_sdiff.mp h₁').2,
      Finset.union_sdiff_cancel_right (Finset.subset_sdiff.mp h₂').2] at h1
  have hsub_layer : ∀ W (hW : W ⊆ V),
      ∑ θ ∈ layerFreqs d (subPrimeSystem ps V W hV hW) k, g θ =
        ∑ W' ∈ W.powerset, F W' := fun W hW ↦ by
    let psW := subPrimeSystem ps V W hV hW
    have hdisjW : Set.PairwiseDisjoint (((ps.P \ V).powersetCard k) : Set (Finset ℕ))
        (blockFreqs d psW) := fun S₁ h₁ S₂ h₂ hne ↦
      disjoint_blockFreqs (ps := psW) (Finset.mem_powersetCard.mp h₁).1
        (Finset.mem_powersetCard.mp h₂).1 hne
    rw [layerFreqs, subPrimeSystem_P, Finset.sum_biUnion hdisjW]
    have hblock : ∀ S₁ ∈ (ps.P \ V).powersetCard k,
        blockFreqs d psW S₁ = W.powerset.biUnion fun W' ↦ blockFreqs d ps (S₁ ∪ W') :=
      fun S₁ hS₁ ↦ by
        have hS₁P : S₁ ⊆ ps.P \ V := (Finset.mem_powersetCard.mp hS₁).1
        have hdisjV : Disjoint S₁ V := (Finset.subset_sdiff.mp hS₁P).2
        have hmod : psW.blockMod S₁ = ps.blockMod (S₁ ∪ W) :=
          subPrimeSystem_blockMod_eq ps hV hW hS₁P
        have hS₁WP : S₁ ∪ W ⊆ ps.P :=
          Finset.union_subset (hS₁P.trans Finset.sdiff_subset) (hW.trans hV)
        have hsupp_sdiff : ∀ θ : Fin d → ℚ,
            suppPrimes (ps.P \ V) θ = suppPrimes ps.P θ \ V := fun θ ↦ by
            ext p
            change p ∈ (ps.P \ V).filter (fun p ↦ ∃ i : Fin d, p ∣ (θ i).den) ↔
              p ∈ ps.P.filter (fun p ↦ ∃ i : Fin d, p ∣ (θ i).den) \ V
            simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
        ext θ
        have hmemL : θ ∈ blockFreqs d psW S₁ ↔
            θ ∈ unitFracSet d (ps.blockMod (S₁ ∪ W)) ∧ suppPrimes ps.P θ \ V = S₁ := by
          change θ ∈ (unitFracSet d (psW.blockMod S₁)).filter
              (fun θ ↦ suppPrimes psW.P θ = S₁) ↔ _
          rw [Finset.mem_filter, hmod, subPrimeSystem_P, hsupp_sdiff]
        rw [hmemL, unitFracSet_blockMod_eq_biUnion ps hS₁WP]
        simp only [Finset.mem_biUnion, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨U, hUsub, hθU⟩, hsupp⟩
          have hUP : U ⊆ ps.P := hUsub.trans hS₁WP
          have hUsupp : suppPrimes ps.P θ = U := ((mem_blockFreqs hUP).mp hθU).2
          have hUV : U \ V = S₁ := hUsupp ▸ hsupp
          refine ⟨U ∩ V, fun p hp ↦ ?_, ?_⟩
          · rcases Finset.mem_union.mp (hUsub (Finset.mem_inter.mp hp).1) with hp1 | hpW
            · exact ((Finset.mem_sdiff.mp (hS₁P hp1)).2 (Finset.mem_inter.mp hp).2).elim
            · exact hpW
          · have hUeq : S₁ ∪ U ∩ V = U := by
              rw [← hUV]; ext p; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
              tauto
            rwa [hUeq]
        · rintro ⟨W', hW'W, hθW'⟩
          have hS₁W'P : S₁ ∪ W' ⊆ ps.P :=
            Finset.union_subset (hS₁P.trans Finset.sdiff_subset) ((hW'W.trans hW).trans hV)
          have hsupp' : suppPrimes ps.P θ = S₁ ∪ W' := ((mem_blockFreqs hS₁W'P).mp hθW').2
          refine ⟨⟨S₁ ∪ W', Finset.union_subset_union_right hW'W, hθW'⟩, ?_⟩
          rw [hsupp', Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisjV,
            Finset.sdiff_eq_empty_iff_subset.mpr (hW'W.trans hW), Finset.union_empty]
    have hsum_S₁ : ∀ S₁ ∈ (ps.P \ V).powersetCard k,
        ∑ θ ∈ blockFreqs d psW S₁, g θ =
          ∑ W' ∈ W.powerset, ∑ θ ∈ blockFreqs d ps (S₁ ∪ W'), g θ :=
      fun S₁ hS₁ ↦ by
      have hS₁P : S₁ ⊆ ps.P \ V := (Finset.mem_powersetCard.mp hS₁).1
      have hdisjV : Disjoint S₁ V := (Finset.subset_sdiff.mp hS₁P).2
      rw [hblock S₁ hS₁, Finset.sum_biUnion]
      intro W₁ h₁ W₂ h₂ hne
      have h₁' := (Finset.mem_powerset.mp h₁).trans hW
      have h₂' := (Finset.mem_powerset.mp h₂).trans hW
      refine disjoint_blockFreqs
        (Finset.union_subset (hS₁P.trans Finset.sdiff_subset) (h₁'.trans hV))
        (Finset.union_subset (hS₁P.trans Finset.sdiff_subset) (h₂'.trans hV)) fun hEq ↦ hne ?_
      have hcap := congrArg (· ∩ V) hEq
      have hsimp : ∀ U ⊆ V, (S₁ ∪ U) ∩ V = U := fun U hU ↦ by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisjV,
          Finset.empty_union, Finset.inter_eq_left.mpr hU]
      rwa [hsimp W₁ h₁', hsimp W₂ h₂'] at hcap
    rw [Finset.sum_congr rfl hsum_S₁, Finset.sum_comm]
  rw [hLHS]; symm
  calc ∑ W ∈ V.powerset.attach, (-1 : ℂ) ^ (V.card - W.1.card) *
          ∑ θ ∈ layerFreqs d (subPrimeSystem ps V W.1 hV (Finset.mem_powerset.mp W.2)) k, g θ
      = ∑ W ∈ V.powerset, (-1 : ℂ) ^ (V.card - W.card) * ∑ W' ∈ W.powerset, F W' := by
        rw [← Finset.sum_attach V.powerset]
        exact Finset.sum_congr rfl fun W _ ↦ by rw [hsub_layer W.1 (Finset.mem_powerset.mp W.2)]
    _ = ∑ W ∈ V.powerset, ∑ W' ∈ V.powerset,
          if W' ⊆ W then (-1 : ℂ) ^ (V.card - W.card) * F W' else 0 := by
        refine Finset.sum_congr rfl fun W hW ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext W'; simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hW), h⟩, fun h ↦ h.2⟩
    _ = ∑ W' ∈ V.powerset,
          (∑ W ∈ V.powerset.filter (fun W ↦ W' ⊆ W),
            (-1 : ℂ) ^ (V.card - W.card)) * F W' := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun W' _ ↦ by rw [← Finset.sum_filter, Finset.sum_mul]
    _ = F V := by
        rw [Finset.sum_eq_single V]
        · have hfilt : V.powerset.filter (fun W ↦ V ⊆ W) = {V} := by
            ext W; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
            exact ⟨fun h ↦ Finset.Subset.antisymm h.1 h.2, fun h ↦ by simp [h]⟩
          rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
        · intro W' hW' hne
          have hW'V : W' ⊆ V := Finset.mem_powerset.mp hW'
          have hne_sdiff : (V \ W').Nonempty := Finset.sdiff_nonempty.mpr fun h ↦
            hne (Finset.Subset.antisymm hW'V h)
          have hsum_alt :
              ∑ W ∈ V.powerset.filter (fun W ↦ W' ⊆ W), (-1 : ℂ) ^ (V.card - W.card) =
              ∑ U ∈ (V \ W').powerset, (-1 : ℂ) ^ U.card := by
            refine Finset.sum_bij (fun W _ ↦ V \ W) ?_ ?_ ?_ ?_
            · intro W hW; rw [Finset.mem_powerset]
              exact Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.mem_filter.mp hW).2
            · intro W₁ h₁ W₂ h₂ hEq
              have s1 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₁).1
              have s2 := Finset.mem_powerset.mp (Finset.mem_filter.mp h₂).1
              rw [← Finset.sdiff_sdiff_eq_self s1, ← Finset.sdiff_sdiff_eq_self s2, hEq]
            · intro U hU
              have hUV : U ⊆ V \ W' := Finset.mem_powerset.mp hU
              refine ⟨V \ U, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.sdiff_subset,
                fun p hp ↦ Finset.mem_sdiff.mpr ⟨hW'V hp,
                  fun hpU ↦ (Finset.mem_sdiff.mp (hUV hpU)).2 hp⟩⟩,
                Finset.sdiff_sdiff_eq_self (hUV.trans Finset.sdiff_subset)⟩
            · intro W hW
              rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1)]
          have hzero : ∑ U ∈ (V \ W').powerset, (-1 : ℂ) ^ U.card = 0 := by
            have h1 := Finset.prod_one_add (f := fun _ : ℕ ↦ (-1 : ℂ)) (V \ W')
            simp only [Finset.prod_const, add_neg_cancel] at h1
            have h0 : (0 : ℂ) ^ (V \ W').card = 0 :=
              zero_pow (Finset.card_pos.mpr hne_sdiff).ne'
            rw [h0] at h1; exact h1.symm
          rw [hsum_alt, hzero, zero_mul]
        · intro h; exact (h (Finset.mem_powerset.mpr Finset.Subset.rfl)).elim

/-! ### 2. Harmonic Weight Sum and `iwSet` Cardinality / LCM Bounds -/

private lemma sum_powersetCard_prod_le {P : Finset ℕ} {a : ℕ → ℝ}
    (ha : ∀ p ∈ P, 0 ≤ a p) (k : ℕ) :
    ∑ V ∈ P.powersetCard k, ∏ p ∈ V, a p ≤ (∑ p ∈ P, a p) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    calc ∑ V ∈ P.powersetCard (k + 1), ∏ p ∈ V, a p
        ≤ ∑ x ∈ P ×ˢ P.powersetCard k, a x.1 * ∏ q ∈ x.2, a q := by
          have hnonneg : ∀ x ∈ P ×ˢ P.powersetCard k, 0 ≤ a x.1 * ∏ q ∈ x.2, a q :=
            fun x hx ↦ mul_nonneg (ha _ (Finset.mem_product.mp hx).1)
              (Finset.prod_nonneg fun q hq ↦
                ha q ((Finset.mem_powersetCard.mp (Finset.mem_product.mp hx).2).1 hq))
          have hmap : ∀ V ∈ P.powersetCard (k + 1),
              ∃ x : ℕ × Finset ℕ, x ∈ P ×ˢ P.powersetCard k ∧
                V = insert x.1 x.2 ∧ x.1 ∉ x.2 := fun V hV ↦ by
            have hne : V.Nonempty :=
              Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hV).2]; omega)
            let m := V.min' hne
            have hmV : m ∈ V := Finset.min'_mem V hne
            refine ⟨(m, V.erase m),
              Finset.mem_product.mpr ⟨(Finset.mem_powersetCard.mp hV).1 hmV,
                Finset.mem_powersetCard.mpr ⟨(Finset.erase_subset m V).trans
                  (Finset.mem_powersetCard.mp hV).1, by
                    rw [Finset.card_erase_of_mem hmV,
                      (Finset.mem_powersetCard.mp hV).2]; omega⟩⟩,
              (Finset.insert_erase hmV).symm, Finset.notMem_erase m V⟩
          choose φ hφ using hmap
          let img : Finset (ℕ × Finset ℕ) :=
            (P.powersetCard (k + 1)).attach.image fun V ↦ φ V.1 V.2
          have hsub : img ⊆ P ×ˢ P.powersetCard k := by
            intro x hx; obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hx; exact (hφ V.1 V.2).1
          calc ∑ V ∈ P.powersetCard (k + 1), ∏ p ∈ V, a p
              = ∑ V ∈ (P.powersetCard (k + 1)).attach,
                  a (φ V.1 V.2).1 * ∏ q ∈ (φ V.1 V.2).2, a q := by
                rw [← Finset.sum_attach (P.powersetCard (k + 1))]
                refine Finset.sum_congr rfl fun V _ ↦ ?_
                have h := hφ V.1 V.2
                conv_lhs => rw [h.2.1]
                rw [Finset.prod_insert h.2.2]
            _ = ∑ x ∈ img, a x.1 * ∏ q ∈ x.2, a q := by
                have hinj : Set.InjOn (fun V : {V // V ∈ P.powersetCard (k + 1)} ↦ φ V.1 V.2)
                    ((P.powersetCard (k + 1)).attach : Set {V // V ∈ P.powersetCard (k + 1)}) :=
                  fun V₁ _ V₂ _ hEq ↦ Subtype.ext <| by
                    dsimp only at hEq
                    rw [(hφ V₁.1 V₁.2).2.1, (hφ V₂.1 V₂.2).2.1, hEq]
                exact (Finset.sum_image
                  (f := fun x : ℕ × Finset ℕ ↦ a x.1 * ∏ q ∈ x.2, a q) hinj).symm
            _ ≤ ∑ x ∈ P ×ˢ P.powersetCard k, a x.1 * ∏ q ∈ x.2, a q :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ hnonneg x hx
      _ = (∑ p ∈ P, a p) * ∑ W ∈ P.powersetCard k, ∏ q ∈ W, a q := by
          rw [Finset.sum_product, Finset.sum_mul]
          exact Finset.sum_congr rfl fun p _ ↦ by
            dsimp only; exact (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ p ∈ P, a p) * (∑ p ∈ P, a p) ^ k :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg ha)

private lemma harmonic_sum_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, ((m : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep : (((N + 1 : ℕ) : ℝ)⁻¹) ≤
          Real.log ((N + 1 : ℕ) : ℝ) - Real.log (N : ℝ) := by
        have hNp : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
        have hN1p : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hNp hN1p)
        rw [Real.log_div hNp.ne' hN1p.ne'] at hlog
        have hdiff : (N : ℝ) / ((N + 1 : ℕ) : ℝ) - 1 = -(((N + 1 : ℕ) : ℝ)⁻¹) := by
          push_cast; field_simp [hN1p.ne']; ring
        linarith
      linarith [ih hNpos]

/-- Harmonic upper bound for the inclusion–exclusion prime weight sum. -/
public theorem sum_disjoint_prime_inv_le {P : Finset ℕ} {N l : ℕ} (hN : 1 ≤ N)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ N) :
    ∑ T ∈ P.powerset.filter (fun T ↦ T.card ≤ l),
      ∑ U ∈ (P \ T).powerset.filter (fun U ↦ T.card + U.card ≤ l),
        ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℝ)⁻¹) ≤
      ((l + 1 : ℕ) : ℝ) * (1 + 2 * (1 + Real.log (N : ℝ))) ^ l := by
  classical
  let LHS_idx := (P.powerset.filter (fun T ↦ T.card ≤ l)).sigma fun T ↦
    (P \ T).powerset.filter (fun U ↦ T.card + U.card ≤ l)
  let RHS_idx := (P.powerset.filter (fun V ↦ V.card ≤ l)).sigma fun V ↦ V.powerset
  have hreidx : ∑ T ∈ P.powerset.filter (fun T ↦ T.card ≤ l),
        ∑ U ∈ (P \ T).powerset.filter (fun U ↦ T.card + U.card ≤ l),
          ∏ p ∈ T ∪ U, (((p - 1 : ℕ) : ℝ)⁻¹) =
      ∑ V ∈ P.powerset.filter (fun V ↦ V.card ≤ l),
        (2 : ℝ) ^ V.card * ∏ p ∈ V, (((p - 1 : ℕ) : ℝ)⁻¹) := by
    have h1 : ∑ x ∈ LHS_idx, ∏ p ∈ x.1 ∪ x.2, (((p - 1 : ℕ) : ℝ)⁻¹) =
        ∑ y ∈ RHS_idx, ∏ p ∈ y.1, (((p - 1 : ℕ) : ℝ)⁻¹) := by
      refine Finset.sum_bij (fun x _ ↦ ⟨x.1 ∪ x.2, x.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨T, U⟩ hx
        simp only [LHS_idx, RHS_idx, Finset.mem_sigma, Finset.mem_filter,
          Finset.mem_powerset] at hx ⊢
        rcases hx with ⟨⟨hTP, _⟩, ⟨hUP, hTU⟩⟩
        have hdisj : Disjoint T U := (Finset.subset_sdiff.mp hUP).2.symm
        exact ⟨⟨Finset.union_subset hTP (hUP.trans Finset.sdiff_subset),
          by rw [Finset.card_union_of_disjoint hdisj]; exact hTU⟩, Finset.subset_union_left⟩
      · rintro ⟨T₁, U₁⟩ h₁ ⟨T₂, U₂⟩ h₂ hEq
        simp only [LHS_idx, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at h₁ h₂
        have hT : T₁ = T₂ := by simpa using congrArg Sigma.snd hEq
        subst hT
        have hU : T₁ ∪ U₁ = T₁ ∪ U₂ := congrArg Sigma.fst hEq
        have d1 : Disjoint T₁ U₁ := (Finset.subset_sdiff.mp h₁.2.1).2.symm
        have d2 : Disjoint T₁ U₂ := (Finset.subset_sdiff.mp h₂.2.1).2.symm
        have hUe := congrArg (· \ T₁) hU
        rw [Finset.union_sdiff_cancel_left d1, Finset.union_sdiff_cancel_left d2] at hUe
        subst hUe; rfl
      · rintro ⟨V, T⟩ hy
        simp only [RHS_idx, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at hy
        refine ⟨⟨T, V \ T⟩, ?_, by simp [Finset.union_sdiff_of_subset hy.2]⟩
        simp only [LHS_idx, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset]
        have hTc : T.card ≤ V.card := Finset.card_le_card hy.2
        refine ⟨⟨hy.2.trans hy.1.1, hTc.trans hy.1.2⟩,
          Finset.sdiff_subset_sdiff hy.1.1 Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hy.2]; omega
      · intro _ _; rfl
    simp only [LHS_idx, RHS_idx, Finset.sum_sigma] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hreidx]
  have hpart : P.powerset.filter (fun V ↦ V.card ≤ l) =
      (Finset.range (l + 1)).biUnion (P.powersetCard) := by
    ext V; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hVP, hVc⟩; exact ⟨V.card, Nat.lt_succ_of_le hVc, hVP, rfl⟩
    · rintro ⟨k, hk, hVP, rfl⟩; exact ⟨hVP, Nat.lt_succ_iff.mp hk⟩
  rw [hpart, Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ by
    change Disjoint (P.powersetCard k₁) (P.powersetCard k₂)
    rw [Finset.disjoint_left]; intro V h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)]
  have hsum_P :
      ∑ p ∈ P, (2 : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹) ≤ 2 * (1 + Real.log (N : ℝ)) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ p ∈ P, (((p - 1 : ℕ) : ℝ)⁻¹)
        = ∑ m ∈ P.image (fun p : ℕ ↦ p - 1), ((m : ℝ)⁻¹) :=
          (Finset.sum_image (f := fun m : ℕ ↦ ((m : ℝ)⁻¹))
            fun p₁ hp₁ p₂ hp₂ hEq ↦ by
              have := (hP p₁ hp₁).1; have := (hP p₂ hp₂).1; omega).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ((m : ℝ)⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
            exact Finset.mem_Icc.mpr ⟨by have := (hP p hp).1; omega,
              by have := (hP p hp).2; omega⟩) (fun _ _ _ ↦ by positivity)
      _ ≤ 1 + Real.log (N : ℝ) := harmonic_sum_le N hN
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ k ∈ Finset.range (l + 1), ∑ V ∈ P.powersetCard k,
          (2 : ℝ) ^ V.card * ∏ p ∈ V, (((p - 1 : ℕ) : ℝ)⁻¹)
      = ∑ k ∈ Finset.range (l + 1), ∑ V ∈ P.powersetCard k,
          ∏ p ∈ V, ((2 : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹)) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ∑ _k ∈ Finset.range (l + 1), (1 + 2 * (1 + Real.log (N : ℝ))) ^ l := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkl : k ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc ∑ V ∈ P.powersetCard k, ∏ p ∈ V, ((2 : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹))
            ≤ (∑ p ∈ P, (2 : ℝ) * (((p - 1 : ℕ) : ℝ)⁻¹)) ^ k :=
              sum_powersetCard_prod_le (fun _ _ ↦ by positivity) k
          _ ≤ (1 + 2 * (1 + Real.log (N : ℝ))) ^ k :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) (by linarith) k
          _ ≤ (1 + 2 * (1 + Real.log (N : ℝ))) ^ l :=
              pow_le_pow_right₀ (by linarith) hkl
    _ = ((l + 1 : ℕ) : ℝ) * (1 + 2 * (1 + Real.log (N : ℝ))) ^ l := by simp

/-- Subexponential cardinality bound for `iwSet d N ρ`. -/
public theorem exists_iwSet_card_bound (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ((iwSet d N ρ).card : ℝ) ≤ Real.exp ((C : ℝ) * (N : ℝ) ^ ρ) := by
  obtain ⟨C_exp, hC_exp_pos, hdenom⟩ := exists_iwSet_denom_bound hρ
  let D := iwMaxLayer ρ
  let Cval : ℝ := (D : ℝ) + 1 + (D : ℝ) / ρ + (d : ℝ) * (C_exp : ℝ)
  have hC_pos : 0 < Cval := by positivity
  refine ⟨⟨Cval, hC_pos.le⟩, hC_pos, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNρ_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ ρ := Real.one_le_rpow hNge1 hρ.le
  have hcard_u : ∀ Q : ℕ, (unitFracSet d Q).card ≤ Q ^ d := fun Q ↦
    (Finset.card_image_le).trans (by simp [Fintype.card_piFinset])
  have hLP_card : (largePrimes N ρ).card ≤ N := by
    calc (largePrimes N ρ).card
        ≤ (Finset.Icc (iwCutoff N ρ + 1) N).card := Finset.card_filter_le _ _
      _ ≤ (Finset.Icc 1 N).card := Finset.card_le_card (Finset.Icc_subset_Icc (by omega) le_rfl)
      _ = N := by simp
  have hlayer : ∀ k ∈ Finset.range (D + 1),
      ((iwLayer d N ρ k).card : ℝ) ≤
        ((N : ℝ) ^ D) * Real.exp ((d : ℝ) * (C_exp : ℝ) * (N : ℝ) ^ ρ) := fun k hk ↦ by
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc ((iwLayer d N ρ k).card : ℝ)
        ≤ ∑ S ∈ (largePrimes N ρ).powersetCard k,
            ((blockFreqs d (iwPrimeSystem N ρ) S).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _S ∈ (largePrimes N ρ).powersetCard k,
            Real.exp ((d : ℝ) * (C_exp : ℝ) * (N : ℝ) ^ ρ) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hSP := (Finset.mem_powersetCard.mp hS).1
          have hSc := (Finset.mem_powersetCard.mp hS).2
          have hle1 : ((blockFreqs d (iwPrimeSystem N ρ) S).card : ℝ) ≤
              (((iwPrimeSystem N ρ).blockMod S : ℝ)) ^ d := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (hcard_u _)
          calc ((blockFreqs d (iwPrimeSystem N ρ) S).card : ℝ)
              ≤ (((iwPrimeSystem N ρ).blockMod S : ℝ)) ^ d := hle1
            _ ≤ (Real.exp ((C_exp : ℝ) * (N : ℝ) ^ ρ)) ^ d :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (hdenom N hN S hSP (hSc ▸ hkD)) d
            _ = Real.exp ((d : ℝ) * (C_exp : ℝ) * (N : ℝ) ^ ρ) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
      _ = (((largePrimes N ρ).powersetCard k).card : ℝ) *
            Real.exp ((d : ℝ) * (C_exp : ℝ) * (N : ℝ) ^ ρ) := by simp
      _ ≤ ((N : ℝ) ^ D) * Real.exp ((d : ℝ) * (C_exp : ℝ) * (N : ℝ) ^ ρ) := by
          gcongr
          have hpc : (((largePrimes N ρ).powersetCard k).card : ℝ) ≤
              ((largePrimes N ρ).card : ℝ) ^ k := by
            simpa using sum_powersetCard_prod_le (P := largePrimes N ρ)
              (a := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) k
          calc (((largePrimes N ρ).powersetCard k).card : ℝ)
              ≤ ((largePrimes N ρ).card : ℝ) ^ k := hpc
            _ ≤ (N : ℝ) ^ k :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hLP_card) k
            _ ≤ (N : ℝ) ^ D := pow_le_pow_right₀ hNge1 hkD
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ ρ / ρ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hNpos ρ)
    rw [Real.log_rpow hNpos] at h1; rw [le_div_iff₀ hρ]; linarith
  have hND_exp : (N : ℝ) ^ D ≤ Real.exp (((D : ℝ) / ρ) * (N : ℝ) ^ ρ) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log (N : ℝ) * (D : ℝ) ≤ ((N : ℝ) ^ ρ / ρ) * (D : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_le (Nat.cast_nonneg _)
      _ = ((D : ℝ) / ρ) * (N : ℝ) ^ ρ := by ring
  have hD1_exp : ((D : ℝ) + 1) ≤ Real.exp (((D : ℝ) + 1) * (N : ℝ) ^ ρ) := by
    calc (D : ℝ) + 1 ≤ ((D : ℝ) + 1) * (N : ℝ) ^ ρ :=
          le_mul_of_one_le_right (by positivity) hNρ_ge1
      _ ≤ Real.exp (((D : ℝ) + 1) * (N : ℝ) ^ ρ) := by
          linarith [Real.add_one_le_exp (((D : ℝ) + 1) * (N : ℝ) ^ ρ)]
  calc ((iwSet d N ρ).card : ℝ)
      ≤ ∑ k ∈ Finset.range (D + 1), ((iwLayer d N ρ k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (D + 1),
          ((N : ℝ) ^ D) * Real.exp ((d : ℝ) * (C_exp : ℝ) * (N : ℝ) ^ ρ) :=
        Finset.sum_le_sum hlayer
    _ = ((D : ℝ) + 1) * ((N : ℝ) ^ D) *
          Real.exp ((d : ℝ) * (C_exp : ℝ) * (N : ℝ) ^ ρ) := by simp [mul_assoc]
    _ ≤ Real.exp (((D : ℝ) + 1) * (N : ℝ) ^ ρ) *
          Real.exp (((D : ℝ) / ρ) * (N : ℝ) ^ ρ) *
          Real.exp ((d : ℝ) * (C_exp : ℝ) * (N : ℝ) ^ ρ) := by gcongr
    _ = Real.exp (Cval * (N : ℝ) ^ ρ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [Cval]; ring

/-- Positive and exponential upper bound for the common denominator `(iwSet d N ρ).lcm qDen`. -/
public theorem exists_iwSet_lcm_qDen_bound (d : ℕ) {ρ : ℝ} (_hρ : 0 < ρ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      0 < (iwSet d N ρ).lcm qDen ∧
      (((iwSet d N ρ).lcm qDen : ℕ) : ℝ) ≤
        Real.exp ((C : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ))) := by
  refine ⟨2, by norm_num, fun N hN ↦ ?_⟩
  let ps := iwPrimeSystem N ρ
  let MN := ps.blockMod (largePrimes N ρ)
  have hMN_pos : 0 < MN := ps.blockMod_pos Finset.Subset.rfl
  have hlcm_pos : 0 < (iwSet d N ρ).lcm qDen := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    obtain ⟨θ, _, hθ0⟩ := Finset.lcm_eq_zero_iff.mp h0
    exact (qDen_pos θ).ne' hθ0
  have hlcm_dvd : (iwSet d N ρ).lcm qDen ∣ MN := by
    refine Finset.lcm_dvd fun θ hθ ↦ ?_
    obtain ⟨k, _, hθk⟩ := Finset.mem_biUnion.mp hθ
    obtain ⟨S, hS, hθS⟩ := Finset.mem_biUnion.mp hθk
    have hSP : S ⊆ largePrimes N ρ := (Finset.mem_powersetCard.mp hS).1
    have hθu : θ ∈ unitFracSet d (ps.blockMod S) := (Finset.mem_filter.mp hθS).1
    exact (qDen_dvd_of_forall_dvd fun i ↦
      ((mem_unitFracSet (ps.blockMod_pos hSP)).mp hθu i).2.2).trans
        (ps.blockMod_dvd_of_subset hSP)
  refine ⟨hlcm_pos, ?_⟩
  have hsmall_le : smallPrimeMod N ρ ≤ N ^ N := by
    let S0 := (Finset.Icc 1 (iwCutoff N ρ)).filter Nat.Prime
    have hfilt : smallPrimeMod N ρ = ∏ p ∈ S0.filter (· ≤ N), p ^ Nat.log p N := by
      change ∏ p ∈ S0, p ^ Nat.log p N = _
      rw [← Finset.prod_filter_mul_prod_filter_not S0 (· ≤ N)]
      have h1 : ∏ p ∈ S0.filter (fun p ↦ ¬ p ≤ N), p ^ Nat.log p N = 1 :=
        Finset.prod_eq_one fun p hp ↦ by
          have hgt : N < p := by have := (Finset.mem_filter.mp hp).2; omega
          rw [Nat.log_eq_zero_iff.mpr (Or.inl hgt), pow_zero]
      rw [h1, mul_one]
    have hcard : (S0.filter (· ≤ N)).card ≤ N := by
      calc (S0.filter (· ≤ N)).card ≤ (Finset.Icc 1 N).card := Finset.card_le_card fun p hp ↦
            Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp
              (Finset.mem_filter.mp hp).1).1).1, (Finset.mem_filter.mp hp).2⟩
        _ = N := by simp
    rw [hfilt]
    calc ∏ p ∈ S0.filter (· ≤ N), p ^ Nat.log p N
        ≤ ∏ _p ∈ S0.filter (· ≤ N), N := Finset.prod_le_prod fun p _ ↦
          Nat.pow_log_le_self p (by omega)
      _ = N ^ (S0.filter (· ≤ N)).card := by rw [Finset.prod_const]
      _ ≤ N ^ N := Nat.pow_le_pow_right hN hcard
  have hlarge_le : ∏ p ∈ largePrimes N ρ, primePowMod N p ≤ N ^ N := by
    have hcard : (largePrimes N ρ).card ≤ N := by
      calc (largePrimes N ρ).card ≤ (Finset.Icc 1 N).card :=
            Finset.card_le_card fun p hp ↦ by
              have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
              exact Finset.mem_Icc.mpr ⟨by omega, hI.2⟩
        _ = N := by simp
    calc ∏ p ∈ largePrimes N ρ, primePowMod N p
        ≤ ∏ _p ∈ largePrimes N ρ, N := Finset.prod_le_prod fun p hp ↦ by
          have hpN : p ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          change p ^ max 1 (Nat.log p N) ≤ N
          rcases le_total 1 (Nat.log p N) with h1 | h1
          · rw [max_eq_right h1]; exact Nat.pow_log_le_self p (by omega)
          · rw [max_eq_left h1, pow_one]; exact hpN
      _ = N ^ (largePrimes N ρ).card := by rw [Finset.prod_const]
      _ ≤ N ^ N := Nat.pow_le_pow_right hN hcard
  have hMN_le : MN ≤ N ^ (2 * N) := by
    calc MN = smallPrimeMod N ρ * ∏ p ∈ largePrimes N ρ, primePowMod N p := rfl
      _ ≤ N ^ N * N ^ N := Nat.mul_le_mul hsmall_le hlarge_le
      _ = N ^ (2 * N) := by rw [← pow_add, two_mul]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (((iwSet d N ρ).lcm qDen : ℕ) : ℝ) ≤ (MN : ℝ) :=
        by exact_mod_cast Nat.le_of_dvd hMN_pos hlcm_dvd
    _ ≤ (N : ℝ) ^ (2 * N) := by exact_mod_cast hMN_le
    _ = Real.exp ((2 : ℝ) * (N : ℝ) * Real.log (N : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hNpos]; congr 1; push_cast; ring
    _ ≤ Real.exp (((2 : ℝ≥0) : ℝ) * (N : ℝ) * (1 + Real.log (N : ℝ))) := by
        refine Real.exp_le_exp.mpr ?_; norm_num; nlinarith

end MeasureTheory.PrimeGaussSplit
