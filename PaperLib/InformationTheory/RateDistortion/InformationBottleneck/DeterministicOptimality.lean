module

public import PaperLib.InformationTheory.RateDistortion.InformationBottleneck.CoarseGraining

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Convexity and Deterministic Optimality for Side-Information Information Bottleneck

Convexity of the side-information Information Bottleneck objective $I_{p_K}(X; T \mid S)$ in the
stochastic encoder kernel $K : Y \to \mathcal{P}(T)$ and attainment of the maximum by a
deterministic encoder $Q : Y \to T$ in both natural units and base-$2$ bits.

## Main declarations

- `PaperLib.InformationTheory.stochEncoderJointPMF`,
  `PaperLib.InformationTheory.stochEncoderJointPMF_def`,
  `PaperLib.InformationTheory.stochEncoderJointPMF_apply`,
  `PaperLib.InformationTheory.stochEncoderJointPMF_pure`,
  `PaperLib.InformationTheory.stochEncoderCondMutualInfo`,
  `PaperLib.InformationTheory.stochEncoderCondMutualInfo_def`,
  `PaperLib.InformationTheory.stochEncoderCondMutualInfo_pure`,
  `PaperLib.InformationTheory.stochEncoderCondMutualInfo_nonneg`,
  `PaperLib.InformationTheory.stochEncoderCondMutualInfoBase2`,
  `PaperLib.InformationTheory.stochEncoderCondMutualInfoBase2_def`,
  `PaperLib.InformationTheory.stochEncoderCondMutualInfo_convex`,
  `PaperLib.InformationTheory.stochEncoderCondMutualInfoBase2_convex`,
  `PaperLib.InformationTheory.exists_deterministic_encoder_maximizing`,
  `PaperLib.InformationTheory.exists_deterministic_encoder_maximizing_base2`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace PaperLib.InformationTheory

section DeterministicEncoderOptimality

private lemma map_prod_map_apply {X T' T S : Type*} [Finite X] [Fintype T'] [Finite S]
    [DecidableEq T] (P : PMF (X × T' × S)) (f : T' → T) (x : X) (t : T) (s : S) :
    P.map (Prod.map id (Prod.map f id)) (x, t, s) =
      ∑ t' : T', if f t' = t then P (x, t', s) else 0 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype S := Fintype.ofFinite S
  rw [PMF.map_apply, tsum_fintype]; simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x _ (by simp), Finset.sum_comm, Finset.sum_eq_single s _ (by simp)]
  · refine Finset.sum_congr rfl fun t' _ ↦ ?_
    by_cases ht : f t' = t
    · simp [Prod.map, ht]
    · simp [Prod.map, ht, Ne.symm ht]
  · intro s' _ hs'; exact Finset.sum_eq_zero fun t' _ ↦ by simp [Prod.map, Ne.symm hs']
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun t' _ ↦
      Finset.sum_eq_zero fun s' _ ↦ by simp [Prod.map, Ne.symm hx']

private def kernelJointMass {X Y T S : Type*} [Fintype Y]
    (P : PMF (X × Y × S)) (k : Y → T → ℝ) (x : X) (t : T) (s : S) : ℝ :=
  ∑ y : Y, (P (x, y, s)).toReal * k y t

private def kernelMargTSMass {X Y T S : Type*} [Fintype Y]
    (P : PMF (X × Y × S)) (k : Y → T → ℝ) (t : T) (s : S) : ℝ :=
  ∑ y : Y, (P.map Prod.snd (y, s)).toReal * k y t

private def kernelRefDenom {X Y T S : Type*} [Fintype Y]
    (P : PMF (X × Y × S)) (k : Y → T → ℝ) (x : X) (t : T) (s : S) : ℝ :=
  ((P.map (fun z : X × Y × S ↦ (z.1, z.2.2)) (x, s)).toReal /
    (P.map (Prod.snd ∘ Prod.snd) s).toReal) * kernelMargTSMass P k t s

private def kernelCondMutualInfo {X Y T S : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype S]
    (P : PMF (X × Y × S)) (k : Y → T → ℝ) : ℝ :=
  ∑ s : S, ∑ x : X, ∑ t : T,
    kernelRefDenom P k x t s * klFun (kernelJointMass P k x t s / kernelRefDenom P k x t s)

private lemma kernelJointMass_smul_add {X Y T S : Type*} [Fintype Y]
    (P : PMF (X × Y × S)) (a b : ℝ) (k₁ k₂ : Y → T → ℝ) (x : X) (t : T) (s : S) :
    kernelJointMass P (a • k₁ + b • k₂) x t s =
      a * kernelJointMass P k₁ x t s + b * kernelJointMass P k₂ x t s := by
  simp only [kernelJointMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma kernelRefDenom_smul_add {X Y T S : Type*} [Fintype Y]
    (P : PMF (X × Y × S)) (a b : ℝ) (k₁ k₂ : Y → T → ℝ) (x : X) (t : T) (s : S) :
    kernelRefDenom P (a • k₁ + b • k₂) x t s =
      a * kernelRefDenom P k₁ x t s + b * kernelRefDenom P k₂ x t s := by
  have hTS : kernelMargTSMass P (a • k₁ + b • k₂) t s =
      a * kernelMargTSMass P k₁ t s + b * kernelMargTSMass P k₂ t s := by
    simp only [kernelMargTSMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  dsimp only [kernelRefDenom]; rw [hTS]; ring

private lemma pmf_apply_le_map_snd {X Y : Type*} [Finite X] [Finite Y]
    (P : PMF (X × Y)) (x : X) (y : Y) : P (x, y) ≤ P.map Prod.snd y := by
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  rw [PMF.map_snd_apply_fintype]
  exact Finset.single_le_sum (f := fun x' : X ↦ P (x', y)) (fun _ _ ↦ by positivity)
    (Finset.mem_univ x)

private lemma kernelJointMass_eq_zero_of_refDenom_eq_zero {X Y T S : Type*} [Finite X] [Fintype Y]
    [Finite S] (P : PMF (X × Y × S)) {k : Y → T → ℝ} (hk : ∀ y t, 0 ≤ k y t)
    {x : X} {t : T} {s : S} (hden : kernelRefDenom P k x t s = 0) :
    kernelJointMass P k x t s = 0 := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype S := Fintype.ofFinite S
  dsimp only [kernelRefDenom] at hden; rw [mul_eq_zero, div_eq_zero_iff] at hden
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  have hP_le_XS : P (x, y, s) ≤ P.map (fun z : X × Y × S ↦ (z.1, z.2.2)) (x, s) := by
    rw [PMF.map_apply]
    exact Summable.le_tsum CompleteLattice.summable (x, y, s)
      (fun _ _ ↦ by positivity) |>.trans' (by simp)
  have hXS_le_S : P.map (fun z : X × Y × S ↦ (z.1, z.2.2)) (x, s) ≤
      P.map (Prod.snd ∘ Prod.snd) s := by
    simp only [PMF.map_apply]
    exact Summable.tsum_le_tsum (fun z ↦ by
      by_cases h1 : (x, s) = (z.1, z.2.2) <;> by_cases h2 : s = z.2.2 <;> simp_all)
      CompleteLattice.summable CompleteLattice.summable
  rcases hden with (hXS | hS) | hTS
  · rw [le_antisymm ((ENNReal.toReal_mono ((P.map _).apply_ne_top _) hP_le_XS).trans_eq hXS)
      ENNReal.toReal_nonneg, zero_mul]
  · rw [le_antisymm ((ENNReal.toReal_mono ((P.map _).apply_ne_top _)
      (hP_le_XS.trans hXS_le_S)).trans_eq hS) ENNReal.toReal_nonneg, zero_mul]
  · rcases mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun y' _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hk y' t)).1 hTS y (Finset.mem_univ y)) with hYS | hky
    · rw [le_antisymm ((ENNReal.toReal_mono ((P.map Prod.snd).apply_ne_top _)
        (pmf_apply_le_map_snd P x (y, s))).trans_eq hYS) ENNReal.toReal_nonneg, zero_mul]
    · rw [hky, mul_zero]

private lemma kernelCondMutualInfo_convexOn {X Y T S : Type*}
    [Fintype X] [Fintype Y] [Fintype T] [Fintype S] (P : PMF (X × Y × S)) :
    ConvexOn ℝ {k : Y → T → ℝ | ∀ y t, 0 ≤ k y t} (kernelCondMutualInfo P) := by
  refine ⟨fun k₁ hk₁ k₂ hk₂ a b ha hb _ y t ↦
      add_nonneg (mul_nonneg ha (hk₁ y t)) (mul_nonneg hb (hk₂ y t)),
    fun k₁ hk₁ k₂ hk₂ a b ha hb hab ↦ ?_⟩
  simp only [kernelCondMutualInfo, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun t _ ↦ ?_
  rw [kernelJointMass_smul_add, kernelRefDenom_smul_add]
  set q₁ := kernelJointMass P k₁ x t s; set q₂ := kernelJointMass P k₂ x t s
  set d₁ := kernelRefDenom P k₁ x t s; set d₂ := kernelRefDenom P k₂ x t s
  have hq₁_nn : 0 ≤ q₁ := Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk₁ y t)
  have hq₂_nn : 0 ≤ q₂ := Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk₂ y t)
  have hd₁_nn : 0 ≤ d₁ := mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk₁ y t))
  have hd₂_nn : 0 ≤ d₂ := mul_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk₂ y t))
  rcases ha.eq_or_lt with rfl | ha_pos; · simp [show b = 1 by linarith]
  rcases hb.eq_or_lt with rfl | hb_pos; · simp [show a = 1 by linarith]
  rcases hd₁_nn.eq_or_lt with hd₁0 | hd₁_pos <;> rcases hd₂_nn.eq_or_lt with hd₂0 | hd₂_pos
  · have hq₁0 : q₁ = 0 := kernelJointMass_eq_zero_of_refDenom_eq_zero P hk₁ hd₁0.symm
    have hq₂0 : q₂ = 0 := kernelJointMass_eq_zero_of_refDenom_eq_zero P hk₂ hd₂0.symm
    simp [← hd₁0, ← hd₂0, hq₁0, hq₂0]
  · have hq₁0 : q₁ = 0 := kernelJointMass_eq_zero_of_refDenom_eq_zero P hk₁ hd₁0.symm
    simp only [← hd₁0, hq₁0, zero_mul, mul_zero, zero_add]
    rw [show (b * q₂) / (b * d₂) = q₂ / d₂ from mul_div_mul_left q₂ d₂ hb_pos.ne', mul_assoc]
  · have hq₂0 : q₂ = 0 := kernelJointMass_eq_zero_of_refDenom_eq_zero P hk₂ hd₂0.symm
    simp only [← hd₂0, hq₂0, zero_mul, mul_zero, add_zero]
    rw [show (a * q₁) / (a * d₁) = q₁ / d₁ from mul_div_mul_left q₁ d₁ ha_pos.ne', mul_assoc]
  · have hpersp := mul_klFun_div_add_le (mul_nonneg ha_pos.le hq₁_nn)
      (mul_nonneg hb_pos.le hq₂_nn) (mul_pos ha_pos hd₁_pos) (mul_pos hb_pos hd₂_pos)
    rw [mul_div_mul_left _ _ ha_pos.ne', mul_div_mul_left _ _ hb_pos.ne'] at hpersp; linarith

variable {X Y T S : Type*} [Fintype X] [Fintype Y] [Fintype T] [Fintype S]

/-- Induced joint probability mass function on `X × T × S` from a source distribution
`P : PMF (X × Y × S)` and a stochastic encoder kernel `K : Y → PMF T`, given by
$p_K(x, t, s) = \sum_{y \in Y} P(x, y, s) K(y)(t)$. -/
def stochEncoderJointPMF (P : PMF (X × Y × S)) (K : Y → PMF T) : PMF (X × T × S) :=
  PMF.ofFintype (fun z : X × T × S ↦ ∑ y : Y, P (z.1, y, z.2.2) * K y z.2.1) (by
    simp only [Fintype.sum_prod_type]
    calc (∑ x : X, ∑ t : T, ∑ s : S, ∑ y : Y, P (x, y, s) * K y t)
        = ∑ x : X, ∑ s : S, ∑ y : Y, P (x, y, s) * ∑ t : T, K y t := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum Finset.univ (K y) _).symm
      _ = ∑ x : X, ∑ s : S, ∑ y : Y, P (x, y, s) := Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun y _ ↦ by
            have hK : ∑ t : T, K y t = 1 := by simpa [tsum_fintype] using (K y).tsum_coe
            rw [hK, mul_one]
      _ = ∑ x : X, ∑ y : Y, ∑ s : S, P (x, y, s) := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z : X × Y × S, P z := by simp only [Fintype.sum_prod_type]
      _ = 1 := by simpa [tsum_fintype] using P.tsum_coe)

/-- Definitional unfolding of `stochEncoderJointPMF`. -/
lemma stochEncoderJointPMF_def (P : PMF (X × Y × S)) (K : Y → PMF T) :
    stochEncoderJointPMF P K =
      PMF.ofFintype (fun z : X × T × S ↦ ∑ y : Y, P (z.1, y, z.2.2) * K y z.2.1) (by
        simp only [Fintype.sum_prod_type]
        calc (∑ x : X, ∑ t : T, ∑ s : S, ∑ y : Y, P (x, y, s) * K y t)
            = ∑ x : X, ∑ s : S, ∑ y : Y, P (x, y, s) * ∑ t : T, K y t := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum Finset.univ (K y) _).symm
          _ = ∑ x : X, ∑ s : S, ∑ y : Y, P (x, y, s) := Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun y _ ↦ by
                have hK : ∑ t : T, K y t = 1 := by simpa [tsum_fintype] using (K y).tsum_coe
                rw [hK, mul_one]
          _ = ∑ x : X, ∑ y : Y, ∑ s : S, P (x, y, s) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ z : X × Y × S, P z := by simp only [Fintype.sum_prod_type]
          _ = 1 := by simpa [tsum_fintype] using P.tsum_coe) := by rfl

/-- Pointwise evaluation of `stochEncoderJointPMF P K`. -/
@[simp, grind =]
theorem stochEncoderJointPMF_apply (P : PMF (X × Y × S)) (K : Y → PMF T) (x : X) (t : T) (s : S) :
    stochEncoderJointPMF P K (x, t, s) = ∑ y : Y, P (x, y, s) * K y t := by
  rw [stochEncoderJointPMF_def, PMF.ofFintype_apply]

/-- On a deterministic encoder `fun y ↦ PMF.pure (Q y)`, `stochEncoderJointPMF` equals the
deterministic pushforward `P.map (Prod.map id (Prod.map Q id))`. -/
@[simp]
theorem stochEncoderJointPMF_pure (P : PMF (X × Y × S)) (Q : Y → T) :
    stochEncoderJointPMF P (fun y ↦ PMF.pure (Q y)) = P.map (Prod.map id (Prod.map Q id)) := by
  classical
  ext ⟨x, t, s⟩; rw [stochEncoderJointPMF_apply, map_prod_map_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : Q y = t
  · simp [PMF.pure_apply, hy]
  · simp [PMF.pure_apply, hy, Ne.symm hy]

/-- Conditional mutual information $I_{p_K,\mathbb{R}}(X; T \mid S)$ of a stochastic encoder
`K : Y → PMF T` on `P : PMF (X × Y × S)`. -/
def stochEncoderCondMutualInfo [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace S]
    (P : PMF (X × Y × S)) (K : Y → PMF T) : ℝ :=
  condMutualInfoRVReal Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd)
    (stochEncoderJointPMF P K).toMeasure

/-- Definitional unfolding of `stochEncoderCondMutualInfo`. -/
lemma stochEncoderCondMutualInfo_def [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace S]
    (P : PMF (X × Y × S)) (K : Y → PMF T) :
    stochEncoderCondMutualInfo P K =
      condMutualInfoRVReal Prod.fst (Prod.fst ∘ Prod.snd) (Prod.snd ∘ Prod.snd)
        (stochEncoderJointPMF P K).toMeasure := by rfl

/-- Evaluation of `stochEncoderCondMutualInfo` on a deterministic encoder
`fun y ↦ PMF.pure (Q y)`. -/
@[simp]
theorem stochEncoderCondMutualInfo_pure [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : PMF (X × Y × S)) (Q : Y → T) :
    stochEncoderCondMutualInfo P (fun y ↦ PMF.pure (Q y)) =
      condMutualInfoRVReal Prod.fst (Q ∘ Prod.fst ∘ Prod.snd)
        (Prod.snd ∘ Prod.snd) P.toMeasure := by
  have hf : Measurable (Prod.map (id : X → X) (Prod.map Q (id : S → S))) :=
    Measurable.of_discrete
  rw [stochEncoderCondMutualInfo_def, stochEncoderJointPMF_pure, condMutualInfoRVReal_def,
    condMutualInfoRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def]
  simp_rw [← PMF.toMeasure_map _ P hf, Measure.map_map Measurable.of_discrete hf]
  rfl

/-- Nonnegativity of `stochEncoderCondMutualInfo P K`. -/
theorem stochEncoderCondMutualInfo_nonneg
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : PMF (X × Y × S)) (K : Y → PMF T) : 0 ≤ stochEncoderCondMutualInfo P K :=
  condMutualInfoRVReal_nonneg measurable_fst.aemeasurable
    (measurable_fst.comp measurable_snd).aemeasurable
    (measurable_snd.comp measurable_snd).aemeasurable

/-- Base-2 conditional mutual information $I_{p_K,2}(X; T \mid S)$ of a stochastic encoder
`K : Y → PMF T` on `P : PMF (X × Y × S)`. -/
def stochEncoderCondMutualInfoBase2 [MeasurableSpace X] [MeasurableSpace T] [MeasurableSpace S]
    (P : PMF (X × Y × S)) (K : Y → PMF T) : ℝ :=
  stochEncoderCondMutualInfo P K / Real.log 2

/-- Definitional unfolding of `stochEncoderCondMutualInfoBase2`. -/
lemma stochEncoderCondMutualInfoBase2_def [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace S] (P : PMF (X × Y × S)) (K : Y → PMF T) :
    stochEncoderCondMutualInfoBase2 P K = stochEncoderCondMutualInfo P K / Real.log 2 := by rfl

private lemma stochEncoderJointPMF_map_xs (P : PMF (X × Y × S)) (K : Y → PMF T) :
    (stochEncoderJointPMF P K).map (fun z : X × T × S ↦ (z.1, z.2.2)) =
      P.map (fun z : X × Y × S ↦ (z.1, z.2.2)) := by
  classical
  ext ⟨x, s⟩; rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x _ (by simp), Finset.sum_comm, Finset.sum_eq_single s _ (by simp),
    Finset.sum_eq_single x _ (by simp), Finset.sum_comm, Finset.sum_eq_single s _ (by simp)]
  · simp only [↓reduceIte, stochEncoderJointPMF_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hK : ∑ b : T, K y b = 1 := by simpa [tsum_fintype] using (K y).tsum_coe
    rw [← Finset.mul_sum, hK, mul_one]
  · intro s' _ hs'; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hs']
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun s' _ ↦ by simp [Ne.symm hx']
  · intro s' _ hs'; exact Finset.sum_eq_zero fun t _ ↦ by simp [Ne.symm hs']
  · intro x' _ hx'
    exact Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s' _ ↦ by simp [Ne.symm hx']

private lemma stochEncoderCondMutualInfo_eq_kernelCondMutualInfo
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : PMF (X × Y × S)) (K : Y → PMF T) :
    stochEncoderCondMutualInfo P K =
      kernelCondMutualInfo P (fun y t ↦ (K y t).toReal) := by
  classical
  let R := stochEncoderJointPMF P K; let k : Y → T → ℝ := fun y t ↦ (K y t).toReal
  have hk_nn : ∀ y t, 0 ≤ k y t := fun _ _ ↦ ENNReal.toReal_nonneg
  let P_XS : PMF (X × S) := P.map (fun z : X × Y × S ↦ (z.1, z.2.2))
  have hP_XS_snd : P_XS.map Prod.snd = P.map (Prod.snd ∘ Prod.snd) := by
    dsimp [P_XS]; rw [PMF.map_comp]; rfl
  have hsub_ent : stochEncoderCondMutualInfo P K =
      condEntropyReal P_XS.toMeasure - condEntropyReal R.toMeasure := by
    let _ : MeasurableSpace Y := ⊤
    rw [stochEncoderCondMutualInfo_def, condMutualInfoRVReal_eq_cond_sub measurable_fst.aemeasurable
        (measurable_fst.comp measurable_snd).aemeasurable
        (measurable_snd.comp measurable_snd).aemeasurable,
      show condEntropyRVReal Prod.fst (Prod.snd ∘ Prod.snd) R.toMeasure =
        condEntropyReal P_XS.toMeasure by
        rw [condEntropyRVReal_def]
        have hmap : Measure.map (fun ω : X × T × S ↦ (Prod.fst ω, (Prod.snd ∘ Prod.snd) ω))
            R.toMeasure = P_XS.toMeasure := by
          rw [PMF.toMeasure_map _ R Measurable.of_discrete]
          exact congrArg PMF.toMeasure (stochEncoderJointPMF_map_xs P K)
        rw [hmap],
      show condEntropyRVReal Prod.fst
          (fun ω : X × T × S ↦ ((Prod.fst ∘ Prod.snd) ω, (Prod.snd ∘ Prod.snd) ω))
          R.toMeasure = condEntropyReal R.toMeasure by
        rw [condEntropyRVReal_def]; congr 1
        have hid : (fun ω : X × T × S ↦
            (Prod.fst ω, ((Prod.fst ∘ Prod.snd) ω, (Prod.snd ∘ Prod.snd) ω))) = id := by
          ext ⟨x, t, s⟩ <;> rfl
        rw [hid, Measure.map_id]]
  have hR_apply :
      ∀ x t s, R.toMeasure.real {(x, t, s)} = kernelJointMass P k x t s := fun x t s ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      stochEncoderJointPMF_apply, ENNReal.toReal_sum fun y _ ↦
        ENNReal.mul_ne_top (P.apply_ne_top _) ((K y).apply_ne_top _)]
    simp [kernelJointMass, k]
  have hR_snd : ∀ t s, R.toMeasure.snd.real {(t, s)} = kernelMargTSMass P k t s := fun t s ↦ by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd R measurable_snd, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_snd_apply_fintype]
    dsimp only [R]; simp_rw [stochEncoderJointPMF_apply]
    rw [Finset.sum_comm, ENNReal.toReal_sum fun y _ ↦
      ENNReal.sum_ne_top.2 fun x _ ↦ ENNReal.mul_ne_top (P.apply_ne_top _) ((K y).apply_ne_top _)]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [← Finset.sum_mul, ENNReal.toReal_mul, PMF.map_snd_apply_fintype]
  rw [hsub_ent, condEntropyReal_def, condEntropyReal_def, Measure.snd,
    PMF.toMeasure_map Prod.snd P_XS measurable_snd, hP_XS_snd]
  simp_rw [Fintype.sum_prod_type, hR_snd, hR_apply, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  set pS := (P.map (Prod.snd ∘ Prod.snd) s).toReal; let pXS : X → ℝ := fun x ↦ (P_XS (x, s)).toReal
  have hrow : ∀ x : X, (∑ t : T, kernelJointMass P k x t s) = pXS x := fun x ↦ by
    simp_rw [kernelJointMass]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun y _ ↦ by
      have hK : ∑ t : T, (K y t).toReal = 1 := (K y).sum_toReal_eq_one
      rw [← Finset.mul_sum, hK, mul_one], ← ENNReal.toReal_sum fun y _ ↦ P.apply_ne_top _]
    dsimp [pXS, P_XS]; rw [PMF.map_apply, tsum_fintype]; simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x _ (by simp)]
    · rw [Finset.sum_comm, Finset.sum_eq_single s _ (by simp)]
      · simp
      · intro s' _ hs'; exact Finset.sum_eq_zero fun y _ ↦ by simp [Ne.symm hs']
    · intro x' _ hx'
      exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun s' _ ↦ by simp [Ne.symm hx']
  have hcol : ∀ t : T, (∑ x : X, kernelJointMass P k x t s) = kernelMargTSMass P k t s := fun t ↦ by
    simp_rw [kernelJointMass, kernelMargTSMass]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ by
      rw [← Finset.sum_mul, PMF.map_snd_apply_fintype,
        ENNReal.toReal_sum fun x _ ↦ P.apply_ne_top _]
  have hsum_XS : (∑ x : X, pXS x) = pS := by
    dsimp [pXS, pS]
    rw [← ENNReal.toReal_sum fun x _ ↦ P_XS.apply_ne_top _, ← PMF.map_snd_apply_fintype, hP_XS_snd]
  have hsum_TS : (∑ t : T, kernelMargTSMass P k t s) = pS := by
    simp_rw [← hcol]; rw [Finset.sum_comm]; simp_rw [hrow, hsum_XS]
  have hdiff_zero :
      (∑ x : X, ∑ t : T, (kernelRefDenom P k x t s - kernelJointMass P k x t s)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]; rw [Finset.sum_comm]
    have hden_sum : (∑ t : T, ∑ x : X, kernelRefDenom P k x t s) = pS := by
      by_cases hpS : pS = 0
      · simp only [kernelRefDenom]
        change (∑ t : T, ∑ x : X, ((P_XS (x, s)).toReal / pS) * kernelMargTSMass P k t s) = pS
        rw [hpS]; simp
      · refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans hsum_TS
        simp_rw [kernelRefDenom, ← Finset.sum_mul, ← Finset.sum_div]
        change (∑ x : X, pXS x) / pS * kernelMargTSMass P k t s = kernelMargTSMass P k t s
        rw [hsum_XS, div_self hpS, one_mul]
    rw [hden_sum, Finset.sum_comm]; simp_rw [hcol, hsum_TS, sub_self]
  have hcomb : (∑ x : X, ∑ t : T, kernelJointMass P k x t s * Real.log (pS / pXS x)) -
      (∑ x : X, ∑ t : T, kernelJointMass P k x t s *
        Real.log (kernelMargTSMass P k t s / kernelJointMass P k x t s)) -
      (∑ x : X, ∑ t : T, kernelRefDenom P k x t s *
        klFun (kernelJointMass P k x t s / kernelRefDenom P k x t s)) =
      ∑ x : X, ∑ t : T, (kernelJointMass P k x t s - kernelRefDenom P k x t s) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    set q := kernelJointMass P k x t s; set d := kernelRefDenom P k x t s
    by_cases hq : q = 0
    · change q * Real.log (pS / pXS x) - q * Real.log (kernelMargTSMass P k t s / q) -
        d * klFun (q / d) = q - d
      rw [hq]; simp [klFun_zero]
    · have hq_pos : 0 < q := lt_of_le_of_ne
        (Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk_nn y t)) (Ne.symm hq)
      have hXS_pos : 0 < pXS x := hq_pos.trans_le <| hrow x ▸
        Finset.single_le_sum (f := fun t' ↦ kernelJointMass P k x t' s)
          (fun t' _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk_nn y t'))
          (Finset.mem_univ t)
      have hTS_pos : 0 < kernelMargTSMass P k t s := hq_pos.trans_le <| hcol t ▸
        Finset.single_le_sum (f := fun x' ↦ kernelJointMass P k x' t s)
          (fun x' _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hk_nn y t))
          (Finset.mem_univ x)
      have hpS_pos : 0 < pS := hXS_pos.trans_le <| hsum_XS ▸
        Finset.single_le_sum (f := pXS) (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
      have hd_pos : 0 < d := mul_pos (div_pos hXS_pos hpS_pos) hTS_pos
      change q * Real.log (pS / pXS x) - q * Real.log (kernelMargTSMass P k t s / q) -
        d * klFun (q / d) = q - d
      rw [klFun_apply, mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ hd_pos.ne', mul_one,
        Real.log_div hq_pos.ne' hd_pos.ne',
        show d = (pXS x / pS) * kernelMargTSMass P k t s from rfl,
        Real.log_div hpS_pos.ne' hXS_pos.ne', Real.log_div hTS_pos.ne' hq_pos.ne',
        Real.log_mul (div_pos hXS_pos hpS_pos).ne' hTS_pos.ne',
        Real.log_div hXS_pos.ne' hpS_pos.ne']
      ring
  have hdiff_zero' :
      (∑ x : X, ∑ t : T, (kernelJointMass P k x t s - kernelRefDenom P k x t s)) = 0 := by
    have hneg : (∑ x : X, ∑ t : T, (kernelJointMass P k x t s - kernelRefDenom P k x t s)) =
        -(∑ x : X, ∑ t : T, (kernelRefDenom P k x t s - kernelJointMass P k x t s)) := by
      simp_rw [← Finset.sum_neg_distrib, neg_sub]
    rw [hneg, hdiff_zero, neg_zero]
  have hT1 : (∑ x : X, pXS x * Real.log (pS / pXS x)) =
      ∑ x : X, ∑ t : T, kernelJointMass P k x t s * Real.log (pS / pXS x) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, hrow]
  have hT2 : (∑ t : T, ∑ x : X, kernelJointMass P k x t s *
      Real.log (kernelMargTSMass P k t s / kernelJointMass P k x t s)) =
      ∑ x : X, ∑ t : T, kernelJointMass P k x t s *
        Real.log (kernelMargTSMass P k t s / kernelJointMass P k x t s) := Finset.sum_comm
  change (∑ x : X, pXS x * Real.log (pS / pXS x)) -
    (∑ t : T, ∑ x : X, kernelJointMass P k x t s *
      Real.log (kernelMargTSMass P k t s / kernelJointMass P k x t s)) =
    ∑ x : X, ∑ t : T, kernelRefDenom P k x t s *
      klFun (kernelJointMass P k x t s / kernelRefDenom P k x t s)
  rw [hT1, hT2]
  linarith [hcomb, hdiff_zero']

/-- **Convexity of the Information Bottleneck objective in the stochastic encoder**:
for any convex combination of stochastic encoders $K_1, K_2 : Y \to \mathcal{P}(T)$ with weights
$a, b \in \mathbb{R}_{\ge 0}$ satisfying $a + b = 1$,
$I_{p_{a K_1 + b K_2},\mathbb{R}}(X; T \mid S) \le
a I_{p_{K_1},\mathbb{R}}(X; T \mid S) + b I_{p_{K_2},\mathbb{R}}(X; T \mid S)$. -/
theorem stochEncoderCondMutualInfo_convex
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : PMF (X × Y × S)) {a b : ℝ≥0} (hab : a + b = 1) (K₁ K₂ : Y → PMF T) :
    stochEncoderCondMutualInfo P (fun y ↦ (K₁ y).mix hab (K₂ y)) ≤
      (a : ℝ) * stochEncoderCondMutualInfo P K₁ + (b : ℝ) * stochEncoderCondMutualInfo P K₂ := by
  simp_rw [stochEncoderCondMutualInfo_eq_kernelCondMutualInfo]
  have hmix : (fun y t ↦ (((K₁ y).mix hab (K₂ y)) t).toReal) =
      (a : ℝ) • (fun y t ↦ (K₁ y t).toReal) + (b : ℝ) • (fun y t ↦ (K₂ y t).toReal) := by
    ext y t
    simp [PMF.mix_apply, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((K₁ y).apply_ne_top t))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ((K₂ y).apply_ne_top t))]
  rw [hmix]
  exact (kernelCondMutualInfo_convexOn P).2 (fun _ _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ ↦ ENNReal.toReal_nonneg) a.coe_nonneg b.coe_nonneg (by exact_mod_cast hab)

/-- Base-2 convexity of the side-information Information Bottleneck objective in the stochastic
encoder kernel `K : Y → PMF T`. -/
theorem stochEncoderCondMutualInfoBase2_convex
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : PMF (X × Y × S)) {a b : ℝ≥0} (hab : a + b = 1) (K₁ K₂ : Y → PMF T) :
    stochEncoderCondMutualInfoBase2 P (fun y ↦ (K₁ y).mix hab (K₂ y)) ≤
      (a : ℝ) * stochEncoderCondMutualInfoBase2 P K₁ +
        (b : ℝ) * stochEncoderCondMutualInfoBase2 P K₂ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [stochEncoderCondMutualInfoBase2_def, stochEncoderCondMutualInfoBase2_def,
    stochEncoderCondMutualInfoBase2_def, mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right (stochEncoderCondMutualInfo_convex P hab K₁ K₂) hlog.le

/-- **Deterministic encoder optimality for side-information Information Bottleneck**:
for every joint distribution `P : PMF (X × Y × S)` and finite nonempty representation alphabet `T`,
there exists a deterministic encoder `Q : Y → T` maximizing `stochEncoderCondMutualInfo P K` over
all stochastic encoders `K : Y → PMF T`. -/
theorem exists_deterministic_encoder_maximizing [Nonempty T]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : PMF (X × Y × S)) :
    ∃ Q : Y → T, ∀ K : Y → PMF T, stochEncoderCondMutualInfo P K ≤
      stochEncoderCondMutualInfo P (fun y ↦ PMF.pure (Q y)) := by
  classical
  let Φ : (Y → T) → ℝ := fun Q ↦ stochEncoderCondMutualInfo P (fun y ↦ PMF.pure (Q y))
  obtain ⟨Qstar, _, hQstar⟩ :=
    Finset.exists_max_image Finset.univ Φ ⟨fun _ ↦ Classical.arbitrary T, Finset.mem_univ _⟩
  refine ⟨Qstar, fun K ↦ ?_⟩
  let w : (Y → T) → ℝ := fun Q ↦ ∏ y : Y, (K y (Q y)).toReal
  let e : (Y → T) → (Y → T → ℝ) := fun Q y t ↦ if Q y = t then 1 else 0
  have hw₀ : ∀ Q ∈ (Finset.univ : Finset (Y → T)), 0 ≤ w Q :=
    fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hw₁ : ∑ Q ∈ (Finset.univ : Finset (Y → T)), w Q = 1 := by
    change (∑ Q : Y → T, ∏ y : Y, (K y (Q y)).toReal) = 1
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ fun y t ↦ (K y t).toReal]
    exact Finset.prod_eq_one fun y _ ↦ (K y).sum_toReal_eq_one
  have he_mem : ∀ Q ∈ (Finset.univ : Finset (Y → T)),
      e Q ∈ {k : Y → T → ℝ | ∀ y t, 0 ≤ k y t} :=
    fun _ _ _ _ ↦ by dsimp [e]; split_ifs <;> norm_num
  have hsum_e : (∑ Q ∈ (Finset.univ : Finset (Y → T)), w Q • e Q) =
      fun y t ↦ (K y t).toReal := by
    ext y₀ t₀; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, e]
    have hprod_factor : ∀ Q : Y → T,
        (∏ y : Y, (K y (Q y)).toReal) * (if Q y₀ = t₀ then (1 : ℝ) else 0) = ∏ y : Y,
          (if y = y₀ then (if Q y = t₀ then (K y (Q y)).toReal else 0) else (K y (Q y)).toReal) :=
      fun Q ↦ by
        by_cases hQ : Q y₀ = t₀
        · simp only [hQ, ↓reduceIte, mul_one]
          exact Finset.prod_congr rfl fun y _ ↦ by by_cases hy : y = y₀ <;> simp [hy, hQ]
        · simp only [hQ, ↓reduceIte, mul_zero]
          exact (Finset.prod_eq_zero (Finset.mem_univ y₀) (by simp [hQ])).symm
    simp_rw [hprod_factor]
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ
      (fun y t ↦ if y = y₀ then (if t = t₀ then (K y t).toReal else 0) else (K y t).toReal),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ y₀)]
    have herase : ∀ y ∈ Finset.univ.erase y₀, (∑ t : T,
        if y = y₀ then (if t = t₀ then (K y t).toReal else 0) else (K y t).toReal) = 1 :=
      fun y hy ↦ by
        simp only [Finset.mem_erase.1 hy, ↓reduceIte]
        exact (K y).sum_toReal_eq_one
    rw [Finset.prod_congr rfl herase, Finset.prod_const_one, mul_one]
    simp
  rw [stochEncoderCondMutualInfo_eq_kernelCondMutualInfo, ← hsum_e]
  calc kernelCondMutualInfo P (∑ Q ∈ Finset.univ, w Q • e Q)
      ≤ ∑ Q ∈ Finset.univ, w Q * kernelCondMutualInfo P (e Q) :=
        (kernelCondMutualInfo_convexOn P).map_sum_le hw₀ hw₁ he_mem
    _ = ∑ Q ∈ Finset.univ, w Q * Φ Q := Finset.sum_congr rfl fun Q _ ↦ by
        dsimp [Φ]; rw [stochEncoderCondMutualInfo_eq_kernelCondMutualInfo]
        congr 2; ext y t; by_cases hy : t = Q y <;> simp [e, PMF.pure_apply, hy, eq_comm]
    _ ≤ ∑ Q ∈ Finset.univ, w Q * Φ Qstar :=
        Finset.sum_le_sum fun Q hQ ↦ mul_le_mul_of_nonneg_left (hQstar Q hQ) (hw₀ Q hQ)
    _ = Φ Qstar := by rw [← Finset.sum_mul, hw₁, one_mul]

/-- Base-2 deterministic encoder optimality for side-information Information Bottleneck. -/
theorem exists_deterministic_encoder_maximizing_base2 [Nonempty T]
    [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace T]
    [MeasurableSingletonClass T] [MeasurableSpace S] [MeasurableSingletonClass S]
    (P : PMF (X × Y × S)) :
    ∃ Q : Y → T, ∀ K : Y → PMF T, stochEncoderCondMutualInfoBase2 P K ≤
      stochEncoderCondMutualInfoBase2 P (fun y ↦ PMF.pure (Q y)) := by
  obtain ⟨Q, hQ⟩ := exists_deterministic_encoder_maximizing (X := X) (Y := Y) (T := T) (S := S) P
  exact ⟨Q, fun K ↦ div_le_div_of_nonneg_right (hQ K) (Real.log_pos (by norm_num)).le⟩

end DeterministicEncoderOptimality

end PaperLib.InformationTheory
end
