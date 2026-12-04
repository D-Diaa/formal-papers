module

public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.Basic
public import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.Elimination

import PaperLib.InformationTheory.ChannelCapacity.ArbitrarilyVaryingChannel.PrefixCode
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Average-Error Capacity of Arbitrarily Varying Channels

This module proves the Csiszár–Narayan (1988) deterministic average-error coding theorem for
discrete memoryless arbitrarily varying channels (AVCs):
$$C_{\mathrm{avg}}(W) = \begin{cases} 0 & \text{if } W \text{ is symmetrizable}, \\
\min_{q \in \mathrm{PMF}\,S} C(W_q) & \text{otherwise.} \end{cases}$$

Building on `Elimination.lean` (minimax capacity `minAvgChannelCapacity` and Ahlswede codebook
elimination `exists_ahlswede_codebook_tuple`) and `PrefixCode.lean` (Csiszár–Narayan $O(\log K)$
deterministic prefix codes `exists_prefix_code_of_not_isSymmetrizable`), this module supplies:
1. **Deterministic code concatenation and block-length padding**: concatenates a deterministic
   $(m, K)$ prefix code with a $K$-codebook tuple of $(n, M)$ deterministic codes into a
   single deterministic $(m + n, K \cdot M)$ code (`concatCode`) whose worst-case average block
   error is bounded by the prefix error plus the worst-case $K$-codebook average error, together
   with `padCode` for intermediate block lengths.
2. **Csiszár–Narayan average-error coding theorem**: proves achievability for every
   $0 \le R < \min_q C(W_q)$ when $W$ is non-symmetrizable
   (`isAchievableAVCAvgRate_of_lt_minAvgChannelCapacity`), deduces the exact capacity formula
   `avcAvgCapacity_eq_ite`, and proves `avcAvgCapacity_eq_zero_iff_isSymmetrizable`.
3. **Concrete `Bool` AVC witnesses**: evaluates `minAvgChannelCapacity` on `constAVC` and
   `noiselessAVC`, defines the binary Z-channel AVC `binaryZAVC` with strictly interior capacity
   $0 < C_{\mathrm{avg}}(W) < 1$, and establishes the three-regime binary dichotomy
   `exists_bool_avc_capacity_dichotomy`.

## Main declarations

- `PaperLib.InformationTheory.concatCode`, `PaperLib.InformationTheory.concatCode_def`,
  `PaperLib.InformationTheory.concatCode_encoder`, `PaperLib.InformationTheory.concatCode_decoder`,
  `PaperLib.InformationTheory.avcAvgBlockError_concatCode_le`: deterministic concatenation of a
  prefix code with a $K$-codebook tuple and its worst-case average error bound.
- `PaperLib.InformationTheory.padCode`, `PaperLib.InformationTheory.padCode_def`,
  `PaperLib.InformationTheory.padCode_encoder`, `PaperLib.InformationTheory.padCode_decoder`,
  `PaperLib.InformationTheory.avcAvgBlockError_padCode_le`: block-length padding for deterministic
  AVC codes.
- `PaperLib.InformationTheory.isAchievableAVCAvgRate_of_lt_minAvgChannelCapacity`,
  `PaperLib.InformationTheory.avcAvgCapacity_eq_minAvgChannelCapacity_of_not_isSymmetrizable`,
  `PaperLib.InformationTheory.avcAvgCapacity_eq_ite`,
  `PaperLib.InformationTheory.avcAvgCapacity_eq_zero_iff_isSymmetrizable`: Csiszár–Narayan
  deterministic average-error coding theorem.
- `PaperLib.InformationTheory.minAvgChannelCapacity_constAVC`,
  `PaperLib.InformationTheory.minAvgChannelCapacity_noiselessAVC`,
  `PaperLib.InformationTheory.binaryZAVC`, `PaperLib.InformationTheory.binaryZAVC_def`,
  `PaperLib.InformationTheory.binaryZAVC_apply`,
  `PaperLib.InformationTheory.not_isSymmetrizable_binaryZAVC`,
  `PaperLib.InformationTheory.avcAvgCapacity_binaryZAVC_pos`,
  `PaperLib.InformationTheory.avcAvgCapacity_binaryZAVC_lt_one`,
  `PaperLib.InformationTheory.exists_bool_avc_capacity_dichotomy`: concrete `Bool` AVC capacity
  witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal
open InformationTheory

namespace PaperLib.InformationTheory

/-! ### Code concatenation, block-length padding, and Csiszár–Narayan capacity theorem -/

section ConcatenationAndCapacity

variable {X Y S : Type*}

private def splitAddEquiv (m n : ℕ) (α : Type*) :
    (Fin (m + n) → α) ≃ (Fin m → α) × (Fin n → α) where
  toFun z := (fun i : Fin m ↦ z (finSumFinEquiv (Sum.inl i)),
    fun j : Fin n ↦ z (finSumFinEquiv (Sum.inr j)))
  invFun p t := Sum.elim p.1 p.2 (finSumFinEquiv.symm t)
  left_inv z := by
    ext t
    obtain ⟨u, hu⟩ := finSumFinEquiv.surjective t
    subst hu
    cases u <;> simp
  right_inv p := by
    ext i <;> simp

private lemma splitAddEquiv_symm_fst {m n : ℕ} {α : Type*} (a : Fin m → α) (b : Fin n → α)
    (i : Fin m) :
    (splitAddEquiv m n α).symm (a, b) (finSumFinEquiv (Sum.inl i)) = a i := by
  simp [splitAddEquiv]

private lemma splitAddEquiv_symm_snd {m n : ℕ} {α : Type*} (a : Fin m → α) (b : Fin n → α)
    (j : Fin n) :
    (splitAddEquiv m n α).symm (a, b) (finSumFinEquiv (Sum.inr j)) = b j := by
  simp [splitAddEquiv]

private lemma toReal_avcExtend_add_symm (m n : ℕ) (W : AVC X Y S)
    (x₀ : Fin m → X) (x₁ : Fin n → X) (s₀ : Fin m → S) (s₁ : Fin n → S)
    (y₀ : Fin m → Y) (y₁ : Fin n → Y) :
    (avcExtend (m + n) W ((splitAddEquiv m n X).symm (x₀, x₁))
      ((splitAddEquiv m n S).symm (s₀, s₁)) ((splitAddEquiv m n Y).symm (y₀, y₁))).toReal =
      (avcExtend m W x₀ s₀ y₀).toReal * (avcExtend n W x₁ s₁ y₁).toReal := by
  rw [toReal_avcExtend_apply, toReal_avcExtend_apply, toReal_avcExtend_apply,
    ← Fintype.prod_equiv finSumFinEquiv
      (fun u : Fin m ⊕ Fin n ↦
        (W ((splitAddEquiv m n X).symm (x₀, x₁) (finSumFinEquiv u))
          ((splitAddEquiv m n S).symm (s₀, s₁) (finSumFinEquiv u))
          ((splitAddEquiv m n Y).symm (y₀, y₁) (finSumFinEquiv u))).toReal)
      (fun i : Fin (m + n) ↦
        (W ((splitAddEquiv m n X).symm (x₀, x₁) i)
          ((splitAddEquiv m n S).symm (s₀, s₁) i)
          ((splitAddEquiv m n Y).symm (y₀, y₁) i)).toReal)
      (fun _ ↦ rfl),
    Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [splitAddEquiv_symm_fst, splitAddEquiv_symm_fst, splitAddEquiv_symm_fst]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [splitAddEquiv_symm_snd, splitAddEquiv_symm_snd, splitAddEquiv_symm_snd]

/-- Deterministic concatenation of an `(m, K)` prefix code `P` with a `K`-codebook tuple
`C : Fin K → ChannelBlockCode X Y n M` into an `(m + n, K * M)` block code via `finProdFinEquiv`.
-/
def concatCode {m n K M : ℕ} (P : ChannelBlockCode X Y m K)
    (C : Fin K → ChannelBlockCode X Y n M) : ChannelBlockCode X Y (m + n) (K * M) where
  encoder idx t :=
    let p := finProdFinEquiv.symm idx
    Sum.elim (P.encoder p.1) ((C p.1).encoder p.2) (finSumFinEquiv.symm t)
  decoder y :=
    let k := P.decoder (fun i : Fin m ↦ y (finSumFinEquiv (Sum.inl i)))
    finProdFinEquiv (k, (C k).decoder (fun j : Fin n ↦ y (finSumFinEquiv (Sum.inr j))))

/-- Definitional unfolding of `concatCode`. -/
lemma concatCode_def {m n K M : ℕ} (P : ChannelBlockCode X Y m K)
    (C : Fin K → ChannelBlockCode X Y n M) :
    concatCode P C = {
      encoder := fun idx t ↦
        let p := finProdFinEquiv.symm idx
        Sum.elim (P.encoder p.1) ((C p.1).encoder p.2) (finSumFinEquiv.symm t)
      decoder := fun y ↦
        let k := P.decoder (fun i : Fin m ↦ y (finSumFinEquiv (Sum.inl i)))
        finProdFinEquiv (k,
          (C k).decoder (fun j : Fin n ↦ y (finSumFinEquiv (Sum.inr j)))) } := by rfl

/-- Encoder evaluation of `concatCode P C` at product index `finProdFinEquiv (k, msg)`. -/
@[simp, grind =]
theorem concatCode_encoder {m n K M : ℕ} (P : ChannelBlockCode X Y m K)
    (C : Fin K → ChannelBlockCode X Y n M) (k : Fin K) (msg : Fin M) :
    (concatCode P C).encoder (finProdFinEquiv (k, msg)) =
      fun t ↦ Sum.elim (P.encoder k) ((C k).encoder msg) (finSumFinEquiv.symm t) := by
  dsimp [concatCode]
  rw [finProdFinEquiv.symm_apply_apply]

/-- Decoder evaluation of `concatCode P C` on output word `y : Fin (m + n) → Y`. -/
@[simp, grind =]
theorem concatCode_decoder {m n K M : ℕ} (P : ChannelBlockCode X Y m K)
    (C : Fin K → ChannelBlockCode X Y n M) (y : Fin (m + n) → Y) :
    (concatCode P C).decoder y =
      let k := P.decoder (fun i : Fin m ↦ y (finSumFinEquiv (Sum.inl i)))
      finProdFinEquiv (k,
        (C k).decoder (fun j : Fin n ↦ y (finSumFinEquiv (Sum.inr j)))) := by rfl

/-- Worst-case average block error of `concatCode P C` is bounded above by the sum of the prefix
error `avcAvgBlockError W P` and the worst-case `K`-codebook average error across `s₁ : Fin n → S`.
-/
theorem avcAvgBlockError_concatCode_le [Fintype Y] [Finite S] [Nonempty S] (W : AVC X Y S)
    {m n K M : ℕ} (hK : 0 < K) (hM : 0 < M)
    (P : ChannelBlockCode X Y m K) (C : Fin K → ChannelBlockCode X Y n M)
    {ε₁ ε₂ : ℝ} (hP : avcAvgBlockError W P ≤ ε₁)
    (hC : ∀ s₁ : Fin n → S, (∑ k : Fin K, avcStateAvgBlockError W (C k) s₁) / (K : ℝ) ≤ ε₂) :
    avcAvgBlockError W (concatCode P C) ≤ ε₁ + ε₂ := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  rw [avcAvgBlockError_le_iff]
  intro s
  let s₀ : Fin m → S := (splitAddEquiv m n S s).1
  let s₁ : Fin n → S := (splitAddEquiv m n S s).2
  have hs : s = (splitAddEquiv m n S).symm (s₀, s₁) :=
    ((splitAddEquiv m n S).symm_apply_apply s).symm
  have hcw : ∀ (k : Fin K) (msg : Fin M),
      avcCodeWordError W (concatCode P C) s (finProdFinEquiv (k, msg)) ≤
        avcCodeWordError W P s₀ k + avcCodeWordError W (C k) s₁ msg := fun k msg ↦ by
    rw [avcCodeWordError_def, avcCodeWordError_def, avcCodeWordError_def]
    rw [← Fintype.sum_equiv (splitAddEquiv m n Y).symm
      (fun p : (Fin m → Y) × (Fin n → Y) ↦
        if (concatCode P C).decoder ((splitAddEquiv m n Y).symm p) ≠ finProdFinEquiv (k, msg) then
          (avcExtend (m + n) W ((concatCode P C).encoder (finProdFinEquiv (k, msg))) s
            ((splitAddEquiv m n Y).symm p)).toReal
        else 0)
      (fun y : Fin (m + n) → Y ↦
        if (concatCode P C).decoder y ≠ finProdFinEquiv (k, msg) then
          (avcExtend (m + n) W ((concatCode P C).encoder (finProdFinEquiv (k, msg))) s y).toReal
        else 0)
      (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    have hprod_eq : ∀ (y₀ : Fin m → Y) (y₁ : Fin n → Y),
        (avcExtend (m + n) W ((concatCode P C).encoder (finProdFinEquiv (k, msg))) s
          ((splitAddEquiv m n Y).symm (y₀, y₁))).toReal =
          (avcExtend m W (P.encoder k) s₀ y₀).toReal *
            (avcExtend n W ((C k).encoder msg) s₁ y₁).toReal := fun y₀ y₁ ↦ by
      rw [concatCode_encoder, hs]
      exact toReal_avcExtend_add_symm m n W _ _ _ _ _ _
    have hsum1 :
        (∑ y₀ : Fin m → Y, ∑ y₁ : Fin n → Y,
          if (concatCode P C).decoder ((splitAddEquiv m n Y).symm (y₀, y₁)) ≠
              finProdFinEquiv (k, msg) then
            (avcExtend m W (P.encoder k) s₀ y₀).toReal *
              (avcExtend n W ((C k).encoder msg) s₁ y₁).toReal
          else 0) ≤
        (∑ y₀ : Fin m → Y,
          if P.decoder y₀ ≠ k then (avcExtend m W (P.encoder k) s₀ y₀).toReal else 0) +
        ∑ y₁ : Fin n → Y,
          if (C k).decoder y₁ ≠ msg then
            (avcExtend n W ((C k).encoder msg) s₁ y₁).toReal else 0 := by
      have hrhs1 :
          (∑ y₀ : Fin m → Y,
            if P.decoder y₀ ≠ k then (avcExtend m W (P.encoder k) s₀ y₀).toReal else 0) =
          ∑ y₀ : Fin m → Y, ∑ y₁ : Fin n → Y,
            (if P.decoder y₀ ≠ k then (avcExtend m W (P.encoder k) s₀ y₀).toReal else 0) *
              (avcExtend n W ((C k).encoder msg) s₁ y₁).toReal := by
        refine Finset.sum_congr rfl fun y₀ _ ↦ ?_
        rw [← Finset.mul_sum, (avcExtend n W ((C k).encoder msg) s₁).sum_toReal_eq_one, mul_one]
      have hrhs2 :
          (∑ y₁ : Fin n → Y,
            if (C k).decoder y₁ ≠ msg then
              (avcExtend n W ((C k).encoder msg) s₁ y₁).toReal else 0) =
          ∑ y₀ : Fin m → Y, ∑ y₁ : Fin n → Y,
            (avcExtend m W (P.encoder k) s₀ y₀).toReal *
              (if (C k).decoder y₁ ≠ msg then
                (avcExtend n W ((C k).encoder msg) s₁ y₁).toReal else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [← Finset.sum_mul, (avcExtend m W (P.encoder k) s₀).sum_toReal_eq_one, one_mul]
      rw [hrhs1, hrhs2, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y₀ _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y₁ _ ↦ ?_
      have hdec : (concatCode P C).decoder ((splitAddEquiv m n Y).symm (y₀, y₁)) =
          finProdFinEquiv (P.decoder y₀, (C (P.decoder y₀)).decoder y₁) := by
        simp [concatCode_decoder, splitAddEquiv]
      rw [hdec]
      have ha0 : 0 ≤ (avcExtend m W (P.encoder k) s₀ y₀).toReal := ENNReal.toReal_nonneg
      have hb0 : 0 ≤ (avcExtend n W ((C k).encoder msg) s₁ y₁).toReal := ENNReal.toReal_nonneg
      by_cases hpk : P.decoder y₀ = k
      · rw [hpk]
        by_cases hcm : (C k).decoder y₁ = msg
        · simp [hcm]
        · have hne : finProdFinEquiv (k, (C k).decoder y₁) ≠ finProdFinEquiv (k, msg) :=
            fun heq ↦ hcm (congrArg Prod.snd (finProdFinEquiv.injective heq))
          simp [hcm, hne]
      · have hne : finProdFinEquiv (P.decoder y₀, (C (P.decoder y₀)).decoder y₁) ≠
            finProdFinEquiv (k, msg) :=
          fun heq ↦ hpk (congrArg Prod.fst (finProdFinEquiv.injective heq))
        simp only [hpk, hne, ne_eq, not_false_eq_true, ↓reduceIte]
        split_ifs <;> linarith [mul_nonneg ha0 hb0]
    simpa only [hprod_eq] using hsum1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hKM_pos : (0 : ℝ) < ((K * M : ℕ) : ℝ) := by positivity
  rw [avcStateAvgBlockError_def]
  rw [← Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin K × Fin M ↦ avcCodeWordError W (concatCode P C) s (finProdFinEquiv p))
    (fun idx : Fin (K * M) ↦ avcCodeWordError W (concatCode P C) s idx)
    (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hsum_le :
      (∑ k : Fin K, ∑ msg : Fin M,
        avcCodeWordError W (concatCode P C) s (finProdFinEquiv (k, msg))) ≤
        (M : ℝ) * (∑ k : Fin K, avcCodeWordError W P s₀ k) +
          (M : ℝ) * (∑ k : Fin K, avcStateAvgBlockError W (C k) s₁) := by
    calc (∑ k : Fin K, ∑ msg : Fin M,
            avcCodeWordError W (concatCode P C) s (finProdFinEquiv (k, msg)))
        ≤ ∑ k : Fin K, ∑ msg : Fin M,
            (avcCodeWordError W P s₀ k + avcCodeWordError W (C k) s₁ msg) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun msg _ ↦ hcw k msg
      _ = ∑ k : Fin K, ((M : ℝ) * avcCodeWordError W P s₀ k +
            (M : ℝ) * avcStateAvgBlockError W (C k) s₁) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, avcStateAvgBlockError_def, mul_div_cancel₀ _ hM_pos.ne']
      _ = (M : ℝ) * (∑ k : Fin K, avcCodeWordError W P s₀ k) +
            (M : ℝ) * (∑ k : Fin K, avcStateAvgBlockError W (C k) s₁) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hP_s0 : (∑ k : Fin K, avcCodeWordError W P s₀ k) / (K : ℝ) ≤ ε₁ := by
    rw [← avcStateAvgBlockError_def]
    exact (avcStateAvgBlockError_le_avcAvgBlockError W P s₀).trans hP
  have hC_s1 := hC s₁
  rw [div_le_iff₀ hKM_pos]
  calc (∑ k : Fin K, ∑ msg : Fin M,
          avcCodeWordError W (concatCode P C) s (finProdFinEquiv (k, msg)))
      ≤ (M : ℝ) * (∑ k : Fin K, avcCodeWordError W P s₀ k) +
          (M : ℝ) * (∑ k : Fin K, avcStateAvgBlockError W (C k) s₁) := hsum_le
    _ = ((K : ℝ) * (M : ℝ)) * ((∑ k : Fin K, avcCodeWordError W P s₀ k) / (K : ℝ) +
          (∑ k : Fin K, avcStateAvgBlockError W (C k) s₁) / (K : ℝ)) := by
        field_simp [hK_pos.ne']
    _ ≤ ((K : ℝ) * (M : ℝ)) * (ε₁ + ε₂) :=
        mul_le_mul_of_nonneg_left (add_le_add hP_s0 hC_s1) (by positivity)
    _ = (ε₁ + ε₂) * ((K * M : ℕ) : ℝ) := by push_cast; ring

/-- Pad a deterministic `(L, M)` block code `C₀` (`L ≤ n`) to block length `n` by appending
dummy symbols `x₀` in the last `n - L` coordinates and decoding from the first `L` received symbols.
-/
def padCode {L n M : ℕ} (hLn : L ≤ n) (x₀ : X)
    (C₀ : ChannelBlockCode X Y L M) : ChannelBlockCode X Y n M where
  encoder m i := if hi : i.1 < L then C₀.encoder m ⟨i.1, hi⟩ else x₀
  decoder y := C₀.decoder (fun j : Fin L ↦ y ⟨j.1, lt_of_lt_of_le j.2 hLn⟩)

/-- Definitional unfolding of `padCode`. -/
lemma padCode_def {L n M : ℕ} (hLn : L ≤ n) (x₀ : X) (C₀ : ChannelBlockCode X Y L M) :
    padCode hLn x₀ C₀ = {
      encoder := fun m i ↦ if hi : i.1 < L then C₀.encoder m ⟨i.1, hi⟩ else x₀
      decoder := fun y ↦ C₀.decoder (fun j : Fin L ↦ y ⟨j.1, lt_of_lt_of_le j.2 hLn⟩) } := by
  rfl

/-- Encoder evaluation of `padCode hLn x₀ C₀`. -/
@[simp, grind =]
theorem padCode_encoder {L n M : ℕ} (hLn : L ≤ n) (x₀ : X) (C₀ : ChannelBlockCode X Y L M)
    (m : Fin M) (i : Fin n) :
    (padCode hLn x₀ C₀).encoder m i =
      if hi : i.1 < L then C₀.encoder m ⟨i.1, hi⟩ else x₀ := by rfl

/-- Decoder evaluation of `padCode hLn x₀ C₀`. -/
@[simp, grind =]
theorem padCode_decoder {L n M : ℕ} (hLn : L ≤ n) (x₀ : X) (C₀ : ChannelBlockCode X Y L M)
    (y : Fin n → Y) :
    (padCode hLn x₀ C₀).decoder y =
      C₀.decoder (fun j : Fin L ↦ y ⟨j.1, lt_of_lt_of_le j.2 hLn⟩) := by rfl

/-- Padding a deterministic code to a longer block length `L ≤ n` never increases its worst-case
average block error `avcAvgBlockError`. -/
theorem avcAvgBlockError_padCode_le [Fintype Y] [Finite S] [Nonempty S]
    (W : AVC X Y S) {L n M : ℕ} (hLn : L ≤ n) (x₀ : X) (C₀ : ChannelBlockCode X Y L M) :
    avcAvgBlockError W (padCode hLn x₀ C₀) ≤ avcAvgBlockError W C₀ := by
  classical
  have _ : Fintype S := Fintype.ofFinite S
  let e : Fin L ⊕ Fin (n - L) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hLn))
  have he_inl : ∀ j : Fin L, e (Sum.inl j) = ⟨j.1, lt_of_lt_of_le j.2 hLn⟩ := fun j ↦ by
    ext; simp [e]
  let splitEquiv : (Fin n → Y) ≃ (Fin L → Y) × (Fin (n - L) → Y) :=
    { toFun := fun y ↦ (fun j ↦ y (e (Sum.inl j)), fun r ↦ y (e (Sum.inr r)))
      invFun := fun p i ↦ Sum.elim p.1 p.2 (e.symm i)
      left_inv := fun y ↦ by
        ext i; obtain ⟨u, hu⟩ := e.surjective i; subst hu; cases u <;> simp
      right_inv := fun ⟨yL, yR⟩ ↦ by ext j <;> simp }
  rw [avcAvgBlockError_le_iff]
  intro s
  let sL : Fin L → S := fun j ↦ s (e (Sum.inl j))
  have hcw : ∀ m : Fin M,
      avcCodeWordError W (padCode hLn x₀ C₀) s m = avcCodeWordError W C₀ sL m := fun m ↦ by
    rw [avcCodeWordError_def, avcCodeWordError_def]
    let P : Fin n → PMF Y := fun i ↦ W ((padCode hLn x₀ C₀).encoder m i) (s i)
    let PL : Fin L → PMF Y := fun j ↦ W (C₀.encoder m j) (sL j)
    let PR : Fin (n - L) → PMF Y := fun r ↦ P (e (Sum.inr r))
    have hPL_eq : ∀ j : Fin L, P (e (Sum.inl j)) = PL j := fun j ↦ by
      dsimp only [P, PL, sL]
      rw [padCode_encoder, he_inl j, dite_eq_left j.2]
    have hprod_split : ∀ p : (Fin L → Y) × (Fin (n - L) → Y),
        (avcExtend n W ((padCode hLn x₀ C₀).encoder m) s (splitEquiv.symm p)).toReal =
          (avcExtend L W (C₀.encoder m) sL p.1).toReal * (PMF.pi PR p.2).toReal := fun p ↦ by
      rw [avcExtend_apply, avcExtend_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ENNReal.toReal_prod, ENNReal.toReal_prod, ENNReal.toReal_prod,
        ← Fintype.prod_equiv e
          (fun u : Fin L ⊕ Fin (n - L) ↦ (P (e u) (splitEquiv.symm p (e u))).toReal)
          (fun i : Fin n ↦
            (W ((padCode hLn x₀ C₀).encoder m i) (s i) (splitEquiv.symm p i)).toReal)
          (fun _ ↦ rfl),
        Fintype.prod_sum_type]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hval : splitEquiv.symm p (e (Sum.inl j)) = p.1 j := by simp [splitEquiv]
        rw [hPL_eq j, hval]
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hval : splitEquiv.symm p (e (Sum.inr r)) = p.2 r := by simp [splitEquiv]
        rw [hval]
    rw [← Fintype.sum_equiv splitEquiv.symm
      (fun p : (Fin L → Y) × (Fin (n - L) → Y) ↦
        if (padCode hLn x₀ C₀).decoder (splitEquiv.symm p) ≠ m then
          (avcExtend n W ((padCode hLn x₀ C₀).encoder m) s (splitEquiv.symm p)).toReal
        else 0)
      (fun y : Fin n → Y ↦
        if (padCode hLn x₀ C₀).decoder y ≠ m then
          (avcExtend n W ((padCode hLn x₀ C₀).encoder m) s y).toReal
        else 0)
      (fun _ ↦ rfl),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun yL _ ↦ ?_
    have hdec_all : ∀ yR : Fin (n - L) → Y,
        (padCode hLn x₀ C₀).decoder (splitEquiv.symm (yL, yR)) = C₀.decoder yL := fun yR ↦ by
      rw [padCode_decoder]
      congr 1; funext j; rw [← he_inl j]; simp [splitEquiv]
    have hinner : ∀ yR : Fin (n - L) → Y,
        (if (padCode hLn x₀ C₀).decoder (splitEquiv.symm (yL, yR)) ≠ m then
          (avcExtend n W ((padCode hLn x₀ C₀).encoder m) s (splitEquiv.symm (yL, yR))).toReal
        else 0) =
          (if C₀.decoder yL ≠ m then (avcExtend L W (C₀.encoder m) sL yL).toReal else 0) *
            (PMF.pi PR yR).toReal := fun yR ↦ by
      rw [hdec_all yR, hprod_split (yL, yR)]; split_ifs <;> ring
    simp_rw [hinner, ← Finset.mul_sum, (PMF.pi PR).sum_toReal_eq_one, mul_one]
  have hstate : avcStateAvgBlockError W (padCode hLn x₀ C₀) s = avcStateAvgBlockError W C₀ sL := by
    rw [avcStateAvgBlockError_def, avcStateAvgBlockError_def]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ hcw m
  rw [hstate]
  exact avcStateAvgBlockError_le_avcAvgBlockError W C₀ sL

/-- **Csiszár–Narayan achievability theorem**: if `W` is not symmetrizable and
`0 ≤ R < minAvgChannelCapacity W`, then `R` is achievable under average block error for `W`. -/
theorem isAchievableAVCAvgRate_of_lt_minAvgChannelCapacity [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] {W : AVC X Y S} (hnsym : ¬ IsSymmetrizable W)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : R < minAvgChannelCapacity W) :
    IsAchievableAVCAvgRate W R := by
  classical
  rcases eq_or_lt_of_le hR0 with rfl | hR_pos
  · exact isAchievableAVCAvgRate_zero W
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let Cmin : ℝ := minAvgChannelCapacity W
  let R' : ℝ := (R + Cmin) / 2
  have hR'_lt : R' < Cmin := by dsimp [R', Cmin]; linarith
  have hR_lt_R' : R < R' := by dsimp [R', Cmin]; linarith
  have hR'_pos : 0 < R' := hR_pos.trans hR_lt_R'
  have hcode : ∀ k : ℕ, ∃ N_k : ℕ, 1 ≤ N_k ∧ ∀ n : ℕ, N_k ≤ n →
      ∃ (M : ℕ) (C : ChannelBlockCode X Y n M),
        1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ) ∧
          avcAvgBlockError W C ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
    intro k
    let ε : ℝ := (1 : ℝ) / (2 * ((k : ℝ) + 1))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨B₀, K₀, hB0, hK0, hpref⟩ := exists_prefix_code_of_not_isSymmetrizable hnsym hε_pos
    obtain ⟨N₀, _, hahl⟩ := exists_ahlswede_codebook_tuple W hR'_pos.le hR'_lt hε_pos
    let r_rep : ℕ := K₀ + 1
    let fLen : ℕ → ℕ := fun t ↦ t + B₀ * (Nat.log 2 (t ^ 2 * r_rep) + 1)
    have h_ratio_tend : Filter.Tendsto
        (fun t : ℕ ↦ ((t : ℝ) + (B₀ : ℝ) * ((Nat.log 2 (t ^ 2 * r_rep) : ℝ) + 1)) / (t : ℝ))
        Filter.atTop (nhds 1) := by
      have hlog : Filter.Tendsto
          (fun t : ℕ ↦ ((Nat.log 2 (t ^ 2 * r_rep) : ℝ) + 1) / (t : ℝ))
          Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto
            (fun t : ℕ ↦ (2 * Real.log (t : ℝ) / Real.log 2 +
              (Real.log (r_rep : ℝ) / Real.log 2 + 1)) / (t : ℝ))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ))
              Filter.atTop (nhds 0) := by
            have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp Real.tendsto_log_atTop
            refine (this.comp tendsto_natCast_atTop_atTop).congr' ?_
            filter_upwards [Filter.eventually_ge_atTop 1] with t ht
            have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
            simp [Function.comp_def, Real.exp_neg, Real.exp_log ht_pos, div_eq_mul_inv]
          have h2 : Filter.Tendsto
              (fun t : ℕ ↦ (2 / Real.log 2) * (Real.log (t : ℝ) / (t : ℝ)) +
                (Real.log (r_rep : ℝ) / Real.log 2 + 1) * (1 / (t : ℝ)))
              Filter.atTop (nhds 0) := by
            simpa using ((tendsto_const_nhds (x := 2 / Real.log 2)).mul h1).add
              ((tendsto_const_nhds (x := Real.log (r_rep : ℝ) / Real.log 2 + 1)).mul
                tendsto_one_div_atTop_nhds_zero_nat)
          refine h2.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with t _
          ring
        refine squeeze_zero' ?_ ?_ hsub
        · filter_upwards [Filter.eventually_ge_atTop 1] with t _; positivity
        · filter_upwards [Filter.eventually_ge_atTop 1] with t ht
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg t)
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hr_pos : 0 < r_rep := Nat.succ_pos K₀
          have hpow : (2 : ℝ) ^ Nat.log 2 (t ^ 2 * r_rep) ≤ (t : ℝ) ^ 2 * (r_rep : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self 2 (by positivity : t ^ 2 * r_rep ≠ 0)
          have h1 : (Nat.log 2 (t ^ 2 * r_rep) : ℝ) * Real.log 2 ≤
              Real.log ((t : ℝ) ^ 2 * (r_rep : ℝ)) := by
            have hle := Real.log_le_log (by positivity) hpow
            rwa [Real.log_pow] at hle
          have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
          have h2 : (Nat.log 2 (t ^ 2 * r_rep) : ℝ) ≤
              Real.log ((t : ℝ) ^ 2 * (r_rep : ℝ)) / Real.log 2 :=
            (le_div_iff₀ hlog2_pos).mpr h1
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat,
            add_div] at h2
          linarith
      have hsum : Filter.Tendsto
          (fun t : ℕ ↦ 1 + (B₀ : ℝ) * (((Nat.log 2 (t ^ 2 * r_rep) : ℝ) + 1) / (t : ℝ)))
          Filter.atTop (nhds 1) := by
        simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (B₀ : ℝ))).mul hlog)
      refine hsum.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [ht_ne]
    have h_fLen_succ_tend : Filter.Tendsto
        (fun t : ℕ ↦ (fLen (t + 1) : ℝ) / (t : ℝ)) Filter.atTop (nhds 1) := by
      have hstep : Filter.Tendsto (fun t : ℕ ↦ (1 : ℝ) + 1 / (t : ℝ)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
      have hsucc := (h_ratio_tend.comp (Filter.tendsto_add_atTop_nat 1)).mul hstep
      rw [one_mul] at hsucc
      refine hsucc.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      have ht1_ne : ((t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [Function.comp_def, fLen]
      push_cast
      have h1div : (1 : ℝ) + 1 / (t : ℝ) = ((t : ℝ) + 1) / (t : ℝ) := by field_simp [ht_ne]
      rw [h1div]
      field_simp [ht1_ne, ht_ne]
    have hev_ratio : ∀ᶠ t : ℕ in Filter.atTop, (fLen (t + 1) : ℝ) / (t : ℝ) ≤ R' / R :=
      h_fLen_succ_tend.eventually (Iic_mem_nhds ((one_lt_div hR_pos).mpr hR_lt_R'))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp hev_ratio
    let t_base : ℕ := max N₀ (max N₂ 2)
    let N_k : ℕ := fLen t_base + 1
    refine ⟨N_k, by dsimp [N_k]; omega, fun n hn ↦ ?_⟩
    have hn_ge_t : fLen t_base ≤ n := by dsimp [N_k] at hn; omega
    let S_t : Finset ℕ := (Finset.range (n + 1)).filter fun t ↦ t_base ≤ t ∧ fLen t ≤ n
    have hS_ne : S_t.Nonempty := ⟨t_base, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by dsimp [fLen] at hn_ge_t ⊢; omega), le_rfl, hn_ge_t⟩⟩
    let t : ℕ := S_t.max' hS_ne
    have ht_mem := Finset.mem_filter.mp (S_t.max'_mem hS_ne)
    have ht_ge_base : t_base ≤ t := ht_mem.2.1
    have hft_le_n : fLen t ≤ n := ht_mem.2.2
    have hft_succ_gt : n < fLen (t + 1) := by
      by_contra hle
      push Not at hle
      have hmem1 : t + 1 ∈ S_t := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp [fLen] at hle; omega), by omega, hle⟩
      exact absurd (Finset.le_max' S_t (t + 1) hmem1) (by omega)
    have ht_N0 : N₀ ≤ t := (le_max_left _ _).trans ht_ge_base
    have ht_N2 : N₂ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht_ge_base)
    have ht_pos : 0 < t := lt_of_lt_of_le (by omega)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ht_ge_base))
    obtain ⟨K, M, C, hK2, hK_le, hM1, hMR, hC_err⟩ := hahl t ht_N0
    let K_big : ℕ := K * r_rep
    have hKbig_ge : K₀ ≤ K_big := by
      dsimp [K_big, r_rep]
      nlinarith
    have hKbig_pos : 0 < K_big := lt_of_lt_of_le (by omega) hKbig_ge
    let C_big : Fin K_big → ChannelBlockCode X Y t M :=
      fun idx ↦ C (finProdFinEquiv.symm idx).1
    have hCbig_err : ∀ s₁ : Fin t → S,
        (∑ k : Fin K_big, avcStateAvgBlockError W (C_big k) s₁) / (K_big : ℝ) ≤ ε := fun s₁ ↦ by
      have hr_pos : (0 : ℝ) < (r_rep : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← Fintype.sum_equiv finProdFinEquiv
        (fun p : Fin K × Fin r_rep ↦ avcStateAvgBlockError W (C_big (finProdFinEquiv p)) s₁)
        (fun k : Fin K_big ↦ avcStateAvgBlockError W (C_big k) s₁) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      have hconst : (∑ k : Fin K, ∑ j : Fin r_rep,
          avcStateAvgBlockError W (C_big (finProdFinEquiv (k, j))) s₁) =
          (r_rep : ℝ) * ∑ k : Fin K, avcStateAvgBlockError W (C k) s₁ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hterm : ∀ j : Fin r_rep,
            avcStateAvgBlockError W (C_big (finProdFinEquiv (k, j))) s₁ =
              avcStateAvgBlockError W (C k) s₁ := fun j ↦ by
          dsimp [C_big]
          rw [finProdFinEquiv.symm_apply_apply]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hconst, show (K_big : ℝ) = (r_rep : ℝ) * (K : ℝ) by dsimp [K_big]; push_cast; ring,
        mul_div_mul_left _ _ hr_pos.ne']
      exact hC_err s₁
    obtain ⟨m, P, hm1, hm_le, hP_err⟩ := hpref K_big hKbig_ge
    have hKbig_le : K_big ≤ t ^ 2 * r_rep := Nat.mul_le_mul_right r_rep hK_le
    have hmn_le : m + t ≤ n := by
      have hm_le_f : m ≤ B₀ * (Nat.log 2 (t ^ 2 * r_rep) + 1) :=
        hm_le.trans (Nat.mul_le_mul_left B₀ (Nat.succ_le_succ (Nat.log_mono_right hKbig_le)))
      dsimp [fLen] at hft_le_n
      omega
    let C_comb : ChannelBlockCode X Y (m + t) (K_big * M) := concatCode P C_big
    let C_n : ChannelBlockCode X Y n (K_big * M) := padCode hmn_le x₀ C_comb
    have hKM1 : 1 ≤ K_big * M := Nat.mul_pos hKbig_pos hM1
    have herr_n : avcAvgBlockError W C_n ≤ (1 : ℝ) / ((k : ℝ) + 1) := by
      have h1 := avcAvgBlockError_padCode_le W hmn_le x₀ C_comb
      have h2 := avcAvgBlockError_concatCode_le W hKbig_pos hM1 P C_big hP_err hCbig_err
      have h2e : ε + ε = (1 : ℝ) / ((k : ℝ) + 1) := by
        dsimp [ε]
        have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk_ne]; ring
      linarith
    have hrate_n : R ≤ Real.logb 2 ((K_big * M : ℕ) : ℝ) / (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have ht_pos_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
      have hn_lt : (n : ℝ) < (fLen (t + 1) : ℝ) := by exact_mod_cast hft_succ_gt
      have hratio : (n : ℝ) / (t : ℝ) ≤ R' / R := by
        have hn_div : (n : ℝ) / (t : ℝ) ≤ (fLen (t + 1) : ℝ) / (t : ℝ) :=
          div_le_div_of_nonneg_right hn_lt.le ht_pos_r.le
        exact hn_div.trans (hN₂ t ht_N2)
      have hRn_le : (n : ℝ) * R ≤ (t : ℝ) * R' := by
        rw [div_le_div_iff₀ ht_pos_r hR_pos] at hratio
        linarith
      have htR'_le : (t : ℝ) * R' ≤ Real.logb 2 (M : ℝ) := by
        rw [mul_comm (t : ℝ) R']
        exact (le_div_iff₀ ht_pos_r).mp hMR
      have hM_le_KM : (M : ℝ) ≤ ((K_big * M : ℕ) : ℝ) := by
        have h1K : (1 : ℝ) ≤ (K_big : ℝ) := by exact_mod_cast hKbig_pos
        push_cast
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
      have hlog_le : Real.logb 2 (M : ℝ) ≤ Real.logb 2 ((K_big * M : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hM_le_KM
      rw [le_div_iff₀ hn_pos, mul_comm R (n : ℝ)]
      linarith
    exact ⟨K_big * M, C_n, hKM1, hrate_n, herr_n⟩
  choose N_seq hN_ge1 hN_code using hcode
  let N_strict : ℕ → ℕ := Nat.rec (N_seq 0) fun k prev ↦ max (prev + 1) (N_seq (k + 1))
  have hN_mono : ∀ k : ℕ, N_strict k < N_strict (k + 1) := fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN_ge_seq : ∀ k : ℕ, N_seq k ≤ N_strict k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hN_ge_add : ∀ k : ℕ, k + N_strict 0 ≤ N_strict k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => have := hN_mono k; omega
  have hchoice : ∀ n : ℕ, ∃ (M : ℕ) (C : ChannelBlockCode X Y n M),
      (1 ≤ n → 1 ≤ M ∧ R ≤ Real.logb 2 (M : ℝ) / (n : ℝ)) ∧
        (N_strict 0 ≤ n → ∀ k : ℕ, N_strict k ≤ n →
          avcAvgBlockError W C ≤ (1 : ℝ) / ((k : ℝ) + 1)) := by
    intro n
    rcases le_or_gt (N_strict 0) n with hn0 | hn0
    · let S_k : Finset ℕ :=
        @Finset.filter ℕ (fun k ↦ N_strict k ≤ n) (fun k ↦ Nat.decLe (N_strict k) n)
          (Finset.range (n + 1))
      have hS_ne : S_k.Nonempty :=
        ⟨0, (@Finset.mem_filter _ _ (fun k ↦ Nat.decLe (N_strict k) n) _ _).mpr
          ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn0⟩⟩
      let k : ℕ := S_k.max' hS_ne
      have hk_mem := (@Finset.mem_filter _ _ (fun k ↦ Nat.decLe (N_strict k) n) _ _).mp
        (S_k.max'_mem hS_ne)
      have hk_le_n : N_strict k ≤ n := hk_mem.2
      have hk_seq : N_seq k ≤ n := (hN_ge_seq k).trans hk_le_n
      obtain ⟨M, C, hM1, hMR, hCerr⟩ := hN_code k n hk_seq
      refine ⟨M, C, fun _ ↦ ⟨hM1, hMR⟩, fun _ k' hk' ↦ ?_⟩
      by_cases hk_lt : k < k'
      · exfalso
        have hk'_le_n : k' < n + 1 := by
          have := hN_ge_add k'
          omega
        have hmem : k' ∈ S_k :=
          (@Finset.mem_filter _ _ (fun k ↦ Nat.decLe (N_strict k) n) _ _).mpr
            ⟨Finset.mem_range.mpr hk'_le_n, hk'⟩
        exact absurd (Finset.le_max' S_k k' hmem) (by omega)
      · have hk'_le : k' ≤ k := by omega
        have hrecip : (1 : ℝ) / ((k : ℝ) + 1) ≤ (1 : ℝ) / ((k' : ℝ) + 1) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          exact_mod_cast Nat.succ_le_succ hk'_le
        exact hCerr.trans hrecip
    · let M₀ : ℕ := 2 ^ Nat.ceil ((n : ℝ) * R)
      have hM0_pos : 1 ≤ M₀ := Nat.one_le_pow _ _ (by norm_num)
      refine ⟨M₀, { encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ ⟨0, hM0_pos⟩ },
        fun hn1 ↦ ⟨hM0_pos, ?_⟩, fun hbad ↦ absurd hbad (not_le_of_gt hn0)⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [le_div_iff₀ hn_pos, mul_comm R]
      dsimp [M₀]; push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      exact Nat.le_ceil ((n : ℝ) * R)
  choose M_fn C_fn hM_fn hC_err_fn using hchoice
  rw [isAchievableAVCAvgRate_iff]
  refine ⟨hR0, M_fn, C_fn, hM_fn, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K_err, hK_err⟩ := exists_nat_one_div_lt hε
  refine ⟨N_strict K_err, fun n hn ↦ ?_⟩
  have hn0 : N_strict 0 ≤ n := le_trans (by have := hN_ge_add K_err; omega) hn
  have herr_le := hC_err_fn n hn0 K_err hn
  have herr_nn := avcAvgBlockError_nonneg W (C_fn n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn]
  exact herr_le.trans_lt hK_err

/-- **Csiszár–Narayan capacity identity for non-symmetrizable AVCs**: if `W` is not
symmetrizable on nonempty finite alphabets `X, Y, S`, then
`avcAvgCapacity W = minAvgChannelCapacity W`. -/
theorem avcAvgCapacity_eq_minAvgChannelCapacity_of_not_isSymmetrizable
    [Fintype X] [Fintype Y] [Fintype S] [Nonempty X] [Nonempty Y] [Nonempty S]
    {W : AVC X Y S} (hnsym : ¬ IsSymmetrizable W) :
    avcAvgCapacity W = minAvgChannelCapacity W := by
  refine le_antisymm (avcAvgCapacity_le_minAvgChannelCapacity W) ?_
  by_contra! hlt
  have hmid : (avcAvgCapacity W + minAvgChannelCapacity W) / 2 < minAvgChannelCapacity W := by
    linarith
  have h0 : 0 ≤ (avcAvgCapacity W + minAvgChannelCapacity W) / 2 := by
    linarith [avcAvgCapacity_nonneg W, minAvgChannelCapacity_nonneg W]
  have hach := isAchievableAVCAvgRate_of_lt_minAvgChannelCapacity hnsym h0 hmid
  have hle : (avcAvgCapacity W + minAvgChannelCapacity W) / 2 ≤ avcAvgCapacity W :=
    avcAvgCapacity_le_iff.mp le_rfl _ hach
  linarith

/-- **Csiszár–Narayan average-error capacity theorem**: for any AVC `W` on nonempty finite
alphabets `X, Y, S`, `avcAvgCapacity W = if IsSymmetrizable W then 0 else minAvgChannelCapacity W`.
-/
theorem avcAvgCapacity_eq_ite [Fintype X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] (W : AVC X Y S) :
    avcAvgCapacity W =
      @ite ℝ (IsSymmetrizable W) (Classical.propDecidable _) 0 (minAvgChannelCapacity W) := by
  by_cases hsym : IsSymmetrizable W
  · rw [ite_eq_left hsym]
    exact avcAvgCapacity_eq_zero_of_isSymmetrizable hsym
  · rw [ite_eq_right hsym]
    exact avcAvgCapacity_eq_minAvgChannelCapacity_of_not_isSymmetrizable hsym

/-- **Positivity-vs-symmetrizability equivalence**: on nonempty finite alphabets `X, Y, S`,
`avcAvgCapacity W = 0 ↔ IsSymmetrizable W`. -/
theorem avcAvgCapacity_eq_zero_iff_isSymmetrizable [Finite X] [Fintype Y] [Fintype S]
    [Nonempty X] [Nonempty Y] [Nonempty S] (W : AVC X Y S) :
    avcAvgCapacity W = 0 ↔ IsSymmetrizable W := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  refine ⟨fun h0 ↦ by_contra fun hnsym ↦ ?_,
    fun hsym ↦ avcAvgCapacity_eq_zero_of_isSymmetrizable hsym⟩
  have hpos := minAvgChannelCapacity_pos_of_not_isSymmetrizable hnsym
  rw [avcAvgCapacity_eq_minAvgChannelCapacity_of_not_isSymmetrizable hnsym] at h0
  linarith

/-- Single-letter minimax capacity of any constant AVC `constAVC p` equals `0`. -/
@[simp, grind =]
theorem minAvgChannelCapacity_constAVC [Fintype X] [Fintype Y] [Finite S] [Nonempty S]
    (p : PMF Y) :
    minAvgChannelCapacity (constAVC p : AVC X Y S) = 0 := by
  have _ : Fintype S := Fintype.ofFinite S
  rcases isEmpty_or_nonempty X with _ | _
  · obtain ⟨q₀, hq₀⟩ := (isLeast_range_infoCapacity_avgChannel (constAVC p : AVC X Y S)).1
    dsimp only at hq₀
    have hempty : (Set.range fun r : PMF X ↦ channelMutualInfo r (avgChannel (constAVC p) q₀)) =
        ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨r, _⟩ ↦ by
      obtain ⟨x, _⟩ := r.support_nonempty; exact IsEmpty.false x
    rw [← hq₀, infoCapacity_def, hempty, Real.sSup_empty]
  · have hq0 : ∀ q : PMF S, infoCapacity (avgChannel (constAVC p : AVC X Y S) q) = 0 := by
      intro q
      refine le_antisymm ?_ (infoCapacity_nonneg _)
      rw [infoCapacity_def]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨r, rfl⟩
      dsimp only
      have hout : channelOutputPMF r (avgChannel (constAVC p : AVC X Y S) q) = p := by
        ext y
        apply (ENNReal.toReal_eq_toReal_iff' ((channelOutputPMF _ _).apply_ne_top y)
          (p.apply_ne_top y)).mp
        rw [toReal_channelOutputPMF_apply]
        have hrow : ∀ x : X, (avgChannel (constAVC p : AVC X Y S) q x y).toReal = (p y).toReal := by
          intro x
          rw [toReal_avgChannel_apply]
          simp only [constAVC_apply, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
        simp_rw [hrow, ← Finset.sum_mul, r.sum_toReal_eq_one, one_mul]
      have hcond : ∀ x : X, pmfShannonEntropyReal (avgChannel (constAVC p : AVC X Y S) q x) =
          pmfShannonEntropyReal p := fun x ↦ by
        congr 1; ext y
        apply (ENNReal.toReal_eq_toReal_iff' ((avgChannel _ _ x).apply_ne_top y)
          (p.apply_ne_top y)).mp
        rw [toReal_avgChannel_apply]
        simp only [constAVC_apply, ← Finset.sum_mul, q.sum_toReal_eq_one, one_mul]
      rw [channelMutualInfo_def, hout]
      simp_rw [hcond, ← Finset.sum_mul, r.sum_toReal_eq_one, one_mul, sub_self, zero_div]
      exact le_rfl
    rw [minAvgChannelCapacity_def]
    simp_rw [hq0, Set.range_const, csInf_singleton]

/-- Single-letter minimax capacity of `noiselessAVC` equals `Real.logb 2 (Fintype.card X)`. -/
@[simp, grind =]
theorem minAvgChannelCapacity_noiselessAVC [Fintype X] [Nonempty X] [Finite S] [Nonempty S] :
    minAvgChannelCapacity (noiselessAVC : AVC X X S) = Real.logb 2 (Fintype.card X) := by
  have _ : Fintype S := Fintype.ofFinite S
  rcases subsingleton_or_nontrivial X with hsub | _
  · have h1 : Fintype.card X = 1 := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary X, fun x ↦
      Subsingleton.elim x _⟩
    rw [h1, Nat.cast_one, Real.logb_one]
    refine le_antisymm ?_ (minAvgChannelCapacity_nonneg _)
    have hle := minAvgChannelCapacity_le_infoCapacity_avgChannel (noiselessAVC : AVC X X S)
      (PMF.pure (Classical.arbitrary S))
    have hcap0 : infoCapacity (avgChannel (noiselessAVC : AVC X X S)
        (PMF.pure (Classical.arbitrary S))) ≤ Real.logb 2 (Fintype.card X) :=
      infoCapacity_le_logb_card_left _
    rw [h1, Nat.cast_one, Real.logb_one] at hcap0
    exact hle.trans hcap0
  · have hns : ¬ IsSymmetrizable (noiselessAVC : AVC X X S) :=
      not_isSymmetrizable_noiselessAVC
    rw [← avcAvgCapacity_eq_minAvgChannelCapacity_of_not_isSymmetrizable hns,
      avcAvgCapacity_noiselessAVC]

end ConcatenationAndCapacity

/-! ### Concrete binary Z-AVC witness and three-regime dichotomy -/

section BinaryWitnesses

/-- Binary Z-channel AVC on `Bool`: transmits `false` noiselessly as `PMF.pure false`, transmits
`true` noiselessly when state `s = false`, and completely randomizes `true`
(`PMF.uniformFintype Bool`) when state `s = true`. It is non-symmetrizable with strictly interior
average-error capacity `0 < avcAvgCapacity binaryZAVC < 1`. -/
def binaryZAVC : AVC Bool Bool Bool
  | false, _ => PMF.pure false
  | true, false => PMF.pure true
  | true, true => PMF.uniformFintype Bool

/-- Definitional unfolding of `binaryZAVC`. -/
lemma binaryZAVC_def :
    binaryZAVC = fun x s ↦ match x, s with
      | false, _ => PMF.pure false
      | true, false => PMF.pure true
      | true, true => PMF.uniformFintype Bool := by rfl

/-- Pointwise evaluation of `binaryZAVC x s`. -/
@[simp, grind =]
theorem binaryZAVC_apply (x s : Bool) :
    binaryZAVC x s =
      if x then (if s then PMF.uniformFintype Bool else PMF.pure true) else PMF.pure false := by
  cases x <;> cases s <;> rfl

/-- `binaryZAVC` is not symmetrizable. -/
theorem not_isSymmetrizable_binaryZAVC : ¬ IsSymmetrizable binaryZAVC := by
  intro hsym
  obtain ⟨U, hU⟩ := isSymmetrizable_iff.mp hsym
  have h := mem_symmetrizerSet_iff.mp hU false true true
  rw [Fintype.sum_bool, Fintype.sum_bool] at h
  simp only [binaryZAVC_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    PMF.pure_apply, ENNReal.toReal_zero, zero_mul, ENNReal.toReal_one, one_mul,
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, add_zero] at h
  have hsum : (U false false).toReal + (U false true).toReal = 1 := by
    simpa [Fintype.sum_bool, add_comm] using (U false).sum_toReal_eq_one
  linarith [ENNReal.toReal_nonneg (a := U false false), ENNReal.toReal_nonneg (a := U false true)]

private lemma avgChannel_binaryZAVC_true_condEnt (p : PMF Bool) :
    ∑ x : Bool, (p x).toReal * pmfShannonEntropyReal (avgChannel binaryZAVC (PMF.pure true) x) =
      (p true).toReal * Real.log 2 := by
  have hfalse : avgChannel binaryZAVC (PMF.pure true) false = PMF.pure false := by
    rw [avgChannel_pure]; simp [binaryZAVC_apply]
  have htrue : avgChannel binaryZAVC (PMF.pure true) true = PMF.uniformFintype Bool := by
    rw [avgChannel_pure]; simp [binaryZAVC_apply]
  rw [Fintype.sum_bool, hfalse, htrue, pmfShannonEntropyReal_pure, mul_zero, add_zero,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).mpr rfl,
    Fintype.card_bool, Nat.cast_ofNat]

private lemma channelMutualInfo_avgChannel_binaryZAVC_true_le (p : PMF Bool) :
    channelMutualInfo p (avgChannel binaryZAVC (PMF.pure true)) ≤ 1 - (p true).toReal := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hout_le :
      pmfShannonEntropyReal (channelOutputPMF p (avgChannel binaryZAVC (PMF.pure true))) ≤
        Real.log 2 := by
    simpa [Fintype.card_bool] using
      pmfShannonEntropyReal_le_log_card (channelOutputPMF p (avgChannel binaryZAVC (PMF.pure true)))
  rw [channelMutualInfo_def, avgChannel_binaryZAVC_true_condEnt, sub_div,
    mul_div_cancel_right₀ _ hlog2_pos.ne']
  linarith [(div_le_one hlog2_pos).mpr hout_le]

/-- `binaryZAVC` has strictly positive average-error capacity: `0 < avcAvgCapacity binaryZAVC`. -/
theorem avcAvgCapacity_binaryZAVC_pos : 0 < avcAvgCapacity binaryZAVC := by
  rw [avcAvgCapacity_eq_minAvgChannelCapacity_of_not_isSymmetrizable not_isSymmetrizable_binaryZAVC]
  exact minAvgChannelCapacity_pos_of_not_isSymmetrizable not_isSymmetrizable_binaryZAVC

/-- `binaryZAVC` has average-error capacity strictly below `1`: `avcAvgCapacity binaryZAVC < 1`. -/
theorem avcAvgCapacity_binaryZAVC_lt_one : avcAvgCapacity binaryZAVC < 1 := by
  have hle : avcAvgCapacity binaryZAVC ≤ infoCapacity (avgChannel binaryZAVC (PMF.pure true)) :=
    avcAvgCapacity_le_infoCapacity_avgChannel binaryZAVC (PMF.pure true)
  suffices hinfo : infoCapacity (avgChannel binaryZAVC (PMF.pure true)) ≤ 9 / 10 by linarith
  rw [infoCapacity_def]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  dsimp only
  rcases le_total (p true).toReal (1 / 4) with hp | hp
  · have hent_le : pmfEntropyBase 2 p ≤ 9 / 10 := by
      have hp0 : (p false).toReal = 1 - (p true).toReal := by
        have hsum := p.sum_toReal_eq_one
        rw [Fintype.sum_bool] at hsum
        linarith
      rw [pmfEntropyBase_def, Nat.cast_ofNat, Fintype.sum_bool, hp0]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      have hbin_le : Real.binEntropy (p true).toReal ≤ Real.binEntropy (1 / 4) :=
        Real.binEntropy_strictMonoOn.monotoneOn
          ⟨ENNReal.toReal_nonneg, by linarith⟩ ⟨by norm_num, by norm_num⟩ hp
      have hbin_quarter : Real.binEntropy (1 / 4) ≤ 6 / 10 := by
        rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
        dsimp only
        have hlog14 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
          rw [one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          norm_num
        have h34 : (1 : ℝ) - 1 / 4 = (4 / 3 : ℝ)⁻¹ := by norm_num
        have hlog34 : Real.log ((4 / 3 : ℝ)⁻¹) = -Real.log (4 / 3) := Real.log_inv (4 / 3)
        have hlog43 : Real.log (4 / 3) ≤ 1 / 3 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        have hlog2_lt : Real.log 2 < 70 / 100 := by linarith [Real.log_two_lt_d9]
        rw [h34, hlog14, hlog34]
        linarith
      exact (div_le_div_of_nonneg_right hbin_le hlog2_pos.le).trans
        ((div_le_iff₀ hlog2_pos).mpr (by nlinarith))
    exact (channelMutualInfo_le_pmfEntropyBase_two p _).trans hent_le
  · exact (channelMutualInfo_avgChannel_binaryZAVC_true_le p).trans (by linarith)

/-- **Three-regime `Bool` AVC capacity dichotomy**: exhibits three channels on `AVC Bool Bool Bool`
covering symmetrizable zero-capacity, non-symmetrizable strictly interior capacity (`0 < C < 1`),
and non-symmetrizable unit capacity (`C = 1`). -/
theorem exists_bool_avc_capacity_dichotomy :
    ∃ W₀ W₁ W₂ : AVC Bool Bool Bool,
      (IsSymmetrizable W₀ ∧ avcAvgCapacity W₀ = 0) ∧
      (¬ IsSymmetrizable W₁ ∧ 0 < avcAvgCapacity W₁ ∧ avcAvgCapacity W₁ < 1) ∧
      (¬ IsSymmetrizable W₂ ∧ avcAvgCapacity W₂ = 1) :=
  ⟨constAVC (PMF.uniformFintype Bool), binaryZAVC, noiselessAVC,
    ⟨isSymmetrizable_constAVC_bool _, avcAvgCapacity_constAVC_bool _⟩,
    ⟨not_isSymmetrizable_binaryZAVC, avcAvgCapacity_binaryZAVC_pos,
      avcAvgCapacity_binaryZAVC_lt_one⟩,
    ⟨not_isSymmetrizable_noiselessAVC_bool, avcAvgCapacity_noiselessAVC_bool⟩⟩

end BinaryWitnesses

end PaperLib.InformationTheory

end
