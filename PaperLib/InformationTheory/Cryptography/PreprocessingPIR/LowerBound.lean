module

public import CslibFrontier.Crypto.Protocols.PIR.Preprocessing.Basic
public import CslibFrontier.Probability.Entropy.Fano

import CslibFrontier.Probability.Conditioning
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Convex.Jensen

/-!
# The Corrigan-Gibbs–Kogan lower bound for preprocessing PIR

For a client-preprocessing single-server PIR scheme
(`Cslib.Crypto.Protocols.PIR.Preprocessing.Scheme`) on databases `x : ι → Bool` with `n = |ι|`,
whose client keeps a hint of `S = log₂ |H|` bits and whose server probes at most `T` database
positions non-adaptively per online query, single-query privacy forces
`S (T + 1) + T ≥ ∑ᵢ (1 - h₂(δᵢ))`, where `δᵢ` is the single-query error probability at index `i`
and `h₂` is the binary entropy in bits (Corrigan-Gibbs and Kogan, EUROCRYPT 2020, Theorem 1; see
also Beimel, Ishai and Malkin, CRYPTO 2000, for the original preprocessing lower bounds).
For perfectly correct schemes this gives `n ≤ S (T + 1) + T`, so `S T = Ω(n)`.

The proof is elementary and has no slack. Let `X` be a uniform database and `H` the hint. For a
uniformly random ordering `σ` of `ι`, the chain rule gives
`∑ᵢ (1 - H(Xᵢ | H, X_{<σ i})) ≤ n - H(X | H) ≤ S` for every `σ`. If the query for index `i`
probes a set `P ∌ i`, then with probability `1 / (|P| + 1) ≥ 1 / (T + 1)` over `σ` every probed
position precedes `i`; on that event, conditioning reduces entropy and Fano's inequality bound
`H(Xᵢ | H, X_{<σ i})` by `h₂` of the decoding error. Averaging, applying Jensen's inequality to
`h₂`, and using single-query privacy to bound `∑ᵢ Pr[i ∈ probes] = E_sim |probes| ≤ T` yields the
bound.

## Main definitions

* `PaperLib.InformationTheory.Cryptography.PreprocessingPIR.NonAdaptiveProbing`: a bound `T` on
  the database positions probed by the server per query.
* `PaperLib.InformationTheory.Cryptography.PreprocessingPIR.singleQueryErrorProb`: the error
  probability of a single online query on a uniformly random database.
* `PaperLib.InformationTheory.Cryptography.PreprocessingPIR.IsSingleQueryPrivateWith`: the first
  query message is distributed as a fixed simulator, for every database and index.

## Main results

* `PaperLib.InformationTheory.Cryptography.PreprocessingPIR.preprocessingPIR_lowerBound_avg`:
  `∑ᵢ (1 - h₂(δᵢ)) ≤ log₂ |H| (T + 1) + T`.
* `PaperLib.InformationTheory.Cryptography.PreprocessingPIR.preprocessingPIR_lowerBound`:
  `n (1 - h₂(δ)) ≤ log₂ |H| (T + 1) + T` for errors at most `δ ≤ 1/2`.
* `PaperLib.InformationTheory.Cryptography.PreprocessingPIR.preprocessingPIR_lowerBound_perfect`,
  `preprocessingPIR_lowerBound_perfect_logb`: `n ≤ S (T + 1) + T` for perfectly correct schemes.
* `PaperLib.InformationTheory.Cryptography.PreprocessingPIR.preprocessingPIR_ST_lowerBound`,
  `preprocessingPIR_max_lowerBound`: `n ≤ S T + S + T`, `n ≤ 3 S T` and
  `n + 1 ≤ (max S T + 1) ^ 2`.
* `singleQueryErrorProb_eq_zero_of_isCorrect`,
  `isSingleQueryPrivateWith_of_isPerfectlyPrivateWith`: perfect correctness and adaptive privacy
  specialize to the single-query notions.

## Implementation notes

The hint size is measured by `Real.logb 2 (Fintype.card H)` (or `Nat.clog 2 (Fintype.card H)`),
which upper-bounds the hint entropy. The random ordering is an equivalence `ι ≃ Fin n`. The
non-vacuity witness is a two-bit scheme storing the parity `x 0 ^^ x 1`, with `S = T = 1`.

## References

- H. Corrigan-Gibbs and D. Kogan, *Private Information Retrieval with Sublinear Online Time*,
  EUROCRYPT 2020, Theorem 1, doi:10.1007/978-3-030-45721-1_3, OpenAlex:W2918752259.
- A. Beimel, Y. Ishai and T. Malkin, *Reducing the Servers' Computation in Private Information
  Retrieval: PIR with Preprocessing*, CRYPTO 2000, doi:10.1007/3-540-44598-6_4,
  OpenAlex:W1514221954.
- M. Zhou, A. Park, W. Zheng and E. Shi, *Piano: Extremely Simple, Single-Server PIR with
  Sublinear Server Computation*, IEEE S&P 2024, doi:10.1109/SP54263.2024.00055,
  OpenAlex:W4402264489 (the client-preprocessing model).
-/

public section

namespace PaperLib.InformationTheory.Cryptography.PreprocessingPIR

open Finset Cslib Cslib.Probability.PMF

section Core

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Restriction of a database to the coordinates in `s`, padded with `false`. -/
private def restrictTo (s : Finset ι) (x : ι → Bool) : ι → Bool :=
  fun j => if j ∈ s then x j else false

/-- The coordinates strictly before `i` in the ordering `σ`. -/
private def before (σ : ι ≃ Fin (Fintype.card ι)) (i : ι) : Finset ι :=
  univ.filter fun j => σ j < σ i

/-- The conditional entropy of the bit `x i` given the restriction of `x` to `s`, under `μ`. -/
private noncomputable def condBit (μ : PMF (ι → Bool)) (s : Finset ι) (i : ι) : ℝ :=
  conditionalEntropy (μ.map fun x => (restrictTo s x, x i))

omit [Fintype ι] in
private theorem restrictTo_restrictTo {s t : Finset ι} (hst : s ⊆ t) (x : ι → Bool) :
    restrictTo s (restrictTo t x) = restrictTo s x := by
  funext j
  by_cases hj : j ∈ s
  · simp [restrictTo, hj, hst hj]
  · simp [restrictTo, hj]

/-- Chain-rule subadditivity along the ordering `σ`: `H(X) ≤ ∑ᵢ H(Xᵢ | X_{before σ i})`. -/
private theorem entropy_le_sum_condBit (μ : PMF (ι → Bool)) (σ : ι ≃ Fin (Fintype.card ι)) :
    entropy μ ≤ ∑ i, condBit μ (before σ i) i := by
  have key : ∀ k ≤ Fintype.card ι,
      entropy (μ.map (restrictTo (univ.filter fun j => (σ j : ℕ) < k))) ≤
        ∑ i ∈ univ.filter (fun j => (σ j : ℕ) < k), condBit μ (before σ i) i := by
    intro k
    induction k with
    | zero =>
      intro _
      have : restrictTo (univ.filter fun j => (σ j : ℕ) < 0) =
          Function.const (ι → Bool) (fun _ => false) := by
        funext x j; simp [restrictTo]
      rw [this, PMF.map_const]
      simp
    | succ k ih =>
      intro hk
      set s := univ.filter fun j => (σ j : ℕ) < k with hs
      set i := σ.symm ⟨k, hk⟩ with hi_def
      have hσi : (σ i : ℕ) = k := by simp [i]
      have hbefore : before σ i = s := by
        ext j; simp [before, s, Fin.lt_def, hσi]
      have hfilter : univ.filter (fun j => (σ j : ℕ) < k + 1) = insert i s := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, s]
        constructor
        · intro hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
          · exact Or.inr hj
          · left
            apply σ.injective
            exact Fin.ext (hj.trans hσi.symm)
        · rintro (rfl | hj)
          · omega
          · omega
      have hi : i ∉ s := by simp [s, hσi]
      rw [hfilter, sum_insert hi]
      have hmap : μ.map (restrictTo (insert i s)) =
          (μ.map fun x => (restrictTo s x, x i)).map (fun p => Function.update p.1 i p.2) := by
        rw [PMF.map_comp]
        congr 1
        funext x
        funext j
        by_cases hji : j = i
        · subst hji; simp [restrictTo]
        · simp [restrictTo, Function.update, hji]
      have h1 := entropy_map_le (μ.map fun x => (restrictTo s x, x i))
        (fun p => Function.update p.1 i p.2)
      have h2 : entropy (μ.map fun x => (restrictTo s x, x i)) =
          entropy (μ.map (restrictTo s)) + condBit μ s i := by
        simp only [condBit, conditionalEntropy, PMF.map_comp, Function.comp_def]
        ring
      rw [hbefore, ← hmap] at *
      have := ih (by omega)
      linarith
  have h := key _ le_rfl
  have hfull : univ.filter (fun j => (σ j : ℕ) < Fintype.card ι) = univ := by
    ext j; simp
  have hid : restrictTo (univ : Finset ι) = id := by
    funext x j; simp [restrictTo]
  rwa [hfull, hid, PMF.map_id] at h

/-- Among the orderings of `ι`, at least a `1 / (|P| + 1)` fraction place every element of `P`
before `i ∉ P`. -/
private theorem card_le_mul_card_good (P : Finset ι) (i : ι) (hi : i ∉ P) :
    Fintype.card (ι ≃ Fin (Fintype.card ι)) ≤
      (P.card + 1) * (univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => P ⊆ before σ i).card := by
  set S := insert i P with hS
  have hSne : ∀ σ : ι ≃ Fin (Fintype.card ι), (S.image σ).Nonempty := fun σ => by simp [S]
  let f : (ι ≃ Fin (Fintype.card ι)) → ι := fun σ => σ.symm ((S.image σ).max' (hSne σ))
  have hfS : ∀ σ, f σ ∈ S := by
    intro σ
    obtain ⟨k, hk, hkm⟩ := mem_image.mp ((S.image σ).max'_mem (hSne σ))
    simp only [f, ← hkm, Equiv.symm_apply_apply]
    exact hk
  have hfmax : ∀ σ : ι ≃ Fin (Fintype.card ι), ∀ k ∈ S, σ k ≤ σ (f σ) := by
    intro σ k hk
    simp only [f, Equiv.apply_symm_apply]
    exact (S.image σ).le_max' _ (mem_image_of_mem σ hk)
  have hfswap : ∀ σ : ι ≃ Fin (Fintype.card ι), ∀ j ∈ S,
      f ((Equiv.swap i j).trans σ) = Equiv.swap i j (f σ) := by
    intro σ j hj
    have himg : S.image ((Equiv.swap i j).trans σ) = S.image σ := by
      ext m
      simp only [mem_image, Equiv.trans_apply]
      constructor
      · rintro ⟨k, hk, rfl⟩
        refine ⟨Equiv.swap i j k, ?_, rfl⟩
        rcases eq_or_ne k i with rfl | hki
        · simpa using hj
        rcases eq_or_ne k j with rfl | hkj
        · simp [S]
        · rwa [Equiv.swap_apply_of_ne_of_ne hki hkj]
      · rintro ⟨k, hk, rfl⟩
        refine ⟨Equiv.swap i j k, ?_, by simp⟩
        rcases eq_or_ne k i with rfl | hki
        · simpa using hj
        rcases eq_or_ne k j with rfl | hkj
        · simp [S]
        · rwa [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have hmax : (S.image ((Equiv.swap i j).trans σ)).max' (hSne _) =
        (S.image σ).max' (hSne σ) := by
      simp only [himg]
    simp only [f, hmax, Equiv.symm_trans_apply, Equiv.symm_swap]
  have hfiber : ∀ j ∈ S, (univ.filter fun σ => f σ = j).card =
      (univ.filter fun σ => f σ = i).card := by
    intro j hj
    refine Finset.card_nbij' (fun σ => (Equiv.swap i j).trans σ)
      (fun σ => (Equiv.swap i j).trans σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      rw [hfswap σ j hj, hσ, Equiv.swap_apply_right]
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ ⊢
      rw [hfswap σ j hj, hσ, Equiv.swap_apply_left]
    · intro σ _
      ext k; simp
    · intro σ _
      ext k; simp
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (ι ≃ Fin (Fintype.card ι))))
    (t := S) (f := f) (fun σ _ => hfS σ)
  rw [sum_congr rfl hfiber, sum_const, smul_eq_mul, card_insert_of_notMem hi] at hsum
  rw [← card_univ, hsum]
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro σ hσ
  simp only [mem_filter, mem_univ, true_and] at hσ ⊢
  intro k hk
  simp only [before, mem_filter, mem_univ, true_and]
  have hle := hfmax σ k (mem_insert_of_mem hk)
  rw [hσ] at hle
  refine lt_of_le_of_ne hle fun h => ?_
  exact hi (σ.injective h ▸ hk)

/-- Binary entropy in bits. -/
private noncomputable def h2 (e : ℝ) : ℝ := Real.binEntropy e / Real.log 2

private theorem h2_nonneg {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : 0 ≤ h2 e :=
  div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_nonneg one_le_two)

private theorem h2_le_one (e : ℝ) : h2 e ≤ 1 :=
  (div_le_one (Real.log_pos one_lt_two)).2 Real.binEntropy_le_log_two

/-- The probability under `μ` that the decoder `φ.1` misreads the bit `x i`. -/
private noncomputable def errProb (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : ℝ :=
  (μ.toOuterMeasure {x | φ.1 x ≠ x i}).toReal

omit [Fintype ι] [DecidableEq ι] in
private theorem errProb_nonneg (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : 0 ≤ errProb μ φ i :=
  ENNReal.toReal_nonneg

omit [Fintype ι] [DecidableEq ι] in
private theorem errProb_le_one (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) : errProb μ φ i ≤ 1 := by
  have h := toOuterMeasure_le_one μ {x | φ.1 x ≠ x i}
  have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
  simpa [errProb] using h'

private theorem condBit_le_one (μ : PMF (ι → Bool)) (s : Finset ι) (i : ι) :
    condBit μ s i ≤ 1 :=
  conditionalEntropy_bool_le_one _

/-- Conditioning on more coordinates and Fano's inequality: if every coordinate probed by the
decoder `φ.1` lies in `B`, then `H(Xᵢ | X_B) ≤ h₂(Pr[φ.1 X ≠ Xᵢ])`. -/
private theorem condBit_le_h2 (μ : PMF (ι → Bool)) (φ : ((ι → Bool) → Bool) × Finset ι)
    (i : ι) {B : Finset ι} (hPB : φ.2 ⊆ B)
    (hdep : ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x') :
    condBit μ B i ≤ h2 (errProb μ φ i) := by
  have h1 : condBit μ B i ≤ condBit μ φ.2 i := by
    have := conditionalEntropy_map_fst_ge (μ.map fun x => (restrictTo B x, x i))
      (restrictTo φ.2)
    rw [PMF.map_comp] at this
    simpa only [condBit, Function.comp_def, restrictTo_restrictTo hPB] using this
  have h2' := conditionalEntropy_map_le_binEntropy_add_mul_logb μ (fun x => x i)
    (restrictTo φ.2) φ.1
  have hset : {ω | φ.1 (restrictTo φ.2 ω) ≠ ω i} = {x | φ.1 x ≠ x i} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hdep (restrictTo φ.2 ω) ω (fun j hj => by simp [restrictTo, hj])]
  rw [hset] at h2'
  have hlog : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by norm_num
  rw [hlog, mul_zero, add_zero] at h2'
  exact h1.trans h2'

/-- The per-hint core inequality: averaging over a uniformly random ordering `σ` of `ι`, the
information `1 - H(Xᵢ | X_{before σ i})` is at least `1 / (T + 1)` times the decoding advantage
`1 - h₂(err)` of a decoder probing at most `T` coordinates other than `i`. -/
private theorem perHint_bound (μ : PMF (ι → Bool)) (ν : PMF (((ι → Bool) → Bool) × Finset ι))
    (T : ℕ) (i : ι)
    (hν : ∀ φ ∈ ν.support, φ.2.card ≤ T ∧
      ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x') :
    ∑ φ, (ν φ).toReal * ((1 - h2 (errProb μ φ i)) - if i ∈ φ.2 then 1 else 0) ≤
      ((T : ℝ) + 1) * ((∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit μ (before σ i) i)) /
        Fintype.card (ι ≃ Fin (Fintype.card ι))) := by
  set N := Fintype.card (ι ≃ Fin (Fintype.card ι)) with hN_def
  set Sc := ∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit μ (before σ i) i) with hSc
  have hN : (0 : ℝ) < N := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fintype.equivFin ι⟩
  have hS0 : 0 ≤ Sc := sum_nonneg fun σ _ => sub_nonneg.mpr (condBit_le_one _ _ _)
  have hR0 : 0 ≤ ((T : ℝ) + 1) * (Sc / N) := by positivity
  calc _ ≤ ∑ φ, (ν φ).toReal * (((T : ℝ) + 1) * (Sc / N)) := by
        apply sum_le_sum
        intro φ _
        by_cases hφ : ν φ = 0
        · simp [hφ]
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        obtain ⟨hcard, hdep⟩ := hν φ ((PMF.mem_support_iff _ _).mpr hφ)
        set e := errProb μ φ i
        have hh0 : 0 ≤ h2 e := h2_nonneg (errProb_nonneg _ _ _) (errProb_le_one _ _ _)
        have hh1 : h2 e ≤ 1 := h2_le_one e
        by_cases hiφ : i ∈ φ.2
        · simp only [hiφ, ite_true]
          linarith
        · simp only [hiφ, ite_false, sub_zero]
          have hgood := card_le_mul_card_good φ.2 i hiφ
          set G := univ.filter fun σ : ι ≃ Fin (Fintype.card ι) => φ.2 ⊆ before σ i
          have hsumG : (G.card : ℝ) * (1 - h2 e) ≤ Sc := by
            calc (G.card : ℝ) * (1 - h2 e) = ∑ σ ∈ G, (1 - h2 e) := by
                  rw [sum_const, nsmul_eq_mul]
              _ ≤ ∑ σ ∈ G, (1 - condBit μ (before σ i) i) := sum_le_sum fun σ hσ => by
                    have := condBit_le_h2 μ φ i (mem_filter.mp hσ).2 hdep
                    linarith
              _ ≤ Sc := sum_le_sum_of_subset_of_nonneg (subset_univ _)
                    (fun σ _ _ => sub_nonneg.mpr (condBit_le_one _ _ _))
          have hgood' : (N : ℝ) ≤ ((T : ℝ) + 1) * G.card := by
            have h1 : (N : ℝ) ≤ ((φ.2.card : ℝ) + 1) * G.card := by exact_mod_cast hgood
            have hc : (φ.2.card : ℝ) ≤ T := by exact_mod_cast hcard
            have hG : (0 : ℝ) ≤ G.card := by positivity
            nlinarith
          have key : (1 - h2 e) * N ≤ ((T : ℝ) + 1) * Sc :=
            calc (1 - h2 e) * N ≤ (1 - h2 e) * (((T : ℝ) + 1) * G.card) :=
                  mul_le_mul_of_nonneg_left hgood' (by linarith)
              _ = ((T : ℝ) + 1) * (G.card * (1 - h2 e)) := by ring
              _ ≤ ((T : ℝ) + 1) * Sc := mul_le_mul_of_nonneg_left hsumG (by positivity)
          rw [mul_div_assoc', le_div_iff₀ hN]
          exact key
    _ = ((T : ℝ) + 1) * (Sc / N) := by rw [← sum_mul, sum_toReal, one_mul]

end Core

/-- Jensen's inequality for the binary entropy (in bits). -/
private theorem sum_mul_h2_le {α : Type} [Fintype α] (w e : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) (he : ∀ a, 0 ≤ e a ∧ e a ≤ 1) :
    ∑ a, w a * h2 (e a) ≤ h2 (∑ a, w a * e a) := by
  have h := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := univ)
    (fun a _ => hw0 a) hw1 (fun a _ => Set.mem_Icc.mpr (he a))
  simp only [smul_eq_mul] at h
  simp only [h2, mul_div_assoc']
  rw [← sum_div]
  exact div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le

open Cslib.Crypto.Protocols.PIR.Preprocessing

/-- A **non-adaptive `T`-probe** structure on a client-preprocessing PIR scheme: each online query
`q` determines a set `probes q` of at most `T` database positions, and the server's answer to `q`
depends only on the database bits at those positions. -/
structure NonAdaptiveProbing {ι H R Q A : Type} (scheme : Scheme ι H R Q A) (T : ℕ) where
  /-- The database positions read by the server on query `q`. -/
  probes : Q → Finset ι
  /-- Every query probes at most `T` positions. -/
  card_probes_le : ∀ q, (probes q).card ≤ T
  /-- The answer to `q` depends only on the database bits at `probes q`. -/
  answer_depends_on_probes : ∀ (x x' : ι → Bool) (q : Q), (∀ i ∈ probes q, x i = x' i) →
    scheme.answer x q = scheme.answer x' q

variable {ι H R Q A : Type}

/-- The **single-query error probability** at index `i`: for a uniformly random database
`X ← U(ι → Bool)`, hint `h ← preprocess X` and query `(r, q) ← query h i`, the probability that
`reconstruct r (answer X q) ≠ X i`. -/
noncomputable def singleQueryErrorProb [Fintype ι] [DecidableEq ι] (scheme : Scheme ι H R Q A)
    (i : ι) : ℝ :=
  (((uniformOfFintype (ι → Bool)).bind fun x =>
    (ProbComp.eval (scheme.preprocess x)).bind fun h =>
      (ProbComp.eval (scheme.query h i)).map fun rq =>
        decide (scheme.reconstruct rq.1 (scheme.answer x rq.2) ≠ x i)) true).toReal

/-- **Single-query privacy** with simulator `sim`: for every database `x` and index `i`, the first
online query message (after `preprocess x`) is distributed exactly as `sim`. -/
def IsSingleQueryPrivateWith (scheme : Scheme ι H R Q A) (sim : ProbComp Q) : Prop :=
  ∀ (x : ι → Bool) (i : ι), ProbComp.eval (scheme.preprocess x >>= fun h =>
    Prod.snd <$> scheme.query h i) = ProbComp.eval sim

/-- A perfectly correct scheme has zero single-query error at every index. -/
theorem singleQueryErrorProb_eq_zero_of_isCorrect [Fintype ι] [DecidableEq ι]
    {scheme : Scheme ι H R Q A} (hc : scheme.IsCorrect) (i : ι) :
    singleQueryErrorProb scheme i = 0 := by
  rw [singleQueryErrorProb, ENNReal.toReal_eq_zero_iff]
  left
  rw [PMF.apply_eq_zero_iff]
  intro hmem
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
  obtain ⟨x, -, h, hh, ⟨r, q⟩, hrq, herr⟩ := hmem
  obtain ⟨h', hh'⟩ := (ProbComp.eval
    (scheme.refresh h i r (scheme.reconstruct r (scheme.answer x q)))).support_nonempty
  have hrun := (Scheme.isCorrect_iff scheme).mp hc x [i]
    [scheme.reconstruct r (scheme.answer x q)] (by
      simp only [Scheme.runQueries, Scheme.runQueriesFrom, Scheme.step, ProbComp.eval_bind,
        ProbComp.eval_pure, PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff]
      exact ⟨h, hh, _, ⟨_, ⟨(r, q), hrq, h', hh', rfl⟩, _, rfl, rfl⟩, rfl⟩)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hrun
  simp [hrun] at herr

/-- Adaptive perfect privacy implies single-query privacy. -/
theorem isSingleQueryPrivateWith_of_isPerfectlyPrivateWith {scheme : Scheme ι H R Q A}
    {sim : ProbComp Q} (hpriv : scheme.IsPerfectlyPrivateWith sim) :
    IsSingleQueryPrivateWith scheme sim := by
  intro x i
  let adv : AdaptiveServer ι Q A (Option Q) :=
    ⟨fun st => pure (st, i), fun _ q => pure (some q, scheme.answer x q)⟩
  have hv := hpriv (Option Q) adv x 1 none
  apply map_injective (Option.some_injective Q)
  convert hv using 1
  · simp only [Scheme.realAdaptiveView, Scheme.realAdaptiveFrom, Scheme.realAdaptiveStep, adv,
      ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.map_bind, PMF.pure_bind,
      PMF.bind_bind, PMF.bind_const, PMF.map_comp]
    rfl
  · simp [idealAdaptiveView, idealAdaptiveStep, adv]

section Assembly

variable [Fintype ι] [DecidableEq ι] [Fintype H]

/-- The joint law of the hint and a uniformly random database. -/
private noncomputable def hintJoint (scheme : Scheme ι H R Q A) : PMF (H × (ι → Bool)) :=
  ((uniformOfFintype (ι → Bool)).bind fun x =>
    (ProbComp.eval (scheme.preprocess x)).map (x, ·)).map Prod.swap

/-- The finite law of the decoder and probe set used by the online query at index `i`. -/
private noncomputable def probeKernel (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) (h : H) :
    PMF (((ι → Bool) → Bool) × Finset ι) :=
  (ProbComp.eval (scheme.query h i)).map fun rq =>
    (fun x => scheme.reconstruct rq.1 (scheme.answer x rq.2), probing.probes rq.2)

omit [Fintype ι] [DecidableEq ι] [Fintype H] in
private theorem probeKernel_support (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) (h : H) :
    ∀ φ ∈ (probeKernel scheme probing i h).support, φ.2.card ≤ T ∧
      ∀ x x' : ι → Bool, (∀ j ∈ φ.2, x j = x' j) → φ.1 x = φ.1 x' := by
  intro φ hφ
  obtain ⟨rq, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hφ
  refine ⟨probing.card_probes_le _, fun x x' hxx' => ?_⟩
  simp only
  rw [probing.answer_depends_on_probes x x' rq.2 hxx']

/-- Disintegration of the hint/database joint law. -/
private theorem sum_hintJoint (scheme : Scheme ι H R Q A) (G : H → (ι → Bool) → ℝ) :
    ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ x, (conditionalSnd (hintJoint scheme) h x).toReal * G h x =
      ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
        ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal * G h x := by
  have hJ : ∀ h x, (((hintJoint scheme).map Prod.fst) h).toReal *
      (conditionalSnd (hintJoint scheme) h x).toReal =
        (uniformOfFintype (ι → Bool) x).toReal *
          (ProbComp.eval (scheme.preprocess x) h).toReal := by
    intro h x
    rw [← ENNReal.toReal_mul, marginal_mul_conditionalSnd, ← ENNReal.toReal_mul]
    congr 1
    rw [hintJoint, show (Prod.swap : (ι → Bool) × H → H × (ι → Bool)) =
      ⇑(Equiv.prodComm (ι → Bool) H) from rfl, map_equiv_apply]
    exact bind_map_prodMk_apply _ _ (x, h)
  calc _ = ∑ h, ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
        ((ProbComp.eval (scheme.preprocess x) h).toReal * G h x) := by
        refine sum_congr rfl fun h _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_assoc, hJ, mul_assoc]
    _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm

/-- The single-query error probability as an average of per-hint decoding errors. -/
private theorem singleQueryErrorProb_eq (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (i : ι) :
    singleQueryErrorProb scheme i =
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal *
          errProb (conditionalSnd (hintJoint scheme) h) φ i := by
  classical
  have hmap : ∀ x h, ((ProbComp.eval (scheme.query h i)).map fun rq =>
      decide (scheme.reconstruct rq.1 (scheme.answer x rq.2) ≠ x i)) =
      (probeKernel scheme probing i h).map (fun φ => decide (φ.1 x ≠ x i)) := by
    intro x h
    rw [probeKernel, PMF.map_comp]
    rfl
  have hind : ∀ x h,
      (((probeKernel scheme probing i h).map (fun φ => decide (φ.1 x ≠ x i))) true).toReal =
        ∑ φ, (probeKernel scheme probing i h φ).toReal * (if φ.1 x ≠ x i then (1 : ℝ) else 0) := by
    intro x h
    rw [map_apply_toReal]
    refine sum_congr rfl fun φ _ => ?_
    by_cases hφ : φ.1 x = x i <;> simp [hφ]
  rw [singleQueryErrorProb]
  simp only [hmap]
  rw [bind_apply_toReal]
  simp only [bind_apply_toReal, hind]
  rw [← sum_hintJoint]
  refine sum_congr rfl fun h _ => ?_
  congr 1
  simp only [errProb, toOuterMeasure_toReal_eq_sum_ite, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun φ _ => sum_congr rfl fun x _ => ?_
  by_cases hx : φ.1 x = x i <;> simp [hx, mul_comm]

/-- The probability that the simulated query probes `i`, as an average over hints. -/
private theorem simProb_eq (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (i : ι) :
    ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal * (if i ∈ s then (1 : ℝ) else 0) =
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        ∑ φ, (probeKernel scheme probing i h φ).toReal * (if i ∈ φ.2 then (1 : ℝ) else 0) := by
  have hlaw : ∀ x, (ProbComp.eval sim).map probing.probes =
      (ProbComp.eval (scheme.preprocess x)).bind fun h =>
        (probeKernel scheme probing i h).map Prod.snd := by
    intro x
    rw [← hpriv x i, ProbComp.eval_bind, PMF.map_bind]
    congr 1
    funext h
    rw [ProbComp.eval_map, probeKernel, PMF.map_comp, PMF.map_comp]
    rfl
  set F : H → ℝ := fun h =>
    ∑ φ, (probeKernel scheme probing i h φ).toReal * (if i ∈ φ.2 then (1 : ℝ) else 0) with hF
  set L := ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal *
    (if i ∈ s then (1 : ℝ) else 0) with hL
  have hx : ∀ x, L = ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal * F h := by
    intro x
    rw [hL, hlaw x, sum_bind_mul]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_map_mul]
  calc L = ∑ x, (uniformOfFintype (ι → Bool) x).toReal * L := by
        rw [← sum_mul, sum_toReal, one_mul]
    _ = ∑ x, (uniformOfFintype (ι → Bool) x).toReal *
          ∑ h, (ProbComp.eval (scheme.preprocess x) h).toReal * F h :=
        sum_congr rfl fun x _ => by rw [← hx x]
    _ = ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
          ∑ x, (conditionalSnd (hintJoint scheme) h x).toReal * F h :=
        (sum_hintJoint scheme fun h _ => F h).symm
    _ = ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal * F h := by
        simp only [← sum_mul, sum_toReal, one_mul]

omit [Fintype H] in
/-- The expected number of probes of the simulated query is at most `T`. -/
private theorem sum_simProb_le (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q) :
    ∑ i, ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal *
      (if i ∈ s then (1 : ℝ) else 0) ≤ T := by
  rw [sum_comm]
  calc _ = ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal * (s.card : ℝ) :=
        sum_congr rfl fun s _ => by rw [← mul_sum]; simp
    _ ≤ ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal * T := by
        refine sum_le_sum fun s _ => ?_
        by_cases hs : ((ProbComp.eval sim).map probing.probes) s = 0
        · simp [hs]
        obtain ⟨q, -, rfl⟩ :=
          (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr hs)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast probing.card_probes_le q)
          ENNReal.toReal_nonneg
    _ = T := by rw [← sum_mul, sum_toReal, one_mul]

/-- The hint leaves at least `n - log₂ |H|` bits of entropy in the database. -/
private theorem card_sub_logb_le (scheme : Scheme ι H R Q A) :
    (Fintype.card ι : ℝ) - Real.logb 2 (Fintype.card H) ≤
      ∑ h, (((hintJoint scheme).map Prod.fst) h).toReal *
        entropy (conditionalSnd (hintJoint scheme) h) := by
  rw [← conditionalEntropy_eq_sum, conditionalEntropy]
  have h1 := entropy_map_le (hintJoint scheme) Prod.snd
  have h2 : (hintJoint scheme).map Prod.snd = uniformOfFintype (ι → Bool) := by
    rw [hintJoint, PMF.map_comp]
    exact map_fst_bind_pair _ _
  have h3 : entropy (uniformOfFintype (ι → Bool)) = Fintype.card ι := by
    rw [entropy_uniform]
    simp [Real.logb_pow]
  have h4 := entropy_le_log_card ((hintJoint scheme).map Prod.fst)
  rw [h2, h3] at h1
  linarith

end Assembly

section LowerBound

variable [Fintype ι] [DecidableEq ι] [Fintype H]

/-- **Corrigan-Gibbs–Kogan lower bound for preprocessing PIR, average-error form**
[Corrigan-Gibbs and Kogan, EUROCRYPT 2020, Theorem 1]: if a client-preprocessing PIR scheme with
`S = log₂ |H|` bits of hint is single-query private and its online server probes at most `T`
database positions non-adaptively per query, then
`∑ᵢ (1 - h₂(δᵢ)) ≤ S (T + 1) + T`, where `δᵢ` is the single-query error probability at index `i`
and `h₂ = Real.binEntropy / Real.log 2` is the binary entropy in bits. -/
theorem preprocessingPIR_lowerBound_avg (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) :
    ∑ i : ι, (1 - Real.binEntropy (singleQueryErrorProb scheme i) / Real.log 2) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  change ∑ i : ι, (1 - h2 (singleQueryErrorProb scheme i)) ≤ _
  set J := hintJoint scheme with hJ
  set p := J.map Prod.fst with hp
  set μ := conditionalSnd J with hμ
  set K := probeKernel scheme probing with hK
  set N := Fintype.card (ι ≃ Fin (Fintype.card ι)) with hN_def
  set S := Real.logb 2 (Fintype.card H) with hS
  set Pr : ι → ℝ := fun i => ∑ s, (((ProbComp.eval sim).map probing.probes) s).toReal *
    (if i ∈ s then (1 : ℝ) else 0) with hPr
  have hN : (0 : ℝ) < N := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Fintype.equivFin ι⟩
  have hp1 : ∑ h, (p h).toReal = 1 := sum_toReal p
  -- decoding advantage minus probing probability, per index
  have step1 : ∀ i, (1 - h2 (singleQueryErrorProb scheme i)) - Pr i ≤
      ∑ h, (p h).toReal * ∑ φ, (K i h φ).toReal *
        ((1 - h2 (errProb (μ h) φ i)) - if i ∈ φ.2 then 1 else 0) := by
    intro i
    have hjensen : ∑ h, (p h).toReal * ∑ φ, (K i h φ).toReal * h2 (errProb (μ h) φ i) ≤
        h2 (singleQueryErrorProb scheme i) := by
      rw [singleQueryErrorProb_eq scheme probing i]
      have hw1 : ∑ a : H × (((ι → Bool) → Bool) × Finset ι),
          (p a.1).toReal * (K i a.1 a.2).toReal = 1 := by
        rw [Fintype.sum_prod_type]
        simp only [← mul_sum, sum_toReal, mul_one]
      have := sum_mul_h2_le (fun a : H × (((ι → Bool) → Bool) × Finset ι) =>
          (p a.1).toReal * (K i a.1 a.2).toReal) (fun a => errProb (μ a.1) a.2 i)
        (fun a => by positivity) hw1
        (fun a => ⟨errProb_nonneg _ _ _, errProb_le_one _ _ _⟩)
      simpa only [Fintype.sum_prod_type, mul_sum, mul_assoc] using this
    have hPri : Pr i = ∑ h, (p h).toReal * ∑ φ, (K i h φ).toReal *
        (if i ∈ φ.2 then (1 : ℝ) else 0) := simProb_eq scheme probing sim hpriv i
    have hexpand : ∑ h, (p h).toReal * ∑ φ, (K i h φ).toReal *
        ((1 - h2 (errProb (μ h) φ i)) - if i ∈ φ.2 then 1 else 0) =
        1 - ∑ h, (p h).toReal * ∑ φ, (K i h φ).toReal * h2 (errProb (μ h) φ i) - Pr i := by
      rw [hPri]
      simp only [mul_sub, sum_sub_distrib, mul_one, sum_toReal, hp1]
    rw [hexpand]
    linarith
  -- the information budget
  have hσ : ∀ σ : ι ≃ Fin (Fintype.card ι),
      ∑ h, (p h).toReal * ∑ i, (1 - condBit (μ h) (before σ i) i) ≤ S := by
    intro σ
    have hent := card_sub_logb_le scheme
    calc _ ≤ ∑ h, (p h).toReal * ((Fintype.card ι : ℝ) - entropy (μ h)) := by
          refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have := entropy_le_sum_condBit (μ h) σ
          simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
          linarith
      _ = (Fintype.card ι : ℝ) - ∑ h, (p h).toReal * entropy (μ h) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul]
      _ ≤ S := by linarith
  have step3 : ∑ i, ∑ h, (p h).toReal * (((T : ℝ) + 1) *
      ((∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit (μ h) (before σ i) i)) / N)) ≤
        ((T : ℝ) + 1) * S := by
    have hreorder : ∑ i, ∑ h, (p h).toReal * (((T : ℝ) + 1) *
        ((∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit (μ h) (before σ i) i)) / N)) =
        ((T : ℝ) + 1) / N * ∑ σ : ι ≃ Fin (Fintype.card ι),
          ∑ h, (p h).toReal * ∑ i, (1 - condBit (μ h) (before σ i) i) := by
      simp only [sum_div, mul_sum]
      rw [sum_comm]
      refine (sum_congr rfl fun h _ => sum_comm).trans ?_
      rw [sum_comm]
      refine sum_congr rfl fun σ _ => sum_congr rfl fun h _ => sum_congr rfl fun i _ => ?_
      ring
    rw [hreorder]
    calc _ ≤ ((T : ℝ) + 1) / N * ∑ _σ : ι ≃ Fin (Fintype.card ι), S :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hσ σ) (by positivity)
      _ = ((T : ℝ) + 1) * S := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← hN_def]
          field_simp
  have hPrT : ∑ i, Pr i ≤ T := sum_simProb_le scheme probing sim
  calc ∑ i, (1 - h2 (singleQueryErrorProb scheme i)) =
        ∑ i, ((1 - h2 (singleQueryErrorProb scheme i)) - Pr i) + ∑ i, Pr i := by
        rw [← sum_add_distrib]
        simp
    _ ≤ ∑ i, ∑ h, (p h).toReal * (((T : ℝ) + 1) *
          ((∑ σ : ι ≃ Fin (Fintype.card ι), (1 - condBit (μ h) (before σ i) i)) / N)) + T := by
        refine add_le_add (sum_le_sum fun i _ => (step1 i).trans ?_) hPrT
        exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
          (perHint_bound (μ h) (K i h) T i (probeKernel_support scheme probing i h))
          ENNReal.toReal_nonneg
    _ ≤ ((T : ℝ) + 1) * S + T := by linarith
    _ = S * ((T : ℝ) + 1) + T := by ring

/-- **Corrigan-Gibbs–Kogan lower bound for preprocessing PIR with error `δ`**
[Corrigan-Gibbs and Kogan, EUROCRYPT 2020, Theorem 1]: if every single-query error probability is
at most `δ ∈ [0, 1/2]`, then `n (1 - h₂(δ)) ≤ S (T + 1) + T` with `S = log₂ |H|` and `n = |ι|`. -/
theorem preprocessingPIR_lowerBound (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (herr : ∀ i, singleQueryErrorProb scheme i ≤ δ) :
    (Fintype.card ι : ℝ) * (1 - Real.binEntropy δ / Real.log 2) ≤
      Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  refine le_trans ?_ (preprocessingPIR_lowerBound_avg scheme probing sim hpriv)
  have hδ' : δ ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨hδ0, by simpa [one_div] using hδ⟩
  have hmono : ∀ i, Real.binEntropy (singleQueryErrorProb scheme i) ≤ Real.binEntropy δ :=
    fun i => Real.binEntropy_strictMonoOn.monotoneOn
      ⟨ENNReal.toReal_nonneg, (herr i).trans hδ'.2⟩ hδ' (herr i)
  calc (Fintype.card ι : ℝ) * (1 - Real.binEntropy δ / Real.log 2) =
        ∑ _i : ι, (1 - Real.binEntropy δ / Real.log 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun i _ => by
        have := div_le_div_of_nonneg_right (hmono i) (Real.log_pos one_lt_two).le
        linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem logb_card_le_clog :
    Real.logb 2 (Fintype.card H) ≤ Nat.clog 2 (Fintype.card H) := by
  rcases Nat.eq_zero_or_pos (Fintype.card H) with h0 | hpos
  · simp [h0]
  have hle : (Fintype.card H : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Fintype.card H) := by
    exact_mod_cast Nat.le_pow_clog one_lt_two _
  calc Real.logb 2 (Fintype.card H) ≤ Real.logb 2 ((2 : ℝ) ^ Nat.clog 2 (Fintype.card H)) :=
        Real.logb_le_logb_of_le one_lt_two (by exact_mod_cast hpos) hle
    _ = Nat.clog 2 (Fintype.card H) := by simp [Real.logb_pow]

omit [DecidableEq ι] in
/-- **Perfect-correctness lower bound for preprocessing PIR, real form**: a perfectly correct,
single-query private scheme with `T` non-adaptive probes satisfies `n ≤ log₂ |H| (T + 1) + T`. -/
theorem preprocessingPIR_lowerBound_perfect_logb (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect) :
    (Fintype.card ι : ℝ) ≤ Real.logb 2 (Fintype.card H) * ((T : ℝ) + 1) + T := by
  classical
  have h := preprocessingPIR_lowerBound scheme probing sim hpriv le_rfl (by norm_num)
    (fun i => (singleQueryErrorProb_eq_zero_of_isCorrect hc i).le)
  simpa using h

omit [DecidableEq ι] in
/-- **Perfect-correctness lower bound for preprocessing PIR** [Corrigan-Gibbs and Kogan,
EUROCRYPT 2020, Theorem 1]: with `S = ⌈log₂ |H|⌉` hint bits,
`n ≤ S (T + 1) + T`. -/
theorem preprocessingPIR_lowerBound_perfect (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect) :
    Fintype.card ι ≤ Nat.clog 2 (Fintype.card H) * (T + 1) + T := by
  classical
  have h := preprocessingPIR_lowerBound_perfect_logb scheme probing sim hpriv hc
  have hlog : Real.logb 2 (Fintype.card H) ≤ Nat.clog 2 (Fintype.card H) := logb_card_le_clog
  have hT : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
  have : (Fintype.card ι : ℝ) ≤ (Nat.clog 2 (Fintype.card H) : ℝ) * ((T : ℝ) + 1) + T := by
    nlinarith
  exact_mod_cast this

omit [DecidableEq ι] in
/-- The `S · T` form of the preprocessing PIR lower bound: `n ≤ S T + S + T`, and hence
`n ≤ 3 S T` once `S, T ≥ 1`, where `S = ⌈log₂ |H|⌉`. -/
theorem preprocessingPIR_ST_lowerBound (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect) :
    Fintype.card ι ≤ Nat.clog 2 (Fintype.card H) * T + Nat.clog 2 (Fintype.card H) + T ∧
      (1 ≤ Nat.clog 2 (Fintype.card H) → 1 ≤ T →
        Fintype.card ι ≤ 3 * Nat.clog 2 (Fintype.card H) * T) := by
  classical
  have h := preprocessingPIR_lowerBound_perfect scheme probing sim hpriv hc
  refine ⟨by linarith [Nat.mul_succ (Nat.clog 2 (Fintype.card H)) T], fun hS hT => ?_⟩
  nlinarith [Nat.mul_succ (Nat.clog 2 (Fintype.card H)) T]

omit [DecidableEq ι] in
/-- The square-root form of the preprocessing PIR lower bound:
`n + 1 ≤ (max S T + 1) ^ 2`, where `S = ⌈log₂ |H|⌉`. -/
theorem preprocessingPIR_max_lowerBound (scheme : Scheme ι H R Q A) {T : ℕ}
    (probing : NonAdaptiveProbing scheme T) (sim : ProbComp Q)
    (hpriv : IsSingleQueryPrivateWith scheme sim) (hc : scheme.IsCorrect) :
    Fintype.card ι + 1 ≤ (max (Nat.clog 2 (Fintype.card H)) T + 1) ^ 2 := by
  classical
  have h := preprocessingPIR_lowerBound_perfect scheme probing sim hpriv hc
  have hS := le_max_left (Nat.clog 2 (Fintype.card H)) T
  have hT := le_max_right (Nat.clog 2 (Fintype.card H)) T
  have hmul : (Nat.clog 2 (Fintype.card H) + 1) * (T + 1) ≤
      (max (Nat.clog 2 (Fintype.card H)) T + 1) * (max (Nat.clog 2 (Fintype.card H)) T + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  nlinarith

end LowerBound

section Example

/-- A two-bit scheme storing the parity hint `x 0 ^^ x 1`: the client queries a uniformly random
position `j`, and recovers `x i` either directly (`j = i`) or by XOR with the hint. -/
private noncomputable def parityScheme :
    Scheme (Fin 2) Bool (Bool × Fin 2 × Fin 2) (Fin 2) Bool where
  preprocess x := pure (x 0 ^^ x 1)
  query h i := (fun j => ((h, i, j), j)) <$> ProbComp.uniform (Fin 2)
  answer x j := x j
  reconstruct r a := if r.2.2 = r.2.1 then a else a ^^ r.1
  refresh h _ _ _ := pure h

private def parityProbing : NonAdaptiveProbing parityScheme 1 where
  probes j := {j}
  card_probes_le _ := by simp
  answer_depends_on_probes x x' q h := h q (Finset.mem_singleton_self q)

private theorem parityScheme_private :
    IsSingleQueryPrivateWith parityScheme (ProbComp.uniform (Fin 2)) := by
  intro x i
  simp only [parityScheme, Fin.isValue, Functor.map_map, id_map', pure_bind,
    ProbComp.eval_uniform]

private theorem parityScheme_isCorrect : parityScheme.IsCorrect := by
  refine Scheme.isCorrect_of_forall_preprocess fun x is h₀ hh₀ => ?_
  have hh : h₀ = (x 0 ^^ x 1) := by simpa [parityScheme] using hh₀
  subst hh
  induction is with
  | nil => exact Scheme.isCorrectFrom_nil _ _ _
  | cons i is ih =>
    refine Scheme.isCorrectFrom_cons fun h' β hmem => ?_
    simp only [Scheme.step, parityScheme, Fin.isValue, bind_pure_comp, map_pure, Functor.map_map,
      ProbComp.eval_map, ProbComp.eval_uniform, PMF.support_map, Set.mem_image, PMF.mem_support_iff,
      uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat, ne_eq, ENNReal.inv_eq_zero,
      ENNReal.ofNat_ne_top, not_false_eq_true, Prod.mk.injEq, true_and, exists_and_left,
      Fin.exists_fin_two, Bool.bne_self_left] at hmem
    obtain ⟨rfl, hβ⟩ := hmem
    refine ⟨?_, ih⟩
    fin_cases i <;> rcases hβ with rfl | rfl <;> simp [Bool.xor_left_comm]

/-- Non-vacuity: the parity-hint scheme is perfectly correct, single-query private, and probes one
position per query, so `preprocessingPIR_lowerBound_perfect` applies with `n = 2`, `S = 1`,
`T = 1`: `2 ≤ 1 * (1 + 1) + 1`. -/
example : Fintype.card (Fin 2) ≤ Nat.clog 2 (Fintype.card Bool) * (1 + 1) + 1 :=
  preprocessingPIR_lowerBound_perfect parityScheme parityProbing _ parityScheme_private
    parityScheme_isCorrect

end Example

end PaperLib.InformationTheory.Cryptography.PreprocessingPIR
