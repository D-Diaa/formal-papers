module

public import Mathlib.LinearAlgebra.Lagrange
public import PaperLib.InformationTheory.Cryptography.WiretapII.Basic
public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.QaryEntropy
public import TauCeti.InformationTheory.Coding.Duality

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Ramp Secret Sharing Schemes, Yamamoto's Share-Size Lower Bound, and Wiretap II Duality

This module formalizes information-theoretic $(t, r)$-ramp secret sharing schemes
(Blakley–Meadows 1984; Yamamoto 1986), Yamamoto's share-entropy and share-cardinality lower bounds,
the Blakley–Meadows / Franklin–Yung (1992) polynomial ramp scheme achieving exact linear
equivocation, Lagrange reconstruction, $t$-perfect secrecy, and Yamamoto sharpness, together with
the exact duality bridge between nested linear-code ramp schemes $C_2 \le C_1$ and the
Ozarow–Wyner (1984) / Wei (1991) wiretap channel II.

## Main definitions

* `IsRampScheme`: $(t, r)$-ramp secret sharing scheme on a probability space $(\Omega, P)$ where
  every coalition of size $\ge r$ determines the secret ($H_2(S \mid V_A) = 0$) and every coalition
  of size $\le t$ learns nothing about the secret ($H_2(S \mid V_A) = H_2(S)$).
* `IsLinearRampScheme`: linear $(t, r)$-ramp scheme whose equivocation decreases linearly from
  $H_2(S)$ to $0$ over intermediate coalition sizes $t \le |A| \le r$.
* `rampSecret`, `rampShare`, `rampSecretLinearMap`, `rampRandomness`, `rampSecretSection`,
  `rampTapEnc`, `rampReconstruct`: the Blakley–Meadows / Franklin–Yung polynomial ramp scheme over
  a finite field $F$ using `Polynomial.degreeLT F r` and `Lagrange.interpolate`.

## Main results

* `yamamoto_shareEntropy_lower_bound`: **Yamamoto's Theorem 1 (1986)** showing
  $H_2(S) \le \sum_{i \in B} H_2(V_i)$ whenever `Disjoint A B`, `A.card = t`, and `B.card = r - t`.
* `yamamoto_max_shareEntropy_ge`, `yamamoto_card_secret_le_pow`,
  `yamamoto_card_secret_le_pow_of_uniform`: max-share entropy lower bound
  $H_2(S) / (r - t) \le H_2(V_i)$ and share-size cardinality bound $|S| \le |V_i|^{r - t}$.
* `exists_injective_rampPoints`, `blakleyMeadows_franklinYung_isLinearRampScheme`,
  `blakleyMeadows_franklinYung_reconstruct`, `blakleyMeadows_franklinYung_hasPerfectSecrecy`,
  `blakleyMeadows_franklinYung_yamamoto_sharp`, `blakleyMeadows_franklinYung_rampScheme`: complete
  analysis of the polynomial $(t, r, n)$-ramp scheme with $L = r - t$ packed secrets, proving
  linear equivocation, deterministic Lagrange reconstruction, $t$-perfect secrecy for every prior
  secret distribution, and exact Yamamoto sharpness $H_2(V_i) = \log_2 |F| = H_2(S) / (r - t)$.
* `rampScheme_wiretapII_duality`, `nestedLinearCode_equivocation_top_eq_wiretapEquivocationBits`,
  `nestedLinearCode_isRampScheme`: exact primal shortening, dual puncturing, and dual shortening
  equivocation and mutual-information formulas for nested linear codes $C_2 \le C_1$, recovering
  `WiretapII.cosetWiretap_equivocation_eq` at $C_1 = \top$ and establishing the ramp thresholds
  $t = d_1(C_2^\perp) - 1$ and $r = |\iota| - d_1(C_1) + 1$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* G. R. Blakley and Catherine A. Meadows, *Security of Ramp Schemes*, Advances in Cryptology —
  CRYPTO '84, Lecture Notes in Computer Science 196, Springer (1985), 242–268,
  `doi:10.1007/3-540-39568-7_20`.
* Hirosuke Yamamoto, *Secret sharing system using $(k, L, n)$ threshold scheme*, Electronics and
  Communications in Japan (Part I: Communications) 69 (1986), no. 9, 46–54,
  `doi:10.1002/ecja.4410690906`.
* Matthew K. Franklin and Moti Yung, *Communication complexity of secure computation*, Proc. 24th
  Annual ACM Symposium on Theory of Computing (STOC '92), 699–710,
  `doi:10.1145/129712.129780`.
* Lawrence H. Ozarow and Aaron D. Wyner, *Wire-Tap Channel II*, AT&T Bell Laboratories Technical
  Journal 63 (1984), no. 10, 2135–2157, `doi:10.1002/j.1538-7305.1984.tb00072.x`.
* Victor K. Wei, *Generalized Hamming weights for linear codes*, IEEE Trans. Inform. Theory
  37 (1991), no. 5, 1412–1418, `doi:10.1109/18.133259`.
* Jun Kurihara, Tomohiko Uyematsu, and Ryutaroh Matsumoto, *Secret sharing schemes based on linear
  codes can be precisely characterized by the relative generalized Hamming weight*, IEICE Trans.
  Fundamentals E95-A (2012), no. 11, 2067–2075, `doi:10.1587/transfun.e95.a.2067`.

## Tags

secret sharing, ramp scheme, Yamamoto bound, Blakley-Meadows, Franklin-Yung, packed secret sharing,
Lagrange interpolation, wiretap channel II, nested linear codes, generalized Hamming weights
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory InformationTheory TauCeti

namespace PaperLib.InformationTheory.Cryptography.SecretSharing

/-! ### Layer 1: Ramp Secret Sharing Definitions and Yamamoto's Lower Bound -/

section RampDefinitions

variable {Ω Party Secret : Type*} {Share : Party → Type*}
  [DecidableEq Party] [MeasurableSpace Ω]
  [Fintype Secret] [MeasurableSpace Secret]
  [∀ i, Fintype (Share i)] [∀ i, MeasurableSpace (Share i)]

/-- A `(t, r)`-ramp secret sharing scheme (Blakley–Meadows 1984, Yamamoto 1986) on a probability
space `(Ω, P)` with secret `S : Ω → Secret` and shares `V : ∀ i : Party, Ω → Share i`: every
coalition `A` with `r ≤ A.card` uniquely determines `S` (`H₂(S | V_A) = 0`), and every coalition
`A` with `A.card ≤ t` obtains zero information about `S` (`H₂(S | V_A) = H₂(S)`). -/
def IsRampScheme (t r : ℕ) (S : Ω → Secret) (V : ∀ i : Party, Ω → Share i)
    (P : Measure Ω) : Prop :=
  (∀ A : Finset Party, r ≤ A.card →
      measureCondEntropyBits S (fun ω (i : A) ↦ V i ω) P = 0) ∧
    (∀ A : Finset Party, A.card ≤ t →
      measureCondEntropyBits S (fun ω (i : A) ↦ V i ω) P = measureEntropyBits S P)

/-- Definitional unfolding of `IsRampScheme`. -/
theorem isRampScheme_def (t r : ℕ) (S : Ω → Secret) (V : ∀ i : Party, Ω → Share i)
    (P : Measure Ω) :
    IsRampScheme t r S V P =
      ((∀ A : Finset Party, r ≤ A.card →
          measureCondEntropyBits S (fun ω (i : A) ↦ V i ω) P = 0) ∧
        (∀ A : Finset Party, A.card ≤ t →
          measureCondEntropyBits S (fun ω (i : A) ↦ V i ω) P = measureEntropyBits S P)) := by
  rfl

/-- A linear `(t, r)`-ramp secret sharing scheme (Yamamoto 1986): a `(t, r)`-ramp scheme whose
base-2 conditional equivocation interpolates linearly between `H₂(S)` at `|A| = t` and `0` at
`|A| = r`. -/
def IsLinearRampScheme (t r : ℕ) (S : Ω → Secret) (V : ∀ i : Party, Ω → Share i)
    (P : Measure Ω) : Prop :=
  IsRampScheme t r S V P ∧
    ∀ A : Finset Party, t ≤ A.card → A.card ≤ r →
      measureCondEntropyBits S (fun ω (i : A) ↦ V i ω) P =
        ((r - A.card : ℕ) : ℝ) / ((r - t : ℕ) : ℝ) * measureEntropyBits S P

/-- Definitional unfolding of `IsLinearRampScheme`. -/
theorem isLinearRampScheme_def (t r : ℕ) (S : Ω → Secret) (V : ∀ i : Party, Ω → Share i)
    (P : Measure Ω) :
    IsLinearRampScheme t r S V P =
      (IsRampScheme t r S V P ∧
        ∀ A : Finset Party, t ≤ A.card → A.card ≤ r →
          measureCondEntropyBits S (fun ω (i : A) ↦ V i ω) P =
            ((r - A.card : ℕ) : ℝ) / ((r - t : ℕ) : ℝ) * measureEntropyBits S P) := by
  rfl

end RampDefinitions

section YamamotoBound

variable {Ω Party Secret : Type*} {Share : Party → Type*}
  [DecidableEq Party] [MeasurableSpace Ω]
  [Fintype Secret] [MeasurableSpace Secret] [MeasurableSingletonClass Secret]
  [∀ i, Fintype (Share i)] [∀ i, MeasurableSpace (Share i)]
  [∀ i, MeasurableSingletonClass (Share i)]

private lemma measureEntropyBits_comp_equiv {X Y : Type*}
    [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (e : X ≃ᵐ Y) {U : Ω → X} {P : Measure Ω} (hU : AEMeasurable U P) :
    measureEntropyBits (e ∘ U) P = measureEntropyBits U P := by
  rw [measureEntropyBits_apply, measureEntropyBits_apply, shannonEntropyRVReal_comp_equiv e hU]

private lemma measureCondEntropyBits_comp_equiv_left {X X' Y : Type*}
    [Fintype X] [MeasurableSpace X]
    [Fintype X'] [MeasurableSpace X'] [MeasurableSingletonClass X']
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (e : X ≃ᵐ X') {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    measureCondEntropyBits (e ∘ U) V P = measureCondEntropyBits U V P := by
  rw [measureCondEntropyBits_apply, measureCondEntropyBits_apply,
    condEntropyRVReal_comp_equiv_left e hU hV]

private lemma measureCondEntropyBits_comp_equiv_right {X Y Y' : Type*}
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y]
    [Fintype Y'] [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    (e : Y ≃ᵐ Y') {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    measureCondEntropyBits U (e ∘ V) P = measureCondEntropyBits U V P := by
  rw [measureCondEntropyBits_apply, measureCondEntropyBits_apply,
    condEntropyRVReal_comp_equiv_right e hU hV]

private def piUnionMeasurableEquiv {A B : Finset Party} (hAB : Disjoint A B) :
    (∀ i : (A ∪ B : Finset Party), Share i.1) ≃ᵐ
      (∀ i : B, Share i.1) × (∀ i : A, Share i.1) where
  toFun f :=
    (fun i ↦ f ⟨i.1, Finset.mem_union_right A i.2⟩,
      fun i ↦ f ⟨i.1, Finset.mem_union_left B i.2⟩)
  invFun p i :=
    if h : i.1 ∈ B then p.1 ⟨i.1, h⟩
    else p.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_right h⟩
  left_inv f := by
    funext ⟨i, hi⟩
    by_cases h : i ∈ B <;> simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext ⟨i, hi⟩
      simp [hi]
    · funext ⟨i, hi⟩
      have hnotB : i ∉ B := Finset.disjoint_left.mp hAB hi
      simp [hnotB]
  measurable_toFun :=
    (Measurable.of_eval fun i : B ↦
      measurable_pi_apply (⟨i.1, Finset.mem_union_right A i.2⟩ : (A ∪ B : Finset Party))).prodMk
    (Measurable.of_eval fun i : A ↦
      measurable_pi_apply (⟨i.1, Finset.mem_union_left B i.2⟩ : (A ∪ B : Finset Party)))
  measurable_invFun := by
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_
    change Measurable fun p : (∀ j : B, Share j.1) × (∀ j : A, Share j.1) ↦
      (if h : i ∈ B then p.1 ⟨i, h⟩
        else p.2 ⟨i, (Finset.mem_union.mp hi).resolve_right h⟩ : Share i)
    by_cases h : i ∈ B
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (⟨i, h⟩ : B)).comp measurable_fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply (⟨i, (Finset.mem_union.mp hi).resolve_right h⟩ : A)).comp
        measurable_snd

private def piInsertMeasurableEquiv {a : Party} {B : Finset Party} (ha : a ∉ B) :
    (∀ i : (insert a B : Finset Party), Share i.1) ≃ᵐ
      Share a × (∀ i : B, Share i.1) where
  toFun f :=
    (f ⟨a, Finset.mem_insert_self a B⟩,
      fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  invFun p i :=
    if h : i.1 = a then h.symm ▸ p.1
    else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  left_inv f := by
    funext ⟨i, hi⟩
    by_cases h : i = a
    · subst h; simp
    · simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · simp
    · funext ⟨i, hi⟩
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      simp [hne]
  measurable_toFun :=
    (measurable_pi_apply (⟨a, Finset.mem_insert_self a B⟩ : (insert a B : Finset Party))).prodMk
    (Measurable.of_eval fun i : B ↦
      measurable_pi_apply (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : (insert a B : Finset Party)))
  measurable_invFun := by
    refine Measurable.of_eval fun ⟨i, hi⟩ ↦ ?_
    change Measurable fun p : Share a × (∀ j : B, Share j.1) ↦
      if h : i = a then h.symm ▸ p.1 else p.2 ⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩
    by_cases h : i = a
    · subst h
      simpa only [↓reduceDIte] using measurable_fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply (⟨i, (Finset.mem_insert.mp hi).resolve_left h⟩ : B)).comp
        measurable_snd

private lemma measureEntropyBits_finset_le_sum {P : Measure Ω} [IsProbabilityMeasure P]
    {V : ∀ i : Party, Ω → Share i} (hV : ∀ i, AEMeasurable (V i) P) (B : Finset Party) :
    measureEntropyBits (fun ω (i : B) ↦ V i ω) P ≤ ∑ i ∈ B, measureEntropyBits (V i) P := by
  induction B using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hconst : (fun ω (i : (∅ : Finset Party)) ↦ V i ω) = fun _ ↦ default := by
      funext ω i
      exact absurd i.2 (Finset.notMem_empty i.1)
    rw [hconst, measureEntropyBits_apply, shannonEntropyRVReal_const, zero_div]
  | @insert a B ha ih =>
    let e := piInsertMeasurableEquiv (Share := Share) ha
    have hVB : AEMeasurable (fun ω (i : B) ↦ V i ω) P := AEMeasurable.of_eval fun i ↦ hV i.1
    have hVins : AEMeasurable (fun ω (i : (insert a B : Finset Party)) ↦ V i ω) P :=
      AEMeasurable.of_eval fun i ↦ hV i.1
    have hcomp : (e ∘ fun ω (i : (insert a B : Finset Party)) ↦ V i ω) =
        fun ω ↦ (V a ω, fun (i : B) ↦ V i ω) := rfl
    have heq : measureEntropyBits (fun ω (i : (insert a B : Finset Party)) ↦ V i ω) P =
        measureEntropyBits (fun ω ↦ (V a ω, fun (i : B) ↦ V i ω)) P := by
      rw [← hcomp, measureEntropyBits_comp_equiv e hVins]
    rw [heq, measureEntropyBits_prod_eq_right (hV a) hVB, Finset.sum_insert ha]
    linarith [measureCondEntropyBits_le (hV a) hVB]

/-- **Yamamoto's Share-Entropy Lower Bound (1986, Theorem 1)**: in any `(t, r)`-ramp secret sharing
scheme with `t < r`, for every pair of disjoint coalitions `A, B` of sizes `|A| = t` and
`|B| = r - t`, the secret entropy is bounded above by the sum of the share entropies in `B`:
`H₂(S) ≤ ∑ i ∈ B, H₂(V_i)`. -/
theorem yamamoto_shareEntropy_lower_bound {t r : ℕ}
    {S : Ω → Secret} {V : ∀ i : Party, Ω → Share i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hV : ∀ i, AEMeasurable (V i) P)
    (hramp : IsRampScheme t r S V P) (htr : t < r)
    {A B : Finset Party} (hAB : Disjoint A B) (hA : A.card = t) (hB : B.card = r - t) :
    measureEntropyBits S P ≤ ∑ i ∈ B, measureEntropyBits (V i) P := by
  let VA : Ω → ∀ i : A, Share i.1 := fun ω i ↦ V i ω
  let VB : Ω → ∀ i : B, Share i.1 := fun ω i ↦ V i ω
  let VAB : Ω → ∀ i : (A ∪ B : Finset Party), Share i.1 := fun ω i ↦ V i ω
  have hVA : AEMeasurable VA P := AEMeasurable.of_eval fun i ↦ hV i.1
  have hVB : AEMeasurable VB P := AEMeasurable.of_eval fun i ↦ hV i.1
  have hVAB : AEMeasurable VAB P := AEMeasurable.of_eval fun i ↦ hV i.1
  have hcardAB : r ≤ (A ∪ B).card := by
    rw [Finset.card_union_of_disjoint hAB, hA, hB]
    omega
  have hrec : measureCondEntropyBits S (fun ω ↦ (VB ω, VA ω)) P = 0 := by
    have hcomp : (piUnionMeasurableEquiv (Share := Share) hAB ∘ VAB) = fun ω ↦ (VB ω, VA ω) := rfl
    rw [← hcomp, measureCondEntropyBits_comp_equiv_right _ hS hVAB]
    exact hramp.1 (A ∪ B) hcardAB
  have hpriv : measureCondEntropyBits S VA P = measureEntropyBits S P :=
    hramp.2 A hA.le
  have hchain1 := measureCondEntropyBits_prod_left hS hVB hVA
  have hchain2 := measureCondEntropyBits_prod_left hVB hS hVA
  have hswap : measureCondEntropyBits (fun ω ↦ (VB ω, S ω)) VA P =
      measureCondEntropyBits (fun ω ↦ (S ω, VB ω)) VA P := by
    change measureCondEntropyBits (MeasurableEquiv.prodComm ∘ fun ω ↦ (S ω, VB ω)) VA P = _
    exact measureCondEntropyBits_comp_equiv_left MeasurableEquiv.prodComm (hS.prodMk hVB) hVA
  have hnn : 0 ≤ measureCondEntropyBits VB (fun ω ↦ (S ω, VA ω)) P :=
    measureCondEntropyBits_nonneg _ _ P
  have hcond_le : measureCondEntropyBits VB VA P ≤ measureEntropyBits VB P :=
    measureCondEntropyBits_le hVB hVA
  have hsubadd : measureEntropyBits VB P ≤ ∑ i ∈ B, measureEntropyBits (V i) P :=
    measureEntropyBits_finset_le_sum hV B
  linarith

/-- **Yamamoto's Max-Share Entropy Lower Bound (1986)**: in any `(t, r)`-ramp secret sharing scheme
with `t < r ≤ |Party|`, some participant carries share entropy at least `H₂(S) / (r - t)`. -/
theorem yamamoto_max_shareEntropy_ge [Fintype Party] {t r : ℕ}
    {S : Ω → Secret} {V : ∀ i : Party, Ω → Share i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hV : ∀ i, AEMeasurable (V i) P)
    (hramp : IsRampScheme t r S V P) (htr : t < r) (hrn : r ≤ Fintype.card Party) :
    ∃ i : Party, measureEntropyBits S P / ((r - t : ℕ) : ℝ) ≤ measureEntropyBits (V i) P := by
  obtain ⟨C, _, hCcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Party))
    (by simpa using hrn)
  obtain ⟨A, hAC, hAcard⟩ := Finset.exists_subset_card_eq (s := C) (n := t) (by omega)
  let B : Finset Party := C \ A
  have hAB : Disjoint A B := Finset.disjoint_sdiff
  have hBcard : B.card = r - t := by
    rw [Finset.card_sdiff_of_subset hAC, hCcard, hAcard]
  have hBpos : 0 < ((r - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hsum := yamamoto_shareEntropy_lower_bound hS hV hramp htr hAB hAcard hBcard
  by_contra hlt
  push Not at hlt
  have hstrict : ∑ i ∈ B, measureEntropyBits (V i) P <
      ∑ _i ∈ B, (measureEntropyBits S P / ((r - t : ℕ) : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty hBne fun i _ ↦ hlt i
  rw [Finset.sum_const, hBcard, nsmul_eq_mul, mul_div_cancel₀ _ hBpos.ne'] at hstrict
  linarith

/-- **Yamamoto's Share-Cardinality Lower Bound (entropy form)**: if a `(t, r)`-ramp scheme with
`t < r ≤ |Party|` has full secret entropy `H₂(S) = log₂ |Secret|` (for nonempty `Secret`), then
some participant satisfies `|Secret| ≤ |Share i| ^ (r - t)`. -/
theorem yamamoto_card_secret_le_pow [Fintype Party] [Nonempty Secret] {t r : ℕ}
    {S : Ω → Secret} {V : ∀ i : Party, Ω → Share i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hV : ∀ i, AEMeasurable (V i) P)
    (hramp : IsRampScheme t r S V P) (htr : t < r) (hrn : r ≤ Fintype.card Party)
    (hH : measureEntropyBits S P = Real.logb 2 (Fintype.card Secret)) :
    ∃ i : Party, Fintype.card Secret ≤ Fintype.card (Share i) ^ (r - t) := by
  obtain ⟨i, hi⟩ := yamamoto_max_shareEntropy_ge hS hV hramp htr hrn
  refine ⟨i, ?_⟩
  have hLpos : (0 : ℝ) < ((r - t : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_bits : Real.logb 2 (Fintype.card Secret) ≤
      ((r - t : ℕ) : ℝ) * Real.logb 2 (Fintype.card (Share i)) := by
    have hVle := measureEntropyBits_le_logb_card (hV i)
    rw [hH, div_le_iff₀ hLpos] at hi
    nlinarith
  have hΩ : Nonempty Ω := by
    by_contra hempty
    have hE : IsEmpty Ω := not_nonempty_iff.mp hempty
    have hzero : P Set.univ = 0 := by
      rw [Set.univ_eq_empty_iff.mpr hE, measure_empty]
    exact one_ne_zero (measure_univ (μ := P) ▸ hzero)
  have _ : Nonempty (Share i) := ⟨V i (Classical.arbitrary Ω)⟩
  have hSpos : (0 : ℝ) < Fintype.card Secret := Nat.cast_pos.mpr Fintype.card_pos
  have hVpos : (0 : ℝ) < Fintype.card (Share i) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_pow : Real.logb 2 ((Fintype.card (Share i) : ℝ) ^ (r - t)) =
      ((r - t : ℕ) : ℝ) * Real.logb 2 (Fintype.card (Share i)) := by
    rw [Real.logb_pow]
  rw [← hlog_pow] at hle_bits
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, Real.logb, div_le_div_iff_of_pos_right hlog2_pos,
    Real.log_le_log_iff hSpos (pow_pos hVpos _)] at hle_bits
  exact_mod_cast hle_bits

/-- **Yamamoto's Share-Cardinality Lower Bound (uniform secret)**: if the secret `S` has uniform
marginal law `P.map S = (PMF.uniformFintype Secret).toMeasure` in a `(t, r)`-ramp scheme with
`t < r ≤ |Party|`, then some participant satisfies `|Secret| ≤ |Share i| ^ (r - t)`. -/
theorem yamamoto_card_secret_le_pow_of_uniform [Fintype Party] [Nonempty Secret] {t r : ℕ}
    {S : Ω → Secret} {V : ∀ i : Party, Ω → Share i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hV : ∀ i, AEMeasurable (V i) P)
    (hramp : IsRampScheme t r S V P) (htr : t < r) (hrn : r ≤ Fintype.card Party)
    (hunif : P.map S = (PMF.uniformFintype Secret).toMeasure) :
    ∃ i : Party, Fintype.card Secret ≤ Fintype.card (Share i) ^ (r - t) := by
  refine yamamoto_card_secret_le_pow hS hV hramp htr hrn ?_
  rw [measureEntropyBits_apply, shannonEntropyRVReal_def, hunif, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Secret)).mpr rfl, Real.logb]

end YamamotoBound

/-! ### Layer 2: Uniform Linear-Map Entropy Helper -/

section LinearMapEntropy

variable {F : Type*} [Field F] [Fintype F]

private lemma prod_uniformFintype {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    (PMF.uniformFintype α).prod (PMF.uniformFintype β) = PMF.uniformFintype (α × β) := by
  ext ⟨a, b⟩
  rw [PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma map_uniformFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [PMF.uniformFintype_apply, Fintype.card_congr e]
  · intro a ha
    refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ ha
    exact (e.symm_apply_eq.mpr h).symm

private lemma pmf_map_linearMap_uniform_apply {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W]
    (L : V →ₗ[F] W) (y : W) :
    ((PMF.uniformFintype V).map L y).toReal =
      @ite ℝ (y ∈ LinearMap.range L) (Classical.propDecidable _)
        (((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range L))⁻¹) 0 := by
  classical
  have hV_card : Fintype.card V = Fintype.card F ^ Module.finrank F V := by
    simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := F) (V := V)
  have hker_card : Fintype.card (LinearMap.ker L) =
      Fintype.card F ^ Module.finrank F (LinearMap.ker L) := by
    simpa [Nat.card_eq_fintype_card] using
      Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker L)
  have hq_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hy : y ∈ LinearMap.range L
  · obtain ⟨x₀, hx₀⟩ := hy
    let eFib : {x : V // L x = y} ≃ LinearMap.ker L :=
      { toFun := fun x ↦ ⟨x.1 - x₀, by rw [LinearMap.mem_ker, map_sub, x.2, hx₀, sub_self]⟩
        invFun := fun u ↦ ⟨u.1 + x₀, by rw [map_add, LinearMap.mem_ker.mp u.2, zero_add, hx₀]⟩
        left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
        right_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 x₀) }
    have hfib : (Finset.univ.filter fun x : V ↦ L x = y).card =
        Fintype.card F ^ Module.finrank F (LinearMap.ker L) := by
      rw [← Fintype.card_subtype, Fintype.card_congr eFib, hker_card]
    have hsum : (PMF.uniformFintype V).map L y =
        ((Fintype.card F ^ Module.finrank F (LinearMap.ker L) : ℕ) : ℝ≥0∞) *
          ((Fintype.card V : ℕ) : ℝ≥0∞)⁻¹ := by
      rw [PMF.map_apply, tsum_fintype]
      have hfilt : (∑ x : V, if y = L x then PMF.uniformFintype V x else 0) =
          ∑ _x ∈ Finset.univ.filter (fun x : V ↦ L x = y), ((Fintype.card V : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : L x = y
        · rw [ite_eq_left hx.symm, ite_eq_left hx, PMF.uniformFintype_apply]
        · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx]
      rw [hfilt, Finset.sum_const, hfib, nsmul_eq_mul]
    rw [ite_eq_left ⟨x₀, hx₀⟩, hsum, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, hV_card, ← L.finrank_range_add_finrank_ker]
    push_cast
    rw [pow_add, mul_inv, mul_comm ((Fintype.card F : ℝ) ^ Module.finrank F (LinearMap.range L))⁻¹,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq_ne), one_mul]
  · rw [ite_eq_right hy, PMF.map_apply, tsum_fintype]
    have hzero : (∑ x : V, if y = L x then PMF.uniformFintype V x else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      exact ite_eq_right fun h ↦ hy ⟨x, h.symm⟩
    rw [hzero, ENNReal.toReal_zero]

omit [Fintype F] in
private lemma map_uniformFintype_linearMap_of_surjective [Finite F] {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W]
    (L : V →ₗ[F] W) (hL : Function.Surjective L) :
    (PMF.uniformFintype V).map L = PMF.uniformFintype W := by
  let _ : Fintype F := Fintype.ofFinite F
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hL
  have hW_card : Fintype.card W = Fintype.card F ^ Module.finrank F W := by
    simpa [Nat.card_eq_fintype_card] using Module.natCard_eq_pow_finrank (K := F) (V := W)
  ext y
  have hreal := pmf_map_linearMap_uniform_apply L y
  have hy : y ∈ LinearMap.range L := by rw [hrange]; exact Submodule.mem_top
  rw [ite_eq_left hy, hrange, finrank_top] at hreal
  have hW_real : ((PMF.uniformFintype W) y).toReal =
      ((Fintype.card F : ℝ) ^ Module.finrank F W)⁻¹ := by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hW_card]
    push_cast
    rfl
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ y) (PMF.apply_ne_top _ y)).mp
    (hreal.trans hW_real.symm)

omit [Fintype F] in
private lemma map_uniformFintype_affine_of_surjective [Finite F] {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W]
    (L : V →ₗ[F] W) (hL : Function.Surjective L) (c : W) :
    (PMF.uniformFintype V).map (fun v ↦ c + L v) = PMF.uniformFintype W := by
  have hcomp : (fun v ↦ c + L v) = (Equiv.addLeft c) ∘ L := rfl
  rw [hcomp, ← PMF.map_comp, map_uniformFintype_linearMap_of_surjective L hL,
    map_uniformFintype_equiv (Equiv.addLeft c)]

private lemma pmfShannonEntropyReal_map_linearMap_uniform {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W]
    (L : V →ₗ[F] W) :
    pmfShannonEntropyReal ((PMF.uniformFintype V).map L) =
      (Module.finrank F (LinearMap.range L) : ℝ) * Real.log (Fintype.card F) := by
  classical
  set d := Module.finrank F (LinearMap.range L)
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hqd_ne : q ^ d ≠ 0 := pow_ne_zero d hq_pos.ne'
  have hrng_card : (Finset.univ.filter fun y : W ↦ y ∈ LinearMap.range L).card =
      Fintype.card F ^ d := by
    rw [← Fintype.card_subtype]
    simpa [Nat.card_eq_fintype_card, d] using
      Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.range L)
  rw [pmfShannonEntropyReal_def]
  have hsum : (∑ y : W, Real.negMulLog (((PMF.uniformFintype V).map L y).toReal)) =
      ∑ _y ∈ Finset.univ.filter (fun y : W ↦ y ∈ LinearMap.range L),
        Real.negMulLog ((q ^ d)⁻¹) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [pmf_map_linearMap_uniform_apply L y]
    by_cases hy : y ∈ LinearMap.range L
    · rw [ite_eq_left hy, ite_eq_left hy]
    · rw [ite_eq_right hy, ite_eq_right hy, Real.negMulLog_zero]
  rw [hsum, Finset.sum_const, hrng_card, nsmul_eq_mul, Real.negMulLog_def]
  dsimp only
  rw [Real.log_inv, Real.log_pow]
  push_cast [q]
  field_simp

private lemma measureEntropyBits_linearMap_uniform {V W : Type*}
    [AddCommGroup V] [Module F V] [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    [AddCommGroup W] [Module F W] [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (L : V →ₗ[F] W) :
    measureEntropyBits L (PMF.uniformFintype V).toMeasure =
      (Module.finrank F (LinearMap.range L) : ℝ) * Real.logb 2 (Fintype.card F) := by
  rw [measureEntropyBits_apply, shannonEntropyRVReal_def,
    PMF.toMeasure_map L _ Measurable.of_discrete, shannonEntropyReal_toMeasure,
    pmfShannonEntropyReal_map_linearMap_uniform, mul_div_assoc, Real.logb]

end LinearMapEntropy

/-! ### Layer 3: Blakley–Meadows / Franklin–Yung Polynomial Ramp Scheme -/

section PolynomialRampScheme

variable {F : Type*} [Field F]

omit [Field F] in
/-- Existence of injective evaluation points `Fin n ⊕ Fin (r - t) → F` whenever
`n + (r - t) ≤ Fintype.card F`. -/
theorem exists_injective_rampPoints [Fintype F] {t r n : ℕ}
    (hcard : n + (r - t) ≤ Fintype.card F) :
    ∃ pts : Fin n ⊕ Fin (r - t) → F, Function.Injective pts := by
  have hle : Fintype.card (Fin n ⊕ Fin (r - t)) ≤ Fintype.card F := by
    simpa [Fintype.card_sum] using hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨e, e.injective⟩

/-- Packed secret evaluation map of the Blakley–Meadows / Franklin–Yung polynomial ramp scheme:
evaluates `f ∈ Polynomial.degreeLT F r` at the `L = r - t` secret nodes `pts (.inr j)`. -/
def rampSecret {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (f : Polynomial.degreeLT F r) : Fin (r - t) → F :=
  fun j ↦ f.1.eval (pts (.inr j))

/-- Definitional unfolding of `rampSecret`. -/
theorem rampSecret_def {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (f : Polynomial.degreeLT F r) :
    rampSecret pts f = fun j ↦ f.1.eval (pts (.inr j)) := by
  rfl

/-- Participant share evaluation map of the Blakley–Meadows / Franklin–Yung polynomial ramp scheme:
participant `i : Fin n` receives `f.eval (pts (.inl i))`. -/
def rampShare {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (i : Fin n) (f : Polynomial.degreeLT F r) : F :=
  f.1.eval (pts (.inl i))

/-- Definitional unfolding of `rampShare`. -/
theorem rampShare_def {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (i : Fin n) (f : Polynomial.degreeLT F r) :
    rampShare pts i f = f.1.eval (pts (.inl i)) := by
  rfl

/-- Linear-map form of `rampSecret`. -/
def rampSecretLinearMap {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F) :
    Polynomial.degreeLT F r →ₗ[F] (Fin (r - t) → F) where
  toFun := rampSecret pts
  map_add' _ _ := by funext j; exact Polynomial.eval_add
  map_smul' c _ := by funext j; simp [rampSecret_def]

/-- Definitional unfolding of `rampSecretLinearMap`. -/
theorem rampSecretLinearMap_def {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (f : Polynomial.degreeLT F r) :
    rampSecretLinearMap pts f = rampSecret pts f := by
  rfl

/-- Randomness (blinding polynomial) subspace `LinearMap.ker (rampSecretLinearMap pts)` consisting
of polynomials of degree `< r` that vanish at all `r - t` secret evaluation points. -/
def rampRandomness {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F) :
    Submodule F (Polynomial.degreeLT F r) :=
  LinearMap.ker (rampSecretLinearMap pts)

/-- Definitional unfolding of `rampRandomness`. -/
theorem rampRandomness_def {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F) :
    rampRandomness pts = LinearMap.ker (rampSecretLinearMap pts) := by
  rfl

/-- Canonical Lagrange section of `rampSecretLinearMap pts`: maps a packed secret
`s : Fin (r - t) → F` to the unique polynomial of degree `< r - t ≤ r` taking value `s j` at
`pts (.inr j)`. -/
def rampSecretSection {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (hpts : Function.Injective pts) (s : Fin (r - t) → F) : Polynomial.degreeLT F r :=
  ⟨Lagrange.interpolate Finset.univ (fun j : Fin (r - t) ↦ pts (.inr j)) s, by
    rw [Polynomial.mem_degreeLT]
    have hinj : Set.InjOn (fun j : Fin (r - t) ↦ pts (.inr j))
        (Finset.univ : Finset (Fin (r - t))) :=
      (hpts.comp Sum.inr_injective).injOn
    have hdeg := Lagrange.degree_interpolate_lt s hinj
    have hle : ((Finset.univ : Finset (Fin (r - t))).card : WithBot ℕ) ≤ (r : WithBot ℕ) := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact WithBot.coe_le_coe.mpr (Nat.sub_le r t)
    exact lt_of_lt_of_le hdeg hle⟩

/-- Definitional unfolding of `rampSecretSection`. -/
theorem rampSecretSection_def {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (hpts : Function.Injective pts) (s : Fin (r - t) → F) :
    (rampSecretSection pts hpts s).1 =
      Lagrange.interpolate Finset.univ (fun j : Fin (r - t) ↦ pts (.inr j)) s := by
  rfl

/-- `rampSecretSection` is a right inverse of `rampSecret`. -/
theorem rampSecret_rampSecretSection {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (hpts : Function.Injective pts) (s : Fin (r - t) → F) :
    rampSecret pts (rampSecretSection pts hpts s) = s := by
  funext j
  have hinj : Set.InjOn (fun k : Fin (r - t) ↦ pts (.inr k)) (Finset.univ : Finset (Fin (r - t))) :=
    (hpts.comp Sum.inr_injective).injOn
  exact Lagrange.eval_interpolate_at_node s hinj (Finset.mem_univ j)

/-- Deterministic-key tapped share encoder for a coalition `A : Finset (Fin n)`: encrypts a packed
secret `s : Fin (r - t) → F` using blinding polynomial `k : rampRandomness pts` by evaluating
`rampSecretSection pts hpts s + k` at the share points `{pts (.inl i) | i ∈ A}`. -/
def rampTapEnc {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (hpts : Function.Injective pts) (A : Finset (Fin n))
    (k : rampRandomness pts) (s : Fin (r - t) → F) : A → F :=
  fun i ↦ rampShare pts i.1 (rampSecretSection pts hpts s + k.1)

/-- Definitional unfolding of `rampTapEnc`. -/
theorem rampTapEnc_def {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (hpts : Function.Injective pts) (A : Finset (Fin n))
    (k : rampRandomness pts) (s : Fin (r - t) → F) :
    rampTapEnc pts hpts A k s =
      fun i ↦ rampShare pts i.1 (rampSecretSection pts hpts s + k.1) := by
  rfl

/-- Explicit Lagrange-interpolation reconstruction map from any coalition `A : Finset (Fin n)`
with `r ≤ A.card`: interpolates the unique degree-`< r` polynomial on an `r`-element subset
`A' ⊆ A` and evaluates it at the `r - t` secret nodes `pts (.inr j)`. -/
def rampReconstruct {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (A : Finset (Fin n)) (hA : r ≤ A.card) (y : A → F) : Fin (r - t) → F :=
  let A' : Finset (Fin n) := (Finset.exists_subset_card_eq hA).choose
  let p : Polynomial F := Lagrange.interpolate A' (fun i ↦ pts (.inl i))
    fun i ↦ if hi : i ∈ A then y ⟨i, hi⟩ else 0
  fun j ↦ p.eval (pts (.inr j))

/-- Definitional unfolding of `rampReconstruct`. -/
theorem rampReconstruct_def {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (A : Finset (Fin n)) (hA : r ≤ A.card) (y : A → F) :
    rampReconstruct pts A hA y =
      fun j ↦ (Lagrange.interpolate (Finset.exists_subset_card_eq hA).choose
        (fun i ↦ pts (.inl i))
        (fun i ↦ if hi : i ∈ A then y ⟨i, hi⟩ else 0)).eval (pts (.inr j)) := by
  rfl

/-- When `A.card = r`, `rampReconstruct` simplifies directly to `Lagrange.interpolate` on `A`. -/
theorem rampReconstruct_eq_interpolate_of_card_eq {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (A : Finset (Fin n)) (hA : A.card = r) (y : A → F) :
    rampReconstruct pts A (le_of_eq hA.symm) y =
      fun j ↦ (Lagrange.interpolate A (fun i ↦ pts (.inl i))
        (fun i ↦ if hi : i ∈ A then y ⟨i, hi⟩ else 0)).eval (pts (.inr j)) := by
  have hspec := (Finset.exists_subset_card_eq (le_of_eq hA.symm)).choose_spec
  have hEq : (Finset.exists_subset_card_eq (le_of_eq hA.symm)).choose = A :=
    Finset.eq_of_subset_of_card_le hspec.1 (by omega)
  rw [rampReconstruct_def, hEq]

/-- **Deterministic Lagrange reconstruction**: for every `A : Finset (Fin n)` with `r ≤ A.card` and
every `f ∈ Polynomial.degreeLT F r`, `rampReconstruct pts A hA` recovers `rampSecret pts f`
identically from the shares `{rampShare pts i f | i ∈ A}`. -/
theorem blakleyMeadows_franklinYung_reconstruct {t r n : ℕ}
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts)
    (A : Finset (Fin n)) (hA : r ≤ A.card) (f : Polynomial.degreeLT F r) :
    rampReconstruct pts A hA (fun i ↦ rampShare pts i.1 f) = rampSecret pts f := by
  have hspec := (Finset.exists_subset_card_eq hA).choose_spec
  set A' := (Finset.exists_subset_card_eq hA).choose
  have hinj : Set.InjOn (fun i : Fin n ↦ pts (.inl i)) (A' : Set (Fin n)) :=
    (hpts.comp Sum.inl_injective).injOn
  have hdeg : f.1.degree < A'.card := by
    rw [hspec.2]
    exact Polynomial.mem_degreeLT.mp f.2
  have hinterp : f.1 = Lagrange.interpolate A' (fun i ↦ pts (.inl i))
      (fun i ↦ if hi : i ∈ A then rampShare pts i f else 0) :=
    Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg fun i hi ↦ by
      rw [dite_eq_left (hspec.1 hi), rampShare_def]
  funext j
  rw [rampReconstruct_def, ← hinterp, rampSecret_def]

private def evalMap {κ : Type*} (r : ℕ) (v : κ → F) :
    Polynomial.degreeLT F r →ₗ[F] (κ → F) where
  toFun f k := f.1.eval (v k)
  map_add' _ _ := by funext k; exact Polynomial.eval_add
  map_smul' c _ := by funext k; simp

private lemma finrank_degreeLT (r : ℕ) :
    Module.finrank F (Polynomial.degreeLT F r) = r := by
  rw [(Polynomial.degreeLTEquiv F r).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

private lemma finrank_range_evalMap {κ : Type*} [Fintype κ]
    (r : ℕ) {v : κ → F} (hv : Function.Injective v) :
    Module.finrank F (LinearMap.range (evalMap (F := F) r v)) = min (Fintype.card κ) r := by
  classical
  by_cases hle : Fintype.card κ ≤ r
  · rw [min_eq_left hle]
    have hsurj : Function.Surjective (evalMap (F := F) r v) := by
      intro y
      refine ⟨⟨Lagrange.interpolate Finset.univ v y, ?_⟩, ?_⟩
      · rw [Polynomial.mem_degreeLT]
        have hdeg := Lagrange.degree_interpolate_lt y (hv.injOn (s := (Finset.univ : Finset κ)))
        rw [Finset.card_univ] at hdeg
        exact lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hle)
      · funext k
        exact Lagrange.eval_interpolate_at_node y (hv.injOn (s := (Finset.univ : Finset κ)))
          (Finset.mem_univ k)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]
  · have hge : r ≤ Fintype.card κ := Nat.le_of_not_le hle
    rw [min_eq_right hge]
    have hinj : Function.Injective (evalMap (F := F) r v) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro f hf
      rw [LinearMap.mem_ker] at hf
      have hdeg : f.1.degree < (Finset.univ : Finset κ).card := by
        rw [Finset.card_univ]
        exact lt_of_lt_of_le (Polynomial.mem_degreeLT.mp f.2) (WithBot.coe_le_coe.mpr hge)
      exact Subtype.ext (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ
        hv.injOn hdeg fun k _ ↦ congrFun hf k)
    rw [LinearMap.finrank_range_of_inj hinj, finrank_degreeLT]

private def prodToSumArrowEquiv {α β : Type*} [MeasurableSpace F] :
    ((α → F) × (β → F)) ≃ᵐ (α ⊕ β → F) where
  toFun p := Sum.elim p.1 p.2
  invFun g := (fun a ↦ g (.inl a), fun b ↦ g (.inr b))
  left_inv _ := rfl
  right_inv g := by funext x; cases x <;> rfl
  measurable_toFun := by
    refine Measurable.of_eval fun x ↦ ?_
    cases x with
    | inl a => exact (measurable_pi_apply a).comp measurable_fst
    | inr b => exact (measurable_pi_apply b).comp measurable_snd
  measurable_invFun :=
    (Measurable.of_eval fun a : α ↦ measurable_pi_apply (Sum.inl a)).prodMk
      (Measurable.of_eval fun b : β ↦ measurable_pi_apply (Sum.inr b))

private lemma measureEntropyBits_rampSecret [Fintype F] {t r n : ℕ}
    [Fintype (Polynomial.degreeLT F r)]
    [MeasurableSpace (Polynomial.degreeLT F r)] [DiscreteMeasurableSpace (Polynomial.degreeLT F r)]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts) :
    measureEntropyBits (rampSecret pts) (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure =
      ((r - t : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
  have hinj : Function.Injective (fun j : Fin (r - t) ↦ pts (.inr j)) :=
    fun _ _ h ↦ Sum.inr.inj (hpts h)
  have h := measureEntropyBits_linearMap_uniform
    (L := evalMap (F := F) r (fun j : Fin (r - t) ↦ pts (.inr j)))
  rw [finrank_range_evalMap r hinj, Fintype.card_fin, min_eq_left (Nat.sub_le r t)] at h
  exact h

private lemma measureEntropyBits_rampShare_subset [Fintype F] {t r n : ℕ}
    [Fintype (Polynomial.degreeLT F r)]
    [MeasurableSpace (Polynomial.degreeLT F r)] [DiscreteMeasurableSpace (Polynomial.degreeLT F r)]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts) (A : Finset (Fin n)) :
    measureEntropyBits (fun f (i : A) ↦ rampShare pts i.1 f)
        (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure =
      ((min A.card r : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
  have hinj : Function.Injective (fun i : A ↦ pts (.inl i.1)) :=
    (hpts.comp Sum.inl_injective).comp Subtype.val_injective
  have h := measureEntropyBits_linearMap_uniform
    (L := evalMap (F := F) r (fun i : A ↦ pts (.inl i.1)))
  rw [finrank_range_evalMap r hinj, Fintype.card_coe] at h
  exact h

private lemma measureCondEntropyBits_rampSecret_eq [Fintype F] {t r n : ℕ}
    [Fintype (Polynomial.degreeLT F r)]
    [MeasurableSpace (Polynomial.degreeLT F r)] [DiscreteMeasurableSpace (Polynomial.degreeLT F r)]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts) (A : Finset (Fin n)) :
    measureCondEntropyBits (rampSecret pts) (fun f (i : A) ↦ rampShare pts i.1 f)
        (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure =
      ((min ((r - t) + A.card) r - min A.card r : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
  let P := (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure
  let v : Fin (r - t) ⊕ A → F := Sum.elim (fun j ↦ pts (.inr j)) (fun i ↦ pts (.inl i.1))
  have hv : Function.Injective v := by
    intro x y hxy
    rcases x with j | ⟨i, hi⟩ <;> rcases y with j' | ⟨i', hi'⟩
    · exact congrArg Sum.inl (Sum.inr.inj (hpts hxy))
    · exact absurd (hpts hxy) (by simp)
    · exact absurd (hpts hxy) (by simp)
    · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj (hpts hxy)))
  have hjoint : measureEntropyBits (fun f ↦ (rampSecret pts f, fun i : A ↦ rampShare pts i.1 f)) P =
      ((min ((r - t) + A.card) r : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
    have hcomp : (prodToSumArrowEquiv (F := F) ∘
        fun f ↦ (rampSecret pts f, fun i : A ↦ rampShare pts i.1 f)) = evalMap (F := F) r v := by
      funext f x
      cases x <;> rfl
    rw [← measureEntropyBits_comp_equiv (prodToSumArrowEquiv (F := F))
      Measurable.of_discrete.aemeasurable, hcomp, measureEntropyBits_linearMap_uniform,
      finrank_range_evalMap r hv, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  have hchain := measureEntropyBits_prod_eq_right (P := P)
    (U := rampSecret pts) (V := fun f (i : A) ↦ rampShare pts i.1 f)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hVA := measureEntropyBits_rampShare_subset pts hpts A
  have hle : min A.card r ≤ min ((r - t) + A.card) r :=
    min_le_min_right r (Nat.le_add_left A.card (r - t))
  rw [Nat.cast_sub hle]
  dsimp only [P] at hchain hjoint
  rw [hjoint, hVA] at hchain
  linarith

/-- **Linear ramp property of Blakley–Meadows / Franklin–Yung**: sampling uniform
`f ∈ Polynomial.degreeLT F r` yields an `IsLinearRampScheme t r`. -/
theorem blakleyMeadows_franklinYung_isLinearRampScheme [Fintype F] {t r n : ℕ}
    [Fintype (Polynomial.degreeLT F r)]
    [MeasurableSpace (Polynomial.degreeLT F r)] [DiscreteMeasurableSpace (Polynomial.degreeLT F r)]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts) (htr : t < r) :
    IsLinearRampScheme t r (rampSecret pts) (rampShare pts)
      (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure := by
  have hS := measureEntropyBits_rampSecret pts hpts
  have hLpos : ((r - t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨⟨fun A hA ↦ ?_, fun A hA ↦ ?_⟩, fun A htA hAr ↦ ?_⟩
  · rw [measureCondEntropyBits_rampSecret_eq pts hpts A]
    have h0 : min ((r - t) + A.card) r - min A.card r = 0 := by omega
    rw [h0, Nat.cast_zero, zero_mul]
  · rw [measureCondEntropyBits_rampSecret_eq pts hpts A, hS]
    have heq : min ((r - t) + A.card) r - min A.card r = r - t := by omega
    rw [heq]
  · rw [measureCondEntropyBits_rampSecret_eq pts hpts A, hS]
    have heq : min ((r - t) + A.card) r - min A.card r = r - A.card := by omega
    rw [heq]
    field_simp

/-- **Exact Yamamoto sharpness of Blakley–Meadows / Franklin–Yung**: every participant share has
entropy `log₂ |F| = H₂(S) / (r - t)`. -/
theorem blakleyMeadows_franklinYung_yamamoto_sharp [Fintype F] {t r n : ℕ}
    [Fintype (Polynomial.degreeLT F r)]
    [MeasurableSpace (Polynomial.degreeLT F r)] [DiscreteMeasurableSpace (Polynomial.degreeLT F r)]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts) (htr : t < r) (i : Fin n) :
    measureEntropyBits (rampShare pts i)
        (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure =
      Real.logb 2 (Fintype.card F) ∧
    measureEntropyBits (rampShare pts i)
        (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure =
      measureEntropyBits (rampSecret pts)
        (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure / ((r - t : ℕ) : ℝ) := by
  let e : F ≃ᵐ (Unit → F) := MeasurableEquiv.funUnique Unit F |>.symm
  have hV : measureEntropyBits (rampShare pts i)
      (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure =
      Real.logb 2 (Fintype.card F) := by
    have hcomp : (e ∘ rampShare pts i) = evalMap (F := F) r (fun _ : Unit ↦ pts (.inl i)) := rfl
    rw [← measureEntropyBits_comp_equiv e Measurable.of_discrete.aemeasurable, hcomp,
      measureEntropyBits_linearMap_uniform,
      finrank_range_evalMap r (fun u₁ u₂ _ ↦ Subsingleton.elim u₁ u₂), Fintype.card_unit,
      min_eq_left (by omega : 1 ≤ r), Nat.cast_one, one_mul]
  have hS := measureEntropyBits_rampSecret pts hpts
  have hLne : ((r - t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨hV, ?_⟩
  rw [hV, hS, mul_div_cancel_left₀ _ hLne]

private def rampSplitEquiv {t r n : ℕ} (pts : Fin n ⊕ Fin (r - t) → F)
    (hpts : Function.Injective pts) :
    (Fin (r - t) → F) × rampRandomness pts ≃ Polynomial.degreeLT F r where
  toFun sk := rampSecretSection pts hpts sk.1 + sk.2.1
  invFun f :=
    (rampSecret pts f,
      ⟨f - rampSecretSection pts hpts (rampSecret pts f), by
        rw [rampRandomness_def, LinearMap.mem_ker, map_sub, rampSecretLinearMap_def,
          rampSecretLinearMap_def, rampSecret_rampSecretSection, sub_self]⟩)
  left_inv sk := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change rampSecretLinearMap pts (rampSecretSection pts hpts sk.1 + sk.2.1) = sk.1
      rw [map_add, rampSecretLinearMap_def, rampSecret_rampSecretSection,
        LinearMap.mem_ker.mp sk.2.2, add_zero]
    · dsimp only
      have hsec : rampSecret pts (rampSecretSection pts hpts sk.1 + sk.2.1) = sk.1 := by
        change rampSecretLinearMap pts (rampSecretSection pts hpts sk.1 + sk.2.1) = sk.1
        rw [map_add, rampSecretLinearMap_def, rampSecret_rampSecretSection,
          LinearMap.mem_ker.mp sk.2.2, add_zero]
      rw [hsec, add_sub_cancel_left]
  right_inv f := add_sub_cancel (rampSecretSection pts hpts (rampSecret pts f)) f

/-- **Joint-distribution bridge for `rampTapEnc`**: sampling an independent uniform secret
`s ~ Uniform(Fin (r - t) → F)` and uniform blinding polynomial `k ~ Uniform(rampRandomness pts)`
induces the exact same joint `(secret, coalition shares)` law as sampling a uniform polynomial
`f ~ Uniform(Polynomial.degreeLT F r)`. -/
theorem cipherJointPMF_rampTapEnc_eq [Fintype F] {t r n : ℕ}
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts)
    [Fintype (Polynomial.degreeLT F r)] [Fintype (rampRandomness pts)]
    (A : Finset (Fin n)) :
    cipherJointPMF (PMF.uniformFintype (Fin (r - t) → F))
        (PMF.uniformFintype (rampRandomness pts)) (rampTapEnc pts hpts A) =
      (PMF.uniformFintype (Polynomial.degreeLT F r)).map
        (fun f ↦ (rampSecret pts f, fun i : A ↦ rampShare pts i.1 f)) := by
  let e := rampSplitEquiv pts hpts
  have hcomp :
      (fun f ↦ (rampSecret pts f, fun i : A ↦ rampShare pts i.1 f)) ∘ e =
        fun sk ↦ (sk.1, rampTapEnc pts hpts A sk.2 sk.1) := by
    funext ⟨s, k⟩
    refine Prod.ext ?_ rfl
    change rampSecretLinearMap pts (rampSecretSection pts hpts s + k.1) = s
    rw [map_add, rampSecretLinearMap_def, rampSecret_rampSecretSection,
      LinearMap.mem_ker.mp k.2, add_zero]
  rw [← map_uniformFintype_equiv e, PMF.map_comp, hcomp, ← prod_uniformFintype, cipherJointPMF_def]

/-- **`t`-perfect secrecy of Blakley–Meadows / Franklin–Yung**: for any coalition `A` of size
`A.card ≤ t` and **arbitrary** prior secret distribution `pS : PMF (Fin (r - t) → F)`, the tapped
share encoder `rampTapEnc pts hpts A` with uniform blinding polynomial achieves Shannon
`HasPerfectSecrecy`. -/
theorem blakleyMeadows_franklinYung_hasPerfectSecrecy [Finite F] {t r n : ℕ}
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts)
    [Fintype (rampRandomness pts)] (htr : t < r)
    (A : Finset (Fin n)) (hA : A.card ≤ t) (pS : PMF (Fin (r - t) → F)) :
    HasPerfectSecrecy pS (PMF.uniformFintype (rampRandomness pts)) (rampTapEnc pts hpts A) := by
  let _ : Fintype F := Fintype.ofFinite F
  let LA : rampRandomness pts →ₗ[F] (A → F) :=
    { toFun := fun k i ↦ rampShare pts i.1 k.1
      map_add' := fun _ _ ↦ by funext i; exact Polynomial.eval_add
      map_smul' := fun c _ ↦ by funext i; simp [rampShare_def] }
  have hsurj : Function.Surjective LA := by
    intro y
    let v : Fin (r - t) ⊕ A → F := Sum.elim (fun j ↦ pts (.inr j)) (fun i ↦ pts (.inl i.1))
    have hv : Function.Injective v := by
      intro x₁ x₂ hx
      rcases x₁ with j | ⟨i, hi⟩ <;> rcases x₂ with j' | ⟨i', hi'⟩
      · exact congrArg Sum.inl (Sum.inr.inj (hpts hx))
      · exact absurd (hpts hx) (by simp)
      · exact absurd (hpts hx) (by simp)
      · exact congrArg Sum.inr (Subtype.ext (Sum.inl.inj (hpts hx)))
    let vals : Fin (r - t) ⊕ A → F := Sum.elim (fun _ ↦ 0) y
    let p : Polynomial F := Lagrange.interpolate Finset.univ v vals
    have hp_deg : p ∈ Polynomial.degreeLT F r := by
      rw [Polynomial.mem_degreeLT]
      have hdeg := Lagrange.degree_interpolate_lt vals
        (hv.injOn (s := (Finset.univ : Finset (Fin (r - t) ⊕ A))))
      have hcard : (Finset.univ : Finset (Fin (r - t) ⊕ A)).card ≤ r := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        omega
      exact lt_of_lt_of_le hdeg (WithBot.coe_le_coe.mpr hcard)
    have hp_ker : (⟨p, hp_deg⟩ : Polynomial.degreeLT F r) ∈ rampRandomness pts := by
      rw [rampRandomness_def, LinearMap.mem_ker]
      funext j
      exact Lagrange.eval_interpolate_at_node vals
        (hv.injOn (s := (Finset.univ : Finset (Fin (r - t) ⊕ A))))
        (Finset.mem_univ (.inl j))
    refine ⟨⟨⟨p, hp_deg⟩, hp_ker⟩, ?_⟩
    funext i
    exact Lagrange.eval_interpolate_at_node vals
      (hv.injOn (s := (Finset.univ : Finset (Fin (r - t) ⊕ A))))
      (Finset.mem_univ (.inr i))
  rw [hasPerfectSecrecy_iff_likelihood_const]
  intro s₁ s₂ _ _
  have hlaw : ∀ s : Fin (r - t) → F,
      (PMF.uniformFintype (rampRandomness pts)).map (fun k ↦ rampTapEnc pts hpts A k s) =
        PMF.uniformFintype (A → F) := fun s ↦ by
    have hfun : (fun k : rampRandomness pts ↦ rampTapEnc pts hpts A k s) =
        fun k ↦ (fun i : A ↦ rampShare pts i.1 (rampSecretSection pts hpts s)) + LA k := by
      funext k i
      exact Polynomial.eval_add
    rw [hfun]
    exact map_uniformFintype_affine_of_surjective LA hsurj _
  rw [hlaw s₁, hlaw s₂]

/-- **Blakley–Meadows '84 / Franklin–Yung '92 Polynomial Ramp Scheme**: for any finite field `F`,
thresholds `t < r ≤ n`, and injective evaluation points `pts : Fin n ⊕ Fin (r - t) → F`, the
polynomial ramp scheme simultaneously satisfies:
1. `IsLinearRampScheme t r (rampSecret pts) (rampShare pts) P`;
2. exact deterministic Lagrange reconstruction for every coalition `A` with `r ≤ A.card`;
3. exact Shannon `HasPerfectSecrecy` for every coalition `A` with `A.card ≤ t` and every prior
   secret distribution `pS`;
4. exact Yamamoto sharpness `H₂(V_i) = log₂ |F| = H₂(S) / (r - t)` for every party `i`. -/
theorem blakleyMeadows_franklinYung_rampScheme [Fintype F] {t r n : ℕ}
    [Fintype (Polynomial.degreeLT F r)]
    [MeasurableSpace (Polynomial.degreeLT F r)] [DiscreteMeasurableSpace (Polynomial.degreeLT F r)]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (pts : Fin n ⊕ Fin (r - t) → F) (hpts : Function.Injective pts)
    [Fintype (rampRandomness pts)] (htr : t < r) (_hrn : r ≤ n) :
    let P := (PMF.uniformFintype (Polynomial.degreeLT F r)).toMeasure
    IsLinearRampScheme t r (rampSecret pts) (rampShare pts) P ∧
      (∀ (A : Finset (Fin n)) (hA : r ≤ A.card) (f : Polynomial.degreeLT F r),
        rampReconstruct pts A hA (fun i ↦ rampShare pts i.1 f) = rampSecret pts f) ∧
      (∀ (A : Finset (Fin n)), A.card ≤ t → ∀ pS : PMF (Fin (r - t) → F),
        HasPerfectSecrecy pS (PMF.uniformFintype (rampRandomness pts)) (rampTapEnc pts hpts A)) ∧
      (∀ i : Fin n,
        measureEntropyBits (rampShare pts i) P = Real.logb 2 (Fintype.card F) ∧
        measureEntropyBits (rampShare pts i) P =
          measureEntropyBits (rampSecret pts) P / ((r - t : ℕ) : ℝ)) :=
  ⟨blakleyMeadows_franklinYung_isLinearRampScheme pts hpts htr,
    fun A hA f ↦ blakleyMeadows_franklinYung_reconstruct pts hpts A hA f,
    fun A hA pS ↦ blakleyMeadows_franklinYung_hasPerfectSecrecy pts hpts htr A hA pS,
    fun i ↦ blakleyMeadows_franklinYung_yamamoto_sharp pts hpts htr i⟩

end PolynomialRampScheme

/-! ### Layer 4: Nested Linear-Code Ramp Schemes and Wiretap II Duality -/

section WiretapDuality

variable {F ι : Type*} [Field F] [Fintype ι]

private def nestedTapLinearMap (C₁ : LinearCode F ι) (T : Finset ι) :
    C₁ →ₗ[F] (T → F) where
  toFun x := WiretapII.tapRestrict T x.1
  map_add' _ _ := by funext i; simp [WiretapII.tapRestrict_def]
  map_smul' _ _ := by funext i; simp [WiretapII.tapRestrict_def]

omit [Fintype ι] in
private lemma finrank_ker_nestedTapLinearMap (C₁ : LinearCode F ι) (T : Finset ι) :
    Module.finrank F (LinearMap.ker (nestedTapLinearMap C₁ T)) =
      Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) := by
  have hmap : (LinearMap.ker (nestedTapLinearMap C₁ T)).map C₁.subtype =
      (C₁ : Submodule F (ι → F)) ⊓
        Submodule.pi ((T : Set ι)ᶜ)ᶜ fun _ ↦ (⊥ : Submodule F F) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      Submodule.mem_pi, compl_compl, Finset.mem_coe, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨y, hyC₁⟩, hy0, rfl⟩
      refine ⟨hyC₁, fun i hi ↦ ?_⟩
      have h := congrFun hy0 ⟨i, hi⟩
      simpa [nestedTapLinearMap, WiretapII.tapRestrict_def] using h
    · rintro ⟨hxC₁, hx0⟩
      refine ⟨⟨x, hxC₁⟩, ?_, rfl⟩
      funext ⟨i, hi⟩
      simpa [nestedTapLinearMap, WiretapII.tapRestrict_def] using hx0 i hi
  rw [TauCeti.finrank_shorten_eq, ← hmap, Submodule.finrank_map_subtype_eq]

omit [Fintype ι] in
private lemma finrank_ker_nestedSecretTap {C₂ C₁ : LinearCode F ι} (hC : C₂ ≤ C₁) (T : Finset ι) :
    Module.finrank F
        (LinearMap.ker ((C₂.mkQ.comp C₁.subtype).prod (nestedTapLinearMap C₁ T))) =
      Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) := by
  have hmap : (LinearMap.ker ((C₂.mkQ.comp C₁.subtype).prod (nestedTapLinearMap C₁ T))).map
        C₁.subtype =
      (C₂ : Submodule F (ι → F)) ⊓
        Submodule.pi ((T : Set ι)ᶜ)ᶜ fun _ ↦ (⊥ : Submodule F F) := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype, Submodule.mem_inf,
      Submodule.mem_pi, compl_compl, Finset.mem_coe, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨y, hyC₁⟩, hy0, rfl⟩
      have h1 : C₂.mkQ y = 0 := congrArg Prod.fst hy0
      have h2 : nestedTapLinearMap C₁ T ⟨y, hyC₁⟩ = 0 := congrArg Prod.snd hy0
      refine ⟨(Submodule.Quotient.mk_eq_zero C₂).mp h1, fun i hi ↦ ?_⟩
      have hi' := congrFun h2 ⟨i, hi⟩
      simpa [nestedTapLinearMap, WiretapII.tapRestrict_def] using hi'
    · rintro ⟨hxC₂, hx0⟩
      refine ⟨⟨x, hC hxC₂⟩, Prod.ext ?_ ?_, rfl⟩
      · exact (Submodule.Quotient.mk_eq_zero C₂).mpr hxC₂
      · funext ⟨i, hi⟩
        simpa [nestedTapLinearMap, WiretapII.tapRestrict_def] using hx0 i hi
  rw [TauCeti.finrank_shorten_eq, ← hmap, Submodule.finrank_map_subtype_eq]

omit [Fintype ι] in
private lemma finrank_range_nestedSecret [Finite ι] {C₂ C₁ : LinearCode F ι} (hC : C₂ ≤ C₁) :
    Module.finrank F (LinearMap.range (C₂.mkQ.comp C₁.subtype)) =
      Module.finrank F C₁ - Module.finrank F C₂ := by
  have hker_map : (LinearMap.ker (C₂.mkQ.comp C₁.subtype)).map C₁.subtype = C₂ := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨⟨y, _⟩, hyC₂, hyx⟩ ↦ hyx ▸ hyC₂, fun hxC₂ ↦ ⟨⟨x, hC hxC₂⟩, hxC₂, rfl⟩⟩
  have hker : Module.finrank F (LinearMap.ker (C₂.mkQ.comp C₁.subtype)) = Module.finrank F C₂ := by
    conv_rhs => rw [← hker_map]
    rw [Submodule.finrank_map_subtype_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker (C₂.mkQ.comp C₁.subtype)
  omega

private lemma finrank_nested_duality_identities {C₂ C₁ : LinearCode F ι} (hC : C₂ ≤ C₁)
    (T : Finset ι) :
    Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) -
        Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) =
      Module.finrank F (TauCeti.puncture C₂.euclideanDual (T : Set ι)ᶜ) -
        Module.finrank F (TauCeti.puncture C₁.euclideanDual (T : Set ι)ᶜ) ∧
    Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) -
        Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) =
      (Module.finrank F C₂.euclideanDual - Module.finrank F C₁.euclideanDual) -
        (Module.finrank F (TauCeti.shorten C₂.euclideanDual (T : Set ι)) -
          Module.finrank F (TauCeti.shorten C₁.euclideanDual (T : Set ι))) ∧
    Module.finrank F C₁ - Module.finrank F C₂ =
      Module.finrank F C₂.euclideanDual - Module.finrank F C₁.euclideanDual ∧
    Module.finrank F (TauCeti.shorten C₂.euclideanDual (T : Set ι)) -
        Module.finrank F (TauCeti.shorten C₁.euclideanDual (T : Set ι)) ≤
      Module.finrank F C₂.euclideanDual - Module.finrank F C₁.euclideanDual := by
  classical
  have hdual_le : C₁.euclideanDual ≤ C₂.euclideanDual := Submodule.euclideanDual_antitone hC
  have h1 := TauCeti.finrank_puncture_add_finrank_shorten_compl C₁ (T : Set ι)
  have h2 := TauCeti.finrank_puncture_add_finrank_shorten_compl C₂ (T : Set ι)
  have hd1 := Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C₁ (T : Set ι))
  have hd2 := Submodule.finrank_add_finrank_euclideanDual (TauCeti.puncture C₂ (T : Set ι))
  rw [TauCeti.euclideanDual_puncture (T : Set ι) C₁, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Set.ncard_coe_finset] at hd1
  rw [TauCeti.euclideanDual_puncture (T : Set ι) C₂, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, Set.ncard_coe_finset] at hd2
  have hC1 := Submodule.finrank_add_finrank_euclideanDual C₁
  have hC2 := Submodule.finrank_add_finrank_euclideanDual C₂
  have hp1 := TauCeti.finrank_shorten_add_finrank_puncture_compl C₁.euclideanDual (T : Set ι)
  have hp2 := TauCeti.finrank_shorten_add_finrank_puncture_compl C₂.euclideanDual (T : Set ι)
  have hm_primal : Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) ≤
      Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) :=
    Submodule.finrank_mono (TauCeti.shorten_mono hC _)
  have hm_dual_s : Module.finrank F (TauCeti.shorten C₁.euclideanDual (T : Set ι)) ≤
      Module.finrank F (TauCeti.shorten C₂.euclideanDual (T : Set ι)) :=
    Submodule.finrank_mono (TauCeti.shorten_mono hdual_le _)
  have hm_dual_p : Module.finrank F (TauCeti.puncture C₁.euclideanDual (T : Set ι)ᶜ) ≤
      Module.finrank F (TauCeti.puncture C₂.euclideanDual (T : Set ι)ᶜ) :=
    Submodule.finrank_mono (TauCeti.puncture_mono hdual_le _)
  omega

/-- **Nested Linear-Code Ramp Scheme and Wiretap II Duality**: for nested linear codes
`C₂ ≤ C₁ : LinearCode F ι` with uniform codeword `X ~ Uniform(C₁)`, secret `S := C₂.mkQ X`, and
coalition observation `X_T := WiretapII.tapRestrict T X`:
1. Exact primal-shortening equivocation:
   `H₂(S | X_T) = (dim shorten(C₁, Tᶜ) - dim shorten(C₂, Tᶜ)) * log₂ |F|`.
2. Exact dual-puncturing equivocation:
   `H₂(S | X_T) = (dim puncture(C₂⊥, Tᶜ) - dim puncture(C₁⊥, Tᶜ)) * log₂ |F|`.
3. Exact dual-shortening (Wiretap II) equivocation:
   `H₂(S | X_T) = ((dim C₂⊥ - dim C₁⊥) - (dim shorten(C₂⊥, T) - dim shorten(C₁⊥, T))) * log₂ |F|`.
4. Exact information leakage (mutual information):
   `I₂(X_T; S) = (dim shorten(C₂⊥, T) - dim shorten(C₁⊥, T)) * log₂ |F|`.
5. Exact secret entropy:
   `H₂(S) = (dim C₁ - dim C₂) * log₂ |F| = (dim C₂⊥ - dim C₁⊥) * log₂ |F|`. -/
theorem rampScheme_wiretapII_duality [Fintype F] [DecidableEq ι]
    {C₂ C₁ : LinearCode F ι} (hC : C₂ ≤ C₁)
    [Fintype C₁] [MeasurableSpace C₁] [DiscreteMeasurableSpace C₁]
    [Fintype ((ι → F) ⧸ C₂)]
    [MeasurableSpace ((ι → F) ⧸ C₂)] [MeasurableSingletonClass ((ι → F) ⧸ C₂)]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (T : Finset ι) :
    let P := (PMF.uniformFintype C₁).toMeasure
    let S : C₁ → ((ι → F) ⧸ C₂) := fun x ↦ C₂.mkQ x.1
    let XT : C₁ → (T → F) := fun x ↦ WiretapII.tapRestrict T x.1
    measureCondEntropyBits S XT P =
        ((Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) -
          Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) : ℕ) : ℝ) *
          Real.logb 2 (Fintype.card F) ∧
      measureCondEntropyBits S XT P =
        ((Module.finrank F (TauCeti.puncture C₂.euclideanDual (T : Set ι)ᶜ) -
          Module.finrank F (TauCeti.puncture C₁.euclideanDual (T : Set ι)ᶜ) : ℕ) : ℝ) *
          Real.logb 2 (Fintype.card F) ∧
      measureCondEntropyBits S XT P =
        (((Module.finrank F C₂.euclideanDual - Module.finrank F C₁.euclideanDual) -
          (Module.finrank F (TauCeti.shorten C₂.euclideanDual (T : Set ι)) -
            Module.finrank F (TauCeti.shorten C₁.euclideanDual (T : Set ι))) : ℕ) : ℝ) *
          Real.logb 2 (Fintype.card F) ∧
      mutualInfoRVBase2 XT S P =
        ((Module.finrank F (TauCeti.shorten C₂.euclideanDual (T : Set ι)) -
          Module.finrank F (TauCeti.shorten C₁.euclideanDual (T : Set ι)) : ℕ) : ℝ) *
          Real.logb 2 (Fintype.card F) ∧
      measureEntropyBits S P =
        ((Module.finrank F C₁ - Module.finrank F C₂ : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
  intro P S XT
  let LS : C₁ →ₗ[F] ((ι → F) ⧸ C₂) := C₂.mkQ.comp C₁.subtype
  let LT : C₁ →ₗ[F] (T → F) := nestedTapLinearMap C₁ T
  have hLS : (LS : C₁ → (ι → F) ⧸ C₂) = S := rfl
  have hLT : (LT : C₁ → (T → F)) = XT := rfl
  have hLST : ((LS.prod LT : C₁ →ₗ[F] _) : C₁ → ((ι → F) ⧸ C₂) × (T → F)) =
      fun x ↦ (S x, XT x) := rfl
  have hS_ent : measureEntropyBits S P =
      ((Module.finrank F C₁ - Module.finrank F C₂ : ℕ) : ℝ) * Real.logb 2 (Fintype.card F) := by
    have h := measureEntropyBits_linearMap_uniform (F := F) (L := LS)
    rw [hLS, finrank_range_nestedSecret hC] at h
    exact h
  have hT_ent : measureEntropyBits XT P =
      (Module.finrank F (LinearMap.range LT) : ℝ) * Real.logb 2 (Fintype.card F) := by
    have h := measureEntropyBits_linearMap_uniform (F := F) (L := LT)
    rwa [hLT] at h
  have hST_ent : measureEntropyBits (fun x ↦ (S x, XT x)) P =
      (Module.finrank F (LinearMap.range (LS.prod LT)) : ℝ) * Real.logb 2 (Fintype.card F) := by
    have h := measureEntropyBits_linearMap_uniform (F := F) (L := LS.prod LT)
    rwa [hLST] at h
  have hrn_T := LinearMap.finrank_range_add_finrank_ker LT
  have hrn_ST := LinearMap.finrank_range_add_finrank_ker (LS.prod LT)
  rw [finrank_ker_nestedTapLinearMap] at hrn_T
  rw [finrank_ker_nestedSecretTap hC] at hrn_ST
  have hm_primal : Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) ≤
      Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) :=
    Submodule.finrank_mono (TauCeti.shorten_mono hC _)
  have hrange_diff :
      (Module.finrank F (LinearMap.range (LS.prod LT)) : ℝ) -
        (Module.finrank F (LinearMap.range LT) : ℝ) =
      ((Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) -
        Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) : ℕ) : ℝ) := by
    have hnat : Module.finrank F (LinearMap.range (LS.prod LT)) =
        Module.finrank F (LinearMap.range LT) +
          (Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) -
            Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ)) := by
      omega
    have hcast : (Module.finrank F (LinearMap.range (LS.prod LT)) : ℝ) =
        (Module.finrank F (LinearMap.range LT) : ℝ) +
          ((Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) -
            Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hchain := measureEntropyBits_prod_eq_right (P := P) (U := S) (V := XT)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hcond_primal : measureCondEntropyBits S XT P =
      ((Module.finrank F (TauCeti.shorten C₁ (T : Set ι)ᶜ) -
        Module.finrank F (TauCeti.shorten C₂ (T : Set ι)ᶜ) : ℕ) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
    rw [hST_ent, hT_ent] at hchain
    have hsub : measureCondEntropyBits S XT P =
        ((Module.finrank F (LinearMap.range (LS.prod LT)) : ℝ) -
          (Module.finrank F (LinearMap.range LT) : ℝ)) * Real.logb 2 (Fintype.card F) := by
      linarith
    rw [hsub, hrange_diff]
  obtain ⟨hdp, hds, hdim, hle_leak⟩ := finrank_nested_duality_identities hC T
  have hcond_punc : measureCondEntropyBits S XT P =
      ((Module.finrank F (TauCeti.puncture C₂.euclideanDual (T : Set ι)ᶜ) -
        Module.finrank F (TauCeti.puncture C₁.euclideanDual (T : Set ι)ᶜ) : ℕ) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
    rw [hcond_primal, hdp]
  have hcond_dual : measureCondEntropyBits S XT P =
      (((Module.finrank F C₂.euclideanDual - Module.finrank F C₁.euclideanDual) -
        (Module.finrank F (TauCeti.shorten C₂.euclideanDual (T : Set ι)) -
          Module.finrank F (TauCeti.shorten C₁.euclideanDual (T : Set ι))) : ℕ) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
    rw [hcond_primal, hds]
  have hmi : mutualInfoRVBase2 XT S P =
      ((Module.finrank F (TauCeti.shorten C₂.euclideanDual (T : Set ι)) -
        Module.finrank F (TauCeti.shorten C₁.euclideanDual (T : Set ι)) : ℕ) : ℝ) *
        Real.logb 2 (Fintype.card F) := by
    rw [mutualInfoRVBase2_eq_sub_measureCondEntropyBits
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      hS_ent, hcond_dual, hdim, Nat.cast_sub hle_leak]
    ring
  exact ⟨hcond_primal, hcond_punc, hcond_dual, hmi, hS_ent⟩

/-- **Wiretap II specialization at `C₁ = ⊤`**: setting `C₁ = ⊤` in `rampScheme_wiretapII_duality`
recovers `WiretapII.wiretapEquivocationBits C₂ T` and `WiretapII.cosetWiretap_equivocation_eq`. -/
theorem nestedLinearCode_equivocation_top_eq_wiretapEquivocationBits [Fintype F] [DecidableEq ι]
    (C₂ : LinearCode F ι)
    [Fintype (⊤ : LinearCode F ι)] [MeasurableSpace (⊤ : LinearCode F ι)]
    [DiscreteMeasurableSpace (⊤ : LinearCode F ι)]
    [Fintype ((ι → F) ⧸ C₂)]
    [MeasurableSpace ((ι → F) ⧸ C₂)] [MeasurableSingletonClass ((ι → F) ⧸ C₂)]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (T : Finset ι) :
    measureCondEntropyBits (fun x : (⊤ : LinearCode F ι) ↦ C₂.mkQ x.1)
        (fun x : (⊤ : LinearCode F ι) ↦ WiretapII.tapRestrict T x.1)
        (PMF.uniformFintype (⊤ : LinearCode F ι)).toMeasure =
      WiretapII.wiretapEquivocationBits C₂ T := by
  have hdual := (rampScheme_wiretapII_duality (C₂ := C₂) (C₁ := ⊤) le_top T).2.2.1
  rw [Submodule.euclideanDual_top_eq_bot, TauCeti.shorten_bot, finrank_bot, finrank_bot,
    Nat.sub_zero, Nat.sub_zero] at hdual
  rw [hdual, WiretapII.cosetWiretap_equivocation_eq]

omit [Fintype ι] in
private lemma shorten_eq_bot_of_ncard_lt_ghw_one [Finite ι] (C : LinearCode F ι) {S : Set ι}
    (hS : S.ncard < TauCeti.generalizedHammingWeight C 1) :
    TauCeti.shorten C S = ⊥ := by
  by_contra hne
  have _ : Nontrivial (TauCeti.shorten C S) := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hpos : 1 ≤ Module.finrank F (TauCeti.shorten C S) := Module.finrank_pos
  obtain ⟨D, hDC, hdimD, hsuppD⟩ :=
    TauCeti.exists_subcode_finrank_eq_and_subcodeSupport_subset C hpos
  have hd1 : TauCeti.generalizedHammingWeight C 1 ≤ (TauCeti.subcodeSupport D).ncard :=
    TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport hDC hdimD
  have hle : (TauCeti.subcodeSupport D).ncard ≤ S.ncard :=
    Set.ncard_le_ncard hsuppD (Set.toFinite S)
  omega

/-- **Nested Linear-Code Ramp Parameters**: for nested linear codes `C₂ ≤ C₁ : LinearCode F ι`
with `C₁ ≠ ⊥` and `C₂.euclideanDual ≠ ⊥`, uniform `X ~ Uniform(C₁)` with secret `S := C₂.mkQ X`
and shares `V i X := X i` forms an `IsRampScheme t r` with privacy threshold
`t = d₁(C₂⊥) - 1` and reconstruction threshold `r = |ι| - d₁(C₁) + 1`. -/
theorem nestedLinearCode_isRampScheme [Fintype F] [DecidableEq ι]
    {C₂ C₁ : LinearCode F ι} (hC : C₂ ≤ C₁)
    (hC₁ : C₁ ≠ ⊥) (hC₂d : C₂.euclideanDual ≠ ⊥)
    [Fintype C₁] [MeasurableSpace C₁] [DiscreteMeasurableSpace C₁]
    [Fintype ((ι → F) ⧸ C₂)]
    [MeasurableSpace ((ι → F) ⧸ C₂)] [MeasurableSingletonClass ((ι → F) ⧸ C₂)]
    [MeasurableSpace F] [MeasurableSingletonClass F] :
    IsRampScheme
      (TauCeti.generalizedHammingWeight C₂.euclideanDual 1 - 1)
      (Fintype.card ι - TauCeti.generalizedHammingWeight C₁ 1 + 1)
      (fun x : C₁ ↦ C₂.mkQ x.1) (fun (i : ι) (x : C₁) ↦ x.1 i)
      (PMF.uniformFintype C₁).toMeasure := by
  have _ : Nontrivial C₁ := Submodule.nontrivial_iff_ne_bot.mpr hC₁
  have _ : Nontrivial C₂.euclideanDual := Submodule.nontrivial_iff_ne_bot.mpr hC₂d
  have hd1_C1_pos : 1 ≤ TauCeti.generalizedHammingWeight C₁ 1 := by
    have hgt := TauCeti.generalizedHammingWeight_lt_succ (C := C₁) (r := 0) Module.finrank_pos
    rw [TauCeti.generalizedHammingWeight_zero] at hgt
    exact hgt
  have hd1_C2d_pos : 1 ≤ TauCeti.generalizedHammingWeight C₂.euclideanDual 1 := by
    have hgt := TauCeti.generalizedHammingWeight_lt_succ (C := C₂.euclideanDual) (r := 0)
      Module.finrank_pos
    rw [TauCeti.generalizedHammingWeight_zero] at hgt
    exact hgt
  refine ⟨fun T hT ↦ ?_, fun T hT ↦ ?_⟩
  · have hprimal := (rampScheme_wiretapII_duality hC T).1
    have hcompl_card : ((T : Set ι)ᶜ).ncard < TauCeti.generalizedHammingWeight C₁ 1 := by
      rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]
      omega
    have hbot : TauCeti.shorten C₁ (T : Set ι)ᶜ = ⊥ :=
      shorten_eq_bot_of_ncard_lt_ghw_one C₁ hcompl_card
    have htap : (fun (ω : C₁) (i : T) ↦ ω.1 i.1) = fun x : C₁ ↦ WiretapII.tapRestrict T x.1 := by
      funext x
      exact (WiretapII.tapRestrict_def T x.1).symm
    rw [htap, hprimal, hbot, finrank_bot, Nat.zero_sub, Nat.cast_zero, zero_mul]
  · have hduality := rampScheme_wiretapII_duality hC T
    have hT_lt : (T : Set ι).ncard < TauCeti.generalizedHammingWeight C₂.euclideanDual 1 := by
      rw [Set.ncard_coe_finset]
      omega
    have hbot2 : TauCeti.shorten C₂.euclideanDual (T : Set ι) = ⊥ :=
      shorten_eq_bot_of_ncard_lt_ghw_one C₂.euclideanDual hT_lt
    have hbot1 : TauCeti.shorten C₁.euclideanDual (T : Set ι) = ⊥ := by
      rw [← le_bot_iff, ← hbot2]
      exact TauCeti.shorten_mono (Submodule.euclideanDual_antitone hC) _
    have hdim := (finrank_nested_duality_identities hC T).2.2.1
    have htap : (fun (ω : C₁) (i : T) ↦ ω.1 i.1) = fun x : C₁ ↦ WiretapII.tapRestrict T x.1 := by
      funext x
      exact (WiretapII.tapRestrict_def T x.1).symm
    rw [htap, hduality.2.2.1, hduality.2.2.2.2, hbot2, hbot1, finrank_bot, Nat.sub_self,
      Nat.sub_zero, hdim]

end WiretapDuality

/-! ### Layer 5: Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Concrete `(t = 1, r = 3, n = 4)` linear ramp secret sharing scheme over `ZMod 7` (`L = 2`
packed secrets, `n + L = 6 ≤ 7`), exhibiting exact linear equivocation
`2 * log₂ 7 → log₂ 7 → 0`, Lagrange reconstruction, `1`-perfect secrecy, and exact Yamamoto
sharpness `H₂(V_i) = log₂ 7 = H₂(S) / 2`. -/
example :
    let _ : MeasurableSpace (ZMod 7) := ⊤
    let _ : MeasurableSpace (Polynomial.degreeLT (ZMod 7) 3) := ⊤
    let _ : Fintype (Polynomial.degreeLT (ZMod 7) 3) :=
      Fintype.ofEquiv (Fin 3 → ZMod 7) (Polynomial.degreeLTEquiv (ZMod 7) 3).symm.toEquiv
    let pts : Fin 4 ⊕ Fin (3 - 1) → ZMod 7 :=
      Sum.elim (fun i ↦ (i.val : ZMod 7)) (fun j ↦ ((4 + j.val : ℕ) : ZMod 7))
    let P := (PMF.uniformFintype (Polynomial.degreeLT (ZMod 7) 3)).toMeasure
    IsLinearRampScheme 1 3 (rampSecret pts) (rampShare pts) P ∧
      measureEntropyBits (rampSecret pts) P = 2 * Real.logb 2 7 ∧
      (∀ A : Finset (Fin 4), A.card = 1 →
        measureCondEntropyBits (rampSecret pts) (fun f (i : A) ↦ rampShare pts i.1 f) P =
          2 * Real.logb 2 7) ∧
      (∀ A : Finset (Fin 4), A.card = 2 →
        measureCondEntropyBits (rampSecret pts) (fun f (i : A) ↦ rampShare pts i.1 f) P =
          Real.logb 2 7) ∧
      (∀ A : Finset (Fin 4), A.card = 3 →
        measureCondEntropyBits (rampSecret pts) (fun f (i : A) ↦ rampShare pts i.1 f) P = 0) ∧
      (∀ i : Fin 4,
        measureEntropyBits (rampShare pts i) P = Real.logb 2 7 ∧
        measureEntropyBits (rampShare pts i) P = measureEntropyBits (rampSecret pts) P / 2) := by
  let _ : MeasurableSpace (ZMod 7) := ⊤
  let _ : MeasurableSpace (Polynomial.degreeLT (ZMod 7) 3) := ⊤
  let _ : Fintype (Polynomial.degreeLT (ZMod 7) 3) :=
    Fintype.ofEquiv (Fin 3 → ZMod 7) (Polynomial.degreeLTEquiv (ZMod 7) 3).symm.toEquiv
  let pts : Fin 4 ⊕ Fin (3 - 1) → ZMod 7 :=
    Sum.elim (fun i ↦ (i.val : ZMod 7)) (fun j ↦ ((4 + j.val : ℕ) : ZMod 7))
  let P := (PMF.uniformFintype (Polynomial.degreeLT (ZMod 7) 3)).toMeasure
  have hpts : Function.Injective pts := by
    intro x y hxy
    rcases x with i | j <;> rcases y with i' | j'
    · fin_cases i <;> fin_cases i' <;> first | rfl | (exfalso; revert hxy; decide)
    · fin_cases i <;> fin_cases j' <;> (exfalso; revert hxy; decide)
    · fin_cases j <;> fin_cases i' <;> (exfalso; revert hxy; decide)
    · fin_cases j <;> fin_cases j' <;> first | rfl | (exfalso; revert hxy; decide)
  let _ : Fintype (rampRandomness pts) := Fintype.ofFinite _
  obtain ⟨hlin, _, _, hsharp⟩ :=
    blakleyMeadows_franklinYung_rampScheme pts hpts (by omega) (by omega)
  have hS : measureEntropyBits (rampSecret pts) P = 2 * Real.logb 2 7 := by
    have h := measureEntropyBits_rampSecret pts hpts
    rw [ZMod.card] at h
    exact h.trans (by norm_num)
  refine ⟨hlin, hS, fun A hA ↦ ?_, fun A hA ↦ ?_, fun A hA ↦ ?_, fun i ↦ ?_⟩
  · have h := hlin.1.2 A (by omega)
    rw [h, hS]
  · have h := hlin.2 A (by omega) (by omega)
    rw [h, hA, hS]
    norm_num
    ring
  · exact hlin.1.1 A (by omega)
  · obtain ⟨h1, h2⟩ := hsharp i
    rw [ZMod.card] at h1
    refine ⟨h1.trans (by norm_num), ?_⟩
    rw [show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num] at h2
    exact h2

/-- Concrete nested-code Wiretap II duality witness over `ZMod 2`, `Fin 3`, with
`C₂ = (singleParityCheckCode)⊥ ≤ C₁ = ⊤`: recovers `WiretapII` equivocations `2, 1, 0` and
`(t = 1, r = 3)` ramp parameters. -/
example :
    let _ : MeasurableSpace (ZMod 2) := ⊤
    let C₂ : LinearCode (ZMod 2) (Fin 3) :=
      (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).euclideanDual
    let _ : Fintype (⊤ : LinearCode (ZMod 2) (Fin 3)) := Fintype.ofFinite _
    let _ : MeasurableSpace (⊤ : LinearCode (ZMod 2) (Fin 3)) := ⊤
    let _ : Finite ((Fin 3 → ZMod 2) ⧸ C₂) :=
      Finite.of_surjective C₂.mkQ (Submodule.mkQ_surjective C₂)
    let _ : Fintype ((Fin 3 → ZMod 2) ⧸ C₂) := Fintype.ofFinite _
    let _ : MeasurableSpace ((Fin 3 → ZMod 2) ⧸ C₂) := ⊤
    IsRampScheme 1 3 (fun x : (⊤ : LinearCode (ZMod 2) (Fin 3)) ↦ C₂.mkQ x.1)
      (fun (i : Fin 3) (x : (⊤ : LinearCode (ZMod 2) (Fin 3))) ↦ x.1 i)
      (PMF.uniformFintype (⊤ : LinearCode (ZMod 2) (Fin 3))).toMeasure := by
  let _ : MeasurableSpace (ZMod 2) := ⊤
  let C₂ : LinearCode (ZMod 2) (Fin 3) :=
    (TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)).euclideanDual
  let _ : Fintype (⊤ : LinearCode (ZMod 2) (Fin 3)) := Fintype.ofFinite _
  let _ : MeasurableSpace (⊤ : LinearCode (ZMod 2) (Fin 3)) := ⊤
  let _ : Finite ((Fin 3 → ZMod 2) ⧸ C₂) :=
    Finite.of_surjective C₂.mkQ (Submodule.mkQ_surjective C₂)
  let _ : Fintype ((Fin 3 → ZMod 2) ⧸ C₂) := Fintype.ofFinite _
  let _ : MeasurableSpace ((Fin 3 → ZMod 2) ⧸ C₂) := ⊤
  have hC₁ : (⊤ : LinearCode (ZMod 2) (Fin 3)) ≠ ⊥ := by
    intro h
    have hmem : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ (⊥ : LinearCode (ZMod 2) (Fin 3)) :=
      h ▸ Submodule.mem_top
    have h0 := congrFun ((Submodule.mem_bot (ZMod 2)).mp hmem) 0
    revert h0; decide
  have hdual : C₂.euclideanDual = TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) :=
    Submodule.euclideanDual_euclideanDual _
  have hC₂d : C₂.euclideanDual ≠ ⊥ := by
    rw [hdual]
    intro h
    have hx : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ TauCeti.singleParityCheckCode (ZMod 2) (Fin 3) := by
      rw [TauCeti.mem_singleParityCheckCode]
      decide
    rw [h, Submodule.mem_bot] at hx
    have h0 := congrFun hx 0
    revert h0; decide
  have hd1_top : TauCeti.generalizedHammingWeight (⊤ : LinearCode (ZMod 2) (Fin 3)) 1 = 1 := by
    apply le_antisymm
    · let D : LinearCode (ZMod 2) (Fin 3) := Submodule.span (ZMod 2) {Pi.single (0 : Fin 3) 1}
      have hdimD : Module.finrank (ZMod 2) D = 1 := by
        refine finrank_span_singleton fun h0 ↦ ?_
        have := congrFun h0 0
        revert this; decide
      have hsupp : TauCeti.subcodeSupport D = {0} := by
        rw [TauCeti.subcodeSupport_span_singleton]
        ext i
        fin_cases i <;> simp
      calc
        TauCeti.generalizedHammingWeight (⊤ : LinearCode (ZMod 2) (Fin 3)) 1
          ≤ (TauCeti.subcodeSupport D).ncard :=
            TauCeti.generalizedHammingWeight_le_ncard_subcodeSupport le_top hdimD
        _ = 1 := by rw [hsupp]; simp
    · have _ : Nontrivial (⊤ : LinearCode (ZMod 2) (Fin 3)) :=
        Submodule.nontrivial_iff_ne_bot.mpr hC₁
      have hgt := TauCeti.generalizedHammingWeight_lt_succ
        (C := (⊤ : LinearCode (ZMod 2) (Fin 3))) (r := 0) Module.finrank_pos
      rw [TauCeti.generalizedHammingWeight_zero] at hgt
      exact hgt
  have hd1_C2d : TauCeti.generalizedHammingWeight C₂.euclideanDual 1 = 2 := by
    rw [hdual]
    exact GeneralizedHammingWeight.generalizedHammingWeight_singleParityCheckCode_fin_three_one
  have hramp := nestedLinearCode_isRampScheme (C₂ := C₂) (C₁ := ⊤) le_top hC₁ hC₂d
  simpa [hd1_C2d, hd1_top] using hramp

end Witnesses

end PaperLib.InformationTheory.Cryptography.SecretSharing

end
