module

public import PaperLib.Combinatorics.Digraph.CliqueCover
public import PaperLib.InformationTheory.Entropy.BaseQ
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.IndexCoding.Basic
import PaperLib.Combinatorics.Digraph.Acyclic
import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Maximum Acyclic Induced Subgraph Converse for Randomized Index Coding

This module formalizes the randomized $\delta$-error Maximum Acyclic Induced Subgraph (MAIS)
converse lower bound for binary index coding (Bar-Yossef--Birk--Jayram--Kol 2011, Theorem 3):
for any finite directed side-information graph $D$ on vertex set $V$, any error tolerance
$\delta \in [0, 1/2]$, and any $\delta$-error randomized binary index code for $D$ with message
alphabet $\mathcal{M}$ and shared randomness $R$,
$$\log_2 |\mathcal{M}| \ge H_2(M) \ge H_2(M \mid R) \ge \mathrm{MAIS}(D) \cdot (1 - h_2(\delta)),$$
together with the bit-length corollary for binary strings of length $\ell$ and the zero-error
deterministic specializations.

1. **Randomized binary index codes** (`Digraph.RandomIndexCode`,
   `Digraph.RandomIndexCode.sourceRandPMF`, `Digraph.RandomIndexCode.userErrorProb`,
   `Digraph.RandomIndexCode.IsDeltaError`): encoder-decoder pairs with shared randomness, the
   product distribution of uniform binary source bits and independent randomness, per-receiver
   decoding error probabilities equated with pushforward measure probabilities, the $\delta$-error
   condition, and the zero-error embedding from deterministic `Digraph.IsIndexEncoding`
   (`Digraph.RandomIndexCode.ofIsIndexEncoding`).
2. **Acyclic-subgraph entropy converse**
   (`Digraph.card_mul_one_sub_binEntropy_le_condEntropyRVBase`): for every acyclic induced vertex
   subset $S \subseteq V$, topological reverse ordering of $D[S]$, independence of $X_S$ from
   $(X_{V \setminus S}, R)$, the conditional entropy chain rule, conditioning-reduces-entropy, and
   binary Fano's inequality yield $|S| \cdot (1 - h_2(\delta)) \le H_2(M \mid R)$.
3. **MAIS converse theorems and corollaries**
   (`Digraph.mais_mul_one_sub_binEntropy_le_condEntropyRVBase`,
   `Digraph.mais_mul_one_sub_binEntropy_le_shannonEntropyRVBase`,
   `Digraph.mais_mul_one_sub_binEntropy_le_logb_card`,
   `Digraph.mais_mul_one_sub_binEntropy_le_length`,
   `Digraph.mais_le_logb_card_of_isIndexEncoding`,
   `Digraph.mais_le_bitLength_of_isIndexEncoding`): choosing an acyclic induced subset attaining
   $\mathrm{MAIS}(D)$ establishes the entropy, broadcast-cardinality, binary-length, and
   deterministic zero-error MAIS lower bounds.
4. **Concrete witnesses** (`Digraph.exists_fin_three_zero_error_mais_attained`,
   `Digraph.exists_fin_two_quarter_error_mais_pos`): a tight $0$-error length-$3$ code on the
   empty digraph on `Fin 3` attaining $\mathrm{MAIS} = 3$ and $H_2(M \mid R) = 3$, and a genuinely
   randomized $(1/4)$-error code on `Fin 2` with strictly positive MAIS lower bound.

All results are proved under standard Lean axioms.

## Main declarations

- `Digraph.RandomIndexCode`, `Digraph.RandomIndexCode.sourceRandPMF`,
  `Digraph.RandomIndexCode.sourceRandPMF_def`, `Digraph.RandomIndexCode.sourceRandPMF_apply`
- `Digraph.RandomIndexCode.userErrorProb`, `Digraph.RandomIndexCode.userErrorProb_def`,
  `Digraph.RandomIndexCode.userErrorProb_eq_sum`,
  `Digraph.RandomIndexCode.userErrorProb_nonneg`, `Digraph.RandomIndexCode.userErrorProb_le_one`,
  `Digraph.RandomIndexCode.userErrorProb_eq_measureReal`
- `Digraph.RandomIndexCode.IsDeltaError`, `Digraph.RandomIndexCode.isDeltaError_def`,
  `Digraph.RandomIndexCode.isDeltaError_iff`
- `Digraph.RandomIndexCode.ofIsIndexEncoding`,
  `Digraph.RandomIndexCode.ofIsIndexEncoding_def`,
  `Digraph.RandomIndexCode.ofIsIndexEncoding_enc`,
  `Digraph.RandomIndexCode.isDeltaError_zero_ofIsIndexEncoding`
- `Digraph.card_mul_one_sub_binEntropy_le_condEntropyRVBase`
- `Digraph.mais_mul_one_sub_binEntropy_le_condEntropyRVBase`,
  `Digraph.mais_mul_one_sub_binEntropy_le_shannonEntropyRVBase`,
  `Digraph.mais_mul_one_sub_binEntropy_le_logb_card`,
  `Digraph.mais_mul_one_sub_binEntropy_le_length`
- `Digraph.mais_le_logb_card_of_isIndexEncoding`,
  `Digraph.mais_le_bitLength_of_isIndexEncoding`
- `Digraph.exists_fin_three_zero_error_mais_attained`,
  `Digraph.exists_fin_two_quarter_error_mais_pos`
-/

public section

noncomputable section

open Finset Function MeasureTheory InformationTheory
open PaperLib.InformationTheory (binEntropyBase binEntropyBase_def binEntropyBase_zero)
open scoped BigOperators ENNReal

namespace Digraph

/-! ### 1. Randomized binary index codes -/

section RandomIndexCode

variable {V R M : Type*}

/-- A randomized binary index code for a directed side-information graph `D` with shared
randomness space `R` and broadcast message alphabet `M`. -/
structure RandomIndexCode (D : Digraph V) (R M : Type*) where
  /-- Randomized encoding map sending a binary source vector and shared randomness to a message. -/
  enc : (V → Bool) → R → M
  /-- Per-receiver decoding map recovering receiver `i`'s bit from the broadcast message,
  receiver `i`'s side information, and shared randomness. -/
  dec : ∀ i : V, M → (D.sideInfo i → Bool) → R → Bool

/-- Product probability mass function on `(V → Bool) × R` with uniform binary source bits and
independent shared randomness distributed according to `pR`. -/
def RandomIndexCode.sourceRandPMF [Fintype V] (pR : PMF R) : PMF ((V → Bool) × R) :=
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  (PMF.uniformFintype (V → Bool)).prod pR

/-- Definitional unfolding of `Digraph.RandomIndexCode.sourceRandPMF`. -/
lemma RandomIndexCode.sourceRandPMF_def [Fintype V] [Fintype (V → Bool)] (pR : PMF R) :
    RandomIndexCode.sourceRandPMF pR = (PMF.uniformFintype (V → Bool)).prod pR := by
  change (@PMF.uniformFintype (V → Bool) (Fintype.ofFinite _) _).prod pR = _
  congr 1
  exact congrArg (fun inst ↦ @PMF.uniformFintype (V → Bool) inst _) (Subsingleton.elim _ _)

/-- Pointwise evaluation of `Digraph.RandomIndexCode.sourceRandPMF`. -/
@[simp, grind =]
theorem RandomIndexCode.sourceRandPMF_apply [Fintype V] (pR : PMF R) (xr : (V → Bool) × R) :
    RandomIndexCode.sourceRandPMF pR xr = ((2 ^ Fintype.card V : ℕ) : ℝ≥0∞)⁻¹ * pR xr.2 := by
  classical
  rw [sourceRandPMF_def, PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_fun,
    Fintype.card_bool]

/-- Decoding error probability of receiver `i` under a randomized binary index code `C` with
uniform binary sources and shared randomness `pR`. -/
def RandomIndexCode.userErrorProb [Fintype V] [Fintype R] {D : Digraph V}
    (C : D.RandomIndexCode R M) (pR : PMF R) (i : V) : ℝ :=
  let _ : Fintype (V → Bool) := Fintype.ofFinite (V → Bool)
  ∑ xr : (V → Bool) × R,
    if C.dec i (C.enc xr.1 xr.2) (Set.domRestrict (D.sideInfo i) xr.1) xr.2 ≠ xr.1 i
    then (RandomIndexCode.sourceRandPMF pR xr).toReal else 0

/-- Definitional unfolding of `Digraph.RandomIndexCode.userErrorProb`. -/
lemma RandomIndexCode.userErrorProb_def [Fintype V] [Fintype (V → Bool)] [Fintype R]
    {D : Digraph V} (C : D.RandomIndexCode R M) (pR : PMF R) (i : V) :
    C.userErrorProb pR i =
      ∑ xr : (V → Bool) × R,
        if C.dec i (C.enc xr.1 xr.2) (Set.domRestrict (D.sideInfo i) xr.1) xr.2 ≠ xr.1 i
        then (RandomIndexCode.sourceRandPMF pR xr).toReal else 0 := by
  change @Finset.sum ((V → Bool) × R) ℝ _
    (@Finset.univ ((V → Bool) × R) (@instFintypeProd (V → Bool) R (Fintype.ofFinite _) _)) _ = _
  exact Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun _ _ ↦ rfl

/-- Sum formula for `userErrorProb` valid for any `[Fintype (V → Bool)]` instance. -/
theorem RandomIndexCode.userErrorProb_eq_sum [Fintype V] [Fintype (V → Bool)] [Fintype R]
    {D : Digraph V} (C : D.RandomIndexCode R M) (pR : PMF R) (i : V) :
    C.userErrorProb pR i =
      ∑ xr : (V → Bool) × R,
        if C.dec i (C.enc xr.1 xr.2) (Set.domRestrict (D.sideInfo i) xr.1) xr.2 ≠ xr.1 i
        then (RandomIndexCode.sourceRandPMF pR xr).toReal else 0 :=
  C.userErrorProb_def pR i

/-- Receiver decoding error probability is nonnegative. -/
theorem RandomIndexCode.userErrorProb_nonneg [Fintype V] [Fintype R] {D : Digraph V}
    (C : D.RandomIndexCode R M) (pR : PMF R) (i : V) :
    0 ≤ C.userErrorProb pR i := by
  classical
  rw [userErrorProb_def]
  refine Finset.sum_nonneg fun xr _ ↦ ?_
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Receiver decoding error probability is at most `1`. -/
theorem RandomIndexCode.userErrorProb_le_one [Fintype V] [Fintype R] {D : Digraph V}
    (C : D.RandomIndexCode R M) (pR : PMF R) (i : V) :
    C.userErrorProb pR i ≤ 1 := by
  classical
  rw [userErrorProb_def]
  have hle :
      (∑ xr : (V → Bool) × R,
        if C.dec i (C.enc xr.1 xr.2) (Set.domRestrict (D.sideInfo i) xr.1) xr.2 ≠ xr.1 i
        then (RandomIndexCode.sourceRandPMF pR xr).toReal else 0) ≤
      ∑ xr : (V → Bool) × R, (RandomIndexCode.sourceRandPMF pR xr).toReal := by
    refine Finset.sum_le_sum fun xr _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hsum : ∑ xr : (V → Bool) × R, RandomIndexCode.sourceRandPMF pR xr = 1 :=
    (tsum_fintype _).symm.trans (RandomIndexCode.sourceRandPMF pR).tsum_coe
  refine hle.trans_eq ?_
  rw [← ENNReal.toReal_sum fun xr _ ↦ (RandomIndexCode.sourceRandPMF pR).apply_ne_top xr,
    hsum, ENNReal.toReal_one]

/-- Receiver decoding error probability equals the real-valued probability of the decoding-error
event under `(sourceRandPMF pR).toMeasure`. -/
theorem RandomIndexCode.userErrorProb_eq_measureReal [Fintype V] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R] {D : Digraph V}
    (C : D.RandomIndexCode R M) (pR : PMF R) (i : V) :
    C.userErrorProb pR i =
      (RandomIndexCode.sourceRandPMF pR).toMeasure.real
        {xr : (V → Bool) × R |
          C.dec i (C.enc xr.1 xr.2) (Set.domRestrict (D.sideInfo i) xr.1) xr.2 ≠ xr.1 i} := by
  classical
  let S : Set ((V → Bool) × R) :=
    {xr | C.dec i (C.enc xr.1 xr.2) (Set.domRestrict (D.sideInfo i) xr.1) xr.2 ≠ xr.1 i}
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  rw [userErrorProb_def, Measure.real, PMF.toMeasure_apply _ hS, tsum_fintype,
    ENNReal.toReal_sum fun xr _ ↦ by
      by_cases hxr : xr ∈ S
      · simpa [Set.indicator, hxr] using (RandomIndexCode.sourceRandPMF pR).apply_ne_top xr
      · simp [Set.indicator, hxr]]
  refine Finset.sum_congr rfl fun xr _ ↦ ?_
  by_cases hxr : C.dec i (C.enc xr.1 xr.2) (Set.domRestrict (D.sideInfo i) xr.1) xr.2 ≠ xr.1 i
  · simp [S, Set.indicator, hxr]
  · simp [S, Set.indicator, hxr]

/-- A randomized binary index code `C` is `δ`-error under `pR` if every receiver's decoding error
probability is at most `δ`. -/
def RandomIndexCode.IsDeltaError [Fintype V] [Fintype R] {D : Digraph V}
    (C : D.RandomIndexCode R M) (pR : PMF R) (δ : ℝ) : Prop :=
  ∀ i : V, C.userErrorProb pR i ≤ δ

/-- Definitional unfolding of `Digraph.RandomIndexCode.IsDeltaError`. -/
lemma RandomIndexCode.isDeltaError_def [Fintype V] [Fintype R] {D : Digraph V}
    (C : D.RandomIndexCode R M) (pR : PMF R) (δ : ℝ) :
    C.IsDeltaError pR δ = ∀ i : V, C.userErrorProb pR i ≤ δ := by rfl

/-- Logical characterization of `Digraph.RandomIndexCode.IsDeltaError`. -/
@[simp, grind =]
theorem RandomIndexCode.isDeltaError_iff [Fintype V] [Fintype R] {D : Digraph V}
    {C : D.RandomIndexCode R M} {pR : PMF R} {δ : ℝ} :
    C.IsDeltaError pR δ ↔ ∀ i : V, C.userErrorProb pR i ≤ δ := by rfl

/-- Every deterministic binary index encoding induces a randomized binary index code with trivial
`Unit` randomness. -/
def RandomIndexCode.ofIsIndexEncoding {D : Digraph V} {enc : (V → Bool) → M}
    (henc : D.IsIndexEncoding enc) : D.RandomIndexCode Unit M where
  enc x _ := enc x
  dec i m s _ := Classical.choose (henc i) (m, s)

/-- Definitional unfolding of `Digraph.RandomIndexCode.ofIsIndexEncoding`. -/
lemma RandomIndexCode.ofIsIndexEncoding_def {D : Digraph V} {enc : (V → Bool) → M}
    (henc : D.IsIndexEncoding enc) :
    RandomIndexCode.ofIsIndexEncoding henc =
      ⟨fun x _ ↦ enc x, fun i m s _ ↦ Classical.choose (henc i) (m, s)⟩ := by rfl

/-- The encoder of `RandomIndexCode.ofIsIndexEncoding` agrees with the underlying deterministic
encoder. -/
@[simp, grind =]
theorem RandomIndexCode.ofIsIndexEncoding_enc {D : Digraph V} {enc : (V → Bool) → M}
    (henc : D.IsIndexEncoding enc) (x : V → Bool) (u : Unit) :
    (RandomIndexCode.ofIsIndexEncoding henc).enc x u = enc x := by rfl

/-- A deterministic binary index encoding yields a `0`-error randomized binary index code under
`PMF.pure ()`. -/
theorem RandomIndexCode.isDeltaError_zero_ofIsIndexEncoding [Fintype V] {D : Digraph V}
    {enc : (V → Bool) → M} (henc : D.IsIndexEncoding enc) :
    (RandomIndexCode.ofIsIndexEncoding henc).IsDeltaError (PMF.pure ()) 0 := by
  classical
  intro i
  rw [userErrorProb_def]
  have hzero :
      (∑ xr : (V → Bool) × Unit,
        if (RandomIndexCode.ofIsIndexEncoding henc).dec i
            ((RandomIndexCode.ofIsIndexEncoding henc).enc xr.1 xr.2)
            (Set.domRestrict (D.sideInfo i) xr.1) xr.2 ≠ xr.1 i
        then (RandomIndexCode.sourceRandPMF (PMF.pure ()) xr).toReal else 0) = 0 := by
    refine Finset.sum_eq_zero fun xr _ ↦ ?_
    have hdec :
        (RandomIndexCode.ofIsIndexEncoding henc).dec i
            ((RandomIndexCode.ofIsIndexEncoding henc).enc xr.1 xr.2)
            (Set.domRestrict (D.sideInfo i) xr.1) xr.2 = xr.1 i := by
      rw [ofIsIndexEncoding_def]
      exact Classical.choose_spec (henc i) xr.1
    rw [hdec]
    simp
  exact hzero.le

end RandomIndexCode

/-! ### 2. Acyclic-subgraph entropy converse -/

section AcyclicConverse

variable {V R M : Type*}

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma condEntropyRVBase_comp_equiv_left {Ω X X' Y : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype X'] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSingletonClass X']
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (q : ℕ) (e : X ≃ᵐ X') {U : Ω → X} {V' : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V' P) :
    condEntropyRVBase q (e ∘ U) V' P = condEntropyRVBase q U V' P := by
  rw [condEntropyRVBase_def, condEntropyRVBase_def, condEntropyRVReal_comp_equiv_left e hU hV]

private def finSnocMeasurableEquiv (m : ℕ) :
    (Fin (m + 1) → Bool) ≃ᵐ Bool × (Fin m → Bool) where
  toFun f := (f ⟨m, Nat.lt_succ_self m⟩, fun j : Fin m ↦ f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
  invFun p i := if h : i.1 < m then p.2 ⟨i.1, h⟩ else p.1
  left_inv f := by
    ext i
    dsimp only
    split_ifs with h
    · rfl
    · have hi : i = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.2) (Nat.not_lt.mp h))
      rw [hi]
  right_inv p := by
    rcases p with ⟨b, g⟩
    apply Prod.ext
    · simp
    · ext j
      simp [Fin.is_lt]
  measurable_toFun := measurable_of_finite _
  measurable_invFun := measurable_of_finite _

private lemma condEntropyRVBase_prefix_chain {Ω Z : Type*} [MeasurableSpace Ω]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {n : ℕ} (X : Fin n → Ω → Bool) (W : Ω → Z) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ k : Fin n, AEMeasurable (X k) P) (hW : AEMeasurable W P) :
    ∀ (m : ℕ) (hm : m ≤ n),
      condEntropyRVBase 2 (fun ω (j : Fin m) ↦ X ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ω) W P =
        ∑ k : Fin m,
          condEntropyRVBase 2 (X ⟨k.1, lt_of_lt_of_le k.2 hm⟩)
            (fun ω ↦ ((fun j : Fin k.1 ↦ X ⟨j.1, lt_of_lt_of_le (j.2.trans k.2) hm⟩ ω), W ω)) P
  | 0, hm => by
    have hconst : (fun ω (j : Fin 0) ↦ X ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ω) =
        fun _ ↦ Fin.elim0 := by
      ext ω j
      exact Fin.elim0 j
    rw [hconst, condEntropyRVBase_const_left 2 Fin.elim0 hW, Finset.univ_eq_empty,
      Finset.sum_empty]
  | m + 1, hm => by
    have hm' : m ≤ n := Nat.le_of_succ_le hm
    have hpref_m : AEMeasurable (fun ω (j : Fin m) ↦ X ⟨j.1, lt_of_lt_of_le j.2 hm'⟩ ω) P :=
      aemeasurable_pi_iff.mpr fun j ↦ hX ⟨j.1, lt_of_lt_of_le j.2 hm'⟩
    have hpref_succ :
        AEMeasurable (fun ω (j : Fin (m + 1)) ↦ X ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ω) P :=
      aemeasurable_pi_iff.mpr fun j ↦ hX ⟨j.1, lt_of_lt_of_le j.2 hm⟩
    have hcomp :
        (finSnocMeasurableEquiv m ∘
          fun ω (j : Fin (m + 1)) ↦ X ⟨j.1, lt_of_lt_of_le j.2 hm⟩ ω) =
        fun ω ↦ (X ⟨m, hm⟩ ω, fun j : Fin m ↦ X ⟨j.1, lt_of_lt_of_le j.2 hm'⟩ ω) := by
      ext ω <;> rfl
    rw [← condEntropyRVBase_comp_equiv_left 2 (finSnocMeasurableEquiv m) hpref_succ hW, hcomp,
      condEntropyRVBase_prod_left 2 (hX ⟨m, hm⟩) hpref_m hW,
      condEntropyRVBase_prefix_chain X W P hX hW m hm', Fin.sum_univ_castSucc]
    rfl

private def splitSourceEquiv {S : Finset V} [DecidablePred (· ∈ S)] (τ : Fin S.card ≃ S) :
    ((V → Bool) × R) ≃ (Fin S.card → Bool) × (({v : V // v ∉ S} → Bool) × R) where
  toFun xr := (fun k ↦ xr.1 (τ k).1, (fun v ↦ xr.1 v.1, xr.2))
  invFun p :=
    (fun v ↦ if hv : v ∈ S then p.1 (τ.symm ⟨v, hv⟩) else p.2.1 ⟨v, hv⟩, p.2.2)
  left_inv xr := by
    apply Prod.ext
    · ext v
      dsimp only
      split_ifs with hv
      · simp
      · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨a, b, r⟩
    apply Prod.ext
    · ext k
      simp [(τ k).2]
    · apply Prod.ext
      · ext v
        simp [v.2]
      · rfl

private lemma map_splitSource_eq_prod [Fintype V] [DecidableEq V] [Finite R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    {S : Finset V} [DecidablePred (· ∈ S)] (τ : Fin S.card ≃ S) (pR : PMF R) :
    (RandomIndexCode.sourceRandPMF pR).toMeasure.map (splitSourceEquiv τ) =
      (PMF.uniformFintype (Fin S.card → Bool)).toMeasure.prod
        ((PMF.uniformFintype ({v : V // v ∉ S} → Bool)).prod pR).toMeasure := by
  have he_meas : Measurable (splitSourceEquiv (R := R) τ) := measurable_of_finite _
  rw [PMF.toMeasure_map _ _ he_meas]
  refine Measure.ext_of_singleton fun p ↦ ?_
  rcases p with ⟨a, b, r⟩
  have hmap_apply :
      ((RandomIndexCode.sourceRandPMF pR).map (splitSourceEquiv τ)) (a, b, r) =
        RandomIndexCode.sourceRandPMF pR ((splitSourceEquiv τ).symm (a, b, r)) := by
    rw [PMF.map_apply, tsum_eq_single ((splitSourceEquiv τ).symm (a, b, r)) fun x hx ↦ ?_]
    · simp
    · have hne : (a, b, r) ≠ splitSourceEquiv τ x := fun h ↦
        hx ((splitSourceEquiv τ).symm_apply_eq.mpr h).symm
      simp [hne]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hmap_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    RandomIndexCode.sourceRandPMF_apply, PMF.uniformFintype_apply, PMF.prod_apply,
    PMF.uniformFintype_apply]
  have hcard_add : S.card + Fintype.card {v : V // v ∉ S} = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.add_sub_cancel' (Finset.card_le_univ S)]
  have hpow :
      (2 ^ Fintype.card V : ℕ) =
        Fintype.card (Fin S.card → Bool) * Fintype.card ({v : V // v ∉ S} → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool, ← pow_add, hcard_add]
  have hinv :
      ((2 ^ Fintype.card V : ℕ) : ℝ≥0∞)⁻¹ =
        (Fintype.card (Fin S.card → Bool) : ℝ≥0∞)⁻¹ *
          (Fintype.card ({v : V // v ∉ S} → Bool) : ℝ≥0∞)⁻¹ := by
    rw [hpow, Nat.cast_mul, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  change ((2 ^ Fintype.card V : ℕ) : ℝ≥0∞)⁻¹ * pR r = _
  rw [hinv, mul_assoc]

private lemma condEntropyRVBase_source_indep [Fintype V] [DecidableEq V] [Fintype R]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    {S : Finset V} [DecidablePred (· ∈ S)] (τ : Fin S.card ≃ S) (pR : PMF R) :
    condEntropyRVBase 2
      (fun xr : (V → Bool) × R ↦ fun k : Fin S.card ↦ xr.1 (τ k).1)
      (fun xr : (V → Bool) × R ↦ (fun v : {v : V // v ∉ S} ↦ xr.1 v.1, xr.2))
      (RandomIndexCode.sourceRandPMF pR).toMeasure = (S.card : ℝ) := by
  rw [condEntropyRVBase_def, condEntropyRVReal_def]
  have hmap := map_splitSource_eq_prod τ pR
  change condEntropyReal ((RandomIndexCode.sourceRandPMF pR).toMeasure.map
    (splitSourceEquiv τ)) / Real.log (2 : ℕ) = (S.card : ℝ)
  rw [hmap, condEntropyReal_prod, ← shannonEntropyBase_def,
    ← pmfEntropyBase_eq_shannonEntropyBase_toMeasure, pmfEntropyBase_uniformFintype_eq_logb,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

private lemma condEntropyRVBase_bit_le_binEntropy [Fintype V] [DecidableEq V] [Fintype R]
    [Fintype M] [MeasurableSpace R] [MeasurableSingletonClass R]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    {D : Digraph V} (C : D.RandomIndexCode R M) (pR : PMF R) (i : V)
    [DecidablePred (· ∈ D.sideInfo i)] :
    condEntropyRVBase 2 (fun xr : (V → Bool) × R ↦ xr.1 i)
      (fun xr : (V → Bool) × R ↦ (C.enc xr.1 xr.2, Set.domRestrict (D.sideInfo i) xr.1, xr.2))
      (RandomIndexCode.sourceRandPMF pR).toMeasure ≤
    binEntropyBase 2 (C.userErrorProb pR i) := by
  let gHat : M × (D.sideInfo i → Bool) × R → Bool := fun p ↦ C.dec i p.1 p.2.1 p.2.2
  have h := condEntropyRVBase_le_binEntropyBase_of_card_two 2 Fintype.card_bool
    (P := (RandomIndexCode.sourceRandPMF pR).toMeasure)
    (U := fun xr : (V → Bool) × R ↦ xr.1 i)
    (V := fun xr : (V → Bool) × R ↦ (C.enc xr.1 xr.2, Set.domRestrict (D.sideInfo i) xr.1, xr.2))
    (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aemeasurable
    (measurable_of_finite gHat)
  simpa only [gHat, ← C.userErrorProb_eq_measureReal pR i] using h

/-- **Acyclic-subgraph MAIS converse** (Bar-Yossef--Birk--Jayram--Kol 2011): for any finite
digraph `D`, any acyclic induced vertex subset `S`, any `δ ≤ 1/2`, and any `δ`-error
randomized binary index code `C`, the conditional broadcast entropy satisfies
`|S| · (1 - h₂(δ)) ≤ H₂(M | R)`. -/
theorem card_mul_one_sub_binEntropy_le_condEntropyRVBase
    [Fintype V] [Fintype R] [Fintype M]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    {D : Digraph V} {S : Finset V} (hS : (D.induce (S : Set V)).IsAcyclic)
    (C : D.RandomIndexCode R M) (pR : PMF R) {δ : ℝ}
    (hδ1 : δ ≤ 1 / 2) (hC : C.IsDeltaError pR δ) :
    (S.card : ℝ) * (1 - binEntropyBase 2 δ) ≤
      condEntropyRVBase 2 (fun xr : (V → Bool) × R ↦ C.enc xr.1 xr.2) Prod.snd
        (RandomIndexCode.sourceRandPMF pR).toMeasure := by
  classical
  have hSrev : (D.induce (S : Set V)).reverse.IsAcyclic :=
    (Digraph.isAcyclic_reverse_iff).mpr hS
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hSrev
  let eCard : Fin (Fintype.card S) ≃ Fin S.card := finCongr (Fintype.card_coe S)
  let τ : Fin S.card ≃ S := (σ.trans eCard).symm
  have hτ : ∀ a b : Fin S.card, D.Adj (τ a).1 (τ b).1 → b < a := by
    intro a b hab
    have hlt : σ (τ b) < σ (τ a) :=
      hσ ((Digraph.reverse_adj _ _ _).mpr (Digraph.induce_adj.mpr hab))
    have hval : (eCard (σ (τ b))).1 < (eCard (σ (τ a))).1 := hlt
    have ha : eCard (σ (τ a)) = a := (σ.trans eCard).apply_symm_apply a
    have hb : eCard (σ (τ b)) = b := (σ.trans eCard).apply_symm_apply b
    rw [ha, hb] at hval
    exact hval
  let P : Measure ((V → Bool) × R) := (RandomIndexCode.sourceRandPMF pR).toMeasure
  let XS : (V → Bool) × R → Fin S.card → Bool := fun xr k ↦ xr.1 (τ k).1
  let XSc : (V → Bool) × R → {v : V // v ∉ S} → Bool := fun xr v ↦ xr.1 v.1
  let Rrv : (V → Bool) × R → R := Prod.snd
  let Mrv : (V → Bool) × R → M := fun xr ↦ C.enc xr.1 xr.2
  let W : (V → Bool) × R → ({v : V // v ∉ S} → Bool) × R := fun xr ↦ (XSc xr, Rrv xr)
  let Z : (V → Bool) × R → M × (({v : V // v ∉ S} → Bool) × R) := fun xr ↦ (Mrv xr, W xr)
  have hXS : AEMeasurable XS P := (measurable_of_finite XS).aemeasurable
  have hXSc : AEMeasurable XSc P := (measurable_of_finite XSc).aemeasurable
  have hRrv : AEMeasurable Rrv P := measurable_snd.aemeasurable
  have hMrv : AEMeasurable Mrv P := (measurable_of_finite Mrv).aemeasurable
  have hW : AEMeasurable W P := hXSc.prodMk hRrv
  have hZ : AEMeasurable Z P := hMrv.prodMk hW
  have hindep : condEntropyRVBase 2 XS W P = (S.card : ℝ) :=
    condEntropyRVBase_source_indep τ pR
  have hstep1 :
      condEntropyRVBase 2 XS W P - condEntropyRVBase 2 XS Z P ≤
        condEntropyRVBase 2 Mrv Rrv P := by
    calc
      condEntropyRVBase 2 XS W P - condEntropyRVBase 2 XS Z P
          = condMutualInfoRVBase 2 XS Mrv W P :=
            (condMutualInfoRVBase_eq_cond_sub 2 hXS hMrv hW).symm
      _ = condMutualInfoRVBase 2 Mrv XS W P :=
            condMutualInfoRVBase_comm 2 hXS hMrv hW
      _ = condEntropyRVBase 2 Mrv W P -
            condEntropyRVBase 2 Mrv (fun xr ↦ (XS xr, W xr)) P :=
            condMutualInfoRVBase_eq_cond_sub 2 hMrv hXS hW
      _ ≤ condEntropyRVBase 2 Mrv W P :=
            sub_le_self _ (condEntropyRVBase_nonneg 2 Mrv (fun xr ↦ (XS xr, W xr)) P)
      _ ≤ condEntropyRVBase 2 Mrv Rrv P :=
            condEntropyRVBase_prod_right_le 2 hMrv hXSc hRrv
  have hchain :
      condEntropyRVBase 2 XS Z P =
        ∑ k : Fin S.card,
          condEntropyRVBase 2 (fun xr ↦ xr.1 (τ k).1)
            (fun xr ↦ ((fun j : Fin k.1 ↦ xr.1 (τ ⟨j.1, j.2.trans k.2⟩).1), Z xr)) P := by
    simpa [XS] using condEntropyRVBase_prefix_chain (fun k xr ↦ xr.1 (τ k).1) Z P
      (fun k ↦ (measurable_of_finite _).aemeasurable) hZ S.card le_rfl
  have hterm : ∀ k : Fin S.card,
      condEntropyRVBase 2 (fun xr ↦ xr.1 (τ k).1)
        (fun xr ↦ ((fun j : Fin k.1 ↦ xr.1 (τ ⟨j.1, j.2.trans k.2⟩).1), Z xr)) P ≤
      binEntropyBase 2 δ := by
    intro k
    let i : V := (τ k).1
    let hk : (Fin k.1 → Bool) × (M × (({v : V // v ∉ S} → Bool) × R)) →
        M × (D.sideInfo i → Bool) × R :=
      fun p ↦
        (p.2.1,
          (fun v : D.sideInfo i ↦
            if hv : v.1 ∈ S then
              have hbk : (τ.symm ⟨v.1, hv⟩).1 < k.1 := by
                have hadj : D.Adj (τ k).1 (τ (τ.symm ⟨v.1, hv⟩)).1 := by
                  simpa [i] using (Digraph.mem_sideInfo_iff.mp v.2).1
                exact hτ k (τ.symm ⟨v.1, hv⟩) hadj
              p.1 ⟨(τ.symm ⟨v.1, hv⟩).1, hbk⟩
            else
              p.2.2.1 ⟨v.1, hv⟩),
          p.2.2.2)
    have hcomp :
        hk ∘ (fun xr : (V → Bool) × R ↦
          ((fun j : Fin k.1 ↦ xr.1 (τ ⟨j.1, j.2.trans k.2⟩).1), Z xr)) =
          fun xr : (V → Bool) × R ↦
            (C.enc xr.1 xr.2, Set.domRestrict (D.sideInfo i) xr.1, xr.2) := by
      funext xr
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · funext ⟨v, hvside⟩
          dsimp only [Function.comp_apply, hk, Set.domRestrict, Z, XSc, Rrv, Mrv]
          split_ifs with hv
          · simp
          · rfl
        · rfl
    have hcond_le :
        condEntropyRVBase 2 (fun xr ↦ xr.1 i)
          (fun xr ↦ ((fun j : Fin k.1 ↦ xr.1 (τ ⟨j.1, j.2.trans k.2⟩).1), Z xr)) P ≤
        condEntropyRVBase 2 (fun xr ↦ xr.1 i)
          (fun xr ↦ (C.enc xr.1 xr.2, Set.domRestrict (D.sideInfo i) xr.1, xr.2)) P := by
      rw [← hcomp]
      exact condEntropyRVBase_le_comp_right 2
        (measurable_of_finite _).aemeasurable
        (measurable_of_finite _).aemeasurable
        (measurable_of_finite hk)
    exact (hcond_le.trans (condEntropyRVBase_bit_le_binEntropy C pR i)).trans
      (binEntropyBase_mono_on_Icc_half 2 (C.userErrorProb_nonneg pR i) (hC i) hδ1)
  have hsum_le : condEntropyRVBase 2 XS Z P ≤ (S.card : ℝ) * binEntropyBase 2 δ := by
    rw [hchain]
    calc
      ∑ k : Fin S.card,
          condEntropyRVBase 2 (fun xr ↦ xr.1 (τ k).1)
            (fun xr ↦ ((fun j : Fin k.1 ↦ xr.1 (τ ⟨j.1, j.2.trans k.2⟩).1), Z xr)) P
          ≤ ∑ _k : Fin S.card, binEntropyBase 2 δ := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (S.card : ℝ) * binEntropyBase 2 δ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end AcyclicConverse

/-! ### 3. MAIS converse theorems and corollaries -/

section MAISConverse

variable {V R M : Type*}

/-- **MAIS conditional-entropy converse** (Bar-Yossef--Birk--Jayram--Kol 2011, Theorem 3):
for any finite digraph `D`, any `δ ≤ 1/2`, and any `δ`-error randomized binary index code `C`,
`MAIS(D) · (1 - h₂(δ)) ≤ H₂(M | R)`. -/
theorem mais_mul_one_sub_binEntropy_le_condEntropyRVBase
    [Fintype V] [Fintype R] [Fintype M]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    {D : Digraph V} (C : D.RandomIndexCode R M) (pR : PMF R) {δ : ℝ}
    (hδ1 : δ ≤ 1 / 2) (hC : C.IsDeltaError pR δ) :
    (D.mais : ℝ) * (1 - binEntropyBase 2 δ) ≤
      condEntropyRVBase 2 (fun xr : (V → Bool) × R ↦ C.enc xr.1 xr.2) Prod.snd
        (RandomIndexCode.sourceRandPMF pR).toMeasure := by
  obtain ⟨S, hS, hcard⟩ := D.exists_finset_isAcyclic_induce_card_eq_mais
  rw [← hcard]
  exact card_mul_one_sub_binEntropy_le_condEntropyRVBase hS C pR hδ1 hC

/-- **MAIS Shannon-entropy converse**: under the same hypotheses,
`MAIS(D) · (1 - h₂(δ)) ≤ H₂(M)`. -/
theorem mais_mul_one_sub_binEntropy_le_shannonEntropyRVBase
    [Fintype V] [Fintype R] [Fintype M]
    [MeasurableSpace R] [MeasurableSingletonClass R]
    [MeasurableSpace M] [MeasurableSingletonClass M]
    {D : Digraph V} (C : D.RandomIndexCode R M) (pR : PMF R) {δ : ℝ}
    (hδ1 : δ ≤ 1 / 2) (hC : C.IsDeltaError pR δ) :
    (D.mais : ℝ) * (1 - binEntropyBase 2 δ) ≤
      shannonEntropyRVBase 2 (fun xr : (V → Bool) × R ↦ C.enc xr.1 xr.2)
        (RandomIndexCode.sourceRandPMF pR).toMeasure :=
  (mais_mul_one_sub_binEntropy_le_condEntropyRVBase C pR hδ1 hC).trans
    (condEntropyRVBase_le_shannonEntropyRVBase 2
      (measurable_of_finite _).aemeasurable measurable_snd.aemeasurable)

/-- **MAIS broadcast-cardinality converse** (Bar-Yossef--Birk--Jayram--Kol 2011, Theorem 3):
for any finite digraph `D`, any `δ ≤ 1/2`, and any `δ`-error randomized binary index code `C`
with broadcast alphabet `M`, `MAIS(D) · (1 - h₂(δ)) ≤ log₂ |M|`. -/
theorem mais_mul_one_sub_binEntropy_le_logb_card
    [Fintype V] [Fintype R] [Fintype M]
    {D : Digraph V} (C : D.RandomIndexCode R M) (pR : PMF R) {δ : ℝ}
    (hδ1 : δ ≤ 1 / 2) (hC : C.IsDeltaError pR δ) :
    (D.mais : ℝ) * (1 - binEntropyBase 2 δ) ≤ Real.logb 2 (Fintype.card M) := by
  let _ : MeasurableSpace R := ⊤
  let _ : MeasurableSpace M := ⊤
  have hle := (mais_mul_one_sub_binEntropy_le_shannonEntropyRVBase C pR hδ1 hC).trans
    (shannonEntropyRVBase_le_logb_card 2
      (measurable_of_finite (fun xr : (V → Bool) × R ↦ C.enc xr.1 xr.2)).aemeasurable)
  simpa using hle

/-- **MAIS binary-length converse**: for any `δ`-error randomized binary index code broadcasting
`ℓ`-bit strings (`M = Fin ℓ → Bool`), `MAIS(D) · (1 - h₂(δ)) ≤ ℓ`. -/
theorem mais_mul_one_sub_binEntropy_le_length
    [Fintype V] [Fintype R] {D : Digraph V} {ℓ : ℕ}
    (C : D.RandomIndexCode R (Fin ℓ → Bool)) (pR : PMF R) {δ : ℝ}
    (hδ1 : δ ≤ 1 / 2) (hC : C.IsDeltaError pR δ) :
    (D.mais : ℝ) * (1 - binEntropyBase 2 δ) ≤ (ℓ : ℝ) := by
  have h := mais_mul_one_sub_binEntropy_le_logb_card C pR hδ1 hC
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
  exact h

/-- **Deterministic MAIS cardinality lower bound**: any zero-error deterministic binary index
encoding for `D` satisfies `MAIS(D) ≤ log₂ |M|`. -/
theorem mais_le_logb_card_of_isIndexEncoding [Finite V] [Fintype M]
    {D : Digraph V} {enc : (V → Bool) → M} (henc : D.IsIndexEncoding enc) :
    (D.mais : ℝ) ≤ Real.logb 2 (Fintype.card M) := by
  let _ : Fintype V := Fintype.ofFinite V
  have h := mais_mul_one_sub_binEntropy_le_logb_card
    (RandomIndexCode.ofIsIndexEncoding henc) (PMF.pure ()) (by norm_num)
    (RandomIndexCode.isDeltaError_zero_ofIsIndexEncoding henc)
  simpa [binEntropyBase_zero] using h

/-- **Deterministic MAIS bit-length lower bound**: any zero-error deterministic binary index
encoding for `D` satisfies `MAIS(D) ≤ bitLength M`. -/
theorem mais_le_bitLength_of_isIndexEncoding [Finite V] [Fintype M]
    {D : Digraph V} {enc : (V → Bool) → M} (henc : D.IsIndexEncoding enc) :
    D.mais ≤ bitLength M := by
  have hlog : (D.mais : ℝ) ≤ Real.logb 2 (Fintype.card M) :=
    mais_le_logb_card_of_isIndexEncoding henc
  have hMpos : 0 < Fintype.card M := by
    have : Nonempty M := ⟨enc (fun _ ↦ false)⟩
    exact Fintype.card_pos
  have hle_pow : (Fintype.card M : ℝ) ≤ (2 : ℝ) ^ bitLength M := by
    exact_mod_cast le_two_pow_bitLength M
  have hlog_le : Real.logb 2 (Fintype.card M) ≤ (bitLength M : ℝ) := by
    calc
      Real.logb 2 (Fintype.card M)
          ≤ Real.logb 2 ((2 : ℝ) ^ bitLength M) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hMpos) hle_pow
      _ = (bitLength M : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  exact_mod_cast hlog.trans hlog_le

end MAISConverse

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- Concrete tight witness on the empty 3-vertex digraph `⊥ : Digraph (Fin 3)`: the identity
broadcast code of length `3` is `0`-error and attains `MAIS = 3` and
`H₂(M | R) = MAIS · (1 - h₂(0)) = 3`. -/
theorem exists_fin_three_zero_error_mais_attained :
    ∃ (C : (⊥ : Digraph (Fin 3)).RandomIndexCode Unit (Fin 3 → Bool)),
      C.IsDeltaError (PMF.pure ()) 0 ∧
      (⊥ : Digraph (Fin 3)).mais = 3 ∧
      ((⊥ : Digraph (Fin 3)).mais : ℝ) * (1 - binEntropyBase 2 0) = 3 ∧
      condEntropyRVBase 2 (fun xr : (Fin 3 → Bool) × Unit ↦ C.enc xr.1 xr.2) Prod.snd
        (RandomIndexCode.sourceRandPMF (PMF.pure ())).toMeasure = 3 := by
  let C : (⊥ : Digraph (Fin 3)).RandomIndexCode Unit (Fin 3 → Bool) :=
    ⟨fun x _ ↦ x, fun i m _ _ ↦ m i⟩
  have h0 : C.IsDeltaError (PMF.pure ()) 0 := by
    intro i
    rw [RandomIndexCode.userErrorProb_def]
    simp [C]
  have hmais : (⊥ : Digraph (Fin 3)).mais = 3 := by
    rw [Digraph.mais_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbound : ((⊥ : Digraph (Fin 3)).mais : ℝ) * (1 - binEntropyBase 2 0) = 3 := by
    rw [hmais, binEntropyBase_zero]
    norm_num
  have hge :
      (3 : ℝ) ≤
        condEntropyRVBase 2 (fun xr : (Fin 3 → Bool) × Unit ↦ C.enc xr.1 xr.2) Prod.snd
          (RandomIndexCode.sourceRandPMF (PMF.pure ())).toMeasure := by
    rw [← hbound]
    exact mais_mul_one_sub_binEntropy_le_condEntropyRVBase C (PMF.pure ()) (by norm_num) h0
  have hle :
      condEntropyRVBase 2 (fun xr : (Fin 3 → Bool) × Unit ↦ C.enc xr.1 xr.2) Prod.snd
        (RandomIndexCode.sourceRandPMF (PMF.pure ())).toMeasure ≤ 3 := by
    calc
      condEntropyRVBase 2 (fun xr : (Fin 3 → Bool) × Unit ↦ C.enc xr.1 xr.2) Prod.snd
          (RandomIndexCode.sourceRandPMF (PMF.pure ())).toMeasure
          ≤ shannonEntropyRVBase 2 (fun xr : (Fin 3 → Bool) × Unit ↦ C.enc xr.1 xr.2)
              (RandomIndexCode.sourceRandPMF (PMF.pure ())).toMeasure :=
            condEntropyRVBase_le_shannonEntropyRVBase 2
              (measurable_of_finite _).aemeasurable measurable_snd.aemeasurable
      _ ≤ Real.logb ((2 : ℕ) : ℝ) (Fintype.card (Fin 3 → Bool)) :=
            shannonEntropyRVBase_le_logb_card 2 (measurable_of_finite _).aemeasurable
      _ = 3 := by
            rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
              Nat.cast_ofNat, Real.logb_pow,
              Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
            norm_num
  exact ⟨C, h0, hmais, hbound, le_antisymm hle hge⟩

/-- Concrete genuinely randomized `(1/4)`-error witness on `⊥ : Digraph (Fin 2)`: flipping all
source bits when uniform randomness `r : Fin 4` equals `0` yields exact per-user error probability
`1 / 4` and a strictly positive MAIS lower bound bounded above by the broadcast length `2`. -/
theorem exists_fin_two_quarter_error_mais_pos :
    ∃ (C : (⊥ : Digraph (Fin 2)).RandomIndexCode (Fin 4) (Fin 2 → Bool)),
      (∀ i : Fin 2, C.userErrorProb (PMF.uniformFintype (Fin 4)) i = 1 / 4) ∧
      C.IsDeltaError (PMF.uniformFintype (Fin 4)) (1 / 4) ∧
      0 < ((⊥ : Digraph (Fin 2)).mais : ℝ) * (1 - binEntropyBase 2 (1 / 4)) ∧
      ((⊥ : Digraph (Fin 2)).mais : ℝ) * (1 - binEntropyBase 2 (1 / 4)) ≤ 2 := by
  let C : (⊥ : Digraph (Fin 2)).RandomIndexCode (Fin 4) (Fin 2 → Bool) :=
    ⟨fun x r ↦ if r = 0 then (fun j ↦ !(x j)) else x, fun i m _ _ ↦ m i⟩
  have herr : ∀ i : Fin 2, C.userErrorProb (PMF.uniformFintype (Fin 4)) i = 1 / 4 := by
    intro i
    rw [C.userErrorProb_eq_sum (PMF.uniformFintype (Fin 4)) i, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin 2 → Bool,
        (∑ r : Fin 4,
          if C.dec i (C.enc x r) (Set.domRestrict ((⊥ : Digraph (Fin 2)).sideInfo i) x) r ≠ x i
          then (RandomIndexCode.sourceRandPMF (PMF.uniformFintype (Fin 4)) (x, r)).toReal
          else 0) = (1 / 16 : ℝ) := by
      intro x
      have hterm : ∀ r : Fin 4,
          (if C.dec i (C.enc x r) (Set.domRestrict ((⊥ : Digraph (Fin 2)).sideInfo i) x) r ≠ x i
            then (RandomIndexCode.sourceRandPMF (PMF.uniformFintype (Fin 4)) (x, r)).toReal
            else 0) = if r = 0 then (1 / 16 : ℝ) else 0 := by
        intro r
        by_cases hr : r = 0
        · subst hr
          simp only [C, ↓reduceIte, RandomIndexCode.sourceRandPMF_apply,
            PMF.uniformFintype_apply, Fintype.card_fin]
          norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv]
        · simp [C, hr]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 4)]
      simp
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hdelta : C.IsDeltaError (PMF.uniformFintype (Fin 4)) (1 / 4) := fun i ↦ (herr i).le
  have hmais : (⊥ : Digraph (Fin 2)).mais = 2 := by
    rw [Digraph.mais_bot, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hlt : binEntropyBase 2 (1 / 4) < 1 := by
    have hstrict : Real.binEntropy (1 / 4 : ℝ) < Real.binEntropy (2⁻¹ : ℝ) :=
      Real.binEntropy_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
        (by norm_num)
    calc
      binEntropyBase 2 (1 / 4)
          = Real.binEntropy (1 / 4) / Real.log (2 : ℕ) := binEntropyBase_def 2 (1 / 4)
      _ < Real.binEntropy 2⁻¹ / Real.log (2 : ℕ) :=
            div_lt_div_of_pos_right hstrict (Real.log_pos (by norm_num))
      _ = binEntropyBase 2 2⁻¹ := (binEntropyBase_def 2 2⁻¹).symm
      _ = 1 := binEntropyBase_two_inv_two
  have hpos : 0 < ((⊥ : Digraph (Fin 2)).mais : ℝ) * (1 - binEntropyBase 2 (1 / 4)) := by
    rw [hmais]
    nlinarith
  have hle : ((⊥ : Digraph (Fin 2)).mais : ℝ) * (1 - binEntropyBase 2 (1 / 4)) ≤ 2 :=
    mais_mul_one_sub_binEntropy_le_length C (PMF.uniformFintype (Fin 4)) (by norm_num) hdelta
  exact ⟨C, herr, hdelta, hpos, hle⟩

end Witnesses

end Digraph
