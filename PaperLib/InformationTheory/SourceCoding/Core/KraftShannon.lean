module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.InformationTheory.Coding.PrefixFree
import Mathlib.InformationTheory.Coding.UniquelyDecodable
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Kraft-McMillan Characterization and Shannon Noiseless Source Coding

Constructive Kraft existence (`kraftExist_prefixFree_of_sum_le_one`), explicit McMillan
$k$-th tensor-power bound (`mcmillan_tensorPower_bound`), prefix-free / uniquely decodable
length-realizability equivalence (`kraftMcMillan_uniquelyDecodable_iff`), optimal $D$-ary
prefix-free expected length (`optimalPrefixExpectedLength`), Shannon noiseless source coding
sandwich (`shannonSourceCoding_expectedLength_sandwich`), Cover--Thomas competitive optimality
(`shannonCompetitiveOptimality_le`), and concrete separating witnesses.

All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators ENNReal

namespace InformationTheory.SourceCoding

/-! ### 1. Kraft Constructive Existence and McMillan Tensor-Power Characterization -/

section KraftMcMillan

private def tupleConcat {X A : Type*} {k : ℕ} (c : X → List A) (u : Fin k → X) : List A :=
  (List.ofFn fun i ↦ c (u i)).flatten

private lemma tupleConcat_injective {X A : Type*} {k : ℕ} {c : X → List A}
    (hc : IsUniquelyDecodableCode c) : Function.Injective (tupleConcat c (k := k)) := by
  intro u₁ u₂ hflat
  have hof := hc.isUniquelyDecodable_range _ _
    (fun _ hw ↦ by rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩; exact ⟨u₁ i, rfl⟩)
    (fun _ hw ↦ by rcases List.mem_ofFn.mp hw with ⟨i, rfl⟩; exact ⟨u₂ i, rfl⟩) hflat
  exact funext fun i ↦ hc.injective (congrFun (List.ofFn_injective hof) i)

/-- **Constructive Kraft theorem**: for finite `X`, nonempty finite `A`, and `ℓ : X → ℕ` with
$\sum_x |A|^{-\ell(x)} \le 1$, there exists an injective prefix-free code realizing lengths `ℓ`. -/
theorem kraftExist_prefixFree_of_sum_le_one {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    (ℓ : X → ℕ) (hKraft : ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1) :
    ∃ c : X → List A, IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x :=
  exists_isPrefixFreeCode_of_sum_le_one ℓ hKraft

/-- Explicit `Fin D` specialization of Kraft's constructive existence theorem for `1 ≤ D`. -/
theorem kraftExist_prefixFree_fin_of_sum_le_one {X : Type*} [Fintype X] {D : ℕ} (hD : 1 ≤ D)
    (ℓ : X → ℕ) (hKraft : ∑ x : X, (1 / (D : ℝ)) ^ ℓ x ≤ 1) :
    ∃ c : X → List (Fin D), IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x :=
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
  exists_isPrefixFreeCode_of_sum_le_one (A := Fin D) ℓ (by simpa using hKraft)

/-- **McMillan $k$-th tensor-power bound**: for any finite uniquely decodable code `c` over `A`
and every $k \ge 1$, $(\sum_x |A|^{-|c(x)|})^k \le k \cdot \max_x |c(x)| + 1$. -/
theorem mcmillan_tensorPower_bound {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    {c : X → List A} (hc : IsUniquelyDecodableCode c) {k : ℕ} (hk : 1 ≤ k) :
    (∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length) ^ k ≤
      (k : ℝ) * ((Finset.univ.sup fun x : X ↦ (c x).length : ℕ) : ℝ) + 1 := by
  classical
  set Lmax := Finset.univ.sup fun x : X ↦ (c x).length
  rcases isEmpty_or_nonempty X with _ | _
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_pow (Nat.pos_iff_ne_zero.mp hk)]
    positivity
  · let D : ℝ := Fintype.card A; let T := Finset.univ.image (tupleConcat c (k := k))
    have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Fintype.card_pos
    have hlen (u : Fin k → X) : (tupleConcat c u).length = ∑ i, (c (u i)).length := by
      simp [tupleConcat, List.sum_ofFn]
    have hlen_mem : ∀ w ∈ T, w.length ∈ Finset.Icc k (k * Lmax) := fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨u, _, rfl⟩; rw [hlen, Finset.mem_Icc]
      refine ⟨(calc k = ∑ _i : Fin k, 1 := by simp
          _ ≤ ∑ i : Fin k, (c (u i)).length :=
              Finset.sum_le_sum fun i _ ↦ List.length_pos_of_ne_nil (hc.ne_nil (u i))),
        (Finset.sum_le_sum fun i _ ↦ Finset.le_sup (f := fun x : X ↦ (c x).length)
          (Finset.mem_univ (u i))).trans_eq (by dsimp [Lmax]; simp)⟩
    have hpow : (∑ x : X, (1 / D) ^ (c x).length) ^ k =
        ∑ s ∈ Finset.Icc k (k * Lmax), ∑ w ∈ T with w.length = s, (1 / D) ^ w.length := by
      calc (∑ x : X, (1 / D) ^ (c x).length) ^ k
        _ = ∑ u : Fin k → X, ∏ i : Fin k, (1 / D) ^ (c (u i)).length := Fintype.sum_pow _ k
        _ = ∑ u : Fin k → X, (1 / D) ^ (tupleConcat c u).length := Fintype.sum_congr _ _ fun u ↦ by
            simpa [hlen] using Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ (c (u i)).length) _
        _ = ∑ w ∈ T, (1 / D) ^ w.length := (Finset.sum_image (f :=
            fun w : List A ↦ (1 / D) ^ w.length) fun _ _ _ _ h ↦ tupleConcat_injective hc h).symm
        _ = _ := (Finset.sum_fiberwise_of_maps_to hlen_mem _).symm
    have hfib (s : ℕ) : (∑ w ∈ T with w.length = s, (1 / D) ^ w.length) ≤ 1 := by
      calc ∑ w ∈ T with w.length = s, (1 / D) ^ w.length
        _ = ∑ _w ∈ T.filter (·.length = s), (1 / D) ^ s :=
            Finset.sum_congr rfl fun w hw ↦ by rw [(Finset.mem_filter.mp hw).2]
        _ = ((T.filter (·.length = s)).card : ℝ) * (1 / D) ^ s := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((Fintype.card A) ^ s : ℝ) * (1 / D) ^ s := by
            gcongr; exact_mod_cast Finset.card_filter_length_eq_le
        _ = 1 := by dsimp [D]; rw [one_div_pow, mul_one_div_cancel (pow_ne_zero s hD_pos.ne')]
    have hcard : ((Finset.Icc k (k * Lmax)).card : ℝ) ≤ (k : ℝ) * (Lmax : ℝ) + 1 := by
      exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc k (k * Lmax)).card ≤ k * Lmax + 1)
    exact hpow ▸ (Finset.sum_le_sum fun s _ ↦ hfib s).trans (by simpa using hcard)

/-- Passing $k \to \infty$ in `mcmillan_tensorPower_bound` yields Kraft--McMillan's inequality. -/
theorem mcmillan_le_one_of_tensorPower {X A : Type*} [Fintype X] [Fintype A] [Nonempty A]
    {c : X → List A} (hc : IsUniquelyDecodableCode c) :
    ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length ≤ 1 := by
  by_contra hgt; push Not at hgt
  set K := ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ (c x).length
  set Lmax := Finset.univ.sup fun x : X ↦ (c x).length
  have hK_pos : 0 < K := zero_lt_one.trans hgt
  have hAbs : |1 / K| < 1 := by rwa [abs_of_pos (one_div_pos.mpr hK_pos), div_lt_one hK_pos]
  have ht : Tendsto (fun k : ℕ ↦ (Lmax : ℝ) * ((k : ℝ) * (1 / K) ^ k) + (1 / K) ^ k)
      atTop (nhds 0) := by
    simpa using ((tendsto_self_mul_const_pow_of_abs_lt_one hAbs).const_mul (Lmax : ℝ)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (one_div_nonneg.mpr hK_pos.le)
        ((div_lt_one hK_pos).mpr hgt))
  have ht' : Tendsto (fun m : ℕ ↦ ((Lmax : ℝ) * m + 1) / K ^ m) atTop (nhds 0) :=
    ht.congr fun m ↦ by rw [one_div_pow]; ring
  obtain ⟨k, hk⟩ := eventually_atTop.mp (ht'.eventually (gt_mem_nhds zero_lt_one))
  have hk_b := (div_lt_iff₀ (pow_pos hK_pos (k + 1))).mp (hk (k + 1) (Nat.le_succ k))
  linarith [mcmillan_tensorPower_bound hc (show 1 ≤ k + 1 by omega)]

/-- Length-profile realizability for general finite source alphabets `X`. -/
theorem exists_isPrefixFreeCode_length_iff_sum_le_one {X A : Type*} [Fintype X] [Fintype A]
    [Nonempty A] (ℓ : X → ℕ) :
    (∃ c : X → List A, IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
      ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1 :=
  ⟨fun ⟨_, hc, hl⟩ ↦ by simpa [hl] using hc.sum_one_div_card_pow_length_le_one,
    kraftExist_prefixFree_of_sum_le_one ℓ⟩

/-- Uniquely decodable length-profile realizability for finite alphabets `X` with `|X| ≥ 2`. -/
theorem exists_isUniquelyDecodableCode_length_iff_sum_le_one {X A : Type*} [Fintype X]
    [Nontrivial X] [Fintype A] [Nonempty A] (ℓ : X → ℕ) :
    (∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
      ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1 :=
  ⟨fun ⟨_, hc, hl⟩ ↦ by simpa [hl] using hc.sum_one_div_card_pow_length_le_one, fun hK ↦
    let ⟨c, _, hud, _, hl⟩ := exists_isPrefixFreeCode_and_isUniquelyDecodableCode_of_sum_le_one ℓ hK
    ⟨c, hud, hl⟩⟩

/-- **Kraft--McMillan equivalence**: for finite `X` (`|X| ≥ 2`) and nonempty finite `A`, prefix-free
realizability, uniquely decodable realizability, and Kraft's inequality are equivalent. -/
theorem kraftMcMillan_uniquelyDecodable_iff {X A : Type*} [Fintype X] [Nontrivial X]
    [Fintype A] [Nonempty A] (ℓ : X → ℕ) :
    ((∃ c : X → List A, IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
        (∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x)) ∧
      ((∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
        ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1) :=
  let h1 := exists_isPrefixFreeCode_length_iff_sum_le_one (A := A) ℓ
  let h2 := exists_isUniquelyDecodableCode_length_iff_sum_le_one (A := A) ℓ
  ⟨h1.trans h2.symm, h2⟩

/-- For general finite `X` with positive lengths (`∀ x, 1 ≤ ℓ x`), uniquely decodable
realizability coincides with prefix-free realizability and Kraft's inequality. -/
theorem kraftMcMillan_uniquelyDecodable_iff_of_pos_length {X A : Type*} [Fintype X]
    [Fintype A] [Nonempty A] (ℓ : X → ℕ) (hpos : ∀ x : X, 1 ≤ ℓ x) :
    ((∃ c : X → List A, IsPrefixFreeCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
        (∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x)) ∧
      ((∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
        ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1) := by
  have hpf := exists_isPrefixFreeCode_length_iff_sum_le_one (A := A) ℓ
  have hud : (∃ c : X → List A, IsUniquelyDecodableCode c ∧ ∀ x : X, (c x).length = ℓ x) ↔
      ∑ x : X, (1 / (Fintype.card A : ℝ)) ^ ℓ x ≤ 1 := by
    refine ⟨fun ⟨_, hc, hl⟩ ↦ by simpa [hl] using hc.sum_one_div_card_pow_length_le_one,
      fun hK ↦ ?_⟩
    obtain ⟨c, hpf_c, hlen⟩ := kraftExist_prefixFree_of_sum_le_one (A := A) ℓ hK
    have hne : [] ∉ Set.range c := fun ⟨x, hx⟩ ↦ by
      have := hlen x; rw [hx, List.length_nil] at this; have := hpos x; omega
    exact ⟨c, ⟨hpf_c.injective, hpf_c.isPrefixFree_range.isUniquelyDecodable hne⟩, hlen⟩
  exact ⟨hpf.trans hud.symm, hud⟩

end KraftMcMillan

/-! ### 2. Shannon's Noiseless Source Coding Theorem and Competitive Optimality -/

section ShannonSourceCoding

variable {X A : Type*}

/-- Minimum expected codeword length $L^*(p, D)$ over injective prefix-free $D$-ary codes. -/
@[expose] def optimalPrefixExpectedLength [Fintype X] (p : PMF X) (D : ℕ) : ℝ :=
  sInf {L : ℝ | ∃ c : X → List (Fin D), IsPrefixFreeCode c ∧
    L = expectedCodeLength p (fun x ↦ (c x).length)}

/-- Definitional unfolding of `optimalPrefixExpectedLength`. -/
lemma optimalPrefixExpectedLength_def [Fintype X] (p : PMF X) (D : ℕ) :
    optimalPrefixExpectedLength p D = sInf {L : ℝ | ∃ c : X → List (Fin D), IsPrefixFreeCode c ∧
      L = expectedCodeLength p (fun x ↦ (c x).length)} := rfl

/-- `optimalPrefixExpectedLength p D` is always nonnegative. -/
theorem optimalPrefixExpectedLength_nonneg [Fintype X] (p : PMF X) (D : ℕ) :
    0 ≤ optimalPrefixExpectedLength p D :=
  Real.sInf_nonneg fun _ ⟨_, _, hL⟩ ↦ hL ▸ expectedCodeLength_nonneg p _

/-- Every injective prefix-free code over `A` upper-bounds `optimalPrefixExpectedLength p |A|`. -/
theorem optimalPrefixExpectedLength_le_expectedCodeLength [Fintype X] [Fintype A]
    (p : PMF X) {c : X → List A} (hc : IsPrefixFreeCode c) :
    optimalPrefixExpectedLength p (Fintype.card A) ≤
      expectedCodeLength p (fun x ↦ (c x).length) := by
  let eA := Fintype.equivFin A
  have hc' : IsPrefixFreeCode (fun x ↦ (c x).map eA) :=
    isPrefixFreeCode_iff_forall_prefix.mpr fun x₁ x₂ ⟨t, ht⟩ ↦ by
      rw [show t = (t.map eA.symm).map eA by simp [List.map_map], ← List.map_append] at ht
      exact isPrefixFreeCode_iff_forall_prefix.mp hc x₁ x₂
        ⟨t.map eA.symm, List.map_injective_iff.mpr eA.injective ht⟩
  exact csInf_le ⟨0, fun _ ⟨_, _, hL⟩ ↦ hL ▸ expectedCodeLength_nonneg p _⟩
    ⟨fun x ↦ (c x).map eA, hc', by simp⟩

/-- Every injective uniquely decodable code over `A` upper-bounds
`optimalPrefixExpectedLength p |A|`. -/
theorem optimalPrefixExpectedLength_le_expectedCodeLength_of_uniquelyDecodable [Fintype X]
    [Fintype A] [Nonempty A] (p : PMF X) {c : X → List A} (hc : IsUniquelyDecodableCode c) :
    optimalPrefixExpectedLength p (Fintype.card A) ≤
      expectedCodeLength p (fun x ↦ (c x).length) := by
  obtain ⟨_, hpf', hlen'⟩ :=
    kraftExist_prefixFree_of_sum_le_one (fun x ↦ (c x).length) hc.sum_one_div_card_pow_length_le_one
  simpa [funext hlen'] using optimalPrefixExpectedLength_le_expectedCodeLength p hpf'

/-- For `1 ≤ D`, `optimalPrefixExpectedLength p D` coincides with the infimum over Kraft
profiles. -/
theorem optimalPrefixExpectedLength_eq_sInf_kraft [Fintype X] (p : PMF X) {D : ℕ} (hD : 1 ≤ D) :
    optimalPrefixExpectedLength p D = sInf {L : ℝ | ∃ ℓ : X → ℕ,
      ∑ x : X, (1 / (D : ℝ)) ^ ℓ x ≤ 1 ∧ L = expectedCodeLength p ℓ} := by
  rw [optimalPrefixExpectedLength_def]; congr 1; ext L; constructor
  · rintro ⟨c, hc, rfl⟩; let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD
    exact ⟨fun x ↦ (c x).length, by simpa using hc.sum_one_div_card_pow_length_le_one, rfl⟩
  · rintro ⟨ℓ, hK, rfl⟩; obtain ⟨c, hc, hl⟩ := kraftExist_prefixFree_fin_of_sum_le_one hD ℓ hK
    exact ⟨c, hc, by simp [funext hl]⟩

private lemma exists_prefixFree_fin_nonempty {X : Type*} [Finite X] {D : ℕ} (hD : 2 ≤ D) :
    ∃ c : X → List (Fin D), IsPrefixFreeCode c := by
  let _ := Fintype.ofFinite X; let k := Nat.clog D (Fintype.card X)
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hKraft : ∑ _x : X, (1 / (D : ℝ)) ^ k ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div_pow, mul_one_div,
      div_le_one (pow_pos hD_pos k)]
    exact_mod_cast Nat.le_pow_clog (by omega : 1 < D) (Fintype.card X)
  exact let ⟨c, hc, _⟩ := kraftExist_prefixFree_fin_of_sum_le_one (by omega) (fun _ ↦ k) hKraft
    ⟨c, hc⟩

private lemma pmfEntropyBase_le_optimalPrefixExpectedLength [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    (p : PMF X) : pmfEntropyBase D p ≤ optimalPrefixExpectedLength p D := by
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := exists_prefixFree_fin_nonempty (X := X) hD
  refine le_csInf ⟨_, c₀, hc₀, rfl⟩ fun _ ⟨_, hc, hL⟩ ↦ ?_
  simpa [hL] using hc.pmfEntropyBase_le_expectedCodeLength (by simpa using hD) p

/-- Non-strict Shannon source coding existence for arbitrary `p : PMF X` (`2 ≤ D`). -/
theorem exists_isPrefixFreeCode_shannon_le_base [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X) :
    ∃ c : X → List (Fin D), IsPrefixFreeCode c ∧
      pmfEntropyBase D p ≤ expectedCodeLength p (fun x ↦ (c x).length) ∧
      expectedCodeLength p (fun x ↦ (c x).length) ≤ pmfEntropyBase D p + 1 := by
  classical
  have hD1 : 1 ≤ D := by omega
  let _ : Nonempty (Fin D) := Fin.pos_iff_nonempty.mp hD1
  by_cases hp : ∀ x : X, p x ≠ 0
  · obtain ⟨c, hpf, _, hlo, hhi⟩ :=
      exists_isPrefixFreeCode_shannon_bounds (A := Fin D) (by simpa using hD) hp
    exact ⟨c, hpf, by simpa using hlo, by simpa using hhi.le⟩
  · push Not at hp; obtain ⟨z₀, hz₀⟩ := hp
    have hD_pos : (0 : ℝ) < D := by exact_mod_cast hD1
    let q := p.restrictSupport; have hq_ne := PMF.restrictSupport_apply_ne_zero p
    have hK_q := sum_one_div_pow_shannonCodeLength_le_one hD hq_ne
    have hlt_q : expectedCodeLength q (shannonCodeLength D q) < pmfEntropyBase D p + 1 := by
      simpa [q, pmfEntropyBase_restrictSupport] using
        expectedCodeLength_shannonCodeLength_lt hD hq_ne
    have hsh_eq (y : p.support) : shannonCodeLength D q y = shannonCodeLength D p y.1 := by
      rw [shannonCodeLength_of_ne_zero D (hq_ne y), shannonCodeLength_of_ne_zero D y.2,
        PMF.restrictSupport_apply]
    have hsum_q : ∑ y : p.support, (1 / (D : ℝ)) ^ shannonCodeLength D p y.1 =
        ∑ y : p.support, (1 / (D : ℝ)) ^ shannonCodeLength D q y :=
      Finset.sum_congr rfl fun y _ ↦ by rw [hsh_eq y]
    have hexp_q : ∑ y : p.support, (p y.1).toReal * (shannonCodeLength D p y.1 : ℝ) =
        expectedCodeLength q (shannonCodeLength D q) :=
      expectedCodeLength_def q _ ▸ Finset.sum_congr rfl fun y _ ↦ by
        simp [hsh_eq y, q, PMF.restrictSupport_apply]
    have hexp_split (ℓ : X → ℕ) :
        expectedCodeLength p ℓ = ∑ y : p.support, (p y.1).toReal * (ℓ y.1 : ℝ) := by
      rw [expectedCodeLength_def, ← Fintype.sum_subtype_add_sum_subtype (· ∈ p.support)]
      have hz : ∑ z : {x : X // x ∉ p.support}, (p z.1).toReal * (ℓ z.1 : ℝ) = 0 :=
        Finset.sum_eq_zero fun z _ ↦ by
          have hp0 : p z.1 = 0 := by simpa [PMF.mem_support_iff] using z.2
          simp [hp0]
      rw [hz, add_zero]
    obtain ⟨ℓ, hK, hle⟩ : ∃ ℓ : X → ℕ,
        ∑ x : X, (1 / (D : ℝ)) ^ ℓ x ≤ 1 ∧ expectedCodeLength p ℓ ≤ pmfEntropyBase D p + 1 := by
      by_cases hsum1 : ∑ y : p.support, (1 / (D : ℝ)) ^ shannonCodeLength D q y = 1
      · have hpow_q (y : p.support) : (1 / (D : ℝ)) ^ shannonCodeLength D q y ≤ (q y).toReal := by
          have hqy := ENNReal.toReal_pos (hq_ne y) (q.apply_ne_top y)
          rw [shannonCodeLength_of_ne_zero D (hq_ne y)]
          have h1 := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD1 : (1 : ℝ) ≤ D)
            (show -(⌈-Real.log (q y).toReal / Real.log D⌉₊ : ℝ) ≤ Real.logb D (q y).toReal by
              rw [Real.logb, neg_le, ← neg_div]; exact Nat.le_ceil _)
          rwa [Real.rpow_logb hD_pos (by exact_mod_cast (by omega : D ≠ 1)) hqy,
            Real.rpow_neg hD_pos.le, Real.rpow_natCast, ← one_div, ← one_div_pow] at h1
        have hent_eq : expectedCodeLength q (shannonCodeLength D q) = pmfEntropyBase D p := by
          simpa [q, pmfEntropyBase_restrictSupport] using
            (expectedCodeLength_eq_pmfEntropyBase_iff hD q hK_q).mpr fun y ↦
              ((Finset.sum_eq_sum_iff_of_le (fun z _ ↦ hpow_q z)).mp
                (hsum1.trans q.sum_toReal_eq_one.symm) y (Finset.mem_univ y)).symm
        let mZ := Nat.clog D (Fintype.card {x : X // x ∉ p.support})
        let ℓ : X → ℕ := fun x ↦ if x ∈ p.support then shannonCodeLength D p x + 1 else mZ + 1
        refine ⟨ℓ, ?_, ?_⟩
        · rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ p.support)]
          have hS : ∑ y : p.support, (1 / (D : ℝ)) ^ ℓ y.1 = 1 / (D : ℝ) := by
            have hs : ∑ y : p.support, (1 / (D : ℝ)) ^ ℓ y.1 =
                (1 / (D : ℝ)) * ∑ y : p.support, (1 / (D : ℝ)) ^ shannonCodeLength D p y.1 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ ↦ by simp only [ℓ, y.2, ↓reduceIte, pow_succ']
            rw [hs, hsum_q, hsum1, mul_one]
          have hz : ∑ z : {x : X // x ∉ p.support}, (1 / (D : ℝ)) ^ ℓ z.1 =
              ∑ _z : {x : X // x ∉ p.support}, (1 / (D : ℝ)) ^ (mZ + 1) :=
            Finset.sum_congr rfl fun z _ ↦ by simp only [ℓ, z.2, ↓reduceIte]
          have hle1 : (Fintype.card {x : X // x ∉ p.support} : ℝ) * (1 / (D : ℝ)) ^ mZ ≤ 1 := by
            rw [one_div_pow, mul_one_div, div_le_one (pow_pos hD_pos mZ)]
            exact_mod_cast Nat.le_pow_clog (by omega : 1 < D) _
          have hD2 : 1 / (D : ℝ) + 1 / (D : ℝ) ≤ 1 := by
            rw [← two_mul, mul_one_div, div_le_one hD_pos]; exact_mod_cast hD
          rw [hS, hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pow_succ']
          nlinarith [one_div_nonneg.mpr hD_pos.le]
        · rw [hexp_split]
          have h1 : ∑ y : p.support, (p y.1).toReal * (ℓ y.1 : ℝ) =
              ∑ y : p.support, ((p y.1).toReal * (shannonCodeLength D p y.1 : ℝ) +
                (p y.1).toReal) :=
            Finset.sum_congr rfl fun y _ ↦ by
              simp only [ℓ, y.2, ↓reduceIte, Nat.cast_add, Nat.cast_one]; ring
          have hpS : ∑ y : p.support, (p y.1).toReal = 1 := by
            simpa [expectedCodeLength_def, Nat.cast_one, mul_one] using
              (hexp_split fun _ ↦ 1).symm.trans (by simp [expectedCodeLength_const])
          rw [h1, Finset.sum_add_distrib, hexp_q, hent_eq, hpS]
      · have hlt_sum : ∑ y : p.support, (1 / (D : ℝ)) ^ shannonCodeLength D p y.1 < 1 :=
          hsum_q.symm ▸ lt_of_le_of_ne hK_q hsum1
        have hZ_pos : (0 : ℝ) < Fintype.card {x : X // x ∉ p.support} :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨z₀, by simp [hz₀]⟩⟩)
        obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hlt_sum) hZ_pos)
          (by rw [div_lt_one hD_pos]; exact_mod_cast (by omega : 1 < D) : 1 / (D : ℝ) < 1)
        rw [lt_div_iff₀' hZ_pos] at hM
        let ℓ : X → ℕ := fun x ↦ if x ∈ p.support then shannonCodeLength D p x else M
        refine ⟨ℓ, ?_, ?_⟩
        · rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ p.support)]
          have h1 : ∑ y : p.support, (1 / (D : ℝ)) ^ ℓ y.1 =
              ∑ y : p.support, (1 / (D : ℝ)) ^ shannonCodeLength D p y.1 :=
            Finset.sum_congr rfl fun y _ ↦ by simp only [ℓ, y.2, ↓reduceIte]
          have hz : ∑ z : {x : X // x ∉ p.support}, (1 / (D : ℝ)) ^ ℓ z.1 =
              ∑ _z : {x : X // x ∉ p.support}, (1 / (D : ℝ)) ^ M :=
            Finset.sum_congr rfl fun z _ ↦ by simp only [ℓ, z.2, ↓reduceIte]
          rw [h1, hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith
        · rw [hexp_split]
          have h1 : ∑ y : p.support, (p y.1).toReal * (ℓ y.1 : ℝ) =
              ∑ y : p.support, (p y.1).toReal * (shannonCodeLength D p y.1 : ℝ) :=
            Finset.sum_congr rfl fun y _ ↦ by simp only [ℓ, y.2, ↓reduceIte]
          rw [h1, hexp_q]; exact hlt_q.le
    obtain ⟨c, hpf, hl⟩ := kraftExist_prefixFree_fin_of_sum_le_one hD1 ℓ hK
    exact ⟨c, hpf, by simpa using hpf.pmfEntropyBase_le_expectedCodeLength (by simpa using hD) p,
      (funext hl : (fun x ↦ (c x).length) = ℓ) ▸ hle⟩

/-- **Shannon's Noiseless Source Coding Theorem (sandwich for full-support `p`)**:
$H_D(p) \le L^*(p, D) \le L(p, \ell_{\mathrm{Sh},D}(p)) < H_D(p) + 1$. -/
theorem shannonSourceCoding_expectedLength_sandwich [Fintype X] {D : ℕ} (hD : 2 ≤ D)
    {p : PMF X} (hp : ∀ x : X, p x ≠ 0) :
    pmfEntropyBase D p ≤ optimalPrefixExpectedLength p D ∧
      optimalPrefixExpectedLength p D ≤ expectedCodeLength p (shannonCodeLength D p) ∧
      expectedCodeLength p (shannonCodeLength D p) < pmfEntropyBase D p + 1 := by
  obtain ⟨cSh, hpfSh, hlenSh⟩ := kraftExist_prefixFree_fin_of_sum_le_one (by omega : 1 ≤ D)
    (shannonCodeLength D p) (sum_one_div_pow_shannonCodeLength_le_one hD hp)
  exact ⟨pmfEntropyBase_le_optimalPrefixExpectedLength hD p,
    by simpa [funext hlenSh] using optimalPrefixExpectedLength_le_expectedCodeLength p hpfSh,
    expectedCodeLength_shannonCodeLength_lt hD hp⟩

/-- Non-strict Shannon source coding sandwich for arbitrary `p : PMF X` (`2 ≤ D`). -/
theorem shannonSourceCoding_expectedLength_le [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X) :
    pmfEntropyBase D p ≤ optimalPrefixExpectedLength p D ∧
      optimalPrefixExpectedLength p D ≤ pmfEntropyBase D p + 1 := by
  obtain ⟨c, hpf, _, hhi⟩ := exists_isPrefixFreeCode_shannon_le_base hD p
  exact ⟨pmfEntropyBase_le_optimalPrefixExpectedLength hD p,
    (by simpa using optimalPrefixExpectedLength_le_expectedCodeLength p hpf :
      optimalPrefixExpectedLength p D ≤ _).trans hhi⟩

/-- **$D$-adic equality characterization**:
$L(p, |c|) = H_{|A|}(p) \iff \forall x,\, p(x) = |A|^{-|c(x)|}$. -/
theorem expectedCodeLength_eq_pmfEntropyBase_iff_code [Fintype X] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (p : PMF X) {c : X → List A} (hc : IsUniquelyDecodableCode c) :
    expectedCodeLength p (fun x ↦ (c x).length) = pmfEntropyBase (Fintype.card A) p ↔
      ∀ x : X, (p x).toReal = (1 / (Fintype.card A : ℝ)) ^ (c x).length :=
  let _ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card A)
  expectedCodeLength_eq_pmfEntropyBase_iff hA p hc.sum_one_div_card_pow_length_le_one

private lemma toReal_toOuterMeasure_eq_sum {α : Type*} [Fintype α] (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal = ∑ x : α, s.indicator (fun a ↦ (p a).toReal) x := by
  classical
  rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum fun x _ ↦
    ne_of_lt ((Set.indicator_apply_le fun _ ↦ le_rfl).trans_lt (p.apply_lt_top x))]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

private lemma toReal_toOuterMeasure_compl {α : Type*} [Finite α] (p : PMF α) (s : Set α) :
    (p.toOuterMeasure sᶜ).toReal = 1 - (p.toOuterMeasure s).toReal := by
  let _ := Fintype.ofFinite α
  rw [toReal_toOuterMeasure_eq_sum, toReal_toOuterMeasure_eq_sum, eq_sub_iff_add_eq,
    ← Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun x _ ↦ by
    rw [← Pi.add_apply, Set.indicator_compl_add_self]).trans p.sum_toReal_eq_one

/-- **Cover--Thomas competitive optimality (ideal lengths)**:
$\Pr_p\{\ell(X) \le -\log_D p(X) - c\} \le D^{-c}$. -/
theorem shannonCompetitiveOptimality_ideal_le [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X)
    {ℓ : X → ℕ} (hKraft : ∑ x : X, (1 / (D : ℝ)) ^ ℓ x ≤ 1) (c : ℝ) :
    (p.toOuterMeasure {x : X | (ℓ x : ℝ) ≤ -Real.logb D (p x).toReal - c}).toReal ≤
      (D : ℝ) ^ (-c) := by
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hDne : (D : ℝ) ≠ 1 := by exact_mod_cast (by omega : D ≠ 1)
  rw [toReal_toOuterMeasure_eq_sum]
  let S : Set X := {x : X | (ℓ x : ℝ) ≤ -Real.logb D (p x).toReal - c}
  calc ∑ x : X, S.indicator (fun y ↦ (p y).toReal) x
    _ ≤ ∑ x : X, (D : ℝ) ^ (-c) * (1 / (D : ℝ)) ^ ℓ x := Finset.sum_le_sum fun x _ ↦ by
        by_cases hx : x ∈ S
        · rw [Set.indicator_of_mem hx]
          by_cases hpx : p x = 0
          · simp only [hpx, ENNReal.toReal_zero]; positivity
          · have hpx_pos := ENNReal.toReal_pos hpx (p.apply_ne_top x)
            have hrp := Real.rpow_le_rpow_of_exponent_le hD1
              (show Real.logb D (p x).toReal ≤ -c - (ℓ x : ℝ) by
                change (ℓ x : ℝ) ≤ -Real.logb D (p x).toReal - c at hx; linarith)
            rwa [Real.rpow_logb hD_pos hDne hpx_pos, Real.rpow_sub hD_pos, Real.rpow_natCast,
              div_eq_mul_inv, ← inv_pow, ← one_div] at hrp
        · rw [Set.indicator_of_notMem hx]; positivity
    _ = (D : ℝ) ^ (-c) * ∑ x : X, (1 / (D : ℝ)) ^ ℓ x := (Finset.mul_sum _ _ _).symm
    _ ≤ (D : ℝ) ^ (-c) := (mul_le_mul_of_nonneg_left hKraft (by positivity)).trans_eq (mul_one _)

/-- **Cover--Thomas competitive optimality (Shannon ceiling code)**:
$\Pr_p\{\ell(X) \le \ell_{\mathrm{Sh},D}(p, X) - c\} \le D^{1 - c}$. -/
theorem shannonCompetitiveOptimality_le [Fintype X] {D : ℕ} (hD : 2 ≤ D) (p : PMF X)
    {ℓ : X → ℕ} (hKraft : ∑ x : X, (1 / (D : ℝ)) ^ ℓ x ≤ 1) (c : ℝ) :
    (p.toOuterMeasure {x : X | (ℓ x : ℝ) ≤ (shannonCodeLength D p x : ℝ) - c}).toReal ≤
      (D : ℝ) ^ (1 - c) := by
  have hlogD_pos : 0 < Real.log D := Real.log_pos (by exact_mod_cast (by omega : 1 < D))
  let S₁ : Set X := {x : X | (ℓ x : ℝ) ≤ (shannonCodeLength D p x : ℝ) - c}
  let S₂ : Set X := {x : X | (ℓ x : ℝ) ≤ -Real.logb D (p x).toReal - (c - 1)}
  have hsum_le : (p.toOuterMeasure S₁).toReal ≤ (p.toOuterMeasure S₂).toReal := by
    rw [toReal_toOuterMeasure_eq_sum, toReal_toOuterMeasure_eq_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    by_cases hx : x ∈ S₁
    · rw [Set.indicator_of_mem hx]
      by_cases hpx : p x = 0
      · simp only [hpx, ENNReal.toReal_zero]; by_cases hx2 : x ∈ S₂ <;> simp [hx2]
      · have hpx_pos := ENNReal.toReal_pos hpx (p.apply_ne_top x)
        have hle1 : (p x).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)
        have hceil : (shannonCodeLength D p x : ℝ) < -Real.logb D (p x).toReal + 1 := by
          rw [shannonCodeLength_of_ne_zero D hpx, Real.logb, ← neg_div]
          exact Nat.ceil_lt_add_one (div_nonneg (neg_nonneg.mpr (Real.log_nonpos hpx_pos.le hle1))
            hlogD_pos.le)
        rw [Set.indicator_of_mem (show x ∈ S₂ by
          change (ℓ x : ℝ) ≤ (shannonCodeLength D p x : ℝ) - c at hx
          change (ℓ x : ℝ) ≤ -Real.logb D (p x).toReal - (c - 1); linarith)]
    · rw [Set.indicator_of_notMem hx]
      exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) x
  simpa [show -(c - 1) = 1 - c by ring] using
    hsum_le.trans (shannonCompetitiveOptimality_ideal_le hD p hKraft (c - 1))

/-- Competitive optimality applied directly to any injective uniquely decodable code `c'`. -/
theorem IsUniquelyDecodableCode.shannonCompetitiveOptimality_le [Finite X] [Fintype A]
    (hA : 2 ≤ Fintype.card A) (p : PMF X) {c' : X → List A} (hc' : IsUniquelyDecodableCode c')
    (m : ℝ) :
    (p.toOuterMeasure {x : X | ((c' x).length : ℝ) ≤
        (shannonCodeLength (Fintype.card A) p x : ℝ) - m}).toReal ≤
      (Fintype.card A : ℝ) ^ (1 - m) :=
  let _ := Fintype.ofFinite X; let _ : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  SourceCoding.shannonCompetitiveOptimality_le hA p hc'.sum_one_div_card_pow_length_le_one m

end ShannonSourceCoding

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Joint non-vacuity and sharpness witnesses for Kraft--McMillan realizability, dyadic
entropy-attaining codes, strict source-coding redundancy on non-dyadic binary sources, and
uniquely decodable non-prefix codes. -/
theorem exists_kraftShannon_witness :
    (∃ (ℓ : Fin 3 → ℕ),
      ((∃ c : Fin 3 → List Bool, IsPrefixFreeCode c ∧ ∀ x, (c x).length = ℓ x) ↔
        ∑ x : Fin 3, (1 / (Fintype.card Bool : ℝ)) ^ ℓ x ≤ 1) ∧
      ∃ c : Fin 3 → List Bool, IsPrefixFreeCode c ∧ ∀ x, (c x).length = ℓ x) ∧
    (∃ (p : PMF (Fin 3)) (c : Fin 3 → List Bool),
      IsPrefixFreeCode c ∧
      optimalPrefixExpectedLength p 2 = pmfEntropyBase 2 p ∧
      expectedCodeLength p (fun i ↦ (c i).length) = pmfEntropyBase 2 p ∧
      pmfEntropyBase 2 p = 3 / 2) ∧
    (∃ p : PMF Bool,
      pmfEntropyBase 2 p < optimalPrefixExpectedLength p 2 ∧
      optimalPrefixExpectedLength p 2 < pmfEntropyBase 2 p + 1) ∧
    (∃ c : Bool → List Bool, IsUniquelyDecodableCode c ∧ ¬ IsPrefixFreeCode c) := by
  refine ⟨?_, ?_, ?_, exists_bool_isUniquelyDecodableCode_not_isPrefixFreeCode⟩
  · refine ⟨![1, 2, 2], (kraftMcMillan_uniquelyDecodable_iff (![1, 2, 2] : Fin 3 → ℕ)).1.trans
      (kraftMcMillan_uniquelyDecodable_iff _).2, ?_⟩
    exact kraftExist_prefixFree_of_sum_le_one (![1, 2, 2]) (by
      simp only [Fin.sum_univ_three, Fintype.card_bool]; norm_num)
  · obtain ⟨p, c, hpf, hexp, hent⟩ := exists_fin_three_dyadic_pmf_attaining_entropy
    have hc_opt : optimalPrefixExpectedLength p 2 = pmfEntropyBase 2 p := by
      have hlo := (shannonSourceCoding_expectedLength_le (by omega : 2 ≤ 2) p).1
      have hhi : optimalPrefixExpectedLength p 2 ≤ expectedCodeLength p (fun i ↦ (c i).length) := by
        simpa [Fintype.card_bool] using optimalPrefixExpectedLength_le_expectedCodeLength p hpf
      linarith
    exact ⟨p, c, hpf, hc_opt, hexp, hent⟩
  · let w : Bool → ℝ≥0∞ := fun b ↦ if b then 1 / 3 else 2 / 3
    have hw_sum : ∑ b : Bool, w b = 1 := by
      rw [Fintype.sum_bool]; dsimp [w]
      rw [← ENNReal.add_div, show (1 : ℝ≥0∞) + 2 = 3 by norm_num,
        ENNReal.div_self (by norm_num) (by simp)]
    let p : PMF Bool := PMF.ofFintype w hw_sum
    have hptrue : (p true).toReal = 1 / 3 := by simp [p, w]
    have hpf1 : IsPrefixFreeCode (fun b : Bool ↦ [b]) :=
      isPrefixFreeCode_iff_forall_prefix.mpr fun b₁ b₂ ⟨t, ht⟩ ↦ by
        cases b₁ <;> cases b₂ <;> simp at ht ⊢
    have hne : ∀ c : Bool → List Bool, IsUniquelyDecodableCode c →
        pmfEntropyBase 2 p ≠ expectedCodeLength p (fun b ↦ (c b).length) := fun c hc heq ↦ by
      have hdyadic := (expectedCodeLength_eq_pmfEntropyBase_iff (by norm_num) p
        (by simpa [Fintype.card_bool] using hc.sum_one_div_card_pow_length_le_one)).mp heq.symm
      have heq_pow : (1 / 3 : ℝ) = (1 / 2 : ℝ) ^ (c true).length := hptrue ▸ hdyadic true
      have hmul : (2 : ℝ) ^ (c true).length = 3 := by
        have hpow_ne : (2 : ℝ) ^ (c true).length ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [one_div_pow] at heq_pow; field_simp [hpow_ne] at heq_pow; linarith
      have hnat : 2 ^ (c true).length = 3 := by exact_mod_cast hmul
      rcases Nat.eq_zero_or_pos (c true).length with hk0 | hkpos
      · rw [hk0] at hnat; omega
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        rw [hm, pow_succ'] at hnat; omega
    have hgap : ∀ c : Bool → List Bool, IsUniquelyDecodableCode c →
        pmfEntropyBase 2 p < expectedCodeLength p (fun b ↦ (c b).length) := fun c hc ↦
      lt_of_le_of_ne
        (by simpa [Fintype.card_bool] using hc.pmfEntropyBase_le_expectedCodeLength (by simp) p)
        (hne c hc)
    have hlen1 : expectedCodeLength p (fun _ : Bool ↦ 1) = 1 := by
      simp [expectedCodeLength_const]
    have hpf1_fin : IsPrefixFreeCode (fun b : Bool ↦ [if b then (1 : Fin 2) else 0]) :=
      isPrefixFreeCode_iff_forall_prefix.mpr fun b₁ b₂ ⟨t, ht⟩ ↦ by
        cases b₁ <;> cases b₂ <;> simp at ht ⊢
    have hmin : (1 : ℝ) ≤ optimalPrefixExpectedLength p 2 := by
      refine le_csInf ⟨1, fun b : Bool ↦ [if b then (1 : Fin 2) else 0], hpf1_fin, by
        simp [hlen1]⟩ ?_
      rintro _ ⟨c, hc, rfl⟩
      have hpos : ∀ b : Bool, 1 ≤ (c b).length := fun b ↦ List.length_pos_of_ne_nil (hc.ne_nil b)
      calc (1 : ℝ) = expectedCodeLength p (fun _ ↦ 1) := hlen1.symm
        _ ≤ expectedCodeLength p (fun b ↦ (c b).length) := by
          rw [expectedCodeLength_def, expectedCodeLength_def]
          exact Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast hpos b) ENNReal.toReal_nonneg
    have hlo1 : pmfEntropyBase 2 p < 1 := by
      simpa [hlen1] using hgap (fun b ↦ [b]) hpf1.isUniquelyDecodableCode
    have hopt_le1 : optimalPrefixExpectedLength p 2 ≤ 1 := by
      have h := optimalPrefixExpectedLength_le_expectedCodeLength p hpf1
      simpa [Fintype.card_bool, hlen1] using h
    have hHpos : 0 < pmfEntropyBase 2 p := by
      have hpfalse : (p false).toReal = 2 / 3 := by simp [p, w]
      have hterm1 : 0 < Real.negMulLog (p true).toReal := by
        rw [hptrue, Real.negMulLog_def]; dsimp
        rw [neg_mul]
        exact neg_pos.mpr (mul_neg_of_pos_of_neg (by norm_num)
          (Real.log_neg (by norm_num) (by norm_num)))
      have hterm0 : 0 ≤ Real.negMulLog (p false).toReal := by
        rw [hpfalse]; exact Real.negMulLog_nonneg (by norm_num) (by norm_num)
      rw [pmfEntropyBase_def, Fintype.sum_bool]
      exact div_pos (by linarith) (Real.log_pos (by norm_num))
    exact ⟨p, lt_of_lt_of_le hlo1 hmin, lt_of_le_of_lt hopt_le1 (by linarith)⟩

end Witnesses

end InformationTheory.SourceCoding

end
