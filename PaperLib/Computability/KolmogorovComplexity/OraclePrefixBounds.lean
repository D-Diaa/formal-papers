/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Computability.TuringDegree
public import PaperLib.Computability.KolmogorovComplexity.OraclePrefix

/-!
# Relativized Prefix-Free Kolmogorov Complexity, Kraft's Inequality, and Monotonicity Bounds

This module defines conditional, unconditional, and pair relativized prefix-free Kolmogorov
complexities `Computability.oraclePrefixComplexityCond` ($K^A(x \mid y)$),
`Computability.oraclePrefixComplexity` ($K^A(x)$), and `Computability.oraclePrefixComplexityPair`
($K^A(\langle x, y \rangle_{\mathrm{sd}})$) relative to the uniform universal oracle prefix-free
machine `Computability.univOraclePrefixMachine`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Uniform machine invariance for single-oracle codes and arbitrary oracle prefix-free machines.
- Kraft's inequality in `ℝ≥0∞` and sublevel cardinality bounds (both non-strict `≤ 2^r` and strict
  `< 2^r`).
- Uniform additive upper bounds: conditioning monotonicity, unary and binary computable
  post-composition bounds, self-delimiting length and `Nat.bits` logarithmic bounds, and
  conditional/unconditional pair subadditivity.
- Oracle monotonicity under Turing reducibility `TuringReducible` and uniform Turing-join
  monotonicity (`Set.turingJoin`).
- Canonical function-oracle encoding `Computability.encodeFunOracle` with uniform logarithmic and
  fixed-width indexed lookup complexity bounds.

## Main definitions

- `Computability.oraclePrefixComplexityCond`: conditional relativized prefix-free Kolmogorov
  complexity $K^A(x \mid y)$.
- `Computability.oraclePrefixComplexity`: unconditional relativized prefix-free Kolmogorov
  complexity $K^A(x) := K^A(x \mid \varepsilon)$.
- `Computability.oraclePrefixComplexityPair`: relativized pair complexity
  $K^A(\langle x, y \rangle_{\mathrm{sd}})$.
- `Computability.encodeFunOracle`: canonical set-oracle encoding of a function `ℕ → List Bool`.

## Main results

- `Computability.oraclePrefixComplexityCond_le_of_evalOraclePrefixCode`,
  `Computability.oraclePrefixComplexityCond_le_of_isOraclePrefixFreeMachine`: machine invariance.
- `Computability.tsum_ennreal_two_inv_pow_oraclePrefixComplexityCond_le_one`,
  `Computability.tsum_ennreal_two_inv_pow_oraclePrefixComplexity_le_one`,
  `Computability.natCard_oraclePrefixComplexityCond_le`,
  `Computability.natCard_oraclePrefixComplexity_le`,
  `Computability.natCard_oraclePrefixComplexityCond_lt`: Kraft's inequality and sublevel counting.
- `Computability.oraclePrefixComplexityCond_le_oraclePrefixComplexity_add`,
  `Computability.oraclePrefixComplexityCond_map_le`,
  `Computability.oraclePrefixComplexityCond_map₂_le`,
  `Computability.oraclePrefixComplexityCond_selfDelim_le`,
  `Computability.oraclePrefixComplexity_nat_bits_le`,
  `Computability.oraclePrefixComplexityPair_le_add`,
  `Computability.oraclePrefixComplexityPair_le_add_uncond`: uniform complexity upper bounds.
- `Computability.oraclePrefixComplexityCond_mono_turingReducible`,
  `Computability.oraclePrefixComplexityCond_turingJoin_left_uniform`,
  `Computability.oraclePrefixComplexityCond_turingJoin_left`,
  `Computability.oraclePrefixComplexityCond_turingJoin_right_uniform`,
  `Computability.oraclePrefixComplexityCond_turingJoin_right`: oracle monotonicity and join bounds.
- `Computability.oraclePrefixComplexity_encodeFunOracle_le`,
  `Computability.oraclePrefixComplexity_encodeFunOracle_pair_le`: uniform function-oracle lookup
  bounds.

## References

- M. Li and P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
  4th ed., Springer, Cham, 2019, ISBN 978-3-030-11297-4.
- R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity*, Theory and
  Applications of Computability, Springer, New York, 2010, ISBN 978-0-387-95567-4.
- A. Nies, *Computability and Randomness*, Oxford Logic Guides **51**, Oxford University Press,
  Oxford, 2009, doi:10.1093/acprof:oso/9780199230761.001.0001, ISBN 978-0-19-923076-1.
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer-Verlag, Berlin, 1987,
  doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7.

## Tags

Kolmogorov complexity, prefix-free complexity, relativized complexity, Kraft inequality,
Turing reducibility, Turing join
-/

public section

namespace Computability

open Encodable InformationTheory
open scoped ENNReal

private lemma mem_part_map_seq_iff {α β γ : Type _} {f : α → β → γ} {pa : Part α} {pb : Part β}
    {c : γ} :
    c ∈ (f <$> pa <*> pb) ↔ ∃ a ∈ pa, ∃ b ∈ pb, f a b = c := by
  change c ∈ (pa.map f).bind (fun g ↦ pb.map g) ↔ _
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, b, hb, rfl⟩

private lemma eval_oracle_eq_indicator (A : Set ℕ) (z : ℕ) :
    TauCeti.Oracle.Single.Code.eval A.oracle .oracle z = Part.some (A.indicator 1 z) := by
  rw [TauCeti.Oracle.Single.Code.eval_oracle, Set.oracle_apply]

private lemma eval_comp_some (O : ℕ →. ℕ) (cf cg : TauCeti.Oracle.Single.Code) (n m : ℕ)
    (hg : TauCeti.Oracle.Single.Code.eval O cg n = Part.some m) :
    TauCeti.Oracle.Single.Code.eval O (cf.comp cg) n =
      TauCeti.Oracle.Single.Code.eval O cf m := by
  rw [TauCeti.Oracle.Single.Code.eval_comp, hg]
  exact Part.bind_some m (TauCeti.Oracle.Single.Code.eval O cf)

private lemma mem_eval_comp_iff (O : ℕ →. ℕ) (cf cg : TauCeti.Oracle.Single.Code) (n v : ℕ) :
    v ∈ TauCeti.Oracle.Single.Code.eval O (cf.comp cg) n ↔
      ∃ m ∈ TauCeti.Oracle.Single.Code.eval O cg n,
        v ∈ TauCeti.Oracle.Single.Code.eval O cf m := by
  rw [TauCeti.Oracle.Single.Code.eval_comp]
  exact Part.mem_bind_iff

private lemma mem_eval_pair_iff (O : ℕ →. ℕ) (cf cg : TauCeti.Oracle.Single.Code) (n v : ℕ) :
    v ∈ TauCeti.Oracle.Single.Code.eval O (cf.pair cg) n ↔
      ∃ a ∈ TauCeti.Oracle.Single.Code.eval O cf n,
        ∃ b ∈ TauCeti.Oracle.Single.Code.eval O cg n, Nat.pair a b = v := by
  rw [TauCeti.Oracle.Single.Code.eval_pair]
  exact mem_part_map_seq_iff

private lemma mem_rfindOpt_iff_min {α : Type*} {f : ℕ → Option α} {a : α} :
    a ∈ Nat.rfindOpt f ↔ ∃ s, f s = some a ∧ ∀ t < s, f t = none := by
  rw [Nat.rfindOpt, Part.mem_bind_iff]
  constructor
  · rintro ⟨s, hsr, hs⟩
    refine ⟨s, Part.mem_coe.mp hs, fun t ht ↦ ?_⟩
    have hmt := Nat.rfind_min hsr ht
    cases hft : f t with
    | none => rfl
    | some x => simp [hft] at hmt
  · rintro ⟨s, hs, hmin⟩
    refine ⟨s, Nat.mem_rfind.mpr ⟨?_, fun {t} ht ↦ ?_⟩, Part.mem_coe.mpr hs⟩
    · simp [hs]
    · simp [hmin t ht]

section RelativizedComplexityAndKraft

/-- Conditional relativized prefix-free Kolmogorov complexity $K^A(x \mid y)$: the minimal length
of a halting program on `univOraclePrefixMachine A` producing `x` given auxiliary input `y`. -/
noncomputable def oraclePrefixComplexityCond (A : Set ℕ) (x y : List Bool) : ℕ :=
  @Nat.find (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ univOraclePrefixMachine A p y)
    (Classical.decPred _) (exists_len_univOraclePrefixMachine_eq A x y)

/-- Definitional equality unfolding `Computability.oraclePrefixComplexityCond`. -/
lemma oraclePrefixComplexityCond_def (A : Set ℕ) (x y : List Bool) :
    oraclePrefixComplexityCond A x y =
      @Nat.find (fun n ↦ ∃ p : List Bool, p.length = n ∧ x ∈ univOraclePrefixMachine A p y)
        (Classical.decPred _) (exists_len_univOraclePrefixMachine_eq A x y) := by
  rfl

/-- Unconditional relativized prefix-free Kolmogorov complexity
$K^A(x) := K^A(x \mid \varepsilon)$. -/
noncomputable def oraclePrefixComplexity (A : Set ℕ) (x : List Bool) : ℕ :=
  oraclePrefixComplexityCond A x []

/-- Definitional equality unfolding `Computability.oraclePrefixComplexity`. -/
lemma oraclePrefixComplexity_def (A : Set ℕ) (x : List Bool) :
    oraclePrefixComplexity A x = oraclePrefixComplexityCond A x [] := by
  rfl

/-- Conditioning on the empty word coincides with unconditional relativized prefix-free
Kolmogorov complexity. -/
@[simp]
lemma oraclePrefixComplexityCond_nil (A : Set ℕ) (x : List Bool) :
    oraclePrefixComplexityCond A x [] = oraclePrefixComplexity A x := by
  rfl

/-- Relativized prefix-free Kolmogorov complexity of a self-delimiting pair
$K^A(\langle x, y \rangle_{\mathrm{sd}})$. -/
noncomputable def oraclePrefixComplexityPair (A : Set ℕ) (x y : List Bool) : ℕ :=
  oraclePrefixComplexity A (pairStrings x y)

/-- Definitional equality unfolding `Computability.oraclePrefixComplexityPair`. -/
lemma oraclePrefixComplexityPair_def (A : Set ℕ) (x y : List Bool) :
    oraclePrefixComplexityPair A x y = oraclePrefixComplexity A (pairStrings x y) := by
  rfl

/-- Any program `p` producing `x` on `univOraclePrefixMachine A · y` upper-bounds
`oraclePrefixComplexityCond A x y`. -/
theorem oraclePrefixComplexityCond_le {A : Set ℕ} {p x y : List Bool}
    (h : x ∈ univOraclePrefixMachine A p y) :
    oraclePrefixComplexityCond A x y ≤ p.length := by
  rw [oraclePrefixComplexityCond_def]
  exact @Nat.find_min' _ (Classical.decPred _)
    (exists_len_univOraclePrefixMachine_eq A x y) _ ⟨p, rfl, h⟩

/-- Any program `p` producing `x` on `univOraclePrefixMachine A · []` upper-bounds
`oraclePrefixComplexity A x`. -/
theorem oraclePrefixComplexity_le {A : Set ℕ} {p x : List Bool}
    (h : x ∈ univOraclePrefixMachine A p []) :
    oraclePrefixComplexity A x ≤ p.length :=
  oraclePrefixComplexityCond_le h

/-- Attainment of `oraclePrefixComplexityCond A x y` by a minimal-length halting program. -/
theorem exists_mem_univOraclePrefixMachine_length_eq (A : Set ℕ) (x y : List Bool) :
    ∃ p : List Bool, p.length = oraclePrefixComplexityCond A x y ∧
      x ∈ univOraclePrefixMachine A p y := by
  rw [oraclePrefixComplexityCond_def]
  exact @Nat.find_spec _ (Classical.decPred _) (exists_len_univOraclePrefixMachine_eq A x y)

/-- Explicit uniform invariance bound for any conflict-trimmed single-oracle code `c`. -/
theorem oraclePrefixComplexityCond_le_of_evalOraclePrefixCode {A : Set ℕ}
    {c : TauCeti.Oracle.Single.Code} {p x y : List Bool}
    (h : x ∈ evalOraclePrefixCode A c p y) :
    oraclePrefixComplexityCond A x y ≤
      p.length + (TauCeti.Oracle.Single.Code.encodeCode c + 1) := by
  have hu : x ∈ univOraclePrefixMachine A
      (encodeWithIndex (TauCeti.Oracle.Single.Code.encodeCode c) p) y := by
    rwa [univOraclePrefixMachine_encodeWithIndex]
  have hle := oraclePrefixComplexityCond_le hu
  rw [length_encodeWithIndex] at hle
  omega

/-- Machine invariance for any `A`-oracle prefix-free machine `M`. -/
theorem oraclePrefixComplexityCond_le_of_isOraclePrefixFreeMachine {A : Set ℕ}
    {M : List Bool → List Bool →. List Bool} (hM : IsOraclePrefixFreeMachine A M) :
    ∃ c : ℕ, ∀ p y x : List Bool, x ∈ M p y →
      oraclePrefixComplexityCond A x y ≤ p.length + c := by
  obtain ⟨π, hπ⟩ := universal_univOraclePrefixMachine_of_isOraclePrefixFreeMachine hM
  refine ⟨π.length, fun p y x hx ↦ ?_⟩
  have hu : x ∈ univOraclePrefixMachine A (π ++ p) y := by rwa [hπ p y]
  have hle := oraclePrefixComplexityCond_le hu
  rw [List.length_append] at hle
  omega

private lemma oraclePrefixComplexityCond_le_of_evalOraclePlainCode_eq
    {A : Set ℕ} {c : TauCeti.Oracle.Single.Code} {M : List Bool → List Bool →. List Bool}
    {p z y : List Bool}
    (hEq : ∀ q, evalOraclePlainCode A c q y = M q y)
    (hpfM : IsPrefixFree {q : List Bool | (M q y).Dom})
    (hp : z ∈ M p y) :
    oraclePrefixComplexityCond A z y ≤
      p.length + (TauCeti.Oracle.Single.Code.encodeCode c + 1) := by
  have hpf : IsPrefixFree {q : List Bool | (evalOraclePlainCode A c q y).Dom} := by
    have hset : {q : List Bool | (evalOraclePlainCode A c q y).Dom} =
        {q : List Bool | (M q y).Dom} := by
      ext q; simp [hEq q]
    rwa [hset]
  have hmem : z ∈ evalOraclePrefixCode A c p y := by
    rwa [evalOraclePrefixCode_eq_evalOraclePlainCode hpf, hEq p]
  exact oraclePrefixComplexityCond_le_of_evalOraclePrefixCode hmem

private noncomputable def minOracleProg (A : Set ℕ) (x y : List Bool) : List Bool :=
  Classical.choose (exists_mem_univOraclePrefixMachine_length_eq A x y)

private lemma length_minOracleProg (A : Set ℕ) (x y : List Bool) :
    (minOracleProg A x y).length = oraclePrefixComplexityCond A x y :=
  (Classical.choose_spec (exists_mem_univOraclePrefixMachine_length_eq A x y)).1

private lemma mem_univOraclePrefixMachine_minOracleProg (A : Set ℕ) (x y : List Bool) :
    x ∈ univOraclePrefixMachine A (minOracleProg A x y) y :=
  (Classical.choose_spec (exists_mem_univOraclePrefixMachine_length_eq A x y)).2

private lemma minOracleProg_injective (A : Set ℕ) (y : List Bool) :
    Function.Injective (fun x ↦ minOracleProg A x y) := by
  intro x₁ x₂ h
  dsimp only at h
  have h₁ := mem_univOraclePrefixMachine_minOracleProg A x₁ y
  have h₂ := mem_univOraclePrefixMachine_minOracleProg A x₂ y
  rw [h] at h₁
  exact Part.mem_unique h₁ h₂

/-- Kraft's inequality in `ℝ≥0∞` for conditional relativized prefix-free Kolmogorov complexity:
$\sum_x 2^{-K^A(x \mid y)} \le 1$. -/
theorem tsum_ennreal_two_inv_pow_oraclePrefixComplexityCond_le_one (A : Set ℕ) (y : List Bool) :
    ∑' x : List Bool, (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityCond A x y ≤ 1 := by
  let g : List Bool → {p : List Bool | (univOraclePrefixMachine A p y).Dom} :=
    fun x ↦ ⟨minOracleProg A x y, (mem_univOraclePrefixMachine_minOracleProg A x y).fst⟩
  have hg : Function.Injective g :=
    fun _ _ h ↦ minOracleProg_injective A y (Subtype.ext_iff.mp h)
  have hle : (∑' x : List Bool, (2 : ℝ≥0∞)⁻¹ ^ (g x).1.length) ≤
      ∑' p : {p : List Bool | (univOraclePrefixMachine A p y).Dom}, (2 : ℝ≥0∞)⁻¹ ^ p.1.length :=
    tsum_comp_le_tsum_of_injective hg (fun p ↦ (2 : ℝ≥0∞)⁻¹ ^ p.1.length)
  have heq : (fun x : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexityCond A x y) =
      fun x : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ (g x).1.length := by
    funext x; simp [g, length_minOracleProg]
  rw [heq]
  exact hle.trans
    (isPrefixFree_dom_univOraclePrefixMachine A y).tsum_ennreal_two_inv_pow_length_le_one

/-- Kraft's inequality in `ℝ≥0∞` for unconditional relativized prefix-free Kolmogorov complexity:
$\sum_x 2^{-K^A(x)} \le 1$. -/
theorem tsum_ennreal_two_inv_pow_oraclePrefixComplexity_le_one (A : Set ℕ) :
    ∑' x : List Bool, (2 : ℝ≥0∞)⁻¹ ^ oraclePrefixComplexity A x ≤ 1 :=
  tsum_ennreal_two_inv_pow_oraclePrefixComplexityCond_le_one A []

/-- Sublevel cardinality bound: at most `2 ^ r` binary words satisfy
`oraclePrefixComplexityCond A x y ≤ r`. -/
theorem natCard_oraclePrefixComplexityCond_le (A : Set ℕ) (y : List Bool) (r : ℕ) :
    Nat.card {x : List Bool | oraclePrefixComplexityCond A x y ≤ r} ≤ 2 ^ r := by
  let f : {x : List Bool | oraclePrefixComplexityCond A x y ≤ r} →
      {σ : List Bool | σ ∈ {p : List Bool | (univOraclePrefixMachine A p y).Dom} ∧
        σ.length ≤ r} :=
    fun x ↦ ⟨minOracleProg A x.1 y, (mem_univOraclePrefixMachine_minOracleProg A x.1 y).fst,
      by rw [length_minOracleProg]; exact x.2⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (minOracleProg_injective A y (Subtype.ext_iff.mp h))
  have : Finite {σ : List Bool |
      σ ∈ {p : List Bool | (univOraclePrefixMachine A p y).Dom} ∧ σ.length ≤ r} :=
    (finite_mem_and_length_le _ r).to_subtype
  exact (Nat.card_le_card_of_injective f hf).trans
    ((isPrefixFree_dom_univOraclePrefixMachine A y).natCard_length_le r)

/-- Unconditional sublevel cardinality bound: at most `2 ^ r` binary words satisfy
`oraclePrefixComplexity A x ≤ r`. -/
theorem natCard_oraclePrefixComplexity_le (A : Set ℕ) (r : ℕ) :
    Nat.card {x : List Bool | oraclePrefixComplexity A x ≤ r} ≤ 2 ^ r :=
  natCard_oraclePrefixComplexityCond_le A [] r

/-- Strict sublevel cardinality bound: strictly fewer than `2 ^ r` binary words satisfy
`oraclePrefixComplexityCond A x y < r` for every `r : ℕ`. -/
theorem natCard_oraclePrefixComplexityCond_lt (A : Set ℕ) (y : List Bool) (r : ℕ) :
    Nat.card {x : List Bool | oraclePrefixComplexityCond A x y < r} < 2 ^ r := by
  cases r with
  | zero => simp
  | succ r =>
    have hsub : {x : List Bool | oraclePrefixComplexityCond A x y < r + 1} =
        {x : List Bool | oraclePrefixComplexityCond A x y ≤ r} := by
      ext x; simp
    rw [hsub]
    have hle := natCard_oraclePrefixComplexityCond_le A y r
    have hpow : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self r)
    exact lt_of_le_of_lt hle hpow

end RelativizedComplexityAndKraft

section CoreUniformBounds

/-- Conditioning does not increase relativized prefix-free Kolmogorov complexity up to a uniform
additive constant independent of the oracle `A`: $K^A(x \mid y) \le K^A(x) + c$. -/
theorem oraclePrefixComplexityCond_le_oraclePrefixComplexity_add :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityCond A x y ≤ oraclePrefixComplexity A x + c := by
  have hst : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      univListPrefixStage q.1 q.2.1.1 [] q.2.2) :=
    primrec_univListPrefixStage.comp <|
      Primrec.fst.pair <|
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.const [])).pair
          (Primrec.snd.comp Primrec.snd)
  obtain ⟨cDrop, hcDrop⟩ := exists_code_machine_of_primrec_stage
    (stage := fun L p _ s ↦ univListPrefixStage L p [] s) hst
    (bound := fun _ s ↦ s) Primrec.snd.to₂ .oracle
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cDrop + 1, fun A x y ↦ ?_⟩
  have hEq : ∀ q : List Bool,
      evalOraclePlainCode A cDrop q y = univOraclePrefixMachine A q [] := fun q ↦ by
    rw [evalOraclePlainCode_def, hcDrop A (A.indicator 1) (eval_oracle_eq_indicator A) q y,
      univOraclePrefixMachine_eq_rfindOpt]
    congr 1; funext s
    exact univListPrefixStage_range_map_of_le A q [] le_rfl
  obtain ⟨p, hlen, hp⟩ := exists_mem_univOraclePrefixMachine_length_eq A x []
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePlainCode_eq
    (M := fun q _ ↦ univOraclePrefixMachine A q []) hEq
    (isPrefixFree_dom_univOraclePrefixMachine A []) hp
  rwa [hlen, oraclePrefixComplexityCond_nil] at hle

/-- Computable binary post-composition bound using the auxiliary input `y`, uniform in the oracle
`A`: for any computable `f : List Bool → List Bool → List Bool`,
$K^A(f(x, y) \mid y) \le K^A(x \mid y) + c$. -/
theorem oraclePrefixComplexityCond_map₂_le {f : List Bool → List Bool → List Bool}
    (hf : Computable₂ f) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityCond A (f x y) y ≤ oraclePrefixComplexityCond A x y + c := by
  obtain ⟨cU, hcU⟩ := exists_code_univOraclePrefixMachine
  have hSndP : Primrec (fun n : ℕ ↦
      encode ((decode (α := List Bool × List Bool) n).getD ([], [])).2) :=
    Primrec.encode.comp <|
      Primrec.snd.comp (Primrec.option_getD_default.comp Primrec.decode)
  obtain ⟨cSnd, hcSnd⟩ := exists_code_of_computable_nat hSndP.to_comp
  have hfn : Computable (fun n : ℕ ↦
      encode (f ((decode (α := List Bool) n.unpair.1).getD [])
        ((decode (α := List Bool) n.unpair.2).getD []))) :=
    Computable.encode.comp <| hf.comp
      ((Primrec.option_getD_default.comp
        (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))).to_comp)
      ((Primrec.option_getD_default.comp
        (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair))).to_comp)
  obtain ⟨cf, hcf⟩ := exists_code_of_computable_nat hfn
  let cComp : TauCeti.Oracle.Single.Code := .comp cf (.pair cU cSnd)
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cComp + 1, fun A x y ↦ ?_⟩
  have hEq : ∀ q : List Bool,
      evalOraclePlainCode A cComp q y =
        (univOraclePrefixMachine A q y).map (fun w ↦ f w y) := fun q ↦ by
    rw [hcU A q y]
    ext z
    simp only [cComp, evalOraclePlainCode_def, Part.mem_map_iff, mem_eval_comp_iff,
      mem_eval_pair_iff, hcSnd, encodek, Option.getD_some, Part.mem_some_iff]
    constructor
    · rintro ⟨m, ⟨k, ⟨n, hn, _, rfl, rfl⟩, hm⟩, rfl⟩
      rw [hcf, Nat.unpair_pair, encodek, Option.getD_some, Part.mem_some_iff] at hm
      subst hm
      exact ⟨(decode (α := List Bool) n).getD [], ⟨n, hn, rfl⟩, by simp⟩
    · rintro ⟨w, ⟨n, hn, rfl⟩, rfl⟩
      refine ⟨encode (f ((decode (α := List Bool) n).getD []) y),
        ⟨Nat.pair n (encode y), ⟨n, hn, encode y, rfl, rfl⟩, ?_⟩, by simp⟩
      rw [hcf, Nat.unpair_pair, encodek, Option.getD_some]; exact Part.mem_some _
  have hpfM : IsPrefixFree {q : List Bool | ((univOraclePrefixMachine A q y).map (f · y)).Dom} := by
    have hset : {q : List Bool | ((univOraclePrefixMachine A q y).map (f · y)).Dom} =
        {q : List Bool | (univOraclePrefixMachine A q y).Dom} := by
      ext q; simp
    rw [hset]
    exact isPrefixFree_dom_univOraclePrefixMachine A y
  obtain ⟨p, hlen, hp⟩ := exists_mem_univOraclePrefixMachine_length_eq A x y
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePlainCode_eq
    (M := fun q y' ↦ (univOraclePrefixMachine A q y').map (fun w ↦ f w y'))
    hEq hpfM (Part.mem_map (fun w ↦ f w y) hp)
  rwa [hlen] at hle

/-- Computable unary post-composition bound, uniform in the oracle `A`: for any computable
`f : List Bool → List Bool`, $K^A(f(x) \mid y) \le K^A(x \mid y) + c$. -/
theorem oraclePrefixComplexityCond_map_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityCond A (f x) y ≤ oraclePrefixComplexityCond A x y + c :=
  oraclePrefixComplexityCond_map₂_le (f := fun x _ ↦ f x) (hf.comp Computable.fst).to₂

/-- Self-delimiting upper bound uniform in the oracle `A`:
$K^A(x \mid y) \le 2\,|x| + c$. -/
theorem oraclePrefixComplexityCond_selfDelim_le :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityCond A x y ≤ 2 * x.length + c := by
  obtain ⟨cSD, hcSD⟩ := exists_code_selfDelimMachine
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cSD + 2, fun A x y ↦ ?_⟩
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePlainCode_eq
    (fun q ↦ hcSD A q y) (isPrefixFreeMachine_selfDelimMachine.isPrefixFree_dom y)
    (by simp : x ∈ selfDelimMachine (selfDelim x) y)
  rw [length_selfDelim] at hle
  omega

/-- Logarithmic upper bound on `Nat.bits n` uniform in the oracle `A`:
$K^A(\mathrm{bits}(n) \mid y) \le 2 \lfloor \log_2 n \rfloor + c$. -/
theorem oraclePrefixComplexity_nat_bits_le :
    ∃ c : ℕ, ∀ (A : Set ℕ) (n : ℕ) (y : List Bool),
      oraclePrefixComplexityCond A n.bits y ≤ 2 * Nat.log2 n + c := by
  obtain ⟨c, hc⟩ := oraclePrefixComplexityCond_selfDelim_le
  refine ⟨c + 2, fun A n y ↦ ?_⟩
  have h₁ := hc A n.bits y
  have h₂ := length_bits_le_log2_add_one n
  omega

private def pairListStage (L : List ℕ) (w _ : List Bool) (s : ℕ) : Option (List Bool) :=
  let k := s.unpair.1
  let s₁ := s.unpair.2.unpair.1
  let s₂ := s.unpair.2.unpair.2
  if k ≤ w.length then
    (univListPrefixStage L (w.take k) [] s₁).bind fun x ↦
      (univListPrefixStage L (w.drop k) x s₂).map fun y ↦
        pairStrings x y
  else
    none

private lemma primrec_pairListStage :
    Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      pairListStage q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  have hk : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ q.2.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))
  have hs₁ : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ q.2.2.unpair.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))))
  have hs₂ : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ q.2.2.unpair.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))))
  have hw : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ q.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have htake : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      q.2.1.1.take q.2.2.unpair.1) :=
    Primrec.list_take.comp hk hw
  have hdrop : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      q.2.1.1.drop q.2.2.unpair.1) :=
    Primrec.list_drop.comp hk hw
  have ho₁ : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      univListPrefixStage q.1 (q.2.1.1.take q.2.2.unpair.1) [] q.2.2.unpair.2.unpair.1) :=
    primrec_univListPrefixStage.comp <|
      Primrec.fst.pair ((htake.pair (Primrec.const [])).pair hs₁)
  have hbody : Primrec₂ (fun (q : List ℕ × (List Bool × List Bool) × ℕ) (x : List Bool) ↦
      (univListPrefixStage q.1 (q.2.1.1.drop q.2.2.unpair.1) x q.2.2.unpair.2.unpair.2).map
        (fun y ↦ pairStrings x y)) :=
    Primrec.option_map
      (primrec_univListPrefixStage.comp <|
        (Primrec.fst.comp Primrec.fst).pair
          (((hdrop.comp Primrec.fst).pair Primrec.snd).pair (hs₂.comp Primrec.fst)))
      (primrec_pairStrings.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂
  exact Primrec.ite
    (Primrec.nat_le.comp hk (Primrec.list_length.comp hw))
    (Primrec.option_bind ho₁ hbody)
    (Primrec.const none)

private lemma eq_left_of_append_prefix_univ {A : Set ℕ} {q₁ q₂ q₁' q₂' : List Bool}
    (hq₁ : (univOraclePrefixMachine A q₁ []).Dom)
    (hq₁' : (univOraclePrefixMachine A q₁' []).Dom)
    (hpref : q₁ ++ q₂ <+: q₁' ++ q₂') : q₁ = q₁' := by
  have hpf := isPrefixFree_dom_univOraclePrefixMachine A []
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append q₁ q₂ |>.trans hpref)
      (List.prefix_append q₁' q₂') with h1 | h2
  · exact hpf q₁ hq₁ q₁' hq₁' h1
  · exact (hpf q₁' hq₁' q₁ hq₁ h2).symm

/-- Chain-rule upper bound for self-delimiting pairs, uniform in the oracle `A`:
$K^A(\langle x, y \rangle_{\mathrm{sd}}) \le K^A(x) + K^A(y \mid x) + c$. -/
theorem oraclePrefixComplexityPair_le_add :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityPair A x y ≤
        oraclePrefixComplexity A x + oraclePrefixComplexityCond A y x + c := by
  obtain ⟨cPair, hcPair⟩ := exists_code_machine_of_primrec_stage
    (stage := pairListStage) primrec_pairListStage
    (bound := fun _ s ↦ s) Primrec.snd.to₂ .oracle
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cPair + 1, fun A x y ↦ ?_⟩
  -- Step 1: Relate `pairListStage` to `univOraclePrefixStage` and extract halting components.
  have hstage_eq : ∀ w y' s,
      pairListStage ((List.range s).map (A.indicator 1)) w y' s =
        if s.unpair.1 ≤ w.length then
          (univOraclePrefixStage A (w.take s.unpair.1) [] s.unpair.2.unpair.1).bind fun x' ↦
            (univOraclePrefixStage A (w.drop s.unpair.1) x' s.unpair.2.unpair.2).map fun y'' ↦
              pairStrings x' y''
        else
          none := by
    intro w y' s
    have hs₁ : s.unpair.2.unpair.1 ≤ s :=
      (Nat.unpair_left_le s.unpair.2).trans (Nat.unpair_right_le s)
    have hs₂ : s.unpair.2.unpair.2 ≤ s :=
      (Nat.unpair_right_le s.unpair.2).trans (Nat.unpair_right_le s)
    simp only [pairListStage]
    split_ifs with hk
    · rw [univListPrefixStage_range_map_of_le A (w.take s.unpair.1) [] hs₁]
      cases univOraclePrefixStage A (w.take s.unpair.1) [] s.unpair.2.unpair.1 with
      | none => rfl
      | some x' =>
        simp only [Option.bind_some]
        rw [univListPrefixStage_range_map_of_le A (w.drop s.unpair.1) x' hs₂]
    · rfl
  have hdecomp : ∀ {w y' z : List Bool} {s : ℕ},
      z ∈ pairListStage ((List.range s).map (A.indicator 1)) w y' s →
      ∃ q₁ q₂ x' y'' : List Bool, q₁ ++ q₂ = w ∧
        x' ∈ univOraclePrefixMachine A q₁ [] ∧ y'' ∈ univOraclePrefixMachine A q₂ x' ∧
        z = pairStrings x' y'' := by
    intro w y' z s hz
    rw [hstage_eq, Option.mem_def] at hz
    split_ifs at hz with hk
    rcases Option.bind_eq_some_iff.mp hz with ⟨x', hx', hy'⟩
    rcases Option.map_eq_some_iff.mp hy' with ⟨y'', hy'', rfl⟩
    exact ⟨w.take s.unpair.1, w.drop s.unpair.1, x', y'', List.take_append_drop _ _,
      mem_univOraclePrefixMachine_of_stage hx', mem_univOraclePrefixMachine_of_stage hy'', rfl⟩
  -- Step 2: Verify prefix-freeness of the compiled pair decoder's plain domain.
  have hpf : IsPrefixFree {w : List Bool | (evalOraclePlainCode A cPair w []).Dom} := by
    intro w₁ hw₁ w₂ hw₂ hpref
    change (evalOraclePlainCode A cPair w₁ []).Dom at hw₁
    change (evalOraclePlainCode A cPair w₂ []).Dom at hw₂
    rw [evalOraclePlainCode_def, hcPair A (A.indicator 1) (eval_oracle_eq_indicator A) w₁ []] at hw₁
    rw [evalOraclePlainCode_def, hcPair A (A.indicator 1) (eval_oracle_eq_indicator A) w₂ []] at hw₂
    rcases Nat.rfindOpt_dom.mp hw₁ with ⟨s₁, z₁, hz₁⟩
    rcases Nat.rfindOpt_dom.mp hw₂ with ⟨s₂, z₂, hz₂⟩
    rcases hdecomp hz₁ with ⟨q₁, q₂, x₁, y₁, rfl, hx₁, hy₁, _⟩
    rcases hdecomp hz₂ with ⟨q₁', q₂', x₂, y₂, rfl, hx₂, hy₂, _⟩
    have hq₁ : q₁ = q₁' := eq_left_of_append_prefix_univ hx₁.fst hx₂.fst hpref
    subst hq₁
    have hx_eq : x₁ = x₂ := Part.mem_unique hx₁ hx₂
    subst hx_eq
    have hpref₂ : q₂ <+: q₂' := (List.prefix_append_right_inj q₁).mp hpref
    have hq₂ : q₂ = q₂' :=
      isPrefixFree_dom_univOraclePrefixMachine A x₁ q₂ hy₁.fst q₂' hy₂.fst hpref₂
    rw [hq₂]
  -- Step 3: Concatenate minimal programs `p₁ ++ p₂` for `x` and `y | x` and apply invariance.
  obtain ⟨p₁, hlen₁, hp₁⟩ := exists_mem_univOraclePrefixMachine_length_eq A x []
  obtain ⟨p₂, hlen₂, hp₂⟩ := exists_mem_univOraclePrefixMachine_length_eq A y x
  obtain ⟨s₁, hs₁⟩ := mem_univOraclePrefixMachine_iff.mp hp₁
  obtain ⟨s₂, hs₂⟩ := mem_univOraclePrefixMachine_iff.mp hp₂
  let s0 : ℕ := Nat.pair p₁.length (Nat.pair s₁ s₂)
  have hs0 : pairStrings x y ∈
      pairListStage ((List.range s0).map (A.indicator 1)) (p₁ ++ p₂) [] s0 := by
    rw [hstage_eq, Option.mem_def]
    simp only [s0, Nat.unpair_pair, List.length_append, Nat.le_add_right, ↓reduceIte,
      List.take_left, List.drop_left]
    rw [Option.mem_def] at hs₁ hs₂
    simp [hs₁, hs₂]
  have hdom : (evalOraclePlainCode A cPair (p₁ ++ p₂) []).Dom := by
    rw [evalOraclePlainCode_def,
      hcPair A (A.indicator 1) (eval_oracle_eq_indicator A) (p₁ ++ p₂) []]
    exact Nat.rfindOpt_dom.mpr ⟨s0, pairStrings x y, hs0⟩
  have hmem_plain : pairStrings x y ∈ evalOraclePlainCode A cPair (p₁ ++ p₂) [] := by
    rcases Part.dom_iff_mem.mp hdom with ⟨z, hz⟩
    have hz' := hz
    rw [evalOraclePlainCode_def,
      hcPair A (A.indicator 1) (eval_oracle_eq_indicator A) (p₁ ++ p₂) []] at hz'
    obtain ⟨s', hs'⟩ := Nat.rfindOpt_spec hz'
    rcases hdecomp hs' with ⟨q₁, q₂, x', y', hcat, hx', hy', hzeq⟩
    have hq₁ : q₁ = p₁ := eq_left_of_append_prefix_univ hx'.fst hp₁.fst (by rw [hcat])
    subst hq₁
    have hq₂ : q₂ = p₂ := List.append_cancel_left hcat
    subst hq₂
    have hx_eq : x' = x := Part.mem_unique hx' hp₁
    subst hx_eq
    have hy_eq : y' = y := Part.mem_unique hy' hp₂
    subst hy_eq
    rwa [← hzeq]
  have hmem : pairStrings x y ∈ evalOraclePrefixCode A cPair (p₁ ++ p₂) [] := by
    rw [evalOraclePrefixCode_eq_evalOraclePlainCode hpf]
    exact hmem_plain
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePrefixCode hmem
  rw [List.length_append, hlen₁, hlen₂, oraclePrefixComplexityCond_nil,
    oraclePrefixComplexityCond_nil, ← oraclePrefixComplexityPair_def] at hle
  exact hle

/-- Unconditional subadditivity for self-delimiting pairs, uniform in the oracle `A`:
$K^A(\langle x, y \rangle_{\mathrm{sd}}) \le K^A(x) + K^A(y) + c$. -/
theorem oraclePrefixComplexityPair_le_add_uncond :
    ∃ c : ℕ, ∀ (A : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityPair A x y ≤
        oraclePrefixComplexity A x + oraclePrefixComplexity A y + c := by
  obtain ⟨c₁, hc₁⟩ := oraclePrefixComplexityPair_le_add
  obtain ⟨c₂, hc₂⟩ := oraclePrefixComplexityCond_le_oraclePrefixComplexity_add
  refine ⟨c₁ + c₂, fun A x y ↦ ?_⟩
  have h₁ := hc₁ A x y
  have h₂ := hc₂ A y x
  omega

end CoreUniformBounds

section OracleMonotonicityAndLookup

private lemma exists_const_mono_of_oracle_code (cO : TauCeti.Oracle.Single.Code) :
    ∃ c : ℕ, ∀ (A B : Set ℕ),
      (∀ z, TauCeti.Oracle.Single.Code.eval B.oracle cO z = Part.some (A.indicator 1 z)) →
      ∀ x y : List Bool,
        oraclePrefixComplexityCond B x y ≤ oraclePrefixComplexityCond A x y + c := by
  obtain ⟨cSim, hcSim⟩ := exists_code_machine_of_primrec_stage
    (stage := univListPrefixStage) primrec_univListPrefixStage
    (bound := fun _ s ↦ s) Primrec.snd.to₂ cO
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cSim + 1, fun A B hAB x y ↦ ?_⟩
  have hEq : ∀ q : List Bool,
      evalOraclePlainCode B cSim q y = univOraclePrefixMachine A q y := fun q ↦ by
    rw [evalOraclePlainCode_def, hcSim B (A.indicator 1) hAB q y,
      univOraclePrefixMachine_eq_rfindOpt]
    congr 1; funext s
    exact univListPrefixStage_range_map_of_le A q y le_rfl
  obtain ⟨p, hlen, hp⟩ := exists_mem_univOraclePrefixMachine_length_eq A x y
  have hle := oraclePrefixComplexityCond_le_of_evalOraclePlainCode_eq
    hEq (isPrefixFree_dom_univOraclePrefixMachine A y) hp
  rwa [hlen] at hle

/-- Turing reducibility monotonicity: if `A.oracle ≤ᵀ B.oracle`, then
$K^B(x \mid y) \le K^A(x \mid y) + c$ for a constant `c` independent of `x, y`. -/
theorem oraclePrefixComplexityCond_mono_turingReducible {A B : Set ℕ}
    (h : TuringReducible A.oracle B.oracle) :
    ∃ c : ℕ, ∀ x y : List Bool,
      oraclePrefixComplexityCond B x y ≤ oraclePrefixComplexityCond A x y + c := by
  obtain ⟨cAB, hcAB⟩ := TauCeti.Oracle.Single.Code.turingReducible_iff_exists_code.mp h
  obtain ⟨c, hc⟩ := exists_const_mono_of_oracle_code cAB
  exact ⟨c, hc A B fun z ↦ by rw [hcAB, Set.oracle_apply]⟩

/-- Uniform Turing-join left monotonicity: there exists a single constant `c` independent of
`A, B, x, y` such that $K^{A \oplus B}(x \mid y) \le K^A(x \mid y) + c$. -/
theorem oraclePrefixComplexityCond_turingJoin_left_uniform :
    ∃ c : ℕ, ∀ (A B : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityCond (A.turingJoin B) x y ≤
        oraclePrefixComplexityCond A x y + c := by
  obtain ⟨cDbl, hcDbl⟩ := exists_code_of_computable_nat
    (f := fun n : ℕ ↦ 2 * n) (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp
  let cLeft : TauCeti.Oracle.Single.Code := .comp .oracle cDbl
  obtain ⟨c, hc⟩ := exists_const_mono_of_oracle_code cLeft
  refine ⟨c, fun A B ↦ hc A (A.turingJoin B) fun z ↦ ?_⟩
  rw [eval_comp_some _ _ _ _ (2 * z) (hcDbl _ z), TauCeti.Oracle.Single.Code.eval_oracle,
    Set.oracle_apply]
  congr 1
  by_cases hz : z ∈ A <;> simp [hz, Set.two_mul_mem_turingJoin]

/-- Turing-join left monotonicity: $K^{A \oplus B}(x \mid y) \le K^A(x \mid y) + c$. -/
theorem oraclePrefixComplexityCond_turingJoin_left (A B : Set ℕ) :
    ∃ c : ℕ, ∀ x y : List Bool,
      oraclePrefixComplexityCond (A.turingJoin B) x y ≤
        oraclePrefixComplexityCond A x y + c :=
  oraclePrefixComplexityCond_turingJoin_left_uniform.imp fun _ hc x y ↦ hc A B x y

/-- Uniform Turing-join right monotonicity: there exists a single constant `c` independent of
`A, B, x, y` such that $K^{A \oplus B}(x \mid y) \le K^B(x \mid y) + c$. -/
theorem oraclePrefixComplexityCond_turingJoin_right_uniform :
    ∃ c : ℕ, ∀ (A B : Set ℕ) (x y : List Bool),
      oraclePrefixComplexityCond (A.turingJoin B) x y ≤
        oraclePrefixComplexityCond B x y + c := by
  obtain ⟨cDbl1, hcDbl1⟩ := exists_code_of_computable_nat
    (f := fun n : ℕ ↦ 2 * n + 1)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 1)).to_comp
  let cRight : TauCeti.Oracle.Single.Code := .comp .oracle cDbl1
  obtain ⟨c, hc⟩ := exists_const_mono_of_oracle_code cRight
  refine ⟨c, fun A B ↦ hc B (A.turingJoin B) fun z ↦ ?_⟩
  rw [eval_comp_some _ _ _ _ (2 * z + 1) (hcDbl1 _ z), TauCeti.Oracle.Single.Code.eval_oracle,
    Set.oracle_apply]
  congr 1
  by_cases hz : z ∈ B <;> simp [hz, Set.two_mul_add_one_mem_turingJoin]

/-- Turing-join right monotonicity: $K^{A \oplus B}(x \mid y) \le K^B(x \mid y) + c$. -/
theorem oraclePrefixComplexityCond_turingJoin_right (A B : Set ℕ) :
    ∃ c : ℕ, ∀ x y : List Bool,
      oraclePrefixComplexityCond (A.turingJoin B) x y ≤
        oraclePrefixComplexityCond B x y + c :=
  oraclePrefixComplexityCond_turingJoin_right_uniform.imp fun _ hc x y ↦ hc A B x y

/-- Canonical set-oracle encoding of a function `f : ℕ → List Bool`:
even slots `Nat.pair n (2 * i)` record whether `i < (f n).length`, and odd slots
`Nat.pair n (2 * i + 1)` record whether the `i`-th bit of `f n` is `true`. -/
def encodeFunOracle (f : ℕ → List Bool) : Set ℕ :=
  {z : ℕ |
    if z.unpair.2 % 2 = 0 then z.unpair.2 / 2 < (f z.unpair.1).length
    else (f z.unpair.1)[z.unpair.2 / 2]? = some true}

/-- Definitional equality unfolding `Computability.encodeFunOracle`. -/
lemma encodeFunOracle_def (f : ℕ → List Bool) :
    encodeFunOracle f =
      {z : ℕ |
        if z.unpair.2 % 2 = 0 then z.unpair.2 / 2 < (f z.unpair.1).length
        else (f z.unpair.1)[z.unpair.2 / 2]? = some true} := by
  rfl

/-- Even-slot membership characterization for `Computability.encodeFunOracle`. -/
@[simp]
lemma mem_encodeFunOracle_even (f : ℕ → List Bool) (n i : ℕ) :
    Nat.pair n (2 * i) ∈ encodeFunOracle f ↔ i < (f n).length := by
  simp [encodeFunOracle]

/-- Odd-slot membership characterization for `Computability.encodeFunOracle`. -/
@[simp]
lemma mem_encodeFunOracle_odd (f : ℕ → List Bool) (n i : ℕ) :
    Nat.pair n (2 * i + 1) ∈ encodeFunOracle f ↔ (f n)[i]? = some true := by
  simp [encodeFunOracle, Nat.mul_add_div (by decide : 0 < 2)]

private lemma nat_pair_lt_sq_max_add_one (a b : ℕ) :
    Nat.pair a b < (max a b + 1) * (max a b + 1) := by
  unfold Nat.pair
  split_ifs with h
  · have hm : max a b = b := max_eq_right (le_of_lt h)
    rw [hm]; nlinarith
  · have hm : max a b = a := max_eq_left (not_lt.mp h)
    rw [hm]; nlinarith

private def lookupOracleStage (parse : List Bool → Option ℕ) (L : List ℕ)
    (p _ : List Bool) (s : ℕ) : Option (List Bool) :=
  match parse p with
  | none => none
  | some n =>
    if L[Nat.pair n (2 * s)]? = some 0 then
      some ((List.range s).map fun i ↦ decide (L[Nat.pair n (2 * i + 1)]? = some 1))
    else
      none

private def lookupOracleBound (parse : List Bool → Option ℕ)
    (py : List Bool × List Bool) (s : ℕ) : ℕ :=
  let m := max ((parse py.1).getD 0) (2 * s + 1) + 1
  m * m

private lemma nat_pair_lt_lookupOracleBound {parse : List Bool → Option ℕ}
    {p y : List Bool} {n k s : ℕ} (hp : parse p = some n) (hk : k ≤ 2 * s + 1) :
    Nat.pair n k < lookupOracleBound parse (p, y) s := by
  have h1 := nat_pair_lt_sq_max_add_one n k
  have h2 : max n k ≤ max ((parse p).getD 0) (2 * s + 1) := by
    simp only [hp, Option.getD_some]
    exact max_le_max le_rfl hk
  have h3 : max n k + 1 ≤ max ((parse p).getD 0) (2 * s + 1) + 1 := Nat.add_le_add_right h2 1
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul h3 h3)

private lemma primrec_lookupOracleStage {parse : List Bool → Option ℕ} (hparse : Primrec parse) :
    Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦
      lookupOracleStage parse q.1 q.2.1.1 q.2.1.2 q.2.2) := by
  have hp : Primrec (fun q : List ℕ × (List Bool × List Bool) × ℕ ↦ parse q.2.1.1) :=
    hparse.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hbody : Primrec₂ (fun (q : List ℕ × (List Bool × List Bool) × ℕ) (n : ℕ) ↦
      if q.1[Nat.pair n (2 * q.2.2)]? = some 0 then
        some ((List.range q.2.2).map fun i ↦ decide (q.1[Nat.pair n (2 * i + 1)]? = some 1))
      else
        none) := by
    have hL : Primrec (fun r : (List ℕ × (List Bool × List Bool) × ℕ) × ℕ ↦ r.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hs : Primrec (fun r : (List ℕ × (List Bool × List Bool) × ℕ) × ℕ ↦ r.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hcond : PrimrecPred (fun r : (List ℕ × (List Bool × List Bool) × ℕ) × ℕ ↦
        r.1.1[Nat.pair r.2 (2 * r.1.2.2)]? = some 0) :=
      Primrec.eq.comp
        (Primrec.list_getElem?.comp hL
          (Primrec₂.natPair.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) hs)))
        (Primrec.const (some 0))
    have hbit : Primrec₂ (fun (r : (List ℕ × (List Bool × List Bool) × ℕ) × ℕ) (i : ℕ) ↦
        decide (r.1.1[Nat.pair r.2 (2 * i + 1)]? = some 1)) := by
      have hpred : PrimrecPred (fun ri : ((List ℕ × (List Bool × List Bool) × ℕ) × ℕ) × ℕ ↦
          ri.1.1.1[Nat.pair ri.1.2 (2 * ri.2 + 1)]? = some 1) :=
        Primrec.eq.comp
          (Primrec.list_getElem?.comp (hL.comp Primrec.fst)
            (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst)
              (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
                (Primrec.const 1))))
          (Primrec.const (some 1))
      exact Primrec.ite hpred (Primrec.const true) (Primrec.const false) |>.of_eq fun _ ↦ by
        simp
    have hmap : Primrec (fun r : (List ℕ × (List Bool × List Bool) × ℕ) × ℕ ↦
        (List.range r.1.2.2).map fun i ↦ decide (r.1.1[Nat.pair r.2 (2 * i + 1)]? = some 1)) :=
      Primrec.list_map (Primrec.list_range.comp hs) hbit
    exact Primrec.ite hcond (Primrec.option_some.comp hmap) (Primrec.const none)
  exact (Primrec.option_bind hp hbody).of_eq fun q ↦ by
    simp only [lookupOracleStage]
    cases parse q.2.1.1 <;> rfl

private lemma primrec₂_lookupOracleBound {parse : List Bool → Option ℕ} (hparse : Primrec parse) :
    Primrec₂ (lookupOracleBound parse) := by
  have hm : Primrec (fun a : (List Bool × List Bool) × ℕ ↦
      max ((parse a.1.1).getD 0) (2 * a.2 + 1) + 1) :=
    Primrec.nat_add.comp
      (Primrec.nat_max.comp
        (Primrec.option_getD_default.comp (hparse.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
          (Primrec.const 1)))
      (Primrec.const 1)
  exact (Primrec.nat_mul.comp hm hm).to₂

private lemma exists_const_oraclePrefixComplexity_encodeFunOracle
    {parse : List Bool → Option ℕ} (hparse : Primrec parse)
    (hpf_parse : IsPrefixFree {p : List Bool | (parse p).isSome}) :
    ∃ c : ℕ, ∀ (f : ℕ → List Bool) (p : List Bool) (n : ℕ) (y : List Bool),
      parse p = some n →
      oraclePrefixComplexityCond (encodeFunOracle f) (f n) y ≤ p.length + c := by
  obtain ⟨cLook, hcLook⟩ := exists_code_machine_of_primrec_stage
    (stage := lookupOracleStage parse) (primrec_lookupOracleStage hparse)
    (bound := lookupOracleBound parse) (primrec₂_lookupOracleBound hparse) .oracle
  refine ⟨TauCeti.Oracle.Single.Code.encodeCode cLook + 1, fun f p n y hpn ↦ ?_⟩
  let A : Set ℕ := encodeFunOracle f
  -- Step 1: Inherit prefix-freeness of the lookup decoder domain from `hpf_parse`.
  have hpf : IsPrefixFree {q : List Bool | (evalOraclePlainCode A cLook q y).Dom} := by
    refine hpf_parse.anti fun q hq ↦ ?_
    change (evalOraclePlainCode A cLook q y).Dom at hq
    rw [evalOraclePlainCode_def, hcLook A (A.indicator 1) (eval_oracle_eq_indicator A) q y] at hq
    rcases Nat.rfindOpt_dom.mp hq with ⟨s, _, hs⟩
    simp only [Set.mem_ofPred_eq]
    cases hqp : parse q with
    | none => simp [lookupOracleStage, hqp] at hs
    | some _ => simp
  -- Step 2: Evaluate `lookupOracleStage` at `p` and check it halts first at `s = (f n).length`.
  have hstage_eq : ∀ s : ℕ,
      lookupOracleStage parse
          ((List.range (lookupOracleBound parse (p, y) s)).map (A.indicator 1)) p y s =
        if s < (f n).length then none
        else some ((List.range s).map fun i ↦ decide ((f n)[i]? = some true)) := by
    intro s
    let L : List ℕ := (List.range (lookupOracleBound parse (p, y) s)).map (A.indicator 1)
    have hlt_even : Nat.pair n (2 * s) < lookupOracleBound parse (p, y) s :=
      nat_pair_lt_lookupOracleBound hpn (by omega)
    have hget_even : L[Nat.pair n (2 * s)]? = some (A.indicator 1 (Nat.pair n (2 * s))) := by
      simp [L, hlt_even]
    have hind_even : A.indicator 1 (Nat.pair n (2 * s)) = 0 ↔ ¬ s < (f n).length := by
      by_cases hlt : s < (f n).length
      · have hm : Nat.pair n (2 * s) ∈ A := (mem_encodeFunOracle_even f n s).mpr hlt
        simp [hm, hlt]
      · have hm : Nat.pair n (2 * s) ∉ A := fun h ↦ hlt ((mem_encodeFunOracle_even f n s).mp h)
        simp [hm, hlt]
    change lookupOracleStage parse L p y s = _
    simp only [lookupOracleStage, hpn, hget_even, Option.some.injEq, hind_even]
    split_ifs with hlt
    · rfl
    · congr 1
      refine List.map_congr_left fun i hi ↦ ?_
      have his : i < s := List.mem_range.mp hi
      have hlt_odd : Nat.pair n (2 * i + 1) < lookupOracleBound parse (p, y) s :=
        nat_pair_lt_lookupOracleBound hpn (by omega)
      have hget_odd : L[Nat.pair n (2 * i + 1)]? =
          some (A.indicator 1 (Nat.pair n (2 * i + 1))) := by
        simp [L, hlt_odd]
      rw [hget_odd]
      congr 1
      by_cases hb : (f n)[i]? = some true
      · have hm : Nat.pair n (2 * i + 1) ∈ A := (mem_encodeFunOracle_odd f n i).mpr hb
        simp [hm, hb]
      · have hm : Nat.pair n (2 * i + 1) ∉ A :=
          fun h ↦ hb ((mem_encodeFunOracle_odd f n i).mp h)
        simp [hm, hb]
  -- Step 3: Reconstruct `f n` at stage `(f n).length` and apply invariance.
  have hfn_eq : ((List.range (f n).length).map fun i ↦ decide ((f n)[i]? = some true)) = f n := by
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp only [List.getElem_map, List.getElem_range]
    have hget : (f n)[i]? = some (f n)[i] := List.getElem?_eq_getElem h₂
    rw [hget]
    cases (f n)[i] <;> rfl
  have hmem_plain : f n ∈ evalOraclePlainCode A cLook p y := by
    rw [evalOraclePlainCode_def, hcLook A (A.indicator 1) (eval_oracle_eq_indicator A) p y]
    refine mem_rfindOpt_iff_min.mpr ⟨(f n).length, ?_, fun t ht ↦ ?_⟩
    · simp [hstage_eq, hfn_eq]
    · simp [hstage_eq, ht]
  have hmem : f n ∈ evalOraclePrefixCode A cLook p y := by
    rw [evalOraclePrefixCode_eq_evalOraclePlainCode hpf]
    exact hmem_plain
  exact oraclePrefixComplexityCond_le_of_evalOraclePrefixCode hmem

/-- Uniform logarithmic oracle-lookup bound for `encodeFunOracle`: there exists a constant `c : ℕ`
independent of `f` and `n` such that
$K^{\mathrm{encodeFunOracle}(f)}(f(n)) \le 2 \lfloor \log_2 n \rfloor + c$. -/
theorem oraclePrefixComplexity_encodeFunOracle_le :
    ∃ c : ℕ, ∀ (f : ℕ → List Bool) (n : ℕ),
      oraclePrefixComplexity (encodeFunOracle f) (f n) ≤ 2 * Nat.log2 n + c := by
  let parse : List Bool → Option ℕ := fun p ↦ (decodeSelfDelim p).map ofBits
  have hparse : Primrec parse :=
    Primrec.option_map primrec_decodeSelfDelim (primrec_ofBits.comp Primrec.snd).to₂
  have hpf : IsPrefixFree {p : List Bool | (parse p).isSome} := by
    refine isPrefixFree_range_selfDelim.anti fun p hp ↦ ?_
    simp only [parse, Set.mem_ofPred_eq, Option.isSome_map, Option.isSome_iff_exists] at hp
    rcases hp with ⟨s, hs⟩
    exact ⟨s, (decodeSelfDelim_eq_some_iff.mp hs).symm⟩
  obtain ⟨c, hc⟩ := exists_const_oraclePrefixComplexity_encodeFunOracle hparse hpf
  refine ⟨c + 3, fun f n ↦ ?_⟩
  have hpn : parse (selfDelim n.bits) = some n := by simp [parse]
  have hle := hc f (selfDelim n.bits) n [] hpn
  rw [length_selfDelim, oraclePrefixComplexityCond_nil] at hle
  have hbits := length_bits_le_log2_add_one n
  omega

private def splitSelfDelim (u : List Bool) : Option (List Bool × List Bool) :=
  match decodeWithIndex u with
  | none => none
  | some (n, rest) =>
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none

private lemma splitSelfDelim_append (s rest : List Bool) :
    splitSelfDelim (selfDelim s ++ rest) = some (s, rest) := by
  have heq : selfDelim s ++ rest = encodeWithIndex s.length (s ++ rest) := by
    simp [selfDelim_def, encodeWithIndex_def, List.append_assoc]
  rw [heq, splitSelfDelim, decodeWithIndex_encodeWithIndex]
  simp

private lemma eq_selfDelim_append_of_splitSelfDelim {u s rest : List Bool}
    (h : splitSelfDelim u = some (s, rest)) : u = selfDelim s ++ rest := by
  simp only [splitSelfDelim] at h
  cases hd : decodeWithIndex u with
  | none => simp [hd] at h
  | some np =>
    simp only [hd] at h
    split_ifs at h with hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have hu := decodeWithIndex_eq_some_iff.mp hd
    rw [hu, selfDelim_def, encodeWithIndex_def, encodeWithIndex_def, List.length_take,
      min_eq_left hle, List.append_assoc, List.cons_append, List.take_append_drop]

private lemma primrec_splitSelfDelim : Primrec splitSelfDelim := by
  have hbody : Primrec₂ (fun (_ : List Bool) (np : ℕ × List Bool) ↦
      if np.1 ≤ np.2.length then some (np.2.take np.1, np.2.drop np.1) else none) :=
    Primrec.ite
      (Primrec.nat_le.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.option_some.comp <|
        (Primrec.list_take.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)).pair
        (Primrec.list_drop.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)))
      (Primrec.const none)
  exact (Primrec.option_bind primrec_decodeWithIndex hbody).of_eq fun u ↦ by
    simp only [splitSelfDelim]
    cases decodeWithIndex u <;> rfl

private def fixedBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | b + 1, j => j.bodd :: fixedBits b j.div2

private lemma length_fixedBits (b j : ℕ) : (fixedBits b j).length = b := by
  induction b generalizing j with
  | zero => rfl
  | succ b ih => simp [fixedBits, ih]

private lemma ofBits_fixedBits {b j : ℕ} (hj : j < 2 ^ b) : ofBits (fixedBits b j) = j := by
  induction b generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst this; rfl
  | succ b ih =>
    simp only [fixedBits, ofBits_cons]
    have hdiv : j.div2 < 2 ^ b := by
      rw [Nat.div2_val, pow_succ] at *
      omega
    rw [ih hdiv, Nat.bit_bodd_div2]

private def parsePairIndex (p : List Bool) : Option ℕ :=
  (splitSelfDelim p).bind fun rPair ↦
    (splitSelfDelim rPair.2).bind fun bPair ↦
      if bPair.2.length = ofBits bPair.1 then
        some (Nat.pair (ofBits rPair.1) (ofBits bPair.2))
      else
        none

private lemma primrec_parsePairIndex : Primrec parsePairIndex := by
  have hinner : Primrec₂ (fun (rPair : List Bool × List Bool) (bPair : List Bool × List Bool) ↦
      if bPair.2.length = ofBits bPair.1 then
        some (Nat.pair (ofBits rPair.1) (ofBits bPair.2))
      else
        none) :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
        (primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.option_some.comp <|
        Primrec₂.natPair.comp
          (primrec_ofBits.comp (Primrec.fst.comp Primrec.fst))
          (primrec_ofBits.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.const none)
  have houter : Primrec₂ (fun (_ : List Bool) (rPair : List Bool × List Bool) ↦
      (splitSelfDelim rPair.2).bind fun bPair ↦
        if bPair.2.length = ofBits bPair.1 then
          some (Nat.pair (ofBits rPair.1) (ofBits bPair.2))
        else
          none) :=
    Primrec.option_bind (primrec_splitSelfDelim.comp (Primrec.snd.comp Primrec.snd))
      (hinner.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.option_bind primrec_splitSelfDelim houter

private lemma eq_left_of_selfDelim_append_prefix {s₁ s₂ t₁ t₂ : List Bool}
    (hpref : selfDelim s₁ ++ t₁ <+: selfDelim s₂ ++ t₂) : s₁ = s₂ := by
  have hsd : selfDelim s₁ = selfDelim s₂ := by
    rcases List.prefix_or_prefix_of_prefix
        ((List.prefix_append (selfDelim s₁) t₁).trans hpref)
        (List.prefix_append (selfDelim s₂) t₂) with h1 | h2
    · exact isPrefixFree_range_selfDelim _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ h1
    · exact (isPrefixFree_range_selfDelim _ ⟨s₂, rfl⟩ _ ⟨s₁, rfl⟩ h2).symm
  have hdec := congr_arg decodeSelfDelim hsd
  simpa using hdec

private lemma decode_parsePairIndex_isSome {p : List Bool} (hp : (parsePairIndex p).isSome) :
    ∃ r b j : List Bool, p = selfDelim r ++ (selfDelim b ++ j) ∧ j.length = ofBits b := by
  simp only [parsePairIndex, Option.isSome_iff_exists] at hp
  rcases hp with ⟨_, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨r, rest⟩, hr, hb⟩
  rcases Option.bind_eq_some_iff.mp hb with ⟨⟨b, j⟩, hbb, hj⟩
  dsimp only at hbb hj
  have hlen : j.length = ofBits b := by
    split_ifs at hj with hlen
    exact hlen
  refine ⟨r, b, j, ?_, hlen⟩
  rw [eq_selfDelim_append_of_splitSelfDelim hr, eq_selfDelim_append_of_splitSelfDelim hbb]

/-- Uniform fixed-width indexed oracle-lookup bound for `encodeFunOracle`: there exists a constant
`c : ℕ` independent of `g`, `r`, `b`, `j` such that whenever `j < 2 ^ b`,
$K^{\mathrm{encodeFunOracle}(g \circ \mathrm{unpair})}(g(r, j))
  \le b + 2 \lfloor \log_2 r \rfloor + 2 \lfloor \log_2 b \rfloor + c$. -/
theorem oraclePrefixComplexity_encodeFunOracle_pair_le :
    ∃ c : ℕ, ∀ (g : ℕ × ℕ → List Bool) (r b j : ℕ), j < 2 ^ b →
      oraclePrefixComplexity (encodeFunOracle (fun m ↦ g m.unpair)) (g (r, j)) ≤
        b + 2 * Nat.log2 r + 2 * Nat.log2 b + c := by
  -- Step 1: Prove prefix-freeness of `parsePairIndex`'s halting domain.
  have hpf : IsPrefixFree {p : List Bool | (parsePairIndex p).isSome} := by
    intro p₁ hp₁ p₂ hp₂ hpref
    rcases decode_parsePairIndex_isSome hp₁ with ⟨r₁, b₁, j₁, rfl, hlen₁⟩
    rcases decode_parsePairIndex_isSome hp₂ with ⟨r₂, b₂, j₂, rfl, hlen₂⟩
    have hr_eq : r₁ = r₂ := eq_left_of_selfDelim_append_prefix hpref
    subst hr_eq
    have hpref' : selfDelim b₁ ++ j₁ <+: selfDelim b₂ ++ j₂ :=
      (List.prefix_append_right_inj (selfDelim r₁)).mp hpref
    have hb_eq : b₁ = b₂ := eq_left_of_selfDelim_append_prefix hpref'
    subst hb_eq
    have hpref'' : j₁ <+: j₂ := (List.prefix_append_right_inj (selfDelim b₁)).mp hpref'
    have hj_eq : j₁ = j₂ := hpref''.eq_of_length (by omega)
    rw [hj_eq]
  -- Step 2: Instantiate the uniform lookup machine on `r.bits`, `b.bits`, and `fixedBits b j`.
  obtain ⟨c, hc⟩ := exists_const_oraclePrefixComplexity_encodeFunOracle primrec_parsePairIndex hpf
  refine ⟨c + 6, fun g r b j hj ↦ ?_⟩
  let p : List Bool := selfDelim r.bits ++ (selfDelim b.bits ++ fixedBits b j)
  have hpn : parsePairIndex p = some (Nat.pair r j) := by
    simp only [p, parsePairIndex, splitSelfDelim_append, Option.bind_some, ofBits_bits,
      length_fixedBits, ↓reduceIte, ofBits_fixedBits hj]
  have hle := hc (fun m ↦ g m.unpair) p (Nat.pair r j) [] hpn
  simp only [Nat.unpair_pair, oraclePrefixComplexityCond_nil] at hle
  have hplen : p.length = 2 * r.bits.length + 1 + (2 * b.bits.length + 1 + b) := by
    simp [p, length_selfDelim, length_fixedBits]
  have hr := length_bits_le_log2_add_one r
  have hb := length_bits_le_log2_add_one b
  omega

end OracleMonotonicityAndLookup

end Computability
