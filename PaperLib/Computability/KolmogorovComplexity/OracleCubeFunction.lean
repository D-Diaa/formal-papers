/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.KolmogorovComplexity.CubeFunction

import PaperLib.Computability.Primrec.Arithmetic
import PaperLib.Computability.TuringDegree.SingleOracle.Substitution

/-!
# Oracle-Relativized Type-2 Kolmogorov Complexity on the Unit Cube

This module develops oracle-relativized Type-2 prefix-free Kolmogorov complexity for real-valued
functions `g : Computability.unitCube d → ℝ` given black-box query access to a rational value
oracle `O_f : List ℚ → ℕ → ℚ`, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Oracle multiplexing (`Computability.multiplexCubeOracle`) interleaving a point approximation
  oracle `φ : ℕ → (Fin d → ℚ)` on even indices and `O_f` on odd indices.
- Oracle-relativized cube computability (`Computability.ComputesCubeWithOracleCode`,
  `Computability.OracleType2ComputesCubeOn`) and prefix-free complexity
  (`Computability.oracleCubeComplexityWRT`, `Computability.oracleCubeComplexity`), machine
  invariance, comparison `oracleCubeComplexity O_f d g ≤ type2CubeComplexity d g + c`, and
  exponential sublevel finiteness and cardinality bounds (`≤ 2 ^ k` and `≤ 2 ^ (k + 1) - 1`).
- Parametric oracle-evaluator upper bounds
  (`Computability.exists_const_oracleCubeComplexity_le_of_oracle_eval`), rational value oracle
  existence (`Computability.toUnitCubePoint`, `Computability.IsCubeValOracle`,
  `Computability.exists_isCubeValOracle`), and a strict separation witness between oracle-relative
  and un-relativized Type-2 cube complexity.

## Main definitions

- `Computability.multiplexCubeOracle`: single-oracle interleaving of a rational point oracle `φ`
  on even indices and a rational value oracle `O_f` on odd indices.
- `Computability.ComputesCubeWithOracleCode`: single-oracle Kleene computation of
  `g : unitCube d → ℝ` relative to `O_f`.
- `Computability.OracleType2ComputesCubeOn`: prefix-free universal machine realization of
  `ComputesCubeWithOracleCode` via self-delimiting `(e, w)` pairs.
- `Computability.oracleCubeComplexityWRT`, `Computability.oracleCubeComplexity`: machine-relative
  and canonical oracle-relativized Type-2 Kolmogorov complexity on `unitCube d`.
- `Computability.toUnitCubePoint`, `Computability.IsCubeValOracle`: coordinatewise clamping of
  rational lists to `[0, 1]^d` and rational value oracle specification for `f : unitCube d → ℝ`.

## Main results

- `Computability.computesCubeWithOracleCode_unique`,
  `Computability.oracleType2ComputesCubeOn_unique`: extensional uniqueness of the real function
  computed by a code or program relative to `O_f`.
- `Computability.oracleCubeComplexityWRT_invariance`: Solomonoff–Kolmogorov–Chaitin machine
  invariance for `oracleCubeComplexityWRT` up to an additive constant.
- `Computability.oracleCubeComplexity_le_type2CubeComplexity`: uniform upper bound
  `oracleCubeComplexity O_f d g ≤ type2CubeComplexity d g + c`.
- `Computability.finite_oracleCubeComplexity_le`,
  `Computability.natCard_oracleCubeComplexity_le`,
  `Computability.natCard_oracleCubeComplexity_le_two_pow_succ_sub_one`: sublevel finiteness and
  `2 ^ k` / `2 ^ (k + 1) - 1` cardinality bounds.
- `Computability.exists_const_oracleCubeComplexity_le_of_oracle_eval`: parametric logarithmic
  upper bound `|w| + 2 ⌊log₂ |w|⌋ + c` for computable oracle-query evaluators.
- `Computability.exists_isCubeValOracle`,
  `Computability.exists_oracleCubeComplexity_lt_top_and_type2CubeComplexity_eq_top`: existence of
  rational value oracles for every `f : unitCube d → ℝ` and strict separation from un-relativized
  Type-2 cube complexity.

## References

* K. Weihrauch, *Computable Analysis: An Introduction* (2000), Springer-Verlag, Berlin,
  Ch. 2, 4, 6, ISBN 978-3-540-66817-6.
* M. Li and P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*,
  4th ed. (2019), Springer, Cham, Ch. 2–3, ISBN 978-3-030-11297-4.

## Tags

Kolmogorov complexity, Type-2 computability, oracle computation, unit cube, computable analysis
-/

public section

namespace Computability

open Encodable Denumerable InformationTheory Weihrauch
open scoped Topology

section PrivateHelpers

private noncomputable def progComplexityOf (P : List Bool → Prop) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : P p), (p.length : ℕ∞)

private lemma progComplexityOf_le {P : List Bool → Prop} {p : List Bool} (hp : P p) :
    progComplexityOf P ≤ p.length :=
  iInf_le_of_le p (iInf_le _ hp)

private lemma progComplexityOf_lt_top_iff {P : List Bool → Prop} :
    progComplexityOf P < ⊤ ↔ ∃ p : List Bool, P p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hp⟩ ↦ (progComplexityOf_le hp).trans_lt (ENat.natCast_lt_top _)⟩
  by_contra hnp
  push Not at hnp
  have htop : progComplexityOf P = ⊤ := by
    simp only [progComplexityOf, iInf_eq_top]
    intro p hp
    exact (hnp p hp).elim
  exact (lt_irrefl ⊤ (htop ▸ h)).elim

private lemma exists_prog_of_progComplexityOf_lt_top {P : List Bool → Prop}
    (h : progComplexityOf P < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = progComplexityOf P ∧ P p := by
  classical
  have hex : ∃ n : ℕ, ∃ p : List Bool, p.length = n ∧ P p := by
    obtain ⟨p, hp⟩ := progComplexityOf_lt_top_iff.mp h
    exact ⟨p.length, p, rfl, hp⟩
  obtain ⟨p, hlen, hp⟩ := Nat.find_spec hex
  refine ⟨p, le_antisymm ?_ (progComplexityOf_le hp), hp⟩
  rw [hlen]
  refine le_iInf fun q ↦ le_iInf fun hq ↦ Nat.cast_le.mpr ?_
  exact Nat.find_min' hex ⟨q, rfl, hq⟩

private lemma progComplexityOf_le_iff {P : List Bool → Prop} {k : ℕ} :
    progComplexityOf P ≤ k ↔ ∃ p : List Bool, p.length ≤ k ∧ P p := by
  refine ⟨fun h ↦ ?_, fun ⟨p, hlen, hp⟩ ↦ (progComplexityOf_le hp).trans (Nat.cast_le.mpr hlen)⟩
  obtain ⟨p, hlen, hp⟩ :=
    exists_prog_of_progComplexityOf_lt_top (h.trans_lt (ENat.natCast_lt_top k))
  exact ⟨p, Nat.cast_le.mp (hlen.trans_le h), hp⟩

private lemma progComplexityOf_le_add_of_sim {P₁ P₂ : List Bool → Prop} {c : ℕ}
    (h : ∀ p : List Bool, P₂ p → ∃ q : List Bool, q.length ≤ p.length + c ∧ P₁ q) :
    progComplexityOf P₁ ≤ progComplexityOf P₂ + c := by
  by_cases htop : progComplexityOf P₂ = ⊤
  · simp [htop]
  · obtain ⟨p, hlen, hp⟩ := exists_prog_of_progComplexityOf_lt_top (lt_top_iff_ne_top.mpr htop)
    obtain ⟨q, hqlen, hq⟩ := h p hp
    calc
      progComplexityOf P₁ ≤ (q.length : ℕ∞) := progComplexityOf_le hq
      _ ≤ ((p.length + c : ℕ) : ℕ∞) := Nat.cast_le.mpr hqlen
      _ = (p.length : ℕ∞) + c := Nat.cast_add p.length c
      _ = progComplexityOf P₂ + c := by rw [hlen]

private lemma finite_and_natCard_sublevel {ι : Type*} (s : Set ι) (k : ℕ)
    {P : ι → List Bool → Prop} {S : Set (List Bool)} (hS : IsPrefixFree S)
    (hs : ∀ x ∈ s, ∃ p : List Bool, p.length ≤ k ∧ P x p)
    (hdom : ∀ x p, P x p → p ∈ S)
    (huniq : ∀ p x₁ x₂, P x₁ p → P x₂ p → x₁ = x₂) :
    s.Finite ∧ Nat.card s ≤ 2 ^ k := by
  classical
  have _ : Finite {p : List Bool | p ∈ S ∧ p.length ≤ k} :=
    (finite_mem_and_length_le S k).to_subtype
  let f : s → {p : List Bool | p ∈ S ∧ p.length ≤ k} := fun x ↦
    ⟨Classical.choose (hs x.1 x.2),
      ⟨hdom x.1 _ (Classical.choose_spec (hs x.1 x.2)).2,
       (Classical.choose_spec (hs x.1 x.2)).1⟩⟩
  have hinj : Function.Injective f := fun x₁ x₂ heq ↦ by
    have hp_eq : Classical.choose (hs x₁.1 x₁.2) = Classical.choose (hs x₂.1 x₂.2) :=
      Subtype.ext_iff.mp heq
    have h₁ := (Classical.choose_spec (hs x₁.1 x₁.2)).2
    have h₂ := (Classical.choose_spec (hs x₂.1 x₂.2)).2
    rw [hp_eq] at h₁
    exact Subtype.ext (huniq _ x₁.1 x₂.1 h₁ h₂)
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f hinj),
    (Nat.card_le_card_of_injective f hinj).trans (hS.natCard_length_le k)⟩

private lemma two_pow_le_two_pow_succ_sub_one (k : ℕ) : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.pow_succ]
  omega

private lemma isQueryFree_constCode (n : ℕ) :
    PaperLib.Oracle.Single.Code.IsQueryFree (constCode n) := by
  induction n with
  | zero => exact PaperLib.Oracle.Single.Code.isQueryFree_zero
  | succ n ih =>
    exact PaperLib.Oracle.Single.Code.isQueryFree_comp.mpr
      ⟨PaperLib.Oracle.Single.Code.isQueryFree_succ, ih⟩

private def decodeD (α : Type*) [Primcodable α] [Inhabited α] (n : ℕ) : α :=
  (Encodable.decode (α := α) n).getD default

private lemma computable_decodeD (α : Type*) [Primcodable α] [Inhabited α] :
    Computable (decodeD α) :=
  Computable.option_getD Computable.decode (Computable.const default)

@[simp]
private lemma decodeD_encode {α : Type*} [Primcodable α] [Inhabited α] (x : α) :
    decodeD α (Encodable.encode x) = x := by
  simp [decodeD]

private def encodeRatRaw (q : ℚ) : ℕ :=
  Nat.pair (@Encodable.encode ℤ Int.encodable q.num) q.den

private lemma encodeRatRaw_eq_encode (q : ℚ) :
    encodeRatRaw q = @Encodable.encode ℚ Rat.instEncodable q :=
  rfl

private lemma computable_encodeRatRaw : Computable encodeRatRaw :=
  Primrec₂.natPair.to_comp.comp (Computable.encode.comp computable_rat_num) computable_rat_den

private def decodeRatRaw (n : ℕ) : ℚ :=
  Rat.divInt (decodeD ℤ n.unpair.1) (n.unpair.2 : ℤ)

private lemma computable_decodeRatRaw : Computable decodeRatRaw :=
  computable_divInt.comp ((computable_decodeD ℤ).comp (Computable.fst.comp Computable.unpair))
    (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.unpair))

@[simp]
private lemma decodeRatRaw_encode (q : ℚ) :
    decodeRatRaw (@Encodable.encode ℚ Rat.instEncodable q) = q := by
  rw [← encodeRatRaw_eq_encode, decodeRatRaw, encodeRatRaw, Nat.unpair_pair, decodeD_encode]
  exact Rat.num_divInt_den q

private def encodeRatListRaw (qs : List ℚ) : ℕ :=
  Encodable.encode (qs.map encodeRatRaw)

private lemma encodeRatListRaw_eq_encode (qs : List ℚ) :
    encodeRatListRaw qs =
      @Encodable.encode (List ℚ) (@List.encodable ℚ Rat.instEncodable) qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [encodeRatListRaw, List.map_cons, Encodable.encode_list_cons,
      encodeRatRaw_eq_encode, Encodable.encode_nat] at ih ⊢
    rw [ih]

private lemma computable_encodeRatListRaw : Computable encodeRatListRaw :=
  Computable.encode.comp
    (Computable.list_map Computable.id (computable_encodeRatRaw.comp Computable.snd).to₂)

private def decodeRatListRaw (n : ℕ) : List ℚ :=
  (decodeD (List ℕ) n).map decodeRatRaw

private lemma computable_decodeRatListRaw : Computable decodeRatListRaw :=
  Computable.list_map (computable_decodeD (List ℕ))
    (computable_decodeRatRaw.comp Computable.snd).to₂

@[simp]
private lemma decodeRatListRaw_encode (qs : List ℚ) :
    decodeRatListRaw
      (@Encodable.encode (List ℚ) (@List.encodable ℚ Rat.instEncodable) qs) = qs := by
  rw [← encodeRatListRaw_eq_encode, decodeRatListRaw, encodeRatListRaw, decodeD_encode,
    List.map_map]
  simp [Function.comp_def, encodeRatRaw_eq_encode]

private def encodeQueryAddr (qn : List ℚ × ℕ) : ℕ :=
  2 * Nat.pair (encodeRatListRaw qn.1) qn.2 + 1

private lemma computable_encodeQueryAddr : Computable encodeQueryAddr :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec₂.natPair.to_comp.comp
        (computable_encodeRatListRaw.comp Computable.fst) Computable.snd))
    (Computable.const 1)

private lemma part_some_bind_pfun (f : ℕ → ℕ) (a : ℕ) :
    (Part.some a >>= (f : ℕ →. ℕ)) = Part.some (f a) :=
  Part.bind_some a (fun x ↦ Part.some (f x))

private lemma exists_code_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ O x,
      TauCeti.Oracle.Single.Code.eval O c x = Part.some (f x) := by
  obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.mp hf.partrec)
  exact ⟨c, fun O x ↦ by rw [hc O]; rfl⟩

private lemma exists_const_prefixComplexity_pairStrings (e : ℕ) :
    ∃ c : ℕ, ∀ w : List Bool, ∃ p : List Bool,
      p.length ≤ w.length + 2 * Nat.log 2 w.length + c ∧
        pairStrings (natAsString e) w ∈ univPrefixMachine p [] := by
  obtain ⟨c₁, hc₁⟩ := prefixComplexity_map_le
    (primrec_pairStrings.to_comp.comp ((Computable.const (natAsString e)).pair Computable.id))
  obtain ⟨c₂, hc₂⟩ := prefixComplexity_le_length_add_two_log
  refine ⟨c₁ + c₂, fun w ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ := exists_prog_prefixComplexity (pairStrings (natAsString e) w)
  have hlog : Nat.log2 w.length = Nat.log 2 w.length := Nat.log2_eq_log_two
  have hbd₁ := hc₁ w
  simp only [id_eq] at hbd₁
  have hbd₂ := hc₂ w
  rw [hlog] at hbd₂
  exact ⟨p, by omega, hp⟩

private lemma tendsto_two_zpow_neg_nat :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

private lemma eq_of_abs_sub_lt_two_zpow {a b : ℝ}
    (h : ∀ k : ℕ, |a - b| < (2 : ℝ) ^ (-(k : ℤ))) : a = b :=
  sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto tendsto_two_zpow_neg_nat (Filter.Eventually.of_forall fun k ↦ (h k).le)))

private lemma mem_eval_curried_code {O : ℕ →. ℕ} {cMain : TauCeti.Oracle.Single.Code}
    {w : List Bool} {k y : ℕ}
    (h : TauCeti.Oracle.Single.Code.eval O cMain (Nat.pair (Encodable.encode w) k) = Part.some y) :
    y ∈ ((Denumerable.ofNat TauCeti.Oracle.Single.Code (Encodable.encode cMain)).comp
      (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
        (TauCeti.Oracle.Single.Code.pair .left .right))).eval O k := by
  rw [Denumerable.ofNat_encode, TauCeti.Oracle.Single.Code.eval_comp]
  refine Part.mem_bind_iff.mpr ⟨Nat.pair (Encodable.encode w) k, ?_, ?_⟩
  · simp [TauCeti.Oracle.Single.Code.eval_pair, Seq.seq]
  · rw [h]
    exact Part.mem_some y

private lemma unique_of_rat_approx_eval {d : ℕ}
    {evalFn : (ℕ → (Fin d → ℚ)) → ℕ → Part ℕ} {f₁ f₂ : unitCube d → ℝ}
    (h₁ : ∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
      ∃ q : ℚ, Encodable.encode q ∈ evalFn φ k ∧ |(q : ℝ) - f₁ x| < (2 : ℝ) ^ (-(k : ℤ)))
    (h₂ : ∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
      ∃ q : ℚ, Encodable.encode q ∈ evalFn φ k ∧ |(q : ℝ) - f₂ x| < (2 : ℝ) ^ (-(k : ℤ))) :
    f₁ = f₂ := by
  funext x
  obtain ⟨φ, hφ⟩ := exists_isCubeRatOracle d x.1
  refine eq_of_abs_sub_lt_two_zpow fun k ↦ ?_
  obtain ⟨q₁, hmem₁, hlt₁⟩ := h₁ x φ hφ (k + 1)
  obtain ⟨q₂, hmem₂, hlt₂⟩ := h₂ x φ hφ (k + 1)
  have hq : q₁ = q₂ := Encodable.encode_injective (Part.mem_unique hmem₁ hmem₂)
  subst hq
  have htri : |f₁ x - f₂ x| ≤ |(q₁ : ℝ) - f₁ x| + |(q₁ : ℝ) - f₂ x| := by
    have := abs_sub_le (f₁ x) (q₁ : ℝ) (f₂ x)
    rwa [abs_sub_comm (f₁ x) (q₁ : ℝ)] at this
  have hdbl : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) + (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [← two_mul, ← zpow_one_add₀ (by norm_num)]
    congr 1
    omega
  linarith

end PrivateHelpers

/-! ### Oracle-Relative Cube Complexity -/

section OracleCubeComplexity

/-- Multiplexes a point approximation oracle `φ` on even indices and `O_f : List ℚ → ℕ → ℚ` on
odd indices into a single oracle `ℕ → ℕ`. -/
@[expose] def multiplexCubeOracle (d : ℕ) (φ : ℕ → (Fin d → ℚ))
    (O_f : List ℚ → ℕ → ℚ) : ℕ → ℕ :=
  fun idx ↦
    if idx % 2 = 0 then encodeCubeOracle d φ (idx / 2)
    else
      let p := (idx / 2).unpair
      Encodable.encode (O_f ((Encodable.decode (α := List ℚ) p.1).getD []) p.2)

/-- Definitional expansion of `Computability.multiplexCubeOracle`. -/
lemma multiplexCubeOracle_def (d : ℕ) (φ : ℕ → (Fin d → ℚ)) (O_f : List ℚ → ℕ → ℚ) :
    multiplexCubeOracle d φ O_f =
      fun idx ↦
        if idx % 2 = 0 then encodeCubeOracle d φ (idx / 2)
        else
          let p := (idx / 2).unpair
          Encodable.encode (O_f ((Encodable.decode (α := List ℚ) p.1).getD []) p.2) :=
  rfl

/-- Even-index evaluation of `Computability.multiplexCubeOracle` recovers `encodeCubeOracle`. -/
@[simp, grind =] lemma multiplexCubeOracle_two_mul (d : ℕ) (φ : ℕ → (Fin d → ℚ))
    (O_f : List ℚ → ℕ → ℚ) (n : ℕ) :
    multiplexCubeOracle d φ O_f (2 * n) = encodeCubeOracle d φ n := by
  simp [multiplexCubeOracle]

/-- Odd-index evaluation of `Computability.multiplexCubeOracle` decodes the rational query list
and returns the encoded oracle value `O_f qs m`. -/
@[simp, grind =] lemma multiplexCubeOracle_two_mul_add_one (d : ℕ) (φ : ℕ → (Fin d → ℚ))
    (O_f : List ℚ → ℕ → ℚ) (qs : List ℚ) (m : ℕ) :
    multiplexCubeOracle d φ O_f (2 * Nat.pair (Encodable.encode qs) m + 1) =
      Encodable.encode (O_f qs m) := by
  have hmod : (2 * Nat.pair (Encodable.encode qs) m + 1) % 2 = 1 := by omega
  have hdiv : (2 * Nat.pair (Encodable.encode qs) m + 1) / 2 =
      Nat.pair (Encodable.encode qs) m := by omega
  simp [multiplexCubeOracle, hmod, hdiv]

/-- Single-oracle program `c` computes `g : unitCube d → ℝ` relative to `O_f`. -/
@[expose] def ComputesCubeWithOracleCode (d : ℕ) (c : TauCeti.Oracle.Single.Code)
    (O_f : List ℚ → ℕ → ℚ) (g : unitCube d → ℝ) : Prop :=
  ∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
    ∃ q : ℚ, Encodable.encode q ∈ c.eval (multiplexCubeOracle d φ O_f) k ∧
      |(q : ℝ) - g x| < (2 : ℝ) ^ (-(k : ℤ))

/-- Definitional equality for `Computability.ComputesCubeWithOracleCode`. -/
lemma computesCubeWithOracleCode_def (d : ℕ) (c : TauCeti.Oracle.Single.Code)
    (O_f : List ℚ → ℕ → ℚ) (g : unitCube d → ℝ) :
    ComputesCubeWithOracleCode d c O_f g =
      (∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
        ∃ q : ℚ, Encodable.encode q ∈ c.eval (multiplexCubeOracle d φ O_f) k ∧
          |(q : ℝ) - g x| < (2 : ℝ) ^ (-(k : ℤ))) :=
  rfl

/-- Characterization of `Computability.ComputesCubeWithOracleCode` by rational approximation
outputs on `multiplexCubeOracle d φ O_f`. -/
@[simp, grind =]
lemma computesCubeWithOracleCode_iff {d : ℕ} {c : TauCeti.Oracle.Single.Code}
    {O_f : List ℚ → ℕ → ℚ} {g : unitCube d → ℝ} :
    ComputesCubeWithOracleCode d c O_f g ↔
      ∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 → ∀ k : ℕ,
        ∃ q : ℚ, Encodable.encode q ∈ c.eval (multiplexCubeOracle d φ O_f) k ∧
          |(q : ℝ) - g x| < (2 : ℝ) ^ (-(k : ℤ)) :=
  Iff.rfl

/-- At most one function `g : unitCube d → ℝ` is computed by a given code `c` relative to
`O_f`. -/
theorem computesCubeWithOracleCode_unique {d : ℕ} {c : TauCeti.Oracle.Single.Code}
    {O_f : List ℚ → ℕ → ℚ} {g₁ g₂ : unitCube d → ℝ}
    (h₁ : ComputesCubeWithOracleCode d c O_f g₁)
    (h₂ : ComputesCubeWithOracleCode d c O_f g₂) : g₁ = g₂ :=
  unique_of_rat_approx_eval h₁ h₂

/-- Program `p` computes `g : unitCube d → ℝ` relative to `O_f` on `U`. -/
@[expose] def OracleType2ComputesCubeOn (U : List Bool → List Bool →. List Bool)
    (O_f : List ℚ → ℕ → ℚ) (d : ℕ) (p : List Bool) (g : unitCube d → ℝ) : Prop :=
  ∃ (e : ℕ) (w : List Bool),
    pairStrings (natAsString e) w ∈ U p [] ∧
      ComputesCubeWithOracleCode d
        ((Denumerable.ofNat TauCeti.Oracle.Single.Code e).comp
          (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
            (TauCeti.Oracle.Single.Code.pair .left .right))) O_f g

/-- Definitional equality for `Computability.OracleType2ComputesCubeOn`. -/
lemma oracleType2ComputesCubeOn_def (U : List Bool → List Bool →. List Bool)
    (O_f : List ℚ → ℕ → ℚ) (d : ℕ) (p : List Bool) (g : unitCube d → ℝ) :
    OracleType2ComputesCubeOn U O_f d p g =
      (∃ (e : ℕ) (w : List Bool),
        pairStrings (natAsString e) w ∈ U p [] ∧
          ComputesCubeWithOracleCode d
            ((Denumerable.ofNat TauCeti.Oracle.Single.Code e).comp
              (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
                (TauCeti.Oracle.Single.Code.pair .left .right))) O_f g) :=
  rfl

/-- Characterization of `Computability.OracleType2ComputesCubeOn` via self-delimiting `(e, w)`
pair outputs of `U p []`. -/
@[simp, grind =]
lemma oracleType2ComputesCubeOn_iff {U : List Bool → List Bool →. List Bool}
    {O_f : List ℚ → ℕ → ℚ} {d : ℕ} {p : List Bool} {g : unitCube d → ℝ} :
    OracleType2ComputesCubeOn U O_f d p g ↔
      ∃ (e : ℕ) (w : List Bool),
        pairStrings (natAsString e) w ∈ U p [] ∧
          ComputesCubeWithOracleCode d
            ((Denumerable.ofNat TauCeti.Oracle.Single.Code e).comp
              (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
                (TauCeti.Oracle.Single.Code.pair .left .right))) O_f g :=
  Iff.rfl

/-- Every halting program `p` on `U` determines at most one function `g : unitCube d → ℝ`
relative to `O_f`. -/
theorem oracleType2ComputesCubeOn_unique {U : List Bool → List Bool →. List Bool}
    {O_f : List ℚ → ℕ → ℚ} {d : ℕ} {p : List Bool} {g₁ g₂ : unitCube d → ℝ}
    (h₁ : OracleType2ComputesCubeOn U O_f d p g₁)
    (h₂ : OracleType2ComputesCubeOn U O_f d p g₂) : g₁ = g₂ := by
  obtain ⟨e₁, w₁, hm₁, hc₁⟩ := h₁
  obtain ⟨e₂, w₂, hm₂, hc₂⟩ := h₂
  have hpair := pairStrings_inj.mp (Part.mem_unique hm₁ hm₂)
  have he : e₁ = e₂ := natAsString_injective hpair.1
  have hw : w₁ = w₂ := hpair.2
  subst he
  subst hw
  exact computesCubeWithOracleCode_unique hc₁ hc₂

/-- Oracle-relative Type-2 prefix-free complexity of `g` relative to `O_f` and `U`. -/
@[expose] noncomputable def oracleCubeComplexityWRT (U : List Bool → List Bool →. List Bool)
    (O_f : List ℚ → ℕ → ℚ) (d : ℕ) (g : unitCube d → ℝ) : ℕ∞ :=
  ⨅ (p : List Bool) (_ : OracleType2ComputesCubeOn U O_f d p g), (p.length : ℕ∞)

/-- Oracle-relative Type-2 prefix-free complexity of `g` relative to `O_f` on
`Computability.univPrefixMachine`. -/
@[expose] noncomputable def oracleCubeComplexity (O_f : List ℚ → ℕ → ℚ) (d : ℕ)
    (g : unitCube d → ℝ) : ℕ∞ :=
  oracleCubeComplexityWRT univPrefixMachine O_f d g

/-- Definitional equality for `Computability.oracleCubeComplexityWRT`. -/
lemma oracleCubeComplexityWRT_def (U : List Bool → List Bool →. List Bool)
    (O_f : List ℚ → ℕ → ℚ) (d : ℕ) (g : unitCube d → ℝ) :
    oracleCubeComplexityWRT U O_f d g =
      ⨅ (p : List Bool) (_ : OracleType2ComputesCubeOn U O_f d p g), (p.length : ℕ∞) :=
  rfl

/-- Definitional equality relating `Computability.oracleCubeComplexity` to
`Computability.oracleCubeComplexityWRT univPrefixMachine`. -/
lemma oracleCubeComplexity_def (O_f : List ℚ → ℕ → ℚ) (d : ℕ) (g : unitCube d → ℝ) :
    oracleCubeComplexity O_f d g = oracleCubeComplexityWRT univPrefixMachine O_f d g :=
  rfl

/-- Any witnessing program `p` for `OracleType2ComputesCubeOn U O_f d p g` bounds
`oracleCubeComplexityWRT U O_f d g` from above by `p.length`. -/
lemma oracleCubeComplexityWRT_le_of_oracleType2ComputesCubeOn
    {U : List Bool → List Bool →. List Bool} {O_f : List ℚ → ℕ → ℚ}
    {d : ℕ} {p : List Bool} {g : unitCube d → ℝ}
    (hp : OracleType2ComputesCubeOn U O_f d p g) :
    oracleCubeComplexityWRT U O_f d g ≤ p.length :=
  progComplexityOf_le hp

/-- Any witnessing program `p` on `univPrefixMachine` bounds `oracleCubeComplexity O_f d g`
from above by `p.length`. -/
lemma oracleCubeComplexity_le_of_oracleType2ComputesCubeOn
    {O_f : List ℚ → ℕ → ℚ} {d : ℕ} {p : List Bool} {g : unitCube d → ℝ}
    (hp : OracleType2ComputesCubeOn univPrefixMachine O_f d p g) :
    oracleCubeComplexity O_f d g ≤ p.length :=
  progComplexityOf_le hp

/-- Finite upper bound characterization `oracleCubeComplexityWRT U O_f d g ≤ k`. -/
lemma oracleCubeComplexityWRT_le_iff {U : List Bool → List Bool →. List Bool}
    {O_f : List ℚ → ℕ → ℚ} {d : ℕ} {g : unitCube d → ℝ} {k : ℕ} :
    oracleCubeComplexityWRT U O_f d g ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧ OracleType2ComputesCubeOn U O_f d p g :=
  progComplexityOf_le_iff

/-- Finite upper bound characterization `oracleCubeComplexity O_f d g ≤ k`. -/
lemma oracleCubeComplexity_le_iff {O_f : List ℚ → ℕ → ℚ} {d : ℕ} {g : unitCube d → ℝ} {k : ℕ} :
    oracleCubeComplexity O_f d g ≤ k ↔
      ∃ p : List Bool, p.length ≤ k ∧ OracleType2ComputesCubeOn univPrefixMachine O_f d p g :=
  progComplexityOf_le_iff

/-- Attainment of a minimal-length oracle program whenever `oracleCubeComplexity O_f d g < ⊤`. -/
lemma exists_prog_oracleCubeComplexity_lt_top {O_f : List ℚ → ℕ → ℚ} {d : ℕ} {g : unitCube d → ℝ}
    (h : oracleCubeComplexity O_f d g < ⊤) :
    ∃ p : List Bool, (p.length : ℕ∞) = oracleCubeComplexity O_f d g ∧
      OracleType2ComputesCubeOn univPrefixMachine O_f d p g :=
  exists_prog_of_progComplexityOf_lt_top h

/-- Machine invariance of oracle-relativized Type-2 cube complexity across universal prefix-free
machines `U₁` and `U₂`, with a constant independent of `O_f`, `d`, and `g`. -/
theorem oracleCubeComplexityWRT_invariance {U₁ U₂ : List Bool → List Bool →. List Bool}
    (hU₁ : IsUniversalPrefixMachine U₁) (hU₂ : IsUniversalPrefixMachine U₂) :
    ∃ c : ℕ, ∀ (O_f : List ℚ → ℕ → ℚ) (d : ℕ) (g : unitCube d → ℝ),
      oracleCubeComplexityWRT U₁ O_f d g ≤ oracleCubeComplexityWRT U₂ O_f d g + c := by
  obtain ⟨c, hc⟩ := hU₁.2 U₂ hU₂.1
  refine ⟨c, fun O_f d g ↦ progComplexityOf_le_add_of_sim fun p hp ↦ ?_⟩
  obtain ⟨q, hqlen, hq⟩ := hc p
  obtain ⟨e, w, hm, hcomp⟩ := hp
  exact ⟨q, hqlen, e, w, hq [] _ hm, hcomp⟩

/-- Oracle access does not increase Type-2 prefix-free cube complexity beyond an additive
constant: `oracleCubeComplexity O_f d g ≤ type2CubeComplexity d g + c`. -/
theorem oracleCubeComplexity_le_type2CubeComplexity :
    ∃ c : ℕ, ∀ (O_f : List ℚ → ℕ → ℚ) (d : ℕ) (g : unitCube d → ℝ),
      oracleCubeComplexity O_f d g ≤ type2CubeComplexity d g + c := by
  -- Step 1: Compile a single-oracle stub `qEven` reading even indices `2 * n` of the multiplex.
  obtain ⟨cDbl, hcDbl⟩ := exists_code_of_computable
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
  let qEven : TauCeti.Oracle.Single.Code := .comp .oracle cDbl
  let liftCode : ℕ → ℕ := fun e ↦
    Encodable.encode
      (PaperLib.Oracle.Single.Code.substOracle (Denumerable.ofNat TauCeti.Oracle.Single.Code e)
        qEven)
  have hlift : Computable liftCode :=
    Computable.encode.comp (PaperLib.Oracle.Single.Code.primrec₂_substOracle.to_comp.comp
      ((Computable.ofNat TauCeti.Oracle.Single.Code).comp Computable.id)
      (Computable.const qEven))
  -- Step 2: Translate self-delimiting pairs `⟨0^e 1, w⟩` to `⟨0^(liftCode e) 1, w⟩`.
  let tr : List Bool → List Bool := fun y ↦
    match decodeWithIndex y with
    | none => y
    | some (e, z) => pairStrings (natAsString (liftCode e)) (z.drop e)
  have htr : Computable tr := by
    have hd := primrec_decodeWithIndex.to_comp
    have hg := Computable.option_getD hd (Computable.const (0, []))
    refine (Computable.cond (Primrec.option_isSome.to_comp.comp hd)
      (primrec_pairStrings.to_comp.comp
        ((primrec_natAsString.to_comp.comp (hlift.comp (Computable.fst.comp hg))).pair
          (Primrec.list_drop.to_comp.comp (Computable.fst.comp hg) (Computable.snd.comp hg))))
      Computable.id).of_eq fun y ↦ ?_
    dsimp only [tr]
    rcases decodeWithIndex y with _ | ⟨e, z⟩ <;> simp
  obtain ⟨c, hc⟩ := prefixComplexity_map_le htr
  -- Step 3: Lift any un-relativized Type-2 program `p` via `substOracle qEven`.
  refine ⟨c, fun O_f d g ↦ progComplexityOf_le_add_of_sim fun p hp ↦ ?_⟩
  obtain ⟨e, w, hm, hcomp⟩ := hp
  have htr_eq : tr (pairStrings (natAsString e) w) = pairStrings (natAsString (liftCode e)) w := by
    have hd : decodeWithIndex (pairStrings (natAsString e) w) = some (e, natAsString e ++ w) := by
      rw [pairStrings_def, length_natAsString, decodeWithIndex_encodeWithIndex]
    simp only [tr, hd]
    rw [List.drop_left' (length_natAsString e)]
  obtain ⟨p', hp'len, hp'⟩ :=
    exists_prog_prefixComplexity (pairStrings (natAsString (liftCode e)) w)
  have hle_len : p'.length ≤ p.length + c := by
    have h1 := hc (pairStrings (natAsString e) w)
    rw [htr_eq, ← hp'len] at h1
    exact h1.trans (Nat.add_le_add_right (prefixComplexity_le hm) c)
  refine ⟨p', hle_len, liftCode e, w, hp', fun x φ hφ k ↦ ?_⟩
  obtain ⟨q, hqmem, hqlt⟩ := hcomp x φ hφ k
  refine ⟨q, ?_, hqlt⟩
  have heq_code :
      (Denumerable.ofNat TauCeti.Oracle.Single.Code (liftCode e)).comp
        (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
          (TauCeti.Oracle.Single.Code.pair .left .right)) =
      PaperLib.Oracle.Single.Code.substOracle
        ((Denumerable.ofNat TauCeti.Oracle.Single.Code e).comp
          (TauCeti.Oracle.Single.Code.pair (constCode (Encodable.encode w))
            (TauCeti.Oracle.Single.Code.pair .left .right))) qEven := by
    simp only [liftCode, Denumerable.ofNat_encode,
      PaperLib.Oracle.Single.Code.substOracle_comp,
      PaperLib.Oracle.Single.Code.substOracle_pair,
      PaperLib.Oracle.Single.Code.substOracle_left,
      PaperLib.Oracle.Single.Code.substOracle_right]
    rw [(isQueryFree_constCode _).substOracle_eq_left]
  rw [heq_code, PaperLib.Oracle.Single.Code.eval_substOracle]
  have horc : TauCeti.Oracle.Single.Code.eval (multiplexCubeOracle d φ O_f : ℕ →. ℕ) qEven =
      (encodeCubeOracle d φ : ℕ →. ℕ) := by
    funext n
    dsimp only [qEven]
    rw [TauCeti.Oracle.Single.Code.eval_comp, hcDbl,
      TauCeti.Oracle.Single.Code.eval_oracle, part_some_bind_pfun]
    exact congr_arg Part.some (multiplexCubeOracle_two_mul d φ O_f n)
  rwa [horc]

/-- Every sublevel set `{g : unitCube d → ℝ | oracleCubeComplexity O_f d g ≤ k}` is finite. -/
theorem finite_oracleCubeComplexity_le (O_f : List ℚ → ℕ → ℚ) (d k : ℕ) :
    {g : unitCube d → ℝ | oracleCubeComplexity O_f d g ≤ k}.Finite :=
  (finite_and_natCard_sublevel {g : unitCube d → ℝ | oracleCubeComplexity O_f d g ≤ k} k
    (P := fun g p ↦ OracleType2ComputesCubeOn univPrefixMachine O_f d p g)
    (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom [])
    (fun _ hf ↦ progComplexityOf_le_iff.mp hf)
    (fun _ _ ⟨_, _, hm, _⟩ ↦ Set.mem_ofPred_eq.mpr hm.fst)
    (fun _ _ _ h₁ h₂ ↦ oracleType2ComputesCubeOn_unique h₁ h₂)).1

/-- The `k`-sublevel set of `oracleCubeComplexity O_f d` has cardinality at most `2 ^ k`. -/
theorem natCard_oracleCubeComplexity_le (O_f : List ℚ → ℕ → ℚ) (d k : ℕ) :
    Nat.card {g : unitCube d → ℝ | oracleCubeComplexity O_f d g ≤ k} ≤ 2 ^ k :=
  (finite_and_natCard_sublevel {g : unitCube d → ℝ | oracleCubeComplexity O_f d g ≤ k} k
    (P := fun g p ↦ OracleType2ComputesCubeOn univPrefixMachine O_f d p g)
    (isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom [])
    (fun _ hf ↦ progComplexityOf_le_iff.mp hf)
    (fun _ _ ⟨_, _, hm, _⟩ ↦ Set.mem_ofPred_eq.mpr hm.fst)
    (fun _ _ _ h₁ h₂ ↦ oracleType2ComputesCubeOn_unique h₁ h₂)).2

/-- The `k`-sublevel set of `oracleCubeComplexity O_f d` has cardinality at most
`2 ^ (k + 1) - 1`. -/
theorem natCard_oracleCubeComplexity_le_two_pow_succ_sub_one
    (O_f : List ℚ → ℕ → ℚ) (d k : ℕ) :
    Nat.card {g : unitCube d → ℝ | oracleCubeComplexity O_f d g ≤ k} ≤ 2 ^ (k + 1) - 1 :=
  (natCard_oracleCubeComplexity_le O_f d k).trans (two_pow_le_two_pow_succ_sub_one k)

private lemma exists_code_map_oracle :
    ∃ cMap : TauCeti.Oracle.Single.Code, ∀ (O : ℕ → ℕ) (L : List ℕ),
      TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) cMap (Encodable.encode L) =
        Part.some (Encodable.encode (L.map O)) := by
  -- Step 1: Compile base, list-lookup, append, and list-length helpers.
  let cBase : TauCeti.Oracle.Single.Code := constCode (Encodable.encode ([] : List ℕ))
  obtain ⟨cGet, hcGet⟩ := exists_code_of_computable
    ((Primrec.list_getD (0 : ℕ)).to_comp.comp
      ((computable_decodeD (List ℕ)).comp (Computable.fst.comp Computable.unpair))
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))
  obtain ⟨cApp, hcApp⟩ := exists_code_of_computable
    (Computable.encode.comp (Computable.list_append.comp
      ((computable_decodeD (List ℕ)).comp (Computable.fst.comp Computable.unpair))
      (Computable.list_cons.comp (Computable.snd.comp Computable.unpair) (Computable.const []))))
  obtain ⟨cLen, hcLen⟩ := exists_code_of_computable
    (Computable.list_length.comp (computable_decodeD (List ℕ)))
  let cLoop : TauCeti.Oracle.Single.Code :=
    .prec cBase (.comp cApp (.pair (.comp .right .right) (.comp .oracle cGet)))
  refine ⟨.comp cLoop (.pair (.pair .left .right) cLen), fun O L ↦ ?_⟩
  -- Step 2: Prove the primitive-recursion invariant over prefixes `L.take k`.
  have hloop : ∀ k ≤ L.length,
      TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) cLoop (Nat.pair (Encodable.encode L) k) =
        Part.some (Encodable.encode ((L.take k).map O)) := by
    intro k hk
    induction k with
    | zero => simp [cLoop, cBase]
    | succ k ih =>
      rw [TauCeti.Oracle.Single.Code.eval_prec_succ, ih (by omega)]
      refine Part.bind_eq_some_iff.mpr ⟨Encodable.encode ((L.take k).map O), rfl, ?_⟩
      have horcGet : TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) (.comp .oracle cGet)
          (Nat.pair (Encodable.encode L) (Nat.pair k (Encodable.encode ((L.take k).map O)))) =
          Part.some (O L[k]) := by
        rw [TauCeti.Oracle.Single.Code.eval_comp, hcGet,
          TauCeti.Oracle.Single.Code.eval_oracle, part_some_bind_pfun]
        simp only [Nat.unpair_pair, decodeD_encode, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hk, Option.getD_some]
      have hright : TauCeti.Oracle.Single.Code.eval (O : ℕ →. ℕ) .right =
          fun n ↦ Part.some n.unpair.2 :=
        funext fun n ↦ TauCeti.Oracle.Single.Code.eval_right n
      rw [TauCeti.Oracle.Single.Code.eval_comp]
      refine Part.bind_eq_some_iff.mpr
        ⟨Nat.pair (Encodable.encode ((L.take k).map O)) (O L[k]), ?_, ?_⟩
      · simp [-List.map_take, TauCeti.Oracle.Single.Code.eval_pair, Seq.seq, horcGet, hright]
      · rw [hcApp]
        simp only [Nat.unpair_pair, decodeD_encode, List.take_succ_eq_append_getElem hk,
          List.map_append, List.map_singleton]
  -- Step 3: Instantiate `cLoop` at `k = L.length`.
  rw [TauCeti.Oracle.Single.Code.eval_comp]
  refine Part.bind_eq_some_iff.mpr ⟨Nat.pair (Encodable.encode L) L.length, ?_, ?_⟩
  · simp [TauCeti.Oracle.Single.Code.eval_pair, Seq.seq, hcLen]
  · simpa using hloop L.length le_rfl

/-- Parametric oracle-evaluator upper bound for oracle-relative cube complexity. -/
theorem exists_const_oracleCubeComplexity_le_of_oracle_eval
    {step : List Bool → ℕ → ℕ}
    {queries : List Bool → List ℚ → ℕ → List (List ℚ × ℕ)}
    {eval : List Bool → List ℚ → List ℚ → ℕ → ℚ}
    (hstep : Computable₂ step)
    (hqueries : Computable (fun p : List Bool × List ℚ × ℕ ↦ queries p.1 p.2.1 p.2.2))
    (heval : Computable
      (fun p : List Bool × List ℚ × List ℚ × ℕ ↦ eval p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    ∃ c : ℕ, ∀ (d : ℕ) (O_f : List ℚ → ℕ → ℚ) (w : List Bool) (g : unitCube d → ℝ),
      (∀ (x : unitCube d) (φ : ℕ → (Fin d → ℚ)), IsCubeRatOracle d φ x.1 →
        ∀ k : ℕ,
          |((eval w (List.ofFn (φ (step w k)))
              ((queries w (List.ofFn (φ (step w k))) k).map fun qn ↦ O_f qn.1 qn.2) k : ℚ) : ℝ) -
            g x| < (2 : ℝ) ^ (-(k : ℤ))) →
      oracleCubeComplexity O_f d g ≤ w.length + 2 * Nat.log 2 w.length + c := by
  -- Step 1: Compile single-oracle subprograms for point queries, value addresses, and evaluation.
  let unp₁ := Computable.fst.comp Computable.unpair
  let unp₂ := Computable.snd.comp Computable.unpair
  obtain ⟨cMap, hcMap⟩ := exists_code_map_oracle
  obtain ⟨cEvenStep, hcEvenStep⟩ := exists_code_of_computable
    (Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (hstep.comp ((computable_decodeD (List Bool)).comp unp₁) unp₂))
  let addrsOf : List Bool × List ℚ × ℕ → List ℕ := fun p ↦
    (queries p.1 p.2.1 p.2.2).map encodeQueryAddr
  have haddrsOf : Computable addrsOf :=
    Computable.list_map hqueries (computable_encodeQueryAddr.comp Computable.snd).to₂
  obtain ⟨cAddrs, hcAddrs⟩ := exists_code_of_computable
    (Computable.encode.comp (haddrsOf.comp
      (((computable_decodeD (List Bool)).comp (unp₁.comp unp₁)).pair
        ((computable_decodeRatListRaw.comp unp₂).pair (unp₂.comp unp₁)))))
  let outNat : ℕ → ℕ := fun n ↦
    encodeRatRaw (eval
      (decodeD (List Bool) n.unpair.1.unpair.1)
      (decodeRatListRaw n.unpair.2.unpair.1)
      (decodeRatListRaw n.unpair.2.unpair.2)
      n.unpair.1.unpair.2)
  obtain ⟨cOut, hcOut⟩ := exists_code_of_computable
    ((computable_encodeRatRaw.comp (heval.comp
      (((computable_decodeD (List Bool)).comp (unp₁.comp unp₁)).pair
        ((computable_decodeRatListRaw.comp (unp₁.comp unp₂)).pair
          ((computable_decodeRatListRaw.comp (unp₂.comp unp₂)).pair
            (unp₂.comp unp₁)))))).of_eq
      fun _ ↦ by dsimp only [outNat])
  -- Step 2: Assemble `cMain` and obtain a prefix-free program for `(e, w)` on `univPrefixMachine`.
  let cId : TauCeti.Oracle.Single.Code := .pair .left .right
  let cMain : TauCeti.Oracle.Single.Code :=
    .comp cOut (.pair cId (.pair (.comp .oracle cEvenStep) (.comp cMap (.comp cAddrs
      (.pair cId (.comp .oracle cEvenStep))))))
  let e : ℕ := Encodable.encode cMain
  obtain ⟨c, hc⟩ := exists_const_prefixComplexity_pairStrings e
  refine ⟨c, fun d O_f w g happrox ↦ ?_⟩
  obtain ⟨p, hplen, hp⟩ := hc w
  -- Step 3: Verify `cMain` simulates `eval` against `multiplexCubeOracle d φ O_f`.
  have horc : OracleType2ComputesCubeOn univPrefixMachine O_f d p g := by
    refine ⟨e, w, hp, fun x φ hφ k ↦ ?_⟩
    let qs := List.ofFn (φ (step w k))
    let ans := (queries w qs k).map fun qn ↦ O_f qn.1 qn.2
    refine ⟨eval w qs ans k, mem_eval_curried_code ?_, happrox x φ hφ k⟩
    let m := Nat.pair (Encodable.encode w) k
    have hcId : ∀ O' : ℕ →. ℕ, TauCeti.Oracle.Single.Code.eval O' cId m = Part.some m :=
      fun O' ↦ by simp [cId, m, TauCeti.Oracle.Single.Code.eval_pair, Seq.seq]
    have horc_even : TauCeti.Oracle.Single.Code.eval (multiplexCubeOracle d φ O_f : ℕ →. ℕ)
        (.comp .oracle cEvenStep) m = Part.some (Encodable.encode qs) := by
      rw [TauCeti.Oracle.Single.Code.eval_comp, hcEvenStep,
        TauCeti.Oracle.Single.Code.eval_oracle, part_some_bind_pfun]
      simp only [m, Nat.unpair_pair, decodeD_encode]
      exact congr_arg Part.some (multiplexCubeOracle_two_mul d φ O_f (step w k))
    have hmap_eval : TauCeti.Oracle.Single.Code.eval (multiplexCubeOracle d φ O_f : ℕ →. ℕ)
        (.comp cMap (.comp cAddrs (.pair cId (.comp .oracle cEvenStep)))) m =
        Part.some (Encodable.encode (ans.map Encodable.encode)) := by
      rw [TauCeti.Oracle.Single.Code.eval_comp]
      refine Part.bind_eq_some_iff.mpr ⟨Encodable.encode (addrsOf (w, qs, k)), ?_, ?_⟩
      · rw [TauCeti.Oracle.Single.Code.eval_comp]
        refine Part.bind_eq_some_iff.mpr ⟨Nat.pair m (Encodable.encode qs), ?_, ?_⟩
        · simp [TauCeti.Oracle.Single.Code.eval_pair, Seq.seq, hcId, horc_even]
        · rw [hcAddrs]
          simp [m, decodeRatListRaw_encode]
      · rw [hcMap]
        congr 2
        simp only [addrsOf, ans, List.map_map]
        refine List.map_congr_left fun qn _ ↦ ?_
        dsimp only [Function.comp_def, encodeQueryAddr]
        rw [encodeRatListRaw_eq_encode]
        exact multiplexCubeOracle_two_mul_add_one d φ O_f qn.1 qn.2
    dsimp only [cMain]
    rw [TauCeti.Oracle.Single.Code.eval_comp]
    refine Part.bind_eq_some_iff.mpr
      ⟨Nat.pair m (Nat.pair (Encodable.encode qs) (Encodable.encode (ans.map Encodable.encode))),
        ?_, ?_⟩
    · have hm : Nat.pair (Encodable.encode w) k = m := rfl
      rw [hm, TauCeti.Oracle.Single.Code.eval_pair, TauCeti.Oracle.Single.Code.eval_pair]
      simp [Seq.seq, horc_even, hmap_eval]
    · rw [hcOut]
      have hdec_ans :
          decodeRatListRaw (Encodable.encode (ans.map (Encodable.encode : ℚ → ℕ))) = ans := by
        simp [decodeRatListRaw, Function.comp_def]
      simp only [m, Nat.unpair_pair, decodeD_encode, decodeRatListRaw_encode, hdec_ans,
        encodeRatRaw_eq_encode]
  exact (oracleCubeComplexity_le_of_oracleType2ComputesCubeOn horc).trans (Nat.cast_le.mpr hplen)

/-- Clamps a list of rationals `qs : List ℚ` coordinatewise to `[0, 1]^d`. -/
@[expose] def toUnitCubePoint (d : ℕ) (qs : List ℚ) : unitCube d :=
  ⟨WithLp.toLp 2 (fun i : Fin d ↦ ((max (0 : ℚ) (min 1 (qs.getD i.1 0)) : ℚ) : ℝ)),
    fun i ↦ by
      simp only [Set.mem_Icc]
      exact ⟨by exact_mod_cast le_max_left (0 : ℚ) _,
        by exact_mod_cast max_le zero_le_one (min_le_left 1 _)⟩⟩

/-- Definitional equality for the underlying Euclidean vector of
`Computability.toUnitCubePoint`. -/
lemma toUnitCubePoint_def (d : ℕ) (qs : List ℚ) :
    (toUnitCubePoint d qs).1 =
      WithLp.toLp 2 (fun i : Fin d ↦ ((max (0 : ℚ) (min 1 (qs.getD i.1 0)) : ℚ) : ℝ)) :=
  rfl

/-- Coordinate evaluation of `Computability.toUnitCubePoint`. -/
@[simp]
lemma toUnitCubePoint_apply (d : ℕ) (qs : List ℚ) (i : Fin d) :
    (toUnitCubePoint d qs).1 i = ((max (0 : ℚ) (min 1 (qs.getD i.1 0)) : ℚ) : ℝ) :=
  rfl

/-- `O_f : List ℚ → ℕ → ℚ` is a rational value oracle for `f : unitCube d → ℝ`. -/
@[expose] def IsCubeValOracle (d : ℕ) (O_f : List ℚ → ℕ → ℚ) (f : unitCube d → ℝ) : Prop :=
  ∀ (qs : List ℚ) (n : ℕ),
    |((O_f qs n : ℚ) : ℝ) - f (toUnitCubePoint d qs)| < (2 : ℝ) ^ (-(n : ℤ))

/-- Definitional equality for `Computability.IsCubeValOracle`. -/
lemma isCubeValOracle_def (d : ℕ) (O_f : List ℚ → ℕ → ℚ) (f : unitCube d → ℝ) :
    IsCubeValOracle d O_f f =
      (∀ (qs : List ℚ) (n : ℕ),
        |((O_f qs n : ℚ) : ℝ) - f (toUnitCubePoint d qs)| < (2 : ℝ) ^ (-(n : ℤ))) :=
  rfl

/-- Characterization of `Computability.IsCubeValOracle` by `2 ^ (-n)` approximation error at
every clamped rational query point. -/
@[simp]
lemma isCubeValOracle_iff {d : ℕ} {O_f : List ℚ → ℕ → ℚ} {f : unitCube d → ℝ} :
    IsCubeValOracle d O_f f ↔
      ∀ (qs : List ℚ) (n : ℕ),
        |((O_f qs n : ℚ) : ℝ) - f (toUnitCubePoint d qs)| < (2 : ℝ) ^ (-(n : ℤ)) :=
  Iff.rfl

/-- Every real-valued function `f : unitCube d → ℝ` admits a rational value oracle. -/
theorem exists_isCubeValOracle (d : ℕ) (f : unitCube d → ℝ) :
    ∃ O_f : List ℚ → ℕ → ℚ, IsCubeValOracle d O_f f := by
  classical
  have hex : ∀ qs : List ℚ, ∃ ψ : ℕ → ℚ,
      ∀ n : ℕ, |(ψ n : ℝ) - f (toUnitCubePoint d qs)| < (2 : ℝ) ^ (-(n : ℤ)) := by
    intro qs
    obtain ⟨ψ, hψ⟩ := exists_isDyadicOracle (f (toUnitCubePoint d qs))
    exact ⟨ψ, (isDyadicOracle_iff.mp hψ).2⟩
  exact ⟨fun qs n ↦ Classical.choose (hex qs) n, fun qs n ↦ Classical.choose_spec (hex qs) n⟩

/-- Separation witness: there exist `f : unitCube 1 → ℝ` and `O_f` such that
`oracleCubeComplexity O_f 1 f < ⊤` while `type2CubeComplexity 1 f = ⊤`. -/
theorem exists_oracleCubeComplexity_lt_top_and_type2CubeComplexity_eq_top :
    ∃ (f : unitCube 1 → ℝ) (O_f : List ℚ → ℕ → ℚ),
      IsCubeValOracle 1 O_f f ∧
        oracleCubeComplexity O_f 1 f < ⊤ ∧ type2CubeComplexity 1 f = ⊤ := by
  -- Step 1: Choose a non-computable real `r` and take the constant function `f ≡ r` with `O_f`.
  obtain ⟨r, hr⟩ := exists_not_isOracleComputableReal
  let f : unitCube 1 → ℝ := fun _ ↦ r
  obtain ⟨O_f, hOf⟩ := exists_isCubeValOracle 1 f
  refine ⟨f, O_f, hOf, ?_, ?_⟩
  · -- Step 2: Query `O_f` once at precision `k + 1` to obtain `oracleCubeComplexity O_f 1 f < ⊤`.
    obtain ⟨c, hc⟩ := exists_const_oracleCubeComplexity_le_of_oracle_eval
      (step := fun _ k ↦ k) (queries := fun _ qs k ↦ [(qs, k + 1)])
      (eval := fun _ _ ans _ ↦ ans.getD 0 0)
      (Computable.snd.to₂)
      (Computable.list_cons.comp
        ((Computable.fst.comp Computable.snd).pair
          (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (Computable.const 1)))
        (Computable.const []))
      ((Primrec.list_getD (0 : ℚ)).to_comp.comp
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.id)))
        (Computable.const 0))
    have hbd := hc 1 O_f [] f fun x φ _ k ↦ by
      have h1 := hOf (List.ofFn (φ k)) (k + 1)
      have h2 : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(k : ℤ)) :=
        zpow_lt_zpow_right₀ (by norm_num) (by omega)
      simpa [f] using h1.trans h2
    exact hbd.trans_lt (ENat.natCast_lt_top _)
  · -- Step 3: Any un-relativized Type-2 code for `f` evaluated at `0` computes `r`, contradiction.
    by_contra hne
    obtain ⟨c, hc⟩ := type2CubeComplexity_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne)
    let x₀ : unitCube 1 := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
    let φ₀ : ℕ → (Fin 1 → ℚ) := fun _ _ ↦ 0
    have hφ₀ : IsCubeRatOracle 1 φ₀ x₀.1 := fun n ↦ by
      have : x₀.1 - toEuclideanRat 1 (φ₀ n) = 0 := by
        ext i
        fin_cases i
        simp [x₀, φ₀]
      rw [this, norm_zero]
      positivity
    let cConst : TauCeti.Oracle.Single.Code := constCode (Encodable.encode ([0] : List ℚ))
    let cSub : TauCeti.Oracle.Single.Code := PaperLib.Oracle.Single.Code.substOracle c cConst
    let O₀ : ℕ →. ℕ := fun _ ↦ Part.none
    have hqf : PaperLib.Oracle.Single.Code.IsQueryFree cSub :=
      PaperLib.Oracle.Single.Code.isQueryFree_substOracle_iff.mpr
        (Or.inr (isQueryFree_constCode _))
    have hpart : Partrec (TauCeti.Oracle.Single.Code.eval O₀ cSub) :=
      Partrec.nat_iff.mpr (hqf.partrec_eval O₀)
    have heqO : TauCeti.Oracle.Single.Code.eval O₀ cConst =
        (encodeCubeOracle 1 φ₀ : ℕ →. ℕ) := by
      funext n
      dsimp only [cConst]
      rw [eval_constCode]
      simp only [PFun.coe_val]
      rw [encodeCubeOracle_apply]
      simp [φ₀]
    have hdom : ∀ k : ℕ,
        (TauCeti.Oracle.Single.Code.eval O₀ cSub k).Dom := fun k ↦ by
      obtain ⟨q, hqmem, _⟩ := hc x₀ φ₀ hφ₀ k
      rw [show cSub = PaperLib.Oracle.Single.Code.substOracle c cConst from rfl,
        PaperLib.Oracle.Single.Code.eval_substOracle, heqO]
      exact Part.dom_iff_mem.mpr ⟨Encodable.encode q, hqmem⟩
    let qSeq : ℕ → ℚ := fun k ↦
      decodeRatRaw ((TauCeti.Oracle.Single.Code.eval O₀ cSub k).get (hdom k))
    have hqSeq_comp : Computable qSeq :=
      computable_decodeRatRaw.comp (Partrec.of_eq_tot hpart fun k ↦ Part.get_mem (hdom k))
    let pSeq : ℕ → ℕ := fun m ↦ @Encodable.encode ℚ Primcodable.toEncodable (qSeq (m + 1))
    have hpSeq : Computable pSeq := Computable.encode.comp (hqSeq_comp.comp Computable.succ)
    have hrp : r ∈ cauchyRepReal pSeq := mem_cauchyRepReal_of_abs_sub_le fun m ↦ by
      obtain ⟨q, hqmem, hqlt⟩ := hc x₀ φ₀ hφ₀ (m + 1)
      set v : ℕ := (cSub.eval O₀ (m + 1)).get (hdom (m + 1))
      have hv : v ∈ cSub.eval O₀ (m + 1) := Part.get_mem (hdom (m + 1))
      rw [show cSub = PaperLib.Oracle.Single.Code.substOracle c cConst from rfl,
        PaperLib.Oracle.Single.Code.eval_substOracle, heqO] at hv
      have hqeq : qSeq (m + 1) = q := by
        change decodeRatRaw v = q
        rw [Part.mem_unique hv hqmem, decodeRatRaw_encode]
      have hof : Denumerable.ofNat ℚ (pSeq m) = q := by
        dsimp only [pSeq]
        rw [hqeq]
        exact Denumerable.ofNat_encode q
      rw [hof, abs_sub_comm]
      simpa [f, Nat.cast_add, Nat.cast_one] using hqlt.le
    exact hr (isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr
      (Representation.isComputablePoint_iff.mpr ⟨pSeq, hpSeq, hrp⟩))

end OracleCubeComplexity

end Computability

end
