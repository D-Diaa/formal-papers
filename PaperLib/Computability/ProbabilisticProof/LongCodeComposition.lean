module

public import PaperLib.Computability.ProbabilisticProof.GowersCrossInfluence
public import PaperLib.Computability.ProbabilisticProof.PCPVerifier

/-!
# Long Codes, Folding, Coordinate Permutations, and Outer–Inner PCP Composition

This module develops the Boolean long code, antipodal folding, coordinate-permutation spectral
calculus, abstract $q$-query inner long-code tests, and the polynomial-time outer–inner PCP
composition compiler turning distinct-variable $q$-ary Unique Games hardness plus a $q$-function
long-code test into `InLogPCP`:

1. **Inner $q$-function long-code tests (`Computability.InnerLongCodeTest`)**:
   - `InnerLongCodeTest`, `evalBoolOracle`, `foldedPermBoolOracle`, and exact sign correspondence
     `boolSign_foldedPermBoolOracle` (building on `BooleanFunction.longCode`,
     `BooleanFunction.foldBoolFun`, and `BooleanFunction.permBoolFun` from `GowersInfluence`).
2. **Outer–inner PCP composition (`Computability.composeDAryUGVerifier`)**:
   - Oversampled logarithmic-coin constraint selection (`bitLenNat`, `decodeCoinSlice`,
     `expect_mod_fin_bounds`), exact randomized low-degree-influence decoding soundness, and
     `inLogPCP_threeSAT_of_dAryUniqueGame_and_innerTest`.

## Main declarations

* `Computability.InnerLongCodeTest`, `Computability.foldedPermBoolOracle`,
  `Computability.boolSign_foldedPermBoolOracle`.
* `Computability.composeDAryUGVerifier`, `Computability.composeDAryUGVerifier_completeness`,
  `Computability.composeDAryUGVerifier_soundness`,
  `Computability.inLogPCP_threeSAT_of_dAryUniqueGame_and_innerTest`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Computability

/-! ### 2. Abstract $q$-Query Inner Long-Code Tests and Folded-Permuted Oracles -/

/-- A finite-randomness non-adaptive $q$-function Boolean long-code test over hypercube dimension
`σ`, making one query to each of the `q` oracle functions `g_0, ..., g_{q-1}`. -/
structure InnerLongCodeTest (q σ : ℕ) where
  /-- Number of fair random coins flipped by the inner test. -/
  numCoins : ℕ
  /-- Query point in `Fin σ → Bool` sent to the `p`-th oracle on inner coin vector `u`. -/
  queryPoint : (Fin numCoins → Bool) → Fin q → (Fin σ → Bool)
  /-- Acceptance predicate on inner coins `u` and `q` Boolean oracle answers. -/
  accept : (Fin numCoins → Bool) → (Fin q → Bool) → Bool

/-- Non-triviality witness for `InnerLongCodeTest q σ` via always-accepting and always-rejecting
zero-coin inner tests. -/
instance (q σ : ℕ) : Nontrivial (InnerLongCodeTest q σ) := by
  refine ⟨⟨0, fun _ _ _ ↦ false, fun _ _ ↦ true⟩, ⟨0, fun _ _ _ ↦ false, fun _ _ ↦ false⟩, ?_⟩
  intro h
  exact Bool.noConfusion
    (congr_arg (fun T : InnerLongCodeTest q σ ↦ T.accept (fun _ ↦ false) (fun _ ↦ false)) h)

/-- Acceptance probability of `T : InnerLongCodeTest q σ` on Boolean oracle family `G`. -/
noncomputable def InnerLongCodeTest.evalBoolOracle {q σ : ℕ} (T : InnerLongCodeTest q σ)
    (G : Fin q → (Fin σ → Bool) → Bool) : ℝ :=
  𝔼 u : (Fin T.numCoins → Bool), if T.accept u (fun p ↦ G p (T.queryPoint u p)) then (1 : ℝ) else 0

theorem InnerLongCodeTest.evalBoolOracle_def {q σ : ℕ} (T : InnerLongCodeTest q σ)
    (G : Fin q → (Fin σ → Bool) → Bool) :
    T.evalBoolOracle G = 𝔼 u : (Fin T.numCoins → Bool),
      if T.accept u (fun p ↦ G p (T.queryPoint u p)) then (1 : ℝ) else 0 := rfl

/-- `T.evalBoolOracle G` always lies in `[0, 1]`. -/
theorem InnerLongCodeTest.evalBoolOracle_mem_Icc {q σ : ℕ} (T : InnerLongCodeTest q σ)
    (G : Fin q → (Fin σ → Bool) → Bool) :
    0 ≤ T.evalBoolOracle G ∧ T.evalBoolOracle G ≤ 1 := by
  rw [InnerLongCodeTest.evalBoolOracle]
  refine ⟨expect_nonneg fun _ _ ↦ by split_ifs <;> norm_num, ?_⟩
  exact (expect_le_expect (g := fun _ ↦ (1 : ℝ)) fun _ _ ↦ by split_ifs <;> norm_num).trans
    (by simp)

/-- Single-query Boolean evaluation of the folded and permuted table $\overline{f} \circ \pi$
around pivot `⟨0, hσ⟩`. -/
def foldedPermBoolOracle {σ : ℕ} (hσ : 1 ≤ σ) (F : (Fin σ → Bool) → Bool)
    (π : Equiv.Perm (Fin σ)) (z : Fin σ → Bool) : Bool :=
  let y : Fin σ → Bool := z ∘ π
  xor (F (if y ⟨0, hσ⟩ then BooleanFunction.antipodal y else y)) (y ⟨0, hσ⟩)

/-- Exact sign identity linking `foldedPermBoolOracle` to `BooleanFunction.permBoolFun` and
`BooleanFunction.foldBoolFun`. -/
theorem boolSign_foldedPermBoolOracle {σ : ℕ} (hσ : 1 ≤ σ) (F : (Fin σ → Bool) → Bool)
    (π : Equiv.Perm (Fin σ)) (z : Fin σ → Bool) :
    CommunicationComplexity.boolSign (foldedPermBoolOracle hσ F π z) =
      BooleanFunction.permBoolFun π
        (BooleanFunction.foldBoolFun ⟨0, hσ⟩ (fun x ↦ CommunicationComplexity.boolSign (F x)))
        z := by
  dsimp only [foldedPermBoolOracle, BooleanFunction.permBoolFun_def,
    BooleanFunction.foldBoolFun_def, Function.comp_apply]
  by_cases h1 : z (π ⟨0, hσ⟩) = true
  · simp only [h1, ↓reduceIte, Bool.xor_true, CommunicationComplexity.boolSign_not]
  · have hf : z (π ⟨0, hσ⟩) = false := Bool.eq_false_iff.mpr h1
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]

/-- On a Boolean dictator `x ↦ x a`, `foldedPermBoolOracle` evaluates to `z ↦ z (π a)`. -/
theorem foldedPermBoolOracle_dictator {σ : ℕ} (hσ : 1 ≤ σ) (a : Fin σ)
    (π : Equiv.Perm (Fin σ)) :
    foldedPermBoolOracle hσ (fun x ↦ x a) π = fun z ↦ z (π a) := by
  ext z
  have hsign := boolSign_foldedPermBoolOracle hσ (fun x ↦ x a) π z
  have hlong : (fun x : Fin σ → Bool ↦ CommunicationComplexity.boolSign (x a)) =
      BooleanFunction.longCode a := funext fun x ↦ (BooleanFunction.longCode_apply a x).symm
  rw [hlong, BooleanFunction.foldBoolFun_longCode, BooleanFunction.permBoolFun_longCode,
    BooleanFunction.longCode_apply] at hsign
  cases hb1 : foldedPermBoolOracle hσ (fun x ↦ x a) π z <;> cases hb2 : z (π a)
  · rfl
  · rw [hb1, hb2, CommunicationComplexity.boolSign_false,
      CommunicationComplexity.boolSign_true] at hsign
    norm_num at hsign
  · rw [hb1, hb2, CommunicationComplexity.boolSign_true,
      CommunicationComplexity.boolSign_false] at hsign
    norm_num at hsign
  · rfl

/-! ### 3. Polynomial-Time Outer–Inner PCP Composition Compiler -/

section Composition

private lemma lcc_pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma lcc_psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma lcc_pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma lcc_padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma lcc_psub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma lcc_pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma lcc_pmod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma lcc_plt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma lcc_peq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

/-- Binary bit-length `bitLenNat m = #{k < m : 0 < m / 2 ^ k}` (`0` at `0`, `⌊log₂ m⌋ + 1` for
`m ≥ 1`). -/
def bitLenNat (m : ℕ) : ℕ :=
  ((List.range m).filter fun k ↦ decide (0 < m / 2 ^ k)).length

/-- Bounds on `bitLenNat m`: `m < 2 ^ bitLenNat m` and `bitLenNat m ≤ Nat.log 2 m + 1`. -/
theorem bitLenNat_bounds (m : ℕ) :
    m < 2 ^ bitLenNat m ∧ bitLenNat m ≤ Nat.log 2 m + 1 := by
  by_cases hm : m = 0
  · subst hm; simp [bitLenNat]
  · have hlog_lt : Nat.log 2 m < m := Nat.log_lt_self 2 hm
    have hfilt_eq : ((List.range m).filter fun k ↦ decide (0 < m / 2 ^ k)) =
        List.range (Nat.log 2 m + 1) := by
      have hsub : Nat.log 2 m + 1 ≤ m := hlog_lt
      have hrng : List.range m =
          List.range (Nat.log 2 m + 1) ++
            (List.range (m - (Nat.log 2 m + 1))).map (Nat.log 2 m + 1 + ·) := by
        have h : ∀ a b : ℕ, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
          intro a b
          induction b with
          | zero => simp
          | succ b ih =>
            rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
              List.map_cons, List.map_nil, List.append_assoc]
        simpa [Nat.add_sub_of_le hsub] using h (Nat.log 2 m + 1) (m - (Nat.log 2 m + 1))
      rw [hrng, List.filter_append]
      have h1 : ((List.range (Nat.log 2 m + 1)).filter fun k ↦ decide (0 < m / 2 ^ k)) =
          List.range (Nat.log 2 m + 1) := by
        rw [List.filter_eq_self]; intro k hk
        have hkle : k ≤ Nat.log 2 m := Nat.lt_succ_iff.mp (List.mem_range.mp hk)
        have hpow : 2 ^ k ≤ m :=
          (Nat.pow_le_pow_right (by decide) hkle).trans (Nat.pow_log_le_self 2 hm)
        simp [Nat.div_pos hpow (by positivity)]
      have h2 : (((List.range (m - (Nat.log 2 m + 1))).map (Nat.log 2 m + 1 + ·)).filter
          fun k ↦ decide (0 < m / 2 ^ k)) = [] := by
        rw [List.filter_eq_nil_iff]; intro k hk
        rcases List.mem_map.mp hk with ⟨q, -, rfl⟩
        have hgt : m < 2 ^ (Nat.log 2 m + 1 + q) :=
          (Nat.lt_pow_succ_log_self (by decide) m).trans_le
            (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ q))
        simp [Nat.div_eq_of_lt hgt]
      rw [h1, h2, List.append_nil]
    have hlen : bitLenNat m = Nat.log 2 m + 1 := by rw [bitLenNat, hfilt_eq, List.length_range]
    rw [hlen]
    exact ⟨Nat.lt_pow_succ_log_self (by decide) m, le_rfl⟩

/-- `bitLenNat` is computable in polynomial time on `unaryUnit`. -/
theorem computableInPolyTime_bitLenNat :
    ComputableInPolyTime unaryUnit unaryUnit bitLenNat :=
  (computableInPolyTime_id unaryUnit).count_lt
    (lcc_plt (lcc_pconst 0) computableInPolyTime_div_two_pow)

/-- Integer decoded from `r` bits starting at offset `off` in `w : List Bool` (little-endian). -/
def decodeCoinSlice (off : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 0
  | r + 1, w => (if w.getD off false then 1 else 0) + 2 * decodeCoinSlice (off + 1) r w

private lemma decodeCoinSlice_eq_equiv (off : ℕ) :
    ∀ (r : ℕ) (w : List Bool),
      decodeCoinSlice off r w =
        (coinVecEquivFinPow r (fun i : Fin r ↦ w.getD (off + i.1) false)).1
  | 0, _ => rfl
  | r + 1, w => by
    have hfn : (fun i : Fin r ↦ w.getD (off + 1 + i.1) false) =
        (fun i : Fin r ↦ w.getD (off + i.succ.1) false) := by
      ext i; congr 1; rw [Fin.val_succ]; omega
    rw [decodeCoinSlice, coinVecEquivFinPow_succ_val, decodeCoinSlice_eq_equiv (off + 1) r w, hfn]
    simp only [Fin.val_zero, Nat.add_zero]; rfl

private lemma decodeCoinSlice_lt (off r : ℕ) (w : List Bool) :
    decodeCoinSlice off r w < 2 ^ r := by
  rw [decodeCoinSlice_eq_equiv]; exact (coinVecEquivFinPow r _).2

private lemma horner_step_eq (off r : ℕ) (w : List Bool) :
    ∀ k : ℕ, k ≤ r →
      Nat.rec 0 (fun j acc ↦
        (if w.getD (off + (r - 1 - j)) false then 1 else 0) + 2 * acc) k =
      decodeCoinSlice (off + (r - k)) k w
  | 0, _ => rfl
  | k + 1, hk => by
    dsimp only
    rw [horner_step_eq off r w k (by omega)]
    have hidx : off + (r - 1 - k) = off + (r - (k + 1)) := by omega
    have hidx2 : off + (r - (k + 1)) + 1 = off + (r - k) := by omega
    rw [decodeCoinSlice, hidx, hidx2]

/-- `decodeCoinSlice` is computable in polynomial time whenever the slice length `r x` is
logarithmically bounded in input length. -/
theorem computableInPolyTime_decodeCoinSlice {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (off : ℕ) {r : α → ℕ} (hr : ComputableInPolyTime ea unaryUnit r) (C : ℕ)
    (hbound : ∀ x, r x ≤ C * Nat.log 2 (ea x).length + C) :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) unaryUnit
      (fun p ↦ decodeCoinSlice off (r p.1) p.2) := by
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let hr1 : ComputableInPolyTime enc unaryUnit (fun p ↦ r p.1) := lcc_pfst.comp hr
  let step : ((α × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    let bitIdx := off + (r q.1.1.1 - 1 - q.1.2)
    encodeUnaryNat ((if q.1.1.2.getD bitIdx false then 1 else 0) + 2 * nthUnaryToken q.2 0)
  have hinv : ∀ p k, iterUnary step (fun _ ↦ encodeUnaryNat 0) p k =
      encodeUnaryNat (Nat.rec 0 (fun j acc ↦
        (if p.2.getD (off + (r p.1 - 1 - j)) false then 1 else 0) + 2 * acc) k) := by
    intro p k; induction k with
    | zero => simp [iterUnary_def]
    | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [step]
      let prev : ℕ := Nat.rec 0 (fun j acc ↦
        (if p.2.getD (off + (r p.1 - 1 - j)) false then 1 else 0) + 2 * acc) k
      have htok : nthUnaryToken (encodeUnaryNat prev) 0 = prev := by
        simpa using nthUnaryToken_flatMap_encodeUnaryNat [prev] 0
      rw [htok]
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step := by
    let enc3 := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
    have hr3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ r q.1.1.1) :=
      ((lcc_pfst.comp lcc_pfst).comp lcc_pfst).comp hr
    have hj3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := lcc_pfst.comp lcc_psnd
    have hw3 : ComputableInPolyTime enc3 (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
      (lcc_pfst.comp lcc_pfst).comp lcc_psnd
    have hidx3 := lcc_padd (lcc_pconst off) (lcc_psub (lcc_psub hr3 (lcc_pconst 1)) hj3)
    have hbit_b := (hw3.prodMk hidx3).comp computableInPolyTime_list_getD
    have hbit_u : ComputableInPolyTime enc3 unaryUnit
        (fun q ↦ if q.1.1.2.getD (off + (r q.1.1.1 - 1 - q.1.2)) false then 1 else 0) :=
      (ComputableInPolyTime.ite hbit_b (lcc_pconst 1) (lcc_pconst 0)).of_eq fun _ ↦ rfl
    have htok3 := ((lcc_psnd (ea := encodeProdList enc unaryUnit)).prodMk (lcc_pconst 0)).comp
      computableInPolyTime_nthUnaryToken
    exact (lcc_padd hbit_u (lcc_pmul (lcc_pconst 2) htok3)).comp computableInPolyTime_encodeUnaryNat
  let S : Polynomial ℕ := Polynomial.C (2 ^ C) * (Polynomial.X + 1) ^ C + 1
  have hiter := hr1.iterate_unary (lcc_pconst (encodeUnaryNat 0)) hstep S fun p k hk ↦ by
    rw [hinv p k, horner_step_eq off (r p.1) p.2 k hk, length_encodeUnaryNat, length_encodeProdList]
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, id_eq]
    have hlt := decodeCoinSlice_lt (off + (r p.1 - k)) k p.2
    have hpow_le : 2 ^ k ≤ 2 ^ r p.1 := Nat.pow_le_pow_right (by decide) hk
    have h2r := two_pow_le_of_le_mul_log C (ea p.1).length (r p.1) (hbound p.1)
    have hpow_C : ((ea p.1).length + 1) ^ C ≤ ((ea p.1).length + p.2.length + 1) ^ C :=
      Nat.pow_le_pow_left (by omega) C
    exact (hlt.trans_le (hpow_le.trans (h2r.trans (Nat.mul_le_mul_left _ hpow_C)))).trans_le
      (Nat.le_add_right _ 1)
  refine ((hiter.prodMk (lcc_pconst 0)).comp computableInPolyTime_nthUnaryToken).of_eq fun p ↦ ?_
  dsimp only [Function.comp_def]
  rw [hinv p (r p.1), horner_step_eq off (r p.1) p.2 (r p.1) le_rfl, Nat.sub_self, Nat.add_zero]
  simpa using nthUnaryToken_flatMap_encodeUnaryNat [decodeCoinSlice off (r p.1) p.2] 0

/-- Uniform modular sampling error bound: if $1 \le m$, $K \cdot m \le R$ ($1 \le K$), and
$g : \mathrm{Fin}\,m \to [0, 1]$, then
$$\mathbb{E}_j[g(j)] - K^{-1} \le \mathbb{E}_{z < R}[g(z \bmod m)] \le \mathbb{E}_j[g(j)] +
  K^{-1}.$$ -/
theorem expect_mod_fin_bounds {m R K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) (hKR : K * m ≤ R)
    {g : Fin m → ℝ} (hg0 : ∀ j, 0 ≤ g j) (hg1 : ∀ j, g j ≤ 1) :
    (𝔼 j : Fin m, g j) - (1 : ℝ) / K ≤
        (𝔼 z : Fin R, g ⟨z.1 % m, Nat.mod_lt _ hm⟩) ∧
      (𝔼 z : Fin R, g ⟨z.1 % m, Nat.mod_lt _ hm⟩) ≤
        (𝔼 j : Fin m, g j) + (1 : ℝ) / K := by
  have hR_pos : 1 ≤ R := (Nat.mul_pos hK hm).trans_le hKR
  let Q := R / m
  let rem := R % m
  have hR_div : m * Q + rem = R := Nat.div_add_mod R m
  have hQ_ge : K ≤ Q := (Nat.le_div_iff_mul_le hm).mpr hKR
  have hfiber_card : ∀ j : Fin m,
      (univ.filter fun z : Fin R ↦ z.1 % m = j.1).card =
        if j.1 < rem then Q + 1 else Q := by
    intro j
    by_cases hj : j.1 < rem
    · simp only [hj, ↓reduceIte]
      rw [← Finset.card_range (Q + 1)]
      refine Finset.card_bij (fun (z : Fin R) _ ↦ z.1 / m) (fun z hz ↦ ?_)
        (fun z₁ hz₁ z₂ hz₂ hq ↦ ?_) (fun q hq ↦ ?_)
      · have hmod := (mem_filter.mp hz).2
        have hz_lt : m * (z.1 / m) + j.1 < m * Q + rem := by
          rw [← hmod, Nat.div_add_mod, hR_div]; exact z.2
        refine mem_range.mpr ?_
        by_contra hge
        have : m * (Q + 1) ≤ m * (z.1 / m) := Nat.mul_le_mul_left m (by omega)
        have hrem_lt : rem < m := Nat.mod_lt R hm
        nlinarith
      · have hm1 := (mem_filter.mp hz₁).2; have hm2 := (mem_filter.mp hz₂).2
        exact Fin.ext (by rw [← Nat.div_add_mod z₁.1 m, ← Nat.div_add_mod z₂.1 m, hq, hm1, hm2])
      · have hq_lt : q < Q + 1 := mem_range.mp hq
        have hval_lt : m * q + j.1 < R := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq_lt with hlt | rfl
          · have : m * (q + 1) ≤ m * Q := Nat.mul_le_mul_left m hlt
            nlinarith [j.2]
          · omega
        refine ⟨⟨m * q + j.1, hval_lt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        · dsimp only; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, Nat.add_zero]
    · simp only [hj, ↓reduceIte]
      rw [← Finset.card_range Q]
      refine Finset.card_bij (fun (z : Fin R) _ ↦ z.1 / m) (fun z hz ↦ ?_)
        (fun z₁ hz₁ z₂ hz₂ hq ↦ ?_) (fun q hq ↦ ?_)
      · have hmod := (mem_filter.mp hz).2
        have hz_lt : m * (z.1 / m) + j.1 < m * Q + rem := by
          rw [← hmod, Nat.div_add_mod, hR_div]; exact z.2
        refine mem_range.mpr ?_
        by_contra hge
        have : m * Q ≤ m * (z.1 / m) := Nat.mul_le_mul_left m (by omega)
        omega
      · have hm1 := (mem_filter.mp hz₁).2; have hm2 := (mem_filter.mp hz₂).2
        exact Fin.ext (by rw [← Nat.div_add_mod z₁.1 m, ← Nat.div_add_mod z₂.1 m, hq, hm1, hm2])
      · have hq_lt : q < Q := mem_range.mp hq
        have hval_lt : m * q + j.1 < R := by
          have : m * (q + 1) ≤ m * Q := Nat.mul_le_mul_left m hq_lt
          nlinarith [j.2]
        refine ⟨⟨m * q + j.1, hval_lt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
        · dsimp only; rw [Nat.mul_add_div hm, Nat.div_eq_of_lt j.2, Nat.add_zero]
  have hsum_R : (∑ z : Fin R, g ⟨z.1 % m, Nat.mod_lt _ hm⟩) =
      ∑ j : Fin m, (((univ.filter fun z : Fin R ↦ z.1 % m = j.1).card : ℕ) : ℝ) * g j := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z : Fin R ↦ (⟨z.1 % m, Nat.mod_lt _ hm⟩ : Fin m)) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun j _ ↦ ?_
    have hcongr : (univ.filter fun z : Fin R ↦ (⟨z.1 % m, Nat.mod_lt _ hm⟩ : Fin m) = j) =
        univ.filter fun z : Fin R ↦ z.1 % m = j.1 := by ext z; simp [Fin.ext_iff]
    rw [hcongr]
    trans (∑ _z ∈ univ.filter (fun z : Fin R ↦ z.1 % m = j.1), g j)
    · exact sum_congr rfl fun z hz ↦ congr_arg g (Fin.ext (mem_filter.mp hz).2)
    · simp [nsmul_eq_mul]
  let S := ∑ j : Fin m, g j
  have hS_nonneg : 0 ≤ S := sum_nonneg fun j _ ↦ hg0 j
  have hS_le_m : S ≤ m := (sum_le_sum fun j _ ↦ hg1 j).trans_eq (by simp [nsmul_eq_mul])
  have hsum_bounds : (Q : ℝ) * S ≤ (∑ z : Fin R, g ⟨z.1 % m, Nat.mod_lt _ hm⟩) ∧
      (∑ z : Fin R, g ⟨z.1 % m, Nat.mod_lt _ hm⟩) ≤ ((Q : ℝ) + 1) * S := by
    rw [hsum_R, mul_sum, mul_sum]
    refine ⟨sum_le_sum fun j _ ↦ ?_, sum_le_sum fun j _ ↦ ?_⟩
    · rw [hfiber_card j]; refine mul_le_mul_of_nonneg_right ?_ (hg0 j)
      split_ifs
      · norm_cast; omega
      · norm_cast
    · rw [hfiber_card j]; refine mul_le_mul_of_nonneg_right ?_ (hg0 j)
      split_ifs <;> push_cast <;> linarith
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ, Fintype.card_fin,
    Fintype.card_fin]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hR_real : (0 : ℝ) < R := by exact_mod_cast hR_pos
  have hK_real : (0 : ℝ) < K := by exact_mod_cast hK
  have hQ_real : (K : ℝ) ≤ Q := by exact_mod_cast hQ_ge
  have hR_le_Q1 : (R : ℝ) ≤ (m : ℝ) * ((Q : ℝ) + 1) := by
    have hrem_lt : rem < m := Nat.mod_lt R hm
    have : R ≤ m * (Q + 1) := by nlinarith
    exact_mod_cast this
  have hQm_le_R : (m : ℝ) * (Q : ℝ) ≤ R := by exact_mod_cast (show m * Q ≤ R by omega)
  constructor
  · rw [sub_le_iff_le_add]
    have h1 : S / (m : ℝ) ≤ ((Q : ℝ) * S) / (R : ℝ) + (1 : ℝ) / K := by
      rw [div_add_div _ _ (ne_of_gt hR_real) (ne_of_gt hK_real),
        div_le_div_iff₀ hm_pos (mul_pos hR_real hK_real)]
      have hSRK : S * ((R : ℝ) * K) ≤ S * (((m : ℝ) * ((Q : ℝ) + 1)) * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR_le_Q1 hK_real.le) hS_nonneg
      have hmRK : S * (m : ℝ) * (K : ℝ) ≤ (R : ℝ) * (m : ℝ) := by
        calc S * (m : ℝ) * (K : ℝ)
          _ ≤ (m : ℝ) * (m : ℝ) * (K : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS_le_m hm_pos.le) hK_real.le
          _ = ((K : ℝ) * (m : ℝ)) * (m : ℝ) := by ring
          _ ≤ (R : ℝ) * (m : ℝ) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hKR) hm_pos.le
      linarith
    have h2 : ((Q : ℝ) * S) / (R : ℝ) ≤
        (∑ z : Fin R, g ⟨z.1 % m, Nat.mod_lt _ hm⟩) / (R : ℝ) :=
      (div_le_div_iff_of_pos_right hR_real).mpr hsum_bounds.1
    linarith
  · calc (∑ z : Fin R, g ⟨z.1 % m, Nat.mod_lt _ hm⟩) / (R : ℝ)
      _ ≤ (((Q : ℝ) + 1) * S) / (R : ℝ) :=
          (div_le_div_iff_of_pos_right hR_real).mpr hsum_bounds.2
      _ ≤ S / (m : ℝ) + (1 : ℝ) / K := by
          rw [div_add_div _ _ (ne_of_gt hm_pos) (ne_of_gt hK_real),
            div_le_div_iff₀ hR_real (mul_pos hm_pos hK_real)]
          have hSK : S * ((m : ℝ) * (K : ℝ)) ≤ S * ((m : ℝ) * (Q : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_real hm_pos.le) hS_nonneg
          have hSQK : S * ((m : ℝ) * (Q : ℝ)) * (K : ℝ) ≤ S * (R : ℝ) * (K : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQm_le_R hS_nonneg) hK_real.le
          have hm_le_RK : S * ((m : ℝ) * (K : ℝ)) ≤ (m : ℝ) * (R : ℝ) := by
            calc S * ((m : ℝ) * (K : ℝ))
              _ ≤ (m : ℝ) * ((K : ℝ) * (m : ℝ)) := by
                  have h1 : S ≤ m := hS_le_m
                  have h2 : 0 ≤ (m : ℝ) * K := by positivity
                  nlinarith
              _ ≤ (m : ℝ) * (R : ℝ) :=
                  mul_le_mul_of_nonneg_left (by exact_mod_cast hKR) hm_pos.le
          linarith

/-- Number of outer random coin bits used to sample a constraint index in `composeDAryUGVerifier`
at oversampling parameter `B`. -/
def outerCoinCount (B : ℕ) {q σ : ℕ} (H : DAryUniqueGame q σ) : ℕ :=
  bitLenNat H.constraints.length + B

private lemma length_encodeDAryUG_ge_constraints {q σ : ℕ} (hq : 1 ≤ q)
    (H : DAryUniqueGame q σ) :
    H.constraints.length ≤ (encodeDAryUniqueGame q σ H).length := by
  rw [encodeDAryUniqueGame_def, List.length_append, List.length_flatMap]
  have h1 : ∀ c : DAryUniqueGameConstraint q H.numVars σ,
      1 ≤ ((List.finRange q).flatMap fun p ↦
        encodeUnaryNat (c.vars p).1 ++
          (List.finRange σ).flatMap fun b ↦ encodeUnaryNat (c.perms p b).1).length := by
    intro c; rw [List.length_flatMap]
    have hne : (List.finRange q) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
    cases hfr : List.finRange q with
    | nil => exact absurd hfr hne
    | cons p0 ps => simp [length_encodeUnaryNat]; omega
  have hsum : H.constraints.length ≤
      (H.constraints.map fun c ↦ ((List.finRange q).flatMap fun p ↦
        encodeUnaryNat (c.vars p).1 ++
          (List.finRange σ).flatMap fun b ↦ encodeUnaryNat (c.perms p b).1).length).sum := by
    induction H.constraints with
    | nil => simp
    | cons c cs ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; linarith [h1 c]
  omega

/-- Physical proof-bit query index issued by `composeDAryUGVerifier` on coin list `w` and query slot
`p : Fin q`. -/
def composeRawQuery {q σ : ℕ} (hσ : 1 ≤ σ) (B : ℕ) (T : InnerLongCodeTest q σ)
    (H : DAryUniqueGame q σ) (w : List Bool) (p : Fin q) : ℕ :=
  if H.numVars = 0 ∨ H.constraints.length = 0 then 0
  else
    let u : Fin T.numCoins → Bool := fun k ↦ w.getD k.1 false
    let j := decodeCoinSlice T.numCoins (outerCoinCount B H) w % H.constraints.length
    let vp := dAryConstraintVar H j p % H.numVars
    let yPt : Fin σ → Bool := fun b ↦
      T.queryPoint u p ⟨dAryConstraintPermAt H j p b % σ, Nat.mod_lt _ hσ⟩
    let yFold : Fin σ → Bool := if yPt ⟨0, hσ⟩ then BooleanFunction.antipodal yPt else yPt
    vp * 2 ^ σ + (coinVecEquivFinPow σ yFold).1

/-- Acceptance predicate of `composeDAryUGVerifier` on coin list `w` and raw answer bits `ans`. -/
def composeRawAccept {q σ : ℕ} (hσ : 1 ≤ σ) (B : ℕ) (T : InnerLongCodeTest q σ)
    (H : DAryUniqueGame q σ) (w ans : List Bool) : Bool :=
  if H.numVars = 0 ∨ H.constraints.length = 0 then true
  else
    let u : Fin T.numCoins → Bool := fun k ↦ w.getD k.1 false
    let j := decodeCoinSlice T.numCoins (outerCoinCount B H) w % H.constraints.length
    T.accept u fun p ↦
      xor (ans.getD p.1 false)
        (T.queryPoint u p ⟨dAryConstraintPermAt H j p ⟨0, hσ⟩ % σ, Nat.mod_lt _ hσ⟩)

/-- Every query issued by `composeRawQuery` lies strictly below `max 1 (H.numVars * 2 ^ σ)`. -/
theorem composeRawQuery_lt {q σ : ℕ} (hσ : 1 ≤ σ) (B : ℕ) (T : InnerLongCodeTest q σ)
    (H : DAryUniqueGame q σ) (w : List Bool) (p : Fin q) :
    composeRawQuery hσ B T H w p < max 1 (H.numVars * 2 ^ σ) := by
  rw [composeRawQuery]
  by_cases hzero : H.numVars = 0 ∨ H.constraints.length = 0
  · simp only [hzero, ↓reduceIte]; exact lt_max_of_lt_left Nat.zero_lt_one
  · simp only [hzero, ↓reduceIte]
    push Not at hzero
    have hvp_lt :
        dAryConstraintVar H
          (decodeCoinSlice T.numCoins (outerCoinCount B H) w % H.constraints.length) p %
          H.numVars < H.numVars := Nat.mod_lt _ (by omega)
    have h1 := Nat.mul_le_mul_right (2 ^ σ) hvp_lt
    refine lt_max_of_lt_right ?_
    calc dAryConstraintVar H _ p % H.numVars * 2 ^ σ + (coinVecEquivFinPow σ _).1
      _ < dAryConstraintVar H _ p % H.numVars * 2 ^ σ + 2 ^ σ :=
          Nat.add_lt_add_left (coinVecEquivFinPow σ _).2 _
      _ = (dAryConstraintVar H _ p % H.numVars + 1) * 2 ^ σ := by ring
      _ ≤ H.numVars * 2 ^ σ := h1

/-- `outerCoinCount B` is computable in polynomial time on `encodeDAryUniqueGame q σ`. -/
theorem computableInPolyTime_outerCoinCount {q σ : ℕ} (hq : 1 ≤ q) (B : ℕ) :
    ComputableInPolyTime (encodeDAryUniqueGame q σ) unaryUnit
      (outerCoinCount (q := q) (σ := σ) B) :=
  lcc_padd ((computableInPolyTime_dAryNumConstraints hq σ).comp computableInPolyTime_bitLenNat)
    (lcc_pconst B)

private lemma outerCoinCount_bound {q σ : ℕ} (hq : 1 ≤ q) (B : ℕ) (H : DAryUniqueGame q σ) :
    outerCoinCount B H ≤ (1 + B) * Nat.log 2 (encodeDAryUniqueGame q σ H).length + (1 + B) := by
  have hb := (bitLenNat_bounds H.constraints.length).2
  have hlog := Nat.log_mono_right (b := 2) (length_encodeDAryUG_ge_constraints hq H)
  have h1 : 1 * Nat.log 2 (encodeDAryUniqueGame q σ H).length ≤
      (1 + B) * Nat.log 2 (encodeDAryUniqueGame q σ H).length :=
    Nat.mul_le_mul_right _ (by omega)
  dsimp only [outerCoinCount]; omega

/-- Total coin count `T.numCoins + outerCoinCount B H` is computable in polynomial time. -/
theorem computableInPolyTime_composeNumCoins {q σ : ℕ} (hq : 1 ≤ q) (B : ℕ)
    (T : InnerLongCodeTest q σ) :
    ComputableInPolyTime (encodeDAryUniqueGame q σ) unaryUnit
      (fun H ↦ T.numCoins + outerCoinCount B H) :=
  lcc_padd (lcc_pconst T.numCoins) (computableInPolyTime_outerCoinCount hq B)

/-- Proof length `max 1 (H.numVars * 2 ^ σ)` is computable in polynomial time. -/
theorem computableInPolyTime_composeProofLen (q σ : ℕ) :
    ComputableInPolyTime (encodeDAryUniqueGame q σ) unaryUnit
      (fun H ↦ max 1 (H.numVars * 2 ^ σ)) := by
  have hprod := lcc_pmul (computableInPolyTime_dAryNumVars q σ) (lcc_pconst (2 ^ σ))
  exact (ComputableInPolyTime.ite (lcc_peq hprod (lcc_pconst 0)) (lcc_pconst 1) hprod).of_eq
    fun H ↦ by
      by_cases h0 : H.numVars * 2 ^ σ = 0
      · simp [h0]
      · simp [h0]; omega

private lemma computableInPolyTime_innerCoinsEq {q σ : ℕ} (r_in : ℕ) (u₀ : Fin r_in → Bool) :
    ComputableInPolyTime
      (encodeProdList (encodeDAryUniqueGame q σ) (id : List Bool → List Bool)) encodeBool
      (fun pair ↦ decide ((fun k : Fin r_in ↦ pair.2.getD k.1 false) = u₀)) := by
  let encHW := encodeProdList (encodeDAryUniqueGame q σ) (id : List Bool → List Bool)
  have hall : ∀ L : List (Fin r_in),
      ComputableInPolyTime encHW encodeBool
        (fun pair ↦ L.all fun k ↦ decide (pair.2.getD k.1 false = u₀ k)) := by
    intro L; induction L with
    | nil => exact lcc_pconst true
    | cons k ks ih =>
      have hk_get :=
        ((computableInPolyTime_snd (encodeDAryUniqueGame q σ) (id : List Bool → List Bool)).prodMk
          (lcc_pconst k.1)).comp computableInPolyTime_list_getD
      exact ((hk_get.beq_bool (lcc_pconst (u₀ k))).and ih).of_eq fun _ ↦ by
        simp [Bool.beq_eq_decide_eq]
  exact (hall (List.finRange r_in)).of_eq fun _ ↦ by
    rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq, funext_iff]; simp

/-- `composeRawQuery` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_composeRawQuery {q σ : ℕ} (hq : 1 ≤ q) (hσ : 1 ≤ σ) (B : ℕ)
    (T : InnerLongCodeTest q σ) (p : Fin q) :
    ComputableInPolyTime
      (encodeProdList (encodeDAryUniqueGame q σ) (id : List Bool → List Bool)) unaryUnit
      (fun pair ↦ composeRawQuery hσ B T pair.1 pair.2 p) := by
  let r_in := T.numCoins
  let r_out : DAryUniqueGame q σ → ℕ := outerCoinCount B
  let encHW := encodeProdList (encodeDAryUniqueGame q σ) (id : List Bool → List Bool)
  have hzout := computableInPolyTime_decodeCoinSlice r_in
    (computableInPolyTime_outerCoinCount (σ := σ) hq B) (1 + B) (outerCoinCount_bound hq B)
  have hj_hw : ComputableInPolyTime encHW unaryUnit
      (fun pair ↦ decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length) :=
    lcc_pmod hzout (lcc_pfst.comp (computableInPolyTime_dAryNumConstraints hq σ))
  have hguard0 : ComputableInPolyTime encHW encodeBool
      (fun pair ↦ decide (pair.1.numVars = 0) || decide (pair.1.constraints.length = 0)) :=
    (lcc_peq (lcc_pfst.comp (computableInPolyTime_dAryNumVars q σ)) (lcc_pconst 0)).or
      (lcc_peq (lcc_pfst.comp (computableInPolyTime_dAryNumConstraints hq σ)) (lcc_pconst 0))
  have hperm_eq : ∀ (L : List (Fin σ)) (π₀ : Fin σ → Fin σ),
      ComputableInPolyTime encHW encodeBool
        (fun pair ↦ L.all fun b ↦
          decide (dAryConstraintPermAt pair.1
            (decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length) p b % σ =
              (π₀ b).1)) := by
    intro L π₀; induction L with
    | nil => exact lcc_pconst true
    | cons b bs ih =>
      have hpb := lcc_pmod ((lcc_pfst.prodMk hj_hw).comp
        (computableInPolyTime_dAryConstraintPermAt q σ p b)) (lcc_pconst σ)
      exact ((lcc_peq hpb (lcc_pconst (π₀ b).1)).and ih).of_eq fun _ ↦ rfl
  have hperm_full : ∀ π₀ : Fin σ → Fin σ,
      ComputableInPolyTime encHW encodeBool
        (fun pair ↦ decide ((fun b : Fin σ ↦
          (⟨dAryConstraintPermAt pair.1
            (decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length) p b % σ,
            Nat.mod_lt _ hσ⟩ : Fin σ)) = π₀)) := fun π₀ ↦
    (hperm_eq (List.finRange σ) π₀).of_eq fun _ ↦ by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq, funext_iff]; simp [Fin.ext_iff]
  let allPairs := (univ : Finset ((Fin r_in → Bool) × (Fin σ → Fin σ))).toList
  have hfold : ∀ L : List ((Fin r_in → Bool) × (Fin σ → Fin σ)),
      ComputableInPolyTime encHW unaryUnit
        (fun pair ↦ L.foldr (fun up acc ↦
          (if (fun k : Fin r_in ↦ pair.2.getD k.1 false) = up.1 ∧
              (fun b : Fin σ ↦ (⟨dAryConstraintPermAt pair.1
                (decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length) p b % σ,
                Nat.mod_lt _ hσ⟩ : Fin σ)) = up.2
            then
              let yPt : Fin σ → Bool := fun b ↦ T.queryPoint up.1 p (up.2 b)
              let yFold := if yPt ⟨0, hσ⟩ then BooleanFunction.antipodal yPt else yPt
              (coinVecEquivFinPow σ yFold).1
            else 0) + acc) 0) := by
    intro L; induction L with
    | nil => exact lcc_pconst 0
    | cons up ups ih =>
      let yPt : Fin σ → Bool := fun b ↦ T.queryPoint up.1 p (up.2 b)
      let yFold := if yPt ⟨0, hσ⟩ then BooleanFunction.antipodal yPt else yPt
      let val_up : ℕ := (coinVecEquivFinPow σ yFold).1
      have hcond := (computableInPolyTime_innerCoinsEq r_in up.1).and (hperm_full up.2)
      have hterm : ComputableInPolyTime encHW unaryUnit
          (fun pair ↦
            if (fun k : Fin r_in ↦ pair.2.getD k.1 false) = up.1 ∧
                (fun b : Fin σ ↦ (⟨dAryConstraintPermAt pair.1
                  (decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length) p b % σ,
                  Nat.mod_lt _ hσ⟩ : Fin σ)) = up.2
            then val_up else 0) :=
        (ComputableInPolyTime.ite hcond (lcc_pconst val_up) (lcc_pconst 0)).of_eq fun pair ↦ by
          by_cases h1 : (fun k : Fin r_in ↦ pair.2.getD k.1 false) = up.1 <;>
            by_cases h2 : (fun b : Fin σ ↦ (⟨dAryConstraintPermAt pair.1
              (decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length) p b % σ,
              Nat.mod_lt _ hσ⟩ : Fin σ)) = up.2
          · simp only [h1, h2, decide_true, Bool.true_and, and_self, ↓reduceIte]
          · simp only [h1, h2, decide_true, decide_false, Bool.true_and, Bool.false_eq_true,
              and_false, ↓reduceIte]
          · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte]
          · simp only [h1, decide_false, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte]
      exact lcc_padd hterm ih
  have hyFold_code : ComputableInPolyTime encHW unaryUnit
      (fun pair ↦
        let u : Fin r_in → Bool := fun k ↦ pair.2.getD k.1 false
        let j := decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length
        let yPt : Fin σ → Bool := fun b ↦
          T.queryPoint u p ⟨dAryConstraintPermAt pair.1 j p b % σ, Nat.mod_lt _ hσ⟩
        let yFold := if yPt ⟨0, hσ⟩ then BooleanFunction.antipodal yPt else yPt
        (coinVecEquivFinPow σ yFold).1) := by
    refine (hfold allPairs).of_eq fun pair ↦ ?_
    let target : (Fin r_in → Bool) × (Fin σ → Fin σ) :=
      (fun k ↦ pair.2.getD k.1 false,
       fun b ↦ ⟨dAryConstraintPermAt pair.1
         (decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length) p b % σ,
         Nat.mod_lt _ hσ⟩)
    let valFn : (Fin r_in → Bool) × (Fin σ → Fin σ) → ℕ := fun up ↦
      let yPt : Fin σ → Bool := fun b ↦ T.queryPoint up.1 p (up.2 b)
      let yFold := if yPt ⟨0, hσ⟩ then BooleanFunction.antipodal yPt else yPt
      (coinVecEquivFinPow σ yFold).1
    have hfold_sum : ∀ L : List ((Fin r_in → Bool) × (Fin σ → Fin σ)),
        L.foldr (fun up acc ↦ (if target = up then valFn up else 0) + acc) 0 =
          (L.map fun up ↦ if target = up then valFn up else 0).sum := by
      intro L; induction L with | nil => rfl | cons up ups ih => simp [ih]
    have hcond_iff : ∀ up : (Fin r_in → Bool) × (Fin σ → Fin σ),
        (target.1 = up.1 ∧ target.2 = up.2) ↔ target = up := fun _ ↦ (Prod.ext_iff).symm
    change allPairs.foldr (fun up acc ↦
      (if target.1 = up.1 ∧ target.2 = up.2 then valFn up else 0) + acc) 0 = valFn target
    simp_rw [hcond_iff]; rw [hfold_sum]
    dsimp only [allPairs]
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  have hvp := lcc_pmod
    ((lcc_pfst.prodMk hj_hw).comp (computableInPolyTime_dAryConstraintVar q σ p))
    (lcc_pfst.comp (computableInPolyTime_dAryNumVars q σ))
  have hidx := lcc_padd (lcc_pmul hvp (lcc_pconst (2 ^ σ))) hyFold_code
  exact (ComputableInPolyTime.ite hguard0 (lcc_pconst 0) hidx).of_eq fun pair ↦ by
    dsimp only [composeRawQuery, Function.comp_def]
    by_cases h1 : pair.1.numVars = 0
    · simp only [h1, decide_true, Bool.true_or, true_or, ↓reduceIte]
    · by_cases h2 : pair.1.constraints.length = 0
      · simp only [h1, h2, decide_false, decide_true, Bool.false_or, or_true, ↓reduceIte]
      · simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, or_self, ↓reduceIte]
        rfl

private lemma computableInPolyTime_composePivotBit {q σ : ℕ} (hq : 1 ≤ q) (hσ : 1 ≤ σ) (B : ℕ)
    (T : InnerLongCodeTest q σ) (p : Fin q) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeDAryUniqueGame q σ) (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      encodeBool
      (fun tr ↦
        let u : Fin T.numCoins → Bool := fun k ↦ tr.1.2.getD k.1 false
        let j := decodeCoinSlice T.numCoins (outerCoinCount B tr.1.1) tr.1.2 %
          tr.1.1.constraints.length
        T.queryPoint u p ⟨dAryConstraintPermAt tr.1.1 j p ⟨0, hσ⟩ % σ, Nat.mod_lt _ hσ⟩) := by
  let r_in := T.numCoins
  let r_out : DAryUniqueGame q σ → ℕ := outerCoinCount B
  let encHW := encodeProdList (encodeDAryUniqueGame q σ) (id : List Bool → List Bool)
  let encHWA := encodeProdList encHW (id : List Bool → List Bool)
  have hzout := computableInPolyTime_decodeCoinSlice r_in
    (computableInPolyTime_outerCoinCount (σ := σ) hq B) (1 + B) (outerCoinCount_bound hq B)
  have hj_hw : ComputableInPolyTime encHW unaryUnit
      (fun pair ↦ decodeCoinSlice r_in (r_out pair.1) pair.2 % pair.1.constraints.length) :=
    lcc_pmod hzout (lcc_pfst.comp (computableInPolyTime_dAryNumConstraints hq σ))
  let allUB := (univ : Finset ((Fin r_in → Bool) × Fin σ)).toList
  have hany : ∀ L : List ((Fin r_in → Bool) × Fin σ),
      ComputableInPolyTime encHWA encodeBool
        (fun tr ↦ L.any fun ub ↦
          decide ((fun k : Fin r_in ↦ tr.1.2.getD k.1 false) = ub.1) &&
          decide (dAryConstraintPermAt tr.1.1
            (decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length) p ⟨0, hσ⟩ %
              σ = ub.2.1) &&
          T.queryPoint ub.1 p ub.2) := by
    intro L; induction L with
    | nil => exact lcc_pconst false
    | cons ub ubs ih =>
      let pfstHWA := computableInPolyTime_fst encHW (id : List Bool → List Bool)
      let pfstHW :=
        computableInPolyTime_fst (encodeDAryUniqueGame q σ) (id : List Bool → List Bool)
      have hc1 := pfstHWA.comp (computableInPolyTime_innerCoinsEq r_in ub.1)
      have hp0 := lcc_pmod
        (((pfstHWA.comp pfstHW).prodMk (pfstHWA.comp hj_hw)).comp
          (computableInPolyTime_dAryConstraintPermAt q σ p ⟨0, hσ⟩))
        (lcc_pconst σ)
      exact (((hc1.and (lcc_peq hp0 (lcc_pconst ub.2.1))).and
        (lcc_pconst (T.queryPoint ub.1 p ub.2))).or ih).of_eq fun _ ↦ rfl
  refine (hany allUB).of_eq fun tr ↦ ?_
  rw [Bool.eq_iff_iff, List.any_eq_true]
  refine ⟨?_, fun htrue ↦ ?_⟩
  · rintro ⟨ub, -, hub⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hub
    rcases hub with ⟨⟨hu_eq', hb⟩, hq_pt⟩
    have hb_eq : (⟨dAryConstraintPermAt tr.1.1
        (decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length) p ⟨0, hσ⟩ % σ,
        Nat.mod_lt _ hσ⟩ : Fin σ) = ub.2 := Fin.ext hb
    rwa [← hu_eq', ← hb_eq] at hq_pt
  · let ub₀ : (Fin r_in → Bool) × Fin σ :=
      (fun k ↦ tr.1.2.getD k.1 false,
       ⟨dAryConstraintPermAt tr.1.1
         (decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length) p ⟨0, hσ⟩ % σ,
         Nat.mod_lt _ hσ⟩)
    refine ⟨ub₀, mem_toList.mpr (mem_univ ub₀), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨rfl, rfl⟩, htrue⟩

/-- `composeRawAccept` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_composeRawAccept {q σ : ℕ} (hq : 1 ≤ q) (hσ : 1 ≤ σ) (B : ℕ)
    (T : InnerLongCodeTest q σ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeDAryUniqueGame q σ) (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      encodeBool
      (fun tr ↦ composeRawAccept hσ B T tr.1.1 tr.1.2 tr.2) := by
  let r_in := T.numCoins
  let r_out : DAryUniqueGame q σ → ℕ := outerCoinCount B
  let encHW := encodeProdList (encodeDAryUniqueGame q σ) (id : List Bool → List Bool)
  let encHWA := encodeProdList encHW (id : List Bool → List Bool)
  have hguard0 : ComputableInPolyTime encHW encodeBool
      (fun pair ↦ decide (pair.1.numVars = 0) || decide (pair.1.constraints.length = 0)) :=
    (lcc_peq (lcc_pfst.comp (computableInPolyTime_dAryNumVars q σ)) (lcc_pconst 0)).or
      (lcc_peq (lcc_pfst.comp (computableInPolyTime_dAryNumConstraints hq σ)) (lcc_pconst 0))
  have hy0_bool : ∀ p : Fin q, ComputableInPolyTime encHWA encodeBool
      (fun tr ↦
        let u : Fin r_in → Bool := fun k ↦ tr.1.2.getD k.1 false
        let j := decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length
        T.queryPoint u p ⟨dAryConstraintPermAt tr.1.1 j p ⟨0, hσ⟩ % σ, Nat.mod_lt _ hσ⟩) :=
    computableInPolyTime_composePivotBit hq hσ B T
  have hfolded_p : ∀ p : Fin q, ComputableInPolyTime encHWA encodeBool
      (fun tr ↦
        let u : Fin r_in → Bool := fun k ↦ tr.1.2.getD k.1 false
        let j := decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length
        xor (tr.2.getD p.1 false)
          (T.queryPoint u p ⟨dAryConstraintPermAt tr.1.1 j p ⟨0, hσ⟩ % σ, Nat.mod_lt _ hσ⟩)) := by
    intro p
    have hans_p :=
      ((computableInPolyTime_snd encHW (id : List Bool → List Bool)).prodMk
        (lcc_pconst p.1)).comp computableInPolyTime_list_getD
    have hy0 := hy0_bool p
    exact ((hans_p.and hy0.not).or (hans_p.not.and hy0)).of_eq fun tr ↦ by
      let b1 := tr.2.getD p.1 false
      let b2 := T.queryPoint (fun k ↦ tr.1.2.getD k.1 false) p
        ⟨dAryConstraintPermAt tr.1.1
          (decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length) p ⟨0, hσ⟩ % σ,
          Nat.mod_lt _ hσ⟩
      change ((b1 && !b2) || (!b1 && b2)) = xor b1 b2
      cases b1 <;> cases b2 <;> rfl
  have hfolded_eq : ∀ (L : List (Fin q)) (ans₀ : Fin q → Bool),
      ComputableInPolyTime encHWA encodeBool
        (fun tr ↦ L.all fun p ↦
          let u : Fin r_in → Bool := fun k ↦ tr.1.2.getD k.1 false
          let j := decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length
          decide (xor (tr.2.getD p.1 false)
            (T.queryPoint u p ⟨dAryConstraintPermAt tr.1.1 j p ⟨0, hσ⟩ % σ, Nat.mod_lt _ hσ⟩) =
              ans₀ p)) := by
    intro L ans₀; induction L with
    | nil => exact lcc_pconst true
    | cons p ps ih =>
      exact (((hfolded_p p).beq_bool (lcc_pconst (ans₀ p))).and ih).of_eq fun _ ↦ by
        simp [Bool.beq_eq_decide_eq]
  have hfolded_full : ∀ ans₀ : Fin q → Bool,
      ComputableInPolyTime encHWA encodeBool
        (fun tr ↦ decide ((fun p : Fin q ↦
          let u : Fin r_in → Bool := fun k ↦ tr.1.2.getD k.1 false
          let j := decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length
          xor (tr.2.getD p.1 false)
            (T.queryPoint u p ⟨dAryConstraintPermAt tr.1.1 j p ⟨0, hσ⟩ % σ, Nat.mod_lt _ hσ⟩)) =
              ans₀)) := fun ans₀ ↦
    (hfolded_eq (List.finRange q) ans₀).of_eq fun _ ↦ by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq, funext_iff]; simp
  let allUA := (univ : Finset ((Fin r_in → Bool) × (Fin q → Bool))).toList
  have hany_acc : ∀ L : List ((Fin r_in → Bool) × (Fin q → Bool)),
      ComputableInPolyTime encHWA encodeBool
        (fun tr ↦ L.any fun ua ↦
          decide ((fun k : Fin r_in ↦ tr.1.2.getD k.1 false) = ua.1) &&
          decide ((fun p : Fin q ↦
            let u : Fin r_in → Bool := fun k ↦ tr.1.2.getD k.1 false
            let j := decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length
            xor (tr.2.getD p.1 false)
              (T.queryPoint u p ⟨dAryConstraintPermAt tr.1.1 j p ⟨0, hσ⟩ % σ,
                Nat.mod_lt _ hσ⟩)) = ua.2) &&
          T.accept ua.1 ua.2) := by
    intro L; induction L with
    | nil => exact lcc_pconst false
    | cons ua uas ih =>
      let pfstHWA := computableInPolyTime_fst encHW (id : List Bool → List Bool)
      exact ((((pfstHWA.comp (computableInPolyTime_innerCoinsEq r_in ua.1)).and
        (hfolded_full ua.2)).and (lcc_pconst (T.accept ua.1 ua.2))).or ih).of_eq fun _ ↦ rfl
  let pfstHWA := computableInPolyTime_fst encHW (id : List Bool → List Bool)
  refine (ComputableInPolyTime.ite (pfstHWA.comp hguard0) (lcc_pconst true)
    (hany_acc allUA)).of_eq fun tr ↦ ?_
  dsimp only [composeRawAccept, Function.comp_def]
  by_cases h1 : tr.1.1.numVars = 0
  · simp only [h1, decide_true, Bool.true_or, true_or, ↓reduceIte]
  · by_cases h2 : tr.1.1.constraints.length = 0
    · simp only [h1, h2, decide_false, decide_true, Bool.false_or, or_true, ↓reduceIte]
    · simp only [h1, h2, decide_false, Bool.false_or, Bool.false_eq_true, or_self, ↓reduceIte]
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨ua, -, hua⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hua
        rcases hua with ⟨⟨hu_eq', ha_eq'⟩, hacc⟩
        rw [← hu_eq', ← ha_eq'] at hacc; exact hacc
      · intro hacc
        let ua₀ : (Fin r_in → Bool) × (Fin q → Bool) :=
          (fun k ↦ tr.1.2.getD k.1 false,
           fun p ↦
             let u : Fin r_in → Bool := fun k ↦ tr.1.2.getD k.1 false
             let j := decodeCoinSlice r_in (r_out tr.1.1) tr.1.2 % tr.1.1.constraints.length
             xor (tr.2.getD p.1 false)
               (T.queryPoint u p ⟨dAryConstraintPermAt tr.1.1 j p ⟨0, hσ⟩ % σ, Nat.mod_lt _ hσ⟩))
        refine ⟨ua₀, mem_toList.mpr (mem_univ ua₀), ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨rfl, rfl⟩, hacc⟩

/-- Explicit `PCPVerifier` obtained by composing `DAryUniqueGame q σ` with `T : InnerLongCodeTest q
σ` at oversampling parameter `B`. -/
def composeDAryUGVerifier {q σ : ℕ} (hq : 1 ≤ q) (hσ : 1 ≤ σ) (B : ℕ)
    (T : InnerLongCodeTest q σ) : PCPVerifier (encodeDAryUniqueGame q σ) q where
  numCoins H := T.numCoins + outerCoinCount B H
  proofLen H := max 1 (H.numVars * 2 ^ σ)
  query := composeRawQuery hσ B T
  accept := composeRawAccept hσ B T
  query_lt := composeRawQuery_lt hσ B T
  poly_numCoins := computableInPolyTime_composeNumCoins hq B T
  poly_proofLen := computableInPolyTime_composeProofLen q σ
  poly_query := computableInPolyTime_composeRawQuery hq hσ B T
  poly_accept := computableInPolyTime_composeRawAccept hq hσ B T

/-- Number of random coins used by `composeDAryUGVerifier`. -/
@[simp]
theorem composeDAryUGVerifier_numCoins {q σ : ℕ} (hq : 1 ≤ q) (hσ : 1 ≤ σ) (B : ℕ)
    (T : InnerLongCodeTest q σ) (H : DAryUniqueGame q σ) :
    (composeDAryUGVerifier hq hσ B T).numCoins H = T.numCoins + outerCoinCount B H := rfl

/-- Proof bit-length queried by `composeDAryUGVerifier`. -/
@[simp]
theorem composeDAryUGVerifier_proofLen {q σ : ℕ} (hq : 1 ≤ q) (hσ : 1 ≤ σ) (B : ℕ)
    (T : InnerLongCodeTest q σ) (H : DAryUniqueGame q σ) :
    (composeDAryUGVerifier hq hσ B T).proofLen H = max 1 (H.numVars * 2 ^ σ) := rfl

private def splitCoinsEquiv (m n : ℕ) :
    (Fin (m + n) → Bool) ≃ ((Fin m → Bool) × (Fin n → Bool)) where
  toFun w := (fun k ↦ w (Fin.castAdd n k), fun i ↦ w (Fin.natAdd m i))
  invFun uw j := if hj : j.1 < m then uw.1 ⟨j.1, hj⟩ else uw.2 ⟨j.1 - m, by omega⟩
  left_inv w := by
    ext j
    by_cases hj : j.1 < m
    · simp [hj, Fin.castAdd]
    · simp only [hj, ↓reduceDIte, Fin.natAdd]
      congr 1; ext; dsimp; omega
  right_inv uw := by
    rcases uw with ⟨u, v⟩
    ext k
    · simp [Fin.castAdd]
    · simp only [Fin.natAdd, show ¬ (m + k.1 < m) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega

private lemma composeDAryUGVerifier_acceptProb_eq {q σ : ℕ} (hq : 1 ≤ q) (hσ : 1 ≤ σ) (B : ℕ)
    (T : InnerLongCodeTest q σ) (H : DAryUniqueGame q σ)
    (hnv : 1 ≤ H.numVars) (hm : 1 ≤ H.constraints.length)
    (π : Fin ((composeDAryUGVerifier hq hσ B T).proofLen H) → Bool) :
    (composeDAryUGVerifier hq hσ B T).acceptProb H π =
      let hmax : max 1 (H.numVars * 2 ^ σ) = H.numVars * 2 ^ σ :=
        max_eq_right (Nat.mul_pos hnv (by positivity))
      let table : Fin H.numVars → (Fin σ → Bool) → Bool := fun v x ↦
        π ⟨v.1 * 2 ^ σ + (coinVecEquivFinPow σ x).1, by
          rw [composeDAryUGVerifier_proofLen, hmax]
          have h1 : (v.1 + 1) * 2 ^ σ ≤ H.numVars * 2 ^ σ := Nat.mul_le_mul_right _ v.2
          have h2 := (coinVecEquivFinPow σ x).2
          linarith⟩
      𝔼 z : Fin (2 ^ outerCoinCount B H),
        let c := H.constraints[z.1 % H.constraints.length]'(Nat.mod_lt _ hm)
        T.evalBoolOracle (fun p ↦ foldedPermBoolOracle hσ (table (c.vars p)) (c.perms p)) := by
  have hnv0 : H.numVars ≠ 0 := by omega
  have hm0 : H.constraints.length ≠ 0 := by omega
  rw [PCPVerifier.acceptProb_def]
  simp_rw [PCPVerifier.evalOnCoins_def]
  dsimp only [composeDAryUGVerifier] at π ⊢
  let splitEquiv := splitCoinsEquiv T.numCoins (outerCoinCount B H)
  let evalFn : (Fin (T.numCoins + outerCoinCount B H) → Bool) → Bool := fun w ↦
    composeRawAccept hσ B T H (List.ofFn w)
      (List.ofFn fun j : Fin q ↦
        π ⟨composeRawQuery hσ B T H (List.ofFn w) j,
           composeRawQuery_lt hσ B T H (List.ofFn w) j⟩)
  change (𝔼 w : Fin (T.numCoins + outerCoinCount B H) → Bool,
      if evalFn w then (1 : ℝ) else 0) = _
  rw [Fintype.expect_equiv splitEquiv
    (fun w ↦ if evalFn w then (1 : ℝ) else 0)
    (fun uw ↦ if evalFn (splitEquiv.symm uw) then (1 : ℝ) else 0)
    (fun w ↦ by rw [Equiv.symm_apply_apply])]
  rw [← univ_product_univ, expect_product, expect_comm]
  rw [Fintype.expect_equiv (coinVecEquivFinPow (outerCoinCount B H))
    (fun w_out ↦ 𝔼 u : Fin T.numCoins → Bool,
      if evalFn (splitEquiv.symm (u, w_out)) then (1 : ℝ) else 0)
    (fun z ↦ 𝔼 u : Fin T.numCoins → Bool,
      if evalFn (splitEquiv.symm (u, (coinVecEquivFinPow (outerCoinCount B H)).symm z))
      then (1 : ℝ) else 0)
    (fun w_out ↦ by rw [Equiv.symm_apply_apply])]
  refine expect_congr rfl fun z _ ↦ ?_
  dsimp only [InnerLongCodeTest.evalBoolOracle]
  refine expect_congr rfl fun u _ ↦ ?_
  let w_out := (coinVecEquivFinPow (outerCoinCount B H)).symm z
  let w : Fin (T.numCoins + outerCoinCount B H) → Bool := splitEquiv.symm (u, w_out)
  have hw_len : (List.ofFn w).length = T.numCoins + outerCoinCount B H := List.length_ofFn
  have hw_u : (fun k : Fin T.numCoins ↦ (List.ofFn w).getD k.1 false) = u := by
    ext k
    have hlt : k.1 < (List.ofFn w).length := by rw [hw_len]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem_ofFn]
    simp [w, splitEquiv, splitCoinsEquiv, k.2]
  have hw_z : decodeCoinSlice T.numCoins (outerCoinCount B H) (List.ofFn w) = z.1 := by
    rw [decodeCoinSlice_eq_equiv]
    have hfn : (fun i : Fin (outerCoinCount B H) ↦
        (List.ofFn w).getD (T.numCoins + i.1) false) = w_out := by
      ext i
      have hlt : T.numCoins + i.1 < (List.ofFn w).length := by rw [hw_len]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        List.getElem_ofFn]
      simp only [w, splitEquiv, splitCoinsEquiv, Equiv.coe_fn_symm_mk,
        show ¬ (T.numCoins + i.1 < T.numCoins) by omega, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    rw [hfn]; simp [w_out]
  let c := H.constraints[z.1 % H.constraints.length]'(Nat.mod_lt _ hm)
  have hvp_eq : ∀ p : Fin q,
      dAryConstraintVar H (decodeCoinSlice T.numCoins (outerCoinCount B H) (List.ofFn w) %
        H.constraints.length) p % H.numVars = (c.vars p).1 := fun p ↦ by
    rw [hw_z]
    simp [dAryConstraintVar, List.getElem?_eq_getElem (Nat.mod_lt z.1 hm), c,
      Nat.mod_eq_of_lt (c.vars p).2]
  have hperm_eq : ∀ (p : Fin q) (b : Fin σ),
      (⟨dAryConstraintPermAt H (decodeCoinSlice T.numCoins (outerCoinCount B H) (List.ofFn w) %
          H.constraints.length) p b % σ, Nat.mod_lt _ hσ⟩ : Fin σ) = c.perms p b := fun p b ↦ by
    ext; rw [hw_z]
    simp [dAryConstraintPermAt, List.getElem?_eq_getElem (Nat.mod_lt z.1 hm), c,
      Nat.mod_eq_of_lt (c.perms p b).2]
  have hbool : evalFn w =
      T.accept u (fun p ↦ foldedPermBoolOracle hσ
        (fun x ↦ π ⟨(c.vars p).1 * 2 ^ σ + (coinVecEquivFinPow σ x).1, by
          rw [max_eq_right (Nat.mul_pos hnv (by positivity))]
          have h1 : ((c.vars p).1 + 1) * 2 ^ σ ≤ H.numVars * 2 ^ σ :=
            Nat.mul_le_mul_right _ (c.vars p).2
          have h2 := (coinVecEquivFinPow σ x).2
          linarith⟩)
        (c.perms p) (T.queryPoint u p)) := by
    dsimp only [evalFn, composeRawAccept, foldedPermBoolOracle]
    simp only [hnv0, hm0, or_self, ↓reduceIte]
    refine congrArg₂ T.accept hw_u ?_
    ext p
    refine congrArg₂ xor ?_ ?_
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact p.2),
        Option.getD_some, List.getElem_ofFn]
      simp only [Fin.eta]
      refine congr_arg π (Fin.ext ?_)
      dsimp only [composeRawQuery]
      simp only [hnv0, hm0, or_self, ↓reduceIte, hvp_eq p]
      congr 2
      simp only [hperm_eq p, hw_u, Function.comp_apply]
      rfl
    · rw [hperm_eq p ⟨0, hσ⟩, hw_u]; rfl
  change (if evalFn w then (1 : ℝ) else 0) = _
  rw [hbool]

private lemma countP_eq_sum_fin_lcc {α : Type*} :
    ∀ (L : List α) (P : α → Bool),
      L.countP P = ∑ j : Fin L.length, if P (L[j.1]'j.2) then 1 else 0
  | [], _ => by simp
  | a :: as, P => by
    dsimp only [List.length_cons]
    rw [List.countP_cons, Fin.sum_univ_succ, countP_eq_sum_fin_lcc as P]
    by_cases h : P a = true <;> simp [h, Nat.add_comm]

/-- **Completeness of `composeDAryUGVerifier`**: if `H` has a nonempty distinct-variable constraint
list and `1 - γ ≤ H.strongValue`, then honest long-code encoding achieves acceptance probability at
least `(1 - γ) * c_in - 2 ^ (-B)`. -/
theorem composeDAryUGVerifier_completeness {q σ : ℕ} (hq : 1 ≤ q) (hσ : 1 ≤ σ) (B : ℕ)
    {c_in γ : ℝ} (hc_in_nn : 0 ≤ c_in) (T : InnerLongCodeTest q σ)
    (hComplete : ∀ a : Fin σ, c_in ≤ T.evalBoolOracle (fun _ ↦ fun z ↦ z a))
    (H : DAryUniqueGame q σ) (hdist : H.HasDistinctConstraints) (hne : H.constraints ≠ [])
    (hstrong : 1 - γ ≤ H.strongValue) :
    (1 - γ) * c_in - (1 : ℝ) / (2 : ℝ) ^ B ≤
      (composeDAryUGVerifier hq hσ B T).maxAcceptProb H := by
  have hm : 1 ≤ H.constraints.length := List.length_pos_iff.mpr hne
  have hnv : 1 ≤ H.numVars := by
    let hc0 := H.constraints[0]'hm
    have hcard : q ≤ H.numVars := by
      simpa [Fintype.card_fin] using
        Fintype.card_le_of_injective hc0.vars (hdist hc0 (List.getElem_mem hm))
    exact hq.trans hcard
  obtain ⟨A, hA⟩ := H.exists_strongAssignValue_eq_strongValue hσ
  rw [← hA] at hstrong
  let π : Fin ((composeDAryUGVerifier hq hσ B T).proofLen H) → Bool := fun idx ↦
    let v : Fin H.numVars := ⟨(idx.1 / 2 ^ σ) % H.numVars, Nat.mod_lt _ hnv⟩
    let x : Fin σ → Bool :=
      (coinVecEquivFinPow σ).symm ⟨idx.1 % 2 ^ σ, Nat.mod_lt _ (by positivity)⟩
    x (A v)
  refine le_trans ?_ ((composeDAryUGVerifier hq hσ B T).acceptProb_le_maxAcceptProb H π)
  rw [composeDAryUGVerifier_acceptProb_eq hq hσ B T H hnv hm π]; dsimp only
  have htable_eq : ∀ (v : Fin H.numVars) (x : Fin σ → Bool),
      π ⟨v.1 * 2 ^ σ + (coinVecEquivFinPow σ x).1, by
        change _ < max 1 (H.numVars * 2 ^ σ)
        rw [max_eq_right (Nat.mul_pos hnv (by positivity))]
        have h1 : (v.1 + 1) * 2 ^ σ ≤ H.numVars * 2 ^ σ := Nat.mul_le_mul_right _ v.2
        have h2 := (coinVecEquivFinPow σ x).2
        linarith⟩ = x (A v) := by
    intro v x; dsimp only [π]
    have h2pos : 0 < 2 ^ σ := by positivity
    have hcode_lt : (coinVecEquivFinPow σ x).1 < 2 ^ σ := (coinVecEquivFinPow σ x).2
    have hdiv : (v.1 * 2 ^ σ + (coinVecEquivFinPow σ x).1) / 2 ^ σ = v.1 := by
      rw [Nat.mul_comm v.1 _, Nat.mul_add_div h2pos, Nat.div_eq_of_lt hcode_lt, Nat.add_zero]
    have hmod : (v.1 * 2 ^ σ + (coinVecEquivFinPow σ x).1) % 2 ^ σ =
        (coinVecEquivFinPow σ x).1 := by
      rw [Nat.mul_comm v.1 _, Nat.mul_add_mod, Nat.mod_eq_of_lt hcode_lt]
    have hv_eq : (⟨((v.1 * 2 ^ σ + (coinVecEquivFinPow σ x).1) / 2 ^ σ) % H.numVars,
        Nat.mod_lt _ hnv⟩ : Fin H.numVars) = v := by ext; simp [hdiv, Nat.mod_eq_of_lt v.2]
    have hx_eq : (coinVecEquivFinPow σ).symm
        ⟨(v.1 * 2 ^ σ + (coinVecEquivFinPow σ x).1) % 2 ^ σ, Nat.mod_lt _ h2pos⟩ = x := by
      have hfin : (⟨(v.1 * 2 ^ σ + (coinVecEquivFinPow σ x).1) % 2 ^ σ,
          Nat.mod_lt _ h2pos⟩ : Fin (2 ^ σ)) = coinVecEquivFinPow σ x := Fin.ext hmod
      rw [hfin, Equiv.symm_apply_apply]
    rw [hv_eq, hx_eq]
  let g : Fin H.constraints.length → ℝ := fun j ↦
    let c := H.constraints[j.1]'j.2
    T.evalBoolOracle (fun p ↦ foldedPermBoolOracle hσ (fun x ↦ x (A (c.vars p))) (c.perms p))
  simp_rw [htable_eq]
  have hKR : 2 ^ B * H.constraints.length ≤ 2 ^ outerCoinCount B H := by
    rw [outerCoinCount, Nat.pow_add, mul_comm]
    exact Nat.mul_le_mul_right (2 ^ B) (bitLenNat_bounds H.constraints.length).1.le
  have hmod_lb := (expect_mod_fin_bounds hm Nat.one_le_two_pow hKR
    (g := g) (fun j ↦ (T.evalBoolOracle_mem_Icc _).1) (fun j ↦ (T.evalBoolOracle_mem_Icc _).2)).1
  rw [Nat.cast_pow, Nat.cast_ofNat] at hmod_lb
  refine le_trans ?_ hmod_lb
  refine sub_le_sub_right ?_ _
  have hemp : H.constraints.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  rw [DAryUniqueGame.strongAssignValue_def, hemp] at hstrong
  simp only [Bool.false_eq_true, ↓reduceIte] at hstrong
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  have hm_pos : (0 : ℝ) < H.constraints.length := by exact_mod_cast hm
  rw [le_div_iff₀ hm_pos]
  have hpt : ∀ j : Fin H.constraints.length,
      c_in * (if (H.constraints[j.1]'j.2).StronglySatisfies A then (1 : ℝ) else 0) ≤ g j := by
    intro j
    by_cases hs : (H.constraints[j.1]'j.2).StronglySatisfies A
    · simp only [hs, ↓reduceIte, mul_one, g]
      let p0 : Fin q := ⟨0, hq⟩
      let a0 : Fin σ := (H.constraints[j.1]'j.2).perms p0 (A ((H.constraints[j.1]'j.2).vars p0))
      have hall : (fun p ↦ foldedPermBoolOracle hσ
          (fun x ↦ x (A ((H.constraints[j.1]'j.2).vars p)))
          ((H.constraints[j.1]'j.2).perms p)) = (fun _ ↦ fun z ↦ z a0) := by
        ext p z; rw [foldedPermBoolOracle_dictator, hs p p0]
      rw [hall]; exact hComplete a0
    · simp only [hs, ↓reduceIte, mul_zero]; exact (T.evalBoolOracle_mem_Icc _).1
  have hsum_ge : c_in *
      ((H.constraints.countP fun c ↦ decide (c.StronglySatisfies A)) : ℝ) ≤
      ∑ j : Fin H.constraints.length, g j := by
    rw [countP_eq_sum_fin_lcc, Nat.cast_sum, mul_sum]
    refine sum_congr rfl (fun j _ ↦ ?_) |>.trans_le (sum_le_sum fun j _ ↦ hpt j)
    by_cases hs : (H.constraints[j.1]'j.2).StronglySatisfies A <;> simp [hs]
  have hcnt_ge : (1 - γ) * H.constraints.length ≤
      ((H.constraints.countP fun c ↦ decide (c.StronglySatisfies A)) : ℝ) :=
    (le_div_iff₀ hm_pos).mp hstrong
  calc (1 - γ) * c_in * H.constraints.length
    _ = c_in * ((1 - γ) * H.constraints.length) := by ring
    _ ≤ c_in * ((H.constraints.countP fun c ↦ decide (c.StronglySatisfies A)) : ℝ) :=
        mul_le_mul_of_nonneg_left hcnt_ge hc_in_nn
    _ ≤ ∑ j : Fin H.constraints.length, g j := hsum_ge

private lemma markov_good_fraction {m : ℕ} (hm : 1 ≤ m) {s_in ε_in : ℝ}
    (hs_in_nn : 0 ≤ s_in) (hε_pos : 0 < ε_in) {g : Fin m → ℝ} (hg1 : ∀ j, g j ≤ 1)
    (hexp_ge : s_in + 2 * ε_in ≤ 𝔼 j : Fin m, g j) :
    ε_in ≤ ((univ.filter fun j : Fin m ↦ s_in + ε_in ≤ g j).card : ℝ) / m := by
  let good : Finset (Fin m) := univ.filter fun j ↦ s_in + ε_in ≤ g j
  let bad : Finset (Fin m) := univ.filter fun j ↦ ¬ s_in + ε_in ≤ g j
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, le_div_iff₀ hm_pos] at hexp_ge
  change ε_in ≤ (good.card : ℝ) / m
  rw [le_div_iff₀ hm_pos]
  have hsplit : ∑ j ∈ good, g j + ∑ j ∈ bad, g j = ∑ j : Fin m, g j :=
    sum_filter_add_sum_filter_not univ (fun j ↦ s_in + ε_in ≤ g j) g
  have h1 : ∑ j ∈ good, g j ≤ (good.card : ℝ) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul good g 1 (fun j _ ↦ hg1 j)
  have h2 : ∑ j ∈ bad, g j ≤ (bad.card : ℝ) * (s_in + ε_in) :=
    (Finset.sum_le_card_nsmul bad g (s_in + ε_in)
      (fun j hj ↦ le_of_lt (not_le.mp (mem_filter.mp hj).2))).trans_eq (nsmul_eq_mul _ _)
  have hcard_add : (good.card : ℝ) + (bad.card : ℝ) = m := by
    have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (p := fun j ↦ s_in + ε_in ≤ g j)
    have hc' : good.card + bad.card = m := by simpa [good, bad] using hc
    exact_mod_cast hc'
  have hgood_nn : (0 : ℝ) ≤ good.card := Nat.cast_nonneg _
  have hgood_mul : (good.card : ℝ) * (1 - (s_in + ε_in)) ≤ (good.card : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) hgood_nn
  have hbad_sub : (bad.card : ℝ) * (s_in + ε_in) = ((m : ℝ) - good.card) * (s_in + ε_in) := by
    rw [show (bad.card : ℝ) = m - good.card by linarith]
  linarith

private lemma composeDAryUG_good_weak_prob_ge {q σ n d_deg : ℕ} (hσ1 : 1 ≤ σ) (hd_deg : 1 ≤ d_deg)
    {τ : ℝ} (hτ_pos : 0 < τ)
    (table : Fin n → (Fin σ → Bool) → Bool)
    (c : DAryUniqueGameConstraint q n σ) (hc_inj : Function.Injective c.vars)
    (i : Fin σ)
    (hi_cross : τ ≤ BooleanFunction.lowDegCrossInf d_deg i
      (fun p z ↦ CommunicationComplexity.boolSign
        (foldedPermBoolOracle hσ1 (table (c.vars p)) (c.perms p) z))) :
    let fFold : Fin n → (Fin σ → Bool) → ℝ := fun v ↦
      BooleanFunction.foldBoolFun ⟨0, hσ1⟩ (fun x ↦ CommunicationComplexity.boolSign (table v x))
    let Lset : Fin n → Finset (Fin σ) := fun v ↦
      univ.filter fun r : Fin σ ↦ τ ≤ BooleanFunction.lowDegCoordInf d_deg r (fFold v)
    let Sset : Fin n → Finset (Fin σ) := fun v ↦ if (Lset v).Nonempty then Lset v else univ
    let Ω : Finset (Fin n → Fin σ) := Fintype.piFinset Sset
    τ ^ 2 / (d_deg : ℝ) ^ 2 ≤
      ((Ω.filter fun A ↦ c.WeaklySatisfies A).card : ℝ) / Ω.card := by
  intro fFold Lset Sset Ω
  have hfFold_abs : ∀ v x, |fFold v x| ≤ 1 := fun v x ↦
    BooleanFunction.abs_foldBoolFun_le_one ⟨0, hσ1⟩ (fun y ↦ by
      cases table v y <;>
        norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]) x
  have hLset_card : ∀ v, ((Lset v).card : ℝ) ≤ (d_deg : ℝ) / τ := fun v ↦
    BooleanFunction.card_filter_lowDegCoordInf_ge_le d_deg (hfFold_abs v) hτ_pos
  have hSset_ne : ∀ v, (Sset v).Nonempty := fun v ↦ by
    dsimp only [Sset]; split_ifs with hL
    · exact hL
    · exact ⟨⟨0, hσ1⟩, mem_univ _⟩
  have hΩ_pos : (0 : ℝ) < Ω.card := by
    exact_mod_cast card_pos.mpr (Fintype.piFinset_nonempty.mpr hSset_ne)
  have hfn_fam : (fun p z ↦ CommunicationComplexity.boolSign
      (foldedPermBoolOracle hσ1 (table (c.vars p)) (c.perms p) z)) =
      (fun p ↦ BooleanFunction.permBoolFun (c.perms p) (fFold (c.vars p))) := by
    ext p z; exact boolSign_foldedPermBoolOracle hσ1 (table (c.vars p)) (c.perms p) z
  rw [hfn_fam, BooleanFunction.le_lowDegCrossInf_iff d_deg i _ hτ_pos] at hi_cross
  rcases hi_cross with ⟨p₁, p₂, hp₁₂, hp₁, hp₂⟩
  rw [BooleanFunction.lowDegCoordInf_permBoolFun] at hp₁ hp₂
  let v₁ := c.vars p₁; let v₂ := c.vars p₂
  have hv₁₂ : v₁ ≠ v₂ := fun hv ↦ hp₁₂ (hc_inj hv)
  let r₁ := (c.perms p₁).symm i; let r₂ := (c.perms p₂).symm i
  have hr₁_L : r₁ ∈ Lset v₁ := mem_filter.mpr ⟨mem_univ _, hp₁⟩
  have hr₂_L : r₂ ∈ Lset v₂ := mem_filter.mpr ⟨mem_univ _, hp₂⟩
  have hne₁ : (Lset v₁).Nonempty := ⟨r₁, hr₁_L⟩
  have hne₂ : (Lset v₂).Nonempty := ⟨r₂, hr₂_L⟩
  have hS₁_eq : Sset v₁ = Lset v₁ := by simp only [Sset, eq_true hne₁, ↓reduceIte]
  have hS₂_eq : Sset v₂ = Lset v₂ := by simp only [Sset, eq_true hne₂, ↓reduceIte]
  have hr₁_S : r₁ ∈ Sset v₁ := hS₁_eq ▸ hr₁_L
  have hr₂_S : r₂ ∈ Sset v₂ := hS₂_eq ▸ hr₂_L
  let S' : Fin n → Finset (Fin σ) := fun v ↦
    if v = v₁ then {r₁} else if v = v₂ then {r₂} else Sset v
  have hsub : Fintype.piFinset S' ⊆ Ω.filter fun A ↦ c.WeaklySatisfies A := by
    intro A hA; rw [Fintype.mem_piFinset] at hA
    have hAv₁ : A v₁ = r₁ := mem_singleton.mp (by simpa [S'] using hA v₁)
    have hAv₂ : A v₂ = r₂ := mem_singleton.mp (by simpa [S', hv₁₂.symm] using hA v₂)
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun v ↦ ?_, p₁, p₂, hp₁₂, ?_⟩
    · by_cases h1 : v = v₁
      · subst h1; exact hAv₁ ▸ hr₁_S
      · by_cases h2 : v = v₂
        · subst h2; exact hAv₂ ▸ hr₂_S
        · simpa [S', h1, h2] using hA v
    · change c.perms p₁ (A v₁) = c.perms p₂ (A v₂)
      rw [hAv₁, hAv₂, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hcard_prod : (Fintype.piFinset S').card * (Sset v₁).card * (Sset v₂).card = Ω.card := by
    dsimp only [Ω]; rw [Fintype.card_piFinset, Fintype.card_piFinset]
    rw [← mul_prod_erase univ (fun v ↦ (Sset v).card) (mem_univ v₁),
      ← mul_prod_erase (univ.erase v₁) (fun v ↦ (Sset v).card)
        (mem_erase.mpr ⟨hv₁₂.symm, mem_univ v₂⟩),
      ← mul_prod_erase univ (fun v ↦ (S' v).card) (mem_univ v₁),
      ← mul_prod_erase (univ.erase v₁) (fun v ↦ (S' v).card)
        (mem_erase.mpr ⟨hv₁₂.symm, mem_univ v₂⟩)]
    have hS'₁ : (S' v₁).card = 1 := by simp [S']
    have hS'₂ : (S' v₂).card = 1 := by simp [S', hv₁₂.symm]
    have hrest : ∏ v ∈ (univ.erase v₁).erase v₂, (S' v).card =
        ∏ v ∈ (univ.erase v₁).erase v₂, (Sset v).card :=
      prod_congr rfl fun v hv ↦ by
        simp [S', (mem_erase.mp (mem_erase.mp hv).2).1, (mem_erase.mp hv).1]
    rw [hS'₁, hS'₂, hrest]; ring
  have hS₁_le : ((Sset v₁).card : ℝ) ≤ (d_deg : ℝ) / τ := hS₁_eq ▸ hLset_card v₁
  have hS₂_le : ((Sset v₂).card : ℝ) ≤ (d_deg : ℝ) / τ := hS₂_eq ▸ hLset_card v₂
  have hS₂_pos : (0 : ℝ) < (Sset v₂).card := by exact_mod_cast card_pos.mpr (hSset_ne v₂)
  have hd_pos : (0 : ℝ) < d_deg := by exact_mod_cast hd_deg
  have hprod_le : ((Sset v₁).card : ℝ) * ((Sset v₂).card : ℝ) ≤ (d_deg : ℝ) ^ 2 / τ ^ 2 :=
    (mul_le_mul hS₁_le hS₂_le hS₂_pos.le (by positivity)).trans_eq (by ring)
  have hcard_real : ((Fintype.piFinset S').card : ℝ) *
      (((Sset v₁).card : ℝ) * ((Sset v₂).card : ℝ)) = Ω.card := by
    have hc : (((Fintype.piFinset S').card * (Sset v₁).card * (Sset v₂).card : ℕ) : ℝ) =
        (Ω.card : ℝ) := by exact_mod_cast hcard_prod
    push_cast at hc; linarith
  have hsub_real : ((Fintype.piFinset S').card : ℝ) ≤
      ((Ω.filter fun A ↦ c.WeaklySatisfies A).card : ℝ) := by exact_mod_cast card_le_card hsub
  rw [div_le_div_iff₀ (by positivity) hΩ_pos]
  have h1 : τ ^ 2 * (((Fintype.piFinset S').card : ℝ) *
      (((Sset v₁).card : ℝ) * ((Sset v₂).card : ℝ))) ≤
      τ ^ 2 * (((Fintype.piFinset S').card : ℝ) * ((d_deg : ℝ) ^ 2 / τ ^ 2)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)) (by positivity)
  have h2 : τ ^ 2 * (((Fintype.piFinset S').card : ℝ) * ((d_deg : ℝ) ^ 2 / τ ^ 2)) =
      ((Fintype.piFinset S').card : ℝ) * (d_deg : ℝ) ^ 2 := by field_simp [ne_of_gt hτ_pos]
  calc τ ^ 2 * ↑Ω.card
    _ = τ ^ 2 * (((Fintype.piFinset S').card : ℝ) *
          (((Sset v₁).card : ℝ) * ((Sset v₂).card : ℝ))) := by rw [hcard_real]
    _ ≤ ((Fintype.piFinset S').card : ℝ) * (d_deg : ℝ) ^ 2 := h1.trans_eq h2
    _ ≤ ((Ω.filter fun A ↦ c.WeaklySatisfies A).card : ℝ) * (d_deg : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hsub_real (by positivity)

/-- **Soundness of `composeDAryUGVerifier` via Randomized Influence Decoding**: if `H` has a
nonempty distinct-variable constraint list and `V.maxAcceptProb H ≥ s_in + 2 * ε_in + 2 ^ (-B)`,
then `H.weakValue ≥ ε_in * τ ^ 2 / d_deg ^ 2`. -/
theorem composeDAryUGVerifier_soundness {q σ : ℕ} (hq : 2 ≤ q) (hσ : 2 ≤ σ) (B d_deg : ℕ)
    (hd_deg : 1 ≤ d_deg) {s_in ε_in τ : ℝ} (hs_in_nn : 0 ≤ s_in) (hε_pos : 0 < ε_in)
    (hτ_pos : 0 < τ)
    (T : InnerLongCodeTest q σ)
    (hSound : ∀ G : Fin q → (Fin σ → Bool) → Bool,
      (∀ p, BooleanFunction.cubeExpect (fun z ↦ CommunicationComplexity.boolSign (G p z)) = 0) →
      s_in + ε_in ≤ T.evalBoolOracle G →
      ∃ i : Fin σ,
        τ ≤ BooleanFunction.lowDegCrossInf d_deg i
          (fun p z ↦ CommunicationComplexity.boolSign (G p z)))
    (H : DAryUniqueGame q σ) (hdist : H.HasDistinctConstraints) (hne : H.constraints ≠ [])
    (hacc : s_in + 2 * ε_in + (1 : ℝ) / (2 : ℝ) ^ B ≤
      (composeDAryUGVerifier (by omega) (by omega) B T).maxAcceptProb H) :
    ε_in * τ ^ 2 / (d_deg : ℝ) ^ 2 ≤ H.weakValue := by
  have hq1 : 1 ≤ q := by omega
  have hσ1 : 1 ≤ σ := by omega
  have hm : 1 ≤ H.constraints.length := List.length_pos_iff.mpr hne
  have hnv : 1 ≤ H.numVars := by
    let hc0 := H.constraints[0]'hm
    have hcard : q ≤ H.numVars := by
      simpa [Fintype.card_fin] using
        Fintype.card_le_of_injective hc0.vars (hdist hc0 (List.getElem_mem hm))
    exact hq1.trans hcard
  obtain ⟨π, hπ_max⟩ := (composeDAryUGVerifier hq1 hσ1 B T).exists_acceptProb_eq_maxAcceptProb H
  rw [← hπ_max, composeDAryUGVerifier_acceptProb_eq hq1 hσ1 B T H hnv hm π] at hacc
  dsimp only at hacc
  let table : Fin H.numVars → (Fin σ → Bool) → Bool := fun v x ↦
    π ⟨v.1 * 2 ^ σ + (coinVecEquivFinPow σ x).1, by
      rw [composeDAryUGVerifier_proofLen, max_eq_right (Nat.mul_pos hnv (by positivity))]
      have h1 : (v.1 + 1) * 2 ^ σ ≤ H.numVars * 2 ^ σ := Nat.mul_le_mul_right _ v.2
      have h2 := (coinVecEquivFinPow σ x).2
      linarith⟩
  let g : Fin H.constraints.length → ℝ := fun j ↦
    let c := H.constraints[j.1]'j.2
    T.evalBoolOracle (fun p ↦ foldedPermBoolOracle hσ1 (table (c.vars p)) (c.perms p))
  have hKR : 2 ^ B * H.constraints.length ≤ 2 ^ outerCoinCount B H := by
    rw [outerCoinCount, Nat.pow_add, mul_comm]
    exact Nat.mul_le_mul_right (2 ^ B) (bitLenNat_bounds H.constraints.length).1.le
  have hmod_ub := (expect_mod_fin_bounds hm Nat.one_le_two_pow hKR
    (g := g) (fun j ↦ (T.evalBoolOracle_mem_Icc _).1) (fun j ↦ (T.evalBoolOracle_mem_Icc _).2)).2
  rw [Nat.cast_pow, Nat.cast_ofNat] at hmod_ub
  have hexp_ge : s_in + 2 * ε_in ≤ 𝔼 j : Fin H.constraints.length, g j :=
    by linarith [hacc.trans hmod_ub]
  let good : Finset (Fin H.constraints.length) := univ.filter fun j ↦ s_in + ε_in ≤ g j
  have hm_pos : (0 : ℝ) < H.constraints.length := by exact_mod_cast hm
  have hgood_frac : ε_in ≤ (good.card : ℝ) / H.constraints.length :=
    markov_good_fraction hm hs_in_nn hε_pos (fun _ ↦ (T.evalBoolOracle_mem_Icc _).2) hexp_ge
  let fFold : Fin H.numVars → (Fin σ → Bool) → ℝ := fun v ↦
    BooleanFunction.foldBoolFun ⟨0, hσ1⟩ (fun x ↦ CommunicationComplexity.boolSign (table v x))
  let Lset : Fin H.numVars → Finset (Fin σ) := fun v ↦
    univ.filter fun r : Fin σ ↦ τ ≤ BooleanFunction.lowDegCoordInf d_deg r (fFold v)
  let Sset : Fin H.numVars → Finset (Fin σ) := fun v ↦
    if (Lset v).Nonempty then Lset v else univ
  have hSset_ne : ∀ v, (Sset v).Nonempty := fun v ↦ by
    dsimp only [Sset]
    split_ifs with hL
    · exact hL
    · exact ⟨⟨0, hσ1⟩, mem_univ _⟩
  let Ω : Finset (Fin H.numVars → Fin σ) := Fintype.piFinset Sset
  have hΩ_ne : Ω.Nonempty := Fintype.piFinset_nonempty.mpr hSset_ne
  have hΩ_pos : (0 : ℝ) < Ω.card := by exact_mod_cast card_pos.mpr hΩ_ne
  have hgood_weak : ∀ j ∈ good,
      τ ^ 2 / (d_deg : ℝ) ^ 2 ≤
        ((Ω.filter fun A ↦ (H.constraints[j.1]'j.2).WeaklySatisfies A).card : ℝ) / Ω.card := by
    intro j hj
    let c := H.constraints[j.1]'j.2
    have hgj : s_in + ε_in ≤ g j := (mem_filter.mp hj).2
    let G : Fin q → (Fin σ → Bool) → Bool := fun p ↦
      foldedPermBoolOracle hσ1 (table (c.vars p)) (c.perms p)
    have hG_bal : ∀ p,
        BooleanFunction.cubeExpect (fun z ↦ CommunicationComplexity.boolSign (G p z)) = 0 := by
      intro p
      have hfn : (fun z ↦ CommunicationComplexity.boolSign (G p z)) =
          BooleanFunction.permBoolFun (c.perms p) (fFold (c.vars p)) :=
        funext fun z ↦ boolSign_foldedPermBoolOracle hσ1 (table (c.vars p)) (c.perms p) z
      rw [hfn, BooleanFunction.cubeExpect_permBoolFun, BooleanFunction.cubeExpect_foldBoolFun]
    obtain ⟨i, hi_cross⟩ := hSound G hG_bal hgj
    exact composeDAryUG_good_weak_prob_ge hσ1 hd_deg hτ_pos table c
      (hdist c (List.getElem_mem j.2)) i hi_cross
  have hemp : H.constraints.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  have havg_le_weak : (∑ A ∈ Ω, H.weakAssignValue A) / Ω.card ≤ H.weakValue := by
    rw [div_le_iff₀ hΩ_pos]
    have hne_u : (univ : Finset (Fin H.numVars → Fin σ)).Nonempty :=
      ⟨fun _ ↦ ⟨0, hσ1⟩, mem_univ _⟩
    have hle : ∀ A : Fin H.numVars → Fin σ, H.weakAssignValue A ≤ H.weakValue := fun A ↦ by
      rw [DAryUniqueGame.weakValue_def]; simp only [hne_u, ↓reduceDIte]
      exact le_sup' H.weakAssignValue (mem_univ A)
    exact (Finset.sum_le_card_nsmul Ω H.weakAssignValue H.weakValue
      (fun A _ ↦ hle A)).trans_eq (by rw [nsmul_eq_mul, mul_comm])
  refine le_trans ?_ havg_le_weak
  have hsum_swap : (∑ A ∈ Ω, H.weakAssignValue A) / Ω.card =
      (∑ j : Fin H.constraints.length,
        ((Ω.filter fun A ↦ (H.constraints[j.1]'j.2).WeaklySatisfies A).card : ℝ) / Ω.card) /
        H.constraints.length := by
    have hA_eq : ∀ A : Fin H.numVars → Fin σ,
        H.weakAssignValue A =
          (∑ j : Fin H.constraints.length,
            if (H.constraints[j.1]'j.2).WeaklySatisfies A then (1 : ℝ) else 0) /
            H.constraints.length := fun A ↦ by
      rw [DAryUniqueGame.weakAssignValue_def, hemp]
      simp only [Bool.false_eq_true, ↓reduceIte, countP_eq_sum_fin_lcc, Nat.cast_sum]
      congr 1; refine sum_congr rfl fun j _ ↦ ?_
      by_cases hw : (H.constraints[j.1]'j.2).WeaklySatisfies A <;> simp [hw]
    simp_rw [hA_eq, ← sum_div]; rw [sum_comm]; simp_rw [← sum_boole]; rw [div_right_comm]
  rw [hsum_swap]
  have hsum_good : (good.card : ℝ) * (τ ^ 2 / (d_deg : ℝ) ^ 2) ≤
      ∑ j : Fin H.constraints.length,
        ((Ω.filter fun A ↦ (H.constraints[j.1]'j.2).WeaklySatisfies A).card : ℝ) / Ω.card := by
    calc (good.card : ℝ) * (τ ^ 2 / (d_deg : ℝ) ^ 2)
      _ = ∑ _j ∈ good, τ ^ 2 / (d_deg : ℝ) ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ good,
            ((Ω.filter fun A ↦ (H.constraints[j.1]'j.2).WeaklySatisfies A).card : ℝ) / Ω.card :=
          sum_le_sum fun j hj ↦ hgood_weak j hj
      _ ≤ ∑ j : Fin H.constraints.length,
            ((Ω.filter fun A ↦ (H.constraints[j.1]'j.2).WeaklySatisfies A).card : ℝ) / Ω.card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
  calc ε_in * τ ^ 2 / (d_deg : ℝ) ^ 2
    _ = ε_in * (τ ^ 2 / (d_deg : ℝ) ^ 2) := by ring
    _ ≤ ((good.card : ℝ) / H.constraints.length) * (τ ^ 2 / (d_deg : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hgood_frac (by positivity)
    _ = ((good.card : ℝ) * (τ ^ 2 / (d_deg : ℝ) ^ 2)) / H.constraints.length :=
        div_mul_eq_mul_div _ _ _
    _ ≤ (∑ j : Fin H.constraints.length,
          ((Ω.filter fun A ↦ (H.constraints[j.1]'j.2).WeaklySatisfies A).card : ℝ) / Ω.card) /
          H.constraints.length :=
        (div_le_div_iff_of_pos_right hm_pos).mpr hsum_good

/-- **General Outer–Inner PCP Composition Theorem**: if distinguishing
distinct-variable $q$-ary Unique Games of strong value $\ge 1 - \gamma$ from weak value $\le \gamma$
is `IsPromiseNPHard`, and `T : InnerLongCodeTest q σ` has completeness $c_{\mathrm{in}}$ on common
long codes and degree-$d_{\mathrm{deg}}$ cross-influence soundness $(\tau, d_{\mathrm{deg}})$ above
$s_{\mathrm{in}} + \varepsilon_{\mathrm{in}}$ on balanced Boolean functions, then whenever
$\gamma < \varepsilon_{\mathrm{in}} \cdot \tau^2 / d_{\mathrm{deg}}^2$, `threeSATLanguage` belongs
to $\mathrm{PCP}_{(1 - \gamma) c_{\mathrm{in}} - 2^{-B},\;
s_{\mathrm{in}} + 2\varepsilon_{\mathrm{in}} + 2^{-B}}[O(\log n), q]$. -/
theorem inLogPCP_threeSAT_of_dAryUniqueGame_and_innerTest
    {q σ : ℕ} (hq : 2 ≤ q) (hσ : 2 ≤ σ) (B d_deg : ℕ) (hd_deg : 1 ≤ d_deg)
    {γ c_in s_in ε_in τ : ℝ}
    (hc_in_nn : 0 ≤ c_in) (hs_in_nn : 0 ≤ s_in) (hε_pos : 0 < ε_in) (hτ_pos : 0 < τ)
    (hγ_sound : γ < ε_in * τ ^ 2 / (d_deg : ℝ) ^ 2)
    (hOuter : IsPromiseNPHard (encodeDAryUniqueGame q σ)
      {H : DAryUniqueGame q σ |
        H.HasDistinctConstraints ∧ H.constraints ≠ [] ∧ 1 - γ ≤ H.strongValue}
      {H : DAryUniqueGame q σ |
        H.HasDistinctConstraints ∧ H.constraints ≠ [] ∧ H.weakValue ≤ γ})
    (T : InnerLongCodeTest q σ)
    (hComplete : ∀ a : Fin σ, c_in ≤ T.evalBoolOracle (fun _ ↦ fun z ↦ z a))
    (hSound : ∀ G : Fin q → (Fin σ → Bool) → Bool,
      (∀ p, BooleanFunction.cubeExpect (fun z ↦ CommunicationComplexity.boolSign (G p z)) = 0) →
      s_in + ε_in ≤ T.evalBoolOracle G →
      ∃ i : Fin σ,
        τ ≤ BooleanFunction.lowDegCrossInf d_deg i
          (fun p z ↦ CommunicationComplexity.boolSign (G p z))) :
    InLogPCP encodeThreeSAT q
      ((1 - γ) * c_in - (1 : ℝ) / (2 : ℝ) ^ B)
      (s_in + 2 * ε_in + (1 : ℝ) / (2 : ℝ) ^ B)
      threeSATLanguage := by
  have hq1 : 1 ≤ q := by omega
  have hσ1 : 1 ≤ σ := by omega
  let V := composeDAryUGVerifier hq1 hσ1 B T
  rw [isPromiseNPHard_iff_threeSAT_reducible] at hOuter
  rcases hOuter with ⟨red, hred_poly, hred_yes, hred_no⟩
  rcases hred_poly.exists_output_length_poly with ⟨P, hP⟩
  rcases log_poly_le_linear_log P with ⟨D, hD⟩
  let C_out := D + (T.numCoins + 1 + B)
  refine ⟨C_out, V.pullback hred_poly, fun Φ ↦ ?_, fun Φ hΦ ↦ ?_, fun Φ hΦ ↦ ?_⟩
  · rw [PCPVerifier.pullback_numCoins]
    dsimp only [V, composeDAryUGVerifier, outerCoinCount]
    have hb := (bitLenNat_bounds (red Φ).constraints.length).2
    have hlog1 := Nat.log_mono_right (b := 2) (length_encodeDAryUG_ge_constraints hq1 (red Φ))
    have hlog2 := Nat.log_mono_right (b := 2) (hP Φ)
    have htot : Nat.log 2 (red Φ).constraints.length ≤
        D * Nat.log 2 (encodeThreeSAT Φ).length + D :=
      hlog1.trans (hlog2.trans (hD (encodeThreeSAT Φ).length))
    dsimp only [C_out]; nlinarith
  · rcases hred_yes Φ hΦ with ⟨hdist, hne, hstrong⟩
    rw [PCPVerifier.pullback_maxAcceptProb]
    exact composeDAryUGVerifier_completeness hq1 hσ1 B hc_in_nn T hComplete (red Φ) hdist hne
      hstrong
  · rcases hred_no Φ hΦ with ⟨hdist, hne, hweak⟩
    rw [PCPVerifier.pullback_maxAcceptProb]
    by_contra! hgt
    have hlb := composeDAryUGVerifier_soundness hq hσ B d_deg hd_deg hs_in_nn hε_pos hτ_pos T
      hSound
      (red Φ) hdist hne hgt.le
    linarith

end Composition

end Computability
