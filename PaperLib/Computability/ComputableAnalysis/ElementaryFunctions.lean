module

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import PaperLib.Computability.ComputableAnalysis.OracleReal

import PaperLib.Computability.Primrec.Arithmetic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Computability of Trigonometric Functions, $\pi$, and Effective Root Finding

This module extends computable real analysis over `cauchyRepReal` and dyadic real oracles
(`PaperLib.Computability.ComputableAnalysis.CauchyReal` and
`PaperLib.Computability.ComputableAnalysis.OracleReal`) with:

1. **Trigonometric functions and $\pi$**: uniform `(cauchyRepReal, cauchyRepReal)`-computability and
   uniform oracle computability of `Real.sin` and `Real.cos` on $\mathbb{R}$ and on arbitrary
   subsets $S \subseteq \mathbb{R}$, closure of uniform and pointwise oracle-computable functions
   under $\sin$ and $\cos$, and computability of $\pi$ under both `cauchyRepReal` and
   `IsOracleComputableReal` via Machin's identity
   $\frac{\pi}{4} = 4 \arctan \frac{1}{5} - \arctan \frac{1}{239}$.
2. **Effective trisection root-finding theorem (Weihrauch Intermediate Value Theorem)**:
   `exists_computable_root_of_strictAnti`, `exists_computablePoint_root_of_strictAnti`,
   `exists_computable_root_of_strictMono`, and `exists_computablePoint_root_of_strictMono`,
   producing a $(\nu_{\mathbb{N}}, \rho_C)$-computable root sequence $r_i \in (a_i, b_i)$ for any
   computable family of continuous, strictly antitone or monotone functions
   $F_i \colon [a_i, b_i] \to \mathbb{R}$ with opposite endpoint signs and effective rational
   approximations $Q(i, q, s)$ within $2^{-s}$, instantiated on the Dottie constant $\cos x = x$
   (`isComputablePoint_dottie`).
3. **Planar subspace computability under boundary guards and local Lipschitz bounds**:
   `isComputableMap_prod_subtype_real_of_approx` and `isComputableMap_prod_subtype_of_approx`,
   showing that maps on subsets $U \subseteq \mathbb{R}^2$ admitting a computable rational
   boundary-distance guard, a computable local Lipschitz exponent on guarded boxes, and a computable
   rational approximation are computable on `(cauchyRepReal.prod cauchyRepReal).subtype (· ∈ U)`,
   instantiated on a piecewise locally Lipschitz map away from $y = 0$
   (`isComputableMap_planarDivSign`).

## Main declarations

- `Computability.isComputableMap_realSin`, `Computability.isComputableMap_realCos`,
  `Computability.isOracleComputableOn_realSin`, `Computability.isOracleComputableOn_realCos`,
  `Computability.IsOracleComputableOn.sin`, `Computability.IsOracleComputableAt.sin`,
  `Computability.IsOracleComputableOn.cos`, `Computability.IsOracleComputableAt.cos`,
  `Computability.isComputablePoint_pi`, `Computability.isOracleComputableReal_pi`.
- `Computability.exists_computable_root_of_strictAnti`,
  `Computability.exists_computablePoint_root_of_strictAnti`,
  `Computability.exists_computable_root_of_strictMono`,
  `Computability.exists_computablePoint_root_of_strictMono`,
  `Computability.isComputablePoint_dottie`.
- `Computability.isComputableMap_prod_subtype_real_of_approx`,
  `Computability.isComputableMap_prod_subtype_of_approx`,
  `Computability.isComputableMap_planarDivSign`.
-/

public section

open scoped Topology

namespace Computability

open Weihrauch

/-! ### Private rational combinators, prefix-consistent step realizers, and series tail bounds -/

section PrivateHelpers

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private lemma getD_eq_of_isPrefix {u v : List ℕ} (huv : u <+: v) {k : ℕ} (hk : k < u.length) :
    v.getD k 0 = u.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hk.trans_le huv.length_le), List.getElem?_eq_getElem hk,
    Option.getD_some, Option.getD_some, huv.getElem hk]

private lemma tendsto_two_zpow_neg :
    Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg, zpow_natCast, inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)

private lemma rat_abs_le_natAbs_num (q : ℚ) : |(q : ℝ)| ≤ (q.num.natAbs : ℝ) := by
  rw [Rat.cast_def q, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q.den : ℝ)),
    ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast q.den_pos)

private lemma computable_decide_rat_rel {α : Type*} [Primcodable α] {R : ℚ × ℚ → Prop}
    [DecidablePred R] (hR : ComputablePred R) {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (R (f a, g a)) := by
  obtain ⟨b, hb, heq⟩ := ComputablePred.computable_iff.mp
    (ComputablePred.computable_of_manyOneReducible ⟨_, hf.pair hg, fun _ ↦ Iff.rfl⟩ hR)
  exact hb.of_eq fun a ↦ Bool.eq_iff_iff.mpr (by simpa using (congrFun heq a).symm)

private lemma computable_decide_rat_lt {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a < g a) :=
  computable_decide_rat_rel computablePred_rat_lt hf hg

private lemma computable_decide_rat_le {α : Type*} [Primcodable α] {f g : α → ℚ}
    (hf : Computable f) (hg : Computable g) : Computable fun a ↦ decide (f a ≤ g a) :=
  computable_decide_rat_rel computablePred_rat_le hf hg

private lemma computable_rat_sum_range {α : Type*} [Primcodable α] {b : α → ℕ} {g : α → ℕ → ℚ}
    (hb : Computable b) (hg : Computable₂ g) :
    Computable fun a ↦ ∑ i ∈ Finset.range (b a), g a i := by
  refine (Computable.nat_rec hb (Computable.const (0 : ℚ))
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ ?_
  induction b a with
  | zero => simp
  | succ k ih => simp [Finset.sum_range_succ, ih]

private lemma isComputableMap_subtype_of_prefixConsistent_step {X : Type*}
    {δX : Representation X} {P : X → Prop} {step : List ℕ → ℕ → Option ℕ}
    (hcomp : Computable₂ step) (hcons : IsPrefixConsistent step) (g : {x : X // P x} → ℝ)
    (hex : ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ δX p → ∀ (hPx : P x) (m : ℕ),
      ∃ n q, step (prefixWord p n) m = some (encodeRat q) ∧
        |g ⟨x, hPx⟩ - (q : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsComputableMap (δX.subtype P) cauchyRepReal (g : {x : X // P x} →. ℝ) := by
  refine isComputableMap_iff.mpr ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hcomp,
      hcons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
  have hxp' : x.1 ∈ δX p := Representation.mem_subtype_iff.mp hxp
  have hdom : ∀ m : ℕ, ∃ n : ℕ, (step (prefixWord p n) m).isSome := fun m ↦
    let ⟨n, _, hn, _⟩ := hex hxp' x.2 m; ⟨n, by simp [hn]⟩
  let qStream : ℕ → ℕ := fun m ↦
    (step (prefixWord p (Nat.find (hdom m))) m).get (Nat.find_spec (hdom m))
  have hspec_eq : ∀ m n q, step (prefixWord p n) m = some (encodeRat q) →
      qStream m = encodeRat q := fun m n q hn ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (hdom m))
    have hc := isPrefixConsistent_iff.mp hcons
    have heq := hc (prefixWord_isPrefix_iff.mpr (le_max_left n (Nat.find (hdom m)))) hn
    have heq' := hc (prefixWord_isPrefix_iff.mpr (le_max_right n (Nat.find (hdom m)))) hb
    simp [qStream, hb, (Option.some.inj (heq.symm.trans heq')).symm]
  refine ⟨qStream, hcons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun m ↦ ?_,
    mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
  · obtain ⟨n, q, hn, -⟩ := hex hxp' x.2 m; exact ⟨n, by rwa [hspec_eq m n q hn]⟩
  · obtain ⟨n, q, hn, hle⟩ := hex hxp' x.2 m; rwa [hspec_eq m n q hn, ofNat_encodeRat]

private lemma isComputableMap_cauchyRepReal_of_req_val {X : Type*} {δX : Representation X}
    {f : X → ℝ} {req : List ℕ → ℕ → ℕ} {val : List ℕ → ℕ → ℚ} {R : (ℕ → ℕ) → ℕ → ℚ}
    (hreq_comp : Computable₂ req) (hval_comp : Computable₂ val)
    (hreq_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄, u <+: v → req u m ≤ u.length → req v m = req u m)
    (hval_pref : ∀ ⦃u v : List ℕ⦄ ⦃m : ℕ⦄, u <+: v → req u m ≤ u.length → val v m = val u m)
    (heval : ∀ (p : ℕ → ℕ) (m : ℕ), ∃ n : ℕ, req (prefixWord p n) m ≤ n ∧
      val (prefixWord p n) m = R p m)
    (herr : ∀ ⦃p : ℕ → ℕ⦄ ⦃x : X⦄, x ∈ δX p → ∀ m : ℕ,
      |f x - (R p m : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1))) :
    IsComputableMap δX cauchyRepReal (f : X →. ℝ) := by
  let Φ : (ℕ → ℕ) → (ℕ → ℕ) := fun p m ↦ encodeRat (R p m)
  have hF : IsType2Computable (fun p : ℕ → ℕ ↦ Part.some (Φ p)) :=
    IsType2Computable.of_req_out (out := fun w m ↦ encodeRat (val w m)) hreq_comp
      (Computable.encode.comp hval_comp).to₂ hreq_pref
      (fun _ _ _ huv hle ↦ congrArg encodeRat (hval_pref huv hle))
      (fun p m ↦ let ⟨n, hle, hv⟩ := heval p m; ⟨n, hle, congrArg encodeRat hv⟩)
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (Φ p), hF,
    isRealizer_lift_iff.mpr fun p x hxp ↦ ⟨Φ p, Part.mem_some _, ?_⟩⟩
  refine mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
  rw [show Denumerable.ofNat ℚ (Φ p m) = R p m from ofNat_encodeRat (R p m)]
  exact herr hxp m

private lemma series_tail_bound {g : ℕ → ℝ} {S C : ℝ} (hg : HasSum g S)
    (N : ℕ) (hbnd : ∀ k : ℕ, |g (k + N)| ≤ C * (1 / 2 : ℝ) ^ k) :
    |S - ∑ n ∈ Finset.range N, g n| ≤ 2 * C := by
  have hshift : HasSum (fun k : ℕ ↦ g (k + N)) (S - ∑ n ∈ Finset.range N, g n) :=
    (hasSum_nat_add_iff' N).mpr hg
  rw [← hshift.tsum_eq]
  have hmaj : Summable (fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_two).mul_left C
  have hsum_norm : Summable (fun k : ℕ ↦ ‖g (k + N)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hbnd k) hmaj
  calc |∑' k : ℕ, g (k + N)|
      = ‖∑' k : ℕ, g (k + N)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖g (k + N)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, C * (1 / 2 : ℝ) ^ k :=
        hsum_norm.tsum_le_tsum (fun k ↦ by simpa only [Real.norm_eq_abs] using hbnd k) hmaj
    _ = C * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
    _ = 2 * C := by rw [tsum_geometric_two]; ring

private noncomputable def termBound (B k : ℕ) : ℝ := (B : ℝ) ^ k / (k.factorial : ℝ)

private lemma termBound_nonneg (B k : ℕ) : 0 ≤ termBound B k := by
  dsimp only [termBound]; positivity

private lemma termBound_succ (B k : ℕ) :
    termBound B (k + 1) = ((B : ℝ) / (k + 1 : ℝ)) * termBound B k := by
  dsimp only [termBound]; rw [pow_succ, Nat.factorial_succ]; push_cast; field_simp

private lemma termBound_le_two_pow (B k : ℕ) : termBound B k ≤ (2 : ℝ) ^ (B * k) := by
  induction k with
  | zero => simp [termBound]
  | succ k ih =>
    have hB : (B : ℝ) ≤ (2 : ℝ) ^ B := by exact_mod_cast Nat.lt_two_pow_self.le
    have hdiv : (B : ℝ) / (k + 1 : ℝ) ≤ (2 : ℝ) ^ B :=
      (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos k)).trans hB
    calc termBound B (k + 1)
        = ((B : ℝ) / (k + 1 : ℝ)) * termBound B k := termBound_succ B k
      _ ≤ (2 : ℝ) ^ B * (2 : ℝ) ^ (B * k) :=
          mul_le_mul hdiv ih (termBound_nonneg B k) (by positivity)
      _ = (2 : ℝ) ^ (B * (k + 1)) := by rw [← pow_add, mul_add, mul_one, add_comm]

private lemma termBound_add_le (B r : ℕ) :
    termBound B (2 * B + r) ≤ (2 : ℝ) ^ (2 * (B * B)) * (1 / 2 : ℝ) ^ r := by
  induction r with
  | zero =>
    rw [add_zero, pow_zero, mul_one]
    exact (termBound_le_two_pow B (2 * B)).trans_eq (by ring_nf)
  | succ r ih =>
    have hdiv : (B : ℝ) / (2 * B + r + 1 : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      norm_cast; omega
    calc termBound B (2 * B + (r + 1))
        = ((B : ℝ) / (2 * B + r + 1 : ℝ)) * termBound B (2 * B + r) := by
          rw [show 2 * B + (r + 1) = (2 * B + r) + 1 by omega, termBound_succ]; push_cast; rfl
      _ ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 * (B * B)) * (1 / 2 : ℝ) ^ r) :=
          mul_le_mul hdiv ih (termBound_nonneg B _) (by positivity)
      _ = (2 : ℝ) ^ (2 * (B * B)) * (1 / 2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring

private def sinPoly (q : ℚ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, (-1 : ℚ) ^ n * q ^ (2 * n + 1) / ((2 * n + 1).factorial : ℚ)

private def cosPoly (q : ℚ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, (-1 : ℚ) ^ n * q ^ (2 * n) / ((2 * n).factorial : ℚ)

private lemma computable_sinPoly : Computable₂ sinPoly := by
  have h2n : Computable fun p : (ℚ × ℕ) × ℕ ↦ 2 * p.2 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd
  have h2n1 : Computable fun p : (ℚ × ℕ) × ℕ ↦ 2 * p.2 + 1 := Primrec.succ.to_comp.comp h2n
  have hsign : Computable fun p : (ℚ × ℕ) × ℕ ↦ (-1 : ℚ) ^ p.2 :=
    computable_rat_pow.comp (Computable.const (-1 : ℚ)) Computable.snd
  have hpow : Computable fun p : (ℚ × ℕ) × ℕ ↦ p.1.1 ^ (2 * p.2 + 1) :=
    computable_rat_pow.comp (Computable.fst.comp Computable.fst) h2n1
  have hfac : Computable fun p : (ℚ × ℕ) × ℕ ↦ ((2 * p.2 + 1).factorial : ℚ) :=
    computable_rat_ofNat.comp (Primrec.nat_factorial.to_comp.comp h2n1)
  exact (computable_rat_sum_range Computable.snd
    (computable_rat_div.comp (computable_rat_mul.comp hsign hpow) hfac).to₂).to₂

private lemma computable_cosPoly : Computable₂ cosPoly := by
  have h2n : Computable fun p : (ℚ × ℕ) × ℕ ↦ 2 * p.2 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd
  have hsign : Computable fun p : (ℚ × ℕ) × ℕ ↦ (-1 : ℚ) ^ p.2 :=
    computable_rat_pow.comp (Computable.const (-1 : ℚ)) Computable.snd
  have hpow : Computable fun p : (ℚ × ℕ) × ℕ ↦ p.1.1 ^ (2 * p.2) :=
    computable_rat_pow.comp (Computable.fst.comp Computable.fst) h2n
  have hfac : Computable fun p : (ℚ × ℕ) × ℕ ↦ ((2 * p.2).factorial : ℚ) :=
    computable_rat_ofNat.comp (Primrec.nat_factorial.to_comp.comp h2n)
  exact (computable_rat_sum_range Computable.snd
    (computable_rat_div.comp (computable_rat_mul.comp hsign hpow) hfac).to₂).to₂

private lemma trig_tail_pow_le (B m j : ℕ) (hj : 2 * B + (2 * (B * B) + m + 3) ≤ j) :
    termBound B j ≤ (2 : ℝ) ^ (-((m : ℤ) + 3)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * B ≤ j by omega)
  have hr : 2 * (B * B) + m + 3 ≤ r := by omega
  have h1 : (1 / 2 : ℝ) ^ r ≤ (1 / 2 : ℝ) ^ (2 * (B * B) + m + 3) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hr
  refine (termBound_add_le B r).trans
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_)
  rw [one_div, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
    ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1; omega

private lemma sinPoly_err {q : ℚ} {B m : ℕ} (hq : |(q : ℝ)| ≤ (B : ℝ)) :
    |Real.sin (q : ℝ) - (sinPoly q (B + B * B + m + 4) : ℝ)| ≤
      (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
  set N := B + B * B + m + 4
  have hcast : (sinPoly q N : ℝ) = ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * (q : ℝ) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
    push_cast [sinPoly]; rfl
  rw [hcast]
  have htb : ∀ k : ℕ, |(-1 : ℝ) ^ (k + N) * (q : ℝ) ^ (2 * (k + N) + 1) /
      ((2 * (k + N) + 1).factorial : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 3)) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * (k + N) + 1).factorial : ℝ))]
    have hpow : |(q : ℝ)| ^ (2 * (k + N) + 1) / ((2 * (k + N) + 1).factorial : ℝ) ≤
        termBound B (2 * (k + N) + 1) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hq _) (by positivity)
    have hidx : 2 * B + (2 * (B * B) + (m + k) + 3) ≤ 2 * (k + N) + 1 := by dsimp only [N]; omega
    refine hpow.trans ((trig_tail_pow_le B (m + k) _ hidx).trans_eq ?_)
    rw [show -(((m + k : ℕ) : ℤ) + 3) = -((m : ℤ) + 3) - (k : ℤ) by omega,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  refine (series_tail_bound (Real.hasSum_sin (q : ℝ)) N htb).trans_eq ?_
  rw [show -((m : ℤ) + 3) = -((m : ℤ) + 2) - 1 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private lemma cosPoly_err {q : ℚ} {B m : ℕ} (hq : |(q : ℝ)| ≤ (B : ℝ)) :
    |Real.cos (q : ℝ) - (cosPoly q (B + B * B + m + 4) : ℝ)| ≤
      (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
  set N := B + B * B + m + 4
  have hcast : (cosPoly q N : ℝ) = ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * (q : ℝ) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    push_cast [cosPoly]; rfl
  rw [hcast]
  have htb : ∀ k : ℕ, |(-1 : ℝ) ^ (k + N) * (q : ℝ) ^ (2 * (k + N)) /
      ((2 * (k + N)).factorial : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 3)) * (1 / 2 : ℝ) ^ k := by
    intro k
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * (k + N)).factorial : ℝ))]
    have hpow : |(q : ℝ)| ^ (2 * (k + N)) / ((2 * (k + N)).factorial : ℝ) ≤
        termBound B (2 * (k + N)) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hq _) (by positivity)
    have hidx : 2 * B + (2 * (B * B) + (m + k) + 3) ≤ 2 * (k + N) := by dsimp only [N]; omega
    refine hpow.trans ((trig_tail_pow_le B (m + k) _ hidx).trans_eq ?_)
    rw [show -(((m + k : ℕ) : ℤ) + 3) = -((m : ℤ) + 3) - (k : ℤ) by omega,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, one_div, inv_pow]
  refine (series_tail_bound (Real.hasSum_cos (q : ℝ)) N htb).trans_eq ?_
  rw [show -((m : ℤ) + 3) = -((m : ℤ) + 2) - 1 by omega,
    zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private def arctanPoly (q : ℚ) (N : ℕ) : ℚ :=
  ∑ n ∈ Finset.range N, (-1 : ℚ) ^ n * q ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℚ)

private lemma computable_arctanPoly : Computable₂ arctanPoly := by
  have h2n1 : Computable fun p : (ℚ × ℕ) × ℕ ↦ 2 * p.2 + 1 :=
    Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
  have hsign : Computable fun p : (ℚ × ℕ) × ℕ ↦ (-1 : ℚ) ^ p.2 :=
    computable_rat_pow.comp (Computable.const (-1 : ℚ)) Computable.snd
  have hpow : Computable fun p : (ℚ × ℕ) × ℕ ↦ p.1.1 ^ (2 * p.2 + 1) :=
    computable_rat_pow.comp (Computable.fst.comp Computable.fst) h2n1
  have hden : Computable fun p : (ℚ × ℕ) × ℕ ↦ ((2 * p.2 + 1 : ℕ) : ℚ) :=
    computable_rat_ofNat.comp h2n1
  exact (computable_rat_sum_range Computable.snd
    (computable_rat_div.comp (computable_rat_mul.comp hsign hpow) hden).to₂).to₂

private lemma arctanPoly_err {q : ℚ} (hq : |(q : ℝ)| ≤ 1 / 5) (N : ℕ) :
    |Real.arctan (q : ℝ) - (arctanPoly q N : ℝ)| ≤ 2 * (1 / 16 : ℝ) ^ N := by
  have hnorm : ‖(q : ℝ)‖ < 1 := by rw [Real.norm_eq_abs]; linarith
  have hcast : (arctanPoly q N : ℝ) = ∑ n ∈ Finset.range N,
      (-1 : ℝ) ^ n * (q : ℝ) ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ) := by
    push_cast [arctanPoly]; rfl
  rw [hcast]
  refine series_tail_bound (Real.hasSum_arctan hnorm) N fun k ↦ ?_
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * (k + N) + 1 : ℕ) : ℝ))]
  have hden1 : (1 : ℝ) ≤ ((2 * (k + N) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hdiv : |(q : ℝ)| ^ (2 * (k + N) + 1) / ((2 * (k + N) + 1 : ℕ) : ℝ) ≤
      (1 / 5 : ℝ) ^ (2 * (k + N) + 1) :=
    (div_le_self (by positivity) hden1).trans (pow_le_pow_left₀ (abs_nonneg _) hq _)
  have hexp : 2 * N + k ≤ 2 * (k + N) + 1 := by omega
  have hpow : (1 / 5 : ℝ) ^ (2 * (k + N) + 1) ≤ (1 / 5 : ℝ) ^ (2 * N + k) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hexp
  have h16 : (1 / 5 : ℝ) ^ (2 * N) ≤ (1 / 16 : ℝ) ^ N := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) N
  have h2 : (1 / 5 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) (by norm_num) k
  refine hdiv.trans (hpow.trans ?_)
  rw [pow_add]
  exact mul_le_mul h16 h2 (by positivity) (by positivity)

private def piApprox (m : ℕ) : ℚ :=
  16 * arctanPoly (1 / 5) (m + 3) - 4 * arctanPoly (1 / 239) (m + 3)

private lemma computable_piApprox : Computable piApprox := by
  have hm3 : Computable fun m : ℕ ↦ m + 3 :=
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3)
  exact computable_rat_sub.comp
    (computable_rat_mul.comp (Computable.const 16)
      (computable_arctanPoly.comp (Computable.const (1 / 5 : ℚ)) hm3))
    (computable_rat_mul.comp (Computable.const 4)
      (computable_arctanPoly.comp (Computable.const (1 / 239 : ℚ)) hm3))

private lemma piApprox_err (m : ℕ) :
    |Real.pi - (piApprox m : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
  have hmachin : Real.pi = 16 * Real.arctan ((1 / 5 : ℚ) : ℝ) -
      4 * Real.arctan ((1 / 239 : ℚ) : ℝ) := by
    have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    push_cast; rw [one_div, one_div]; linarith
  have h5 : |((1 / 5 : ℚ) : ℝ)| ≤ 1 / 5 := by push_cast; norm_num
  have h239 : |((1 / 239 : ℚ) : ℝ)| ≤ 1 / 5 := by push_cast; norm_num
  have e5 := arctanPoly_err h5 (m + 3)
  have e239 := arctanPoly_err h239 (m + 3)
  rw [hmachin]
  have hcast : (piApprox m : ℝ) =
      16 * (arctanPoly (1 / 5) (m + 3) : ℝ) - 4 * (arctanPoly (1 / 239) (m + 3) : ℝ) := by
    push_cast [piApprox]; rfl
  rw [hcast]
  have htri : |(16 * Real.arctan ((1 / 5 : ℚ) : ℝ) - 4 * Real.arctan ((1 / 239 : ℚ) : ℝ)) -
      (16 * (arctanPoly (1 / 5) (m + 3) : ℝ) - 4 * (arctanPoly (1 / 239) (m + 3) : ℝ))| ≤
      16 * |Real.arctan ((1 / 5 : ℚ) : ℝ) - (arctanPoly (1 / 5) (m + 3) : ℝ)| +
        4 * |Real.arctan ((1 / 239 : ℚ) : ℝ) - (arctanPoly (1 / 239) (m + 3) : ℝ)| := by
    have heq : (16 * Real.arctan ((1 / 5 : ℚ) : ℝ) - 4 * Real.arctan ((1 / 239 : ℚ) : ℝ)) -
        (16 * (arctanPoly (1 / 5) (m + 3) : ℝ) - 4 * (arctanPoly (1 / 239) (m + 3) : ℝ)) =
        16 * (Real.arctan ((1 / 5 : ℚ) : ℝ) - (arctanPoly (1 / 5) (m + 3) : ℝ)) +
          (-4) * (Real.arctan ((1 / 239 : ℚ) : ℝ) - (arctanPoly (1 / 239) (m + 3) : ℝ)) := by
      ring
    rw [heq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16),
      abs_of_neg (by norm_num : (-4 : ℝ) < 0), neg_neg]
  have hcomb : 16 * (2 * (1 / 16 : ℝ) ^ (m + 3)) + 4 * (2 * (1 / 16 : ℝ) ^ (m + 3)) ≤
      (2 : ℝ) ^ (-((m : ℤ) + 1)) := by
    have hpow : (1 / 16 : ℝ) ^ (m + 3) = (2 : ℝ) ^ (-(4 * ((m : ℤ) + 3))) := by
      rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℤ) by norm_num, ← zpow_natCast, ← zpow_mul]
      congr 1
    calc 16 * (2 * (1 / 16 : ℝ) ^ (m + 3)) + 4 * (2 * (1 / 16 : ℝ) ^ (m + 3))
        = 40 * (1 / 16 : ℝ) ^ (m + 3) := by ring
      _ ≤ 64 * (1 / 16 : ℝ) ^ (m + 3) := by gcongr; norm_num
      _ = (2 : ℝ) ^ (6 : ℤ) * (2 : ℝ) ^ (-(4 * ((m : ℤ) + 3))) := by
          rw [hpow, show (64 : ℝ) = (2 : ℝ) ^ (6 : ℤ) by norm_num]
      _ = (2 : ℝ) ^ (6 - 4 * ((m : ℤ) + 3)) := by
          rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
      _ ≤ (2 : ℝ) ^ (-((m : ℤ) + 1)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
  linarith [mul_le_mul_of_nonneg_left e5 (by norm_num : (0 : ℝ) ≤ 16),
    mul_le_mul_of_nonneg_left e239 (by norm_num : (0 : ℝ) ≤ 4)]

end PrivateHelpers

/-! ### Computability of `Real.sin`, `Real.cos`, and `Real.pi` -/

section TrigonometricAndPi

/-- Real sine `Real.sin` is `(cauchyRepReal, cauchyRepReal)`-computable on `ℝ`. -/
theorem isComputableMap_realSin :
    IsComputableMap cauchyRepReal cauchyRepReal (Real.sin : ℝ →. ℝ) := by
  let q0Of : List ℕ → ℚ := fun w ↦ Denumerable.ofNat ℚ (w.getD 0 0)
  let qjOf : List ℕ → ℕ → ℚ := fun w m ↦ Denumerable.ofNat ℚ (w.getD (m + 2) 0)
  let bOf : List ℕ → ℕ := fun w ↦ (q0Of w).num.natAbs + 1
  have hq0 : Computable fun p : List ℕ × ℕ ↦ q0Of p.1 :=
    (Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0))
  have hqj : Computable fun p : List ℕ × ℕ ↦ qjOf p.1 p.2 :=
    (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)))
  have hb : Computable fun p : List ℕ × ℕ ↦ bOf p.1 :=
    Primrec.nat_add.to_comp.comp
      (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp hq0)) (Computable.const 1)
  have hN : Computable fun p : List ℕ × ℕ ↦ bOf p.1 + bOf p.1 * bOf p.1 + p.2 + 4 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hb (Primrec.nat_mul.to_comp.comp hb hb)) Computable.snd)
      (Computable.const 4)
  refine isComputableMap_cauchyRepReal_of_req_val
    (req := fun _ m ↦ m + 3)
    (val := fun w m ↦ sinPoly (qjOf w m) (bOf w + bOf w * bOf w + m + 4))
    (R := fun p m ↦
      let B := (Denumerable.ofNat ℚ (p 0)).num.natAbs + 1
      sinPoly (Denumerable.ofNat ℚ (p (m + 2))) (B + B * B + m + 4))
    (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 3)).to₂
    (computable_sinPoly.comp hqj hN).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun u v m huv hle ↦ by
      have := huv.length_le
      have h0 : v.getD 0 0 = u.getD 0 0 := getD_eq_of_isPrefix huv (by omega)
      have hj : v.getD (m + 2) 0 = u.getD (m + 2) 0 := getD_eq_of_isPrefix huv (by omega)
      dsimp only [q0Of, qjOf, bOf]; rw [h0, hj])
    (fun p m ↦ ⟨m + 3, le_rfl, by
      dsimp only [q0Of, qjOf, bOf]
      rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0]⟩)
    fun p x hxp m ↦ ?_
  set q0 := Denumerable.ofNat ℚ (p 0)
  set qj := Denumerable.ofNat ℚ (p (m + 2))
  set B := q0.num.natAbs + 1
  have hq0j : |(q0 : ℝ) - (qj : ℝ)| ≤ 1 := by
    simpa only [Nat.cast_zero, neg_zero, zpow_zero] using
      (isRapidCauchyRat_iff.mp (mem_cauchyRepReal_iff.mp hxp).1) (Nat.zero_le (m + 2))
  have hqj_le : |(qj : ℝ)| ≤ (B : ℝ) := by
    have htri : |(qj : ℝ)| ≤ |(qj : ℝ) - (q0 : ℝ)| + |(q0 : ℝ)| := by
      simpa only [sub_zero] using abs_sub_le (qj : ℝ) (q0 : ℝ) 0
    rw [abs_sub_comm] at hq0j
    have hBcast : (B : ℝ) = (q0.num.natAbs : ℝ) + 1 := by push_cast [B]; rfl
    linarith [rat_abs_le_natAbs_num q0]
  have hlip : |Real.sin x - Real.sin (qj : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) :=
    (Real.abs_sin_sub_sin_le x (qj : ℝ)).trans
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
        abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (m + 2))
  have hpoly := sinPoly_err (B := B) (m := m) hqj_le
  have htri := abs_sub_le (Real.sin x) (Real.sin (qj : ℝ))
    (sinPoly qj (B + B * B + m + 4) : ℝ)
  have h2m : (2 : ℝ) ^ (-((m : ℤ) + 1)) =
      (2 : ℝ) ^ (-((m : ℤ) + 2)) + (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    rw [show -((m : ℤ) + 1) = -((m : ℤ) + 2) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  linarith

/-- Real cosine `Real.cos` is `(cauchyRepReal, cauchyRepReal)`-computable on `ℝ`. -/
theorem isComputableMap_realCos :
    IsComputableMap cauchyRepReal cauchyRepReal (Real.cos : ℝ →. ℝ) := by
  let q0Of : List ℕ → ℚ := fun w ↦ Denumerable.ofNat ℚ (w.getD 0 0)
  let qjOf : List ℕ → ℕ → ℚ := fun w m ↦ Denumerable.ofNat ℚ (w.getD (m + 2) 0)
  let bOf : List ℕ → ℕ := fun w ↦ (q0Of w).num.natAbs + 1
  have hq0 : Computable fun p : List ℕ × ℕ ↦ q0Of p.1 :=
    (Computable.ofNat ℚ).comp
      ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst (Computable.const 0))
  have hqj : Computable fun p : List ℕ × ℕ ↦ qjOf p.1 p.2 :=
    (Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)))
  have hb : Computable fun p : List ℕ × ℕ ↦ bOf p.1 :=
    Primrec.nat_add.to_comp.comp
      (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp hq0)) (Computable.const 1)
  have hN : Computable fun p : List ℕ × ℕ ↦ bOf p.1 + bOf p.1 * bOf p.1 + p.2 + 4 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hb (Primrec.nat_mul.to_comp.comp hb hb)) Computable.snd)
      (Computable.const 4)
  refine isComputableMap_cauchyRepReal_of_req_val
    (req := fun _ m ↦ m + 3)
    (val := fun w m ↦ cosPoly (qjOf w m) (bOf w + bOf w * bOf w + m + 4))
    (R := fun p m ↦
      let B := (Denumerable.ofNat ℚ (p 0)).num.natAbs + 1
      cosPoly (Denumerable.ofNat ℚ (p (m + 2))) (B + B * B + m + 4))
    (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 3)).to₂
    (computable_cosPoly.comp hqj hN).to₂
    (fun _ _ _ _ _ ↦ rfl)
    (fun u v m huv hle ↦ by
      have := huv.length_le
      have h0 : v.getD 0 0 = u.getD 0 0 := getD_eq_of_isPrefix huv (by omega)
      have hj : v.getD (m + 2) 0 = u.getD (m + 2) 0 := getD_eq_of_isPrefix huv (by omega)
      dsimp only [q0Of, qjOf, bOf]; rw [h0, hj])
    (fun p m ↦ ⟨m + 3, le_rfl, by
      dsimp only [q0Of, qjOf, bOf]
      rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0]⟩)
    fun p x hxp m ↦ ?_
  set q0 := Denumerable.ofNat ℚ (p 0)
  set qj := Denumerable.ofNat ℚ (p (m + 2))
  set B := q0.num.natAbs + 1
  have hq0j : |(q0 : ℝ) - (qj : ℝ)| ≤ 1 := by
    simpa only [Nat.cast_zero, neg_zero, zpow_zero] using
      (isRapidCauchyRat_iff.mp (mem_cauchyRepReal_iff.mp hxp).1) (Nat.zero_le (m + 2))
  have hqj_le : |(qj : ℝ)| ≤ (B : ℝ) := by
    have htri : |(qj : ℝ)| ≤ |(qj : ℝ) - (q0 : ℝ)| + |(q0 : ℝ)| := by
      simpa only [sub_zero] using abs_sub_le (qj : ℝ) (q0 : ℝ) 0
    rw [abs_sub_comm] at hq0j
    have hBcast : (B : ℝ) = (q0.num.natAbs : ℝ) + 1 := by push_cast [B]; rfl
    linarith [rat_abs_le_natAbs_num q0]
  have hlip : |Real.cos x - Real.cos (qj : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) :=
    (Real.abs_cos_sub_cos_le x (qj : ℝ)).trans
      (by simpa only [Nat.cast_add, Nat.cast_ofNat] using
        abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (m + 2))
  have hpoly := cosPoly_err (B := B) (m := m) hqj_le
  have htri := abs_sub_le (Real.cos x) (Real.cos (qj : ℝ))
    (cosPoly qj (B + B * B + m + 4) : ℝ)
  have h2m : (2 : ℝ) ^ (-((m : ℤ) + 1)) =
      (2 : ℝ) ^ (-((m : ℤ) + 2)) + (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    rw [show -((m : ℤ) + 1) = -((m : ℤ) + 2) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  linarith

/-- `Real.sin` is uniformly oracle-computable on any subset `S : Set ℝ`. -/
theorem isOracleComputableOn_realSin (S : Set ℝ) : IsOracleComputableOn Real.sin S :=
  isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mpr
    (isComputableMap_realSin.comp_total (isComputableMap_subtypeVal cauchyRepReal (· ∈ S)))

/-- `Real.cos` is uniformly oracle-computable on any subset `S : Set ℝ`. -/
theorem isOracleComputableOn_realCos (S : Set ℝ) : IsOracleComputableOn Real.cos S :=
  isOracleComputableOn_iff_isComputableMap_cauchyRepReal.mpr
    (isComputableMap_realCos.comp_total (isComputableMap_subtypeVal cauchyRepReal (· ∈ S)))

/-- Uniformly oracle-computable functions on `S` are closed under `Real.sin`. -/
theorem IsOracleComputableOn.sin {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S) :
    IsOracleComputableOn (fun x ↦ Real.sin (f x)) S :=
  (isOracleComputableOn_realSin Set.univ).comp hf (Set.mapsTo_univ _ _)

/-- Pointwise oracle-computable functions are closed under `Real.sin`. -/
theorem IsOracleComputableAt.sin {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x) :
    IsOracleComputableAt (fun y ↦ Real.sin (f y)) x :=
  isOracleComputableOn_singleton_iff.mp
    ((isOracleComputableOn_singleton_iff.mpr hf).sin)

/-- Uniformly oracle-computable functions on `S` are closed under `Real.cos`. -/
theorem IsOracleComputableOn.cos {f : ℝ → ℝ} {S : Set ℝ} (hf : IsOracleComputableOn f S) :
    IsOracleComputableOn (fun x ↦ Real.cos (f x)) S :=
  (isOracleComputableOn_realCos Set.univ).comp hf (Set.mapsTo_univ _ _)

/-- Pointwise oracle-computable functions are closed under `Real.cos`. -/
theorem IsOracleComputableAt.cos {f : ℝ → ℝ} {x : ℝ} (hf : IsOracleComputableAt f x) :
    IsOracleComputableAt (fun y ↦ Real.cos (f y)) x :=
  isOracleComputableOn_singleton_iff.mp
    ((isOracleComputableOn_singleton_iff.mpr hf).cos)

/-- `Real.pi` is a `cauchyRepReal`-computable real number. -/
theorem isComputablePoint_pi : cauchyRepReal.IsComputablePoint Real.pi := by
  refine Representation.isComputablePoint_iff.mpr
    ⟨fun m ↦ encodeRat (piApprox m), Computable.encode.comp computable_piApprox,
      mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_⟩
  rw [ofNat_encodeRat]; exact piApprox_err m

/-- `Real.pi` is an oracle-computable (dyadic-computable) real number. -/
theorem isOracleComputableReal_pi : IsOracleComputableReal Real.pi :=
  isOracleComputableReal_iff_isComputablePoint_cauchyRepReal.mpr isComputablePoint_pi

end TrigonometricAndPi

/-! ### Effective trisection root-finding theorem (Weihrauch Intermediate Value Theorem) -/

section TrisectionRootFinding

private def trisectTest (a b : ℕ → ℚ) (Q : ℕ → ℚ → ℕ → ℚ)
    (x : ℕ × ℚ × ℚ) (s : ℕ) : Bool :=
  let i := x.1; let u := x.2.1; let v := x.2.2
  let m₁ : ℚ := (2 * u + v) / 3; let m₂ : ℚ := (u + 2 * v) / 3
  !(decide (a i ≤ u ∧ u < v ∧ v ≤ b i)) ||
    (decide (Q i m₂ s < -(2 : ℚ) ^ (-(s : ℤ))) || decide ((2 : ℚ) ^ (-(s : ℤ)) < Q i m₁ s))

private lemma computable_trisectTest {a b : ℕ → ℚ} (ha : Computable a) (hb : Computable b)
    {Q : ℕ → ℚ → ℕ → ℚ} (hQ : Computable fun p : ℕ × ℚ × ℕ ↦ Q p.1 p.2.1 p.2.2) :
    Computable fun p : (ℕ × ℚ × ℚ) × ℕ ↦ trisectTest a b Q p.1 p.2 := by
  have hi : Computable fun p : (ℕ × ℚ × ℚ) × ℕ ↦ p.1.1 := Computable.fst.comp Computable.fst
  have hu : Computable fun p : (ℕ × ℚ × ℚ) × ℕ ↦ p.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hv : Computable fun p : (ℕ × ℚ × ℚ) × ℕ ↦ p.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hs : Computable fun p : (ℕ × ℚ × ℚ) × ℕ ↦ p.2 := Computable.snd
  have hm₁ := computable_rat_div.comp (computable_rat_add.comp
    (computable_rat_mul.comp (Computable.const 2) hu) hv) (Computable.const 3)
  have hm₂ := computable_rat_div.comp (computable_rat_add.comp hu
    (computable_rat_mul.comp (Computable.const 2) hv)) (Computable.const 3)
  have heps := computable_rat_zpow.comp (Computable.const 2)
    (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hs))
  have hq₂ := hQ.comp (hi.pair (hm₂.pair hs))
  have hq₁ := hQ.comp (hi.pair (hm₁.pair hs))
  have hbr := Primrec.not.to_comp.comp (Primrec.and.to_comp.comp
    (computable_decide_rat_le (ha.comp hi) hu)
    (Primrec.and.to_comp.comp (computable_decide_rat_lt hu hv)
      (computable_decide_rat_le hv (hb.comp hi))))
  have hc₂ := computable_decide_rat_lt hq₂ (computable_rat_neg.comp heps)
  have hc₁ := computable_decide_rat_lt heps hq₁
  refine (Primrec.or.to_comp.comp hbr (Primrec.or.to_comp.comp hc₂ hc₁)).of_eq fun p ↦ ?_
  dsimp only [trisectTest, Function.comp_apply, Int.ofNat_eq_natCast]
  simp only [Bool.decide_and]

private lemma trisectTest_exists {a b : ℕ → ℚ} {F : ℕ → ℝ → ℝ}
    (hanti : ∀ i : ℕ, StrictAntiOn (F i) (Set.Icc (a i : ℝ) (b i : ℝ)))
    {Q : ℕ → ℚ → ℕ → ℚ}
    (happrox : ∀ (i : ℕ) (q : ℚ), a i ≤ q → q ≤ b i → ∀ s : ℕ,
      |F i q - (Q i q s : ℝ)| ≤ (2 : ℝ) ^ (-(s : ℤ)))
    (x : ℕ × ℚ × ℚ) : ∃ s : ℕ, trisectTest a b Q x s = true := by
  rcases x with ⟨i, u, v⟩
  by_cases huv : a i ≤ u ∧ u < v ∧ v ≤ b i
  · obtain ⟨hau, huvlt, hvb⟩ := huv
    set m₁ : ℚ := (2 * u + v) / 3
    set m₂ : ℚ := (u + 2 * v) / 3
    have hm₁_mem : (m₁ : ℝ) ∈ Set.Icc (a i : ℝ) (b i : ℝ) := by
      rw [Set.mem_Icc, Rat.cast_le, Rat.cast_le]
      exact ⟨by dsimp only [m₁]; linarith, by dsimp only [m₁]; linarith⟩
    have hm₂_mem : (m₂ : ℝ) ∈ Set.Icc (a i : ℝ) (b i : ℝ) := by
      rw [Set.mem_Icc, Rat.cast_le, Rat.cast_le]
      exact ⟨by dsimp only [m₂]; linarith, by dsimp only [m₂]; linarith⟩
    have hm12 : (m₁ : ℝ) < (m₂ : ℝ) := by
      rw [Rat.cast_lt]; dsimp only [m₁, m₂]; linarith
    have hF12 : F i (m₂ : ℝ) < F i (m₁ : ℝ) := hanti i hm₁_mem hm₂_mem hm12
    rcases lt_or_ge (F i (m₂ : ℝ)) 0 with hm₂ | hm₂
    · obtain ⟨s, hs⟩ := (tendsto_two_zpow_neg.eventually
        (gt_mem_nhds (by linarith : 0 < (-F i (m₂ : ℝ)) / 2))).exists
      have herr := (abs_sub_le_iff.mp (happrox i m₂ (by dsimp only [m₂]; linarith)
        (by dsimp only [m₂]; linarith) s)).2
      have hq : Q i ((u + 2 * v) / 3) s < -(2 : ℚ) ^ (-(s : ℤ)) := by
        change Q i m₂ s < -(2 : ℚ) ^ (-(s : ℤ))
        rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith
      have hbr : decide (a i ≤ u ∧ u < v ∧ v ≤ b i) = true :=
        decide_eq_true_eq.mpr ⟨hau, huvlt, hvb⟩
      have hq' : decide (Q i ((u + 2 * v) / 3) s < -(2 : ℚ) ^ (-(s : ℤ))) = true :=
        decide_eq_true_eq.mpr hq
      refine ⟨s, ?_⟩
      dsimp only [trisectTest]
      rw [hbr, hq']
      rfl
    · have hm₁ : 0 < F i (m₁ : ℝ) := lt_of_le_of_lt hm₂ hF12
      obtain ⟨s, hs⟩ := (tendsto_two_zpow_neg.eventually
        (gt_mem_nhds (by linarith : 0 < F i (m₁ : ℝ) / 2))).exists
      have herr := (abs_sub_le_iff.mp (happrox i m₁ (by dsimp only [m₁]; linarith)
        (by dsimp only [m₁]; linarith) s)).1
      have hq : (2 : ℚ) ^ (-(s : ℤ)) < Q i ((2 * u + v) / 3) s := by
        change (2 : ℚ) ^ (-(s : ℤ)) < Q i m₁ s
        rw [← Rat.cast_lt (K := ℝ)]; push_cast; linarith
      have hbr : decide (a i ≤ u ∧ u < v ∧ v ≤ b i) = true :=
        decide_eq_true_eq.mpr ⟨hau, huvlt, hvb⟩
      have hq' : decide ((2 : ℚ) ^ (-(s : ℤ)) < Q i ((2 * u + v) / 3) s) = true :=
        decide_eq_true_eq.mpr hq
      refine ⟨s, ?_⟩
      dsimp only [trisectTest]
      rw [hbr, hq']
      simp only [Bool.not_true, Bool.or_true]
  · exact ⟨0, by simp [trisectTest, huv]⟩

private lemma trisect_bracket_invariant {a b : ℕ → ℚ} (hab : ∀ i : ℕ, a i < b i)
    {F : ℕ → ℝ → ℝ}
    (hpos : ∀ i : ℕ, 0 < F i (a i))
    (hneg : ∀ i : ℕ, F i (b i) < 0)
    {Q : ℕ → ℚ → ℕ → ℚ}
    (happrox : ∀ (i : ℕ) (q : ℚ), a i ≤ q → q ≤ b i → ∀ s : ℕ,
      |F i q - (Q i q s : ℝ)| ≤ (2 : ℝ) ^ (-(s : ℤ)))
    (stepPair : ℕ → ℚ × ℚ → ℚ × ℚ)
    (hstep : ∀ i u v, a i ≤ u → u < v → v ≤ b i →
      ∃ s : ℕ, (Q i ((u + 2 * v) / 3) s < -(2 : ℚ) ^ (-(s : ℤ)) ∨
          (2 : ℚ) ^ (-(s : ℤ)) < Q i ((2 * u + v) / 3) s) ∧
        stepPair i (u, v) =
          if Q i ((u + 2 * v) / 3) s < -(2 : ℚ) ^ (-(s : ℤ))
          then (u, (u + 2 * v) / 3) else ((2 * u + v) / 3, v))
    (i t : ℕ) :
    let uv := Nat.rec (motive := fun _ ↦ ℚ × ℚ) (a i, b i) (fun _ p ↦ stepPair i p) t
    a i ≤ uv.1 ∧ uv.1 < uv.2 ∧ uv.2 ≤ b i ∧
      0 < F i (uv.1 : ℝ) ∧ F i (uv.2 : ℝ) < 0 ∧
      (uv.2 : ℝ) - (uv.1 : ℝ) = (2 / 3 : ℝ) ^ t * ((b i : ℝ) - (a i : ℝ)) := by
  induction t with
  | zero =>
    exact ⟨le_rfl, hab i, le_rfl, hpos i, hneg i, by simp⟩
  | succ t ih =>
    rcases ih with ⟨hau, huv, hvb, hFu, hFv, hlen⟩
    set u := (Nat.rec (motive := fun _ ↦ ℚ × ℚ) (a i, b i) (fun _ p ↦ stepPair i p) t).1
    set v := (Nat.rec (motive := fun _ ↦ ℚ × ℚ) (a i, b i) (fun _ p ↦ stepPair i p) t).2
    set m₁ : ℚ := (2 * u + v) / 3
    set m₂ : ℚ := (u + 2 * v) / 3
    obtain ⟨s, hs_or, hsp⟩ := hstep i u v hau huv hvb
    dsimp only
    change a i ≤ (stepPair i (u, v)).1 ∧ (stepPair i (u, v)).1 < (stepPair i (u, v)).2 ∧
      (stepPair i (u, v)).2 ≤ b i ∧ 0 < F i ((stepPair i (u, v)).1 : ℝ) ∧
      F i ((stepPair i (u, v)).2 : ℝ) < 0 ∧
      ((stepPair i (u, v)).2 : ℝ) - ((stepPair i (u, v)).1 : ℝ) =
        (2 / 3 : ℝ) ^ (t + 1) * ((b i : ℝ) - (a i : ℝ))
    rw [hsp]
    by_cases hc₂ : Q i m₂ s < -(2 : ℚ) ^ (-(s : ℤ))
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc₂ h]
      have herr := (abs_sub_le_iff.mp (happrox i m₂ (by dsimp only [m₂]; linarith)
        (by dsimp only [m₂]; linarith) s)).1
      have hc₂' : (Q i m₂ s : ℝ) < -(2 : ℝ) ^ (-(s : ℤ)) := by
        rw [← Rat.cast_lt (K := ℝ)] at hc₂; push_cast at hc₂; exact hc₂
      refine ⟨hau, by dsimp only [m₂]; linarith, by dsimp only [m₂]; linarith, hFu,
        by linarith, ?_⟩
      calc (m₂ : ℝ) - (u : ℝ)
          = (2 / 3 : ℝ) * ((v : ℝ) - (u : ℝ)) := by dsimp only [m₂]; push_cast; ring
        _ = (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ t * ((b i : ℝ) - (a i : ℝ))) := by rw [hlen]
        _ = (2 / 3 : ℝ) ^ (t + 1) * ((b i : ℝ) - (a i : ℝ)) := by rw [pow_succ]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc₂]
      have hc₁ : (2 : ℚ) ^ (-(s : ℤ)) < Q i m₁ s := hs_or.resolve_left hc₂
      have herr := (abs_sub_le_iff.mp (happrox i m₁ (by dsimp only [m₁]; linarith)
        (by dsimp only [m₁]; linarith) s)).2
      have hc₁' : (2 : ℝ) ^ (-(s : ℤ)) < (Q i m₁ s : ℝ) := by
        rw [← Rat.cast_lt (K := ℝ)] at hc₁; push_cast at hc₁; exact hc₁
      refine ⟨by dsimp only [m₁]; linarith, by dsimp only [m₁]; linarith, hvb,
        by linarith, hFv, ?_⟩
      calc (v : ℝ) - (m₁ : ℝ)
          = (2 / 3 : ℝ) * ((v : ℝ) - (u : ℝ)) := by dsimp only [m₁]; push_cast; ring
        _ = (2 / 3 : ℝ) * ((2 / 3 : ℝ) ^ t * ((b i : ℝ) - (a i : ℝ))) := by rw [hlen]
        _ = (2 / 3 : ℝ) ^ (t + 1) * ((b i : ℝ) - (a i : ℝ)) := by rw [pow_succ]; ring

private lemma mem_Ioo_of_bracket_root {a b u v r : ℝ}
    (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
    {f : ℝ → ℝ} (hanti : StrictAntiOn f (Set.Icc a b))
    (hFu : 0 < f u) (hFv : f v < 0) (hr : r ∈ Set.Icc a b) (hr0 : f r = 0) :
    u < r ∧ r < v := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hlt' := hanti hr hu hlt; linarith
    · linarith
  · by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hlt' := hanti hv hr hlt; linarith
    · linarith

private def trisectStepPair (Q : ℕ → ℚ → ℕ → ℚ) (findS : ℕ × ℚ × ℚ → ℕ)
    (i : ℕ) (uv : ℚ × ℚ) : ℚ × ℚ :=
  let s := findS (i, uv.1, uv.2)
  let m₁ : ℚ := (2 * uv.1 + uv.2) / 3
  let m₂ : ℚ := (uv.1 + 2 * uv.2) / 3
  if Q i m₂ s < -(2 : ℚ) ^ (-(s : ℤ)) then (uv.1, m₂) else (m₁, uv.2)

private lemma computable_trisectStepPair {Q : ℕ → ℚ → ℕ → ℚ}
    (hQ : Computable fun p : ℕ × ℚ × ℕ ↦ Q p.1 p.2.1 p.2.2)
    {findS : ℕ × ℚ × ℚ → ℕ} (hfindS : Computable findS) :
    Computable₂ (trisectStepPair Q findS) := by
  have hi : Computable fun p : ℕ × ℚ × ℚ ↦ p.1 := Computable.fst
  have hu : Computable fun p : ℕ × ℚ × ℚ ↦ p.2.1 := Computable.fst.comp Computable.snd
  have hv : Computable fun p : ℕ × ℚ × ℚ ↦ p.2.2 := Computable.snd.comp Computable.snd
  have hs := hfindS.comp (hi.pair (hu.pair hv))
  have hm₁ := computable_rat_div.comp
    (computable_rat_add.comp (computable_rat_mul.comp (Computable.const 2) hu) hv)
    (Computable.const 3)
  have hm₂ := computable_rat_div.comp
    (computable_rat_add.comp hu (computable_rat_mul.comp (Computable.const 2) hv))
    (Computable.const 3)
  have hq₂ := hQ.comp (hi.pair (hm₂.pair hs))
  have hneg_eps := computable_rat_neg.comp (computable_rat_zpow.comp (Computable.const 2)
    (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp hs)))
  have hcond := computable_decide_rat_lt hq₂ hneg_eps
  refine Computable₂.mk <|
    (Computable.cond hcond (hu.pair hm₂) (hm₁.pair hv)).of_eq fun p ↦ ?_
  dsimp only [trisectStepPair, Function.comp_apply, Int.ofNat_eq_natCast]
  by_cases h : Q p.1 ((p.2.1 + 2 * p.2.2) / 3) (findS (p.1, p.2.1, p.2.2)) <
      -(2 : ℚ) ^ (-(findS (p.1, p.2.1, p.2.2) : ℤ))
  · simp only [h, decide_true, Bool.cond_true, ↓reduceIte]
  · simp only [h, decide_false, Bool.cond_false, ↓reduceIte]

private lemma computable_trisectBracket {a b : ℕ → ℚ} (ha : Computable a) (hb : Computable b)
    {stepPair : ℕ → ℚ × ℚ → ℚ × ℚ} (hstep : Computable₂ stepPair) :
    Computable₂ (fun i t ↦
      Nat.rec (motive := fun _ ↦ ℚ × ℚ) (a i, b i) (fun _ p ↦ stepPair i p) t) := by
  have hrec := Computable.nat_rec (α := ℕ × ℕ) (σ := ℚ × ℚ)
    Computable.snd
    ((ha.comp Computable.fst).pair (hb.comp Computable.fst))
    (hstep.comp (Computable.fst.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ × (ℚ × ℚ))))
      (Computable.snd.comp (Computable.snd (α := ℕ × ℕ) (β := ℕ × (ℚ × ℚ))))).to₂
  exact Computable₂.mk (hrec.of_eq fun _ ↦ rfl)

/-- **Effective Trisection Root-Finding Theorem (Weihrauch Intermediate Value Theorem)**:
Given computable rational endpoint sequences `a b : ℕ → ℚ` with `a i < b i`, a family of functions
`F : ℕ → ℝ → ℝ` that are continuous and strictly antitone on `[a i, b i]` with `F i (a i) > 0`
and `F i (b i) < 0`, and a computable rational approximation `Q : ℕ → ℚ → ℕ → ℚ` satisfying
`|F i q - Q i q s| ≤ 2^{-s}` for all `q ∈ [a i, b i] ∩ ℚ`, there exists a
`(Representation.natRep, cauchyRepReal)`-computable sequence `r : ℕ → ℝ` with
`a i < r i < b i` and `F i (r i) = 0` for all `i : ℕ`. -/
theorem exists_computable_root_of_strictAnti
    {a b : ℕ → ℚ} (ha : Computable a) (hb : Computable b) (hab : ∀ i : ℕ, a i < b i)
    {F : ℕ → ℝ → ℝ}
    (hcont : ∀ i : ℕ, ContinuousOn (F i) (Set.Icc (a i : ℝ) (b i : ℝ)))
    (hanti : ∀ i : ℕ, StrictAntiOn (F i) (Set.Icc (a i : ℝ) (b i : ℝ)))
    (hpos : ∀ i : ℕ, 0 < F i (a i))
    (hneg : ∀ i : ℕ, F i (b i) < 0)
    {Q : ℕ → ℚ → ℕ → ℚ}
    (hQ : Computable fun p : ℕ × ℚ × ℕ ↦ Q p.1 p.2.1 p.2.2)
    (happrox : ∀ (i : ℕ) (q : ℚ), a i ≤ q → q ≤ b i → ∀ s : ℕ,
      |F i q - (Q i q s : ℝ)| ≤ (2 : ℝ) ^ (-(s : ℤ))) :
    ∃ r : ℕ → ℝ,
      (∀ i : ℕ, (a i : ℝ) < r i ∧ r i < (b i : ℝ) ∧ F i (r i) = 0) ∧
      IsComputableMap Representation.natRep cauchyRepReal (r : ℕ →. ℝ) := by
  classical
  have hex_root : ∀ i : ℕ, ∃ x ∈ Set.Icc (a i : ℝ) (b i : ℝ), F i x = 0 := fun i ↦
    intermediate_value_Icc' (by exact_mod_cast (hab i).le) (hcont i)
      ⟨(hneg i).le, (hpos i).le⟩
  let r : ℕ → ℝ := fun i ↦ Classical.choose (hex_root i)
  have hr_mem : ∀ i : ℕ, r i ∈ Set.Icc (a i : ℝ) (b i : ℝ) :=
    fun i ↦ (Classical.choose_spec (hex_root i)).1
  have hr_zero : ∀ i : ℕ, F i (r i) = 0 :=
    fun i ↦ (Classical.choose_spec (hex_root i)).2
  have hr_bounds : ∀ i : ℕ, (a i : ℝ) < r i ∧ r i < (b i : ℝ) := fun i ↦
    mem_Ioo_of_bracket_root (Set.left_mem_Icc.mpr (by exact_mod_cast (hab i).le))
      (Set.right_mem_Icc.mpr (by exact_mod_cast (hab i).le))
      (hanti i) (hpos i) (hneg i) (hr_mem i) (hr_zero i)
  have hpred : ComputablePred fun p : (ℕ × ℚ × ℚ) × ℕ ↦ trisectTest a b Q p.1 p.2 = true :=
    ComputablePred.computable_iff.mpr
      ⟨fun p ↦ trisectTest a b Q p.1 p.2, computable_trisectTest ha hb hQ,
        funext fun _ ↦ propext (by simp)⟩
  have hex_test : ∀ x : ℕ × ℚ × ℚ, ∃ s : ℕ, trisectTest a b Q x s = true :=
    trisectTest_exists hanti happrox
  let findS : ℕ × ℚ × ℚ → ℕ := fun x ↦ Nat.find (hex_test x)
  have hstepPair : Computable₂ (trisectStepPair Q findS) :=
    computable_trisectStepPair hQ (Computable.find hpred hex_test)
  let bracket : ℕ → ℕ → ℚ × ℚ :=
    fun i t ↦ Nat.rec (motive := fun _ ↦ ℚ × ℚ) (a i, b i) (fun _ p ↦ trisectStepPair Q findS i p) t
  have hbracket : Computable₂ bracket := computable_trisectBracket ha hb hstepPair
  let steps : ℕ → ℕ → ℕ := fun i ℓ ↦ 2 * ((b i - a i).num.natAbs + 1 + ℓ)
  have hsteps : Computable₂ steps := Computable₂.mk <|
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp
          (computable_rat_sub.comp (hb.comp Computable.fst) (ha.comp Computable.fst))))
        (Computable.const 1)) Computable.snd)
  let μ : ℕ → ℕ → ℚ := fun i ℓ ↦
    let uv := bracket i (steps i ℓ)
    (uv.1 + uv.2) / 2
  have hbr_steps := hbracket.comp (Computable.fst (α := ℕ) (β := ℕ)) hsteps
  have hμ : Computable₂ μ := Computable₂.mk <|
    (computable_rat_div.comp
      (computable_rat_add.comp (Computable.fst.comp hbr_steps) (Computable.snd.comp hbr_steps))
      (Computable.const 2)).of_eq fun _ ↦ rfl
  refine ⟨r, fun i ↦ ⟨(hr_bounds i).1, (hr_bounds i).2, hr_zero i⟩,
    isComputableMap_nat_cauchyRepReal_iff.mpr ⟨μ, hμ, fun i ℓ ↦ ?_⟩⟩
  have hstep_spec : ∀ i u v, a i ≤ u → u < v → v ≤ b i →
      ∃ s : ℕ, (Q i ((u + 2 * v) / 3) s < -(2 : ℚ) ^ (-(s : ℤ)) ∨
          (2 : ℚ) ^ (-(s : ℤ)) < Q i ((2 * u + v) / 3) s) ∧
        trisectStepPair Q findS i (u, v) =
          if Q i ((u + 2 * v) / 3) s < -(2 : ℚ) ^ (-(s : ℤ))
          then (u, (u + 2 * v) / 3) else ((2 * u + v) / 3, v) := by
    intro i u v hau huv hvb
    refine ⟨findS (i, u, v), ?_, rfl⟩
    have hsp : trisectTest a b Q (i, u, v) (findS (i, u, v)) = true :=
      Nat.find_spec (hex_test (i, u, v))
    have hbr : decide (a i ≤ u ∧ u < v ∧ v ≤ b i) = true :=
      decide_eq_true_eq.mpr ⟨hau, huv, hvb⟩
    dsimp only [trisectTest] at hsp
    rw [hbr] at hsp
    simpa only [Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] using hsp
  obtain ⟨hau, huv, hvb, hFu, hFv, hlen⟩ := trisect_bracket_invariant
    hab hpos hneg happrox (trisectStepPair Q findS) hstep_spec i (steps i ℓ)
  set uv := bracket i (steps i ℓ)
  have hu_mem : (uv.1 : ℝ) ∈ Set.Icc (a i : ℝ) (b i : ℝ) :=
    ⟨by exact_mod_cast hau, by exact_mod_cast (huv.trans_le hvb).le⟩
  have hv_mem : (uv.2 : ℝ) ∈ Set.Icc (a i : ℝ) (b i : ℝ) :=
    ⟨by exact_mod_cast (hau.trans huv.le), by exact_mod_cast hvb⟩
  have hru_rv : (uv.1 : ℝ) < r i ∧ r i < (uv.2 : ℝ) :=
    mem_Ioo_of_bracket_root hu_mem hv_mem (hanti i) hFu hFv (hr_mem i) (hr_zero i)
  have hmid : |r i - (μ i ℓ : ℝ)| ≤ (uv.2 : ℝ) - (uv.1 : ℝ) := by
    have hcast : (μ i ℓ : ℝ) = ((uv.1 : ℝ) + (uv.2 : ℝ)) / 2 := by push_cast [μ, uv]; rfl
    rw [hcast, abs_le]
    constructor <;> linarith
  set D : ℕ := (b i - a i).num.natAbs + 1
  have hba_le : (b i : ℝ) - (a i : ℝ) ≤ (D : ℝ) := by
    have h1 := (le_abs_self ((b i - a i : ℚ) : ℝ)).trans (rat_abs_le_natAbs_num (b i - a i))
    push_cast [D] at h1 ⊢; linarith
  have hpow23 : (2 / 3 : ℝ) ^ (steps i ℓ) ≤ (1 / 2 : ℝ) ^ (D + ℓ) := by
    rw [show steps i ℓ = 2 * (D + ℓ) by rfl, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) (D + ℓ)
  have hD_le : (D : ℝ) ≤ (2 : ℝ) ^ D := by exact_mod_cast Nat.lt_two_pow_self.le
  refine hmid.trans (hlen.le.trans ?_)
  calc (2 / 3 : ℝ) ^ (steps i ℓ) * ((b i : ℝ) - (a i : ℝ))
      ≤ (1 / 2 : ℝ) ^ (D + ℓ) * (D : ℝ) :=
        mul_le_mul hpow23 hba_le (by exact_mod_cast sub_nonneg.mpr (hab i).le) (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ (D + ℓ) * (2 : ℝ) ^ D :=
        mul_le_mul_of_nonneg_left hD_le (by positivity)
    _ = (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        rw [one_div, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg,
          ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 1; omega

/-- Pointwise effective trisection root-finding theorem: if `a < b` in `ℚ`, `f : ℝ → ℝ` is
continuous and strictly antitone on `[a, b]` with `f a > 0` and `f b < 0`, and
`qApprox : ℚ → ℕ → ℚ` is computable with `|f q - qApprox q s| ≤ 2^{-s}` for all
`q ∈ [a, b] ∩ ℚ`, then the unique root `r ∈ (a, b)` of `f` is `cauchyRepReal`-computable. -/
theorem exists_computablePoint_root_of_strictAnti
    {a b : ℚ} (hab : a < b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc (a : ℝ) (b : ℝ)))
    (hanti : StrictAntiOn f (Set.Icc (a : ℝ) (b : ℝ)))
    (hpos : 0 < f a) (hneg : f b < 0)
    {qApprox : ℚ → ℕ → ℚ} (hqApprox : Computable₂ qApprox)
    (happrox : ∀ q : ℚ, a ≤ q → q ≤ b → ∀ s : ℕ,
      |f q - (qApprox q s : ℝ)| ≤ (2 : ℝ) ^ (-(s : ℤ))) :
    ∃ r : ℝ, (a : ℝ) < r ∧ r < (b : ℝ) ∧ f r = 0 ∧ cauchyRepReal.IsComputablePoint r := by
  have hQ : Computable fun p : ℕ × ℚ × ℕ ↦ qApprox p.2.1 p.2.2 :=
    hqApprox.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)
  obtain ⟨rSeq, hrSpec, hrComp⟩ := exists_computable_root_of_strictAnti
    (a := fun _ ↦ a) (b := fun _ ↦ b) (Computable.const a) (Computable.const b)
    (fun _ ↦ hab) (F := fun _ ↦ f) (fun _ ↦ hcont) (fun _ ↦ hanti)
    (fun _ ↦ hpos) (fun _ ↦ hneg) (Q := fun _ ↦ qApprox) hQ (fun _ ↦ happrox)
  exact ⟨rSeq 0, (hrSpec 0).1, (hrSpec 0).2.1, (hrSpec 0).2.2,
    hrComp.isComputablePoint_apply (Representation.isComputablePoint_natRep 0)⟩

/-- Non-vacuity witness for effective root finding: the unique Dottie number $r \in (0, 1)$
satisfying $\cos r = r$ is `cauchyRepReal`-computable. -/
theorem isComputablePoint_dottie :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ Real.cos r = r ∧ cauchyRepReal.IsComputablePoint r := by
  let f : ℝ → ℝ := fun x ↦ Real.cos x - x
  have hcont : ContinuousOn f (Set.Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ)) :=
    Real.continuous_cos.continuousOn.sub continuousOn_id
  have hanti : StrictAntiOn f (Set.Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hd : HasDerivAt f (-Real.sin x - 1) x := (Real.hasDerivAt_cos x).sub (hasDerivAt_id x)
    have hx0 : 0 ≤ x := by simpa only [Rat.cast_zero] using hx.1.le
    have hx1 : x ≤ 1 := by simpa only [Rat.cast_one] using hx.2.le
    have hsin : 0 ≤ Real.sin x :=
      Real.sin_nonneg_of_nonneg_of_le_pi hx0 (hx1.trans (by linarith [Real.two_le_pi]))
    rw [hd.deriv]; linarith
  have hpos : 0 < f ((0 : ℚ) : ℝ) := by simp [f]
  have hneg : f ((1 : ℚ) : ℝ) < 0 := by
    have h1pi : |(1 : ℝ)| ≤ Real.pi := by rw [abs_one]; linarith [Real.two_le_pi]
    have hcos1 := Real.cos_le_one_sub_mul_cos_sq h1pi
    have hpi_pos : (0 : ℝ) < 2 / Real.pi ^ 2 := by positivity
    simp only [Rat.cast_one, f]; linarith
  let qApprox : ℚ → ℕ → ℚ := fun q s ↦
    let B := q.num.natAbs + 1
    cosPoly q (B + B * B + s + 4) - q
  have hqApprox : Computable₂ qApprox := by
    have hB : Computable fun p : ℚ × ℕ ↦ p.1.num.natAbs + 1 :=
      Primrec.nat_add.to_comp.comp
        (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp Computable.fst))
        (Computable.const 1)
    have hN : Computable fun p : ℚ × ℕ ↦
        (p.1.num.natAbs + 1) + (p.1.num.natAbs + 1) * (p.1.num.natAbs + 1) + p.2 + 4 :=
      Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp hB (Primrec.nat_mul.to_comp.comp hB hB))
        Computable.snd) (Computable.const 4)
    exact (computable_rat_sub.comp (computable_cosPoly.comp Computable.fst hN)
      Computable.fst).to₂
  have happrox : ∀ q : ℚ, (0 : ℚ) ≤ q → q ≤ 1 → ∀ s : ℕ,
      |f q - (qApprox q s : ℝ)| ≤ (2 : ℝ) ^ (-(s : ℤ)) := by
    intro q hq0 hq1 s
    set B := q.num.natAbs + 1
    have hq_le : |(q : ℝ)| ≤ (B : ℝ) := by
      have hqR : |(q : ℝ)| ≤ 1 := by
        rw [abs_le]
        exact ⟨by exact_mod_cast (by linarith : (-1 : ℚ) ≤ q), by exact_mod_cast hq1⟩
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
      linarith
    have hcos := cosPoly_err (B := B) (m := s) hq_le
    have heq : f q - (qApprox q s : ℝ) =
        Real.cos (q : ℝ) - (cosPoly q (B + B * B + s + 4) : ℝ) := by
      dsimp only [f, qApprox]; push_cast; ring
    rw [heq]
    exact hcos.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨r, hr0, hr1, hfr, hrComp⟩ := exists_computablePoint_root_of_strictAnti
    (a := 0) (b := 1) (by norm_num) hcont hanti hpos hneg hqApprox happrox
  exact ⟨r, by simpa using hr0, by simpa using hr1, sub_eq_zero.mp hfr, hrComp⟩

end TrisectionRootFinding

/-! ### Planar subspace computability under boundary guards and local Lipschitz bounds -/

section PlanarSubtype

/-- Scalar planar subspace computability helper: if `U : Set (ℝ × ℝ)` and `g : U → ℝ` admit
a computable boundary-distance guard `guard : ℚ → ℚ → ℕ → Bool`, a computable local Lipschitz
exponent `lip : ℚ → ℚ → ℕ → ℕ` on guarded dyadic boxes, and a computable pointwise rational
approximation `approx : ℚ → ℚ → ℕ → ℚ` on `U`, then `g` is
`((cauchyRepReal.prod cauchyRepReal).subtype (· ∈ U), cauchyRepReal)`-computable. -/
theorem isComputableMap_prod_subtype_real_of_approx
    {U : Set (ℝ × ℝ)} (g : U → ℝ)
    {guard : ℚ → ℚ → ℕ → Bool} {lip : ℚ → ℚ → ℕ → ℕ} {approx : ℚ → ℚ → ℕ → ℚ}
    (hguard : Computable fun p : ℚ × ℚ × ℕ ↦ guard p.1 p.2.1 p.2.2)
    (hlip : Computable fun p : ℚ × ℚ × ℕ ↦ lip p.1 p.2.1 p.2.2)
    (happrox : Computable fun p : ℚ × ℚ × ℕ ↦ approx p.1 p.2.1 p.2.2)
    (hguard_ex : ∀ ⦃x y : ℝ⦄, (x, y) ∈ U →
      ∀ ⦃qx qy : ℕ → ℚ⦄,
        (∀ k : ℕ, |x - (qx k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) →
        (∀ k : ℕ, |y - (qy k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) →
        ∃ k : ℕ, guard (qx k) (qy k) k = true)
    (hguard_mem : ∀ ⦃u₀ v₀ : ℚ⦄ ⦃k : ℕ⦄, guard u₀ v₀ k = true →
      ∀ ⦃x y : ℝ⦄, |x - (u₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |y - (v₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) → (x, y) ∈ U)
    (hlip_bound : ∀ ⦃u₀ v₀ : ℚ⦄ ⦃k : ℕ⦄, guard u₀ v₀ k = true →
      ∀ ⦃x₁ y₁ x₂ y₂ : ℝ⦄ (h₁ : (x₁, y₁) ∈ U) (h₂ : (x₂, y₂) ∈ U),
        |x₁ - (u₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |y₁ - (v₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |x₂ - (u₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |y₂ - (v₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |g ⟨(x₁, y₁), h₁⟩ - g ⟨(x₂, y₂), h₂⟩| ≤
          (2 : ℝ) ^ (lip u₀ v₀ k) * max |x₁ - x₂| |y₁ - y₂|)
    (happrox_err : ∀ ⦃u v : ℚ⦄ (huv : ((u : ℝ), (v : ℝ)) ∈ U) (s : ℕ),
      |g ⟨(u, v), huv⟩ - (approx u v s : ℝ)| ≤ (2 : ℝ) ^ (-(s : ℤ))) :
    IsComputableMap ((cauchyRepReal.prod cauchyRepReal).subtype (· ∈ U))
      cauchyRepReal (g : U →. ℝ) := by
  let qxWord : List ℕ → ℕ → ℚ := fun w k ↦ Denumerable.ofNat ℚ (w.getD (2 * k) 0)
  let qyWord : List ℕ → ℕ → ℚ := fun w k ↦ Denumerable.ofNat ℚ (w.getD (2 * k + 1) 0)
  let pBool : List ℕ → ℕ → Bool := fun w k ↦ guard (qxWord w k) (qyWord w k) k
  let gPred : List ℕ → ℕ → Prop := fun w k ↦ pBool w k = true
  let findK : List ℕ → Option ℕ := Nat.boundedMinOpt (fun w ↦ w.length / 2) gPred
  let step : List ℕ → ℕ → Option ℕ := fun w m ↦
    (findK w).bind fun k₀ ↦
      let u₀ := qxWord w k₀; let v₀ := qyWord w k₀
      let j := max k₀ (m + lip u₀ v₀ k₀ + 2)
      if j < w.length / 2 then
        some (encodeRat (approx (qxWord w j) (qyWord w j) (m + 2)))
      else none
  have hqxWord : Computable₂ qxWord :=
    ((Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd))).to₂
  have hqyWord : Computable₂ qyWord :=
    ((Computable.ofNat ℚ).comp ((Primrec.list_getD (0 : ℕ)).to_comp.comp Computable.fst
      (Primrec.succ.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)))).to₂
  have hfindK : Computable findK := by
    have hlen2 : Computable fun w : List ℕ ↦ w.length / 2 :=
      Primrec.nat_div.to_comp.comp Computable.list_length (Computable.const 2)
    have hpBool : Computable₂ pBool :=
      (hguard.comp (hqxWord.pair (hqyWord.pair Computable.snd))).to₂
    have hbs := Computable.list_map (Primrec.list_range.to_comp.comp hlen2) hpBool
    have hidx : Computable fun w : List ℕ ↦ (List.range (w.length / 2)).findIdx (pBool w) :=
      ((Primrec.list_findIdx (α := List Bool) (β := Bool) Primrec.id Primrec.snd.to₂).to_comp.comp
        hbs).of_eq fun w ↦ by dsimp only [Function.comp_apply, id]; rw [List.findIdx_map]; rfl
    refine (Computable.list_getElem?.comp (Primrec.list_range.to_comp.comp hlen2)
      hidx).of_eq fun w ↦ ?_
    dsimp only [findK]; rw [Nat.boundedMinOpt_def, ← List.find?_eq_getElem?_findIdx]; congr 1
  have hstep_comp : Computable₂ step := by
    let P := (List ℕ × ℕ) × ℕ
    have hw : Computable fun p : P ↦ p.1.1 := Computable.fst.comp Computable.fst
    have hm : Computable fun p : P ↦ p.1.2 := Computable.snd.comp Computable.fst
    have hk0 : Computable fun p : P ↦ p.2 := Computable.snd
    have hu0 := hqxWord.comp hw hk0
    have hv0 := hqyWord.comp hw hk0
    have hL := hlip.comp (hu0.pair (hv0.pair hk0))
    have hj := Primrec.nat_max.to_comp.comp hk0
      (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hm hL) (Computable.const 2))
    have hcond := Primrec.nat_lt.decide.to_comp.comp hj
      (Primrec.nat_div.to_comp.comp (Computable.list_length.comp hw) (Computable.const 2))
    have hqxj := hqxWord.comp hw hj
    have hqyj := hqyWord.comp hw hj
    have hval := Primrec.option_some.to_comp.comp (Computable.encode.comp
      (happrox.comp (hqxj.pair (hqyj.pair
        (Primrec.nat_add.to_comp.comp hm (Computable.const 2))))))
    refine Computable₂.mk ((Computable.option_bind (hfindK.comp Computable.fst)
      (Computable.cond hcond hval (Computable.const none)).to₂).of_eq fun wm : List ℕ × ℕ ↦ ?_)
    dsimp only [step, Function.comp_apply]; congr 1; funext k₀
    split_ifs with h <;> simp only [h, decide_true, decide_false, Bool.cond_true, Bool.cond_false]
  have hword_pref : ∀ {u v : List ℕ} {k : ℕ}, u <+: v → k < u.length / 2 →
      qxWord v k = qxWord u k ∧ qyWord v k = qyWord u k := fun {u v k} huv hk ↦ by
    have h2k : 2 * k < u.length := by omega
    have h2k1 : 2 * k + 1 < u.length := by omega
    exact ⟨congrArg (Denumerable.ofNat ℚ) (getD_eq_of_isPrefix huv h2k),
      congrArg (Denumerable.ofNat ℚ) (getD_eq_of_isPrefix huv h2k1)⟩
  have hfindK_pref : ∀ {u v : List ℕ} {k₀ : ℕ}, u <+: v → findK u = some k₀ →
      findK v = some k₀ := fun {u v k₀} huv hfu ↦ by
    obtain ⟨hlt, hgk, hmin⟩ :=
      (Nat.boundedMinOpt_eq_some_iff (fun w : List ℕ ↦ w.length / 2) gPred _ _).mp hfu
    have hlen_le : u.length / 2 ≤ v.length / 2 := Nat.div_le_div_right huv.length_le
    refine (Nat.boundedMinOpt_eq_some_iff (fun w : List ℕ ↦ w.length / 2) gPred _ _).mpr
      ⟨hlt.trans_le hlen_le, ?_, fun z hz ↦ ?_⟩
    · obtain ⟨hx, hy⟩ := hword_pref huv hlt
      dsimp only [gPred, pBool] at hgk ⊢; rw [hx, hy]; exact hgk
    · obtain ⟨hx, hy⟩ := hword_pref huv (hz.trans hlt)
      dsimp only [gPred, pBool]; rw [hx, hy]; exact hmin z hz
  have hcons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv m b hb ↦ by
    obtain ⟨k₀, hfk, hbody⟩ := Option.bind_eq_some_iff.mp hb
    have hk₀_lt : k₀ < u.length / 2 :=
      ((Nat.boundedMinOpt_eq_some_iff (fun w : List ℕ ↦ w.length / 2) gPred u k₀).mp hfk).1
    dsimp only at hbody; split_ifs at hbody with hmax
    obtain ⟨hx0, hy0⟩ := hword_pref huv hk₀_lt
    have hj_lt : max k₀ (m + lip (qxWord u k₀) (qyWord u k₀) k₀ + 2) < u.length / 2 := hmax
    obtain ⟨hxj, hyj⟩ := hword_pref huv hj_lt
    have hj_v : max k₀ (m + lip (qxWord v k₀) (qyWord v k₀) k₀ + 2) < v.length / 2 := by
      rw [hx0, hy0]; exact hj_lt.trans_le (Nat.div_le_div_right huv.length_le)
    dsimp only [step]; rw [hfindK_pref huv hfk]; dsimp only [Option.bind]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj_v h, hx0, hy0, hxj, hyj, hbody]
  refine isComputableMap_subtype_of_prefixConsistent_step hstep_comp hcons g fun p xy hxy hU m ↦ ?_
  rcases xy with ⟨x, y⟩
  obtain ⟨hx, hy⟩ := Representation.mem_prod_iff.mp hxy
  rw [← fstStream_eq_evenSubseq] at hx; rw [← sndStream_eq_oddSubseq] at hy
  let qx : ℕ → ℚ := fun k ↦ Denumerable.ofNat ℚ (fstStream p k)
  let qy : ℕ → ℚ := fun k ↦ Denumerable.ofNat ℚ (sndStream p k)
  have hqx_err : ∀ k : ℕ, |x - (qx k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
    fun k ↦ abs_sub_ofNat_le_of_mem_cauchyRepReal hx k
  have hqy_err : ∀ k : ℕ, |y - (qy k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
    fun k ↦ abs_sub_ofNat_le_of_mem_cauchyRepReal hy k
  have hpref_xy : ∀ n k : ℕ, k < n →
      qxWord (prefixWord p (2 * n)) k = qx k ∧
      qyWord (prefixWord p (2 * n)) k = qy k := fun n k hkn ↦ by
    dsimp only [qxWord, qyWord, qx, qy]
    rw [getD_prefixWord p (by omega) 0, getD_prefixWord p (by omega) 0,
      fstStream_apply, sndStream_apply]
    exact ⟨rfl, rfl⟩
  obtain ⟨k₁, hk₁⟩ := hguard_ex hU hqx_err hqy_err
  have hex_find : ∃ k < (prefixWord p (2 * (k₁ + 1))).length / 2,
      gPred (prefixWord p (2 * (k₁ + 1))) k := by
    refine ⟨k₁, by simp only [length_prefixWord]; omega, ?_⟩
    obtain ⟨hxk, hyk⟩ := hpref_xy (k₁ + 1) k₁ (by omega)
    dsimp only [gPred, pBool]; rw [hxk, hyk]; exact hk₁
  have hex_some : ∃ k₀ : ℕ, findK (prefixWord p (2 * (k₁ + 1))) = some k₀ := by
    rcases hfk_case : findK (prefixWord p (2 * (k₁ + 1))) with _ | k₀
    · rw [Nat.boundedMinOpt_eq_none_iff] at hfk_case
      exfalso; obtain ⟨k, hklt, hkg⟩ := hex_find; exact hfk_case k hklt hkg
    · exact ⟨k₀, rfl⟩
  obtain ⟨k₀, hfk₀⟩ := hex_some
  obtain ⟨hk₀_lt, hgk₀, -⟩ := (Nat.boundedMinOpt_eq_some_iff
    (fun w : List ℕ ↦ w.length / 2) gPred _ _).mp hfk₀
  have hk₀_le : k₀ < k₁ + 1 := by simp only [length_prefixWord] at hk₀_lt; omega
  obtain ⟨hxk₀, hyk₀⟩ := hpref_xy (k₁ + 1) k₀ hk₀_le
  have hguard_k₀ : guard (qx k₀) (qy k₀) k₀ = true := by
    dsimp only [gPred, pBool] at hgk₀; rwa [hxk₀, hyk₀] at hgk₀
  set j := max k₀ (m + lip (qx k₀) (qy k₀) k₀ + 2)
  set N := max (k₁ + 1) (j + 1)
  have hfk_N : findK (prefixWord p (2 * N)) = some k₀ :=
    hfindK_pref (prefixWord_isPrefix_iff.mpr (by omega)) hfk₀
  obtain ⟨hxk₀', hyk₀'⟩ := hpref_xy N k₀ (by omega)
  obtain ⟨hxj', hyj'⟩ := hpref_xy N j (by omega)
  have hstep_eq : step (prefixWord p (2 * N)) m =
      some (encodeRat (approx (qx j) (qy j) (m + 2))) := by
    dsimp only [step]; rw [hfk_N]; dsimp only [Option.bind]
    have hltN : max k₀ (m + lip (qxWord (prefixWord p (2 * N)) k₀)
        (qyWord (prefixWord p (2 * N)) k₀) k₀ + 2) < (prefixWord p (2 * N)).length / 2 := by
      rw [hxk₀', hyk₀']; simp only [length_prefixWord]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hltN h, hxk₀', hyk₀', hxj', hyj']
  refine ⟨2 * N, approx (qx j) (qy j) (m + 2), hstep_eq, ?_⟩
  have hkj : k₀ ≤ j := le_max_left _ _
  have hmj : m + lip (qx k₀) (qy k₀) k₀ + 2 ≤ j := le_max_right _ _
  have hqx_kj : |(qx j : ℝ) - (qx k₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) := by
    rw [abs_sub_comm]
    exact (isRapidCauchyRat_iff.mp (mem_cauchyRepReal_iff.mp hx).1) hkj
  have hqy_kj : |(qy j : ℝ) - (qy k₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) := by
    rw [abs_sub_comm]
    exact (isRapidCauchyRat_iff.mp (mem_cauchyRepReal_iff.mp hy).1) hkj
  have hjU : ((qx j : ℝ), (qy j : ℝ)) ∈ U := hguard_mem hguard_k₀ hqx_kj hqy_kj
  have hlip_xy : |g ⟨(x, y), hU⟩ - g ⟨((qx j : ℝ), (qy j : ℝ)), hjU⟩| ≤
      (2 : ℝ) ^ (lip (qx k₀) (qy k₀) k₀) * max |x - (qx j : ℝ)| |y - (qy j : ℝ)| :=
    hlip_bound hguard_k₀ hU hjU (hqx_err k₀) (hqy_err k₀) hqx_kj hqy_kj
  have hmax_le : max |x - (qx j : ℝ)| |y - (qy j : ℝ)| ≤ (2 : ℝ) ^ (-(j : ℤ)) :=
    max_le (hqx_err j) (hqy_err j)
  have hlip_le : |g ⟨(x, y), hU⟩ - g ⟨((qx j : ℝ), (qy j : ℝ)), hjU⟩| ≤
      (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    refine hlip_xy.trans ((mul_le_mul_of_nonneg_left hmax_le (by positivity)).trans ?_)
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have happ_le : |g ⟨((qx j : ℝ), (qy j : ℝ)), hjU⟩ -
      (approx (qx j) (qy j) (m + 2) : ℝ)| ≤ (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using happrox_err hjU (m + 2)
  have htri := abs_sub_le (g ⟨(x, y), hU⟩) (g ⟨((qx j : ℝ), (qy j : ℝ)), hjU⟩)
    (approx (qx j) (qy j) (m + 2) : ℝ)
  have h2m : (2 : ℝ) ^ (-((m : ℤ) + 1)) =
      (2 : ℝ) ^ (-((m : ℤ) + 2)) + (2 : ℝ) ^ (-((m : ℤ) + 2)) := by
    rw [show -((m : ℤ) + 1) = -((m : ℤ) + 2) + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  linarith

/-- General planar subspace computability helper: if `U : Set (ℝ × ℝ)` and `f : U → ℝ × ℝ` admit
a computable boundary-distance guard `guard : ℚ → ℚ → ℕ → Bool`, a computable local Lipschitz
exponent `lip : ℚ → ℚ → ℕ → ℕ` on guarded dyadic boxes, and a computable pointwise rational
approximation `approx : ℚ → ℚ → ℕ → ℚ × ℚ` on `U`, then `f` is
`((cauchyRepReal.prod cauchyRepReal).subtype (· ∈ U), cauchyRepReal.prod cauchyRepReal)`-computable.
-/
theorem isComputableMap_prod_subtype_of_approx
    {U : Set (ℝ × ℝ)} (f : U → ℝ × ℝ)
    {guard : ℚ → ℚ → ℕ → Bool} {lip : ℚ → ℚ → ℕ → ℕ} {approx : ℚ → ℚ → ℕ → ℚ × ℚ}
    (hguard : Computable fun p : ℚ × ℚ × ℕ ↦ guard p.1 p.2.1 p.2.2)
    (hlip : Computable fun p : ℚ × ℚ × ℕ ↦ lip p.1 p.2.1 p.2.2)
    (happrox : Computable fun p : ℚ × ℚ × ℕ ↦ approx p.1 p.2.1 p.2.2)
    (hguard_ex : ∀ ⦃x y : ℝ⦄, (x, y) ∈ U →
      ∀ ⦃qx qy : ℕ → ℚ⦄,
        (∀ k : ℕ, |x - (qx k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) →
        (∀ k : ℕ, |y - (qy k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) →
        ∃ k : ℕ, guard (qx k) (qy k) k = true)
    (hguard_mem : ∀ ⦃u₀ v₀ : ℚ⦄ ⦃k : ℕ⦄, guard u₀ v₀ k = true →
      ∀ ⦃x y : ℝ⦄, |x - (u₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |y - (v₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) → (x, y) ∈ U)
    (hlip_bound : ∀ ⦃u₀ v₀ : ℚ⦄ ⦃k : ℕ⦄, guard u₀ v₀ k = true →
      ∀ ⦃x₁ y₁ x₂ y₂ : ℝ⦄ (h₁ : (x₁, y₁) ∈ U) (h₂ : (x₂, y₂) ∈ U),
        |x₁ - (u₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |y₁ - (v₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |x₂ - (u₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |y₂ - (v₀ : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) →
        |(f ⟨(x₁, y₁), h₁⟩).1 - (f ⟨(x₂, y₂), h₂⟩).1| ≤
          (2 : ℝ) ^ (lip u₀ v₀ k) * max |x₁ - x₂| |y₁ - y₂| ∧
        |(f ⟨(x₁, y₁), h₁⟩).2 - (f ⟨(x₂, y₂), h₂⟩).2| ≤
          (2 : ℝ) ^ (lip u₀ v₀ k) * max |x₁ - x₂| |y₁ - y₂|)
    (happrox_err : ∀ ⦃u v : ℚ⦄ (huv : ((u : ℝ), (v : ℝ)) ∈ U) (s : ℕ),
      |(f ⟨(u, v), huv⟩).1 - ((approx u v s).1 : ℝ)| ≤ (2 : ℝ) ^ (-(s : ℤ)) ∧
      |(f ⟨(u, v), huv⟩).2 - ((approx u v s).2 : ℝ)| ≤ (2 : ℝ) ^ (-(s : ℤ))) :
    IsComputableMap ((cauchyRepReal.prod cauchyRepReal).subtype (· ∈ U))
      (cauchyRepReal.prod cauchyRepReal) (f : U →. ℝ × ℝ) := by
  have happrox₁ : Computable fun p : ℚ × ℚ × ℕ ↦ (approx p.1 p.2.1 p.2.2).1 :=
    Computable.fst.comp happrox
  have happrox₂ : Computable fun p : ℚ × ℚ × ℕ ↦ (approx p.1 p.2.1 p.2.2).2 :=
    Computable.snd.comp happrox
  have h₁ : IsComputableMap ((cauchyRepReal.prod cauchyRepReal).subtype (· ∈ U))
      cauchyRepReal ((fun z : U ↦ (f z).1) : U →. ℝ) :=
    isComputableMap_prod_subtype_real_of_approx (fun z : U ↦ (f z).1)
      (guard := guard) (lip := lip) (approx := fun u v s ↦ (approx u v s).1)
      hguard hlip happrox₁ hguard_ex hguard_mem
      (fun u₀ v₀ k hk x₁ y₁ x₂ y₂ h₁ h₂ hx₁ hy₁ hx₂ hy₂ ↦
        (hlip_bound hk h₁ h₂ hx₁ hy₁ hx₂ hy₂).1)
      (fun u v huv s ↦ (happrox_err huv s).1)
  have h₂ : IsComputableMap ((cauchyRepReal.prod cauchyRepReal).subtype (· ∈ U))
      cauchyRepReal ((fun z : U ↦ (f z).2) : U →. ℝ) :=
    isComputableMap_prod_subtype_real_of_approx (fun z : U ↦ (f z).2)
      (guard := guard) (lip := lip) (approx := fun u v s ↦ (approx u v s).2)
      hguard hlip happrox₂ hguard_ex hguard_mem
      (fun u₀ v₀ k hk x₁ y₁ x₂ y₂ h₁ h₂ hx₁ hy₁ hx₂ hy₂ ↦
        (hlip_bound hk h₁ h₂ hx₁ hy₁ hx₂ hy₂).2)
      (fun u v huv s ↦ (happrox_err huv s).2)
  exact h₁.prodMk_total h₂

/-- Non-vacuity witness for planar subspace computability: the piecewise locally Lipschitz map
`(x, y) ↦ (x / y, if 0 < y then 1 else -1)` away from the line `y = 0` is computable on
`((cauchyRepReal.prod cauchyRepReal).subtype fun z ↦ z.2 ≠ 0)`. -/
theorem isComputableMap_planarDivSign :
    let U : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 ≠ 0}
    let f : U → ℝ × ℝ := fun z ↦ (z.1.1 / z.1.2, if 0 < z.1.2 then 1 else -1)
    IsComputableMap ((cauchyRepReal.prod cauchyRepReal).subtype (· ∈ U))
      (cauchyRepReal.prod cauchyRepReal) (f : U →. ℝ × ℝ) := by
  classical
  let U : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 ≠ 0}
  let f : U → ℝ × ℝ := fun z ↦ (z.1.1 / z.1.2, if 0 < z.1.2 then 1 else -1)
  let guard : ℚ → ℚ → ℕ → Bool := fun _ v₀ k ↦ decide (2 * (2 : ℚ) ^ (-(k : ℤ)) < |v₀|)
  let lip : ℚ → ℚ → ℕ → ℕ := fun u₀ v₀ k ↦ 2 * k + u₀.num.natAbs + v₀.num.natAbs + 3
  let approx : ℚ → ℚ → ℕ → ℚ × ℚ := fun u v _ ↦ (u / v, if 0 < v then 1 else -1)
  have hguard : Computable fun p : ℚ × ℚ × ℕ ↦ guard p.1 p.2.1 p.2.2 :=
    computable_decide_rat_lt
      (computable_rat_mul.comp (Computable.const 2) (computable_rat_zpow.comp
        (Computable.const 2) (primrec_int_neg.to_comp.comp
          (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.snd)))))
      (computable_rat_abs.comp (Computable.fst.comp Computable.snd))
  have hlip : Computable fun p : ℚ × ℚ × ℕ ↦ lip p.1 p.2.1 p.2.2 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.snd.comp Computable.snd))
      (primrec_int_natAbs.to_comp.comp (computable_rat_num.comp Computable.fst)))
      (primrec_int_natAbs.to_comp.comp
        (computable_rat_num.comp (Computable.fst.comp Computable.snd))))
      (Computable.const 3)
  have happrox : Computable fun p : ℚ × ℚ × ℕ ↦ approx p.1 p.2.1 p.2.2 := by
    have hdiv := computable_rat_div.comp (Computable.fst (α := ℚ) (β := ℚ × ℕ))
      (Computable.fst.comp (Computable.snd (α := ℚ) (β := ℚ × ℕ)))
    have hcond := computable_decide_rat_lt (Computable.const (0 : ℚ))
      (Computable.fst.comp (Computable.snd (α := ℚ) (β := ℚ × ℕ)))
    have hsgn := Computable.cond hcond (Computable.const (1 : ℚ)) (Computable.const (-1 : ℚ))
    exact (hdiv.pair hsgn).of_eq fun p ↦ by
      dsimp only [approx, Function.comp_apply]
      by_cases hv : (0 : ℚ) < p.2.1 <;> simp [hv]
  refine isComputableMap_prod_subtype_of_approx f hguard hlip happrox
    (fun x y hy _ qy _ hqy ↦ ?_) (fun u₀ v₀ k hk x y _ hy ↦ ?_)
    (fun u₀ v₀ k hk x₁ y₁ x₂ y₂ _ _ hx₁ hy₁ hx₂ hy₂ ↦ ?_) (fun u v huv s ↦ ?_)
  · have hy_pos : 0 < |y| / 3 := div_pos (abs_pos.mpr hy) (by norm_num)
    obtain ⟨k, hk⟩ := (tendsto_two_zpow_neg.eventually (gt_mem_nhds hy_pos)).exists
    refine ⟨k, decide_eq_true_eq.mpr ?_⟩
    rw [← Rat.cast_lt (K := ℝ)]; push_cast
    have htri : |y| ≤ |y - (qy k : ℝ)| + |(qy k : ℝ)| := by
      simpa only [sub_zero] using abs_sub_le y (qy k : ℝ) 0
    linarith [hqy k]
  · have hk' : 2 * (2 : ℝ) ^ (-(k : ℤ)) < |(v₀ : ℝ)| := by
      have h := decide_eq_true_eq.mp hk; rw [← Rat.cast_lt (K := ℝ)] at h; push_cast at h; exact h
    have htri : |(v₀ : ℝ)| ≤ |y - (v₀ : ℝ)| + |y| := by
      rw [abs_sub_comm]; simpa only [sub_zero] using abs_sub_le (v₀ : ℝ) y 0
    have hy_pos : (2 : ℝ) ^ (-(k : ℤ)) < |y| := by linarith
    exact abs_pos.mp ((by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ))).trans hy_pos)
  · have hk' : 2 * (2 : ℝ) ^ (-(k : ℤ)) < |(v₀ : ℝ)| := by
      have h := decide_eq_true_eq.mp hk; rw [← Rat.cast_lt (K := ℝ)] at h; push_cast at h; exact h
    have hy₁_lb : (2 : ℝ) ^ (-(k : ℤ)) < |y₁| := by
      have htri : |(v₀ : ℝ)| ≤ |y₁ - (v₀ : ℝ)| + |y₁| := by
        rw [abs_sub_comm]; simpa only [sub_zero] using abs_sub_le (v₀ : ℝ) y₁ 0
      linarith
    have hy₂_lb : (2 : ℝ) ^ (-(k : ℤ)) < |y₂| := by
      have htri : |(v₀ : ℝ)| ≤ |y₂ - (v₀ : ℝ)| + |y₂| := by
        rw [abs_sub_comm]; simpa only [sub_zero] using abs_sub_le (v₀ : ℝ) y₂ 0
      linarith
    have hy₁_ne : y₁ ≠ 0 := abs_pos.mp ((by positivity : (0 : ℝ) < _).trans hy₁_lb)
    have hy₂_ne : y₂ ≠ 0 := abs_pos.mp ((by positivity : (0 : ℝ) < _).trans hy₂_lb)
    have hsgn_eq : (if 0 < y₁ then (1 : ℝ) else -1) = if 0 < y₂ then 1 else -1 := by
      rcases lt_trichotomy (v₀ : ℝ) 0 with hv0 | hv0 | hv0
      · rw [abs_of_neg hv0] at hk'
        have h1 : ¬ (0 < y₁) := not_lt.mpr (by linarith [(abs_le.mp hy₁).2])
        have h2 : ¬ (0 < y₂) := not_lt.mpr (by linarith [(abs_le.mp hy₂).2])
        simp [h1, h2]
      · exfalso; rw [hv0, abs_zero] at hk'
        linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) by positivity]
      · rw [abs_of_pos hv0] at hk'
        have h1 : 0 < y₁ := by linarith [(abs_le.mp hy₁).1]
        have h2 : 0 < y₂ := by linarith [(abs_le.mp hy₂).1]
        simp [h1, h2]
    refine ⟨?_, ?_⟩
    · dsimp only [f]
      have hdiff : x₁ / y₁ - x₂ / y₂ =
          ((x₁ - x₂) * y₂ + x₂ * (y₂ - y₁)) / (y₁ * y₂) := by
        field_simp [hy₁_ne, hy₂_ne]; ring
      rw [hdiff, abs_div, abs_mul]
      set M := max |x₁ - x₂| |y₁ - y₂|
      have hx2_ub : |x₂| ≤ (u₀.num.natAbs : ℝ) + 1 := by
        have h2k1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have htri : |x₂| ≤ |x₂ - (u₀ : ℝ)| + |(u₀ : ℝ)| := by
          simpa only [sub_zero] using abs_sub_le x₂ (u₀ : ℝ) 0
        linarith [rat_abs_le_natAbs_num u₀]
      have hy2_ub : |y₂| ≤ (v₀.num.natAbs : ℝ) + 1 := by
        have h2k1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
        have htri : |y₂| ≤ |y₂ - (v₀ : ℝ)| + |(v₀ : ℝ)| := by
          simpa only [sub_zero] using abs_sub_le y₂ (v₀ : ℝ) 0
        linarith [rat_abs_le_natAbs_num v₀]
      have hnum_le : |(x₁ - x₂) * y₂ + x₂ * (y₂ - y₁)| ≤
          ((u₀.num.natAbs : ℝ) + (v₀.num.natAbs : ℝ) + 2) * M := by
        have h1 : |(x₁ - x₂) * y₂| ≤ M * ((v₀.num.natAbs : ℝ) + 1) := by
          rw [abs_mul]
          exact mul_le_mul (le_max_left _ _) hy2_ub (abs_nonneg _)
            (le_trans (abs_nonneg _) (le_max_left _ _))
        have h2 : |x₂ * (y₂ - y₁)| ≤ ((u₀.num.natAbs : ℝ) + 1) * M := by
          rw [abs_mul, abs_sub_comm y₂ y₁]
          exact mul_le_mul hx2_ub (le_max_right _ _) (abs_nonneg _) (by positivity)
        linarith [abs_add_le ((x₁ - x₂) * y₂) (x₂ * (y₂ - y₁))]
      have hden_lb : (2 : ℝ) ^ (-(2 * (k : ℤ))) ≤ |y₁| * |y₂| := by
        have hmul := mul_le_mul hy₁_lb.le hy₂_lb.le (by positivity) (by positivity)
        refine hmul.trans_eq' ?_
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; omega
      have hsum_pow : (u₀.num.natAbs : ℝ) + (v₀.num.natAbs : ℝ) + 2 ≤
          (2 : ℝ) ^ (u₀.num.natAbs + v₀.num.natAbs + 3) := by
        have hnat : (u₀.num.natAbs + v₀.num.natAbs + 3 : ℕ) ≤
            2 ^ (u₀.num.natAbs + v₀.num.natAbs + 3) := Nat.lt_two_pow_self.le
        have hnatR : (u₀.num.natAbs : ℝ) + (v₀.num.natAbs : ℝ) + 3 ≤
            (2 : ℝ) ^ (u₀.num.natAbs + v₀.num.natAbs + 3) := by exact_mod_cast hnat
        linarith
      calc |(x₁ - x₂) * y₂ + x₂ * (y₂ - y₁)| / (|y₁| * |y₂|)
          ≤ (((u₀.num.natAbs : ℝ) + (v₀.num.natAbs : ℝ) + 2) * M) /
              (2 : ℝ) ^ (-(2 * (k : ℤ))) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_lb
        _ ≤ ((2 : ℝ) ^ (u₀.num.natAbs + v₀.num.natAbs + 3) * M) /
              (2 : ℝ) ^ (-(2 * (k : ℤ))) := by gcongr
        _ = (2 : ℝ) ^ (lip u₀ v₀ k) * M := by
            rw [div_eq_mul_inv, ← zpow_neg, neg_neg,
              show (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) by omega,
              zpow_natCast, mul_right_comm, ← pow_add]
            congr 2; dsimp only [lip]; omega
    · dsimp only [f]; rw [hsgn_eq, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (le_trans (abs_nonneg _) (le_max_left _ _))
  · have hv0 : (v : ℝ) ≠ 0 := huv
    have hlt : (0 : ℚ) < v ↔ (0 : ℝ) < (v : ℝ) := by rw [← Rat.cast_lt (K := ℝ)]; simp
    dsimp only [f, approx]
    refine ⟨?_, ?_⟩
    · push_cast; rw [sub_self, abs_zero]; positivity
    · simp only [hlt]; split_ifs <;> simp

end PlanarSubtype

end Computability
