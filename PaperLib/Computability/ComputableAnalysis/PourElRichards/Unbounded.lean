module

public import PaperLib.Computability.ComputableAnalysis.PourElRichards.Bounded

import PaperLib.Computability.ComputableAnalysis.BanachSpace.Operations
import Mathlib.Computability.Reduce
import TauCeti.Computability.RE

/-!
# The Unbounded Case of the Pour-El–Richards First Main Theorem

This module proves the unbounded half of the Pour-El–Richards First Main Theorem under standard
Lean axioms, building on `PaperLib.Computability.ComputableAnalysis.PourElRichards.Bounded`.
Suppose $T : X \to_{\mathrm{l.}} Y$ is a closed partially defined linear operator between
computable real Banach spaces whose domain contains an effective generating sequence $e$ with
computable image sequence $(T e_k)_{k \in \mathbb{N}}$ in $Y$, and suppose $T$ is unbounded on
the rational linear span `ratLinearSpan e`. The construction produces a computable vector
$x \in T.\mathrm{domain}$ whose image $T x$ is noncomputable in $Y$ in four stages:

1. **Dovetailed injective enumeration**: fix a dovetailed injective computable enumeration
   $a : \mathbb{N} \to \mathbb{N}$ of a noncomputable computably enumerable subset
   $A \subseteq \mathbb{N}$.
2. **Rational norm-approximation search**: using computable rational approximations to
   $\|\alpha_e(c)\|_X$ and $\|T(\alpha_e(c))\|_Y$, unboundedness on `ratLinearSpan e` yields via
   unbounded search computable sequences of positive scaling factors $q_s > 0$ and
   basis-combination codes $c_s \in \mathbb{N}$ such that
   $u_s = q_s \alpha_e(c_s) \in T.\mathrm{domain}$ satisfies
   $\|q_s \alpha_e(c_s)\|_X \le 2^{-(s+3)}$ and
   $\frac{7}{8} 4^{-a(s)} \le \|T(q_s \alpha_e(c_s))\|_Y \le \frac{9}{8} 4^{-a(s)}$ for every
   $s \in \mathbb{N}$.
3. **Rapid Cauchy convergence and sequential closedness**: the partial sums
   $x_n = \sum_{s=0}^n u_s$ define a computable rapid Cauchy stream converging to
   $x = \sum_{s=0}^\infty u_s$, while $\sum_{s=0}^\infty T u_s$ converges absolutely in $Y$ to
   $y$; sequential closedness of $T$ places $x \in T.\mathrm{domain}$ with $T x = y$.
4. **Course-of-values tail-gap contradiction**: if $y = T x$ were computable in $Y$, computable
   rational approximations $\rho(N, 2m+5)$ to $\|y - T x_N\|_Y$ would separate $m \notin A$ from
   $m \in A$ across the threshold $\frac{7}{16} 4^{-m}$ once every $j < m$ in $A$ has appeared by
   stage $N$, yielding a course-of-values decision procedure for $A$ and contradicting the
   noncomputability of $A$.

## Main declarations

- `Computability.pour_el_richards_unbounded`: Pour-El–Richards First Main Theorem for unbounded
  operators.

## Source correspondence

- M. B. Pour-El and J. I. Richards, *Computability in Analysis and Physics*, Perspectives in
  Mathematical Logic, Springer-Verlag, Berlin, 1989 (Chapter 2, First Main Theorem).
-/

public section

open scoped Topology

namespace Computability

open Weihrauch

/-! ### Pour-El–Richards First Main Theorem: Unbounded Operators -/

section UnboundedCase

private lemma hasSum_two_neg_from_two (m : ℕ) :
    HasSum (fun k : ℕ ↦ (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)))
      ((2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ))) := by
  have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ))
    (by positivity) (by norm_num)).mul_left ((2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)))
  have heq : (fun k : ℕ ↦ (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) * (1 / 2 : ℝ) ^ k) =
      fun k : ℕ ↦ (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)) := by
    funext k
    have h2 : (1 / 2 : ℝ) ^ k = (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [one_div, inv_pow, zpow_neg, zpow_natCast]
    rw [h2, ← zpow_add₀ (by norm_num)]; congr 1; omega
  have hval : (2 : ℝ) ^ (-((m + 3 : ℕ) : ℤ)) * (1 - (1 / 2 : ℝ))⁻¹ =
      (2 : ℝ) ^ (-((m + 2 : ℕ) : ℤ)) := by
    have hinv : (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) ^ (1 : ℤ) := by norm_num
    rw [hinv, ← zpow_add₀ (by norm_num)]
    exact congrArg ((2 : ℝ) ^ ·) (by omega)
  rwa [heq, hval] at hgeo

private lemma hasSum_inv_four_pow_from (m : ℕ) :
    HasSum (fun k : ℕ ↦ (4 : ℝ) ^ (-(k + m + 1 : ℤ)))
      ((1 / 3 : ℝ) * (4 : ℝ) ^ (-(m : ℤ))) := by
  have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ))
    (by positivity) (by norm_num)).mul_left ((1 / 4 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)))
  have heq : (fun k : ℕ ↦ ((1 / 4 : ℝ) * (4 : ℝ) ^ (-(m : ℤ))) * (1 / 4 : ℝ) ^ k) =
      fun k : ℕ ↦ (4 : ℝ) ^ (-(k + m + 1 : ℤ)) := by
    funext k
    have h4 : (1 / 4 : ℝ) ^ k = (4 : ℝ) ^ (-(k : ℤ)) := by
      rw [one_div, inv_pow, zpow_neg, zpow_natCast]
    have h41 : (1 / 4 : ℝ) = (4 : ℝ) ^ (-1 : ℤ) := by norm_num
    rw [h4, h41, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]; congr 1; omega
  have hval : ((1 / 4 : ℝ) * (4 : ℝ) ^ (-(m : ℤ))) * (1 - (1 / 4 : ℝ))⁻¹ =
      (1 / 3 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) := by ring
  rwa [heq, hval] at hgeo

private lemma hasSum_inv_four_pow_all :
    HasSum (fun k : ℕ ↦ (4 : ℝ) ^ (-(k : ℤ))) (4 / 3 : ℝ) := by
  have hgeo := hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by positivity) (by norm_num)
  have heq : (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) = fun k : ℕ ↦ (4 : ℝ) ^ (-(k : ℤ)) := by
    funext k; rw [one_div, inv_pow, zpow_neg, zpow_natCast]
  rwa [heq, show (1 - (1 / 4 : ℝ))⁻¹ = (4 / 3 : ℝ) by norm_num] at hgeo

private lemma tsum_ite_four_zpow_inj_le {a : ℕ → ℕ} (ha_inj : Function.Injective a)
    {N m : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (hgt : ∀ t : ℕ, P t → m < a (t + (N + 1))) :
    (∑' t : ℕ, if P t then (4 : ℝ) ^ (-(a (t + (N + 1)) : ℤ)) else 0) ≤
      (1 / 3 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) := by
  let S := {t : ℕ // P t}
  let g : S → ℕ := fun t ↦ a (t.1 + (N + 1)) - (m + 1)
  have hg_inj : Function.Injective g := by
    intro t₁ t₂ ht
    have h1 := hgt t₁.1 t₁.2; have h2 := hgt t₂.1 t₂.2
    have ha_eq : a (t₁.1 + (N + 1)) = a (t₂.1 + (N + 1)) := by dsimp only [g] at ht; omega
    have hidx := ha_inj ha_eq
    exact Subtype.ext (by omega)
  have hdom := hasSum_inv_four_pow_from m
  have hf_sub : (fun t : S ↦ (4 : ℝ) ^ (-(a (t.1 + (N + 1)) : ℤ))) =
      (fun k : ℕ ↦ (4 : ℝ) ^ (-(k + m + 1 : ℤ))) ∘ g := by
    funext t; dsimp only [Function.comp_apply, g]; have h1 := hgt t.1 t.2; congr 1; omega
  have hle_sub : (∑' t : S, (4 : ℝ) ^ (-(a (t.1 + (N + 1)) : ℤ))) ≤
      (1 / 3 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) := by
    rw [hf_sub]
    exact (tsum_comp_le_tsum_of_inj hdom.summable
      (fun _ : ℕ ↦ (zpow_pos (by norm_num : (0 : ℝ) < 4) _).le) hg_inj).trans_eq hdom.tsum_eq
  have hsub_eq := tsum_subtype ({t : ℕ | P t})
    (fun t : ℕ ↦ (4 : ℝ) ^ (-(a (t + (N + 1)) : ℤ)))
  have hind : (∑' t : ℕ, if P t then (4 : ℝ) ^ (-(a (t + (N + 1)) : ℤ)) else 0) =
      ∑' t : ℕ,
        ({t : ℕ | P t}.indicator fun t : ℕ ↦ (4 : ℝ) ^ (-(a (t + (N + 1)) : ℤ))) t :=
    tsum_congr fun t ↦ by simp [Set.indicator]
  rw [hind, ← hsub_eq]
  exact hle_sub

private lemma nat_partrec_iterate (s₀ : ℕ) {step : ℕ →. ℕ} (hstep : Partrec step) :
    Partrec fun m : ℕ ↦
      Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some s₀) (fun _ ih ↦ ih.bind step) m := by
  let gNat : ℕ →. ℕ := fun code ↦ step code.unpair.2.unpair.2
  have hg : Nat.Partrec gNat :=
    Partrec.nat_iff.mp (hstep.comp
      (Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.unpair))))
  have hf : Nat.Partrec (fun _ : ℕ ↦ Part.some s₀) :=
    Partrec.nat_iff.mp (Computable.const s₀)
  have hprec : Partrec (Nat.unpaired fun a n ↦
      Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some s₀)
        (fun y IH ↦ IH.bind fun i ↦ gNat (Nat.pair a (Nat.pair y i))) n) :=
    Partrec.nat_iff.mpr (Nat.Partrec.prec hf hg)
  have hpair0 : Computable fun m : ℕ ↦ Nat.pair 0 m :=
    Primrec₂.natPair.to_comp.comp (Computable.const 0) Computable.id
  refine (hprec.comp hpair0).of_eq fun m ↦ ?_
  refine (by simp [Nat.unpaired] : Nat.unpaired (fun a n ↦
        Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some s₀)
          (fun y IH ↦ IH.bind fun i ↦ gNat (Nat.pair a (Nat.pair y i))) n) (Nat.pair 0 m) =
      Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some s₀)
        (fun y IH ↦ IH.bind fun i ↦ gNat (Nat.pair 0 (Nat.pair y i))) m).trans ?_
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some s₀)
        (fun y IH ↦ IH.bind fun i ↦ gNat (Nat.pair 0 (Nat.pair y i))) m).bind
      (fun i ↦ gNat (Nat.pair 0 (Nat.pair m i))) = _
    rw [ih]
    refine congrArg (Part.bind _) (funext fun i ↦ ?_)
    dsimp only [gNat]; rw [Nat.unpair_pair, Nat.unpair_pair]

private lemma computable_decide_exists_lt {α : Type*} [Primcodable α]
    {bound : α → ℕ} {P : α → ℕ → Prop} [∀ a k, Decidable (P a k)]
    (hbound : Computable bound) (hP : Computable fun p : α × ℕ ↦ decide (P p.1 p.2)) :
    Computable fun a ↦ decide (∃ k < bound a, P a k) := by
  have hrec : Computable fun a ↦
      Nat.rec (motive := fun _ ↦ Bool) false (fun k acc ↦ acc || decide (P a k)) (bound a) :=
    Computable.nat_rec hbound (Computable.const false)
      (Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd)
        (hP.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  refine hrec.of_eq fun a ↦ ?_
  suffices ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ Bool) false (fun k acc ↦ acc || decide (P a k)) n =
      decide (∃ k < n, P a k) from this (bound a)
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    dsimp only; rw [ih]
    cases hb1 : decide (∃ k < n, P a k) <;> cases hb2 : decide (P a n)
    · rw [Bool.false_or, eq_comm, decide_eq_false_iff_not]
      rintro ⟨k, hk, hPk⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact of_decide_eq_false hb1 ⟨k, hlt, hPk⟩
      · exact of_decide_eq_false hb2 hPk
    · rw [Bool.false_or, eq_comm, decide_eq_true_iff]
      exact ⟨n, Nat.lt_succ_self n, of_decide_eq_true hb2⟩
    · rw [Bool.true_or, eq_comm, decide_eq_true_iff]
      obtain ⟨k, hk, hPk⟩ := of_decide_eq_true hb1
      exact ⟨k, Nat.lt_succ_of_lt hk, hPk⟩
    · rw [Bool.true_or, eq_comm, decide_eq_true_iff]
      exact ⟨n, Nat.lt_succ_self n, of_decide_eq_true hb2⟩

private lemma computable_decide_forall_lt {α : Type*} [Primcodable α]
    {bound : α → ℕ} {P : α → ℕ → Prop} [∀ a k, Decidable (P a k)]
    (hbound : Computable bound) (hP : Computable fun p : α × ℕ ↦ decide (P p.1 p.2)) :
    Computable fun a ↦ decide (∀ k < bound a, P a k) := by
  have hrec : Computable fun a ↦
      Nat.rec (motive := fun _ ↦ Bool) true (fun k acc ↦ acc && decide (P a k)) (bound a) :=
    Computable.nat_rec hbound (Computable.const true)
      (Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
        (hP.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂
  refine hrec.of_eq fun a ↦ ?_
  suffices ∀ n : ℕ,
      Nat.rec (motive := fun _ ↦ Bool) true (fun k acc ↦ acc && decide (P a k)) n =
      decide (∀ k < n, P a k) from this (bound a)
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    dsimp only; rw [ih]
    cases hb1 : decide (∀ k < n, P a k) <;> cases hb2 : decide (P a n)
    · rw [Bool.false_and, eq_comm, decide_eq_false_iff_not]
      exact fun hall ↦ of_decide_eq_false hb2 (hall n (Nat.lt_succ_self n))
    · rw [Bool.false_and, eq_comm, decide_eq_false_iff_not]
      exact fun hall ↦ of_decide_eq_false hb1 fun k hk ↦ hall k (Nat.lt_succ_of_lt hk)
    · rw [Bool.true_and, eq_comm, decide_eq_false_iff_not]
      exact fun hall ↦ of_decide_eq_false hb2 (hall n (Nat.lt_succ_self n))
    · rw [Bool.true_and, eq_comm, decide_eq_true_iff]
      intro k hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
      · exact of_decide_eq_true hb1 k hlt
      · exact of_decide_eq_true hb2

private lemma computable_rat_two_zpow_neg :
    Computable fun ℓ : ℕ ↦ (2 : ℚ) ^ (-(ℓ : ℤ)) :=
  computable_rat_zpow.comp (Computable.const (2 : ℚ))
    (primrec_int_neg.to_comp.comp primrec_int_ofNat.to_comp)

private lemma computable_rat_four_zpow_neg :
    Computable fun k : ℕ ↦ (4 : ℚ) ^ (-(k : ℤ)) :=
  computable_rat_zpow.comp (Computable.const (4 : ℚ))
    (primrec_int_neg.to_comp.comp primrec_int_ofNat.to_comp)

private lemma exists_computable_stage_selection
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {e : ℕ → X} {T : X →ₗ.[ℝ] Y} (hdom : ∀ k : ℕ, e k ∈ T.domain)
    (hunbdd : ¬ IsBoundedOnRatSpan e T hdom)
    {a : ℕ → ℕ} (ha_comp : Computable a)
    {μX μY : ℕ → ℕ → ℚ} (hμX_comp : Computable₂ μX) (hμY_comp : Computable₂ μY)
    (hμX_bnd : ∀ c ℓ : ℕ,
      |‖ratCombSeq e c‖ - (μX c ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)))
    (hμY_T : ∀ c ℓ : ℕ,
      |‖T ⟨ratCombSeq e c, ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e c)⟩‖ -
        (μY c ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ))) :
    ∃ (qs : ℕ → ℚ) (cs : ℕ → ℕ),
      Computable qs ∧ Computable cs ∧
      (∀ s : ℕ, 0 < qs s) ∧
      (∀ s : ℕ,
        ‖(qs s : ℝ) • ratCombSeq e (cs s)‖ ≤ (2 : ℝ) ^ (-((s + 3 : ℕ) : ℤ))) ∧
      (∀ s : ℕ,
        let Tus := (qs s : ℝ) •
          T ⟨ratCombSeq e (cs s), ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e (cs s))⟩
        (7 / 8 : ℝ) * (4 : ℝ) ^ (-(a s : ℤ)) ≤ ‖Tus‖ ∧
          ‖Tus‖ ≤ (9 / 8 : ℝ) * (4 : ℝ) ^ (-(a s : ℤ))) := by
  classical
  let Bs : ℕ → ℕ := fun s ↦ s + 2 * a s + 5
  have hBs_comp : Computable Bs :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.id
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) ha_comp))
      (Computable.const 5)
  let searchPred : ℕ × ℕ → Prop := fun p ↦
    let s := p.1; let c := p.2.unpair.1; let ℓ := p.2.unpair.2
    (16 : ℚ) * (2 : ℚ) ^ (-(ℓ : ℤ)) < μY c ℓ ∧
      (2 : ℚ) ^ Bs s * (μX c ℓ + (2 : ℚ) ^ (-(ℓ : ℤ))) <
        μY c ℓ - (2 : ℚ) ^ (-(ℓ : ℤ))
  have hsearch_comp : ComputablePred searchPred := by
    have hc : Computable fun p : ℕ × ℕ ↦ p.2.unpair.1 :=
      Computable.fst.comp (Computable.unpair.comp Computable.snd)
    have hℓ : Computable fun p : ℕ × ℕ ↦ p.2.unpair.2 :=
      Computable.snd.comp (Computable.unpair.comp Computable.snd)
    have h2neg := computable_rat_two_zpow_neg.comp hℓ
    have hmuY := hμY_comp.comp hc hℓ
    have hmuX := hμX_comp.comp hc hℓ
    have h2Bs : Computable fun p : ℕ × ℕ ↦ (2 : ℚ) ^ Bs p.1 :=
      computable_rat_pow.comp (Computable.const (2 : ℚ)) (hBs_comp.comp Computable.fst)
    exact (ComputablePred.computable_of_manyOneReducible
        ⟨_, (computable_rat_mul.comp (Computable.const (16 : ℚ)) h2neg).pair hmuY,
          fun _ ↦ Iff.rfl⟩ computablePred_rat_lt).and
      (ComputablePred.computable_of_manyOneReducible
        ⟨_, (computable_rat_mul.comp h2Bs (computable_rat_add.comp hmuX h2neg)).pair
          (computable_rat_sub.comp hmuY h2neg), fun _ ↦ Iff.rfl⟩ computablePred_rat_lt)
  have hsearch_ex : ∀ s : ℕ, ∃ k : ℕ, searchPred (s, k) := fun s ↦ by
    obtain ⟨u, hu, hgt_u⟩ :=
      not_isBoundedOnRatSpan_iff.mp hunbdd ((2 : ℝ) ^ Bs s + 1) (by positivity)
    rw [← range_ratCombSeq] at hu
    obtain ⟨c, rfl⟩ := hu
    have hc_dom := ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e c)
    set Tu := T ⟨ratCombSeq e c, hc_dom⟩
    have huc_pos : 0 < ‖ratCombSeq e c‖ := by
      by_contra hle; push Not at hle
      have h0 : ratCombSeq e c = 0 := norm_le_zero_iff.mp hle
      have hTu0 : Tu = 0 :=
        (congrArg T (Subtype.ext h0 : (⟨ratCombSeq e c, hc_dom⟩ : T.domain) = 0)).trans
          T.map_zero
      rw [h0, norm_zero, mul_zero, hTu0, norm_zero] at hgt_u
      exact lt_irrefl 0 hgt_u
    have hgap : 0 < ‖Tu‖ - (2 : ℝ) ^ Bs s * ‖ratCombSeq e c‖ := by linarith
    have hTu_pos : 0 < ‖Tu‖ := by
      have : 0 ≤ (2 : ℝ) ^ Bs s * ‖ratCombSeq e c‖ := by positivity
      linarith
    have htend0 :
        Filter.Tendsto (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-(ℓ : ℤ))) Filter.atTop (𝓝 0) := by
      have heq : (fun ℓ : ℕ ↦ (2 : ℝ) ^ (-(ℓ : ℤ))) =
          fun ℓ : ℕ ↦ ((2 : ℝ)⁻¹) ^ ℓ := by
        funext ℓ; rw [zpow_neg, zpow_natCast, inv_pow]
      rw [heq]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    have hε1 : 0 < ‖Tu‖ / 18 := by positivity
    obtain ⟨ℓ, hℓ1, hℓ2⟩ := ((htend0.eventually (gt_mem_nhds hε1)).and
      (htend0.eventually (gt_mem_nhds (by positivity :
        0 < (‖Tu‖ - (2 : ℝ) ^ Bs s * ‖ratCombSeq e c‖) /
          (3 * ((2 : ℝ) ^ Bs s + 1)))))).exists
    refine ⟨Nat.pair c ℓ, ?_⟩
    dsimp only [searchPred]; rw [Nat.unpair_pair]
    have hbX := (abs_le.mp (hμX_bnd c ℓ)).1
    have hbY := (abs_le.mp (hμY_T c ℓ)).2
    have hgap2 : (2 * (2 : ℝ) ^ Bs s + 2) * (2 : ℝ) ^ (-(ℓ : ℤ)) <
        ‖Tu‖ - (2 : ℝ) ^ Bs s * ‖ratCombSeq e c‖ := by
      have hpos_den : (0 : ℝ) < 3 * ((2 : ℝ) ^ Bs s + 1) := by positivity
      have hm := (mul_lt_mul_of_pos_left hℓ2 hpos_den).trans_eq (mul_div_cancel₀ _ hpos_den.ne')
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_pos (by positivity) _
      nlinarith
    refine ⟨Rat.cast_lt (K := ℝ).mp (by push_cast; linarith),
      Rat.cast_lt (K := ℝ).mp ?_⟩
    push_cast
    have h2Bs_pos : (0 : ℝ) < (2 : ℝ) ^ Bs s := by positivity
    have hTu_eq : ‖T ⟨ratCombSeq e c, hc_dom⟩‖ = ‖Tu‖ := rfl
    nlinarith
  let pairSeq : ℕ → ℕ := fun s ↦ Nat.find (hsearch_ex s)
  have hpair_comp : Computable pairSeq := Computable.find hsearch_comp hsearch_ex
  let cs : ℕ → ℕ := fun s ↦ (pairSeq s).unpair.1
  let ls : ℕ → ℕ := fun s ↦ (pairSeq s).unpair.2
  have hcs_comp : Computable cs := Computable.fst.comp (Computable.unpair.comp hpair_comp)
  have hls_comp : Computable ls := Computable.snd.comp (Computable.unpair.comp hpair_comp)
  have hspec : ∀ s : ℕ,
      (16 : ℚ) * (2 : ℚ) ^ (-(ls s : ℤ)) < μY (cs s) (ls s) ∧
        (2 : ℚ) ^ Bs s * (μX (cs s) (ls s) + (2 : ℚ) ^ (-(ls s : ℤ))) <
          μY (cs s) (ls s) - (2 : ℚ) ^ (-(ls s : ℤ)) :=
    fun s ↦ by simpa [searchPred, pairSeq, cs, ls] using Nat.find_spec (hsearch_ex s)
  let qs : ℕ → ℚ := fun s ↦ (4 : ℚ) ^ (-(a s : ℤ)) / μY (cs s) (ls s)
  have hqs_comp : Computable qs :=
    computable_rat_div.comp (computable_rat_four_zpow_neg.comp ha_comp)
      (hμY_comp.comp hcs_comp hls_comp)
  have hqs_pos : ∀ s : ℕ, 0 < qs s :=
    fun s ↦ div_pos (zpow_pos (by norm_num) _)
      (lt_trans (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) (hspec s).1)
  refine ⟨qs, cs, hqs_comp, hcs_comp, hqs_pos, fun s ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨h1_q, h2_q⟩ := hspec s
    have h1 : (16 : ℝ) * (2 : ℝ) ^ (-(ls s : ℤ)) < (μY (cs s) (ls s) : ℝ) := by
      simpa using Rat.cast_lt (K := ℝ).mpr h1_q
    have h2 : (2 : ℝ) ^ Bs s * ((μX (cs s) (ls s) : ℝ) + (2 : ℝ) ^ (-(ls s : ℤ))) <
        (μY (cs s) (ls s) : ℝ) - (2 : ℝ) ^ (-(ls s : ℤ)) := by
      simpa using Rat.cast_lt (K := ℝ).mpr h2_q
    have hμY_pos : (0 : ℝ) < (μY (cs s) (ls s) : ℝ) :=
      lt_trans (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) h1
    have huc_le :
        ‖ratCombSeq e (cs s)‖ ≤ (μX (cs s) (ls s) : ℝ) + (2 : ℝ) ^ (-(ls s : ℤ)) := by
      linarith [(abs_le.mp (hμX_bnd (cs s) (ls s))).2]
    have h2Bs_uc : (2 : ℝ) ^ Bs s * ‖ratCombSeq e (cs s)‖ ≤ (μY (cs s) (ls s) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left huc_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ Bs s)
      linarith [zpow_pos (by positivity : (0 : ℝ) < 2) (-(ls s : ℤ))]
    have hqs_pos_r : (0 : ℝ) < (qs s : ℝ) := by exact_mod_cast hqs_pos s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hqs_pos_r]
    have hqs_cast : (qs s : ℝ) = (4 : ℝ) ^ (-(a s : ℤ)) / (μY (cs s) (ls s) : ℝ) := by
      dsimp only [qs]; push_cast; rfl
    rw [hqs_cast, div_mul_eq_mul_div, div_le_iff₀ hμY_pos]
    have hstep1 : (4 : ℝ) ^ (-(a s : ℤ)) * ‖ratCombSeq e (cs s)‖ ≤
        (4 : ℝ) ^ (-(a s : ℤ)) * ((2 : ℝ) ^ (-(Bs s : ℤ)) * (μY (cs s) (ls s) : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (zpow_pos (by norm_num : (0 : ℝ) < 4) _).le
      rw [zpow_neg, zpow_natCast, ← div_eq_inv_mul, le_div_iff₀' (by positivity)]
      exact h2Bs_uc
    have h4eq : (4 : ℝ) ^ (-(a s : ℤ)) = (2 : ℝ) ^ (-(2 * a s : ℕ) : ℤ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
      congr 1; push_cast; ring
    have hexp_le : (4 : ℝ) ^ (-(a s : ℤ)) * (2 : ℝ) ^ (-(Bs s : ℤ)) ≤
        (2 : ℝ) ^ (-((s + 3 : ℕ) : ℤ)) := by
      rw [h4eq, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by dsimp only [Bs]; omega)
    calc (4 : ℝ) ^ (-(a s : ℤ)) * ‖ratCombSeq e (cs s)‖
        ≤ (4 : ℝ) ^ (-(a s : ℤ)) *
            ((2 : ℝ) ^ (-(Bs s : ℤ)) * (μY (cs s) (ls s) : ℝ)) := hstep1
      _ = ((4 : ℝ) ^ (-(a s : ℤ)) * (2 : ℝ) ^ (-(Bs s : ℤ))) *
            (μY (cs s) (ls s) : ℝ) := by ring
      _ ≤ (2 : ℝ) ^ (-((s + 3 : ℕ) : ℤ)) * (μY (cs s) (ls s) : ℝ) :=
          mul_le_mul_of_nonneg_right hexp_le hμY_pos.le
  · dsimp only
    obtain ⟨h1_q, -⟩ := hspec s
    have h1 : (16 : ℝ) * (2 : ℝ) ^ (-(ls s : ℤ)) < (μY (cs s) (ls s) : ℝ) := by
      simpa using Rat.cast_lt (K := ℝ).mpr h1_q
    have hμY_pos : (0 : ℝ) < (μY (cs s) (ls s) : ℝ) :=
      lt_trans (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) h1
    have hqs_pos_r : (0 : ℝ) < (qs s : ℝ) := by exact_mod_cast hqs_pos s
    have hqs_cast : (qs s : ℝ) = (4 : ℝ) ^ (-(a s : ℤ)) / (μY (cs s) (ls s) : ℝ) := by
      dsimp only [qs]; push_cast; rfl
    set Tc := T ⟨ratCombSeq e (cs s),
      ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e (cs s))⟩
    have herr := hμY_T (cs s) (ls s)
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (-(a s : ℤ)) := zpow_pos (by norm_num : (0 : ℝ) < 4) _
    have hdiff : |‖(qs s : ℝ) • Tc‖ - (4 : ℝ) ^ (-(a s : ℤ))| ≤
        (1 / 16 : ℝ) * (4 : ℝ) ^ (-(a s : ℤ)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hqs_pos_r, hqs_cast]
      have heq : (4 : ℝ) ^ (-(a s : ℤ)) / (μY (cs s) (ls s) : ℝ) * ‖Tc‖ -
          (4 : ℝ) ^ (-(a s : ℤ)) =
          (4 : ℝ) ^ (-(a s : ℤ)) * ((‖Tc‖ - (μY (cs s) (ls s) : ℝ)) /
            (μY (cs s) (ls s) : ℝ)) := by field_simp [hμY_pos.ne']
      rw [heq, abs_mul, abs_of_pos h4_pos, abs_div, abs_of_pos hμY_pos, mul_comm (1 / 16 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ h4_pos.le
      rw [div_le_iff₀ hμY_pos]; linarith
    have habs := abs_le.mp hdiff
    exact ⟨by linarith, by linarith⟩

private lemma computablePred_of_tail_gap
    {A : Set ℕ} {a : ℕ → ℕ} (ha_comp : Computable a) (ha_inj : Function.Injective a)
    (ha_range : Set.range a = A) {ρ : ℕ → ℕ → ℚ} (hρ_comp : Computable₂ ρ)
    (hrem_gap : ∀ (m N : ℕ),
      (∀ s : ℕ, a s < m → s ≤ N) →
      (¬ (∃ s ≤ N, a s = m)) →
      ((m ∉ A → ρ N (2 * m + 5) < (7 / 16 : ℚ) * (4 : ℚ) ^ (-(m : ℤ))) ∧
        (m ∈ A → (7 / 16 : ℚ) * (4 : ℚ) ^ (-(m : ℤ)) < ρ N (2 * m + 5)))) :
    ComputablePred (· ∈ A) := by
  classical
  let covBool : ℕ → ℕ → Bool := fun code N ↦
    let L := binaryWordEquiv code
    decide (∀ j < L.length, L.getD j false = true → ∃ s < N + 1, a s = j)
  have hcovBool_comp : Computable₂ covBool := by
    have hex_s : Computable fun p : ((ℕ × ℕ) × ℕ) ↦
        decide (∃ s < p.1.2 + 1, a s = p.2) :=
      computable_decide_exists_lt
        (Computable.succ.comp (Computable.snd.comp Computable.fst))
        (Primrec.eq.decide.to_comp.comp (ha_comp.comp Computable.snd)
          (Computable.snd.comp Computable.fst))
    have himp : Computable fun p : (ℕ × ℕ) × ℕ ↦
        decide ((binaryWordEquiv p.1.1).getD p.2 false = true →
          ∃ s < p.1.2 + 1, a s = p.2) := by
      have hbit : Computable fun p : (ℕ × ℕ) × ℕ ↦
          (binaryWordEquiv p.1.1).getD p.2 false :=
        (Primrec.list_getD false).to_comp.comp
          (computable_binaryWordEquiv.comp (Computable.fst.comp Computable.fst)) Computable.snd
      refine (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hbit) hex_s).of_eq fun p ↦ ?_
      cases hb : (binaryWordEquiv p.1.1).getD p.2 false <;> simp
    exact Computable₂.mk (computable_decide_forall_lt
      (Computable.list_length.comp (computable_binaryWordEquiv.comp Computable.fst)) himp)
  let nextBit : List Bool → ℕ → Bool := fun L N ↦
    let m := L.length
    decide (∃ s < N + 1, a s = m) ||
      decide ((7 / 16 : ℚ) * (4 : ℚ) ^ (-(m : ℤ)) < ρ N (2 * m + 5))
  have hnextBit_comp : Computable₂ nextBit := by
    have hex_m : Computable fun p : List Bool × ℕ ↦
        decide (∃ s < p.2 + 1, a s = p.1.length) :=
      computable_decide_exists_lt (Computable.succ.comp Computable.snd)
        (Primrec.eq.decide.to_comp.comp (ha_comp.comp Computable.snd)
          (Computable.list_length.comp (Computable.fst.comp Computable.fst)))
    have hm : Computable fun p : List Bool × ℕ ↦ p.1.length :=
      Computable.list_length.comp Computable.fst
    have hthr : Computable fun p : List Bool × ℕ ↦
        (7 / 16 : ℚ) * (4 : ℚ) ^ (-(p.1.length : ℤ)) :=
      computable_rat_mul.comp (Computable.const (7 / 16 : ℚ))
        (computable_rat_four_zpow_neg.comp hm)
    have hrho_val : Computable fun p : List Bool × ℕ ↦ ρ p.2 (2 * p.1.length + 5) :=
      hρ_comp.comp Computable.snd
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 2) hm) (Computable.const 5))
    obtain ⟨ltBool, hltBool_comp, hltBool_eq⟩ :=
      ComputablePred.computable_iff.mp computablePred_rat_lt
    have hcmp : Computable fun p : List Bool × ℕ ↦
        decide ((7 / 16 : ℚ) * (4 : ℚ) ^ (-(p.1.length : ℤ)) < ρ p.2 (2 * p.1.length + 5)) :=
      (hltBool_comp.comp (hthr.pair hrho_val)).of_eq fun p ↦ by
        have hiff := congr_fun hltBool_eq
          ((7 / 16 : ℚ) * (4 : ℚ) ^ (-(p.1.length : ℤ)), ρ p.2 (2 * p.1.length + 5))
        cases hb : ltBool
            ((7 / 16 : ℚ) * (4 : ℚ) ^ (-(p.1.length : ℤ)), ρ p.2 (2 * p.1.length + 5))
        · symm; rw [decide_eq_false_iff_not]; intro hlt
          cases hb ▸ Eq.mp hiff hlt
        · symm; rw [decide_eq_true_iff]; exact Eq.mpr hiff hb
    exact Computable₂.mk (Primrec.or.to_comp.comp hex_m hcmp)
  let stepCode : ℕ →. ℕ := fun code ↦
    (Nat.rfind fun N ↦ Part.some (covBool code N)).map fun N ↦
      let L := binaryWordEquiv code
      binaryWordEquiv.symm (L ++ [nextBit L N])
  have hstepCode_partrec : Partrec stepCode := by
    have hL : Computable fun p : ℕ × ℕ ↦ binaryWordEquiv p.1 :=
      computable_binaryWordEquiv.comp Computable.fst
    exact (Partrec.rfind hcovBool_comp.partrec₂).map
      (Computable₂.mk (computable_binaryWordEquiv_symm.comp
        (Computable.list_concat.comp hL (hnextBit_comp.comp hL Computable.snd))))
  let iterCode : ℕ →. ℕ := fun m ↦
    Nat.rec (motive := fun _ ↦ Part ℕ) (Part.some (binaryWordEquiv.symm []))
      (fun _ ih ↦ ih.bind stepCode) m
  have hiter_partrec : Partrec iterCode :=
    nat_partrec_iterate (binaryWordEquiv.symm []) hstepCode_partrec
  let trueList : ℕ → List Bool := fun m ↦ List.ofFn fun j : Fin m ↦ decide ((j : ℕ) ∈ A)
  have hstep_true : ∀ m : ℕ,
      binaryWordEquiv.symm (trueList (m + 1)) ∈
        stepCode (binaryWordEquiv.symm (trueList m)) := by
    intro m
    let code_m := binaryWordEquiv.symm (trueList m)
    have hL_eq : binaryWordEquiv code_m = trueList m := binaryWordEquiv.apply_symm_apply _
    have hexN : ∃ N : ℕ, covBool code_m N = true := by
      suffices ∀ k ≤ m, ∃ N : ℕ, ∀ j < k, (trueList m).getD j false = true →
          ∃ s < N + 1, a s = j by
        obtain ⟨N, hN⟩ := this m le_rfl
        refine ⟨N, ?_⟩
        dsimp only [covBool]; rw [hL_eq, decide_eq_true_iff]
        simpa [trueList] using hN
      intro k hk; induction k with
      | zero => exact ⟨0, fun _ hj _ ↦ absurd hj (Nat.not_lt_zero _)⟩
      | succ k ih =>
        obtain ⟨N₁, hN₁⟩ := ih (Nat.le_of_succ_le hk)
        have hk_lt : k < (trueList m).length := by simp [trueList]; omega
        by_cases hgk : (trueList m).getD k false = true
        · have hkA : k ∈ A := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt,
              Option.getD_some] at hgk
            simpa [trueList] using hgk
          rw [← ha_range] at hkA
          obtain ⟨sk, hsk⟩ := hkA
          refine ⟨max N₁ sk, fun j hj hgj ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · obtain ⟨s, hs, has⟩ := hN₁ j hlt hgj; exact ⟨s, by omega, has⟩
          · exact ⟨sk, by omega, hsk⟩
        · refine ⟨N₁, fun j hj hgj ↦ ?_⟩
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact hN₁ j hlt hgj
          · exact absurd hgj hgk
    obtain ⟨Nw, hNw⟩ := hexN
    obtain ⟨Nm, hNm_mem, _⟩ := Nat.rfind_min' (p := fun N ↦ covBool code_m N) hNw
    have hNm_true : covBool code_m Nm = true :=
      (Part.mem_some_iff.mp (Nat.rfind_spec hNm_mem)).symm
    have hcov_m : ∀ s : ℕ, a s < m → s ≤ Nm := by
      intro s has_lt
      dsimp only [covBool] at hNm_true
      rw [hL_eq, decide_eq_true_iff] at hNm_true
      have hlen : a s < (trueList m).length := by simp [trueList, has_lt]
      have hget : (trueList m).getD (a s) false = true := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
        have hmemA : a s ∈ A := ha_range ▸ ⟨s, rfl⟩
        simp [trueList, hmemA]
      obtain ⟨s', hs', has'⟩ := hNm_true (a s) hlen hget
      have hss' : s = s' := ha_inj has'.symm
      omega
    have hbit_eq : nextBit (trueList m) Nm = decide (m ∈ A) := by
      dsimp only [nextBit]
      have hlen_m : (trueList m).length = m := by simp [trueList]
      rw [hlen_m]
      by_cases hin : ∃ s < Nm + 1, a s = m
      · obtain ⟨s, hs, has⟩ := hin
        have hmA : m ∈ A := ha_range ▸ ⟨s, has⟩
        rw [decide_eq_true ⟨s, hs, has⟩, decide_eq_true hmA, Bool.true_or]
      · have hnot_le : ¬ ∃ s ≤ Nm, a s = m :=
          fun ⟨s, hs, has⟩ ↦ hin ⟨s, by omega, has⟩
        obtain ⟨hnotA_lt, hA_gt⟩ := hrem_gap m Nm hcov_m hnot_le
        rw [decide_eq_false hin, Bool.false_or]
        by_cases hmA : m ∈ A
        · rw [decide_eq_true (hA_gt hmA), decide_eq_true hmA]
        · have hnot_gt : ¬ ((7 / 16 : ℚ) * (4 : ℚ) ^ (-(m : ℤ)) < ρ Nm (2 * m + 5)) :=
            not_lt.mpr (hnotA_lt hmA).le
          rw [decide_eq_false hnot_gt, decide_eq_false hmA]
    have htrue_succ : trueList (m + 1) = trueList m ++ [decide (m ∈ A)] := by
      dsimp only [trueList]; rw [List.ofFn_succ']; simp [Fin.val_castSucc, Fin.val_last]
    change binaryWordEquiv.symm (trueList (m + 1)) ∈
      (Nat.rfind fun N ↦ Part.some (covBool code_m N)).map
        (fun N ↦ binaryWordEquiv.symm
          (binaryWordEquiv code_m ++ [nextBit (binaryWordEquiv code_m) N]))
    have hmapped := Part.mem_map
      (fun N ↦ binaryWordEquiv.symm
        (binaryWordEquiv code_m ++ [nextBit (binaryWordEquiv code_m) N])) hNm_mem
    have heq_out : binaryWordEquiv.symm
        (binaryWordEquiv code_m ++ [nextBit (binaryWordEquiv code_m) Nm]) =
        binaryWordEquiv.symm (trueList (m + 1)) := by rw [hL_eq, hbit_eq, ← htrue_succ]
    rwa [heq_out] at hmapped
  have hiter_true : ∀ m : ℕ, binaryWordEquiv.symm (trueList m) ∈ iterCode m := by
    intro m; induction m with
    | zero => simp [iterCode, trueList]
    | succ m ih =>
      exact Part.mem_bind_iff.mpr ⟨binaryWordEquiv.symm (trueList m), ih, hstep_true m⟩
  have htrueList_comp : Computable trueList :=
    (computable_binaryWordEquiv.comp (hiter_partrec.of_eq_tot hiter_true)).of_eq fun m ↦
      binaryWordEquiv.apply_symm_apply (trueList m)
  have hdecA_comp : Computable fun m : ℕ ↦ (trueList (m + 1)).getD m false :=
    (Primrec.list_getD false).to_comp.comp (htrueList_comp.comp Computable.succ) Computable.id
  refine ComputablePred.computable_iff.mpr ⟨fun m ↦ (trueList (m + 1)).getD m false, hdecA_comp,
    funext fun m ↦ propext ?_⟩
  dsimp only
  have hlt : m < (trueList (m + 1)).length := by simp [trueList]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  dsimp only [trueList]
  rw [List.getElem_ofFn, decide_eq_true_iff]

/-- **Pour-El–Richards First Main Theorem (Unbounded Case)**:
if a closed linear operator $T : X \to_{\mathrm{l.}} Y$ between computable Banach spaces contains
an effective generating sequence $e$ in its domain, maps $e$ to a computable sequence in $Y$, and
is unbounded on `ratLinearSpan e` (`¬ IsBoundedOnRatSpan e T hdom`), then there exists a vector
$x \in X$ and $hx : x \in T.\mathrm{domain}$ such that $x$ is computable in $X$ yet
$T \langle x, hx \rangle$ is not computable in $Y$. -/
theorem pour_el_richards_unbounded
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {e : ℕ → X} {f : ℕ → Y}
    (he : IsEffectiveGeneratingSeq e) (hf : IsEffectiveGeneratingSeq f)
    {T : X →ₗ.[ℝ] Y} (hT_closed : T.IsClosed) (hdom : ∀ k : ℕ, e k ∈ T.domain)
    (hTe : IsComputableMap Representation.natRep (banachCauchyRep hf.dense)
      ((fun k : ℕ ↦ T ⟨e k, hdom k⟩) : ℕ →. Y))
    (hunbdd : ¬ IsBoundedOnRatSpan e T hdom) :
    ∃ (x : X) (hx : x ∈ T.domain),
      (banachCauchyRep he.dense).IsComputablePoint x ∧
        ¬ (banachCauchyRep hf.dense).IsComputablePoint (T ⟨x, hx⟩) := by
  classical
  obtain ⟨A, -, hA_not_comp, a, ha_comp, ha_inj, ha_range⟩ :=
    exists_computable_injective_not_computablePred_range
  obtain ⟨μX, hμX_comp, hμX_bnd⟩ :=
    isComputableMap_nat_cauchyRepReal_iff.mp he.isComputableMap_norm
  obtain ⟨μY, hμY_comp, hμY_bnd⟩ :=
    isComputableMap_nat_cauchyRepReal_iff.mp (isComputableMap_norm_ratCombSeq_of_seq hf hTe)
  have hμY_T : ∀ c ℓ : ℕ,
      |‖T ⟨ratCombSeq e c, ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e c)⟩‖ -
        (μY c ℓ : ℝ)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := fun c ℓ ↦ by
    rw [linearPMap_ratCombSeq hdom c]; exact hμY_bnd c ℓ
  obtain ⟨qs, cs, hqs_comp, hcs_comp, -, hus_norm_raw, hTus_bounds_raw⟩ :=
    exists_computable_stage_selection hdom hunbdd ha_comp hμX_comp hμY_comp hμX_bnd hμY_T
  let usCode : ℕ → ℕ := fun s ↦
    codeSMul (@Encodable.encode ℚ Primcodable.toEncodable (qs s)) (cs s)
  have husCode_comp : Computable usCode :=
    computable_codeSMul.comp (Computable.encode.comp hqs_comp) hcs_comp
  let us : ℕ → X := fun s ↦ ratCombSeq e (usCode s)
  have hus_eq : ∀ s : ℕ, us s = (qs s : ℝ) • ratCombSeq e (cs s) := fun s ↦ by
    dsimp only [us, usCode]; rw [ratCombSeq_codeSMul, Denumerable.ofNat_encode]
  have hus_dom : ∀ s : ℕ, us s ∈ T.domain :=
    fun s ↦ ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e (usCode s))
  let Tus : ℕ → Y := fun s ↦ T ⟨us s, hus_dom s⟩
  have hTus_eq : ∀ s : ℕ, Tus s = (qs s : ℝ) •
      T ⟨ratCombSeq e (cs s), ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e (cs s))⟩ :=
    fun s ↦ (congrArg T (Subtype.ext (hus_eq s) :
      (⟨us s, hus_dom s⟩ : T.domain) = (qs s : ℝ) • _)).trans (T.map_smul (qs s : ℝ) _)
  have hus_norm : ∀ s : ℕ, ‖us s‖ ≤ (2 : ℝ) ^ (-((s + 3 : ℕ) : ℤ)) :=
    fun s ↦ (hus_eq s).symm ▸ hus_norm_raw s
  have hTus_bounds : ∀ s : ℕ,
      (7 / 8 : ℝ) * (4 : ℝ) ^ (-(a s : ℤ)) ≤ ‖Tus s‖ ∧
        ‖Tus s‖ ≤ (9 / 8 : ℝ) * (4 : ℝ) ^ (-(a s : ℤ)) :=
    fun s ↦ (hTus_eq s).symm ▸ hTus_bounds_raw s
  let pCode : ℕ → ℕ := fun n ↦
    Nat.rec (usCode 0) (fun s prev ↦ codeAdd prev (usCode (s + 1))) n
  have hpCode_comp : Computable pCode :=
    Computable.nat_rec Computable.id (Computable.const (usCode 0))
      (computable_codeAdd.comp (Computable.snd.comp Computable.snd)
        (husCode_comp.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  have hpCode_eval : ∀ n : ℕ,
      ratCombSeq e (pCode n) = ∑ s ∈ Finset.range (n + 1), us s := fun n ↦ by
    induction n with
    | zero => simp [pCode, us]
    | succ n ih =>
      change ratCombSeq e (codeAdd (pCode n) (usCode (n + 1))) = _
      rw [ratCombSeq_codeAdd, ih, Finset.sum_range_succ (f := us) (n + 1)]
  have hus_sum : Summable us :=
    Summable.of_norm_bounded
      ((hasSum_two_neg_from_two 0).summable.congr fun _ ↦ congrArg ((2 : ℝ) ^ ·) (by omega))
      hus_norm
  have hTus_sum : Summable Tus :=
    Summable.of_norm_bounded
      ((hasSum_inv_four_pow_all.summable.comp_injective ha_inj).mul_left (9 / 8 : ℝ))
      fun s ↦ (hTus_bounds s).2
  let x : X := ∑' s : ℕ, us s
  let y : Y := ∑' s : ℕ, Tus s
  have hxp_mem : x ∈ banachCauchyRep he.dense pCode := by
    refine mem_banachCauchyRep_of_norm_sub_le fun m ↦ ?_
    rw [hpCode_eval m]
    have htail_eq : x - ∑ s ∈ Finset.range (m + 1), us s = ∑' k : ℕ, us (k + (m + 1)) := by
      have hdecomp := hus_sum.sum_add_tsum_nat_add (m + 1)
      dsimp only [x]; rw [← hdecomp]; abel
    rw [htail_eq]
    have hb_k : ∀ k : ℕ,
        ‖us (k + (m + 1))‖ ≤ (2 : ℝ) ^ (-((k + m + 3 : ℕ) : ℤ)) := fun k ↦
      (hus_norm (k + (m + 1))).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hnorm_sum : Summable fun k : ℕ ↦ ‖us (k + (m + 1))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb_k (hasSum_two_neg_from_two m).summable
    exact (norm_tsum_le_tsum_norm hnorm_sum).trans
      (((hnorm_sum.tsum_le_tsum hb_k (hasSum_two_neg_from_two m).summable).trans_eq
        (hasSum_two_neg_from_two m).tsum_eq).trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
  have hx_comp : (banachCauchyRep he.dense).IsComputablePoint x :=
    Representation.isComputablePoint_iff.mpr ⟨pCode, hpCode_comp, hxp_mem⟩
  have hxn_dom : ∀ n : ℕ, ratCombSeq e (pCode n) ∈ T.domain :=
    fun n ↦ ratSpanMemDomain hdom (ratCombSeq_mem_ratLinearSpan e (pCode n))
  have hTxn_eq : ∀ n : ℕ,
      T ⟨ratCombSeq e (pCode n), hxn_dom n⟩ = ∑ s ∈ Finset.range (n + 1), Tus s := by
    intro n; induction n with
    | zero =>
      have h0 : (⟨ratCombSeq e (pCode 0), hxn_dom 0⟩ : T.domain) = ⟨us 0, hus_dom 0⟩ :=
        Subtype.ext rfl
      rw [h0, Finset.sum_range_one]
    | succ n ih =>
      have hstep_sub : (⟨ratCombSeq e (pCode (n + 1)), hxn_dom (n + 1)⟩ : T.domain) =
          ⟨ratCombSeq e (pCode n), hxn_dom n⟩ + ⟨us (n + 1), hus_dom (n + 1)⟩ :=
        Subtype.ext (ratCombSeq_codeAdd e (pCode n) (usCode (n + 1)))
      rw [hstep_sub, T.map_add, ih, Finset.sum_range_succ (f := Tus) (n + 1)]
  obtain ⟨hx_dom, hTx_eq⟩ := (T.isClosed_iff_seq.mp hT_closed) _ hxn_dom x y
    (mem_banachCauchyRep_iff.mp hxp_mem).2
    ((hTus_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
      fun n ↦ (hTxn_eq n).symm)
  refine ⟨x, hx_dom, hx_comp, ?_⟩
  rw [hTx_eq]
  intro hy_comp
  have hTxn_seq_comp : IsComputableMap Representation.natRep (banachCauchyRep hf.dense)
      ((fun N : ℕ ↦ T ⟨ratCombSeq e (pCode N), hxn_dom N⟩) : ℕ →. Y) := by
    have hp_map : IsComputableMap Representation.natRep Representation.natRep
        ((pCode : ℕ → ℕ) : ℕ →. ℕ) :=
      isComputableMap_natRep_iff.mpr ⟨fun N _ ↦ pCode N,
        (hpCode_comp.comp Computable.fst).to₂, fun _ ↦ Representation.mem_natRep_iff.mpr rfl⟩
    have hcomp := (isComputableMap_ratCombSeq_of_seq hf.dense hTe).comp_total hp_map
    have heq_fn : (ratCombSeq (fun k ↦ T ⟨e k, hdom k⟩) ∘ pCode : ℕ → Y) =
        fun N : ℕ ↦ T ⟨ratCombSeq e (pCode N), hxn_dom N⟩ :=
      funext fun N ↦ (linearPMap_ratCombSeq hdom (pCode N) (hxn_dom N)).symm
    rwa [heq_fn] at hcomp
  have hrem_comp : IsComputableMap Representation.natRep cauchyRepReal
      ((fun N : ℕ ↦ ‖y - T ⟨ratCombSeq e (pCode N), hxn_dom N⟩‖) : ℕ →. ℝ) :=
    (isComputableMap_banachNorm hf).comp_total
      ((isComputableMap_banachSub hf.dense).comp_total
        ((IsComputableMap.const Representation.natRep hy_comp).prodMk_total hTxn_seq_comp))
  obtain ⟨ρ, hρ_comp, hρ_bnd⟩ := isComputableMap_nat_cauchyRepReal_iff.mp hrem_comp
  refine hA_not_comp
    (computablePred_of_tail_gap ha_comp ha_inj ha_range hρ_comp fun m N hcov hni ↦ ?_)
  have htail_ge : ∀ t : ℕ, m ≤ a (t + (N + 1)) := fun t ↦ by
    by_contra hlt; push Not at hlt; have hle := hcov (t + (N + 1)) hlt; omega
  have hrem_eq :
      y - T ⟨ratCombSeq e (pCode N), hxn_dom N⟩ = ∑' t : ℕ, Tus (t + (N + 1)) := by
    rw [hTxn_eq N]; have hdecomp := hTus_sum.sum_add_tsum_nat_add (N + 1)
    dsimp only [y]; rw [← hdecomp]; abel
  have h4tail_sum : Summable fun t : ℕ ↦ (4 : ℝ) ^ (-(a (t + (N + 1)) : ℤ)) :=
    hasSum_inv_four_pow_all.summable.comp_injective (ha_inj.comp (add_left_injective (N + 1)))
  have hTus_tail_sum : Summable fun t : ℕ ↦ ‖Tus (t + (N + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun t ↦ (hTus_bounds (t + (N + 1))).2) (h4tail_sum.mul_left (9 / 8 : ℝ))
  have hρ_err :
      |‖y - T ⟨ratCombSeq e (pCode N), hxn_dom N⟩‖ - (ρ N (2 * m + 5) : ℝ)| ≤
      (1 / 32 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) := by
    refine (hρ_bnd N (2 * m + 5)).trans_eq ?_
    have h4 : (4 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ (-(2 * m : ℕ) : ℤ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
      congr 1; push_cast; ring
    rw [h4, show (1 / 32 : ℝ) = (2 : ℝ) ^ (-5 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    congr 1; omega
  have hρ_abs := abs_le.mp hρ_err
  refine ⟨fun hmA ↦ ?_, fun hmA ↦ ?_⟩
  · have hstrict : ∀ t : ℕ, True → m < a (t + (N + 1)) := fun t _ ↦ by
      rcases (htail_ge t).eq_or_lt with heq | hlt
      · exfalso; apply hmA; rw [← ha_range]; exact ⟨t + (N + 1), heq.symm⟩
      · exact hlt
    have hle1 : ‖y - T ⟨ratCombSeq e (pCode N), hxn_dom N⟩‖ ≤
        (9 / 8 : ℝ) * ∑' t : ℕ, (4 : ℝ) ^ (-(a (t + (N + 1)) : ℤ)) := by
      rw [hrem_eq]
      exact (norm_tsum_le_tsum_norm hTus_tail_sum).trans
        ((hTus_tail_sum.tsum_le_tsum (fun t ↦ (hTus_bounds (t + (N + 1))).2)
          (h4tail_sum.mul_left (9 / 8 : ℝ))).trans_eq tsum_mul_left)
    have hle2 := tsum_ite_four_zpow_inj_le ha_inj (N := N) (m := m) (fun _ ↦ True) hstrict
    simp only [↓reduceIte] at hle2
    exact Rat.cast_lt (K := ℝ).mp (by
      push_cast; nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 4) (-(m : ℤ))])
  · rw [← ha_range] at hmA
    obtain ⟨sStar, hsStar⟩ := hmA
    have hs_gt : N < sStar := by
      by_contra hle; push Not at hle; exact hni ⟨sStar, hle, hsStar⟩
    let tStar : ℕ := sStar - (N + 1)
    have htStar_eq : tStar + (N + 1) = sStar := by omega
    have hsplit_sum : (∑' t : ℕ, Tus (t + (N + 1))) =
        Tus sStar + ∑' t : ℕ, if t = tStar then 0 else Tus (t + (N + 1)) := by
      simpa [Function.comp_apply, htStar_eq] using
        (hTus_sum.comp_injective (add_left_injective (N + 1))).tsum_eq_add_tsum_ite tStar
    have hrest_gt : ∀ t : ℕ, t ≠ tStar → m < a (t + (N + 1)) := fun t hne ↦ by
      rcases (htail_ge t).eq_or_lt with heq | hlt
      · exfalso; apply hne; have hidx := ha_inj (heq.symm.trans hsStar.symm); omega
      · exact hlt
    have hrest_norm_sum :
        Summable fun t : ℕ ↦ ‖if t = tStar then (0 : Y) else Tus (t + (N + 1))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun t ↦ by by_cases h : t = tStar <;> simp [h]) hTus_tail_sum
    have h4rest_sum :
        Summable fun t : ℕ ↦
          if t ≠ tStar then (4 : ℝ) ^ (-(a (t + (N + 1)) : ℤ)) else 0 :=
      Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> [exact zpow_nonneg (by norm_num) _; rfl])
        (fun _ ↦ by split_ifs <;> [rfl; exact zpow_nonneg (by norm_num) _]) h4tail_sum
    have hrest_le : ‖∑' t : ℕ, if t = tStar then (0 : Y) else Tus (t + (N + 1))‖ ≤
        (3 / 8 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) := by
      have h1 := norm_tsum_le_tsum_norm hrest_norm_sum
      have h2 := hrest_norm_sum.tsum_le_tsum
        (g := fun t ↦ (9 / 8 : ℝ) *
          if t ≠ tStar then (4 : ℝ) ^ (-(a (t + (N + 1)) : ℤ)) else 0)
        (fun t ↦ by
          by_cases ht : t = tStar
          · simp [ht]
          · rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
            exact (hTus_bounds (t + (N + 1))).2)
        (h4rest_sum.mul_left (9 / 8 : ℝ))
      have h3 := tsum_ite_four_zpow_inj_le ha_inj (N := N) (m := m) (· ≠ tStar) hrest_gt
      have h2' := h2.trans_eq tsum_mul_left
      nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 4) (-(m : ℤ))]
    have hmain_ge : (7 / 8 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) ≤ ‖Tus sStar‖ := by
      simpa [hsStar] using (hTus_bounds sStar).1
    have hnorm_ge : (1 / 2 : ℝ) * (4 : ℝ) ^ (-(m : ℤ)) ≤
        ‖y - T ⟨ratCombSeq e (pCode N), hxn_dom N⟩‖ := by
      rw [hrem_eq, hsplit_sum]
      have htri := norm_le_insert' (Tus sStar)
        (-(∑' t : ℕ, if t = tStar then (0 : Y) else Tus (t + (N + 1))))
      rw [sub_neg_eq_add, norm_neg] at htri
      linarith
    exact Rat.cast_lt (K := ℝ).mp (by
      push_cast; nlinarith [zpow_pos (by norm_num : (0 : ℝ) < 4) (-(m : ℤ))])

end UnboundedCase

end Computability
