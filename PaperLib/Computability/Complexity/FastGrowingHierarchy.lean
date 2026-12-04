module

public import PaperLib.Order.WellQuasiOrder.Normed
public import Mathlib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.SetTheory.Ordinal.Veblen

/-!
# Subrecursive Ordinal Hierarchies Below $\varepsilon_0$

This module formalizes Schmitz--Schnoebelen fundamental sequences, Cantor-normal-form ordinal norms,
and the pointwise ordering on ordinals below $\varepsilon_0$, and constructs the Hardy, Cichoń, and
relativized/standard fast-growing hierarchies ($\{f^\alpha\}$, $\{f_\alpha\}$,
$\{\mathsf{f}_{f,\alpha}\}$, $\{F_\alpha\}$) together with their fundamental algebraic and
order-theoretic laws.

## Main declarations

* `Computability.schmitzFundSeq`, `Computability.ordinalNorm`, `Computability.IsLeanOrdinal`,
  `Computability.PointwiseOrdLt`: Schmitz fundamental sequences $\lambda_x$, strict-CNF ordinal norm
  $N(\alpha)$, $k$-leanness, and the pointwise-at-$x$ ordering $\prec_x$ below $\varepsilon_0$.
* `Computability.hardyHierarchy`, `Computability.cichonHierarchy`, `Computability.relFastGrowing`,
  `Computability.fastGrowingHierarchy`: subrecursive ordinal hierarchies and their identities
  $f_\alpha(x) + x \le f^\alpha(x)$, $f^{\omega^\alpha \cdot r}(x) =
  \mathsf{f}_{f,\alpha}^{[r]}(x)$, $F_0(x) = x + 1$, $F_1(x) = 2x + 1$,
  $F_2(x) = 2^{x+1}(x + 1) - 1$, $F_\alpha(0) = 1$, $x < F_\alpha(x)$, and
  `StrictMono (fastGrowingHierarchy α)`.
-/

public section

namespace Computability

open Ordinal Order

section FundamentalSequences

private noncomputable def leadingNatCoeff (o : Ordinal.{0}) : ℕ :=
  Classical.choose (Ordinal.lt_omega0.mp (Ordinal.div_opow_log_lt o Ordinal.one_lt_omega0))

private lemma leadingNatCoeff_spec (o : Ordinal.{0}) :
    (leadingNatCoeff o : Ordinal.{0}) = o / ω ^ Ordinal.log ω o :=
  (Classical.choose_spec
    (Ordinal.lt_omega0.mp (Ordinal.div_opow_log_lt o Ordinal.one_lt_omega0))).symm

private lemma leadingNatCoeff_pos {o : Ordinal.{0}} (ho : o ≠ 0) : 0 < leadingNatCoeff o := by
  by_contra h
  have hc0 : leadingNatCoeff o = 0 := Nat.eq_zero_of_not_pos h
  have hpos := Ordinal.div_opow_log_pos ω ho
  rw [← leadingNatCoeff_spec o, hc0, Nat.cast_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma add_one_ne_zero (a : Ordinal.{0}) : a + 1 ≠ 0 :=
  (zero_le.trans_lt (Order.lt_succ a)).ne'

private lemma right_eq_zero_of_add {a b : Ordinal.{0}} (h : a + b = 0) : b = 0 :=
  (add_eq_zero.mp h).2

private lemma mul_mod_self_left (a b : Ordinal.{0}) : (a * b) % a = 0 :=
  Ordinal.mod_eq_zero_of_dvd (dvd_mul_right a b)

private lemma not_isSuccLimit_add_one (a : Ordinal.{0}) : ¬ Order.IsSuccLimit (a + 1) := by
  intro h
  have hpre : Order.IsSuccPrelimit (a + 1) := (Ordinal.isSuccLimit_iff.mp h).2
  have hp := Ordinal.pred_eq_of_isSuccPrelimit hpre
  rw [Ordinal.pred_add_one] at hp
  exact (Order.lt_succ a).ne hp

private lemma pred_add_one_of_not_isSuccLimit {o : Ordinal.{0}} (ho : o ≠ 0)
    (hlim : ¬ Order.IsSuccLimit o) : Ordinal.pred o + 1 = o := by
  rcases mem_range_succ_or_isSuccPrelimit o with ⟨a, rfl⟩ | hpre
  · change Ordinal.pred (a + 1) + 1 = a + 1
    rw [Ordinal.pred_add_one]
  · exact False.elim (hlim (Ordinal.isSuccLimit_iff.mpr ⟨ho, hpre⟩))

private lemma pred_lt_of_not_isSuccLimit {o : Ordinal.{0}} (ho : o ≠ 0)
    (hlim : ¬ Order.IsSuccLimit o) : Ordinal.pred o < o := by
  conv_rhs => rw [← pred_add_one_of_not_isSuccLimit ho hlim]
  exact Order.lt_succ (Ordinal.pred o)

private lemma isSuccLimit_of_forall_add_one_lt {x : Ordinal.{0}} (hx : x ≠ 0)
    (h : ∀ b < x, b + 1 < x) : Order.IsSuccLimit x := by
  by_contra hnlim
  have hp := pred_add_one_of_not_isSuccLimit hx hnlim
  have hlt := pred_lt_of_not_isSuccLimit hx hnlim
  exact (h _ hlt).ne hp

private lemma isSuccLimit_omega0_opow {a : Ordinal.{0}} (ha : a ≠ 0) :
    Order.IsSuccLimit (ω ^ a) := by
  refine isSuccLimit_of_forall_add_one_lt (Ordinal.opow_ne_zero a Ordinal.omega0_ne_zero)
    fun b hb ↦ ?_
  obtain ⟨c, hc, n, hn⟩ := (Ordinal.lt_omega0_opow ha).mp hb
  have hb1 : b + 1 ≤ ω ^ c * ((n + 1 : ℕ) : Ordinal.{0}) := by
    calc
      b + 1 = Order.succ b := (Order.succ_eq_add_one b).symm
      _ ≤ ω ^ c * (n : Ordinal.{0}) := Order.succ_le_of_lt hn
      _ ≤ ω ^ c * (n : Ordinal.{0}) + ω ^ c := le_self_add
      _ = ω ^ c * ((n + 1 : ℕ) : Ordinal.{0}) := by rw [Nat.cast_add, Nat.cast_one, mul_add_one]
  exact hb1.trans_lt (Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (n + 1)) hc)

private lemma log_lt_self_of_lt_epsilon_zero {o : Ordinal.{0}} (ho : o ≠ 0)
    (heps : o < Ordinal.epsilon 0) : Ordinal.log ω o < o := by
  by_contra h
  have hle : o ≤ Ordinal.log ω o := le_of_not_gt h
  have hop : ω ^ o ≤ o :=
    (Ordinal.opow_le_opow_right Ordinal.omega0_pos hle).trans (Ordinal.opow_log_le_self ω ho)
  exact (Ordinal.epsilon_zero_le_of_omega0_opow_le hop).not_gt heps

/-- Schmitz--Schnoebelen fundamental sequence $\lambda_x$ for ordinals below $\varepsilon_0$,
satisfying $(\gamma + \omega^{\beta+1})_x = \gamma + \omega^\beta \cdot (x + 1)$ and
$(\gamma + \omega^{\lambda'})_x = \gamma + \omega^{\lambda'_x}$ for limit $\lambda'$. -/
noncomputable def schmitzFundSeq (o : Ordinal.{0}) (x : ℕ) : Ordinal.{0} :=
  @dite _ (o = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun _ho ↦
    let e := Ordinal.log ω o
    let r := o % ω ^ e
    let c := leadingNatCoeff o
    @ite _ (r ≠ 0) (Classical.propDecidable _)
      (ω ^ e * (c : Ordinal.{0}) + schmitzFundSeq r x)
      (@ite _ (e = 0) (Classical.propDecidable _)
        ((c - 1 : ℕ) : Ordinal.{0})
        (@ite _ (Order.IsSuccLimit e) (Classical.propDecidable _)
          (@dite _ (e < o) (Classical.propDecidable _)
            (fun _ ↦ ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) + ω ^ schmitzFundSeq e x)
            (fun _ ↦ 0))
          (ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) +
            ω ^ Ordinal.pred e * ((x + 1 : ℕ) : Ordinal.{0}))))
termination_by o
decreasing_by
  · exact Ordinal.mod_opow_log_lt_self ω _ho
  · assumption

@[simp]
theorem schmitzFundSeq_zero (x : ℕ) : schmitzFundSeq 0 x = 0 := by
  rw [schmitzFundSeq, dite_eq_left rfl]

/-- Fundamental sequence of $\omega$ at $x$ equals $x + 1$. -/
@[simp]
theorem schmitzFundSeq_omega (x : ℕ) : schmitzFundSeq ω x = (x + 1 : ℕ) := by
  classical
  have hne : (ω : Ordinal.{0}) ≠ 0 := Ordinal.omega0_ne_zero
  have hlog : Ordinal.log ω (ω : Ordinal.{0}) = 1 := by
    simpa using Ordinal.log_opow Ordinal.one_lt_omega0 (1 : Ordinal.{0})
  have hdiv : leadingNatCoeff ω = 1 := by
    apply Nat.cast_injective (R := Ordinal.{0})
    rw [leadingNatCoeff_spec, hlog, opow_one, Ordinal.div_self hne, Nat.cast_one]
  have hnlim : ¬ Order.IsSuccLimit (1 : Ordinal.{0}) := by
    simpa using not_isSuccLimit_add_one 0
  have hp1 : Ordinal.pred (1 : Ordinal.{0}) = 0 := by
    simpa using Ordinal.pred_add_one 0
  rw [schmitzFundSeq, dite_eq_right hne]
  simp [hlog, hdiv, hnlim, hp1]

/-- Every limit ordinal $\lambda < \varepsilon_0$ has positive fundamental-sequence values strictly
below $\lambda$: $0 < \lambda_x < \lambda$. -/
theorem schmitzFundSeq_pos_and_lt {o : Ordinal.{0}} (ho_lim : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    0 < schmitzFundSeq o x ∧ schmitzFundSeq o x < o := by
  classical
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    have ho : o ≠ 0 := (Ordinal.isSuccLimit_iff.mp ho_lim).1
    let e := Ordinal.log ω o
    let r := o % ω ^ e
    let c := leadingNatCoeff o
    have hc_eq : (c : Ordinal.{0}) = o / ω ^ e := leadingNatCoeff_spec o
    have hc_pos : 0 < c := leadingNatCoeff_pos ho
    have hdiv_mod : ω ^ e * (c : Ordinal.{0}) + r = o := by
      rw [hc_eq]; exact Ordinal.div_add_mod o (ω ^ e)
    rw [schmitzFundSeq, dite_eq_right ho]
    dsimp only
    split_ifs with hr he0 helim helt
    · have hr_lt : r < o := Ordinal.mod_opow_log_lt_self ω ho
      have hr_lim : Order.IsSuccLimit r :=
        ((Ordinal.isSuccLimit_add_iff.mp (hdiv_mod.symm ▸ ho_lim)).resolve_right fun h ↦ hr h.1)
      have ⟨hpos_r, hlt_r⟩ := ih r hr_lt hr_lim (hr_lt.trans heps)
      refine ⟨lt_of_lt_of_le hpos_r le_add_self, ?_⟩
      conv_rhs => rw [← hdiv_mod]
      exact (add_lt_add_iff_left (ω ^ e * (c : Ordinal.{0}))).mpr hlt_r
    · have hr0 : r = 0 := not_not.mp hr
      have hc1 : ((c - 1 : ℕ) : Ordinal.{0}) + 1 = (c : Ordinal.{0}) := by
        exact_mod_cast Nat.sub_add_cancel hc_pos
      have ho_succ : o = ((c - 1 : ℕ) : Ordinal.{0}) + 1 := by
        rw [← hdiv_mod, show e = 0 from he0, hr0, add_zero, opow_zero, one_mul, hc1]
      exact False.elim (not_isSuccLimit_add_one _ (ho_succ ▸ ho_lim))
    · have hr0 : r = 0 := not_not.mp hr
      have hc1 : ((c - 1 : ℕ) : Ordinal.{0}) + 1 = (c : Ordinal.{0}) := by
        exact_mod_cast Nat.sub_add_cancel hc_pos
      have ho_decomp : o = ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) + ω ^ e := by
        rw [← hdiv_mod, hr0, add_zero, ← hc1, mul_add_one]
      have ⟨_, hlt_e⟩ := ih e helt helim (helt.trans heps)
      have hop_pos : 0 < ω ^ schmitzFundSeq e x :=
        Ordinal.opow_pos _ Ordinal.omega0_pos
      have hop_lt : ω ^ schmitzFundSeq e x < ω ^ e :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hlt_e
      refine ⟨lt_of_lt_of_le hop_pos le_add_self, ?_⟩
      conv_rhs => rw [ho_decomp]
      exact (add_lt_add_iff_left _).mpr hop_lt
    · exact False.elim (helt (log_lt_self_of_lt_epsilon_zero ho heps))
    · have hr0 : r = 0 := not_not.mp hr
      have hc1 : ((c - 1 : ℕ) : Ordinal.{0}) + 1 = (c : Ordinal.{0}) := by
        exact_mod_cast Nat.sub_add_cancel hc_pos
      have ho_decomp : o = ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) + ω ^ e := by
        rw [← hdiv_mod, hr0, add_zero, ← hc1, mul_add_one]
      have he_pred : Ordinal.pred e + 1 = e := pred_add_one_of_not_isSuccLimit he0 helim
      have hpos_term : 0 < ω ^ Ordinal.pred e * ((x + 1 : ℕ) : Ordinal.{0}) :=
        pos_iff_ne_zero.mpr (mul_ne_zero (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero x)))
      have hlt_pe : Ordinal.pred e < Ordinal.pred e + 1 := Order.lt_succ (Ordinal.pred e)
      have hlt_term : ω ^ Ordinal.pred e * ((x + 1 : ℕ) : Ordinal.{0}) < ω ^ e := by
        conv_rhs => rw [← he_pred]
        exact Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (x + 1)) hlt_pe
      refine ⟨lt_of_lt_of_le hpos_term le_add_self, ?_⟩
      conv_rhs => rw [ho_decomp]
      exact (add_lt_add_iff_left _).mpr hlt_term

/-- Strict descent $\lambda_x < \lambda$ of Schmitz fundamental sequences for limit ordinals below
$\varepsilon_0$. -/
theorem schmitzFundSeq_lt {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) : schmitzFundSeq o x < o :=
  (schmitzFundSeq_pos_and_lt ho heps x).2

theorem schmitzFundSeq_pos {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) : 0 < schmitzFundSeq o x :=
  (schmitzFundSeq_pos_and_lt ho heps x).1

/-- Additive compatibility of Schmitz fundamental sequences: if $0 < l \le \omega^d$ and
$\gamma \bmod \omega^d = 0$ with $\gamma, l < \varepsilon_0$, then
$(\gamma + l)_x = \gamma + l_x$. -/
theorem schmitzFundSeq_add {γ l d : Ordinal.{0}} (hl0 : l ≠ 0) (hl_le : l ≤ ω ^ d)
    (hγ_mod : γ % ω ^ d = 0) (hγ_eps : γ < Ordinal.epsilon 0) (hl_eps : l < Ordinal.epsilon 0)
    (x : ℕ) : schmitzFundSeq (γ + l) x = γ + schmitzFundSeq l x := by
  classical
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    obtain rfl | hγ0 := eq_or_ne γ 0
    · simp
    let e := Ordinal.log ω γ
    let rγ := γ % ω ^ e
    let c := leadingNatCoeff γ
    have hc_eq : (c : Ordinal.{0}) = γ / ω ^ e := leadingNatCoeff_spec γ
    have hc_pos : 0 < c := leadingNatCoeff_pos hγ0
    have hγ_decomp : ω ^ e * (c : Ordinal.{0}) + rγ = γ := by
      rw [hc_eq]; exact Ordinal.div_add_mod γ (ω ^ e)
    have hd_le_e : d ≤ e := by
      by_contra hgt
      have hlt : e < d := lt_of_not_ge hgt
      have hγ_lt : γ < ω ^ d :=
        (Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 γ).trans_le
          (Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hlt))
      rw [Ordinal.mod_eq_of_lt hγ_lt] at hγ_mod
      exact hγ0 hγ_mod
    have hrγ_lt_opow : rγ < ω ^ e :=
      Ordinal.mod_lt γ (Ordinal.opow_ne_zero e Ordinal.omega0_ne_zero)
    have hrγ_mod : rγ % ω ^ d = 0 := by
      obtain ⟨u, hu⟩ := exists_add_of_le hd_le_e
      have hmul : ω ^ e * (c : Ordinal.{0}) = ω ^ d * (ω ^ u * (c : Ordinal.{0})) := by
        rw [hu, Ordinal.opow_add, mul_assoc]
      have hmod := hγ_mod
      rw [← hγ_decomp, hmul, Ordinal.mul_add_mod_self] at hmod
      exact hmod
    have hc_ne : ((c : Ordinal.{0})) ≠ 0 := by exact_mod_cast hc_pos.ne'
    rcases hl_le.lt_or_eq with hl_lt_d | rfl
    · have hl_lt_e : l < ω ^ e :=
        hl_lt_d.trans_le (Ordinal.opow_le_opow_right Ordinal.omega0_pos hd_le_e)
      have hrl_lt_e : rγ + l < ω ^ e :=
        Ordinal.isPrincipal_add_omega0_opow e hrγ_lt_opow hl_lt_e
      have hrl_ne : rγ + l ≠ 0 := fun h ↦ hl0 (right_eq_zero_of_add h)
      have hsum_ne : γ + l ≠ 0 := fun h ↦ hl0 (right_eq_zero_of_add h)
      have hsum_eq : γ + l = ω ^ e * (c : Ordinal.{0}) + (rγ + l) := by
        rw [← hγ_decomp, add_assoc]
      have hlog_sum : Ordinal.log ω (γ + l) = e := by
        rw [hsum_eq, Ordinal.log_opow_mul_add Ordinal.one_lt_omega0 hc_ne hrl_lt_e,
          Ordinal.log_eq_zero (Ordinal.natCast_lt_omega0 c), add_zero]
      have hcoeff_sum : leadingNatCoeff (γ + l) = c := by
        apply Nat.cast_injective (R := Ordinal.{0})
        rw [leadingNatCoeff_spec, hlog_sum, hsum_eq,
          Ordinal.mul_add_div _ (Ordinal.opow_ne_zero e Ordinal.omega0_ne_zero),
          Ordinal.div_eq_zero_of_lt hrl_lt_e, add_zero]
      have hrem_sum : (γ + l) % ω ^ Ordinal.log ω (γ + l) = rγ + l := by
        rw [hlog_sum, hsum_eq, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hrl_lt_e]
      have hrγ_lt_γ : rγ < γ := Ordinal.mod_opow_log_lt_self ω hγ0
      have hih := ih rγ hrγ_lt_γ hrγ_mod (hrγ_lt_γ.trans hγ_eps)
      conv_lhs => rw [schmitzFundSeq, dite_eq_right hsum_ne]
      dsimp only
      rw [hrem_sum, hlog_sum, hcoeff_sum, hih, ← add_assoc, hγ_decomp]
      split_ifs
      rfl
    · rcases hd_le_e.eq_or_lt with hde | hd_lt_e
      · have hrγ0 : rγ = 0 := by
          dsimp only [rγ]
          rwa [← hde]
        have hc1_ne : ((c + 1 : ℕ) : Ordinal.{0}) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero c)
        have hγ_only : γ = ω ^ d * (c : Ordinal.{0}) := by
          rw [← hγ_decomp, ← hde, hrγ0, add_zero]
        have hsum_eq : γ + ω ^ d = ω ^ d * ((c + 1 : ℕ) : Ordinal.{0}) := by
          rw [hγ_only, Nat.cast_add, Nat.cast_one, mul_add_one]
        have hsum_ne : γ + ω ^ d ≠ 0 := fun h ↦ hl0 (right_eq_zero_of_add h)
        have hlog_sum : Ordinal.log ω (γ + ω ^ d) = d := by
          rw [hsum_eq, Ordinal.log_opow_mul Ordinal.one_lt_omega0 d hc1_ne,
            Ordinal.log_eq_zero (Ordinal.natCast_lt_omega0 (c + 1)), add_zero]
        have hcoeff_sum : leadingNatCoeff (γ + ω ^ d) = c + 1 := by
          apply Nat.cast_injective (R := Ordinal.{0})
          rw [leadingNatCoeff_spec, hlog_sum, hsum_eq,
            Ordinal.mul_div_cancel _ (Ordinal.opow_ne_zero d Ordinal.omega0_ne_zero)]
        have hrem_sum : (γ + ω ^ d) % ω ^ Ordinal.log ω (γ + ω ^ d) = 0 := by
          rw [hlog_sum, hsum_eq, mul_mod_self_left]
        have hlog_l : Ordinal.log ω (ω ^ d) = d := Ordinal.log_opow Ordinal.one_lt_omega0 d
        have hcoeff_l : leadingNatCoeff (ω ^ d) = 1 := by
          apply Nat.cast_injective (R := Ordinal.{0})
          rw [leadingNatCoeff_spec, hlog_l,
            Ordinal.div_self (Ordinal.opow_ne_zero d Ordinal.omega0_ne_zero), Nat.cast_one]
        have hrem_l : (ω ^ d) % ω ^ Ordinal.log ω (ω ^ d) = 0 := by
          rw [hlog_l, Ordinal.mod_self]
        have hd_lt_opow : d < ω ^ d := by
          have h := log_lt_self_of_lt_epsilon_zero hl0 hl_eps
          rwa [hlog_l] at h
        have hd_lt_sum : d < γ + ω ^ d := hd_lt_opow.trans_le le_add_self
        conv_lhs => rw [schmitzFundSeq, dite_eq_right hsum_ne]
        conv_rhs => rw [schmitzFundSeq, dite_eq_right hl0]
        dsimp only
        rw [hrem_sum, hrem_l, hlog_sum, hlog_l, hcoeff_sum, hcoeff_l]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self,
          Nat.cast_zero, mul_zero, zero_add, hd_lt_opow, hd_lt_sum, ↓reduceDIte]
        split_ifs with hd0
        · subst hd0; simp [hγ_only]
        · rw [hγ_only]
        · rw [hγ_only]
      · have hl_lt_e : ω ^ d < ω ^ e :=
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hd_lt_e
        have hrl_lt_e : rγ + ω ^ d < ω ^ e :=
          Ordinal.isPrincipal_add_omega0_opow e hrγ_lt_opow hl_lt_e
        have hrl_ne : rγ + ω ^ d ≠ 0 := fun h ↦ hl0 (right_eq_zero_of_add h)
        have hsum_ne : γ + ω ^ d ≠ 0 := fun h ↦ hl0 (right_eq_zero_of_add h)
        have hsum_eq : γ + ω ^ d = ω ^ e * (c : Ordinal.{0}) + (rγ + ω ^ d) := by
          rw [← hγ_decomp, add_assoc]
        have hlog_sum : Ordinal.log ω (γ + ω ^ d) = e := by
          rw [hsum_eq, Ordinal.log_opow_mul_add Ordinal.one_lt_omega0 hc_ne hrl_lt_e,
            Ordinal.log_eq_zero (Ordinal.natCast_lt_omega0 c), add_zero]
        have hcoeff_sum : leadingNatCoeff (γ + ω ^ d) = c := by
          apply Nat.cast_injective (R := Ordinal.{0})
          rw [leadingNatCoeff_spec, hlog_sum, hsum_eq,
            Ordinal.mul_add_div _ (Ordinal.opow_ne_zero e Ordinal.omega0_ne_zero),
            Ordinal.div_eq_zero_of_lt hrl_lt_e, add_zero]
        have hrem_sum : (γ + ω ^ d) % ω ^ Ordinal.log ω (γ + ω ^ d) = rγ + ω ^ d := by
          rw [hlog_sum, hsum_eq, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hrl_lt_e]
        have hrγ_lt_γ : rγ < γ := Ordinal.mod_opow_log_lt_self ω hγ0
        have hih := ih rγ hrγ_lt_γ hrγ_mod (hrγ_lt_γ.trans hγ_eps)
        conv_lhs => rw [schmitzFundSeq, dite_eq_right hsum_ne]
        dsimp only
        rw [hrem_sum, hlog_sum, hcoeff_sum, hih, ← add_assoc, hγ_decomp]
        split_ifs
        rfl

/-- Strict Cantor-normal-form norm $N(\alpha) \in \mathbb{N}$ of an ordinal below $\varepsilon_0$,
taking the maximum of all finite coefficients and recursively computed exponent norms. -/
noncomputable def ordinalNorm (o : Ordinal.{0}) : ℕ :=
  if _ho : o = 0 then 0
  else
    let e := Ordinal.log ω o
    let r := o % ω ^ e
    let c := leadingNatCoeff o
    let ne := if _ : e < o then ordinalNorm e else 0
    max (max c ne) (ordinalNorm r)
termination_by o
decreasing_by
  · assumption
  · exact Ordinal.mod_opow_log_lt_self ω _ho

@[simp]
theorem ordinalNorm_zero : ordinalNorm 0 = 0 := by
  rw [ordinalNorm, dite_eq_left rfl]

/-- Every finite ordinal $n \in \mathbb{N}$ has `ordinalNorm n = n`. -/
@[simp]
theorem ordinalNorm_natCast (n : ℕ) : ordinalNorm (n : Ordinal.{0}) = n := by
  cases n with
  | zero => simp
  | succ m =>
    let o : Ordinal.{0} := ((m + 1 : ℕ) : Ordinal.{0})
    have hne : o ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hlog : Ordinal.log ω o = 0 := Ordinal.log_eq_zero (Ordinal.natCast_lt_omega0 (m + 1))
    have hc : leadingNatCoeff o = m + 1 := by
      apply Nat.cast_injective (R := Ordinal.{0})
      rw [leadingNatCoeff_spec, hlog, opow_zero, Ordinal.div_one]
    have hpos : (0 : Ordinal.{0}) < o := pos_iff_ne_zero.mpr hne
    change ordinalNorm o = m + 1
    rw [ordinalNorm, dite_eq_right hne]
    simp only [hlog, opow_zero, Ordinal.mod_one, ordinalNorm_zero, hc, hpos, ↓reduceDIte]
    omega

/-- The first infinite ordinal $\omega$ has `ordinalNorm ω = 1`. -/
@[simp]
theorem ordinalNorm_omega : ordinalNorm ω = 1 := by
  have hne : (ω : Ordinal.{0}) ≠ 0 := Ordinal.omega0_ne_zero
  have hlog : Ordinal.log ω (ω : Ordinal.{0}) = 1 := by
    simpa using Ordinal.log_opow Ordinal.one_lt_omega0 (1 : Ordinal.{0})
  have hc : leadingNatCoeff ω = 1 := by
    apply Nat.cast_injective (R := Ordinal.{0})
    rw [leadingNatCoeff_spec, hlog, opow_one, Ordinal.div_self hne, Nat.cast_one]
  have h1lt : (1 : Ordinal.{0}) < ω := by exact_mod_cast Ordinal.natCast_lt_omega0 1
  have hn1 : ordinalNorm (1 : Ordinal.{0}) = 1 := by simpa using ordinalNorm_natCast 1
  rw [ordinalNorm, dite_eq_right hne]
  simp only [hlog, opow_one, Ordinal.mod_self, ordinalNorm_zero, hc, h1lt, ↓reduceDIte, hn1,
    max_self]
  omega

/-- An ordinal $\alpha$ is $k$-lean if `ordinalNorm α ≤ k`. -/
def IsLeanOrdinal (k : ℕ) (o : Ordinal.{0}) : Prop :=
  ordinalNorm o ≤ k

@[simp]
theorem isLeanOrdinal_iff {k : ℕ} {o : Ordinal.{0}} :
    IsLeanOrdinal k o ↔ ordinalNorm o ≤ k := Iff.rfl

/-- Pointwise-at-$x$ ordering $\prec_x$ on ordinals, generated transitively by
$\alpha \prec_x \alpha + 1$ and $\lambda_x \prec_x \lambda$ (for limit ordinals $\lambda$). -/
inductive PointwiseOrdLt (x : ℕ) : Ordinal.{0} → Ordinal.{0} → Prop
  | succ (o : Ordinal.{0}) : PointwiseOrdLt x o (o + 1)
  | limit {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) :
      PointwiseOrdLt x (schmitzFundSeq o x) o
  | trans {a b c : Ordinal.{0}} :
      PointwiseOrdLt x a b → PointwiseOrdLt x b c → PointwiseOrdLt x a c

/-- Below $\varepsilon_0$, the pointwise ordering $\alpha \prec_x \beta$ implies
$\alpha < \beta$. -/
theorem PointwiseOrdLt.lt {x : ℕ} {a b : Ordinal.{0}} (h : PointwiseOrdLt x a b)
    (hb : b < Ordinal.epsilon 0) : a < b := by
  induction h with
  | succ o => exact Order.lt_succ o
  | limit ho => exact schmitzFundSeq_lt ho hb x
  | trans _ _ ih₁ ih₂ =>
    have hbc := ih₂ hb
    exact (ih₁ (hbc.trans hb)).trans hbc

private lemma zero_pointwiseOrdLt {x : ℕ} {o : Ordinal.{0}} (ho : o ≠ 0)
    (heps : o < Ordinal.epsilon 0) : PointwiseOrdLt x 0 o := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    by_cases hlim : Order.IsSuccLimit o
    · have hlt := schmitzFundSeq_lt hlim heps x
      have hpos := schmitzFundSeq_pos hlim heps x
      exact (ih _ hlt hpos.ne' (hlt.trans heps)).trans (PointwiseOrdLt.limit hlim)
    · have hp := pred_add_one_of_not_isSuccLimit ho hlim
      have hplt := pred_lt_of_not_isSuccLimit ho hlim
      rcases eq_or_ne (Ordinal.pred o) 0 with hp0 | hpne
      · rw [← hp, hp0, zero_add]
        simpa using PointwiseOrdLt.succ 0
      · rw [← hp]
        exact (ih _ hplt hpne (hplt.trans heps)).trans (PointwiseOrdLt.succ _)

private lemma PointwiseOrdLt.add_left {x : ℕ} {γ d a b : Ordinal.{0}} (hb_le : b ≤ ω ^ d)
    (hγ_mod : γ % ω ^ d = 0) (hγ_eps : γ < Ordinal.epsilon 0) (hb_eps : b < Ordinal.epsilon 0)
    (h : PointwiseOrdLt x a b) : PointwiseOrdLt x (γ + a) (γ + b) := by
  induction h with
  | succ o =>
    rw [← add_assoc]
    exact PointwiseOrdLt.succ (γ + o)
  | @limit o ho =>
    have ho0 : o ≠ 0 := (Ordinal.isSuccLimit_iff.mp ho).1
    have hsum_lim : Order.IsSuccLimit (γ + o) := Ordinal.isSuccLimit_add_iff.mpr (Or.inl ho)
    rw [← schmitzFundSeq_add ho0 hb_le hγ_mod hγ_eps hb_eps x]
    exact PointwiseOrdLt.limit hsum_lim
  | @trans a m c _ h₂ ih₁ ih₂ =>
    have hmc : m < c := h₂.lt hb_eps
    exact (ih₁ (hmc.le.trans hb_le) (hmc.trans hb_eps)).trans (ih₂ hb_le hb_eps)

private lemma schmitzFundSeq_omega0_opow_succ (a : Ordinal.{0}) (x : ℕ) :
    schmitzFundSeq (ω ^ (a + 1)) x = ω ^ a * ((x + 1 : ℕ) : Ordinal.{0}) := by
  classical
  have hne : (ω ^ (a + 1) : Ordinal.{0}) ≠ 0 := Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero
  have hlog : Ordinal.log ω (ω ^ (a + 1)) = a + 1 := Ordinal.log_opow Ordinal.one_lt_omega0 (a + 1)
  have hc : leadingNatCoeff (ω ^ (a + 1)) = 1 := by
    apply Nat.cast_injective (R := Ordinal.{0})
    rw [leadingNatCoeff_spec, hlog, Ordinal.div_self hne, Nat.cast_one]
  have hnlim : ¬ Order.IsSuccLimit (a + 1) := not_isSuccLimit_add_one a
  have ha1_ne : a + 1 ≠ 0 := add_one_ne_zero a
  rw [schmitzFundSeq, dite_eq_right hne]
  dsimp only
  rw [hlog, Ordinal.mod_self, hc]
  simp [ha1_ne, hnlim]

private lemma schmitzFundSeq_omega0_opow_limit {a : Ordinal.{0}} (ha : Order.IsSuccLimit a)
    (heps : a < Ordinal.epsilon 0) (x : ℕ) :
    schmitzFundSeq (ω ^ a) x = ω ^ schmitzFundSeq a x := by
  classical
  have hne : (ω ^ a : Ordinal.{0}) ≠ 0 := Ordinal.opow_ne_zero a Ordinal.omega0_ne_zero
  have hlog : Ordinal.log ω (ω ^ a) = a := Ordinal.log_opow Ordinal.one_lt_omega0 a
  have hc : leadingNatCoeff (ω ^ a) = 1 := by
    apply Nat.cast_injective (R := Ordinal.{0})
    rw [leadingNatCoeff_spec, hlog, Ordinal.div_self hne, Nat.cast_one]
  have ha0 : a ≠ 0 := (Ordinal.isSuccLimit_iff.mp ha).1
  have halt : a < ω ^ a := by
    have hop_eps : ω ^ a < Ordinal.epsilon 0 := by
      simpa only [Ordinal.omega0_opow_epsilon] using
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono heps
    have hlt := log_lt_self_of_lt_epsilon_zero hne hop_eps
    rwa [hlog] at hlt
  rw [schmitzFundSeq, dite_eq_right hne]
  simp [hlog, hc, ha0, ha, halt]

private lemma PointwiseOrdLt.omega0_opow {x : ℕ} {a b : Ordinal.{0}} (h : PointwiseOrdLt x a b)
    (hb : b < Ordinal.epsilon 0) : PointwiseOrdLt x (ω ^ a) (ω ^ b) := by
  induction h with
  | succ o =>
    have ho_eps : o < Ordinal.epsilon 0 := (Order.lt_succ o).trans hb
    have hop_eps : ω ^ o < Ordinal.epsilon 0 := by
      simpa only [Ordinal.omega0_opow_epsilon] using
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono ho_eps
    have hop_ne : (ω ^ o : Ordinal.{0}) ≠ 0 := Ordinal.opow_ne_zero o Ordinal.omega0_ne_zero
    have hlim_succ : Order.IsSuccLimit (ω ^ (o + 1)) := isSuccLimit_omega0_opow (add_one_ne_zero o)
    cases x with
    | zero =>
      have hfs := schmitzFundSeq_omega0_opow_succ o 0
      simp only [Nat.zero_add, Nat.cast_one, mul_one] at hfs
      exact hfs ▸ PointwiseOrdLt.limit hlim_succ
    | succ m =>
      have hmul_chain : ∀ k : ℕ,
          PointwiseOrdLt (m + 1) (ω ^ o) (ω ^ o * ((k + 2 : ℕ) : Ordinal.{0})) := by
        intro k
        induction k with
        | zero =>
          have h0 : PointwiseOrdLt (m + 1) 0 (ω ^ o) := zero_pointwiseOrdLt hop_ne hop_eps
          have hadd := PointwiseOrdLt.add_left (γ := ω ^ o) (d := o) le_rfl (by simp)
            hop_eps hop_eps h0
          have htwo : ω ^ o + ω ^ o = ω ^ o * ((2 : ℕ) : Ordinal.{0}) := by
            have hcast : ((2 : ℕ) : Ordinal.{0}) = 1 + 1 := by exact_mod_cast rfl
            rw [hcast, mul_add_one, mul_one]
          simpa [htwo] using hadd
        | succ k ihk =>
          let γk : Ordinal.{0} := ω ^ o * ((k + 2 : ℕ) : Ordinal.{0})
          have hγk_eps : γk < Ordinal.epsilon 0 := by
            have := Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (k + 2)) ho_eps
            simpa only [Ordinal.omega0_opow_epsilon] using this
          have h0 : PointwiseOrdLt (m + 1) 0 (ω ^ o) := zero_pointwiseOrdLt hop_ne hop_eps
          have hstep := PointwiseOrdLt.add_left (γ := γk) (d := o) le_rfl
            (mul_mod_self_left _ _) hγk_eps hop_eps h0
          have hγk_next : γk + ω ^ o = ω ^ o * ((k + 3 : ℕ) : Ordinal.{0}) := by
            dsimp only [γk]
            have hcast : ((k + 3 : ℕ) : Ordinal.{0}) = ((k + 2 : ℕ) : Ordinal.{0}) + 1 := by
              exact_mod_cast rfl
            rw [hcast, mul_add_one]
          rw [add_zero, hγk_next] at hstep
          exact ihk.trans hstep
      have hfs := schmitzFundSeq_omega0_opow_succ o (m + 1)
      exact (hmul_chain m).trans (hfs ▸ PointwiseOrdLt.limit hlim_succ)
  | @limit o ho =>
    have ho0 : o ≠ 0 := (Ordinal.isSuccLimit_iff.mp ho).1
    have hfs := schmitzFundSeq_omega0_opow_limit ho hb x
    exact hfs ▸ PointwiseOrdLt.limit (isSuccLimit_omega0_opow ho0)
  | @trans a m c _ h₂ ih₁ ih₂ =>
    have hmc : m < c := h₂.lt hb
    exact (ih₁ (hmc.trans hb)).trans (ih₂ hb)

private lemma schmitzFundSeq_pointwiseOrdLt_succ {o : Ordinal.{0}} (ho_lim : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    PointwiseOrdLt (x + 1) (schmitzFundSeq o x) (schmitzFundSeq o (x + 1)) := by
  classical
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    have ho : o ≠ 0 := (Ordinal.isSuccLimit_iff.mp ho_lim).1
    let e := Ordinal.log ω o
    let r := o % ω ^ e
    let c := leadingNatCoeff o
    have hc_eq : (c : Ordinal.{0}) = o / ω ^ e := leadingNatCoeff_spec o
    have hc_pos : 0 < c := leadingNatCoeff_pos ho
    have hdiv_mod : ω ^ e * (c : Ordinal.{0}) + r = o := by
      rw [hc_eq]; exact Ordinal.div_add_mod o (ω ^ e)
    have he_lt_o : e < o := log_lt_self_of_lt_epsilon_zero ho heps
    have he_eps : e < Ordinal.epsilon 0 := he_lt_o.trans heps
    conv_lhs => rw [schmitzFundSeq, dite_eq_right ho]
    conv_rhs => rw [schmitzFundSeq, dite_eq_right ho]
    dsimp only
    split_ifs with hr he0 helim
    · have hr_lt_o : r < o := Ordinal.mod_opow_log_lt_self ω ho
      have hr_lim : Order.IsSuccLimit r :=
        (Ordinal.isSuccLimit_add_iff.mp (hdiv_mod.symm ▸ ho_lim)).resolve_right fun h ↦ hr h.1
      have hr_eps : r < Ordinal.epsilon 0 := hr_lt_o.trans heps
      have hih := ih r hr_lt_o hr_lim hr_eps
      have hr_lt_opow : r < ω ^ e :=
        Ordinal.mod_lt o (Ordinal.opow_ne_zero e Ordinal.omega0_ne_zero)
      have hr_fs_lt : schmitzFundSeq r (x + 1) < r := schmitzFundSeq_lt hr_lim hr_eps (x + 1)
      have hγ_eps : ω ^ e * (c : Ordinal.{0}) < Ordinal.epsilon 0 :=
        le_self_add.trans_lt (hdiv_mod.symm ▸ heps)
      exact PointwiseOrdLt.add_left (d := e) (hr_fs_lt.le.trans hr_lt_opow.le)
        (mul_mod_self_left _ _) hγ_eps (hr_fs_lt.trans hr_eps) hih
    · have hr0 : r = 0 := not_not.mp hr
      have hc1 : ((c - 1 : ℕ) : Ordinal.{0}) + 1 = (c : Ordinal.{0}) := by
        exact_mod_cast Nat.sub_add_cancel hc_pos
      have ho_succ : o = ((c - 1 : ℕ) : Ordinal.{0}) + 1 := by
        rw [← hdiv_mod, show e = 0 from he0, hr0, add_zero, opow_zero, one_mul, hc1]
      exact False.elim (not_isSuccLimit_add_one _ (ho_succ ▸ ho_lim))
    · have hih := ih e he_lt_o helim he_eps
      have hop := hih.omega0_opow ((schmitzFundSeq_lt helim he_eps (x + 1)).trans he_eps)
      have hop_lt : ω ^ schmitzFundSeq e (x + 1) < ω ^ e :=
        (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
          (schmitzFundSeq_lt helim he_eps (x + 1))
      have hγ_eps : ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) < Ordinal.epsilon 0 := by
        have := Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (c - 1)) he_eps
        simpa only [Ordinal.omega0_opow_epsilon] using this
      have hop_e_eps : ω ^ e < Ordinal.epsilon 0 := by
        simpa only [Ordinal.omega0_opow_epsilon] using
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono he_eps
      exact PointwiseOrdLt.add_left (d := e) hop_lt.le (mul_mod_self_left _ _)
        hγ_eps (hop_lt.trans hop_e_eps) hop
    · let pe := Ordinal.pred e
      have he_pred : pe + 1 = e := pred_add_one_of_not_isSuccLimit he0 helim
      have hpe_lt : pe < pe + 1 := Order.lt_succ pe
      have hpe_eps : pe < Ordinal.epsilon 0 := hpe_lt.trans (he_pred.symm ▸ he_eps)
      have hop_pe_eps : ω ^ pe < Ordinal.epsilon 0 := by
        simpa only [Ordinal.omega0_opow_epsilon] using
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hpe_eps
      have hop_pe_ne : (ω ^ pe : Ordinal.{0}) ≠ 0 :=
        Ordinal.opow_ne_zero pe Ordinal.omega0_ne_zero
      have h0 : PointwiseOrdLt (x + 1) 0 (ω ^ pe) := zero_pointwiseOrdLt hop_pe_ne hop_pe_eps
      let base : Ordinal.{0} :=
        ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) + ω ^ pe * ((x + 1 : ℕ) : Ordinal.{0})
      have hbase_mod : base % ω ^ pe = 0 := by
        have hmul_e : ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) =
            ω ^ pe * (ω * ((c - 1 : ℕ) : Ordinal.{0})) := by
          rw [← he_pred, Ordinal.opow_add, opow_one, mul_assoc]
        dsimp only [base]
        rw [hmul_e, ← mul_add, mul_mod_self_left]
      have hbase_eps : base < Ordinal.epsilon 0 := by
        have h1 : ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) < Ordinal.epsilon 0 := by
          have := Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (c - 1)) he_eps
          simpa only [Ordinal.omega0_opow_epsilon] using this
        have h2 : ω ^ pe * ((x + 1 : ℕ) : Ordinal.{0}) < Ordinal.epsilon 0 := by
          have := Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (x + 1)) hpe_eps
          simpa only [Ordinal.omega0_opow_epsilon] using this
        have hprinc := Ordinal.isPrincipal_add_omega0_opow (Ordinal.epsilon 0)
        rw [Ordinal.omega0_opow_epsilon] at hprinc
        exact hprinc h1 h2
      have hstep := PointwiseOrdLt.add_left (γ := base) (d := pe) le_rfl hbase_mod
        hbase_eps hop_pe_eps h0
      have hbase_eq : base + ω ^ pe =
          ω ^ e * ((c - 1 : ℕ) : Ordinal.{0}) + ω ^ pe * ((x + 1 + 1 : ℕ) : Ordinal.{0}) := by
        dsimp only [base]
        rw [add_assoc, Nat.cast_add (x + 1) 1, Nat.cast_one, mul_add_one]
      rw [add_zero, hbase_eq] at hstep
      exact hstep

/-- Stepwise monotonicity $\prec_x \subseteq \prec_{x+1}$ of the pointwise ordering below
$\varepsilon_0$. -/
theorem PointwiseOrdLt.mono_step {x : ℕ} {a b : Ordinal.{0}} (h : PointwiseOrdLt x a b)
    (hb : b < Ordinal.epsilon 0) : PointwiseOrdLt (x + 1) a b := by
  induction h with
  | succ o => exact PointwiseOrdLt.succ o
  | limit ho =>
    exact (schmitzFundSeq_pointwiseOrdLt_succ ho hb x).trans (PointwiseOrdLt.limit ho)
  | trans _ h₂ ih₁ ih₂ =>
    have hbc := h₂.lt hb
    exact (ih₁ (hbc.trans hb)).trans (ih₂ hb)

end FundamentalSequences

section OrdinalHierarchies

private noncomputable def schmitzStep (o : Ordinal.{0}) (x : ℕ) : Ordinal.{0} :=
  @ite _ (schmitzFundSeq o x < o) (Classical.propDecidable _) (schmitzFundSeq o x) 0

private lemma schmitzStep_lt {o : Ordinal.{0}} (ho : o ≠ 0) (x : ℕ) : schmitzStep o x < o := by
  classical
  dsimp only [schmitzStep]
  split_ifs with h
  · exact h
  · exact pos_iff_ne_zero.mpr ho

private lemma schmitzStep_eq_of_lt {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) : schmitzStep o x = schmitzFundSeq o x := by
  classical
  dsimp only [schmitzStep]
  split_ifs with h
  · rfl
  · exact False.elim (h (schmitzFundSeq_lt ho heps x))

/-- Hardy hierarchy $\{f^\alpha\}_{\alpha < \varepsilon_0}$ over an arithmetic function
`f : ℕ → ℕ`, satisfying $f^0(x) = x$, $f^{\alpha+1}(x) = f^\alpha(f(x))$, and
$f^\lambda(x) = f^{\lambda_x}(x)$. -/
noncomputable def hardyHierarchy (f : ℕ → ℕ) (o : Ordinal.{0}) (x : ℕ) : ℕ :=
  @dite _ (o = 0) (Classical.propDecidable _) (fun _ ↦ x) fun _ho ↦
    @dite _ (Order.IsSuccLimit o) (Classical.propDecidable _)
      (fun _ ↦ hardyHierarchy f (schmitzStep o x) x)
      (fun _hlim ↦ hardyHierarchy f (Ordinal.pred o) (f x))
termination_by o
decreasing_by
  · exact schmitzStep_lt _ho x
  · exact pred_lt_of_not_isSuccLimit _ho _hlim

@[simp]
theorem hardyHierarchy_zero (f : ℕ → ℕ) (x : ℕ) : hardyHierarchy f 0 x = x := by
  rw [hardyHierarchy, dite_eq_left rfl]

@[simp]
theorem hardyHierarchy_add_one (f : ℕ → ℕ) (o : Ordinal.{0}) (x : ℕ) :
    hardyHierarchy f (o + 1) x = hardyHierarchy f o (f x) := by
  classical
  have hne : o + 1 ≠ 0 := add_one_ne_zero o
  have hnlim : ¬ Order.IsSuccLimit (o + 1) := not_isSuccLimit_add_one o
  rw [hardyHierarchy, dite_eq_right hne, dite_eq_right hnlim, Ordinal.pred_add_one]

theorem hardyHierarchy_limit (f : ℕ → ℕ) {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    hardyHierarchy f o x = hardyHierarchy f (schmitzFundSeq o x) x := by
  classical
  have hne : o ≠ 0 := (Ordinal.isSuccLimit_iff.mp ho).1
  rw [hardyHierarchy, dite_eq_right hne, dite_eq_left ho, schmitzStep_eq_of_lt ho heps x]

/-- Cichoń (length) hierarchy $\{f_\alpha\}_{\alpha < \varepsilon_0}$ over `f : ℕ → ℕ`, satisfying
$f_0(x) = 0$, $f_{\alpha+1}(x) = 1 + f_\alpha(f(x))$, and $f_\lambda(x) = f_{\lambda_x}(x)$. -/
noncomputable def cichonHierarchy (f : ℕ → ℕ) (o : Ordinal.{0}) (x : ℕ) : ℕ :=
  @dite _ (o = 0) (Classical.propDecidable _) (fun _ ↦ 0) fun _ho ↦
    @dite _ (Order.IsSuccLimit o) (Classical.propDecidable _)
      (fun _ ↦ cichonHierarchy f (schmitzStep o x) x)
      (fun _hlim ↦ 1 + cichonHierarchy f (Ordinal.pred o) (f x))
termination_by o
decreasing_by
  · exact schmitzStep_lt _ho x
  · exact pred_lt_of_not_isSuccLimit _ho _hlim

@[simp]
theorem cichonHierarchy_zero (f : ℕ → ℕ) (x : ℕ) : cichonHierarchy f 0 x = 0 := by
  rw [cichonHierarchy, dite_eq_left rfl]

@[simp]
theorem cichonHierarchy_add_one (f : ℕ → ℕ) (o : Ordinal.{0}) (x : ℕ) :
    cichonHierarchy f (o + 1) x = 1 + cichonHierarchy f o (f x) := by
  classical
  have hne : o + 1 ≠ 0 := add_one_ne_zero o
  have hnlim : ¬ Order.IsSuccLimit (o + 1) := not_isSuccLimit_add_one o
  rw [cichonHierarchy, dite_eq_right hne, dite_eq_right hnlim, Ordinal.pred_add_one]

theorem cichonHierarchy_limit (f : ℕ → ℕ) {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    cichonHierarchy f o x = cichonHierarchy f (schmitzFundSeq o x) x := by
  classical
  have hne : o ≠ 0 := (Ordinal.isSuccLimit_iff.mp ho).1
  rw [cichonHierarchy, dite_eq_right hne, dite_eq_left ho, schmitzStep_eq_of_lt ho heps x]

/-- Relativized fast-growing hierarchy $\{\mathsf{f}_{f,\alpha}\}_{\alpha < \varepsilon_0}$ over
`f : ℕ → ℕ`, satisfying $\mathsf{f}_{f,0} = f$, $\mathsf{f}_{f,\alpha+1}(x) =
\mathsf{f}_{f,\alpha}^{[x+1]}(x)$, and $\mathsf{f}_{f,\lambda}(x) =
\mathsf{f}_{f,\lambda_x}(x)$. -/
noncomputable def relFastGrowing (f : ℕ → ℕ) (o : Ordinal.{0}) : ℕ → ℕ :=
  @dite _ (o = 0) (Classical.propDecidable _) (fun _ ↦ f) fun _ho ↦
    @dite _ (Order.IsSuccLimit o) (Classical.propDecidable _)
      (fun _ x ↦ relFastGrowing f (schmitzStep o x) x)
      (fun _hlim x ↦ (relFastGrowing f (Ordinal.pred o))^[x + 1] x)
termination_by o
decreasing_by
  · exact schmitzStep_lt _ho x
  · exact pred_lt_of_not_isSuccLimit _ho _hlim

@[simp]
theorem relFastGrowing_zero (f : ℕ → ℕ) : relFastGrowing f 0 = f := by
  rw [relFastGrowing, dite_eq_left rfl]

@[simp]
theorem relFastGrowing_add_one (f : ℕ → ℕ) (o : Ordinal.{0}) (x : ℕ) :
    relFastGrowing f (o + 1) x = (relFastGrowing f o)^[x + 1] x := by
  classical
  have hne : o + 1 ≠ 0 := add_one_ne_zero o
  have hnlim : ¬ Order.IsSuccLimit (o + 1) := not_isSuccLimit_add_one o
  conv_lhs => rw [relFastGrowing]
  rw [dite_eq_right hne, dite_eq_right hnlim, Ordinal.pred_add_one]

theorem relFastGrowing_limit (f : ℕ → ℕ) {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    relFastGrowing f o x = relFastGrowing f (schmitzFundSeq o x) x := by
  classical
  have hne : o ≠ 0 := (Ordinal.isSuccLimit_iff.mp ho).1
  conv_lhs => rw [relFastGrowing]
  rw [dite_eq_right hne, dite_eq_left ho, schmitzStep_eq_of_lt ho heps x]

/-- Standard fast-growing hierarchy $\{F_\alpha\}_{\alpha < \varepsilon_0}$ obtained from the
successor control function `Nat.succ`. -/
noncomputable def fastGrowingHierarchy (o : Ordinal.{0}) : ℕ → ℕ :=
  relFastGrowing Nat.succ o

@[simp]
theorem fastGrowingHierarchy_zero (x : ℕ) : fastGrowingHierarchy 0 x = x + 1 := by
  simp [fastGrowingHierarchy]

@[simp]
theorem fastGrowingHierarchy_add_one (o : Ordinal.{0}) (x : ℕ) :
    fastGrowingHierarchy (o + 1) x = (fastGrowingHierarchy o)^[x + 1] x :=
  relFastGrowing_add_one Nat.succ o x

theorem fastGrowingHierarchy_limit {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    fastGrowingHierarchy o x = fastGrowingHierarchy (schmitzFundSeq o x) x :=
  relFastGrowing_limit Nat.succ ho heps x

private lemma epsilon0_transfinite_ind {P : Ordinal.{0} → ℕ → Prop}
    (h0 : ∀ x, P 0 x)
    (hsucc : ∀ b, b < Ordinal.epsilon 0 → (∀ z, P b z) → ∀ x, P (b + 1) x)
    (hlim : ∀ o, Order.IsSuccLimit o → o < Ordinal.epsilon 0 →
      (∀ x, P (schmitzFundSeq o x) x) → ∀ x, P o x)
    {o : Ordinal.{0}} (heps : o < Ordinal.epsilon 0) (x : ℕ) : P o x := by
  induction o using WellFoundedLT.induction generalizing x with
  | ind o ih =>
    obtain rfl | ho := eq_or_ne o 0
    · exact h0 x
    · by_cases holim : Order.IsSuccLimit o
      · exact hlim o holim heps
          (fun y ↦ ih _ (schmitzFundSeq_lt holim heps y)
            ((schmitzFundSeq_lt holim heps y).trans heps) y) x
      · have hp := pred_add_one_of_not_isSuccLimit ho holim
        have hplt := pred_lt_of_not_isSuccLimit ho holim
        rw [← hp]
        exact hsucc (Ordinal.pred o) (hplt.trans heps) (fun z ↦ ih _ hplt (hplt.trans heps) z) x

/-- For every control function `f` with `∀ y, y < f y` and $\alpha < \varepsilon_0$,
$f_\alpha(x) + x \le f^\alpha(x)$. -/
theorem cichonHierarchy_add_le_hardyHierarchy {f : ℕ → ℕ} (hf : ∀ y, y < f y)
    {o : Ordinal.{0}} (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    cichonHierarchy f o x + x ≤ hardyHierarchy f o x := by
  refine epsilon0_transfinite_ind
    (P := fun a y ↦ cichonHierarchy f a y + y ≤ hardyHierarchy f a y)
    (fun y ↦ by simp) (fun b _ ih y ↦ ?_) (fun l hl hle ih y ↦ ?_) heps x
  · rw [cichonHierarchy_add_one, hardyHierarchy_add_one]
    have hfy : y + 1 ≤ f y := hf y
    have hih := ih (f y)
    omega
  · rw [cichonHierarchy_limit f hl hle y, hardyHierarchy_limit f hl hle y]
    exact ih y

/-- Exact identity $S_\alpha(x) + x = S^\alpha(x)$ between the Cichoń and Hardy hierarchies of
`Nat.succ` below $\varepsilon_0$. -/
theorem cichonHierarchy_succ_add_eq_hardyHierarchy {o : Ordinal.{0}}
    (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    cichonHierarchy Nat.succ o x + x = hardyHierarchy Nat.succ o x := by
  refine epsilon0_transfinite_ind
    (P := fun a y ↦ cichonHierarchy Nat.succ a y + y = hardyHierarchy Nat.succ a y)
    (fun y ↦ by simp) (fun b _ ih y ↦ ?_) (fun l hl hle ih y ↦ ?_) heps x
  · rw [cichonHierarchy_add_one, hardyHierarchy_add_one]
    have hih := ih (y + 1)
    change 1 + cichonHierarchy Nat.succ b (y + 1) + y = hardyHierarchy Nat.succ b (y + 1)
    omega
  · rw [cichonHierarchy_limit _ hl hle y, hardyHierarchy_limit _ hl hle y]
    exact ih y

private lemma hardyHierarchy_add_omega0_opow (f : ℕ → ℕ) {α : Ordinal.{0}}
    (hα_eps : α < Ordinal.epsilon 0) :
    ∀ {γ : Ordinal.{0}}, γ % ω ^ α = 0 → γ < Ordinal.epsilon 0 → ∀ x : ℕ,
      hardyHierarchy f (γ + ω ^ α) x = hardyHierarchy f γ (relFastGrowing f α x) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro γ hγ_mod hγ_eps x
    obtain rfl | hα0 := eq_or_ne α 0
    · simp
    · have hop_lim : Order.IsSuccLimit (γ + ω ^ α) :=
        Ordinal.isSuccLimit_add_iff.mpr (Or.inl (isSuccLimit_omega0_opow hα0))
      have hop_eps : ω ^ α < Ordinal.epsilon 0 := by
        simpa only [Ordinal.omega0_opow_epsilon] using
          (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono hα_eps
      have hsum_eps : γ + ω ^ α < Ordinal.epsilon 0 := by
        have hprinc := Ordinal.isPrincipal_add_omega0_opow (Ordinal.epsilon 0)
        rw [Ordinal.omega0_opow_epsilon] at hprinc
        exact hprinc hγ_eps hop_eps
      by_cases hlim : Order.IsSuccLimit α
      · rw [hardyHierarchy_limit f hop_lim hsum_eps x,
          schmitzFundSeq_add (Ordinal.opow_ne_zero α Ordinal.omega0_ne_zero) le_rfl hγ_mod
            hγ_eps hop_eps x,
          schmitzFundSeq_omega0_opow_limit hlim hα_eps x,
          relFastGrowing_limit f hlim hα_eps x]
        have hfs_lt : schmitzFundSeq α x < α := schmitzFundSeq_lt hlim hα_eps x
        have hγ_mod' : γ % ω ^ schmitzFundSeq α x = 0 := by
          obtain ⟨u, hu⟩ := exists_add_of_le hfs_lt.le
          have hdiv := Ordinal.div_add_mod γ (ω ^ α)
          rw [hγ_mod, add_zero, hu, Ordinal.opow_add, mul_assoc] at hdiv
          rw [← hdiv, mul_mod_self_left]
        exact ih _ hfs_lt (hfs_lt.trans hα_eps) hγ_mod' hγ_eps x
      · let β := Ordinal.pred α
        have hβ1 : β + 1 = α := pred_add_one_of_not_isSuccLimit hα0 hlim
        have hβ_lt : β < α := pred_lt_of_not_isSuccLimit hα0 hlim
        have hβ_eps : β < Ordinal.epsilon 0 := hβ_lt.trans hα_eps
        have hiter : ∀ (m : ℕ) (y : ℕ) {δ : Ordinal.{0}},
            δ % ω ^ β = 0 → δ < Ordinal.epsilon 0 →
            hardyHierarchy f (δ + ω ^ β * (m : Ordinal.{0})) y =
              hardyHierarchy f δ ((relFastGrowing f β)^[m] y) := by
          intro m
          induction m with
          | zero => intro y δ _ _; simp
          | succ m ihm =>
            intro y δ hδ_mod hδ_eps
            have hmul_succ : δ + ω ^ β * ((m + 1 : ℕ) : Ordinal.{0}) =
                (δ + ω ^ β * (m : Ordinal.{0})) + ω ^ β := by
              rw [Nat.cast_add, Nat.cast_one, mul_add_one, add_assoc]
            have hδm_mod : (δ + ω ^ β * (m : Ordinal.{0})) % ω ^ β = 0 := by
              have hdiv := Ordinal.div_add_mod δ (ω ^ β)
              rw [hδ_mod, add_zero] at hdiv
              rw [← hdiv, ← mul_add, mul_mod_self_left]
            have hδm_eps : δ + ω ^ β * (m : Ordinal.{0}) < Ordinal.epsilon 0 := by
              have hprinc := Ordinal.isPrincipal_add_omega0_opow (Ordinal.epsilon 0)
              rw [Ordinal.omega0_opow_epsilon] at hprinc
              have hm_eps : ω ^ β * (m : Ordinal.{0}) < Ordinal.epsilon 0 := by
                have := Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 m) hβ_eps
                simpa only [Ordinal.omega0_opow_epsilon] using this
              exact hprinc hδ_eps hm_eps
            rw [hmul_succ, ih β hβ_lt hβ_eps hδm_mod hδm_eps y,
              ihm (relFastGrowing f β y) hδ_mod hδ_eps, Function.iterate_succ_apply]
        have hγ_mod_β : γ % ω ^ β = 0 := by
          have hdiv := Ordinal.div_add_mod γ (ω ^ α)
          rw [hγ_mod, add_zero, ← hβ1, Ordinal.opow_add, mul_assoc] at hdiv
          rw [← hdiv, mul_mod_self_left]
        rw [hardyHierarchy_limit f hop_lim hsum_eps x,
          schmitzFundSeq_add (Ordinal.opow_ne_zero α Ordinal.omega0_ne_zero) le_rfl hγ_mod
            hγ_eps hop_eps x]
        rw [← hβ1, schmitzFundSeq_omega0_opow_succ β x, relFastGrowing_add_one,
          hiter (x + 1) x hγ_mod_β hγ_eps]

/-- Fundamental bridge identity $f^{\omega^\alpha \cdot r}(x) = \mathsf{f}_{f,\alpha}^{[r]}(x)$
relating the Hardy and relativized fast-growing hierarchies below $\varepsilon_0$. -/
theorem hardyHierarchy_omega_opow_mul (f : ℕ → ℕ) {α : Ordinal.{0}}
    (hα_eps : α < Ordinal.epsilon 0) (r x : ℕ) :
    hardyHierarchy f (ω ^ α * (r : Ordinal.{0})) x = (relFastGrowing f α)^[r] x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    have hmul : ω ^ α * ((r + 1 : ℕ) : Ordinal.{0}) = ω ^ α * (r : Ordinal.{0}) + ω ^ α := by
      rw [Nat.cast_add, Nat.cast_one, mul_add_one]
    have hγ_eps : ω ^ α * (r : Ordinal.{0}) < Ordinal.epsilon 0 := by
      have := Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 r) hα_eps
      simpa only [Ordinal.omega0_opow_epsilon] using this
    rw [hmul, hardyHierarchy_add_omega0_opow f hα_eps (mul_mod_self_left _ _) hγ_eps x,
      ih (relFastGrowing f α x), Function.iterate_succ_apply]

private lemma cichon_mono_and_pointwise {f : ℕ → ℕ} (hf : Order.IsControlFunction f)
    {b : Ordinal.{0}} (hb : b < Ordinal.epsilon 0) :
    (∀ (x : ℕ) (a : Ordinal.{0}), PointwiseOrdLt x a b →
      cichonHierarchy f a x ≤ cichonHierarchy f b x) ∧
      Monotone (cichonHierarchy f b) := by
  have ⟨hf_sm, hf_exp⟩ := Order.isControlFunction_iff.mp hf
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have hpt : ∀ (x : ℕ) (a : Ordinal.{0}), PointwiseOrdLt x a b →
        cichonHierarchy f a x ≤ cichonHierarchy f b x := by
      intro x a hab
      have haux : ∀ {u v : Ordinal.{0}}, PointwiseOrdLt x u v → v ≤ b → v < Ordinal.epsilon 0 →
          (∀ c < v, Monotone (cichonHierarchy f c)) →
          cichonHierarchy f u x ≤ cichonHierarchy f v x := by
        intro u v huv
        induction huv with
        | succ o =>
          intro _ _ hmono_lt
          rw [cichonHierarchy_add_one]
          have hmo := hmono_lt o (Order.lt_succ o) (hf_exp x)
          omega
        | @limit o ho =>
          intro _ hv_eps _
          rw [cichonHierarchy_limit f ho hv_eps x]
        | @trans u m v _ h₂ ih₁ ih₂ =>
          intro hvb hv_eps hmono_lt
          have hmv : m < v := h₂.lt hv_eps
          exact (ih₁ (hmv.le.trans hvb) (hmv.trans hv_eps)
            (fun c hc ↦ hmono_lt c (hc.trans hmv))).trans (ih₂ hvb hv_eps hmono_lt)
      exact haux hab le_rfl hb fun c hc ↦ (ih c hc (hc.trans hb)).2
    refine ⟨hpt, monotone_nat_of_le_succ fun y ↦ ?_⟩
    obtain rfl | hb0 := eq_or_ne b 0
    · simp
    · by_cases hlim : Order.IsSuccLimit b
      · rw [cichonHierarchy_limit f hlim hb y, cichonHierarchy_limit f hlim hb (y + 1)]
        have hlt_y := schmitzFundSeq_lt hlim hb y
        have hlt_y1 := schmitzFundSeq_lt hlim hb (y + 1)
        have hm_y := (ih _ hlt_y (hlt_y.trans hb)).2 (Nat.le_succ y)
        have hp_y1 := (ih _ hlt_y1 (hlt_y1.trans hb)).1 (y + 1) _
          (schmitzFundSeq_pointwiseOrdLt_succ hlim hb y)
        exact hm_y.trans hp_y1
      · have hp := pred_add_one_of_not_isSuccLimit hb0 hlim
        have hplt := pred_lt_of_not_isSuccLimit hb0 hlim
        rw [← hp, cichonHierarchy_add_one, cichonHierarchy_add_one]
        have hm := (ih _ hplt (hplt.trans hb)).2 (hf_sm.monotone (show y ≤ y + 1 by omega))
        omega

/-- Pointwise-ordering monotonicity of the Cichoń hierarchy: $\alpha \prec_x \beta$ implies
$f_\alpha(x) \le f_\beta(x)$ for every control function `f` and $\beta < \varepsilon_0$. -/
theorem PointwiseOrdLt.cichonHierarchy_le {f : ℕ → ℕ} (hf : Order.IsControlFunction f)
    {x : ℕ} {a b : Ordinal.{0}} (h : PointwiseOrdLt x a b) (hb : b < Ordinal.epsilon 0) :
    cichonHierarchy f a x ≤ cichonHierarchy f b x :=
  (cichon_mono_and_pointwise hf hb).1 x a h

/-- Explicit formula $F_1(x) = 2x + 1$. -/
theorem fastGrowingHierarchy_one (x : ℕ) : fastGrowingHierarchy 1 x = 2 * x + 1 := by
  have h1 : (1 : Ordinal.{0}) = 0 + 1 := (zero_add 1).symm
  rw [h1, fastGrowingHierarchy_add_one]
  have hit : ∀ (k y : ℕ), (fastGrowingHierarchy 0)^[k] y = y + k := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', ih, fastGrowingHierarchy_zero]
      omega
  rw [hit]; omega

/-- Explicit formula $F_2(x) = 2^{x+1}(x + 1) - 1$. -/
theorem fastGrowingHierarchy_two (x : ℕ) :
    fastGrowingHierarchy 2 x = 2 ^ (x + 1) * (x + 1) - 1 := by
  have h2 : (2 : Ordinal.{0}) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, fastGrowingHierarchy_add_one]
  have hit : ∀ (k y : ℕ), (fastGrowingHierarchy 1)^[k] y + 1 = 2 ^ k * (y + 1) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [Function.iterate_succ_apply', fastGrowingHierarchy_one]
      have h := ih y
      calc
        2 * (fastGrowingHierarchy 1)^[k] y + 1 + 1
            = 2 * ((fastGrowingHierarchy 1)^[k] y + 1) := by omega
        _ = 2 * (2 ^ k * (y + 1)) := by rw [h]
        _ = 2 ^ (k + 1) * (y + 1) := by rw [pow_succ', Nat.mul_assoc]
  have hval := hit (x + 1) x
  omega

/-- Every level $F_\alpha$ ($\alpha < \varepsilon_0$) maps $0$ to $1$: $F_\alpha(0) = 1$. -/
@[simp]
theorem fastGrowingHierarchy_apply_zero {o : Ordinal.{0}} (heps : o < Ordinal.epsilon 0) :
    fastGrowingHierarchy o 0 = 1 := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    obtain rfl | ho := eq_or_ne o 0
    · simp
    · by_cases hlim : Order.IsSuccLimit o
      · rw [fastGrowingHierarchy_limit hlim heps 0]
        have hlt := schmitzFundSeq_lt hlim heps 0
        exact ih _ hlt (hlt.trans heps)
      · have hp := pred_add_one_of_not_isSuccLimit ho hlim
        have hplt := pred_lt_of_not_isSuccLimit ho hlim
        rw [← hp, fastGrowingHierarchy_add_one, zero_add, Function.iterate_one]
        exact ih _ hplt (hplt.trans heps)

private lemma le_iterate_of_le {g : ℕ → ℕ} (hg : ∀ z, z ≤ g z) (k z : ℕ) :
    z ≤ g^[k] z := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hg _)

/-- Strict expansiveness $x < F_\alpha(x)$ for every ordinal $\alpha < \varepsilon_0$. -/
theorem lt_fastGrowingHierarchy {o : Ordinal.{0}} (heps : o < Ordinal.epsilon 0) (x : ℕ) :
    x < fastGrowingHierarchy o x := by
  refine epsilon0_transfinite_ind (P := fun a y ↦ y < fastGrowingHierarchy a y)
    (fun y ↦ by simp) (fun b _ ih y ↦ ?_) (fun l hl hle ih y ↦ ?_) heps x
  · rw [fastGrowingHierarchy_add_one, Function.iterate_succ_apply]
    exact (ih y).trans_le (le_iterate_of_le (fun z ↦ (ih z).le) y _)
  · rw [fastGrowingHierarchy_limit hl hle y]
    exact ih y

/-- Pointwise-ordering monotonicity of the fast-growing hierarchy: $\alpha \prec_x \beta$ implies
$F_\alpha(x) \le F_\beta(x)$ below $\varepsilon_0$. -/
theorem PointwiseOrdLt.fastGrowingHierarchy_le {x : ℕ} {a b : Ordinal.{0}}
    (h : PointwiseOrdLt x a b) (hb : b < Ordinal.epsilon 0) :
    fastGrowingHierarchy a x ≤ fastGrowingHierarchy b x := by
  induction h with
  | succ o =>
    have ho_eps : o < Ordinal.epsilon 0 := (Order.lt_succ o).trans hb
    rw [fastGrowingHierarchy_add_one, Function.iterate_succ_apply]
    exact le_iterate_of_le (fun z ↦ (lt_fastGrowingHierarchy ho_eps z).le) x _
  | limit ho =>
    rw [fastGrowingHierarchy_limit ho hb x]
  | trans _ h₂ ih₁ ih₂ =>
    have hbc := h₂.lt hb
    exact (ih₁ (hbc.trans hb)).trans (ih₂ hb)

/-- Strict monotonicity of $F_\alpha$ for every ordinal $\alpha < \varepsilon_0$. -/
theorem strictMono_fastGrowingHierarchy {o : Ordinal.{0}} (heps : o < Ordinal.epsilon 0) :
    StrictMono (fastGrowingHierarchy o) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    refine strictMono_nat_of_lt_succ fun x ↦ ?_
    obtain rfl | ho := eq_or_ne o 0
    · simp
    · by_cases hlim : Order.IsSuccLimit o
      · rw [fastGrowingHierarchy_limit hlim heps x, fastGrowingHierarchy_limit hlim heps (x + 1)]
        have hlt_x := schmitzFundSeq_lt hlim heps x
        have hsm_x := ih _ hlt_x (hlt_x.trans heps) (Nat.lt_succ_self x)
        have hpt := (schmitzFundSeq_pointwiseOrdLt_succ hlim heps x).fastGrowingHierarchy_le
          ((schmitzFundSeq_lt hlim heps (x + 1)).trans heps)
        exact hsm_x.trans_le hpt
      · have hp := pred_add_one_of_not_isSuccLimit ho hlim
        have hplt := pred_lt_of_not_isSuccLimit ho hlim
        rw [← hp, fastGrowingHierarchy_add_one, fastGrowingHierarchy_add_one]
        have hsm := ih _ hplt (hplt.trans heps)
        have hsm_iter : StrictMono ((fastGrowingHierarchy (Ordinal.pred o))^[x + 1]) := by
          clear hp
          induction x + 1 with
          | zero => exact fun _ _ h ↦ h
          | succ k ihk =>
            intro a b hab
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            exact hsm (ihk hab)
        have h1 : (fastGrowingHierarchy (Ordinal.pred o))^[x + 1] x <
            (fastGrowingHierarchy (Ordinal.pred o))^[x + 1] (x + 1) :=
          hsm_iter (Nat.lt_succ_self x)
        have h2 : (fastGrowingHierarchy (Ordinal.pred o))^[x + 1] (x + 1) ≤
            (fastGrowingHierarchy (Ordinal.pred o))^[x + 1 + 1] (x + 1) := by
          conv_rhs => rw [Function.iterate_succ_apply']
          exact (lt_fastGrowingHierarchy (hplt.trans heps) _).le
        exact h1.trans_le h2

/-- Every fast-growing function $F_\alpha$ ($\alpha < \varepsilon_0$) is a control function. -/
theorem isControlFunction_fastGrowingHierarchy {o : Ordinal.{0}} (heps : o < Ordinal.epsilon 0) :
    Order.IsControlFunction (fastGrowingHierarchy o) :=
  Order.isControlFunction_iff.mpr
    ⟨strictMono_fastGrowingHierarchy heps, fun x ↦ (lt_fastGrowingHierarchy heps x).le⟩

end OrdinalHierarchies

end Computability
