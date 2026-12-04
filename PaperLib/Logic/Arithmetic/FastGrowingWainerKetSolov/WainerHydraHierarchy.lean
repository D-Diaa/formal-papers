module

public import PaperLib.Computability.Complexity.FastGrowingHierarchy
public import PaperLib.SetTheory.Ordinal.KetonenSolovayLargeness

import PaperLib.SetTheory.Ordinal.CantorNormalForm
import PaperLib.SetTheory.Ordinal.Hessenberg
import PaperLib.SetTheory.Ordinal.KetonenSolovay
import PaperLib.SetTheory.Ordinal.KetonenSolovayStep
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.CantorNormalForm
import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

import all PaperLib.Computability.Complexity.FastGrowingHierarchy

/-!
# Wainer Fast-Growing Hierarchy, Bachmann Property, and Kirby--Paris Hydra Termination

This module develops three classical pillars of ordinal arithmetic below $\varepsilon_0$,
subrecursive complexity, and unprovable termination in Peano arithmetic, verified under standard
Lean axioms:

1. **Fundamental sequences below $\varepsilon_0$ and the Bachmann property**:
   - Equivalence of `Ordinal.ksFundSeq α (n + 1)` with `Computability.schmitzFundSeq α n` for all
     limit ordinals $\alpha < \varepsilon_0$ (`ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit`).
   - Equivalence of `Ordinal.KSStep b (n + 1) a` with `Computability.PointwiseOrdLt n a b` for
     $a < b < \varepsilon_0$ (`ksStep_succ_iff_pointwiseOrdLt`).
   - Strict monotonicity of `Computability.schmitzFundSeq α` for limit $\alpha < \varepsilon_0$
     (`schmitzFundSeq_strictMono_of_isSuccLimit`) and the Bachmann property
     (`fundamentalSeq_epsilon0_bachmannProperty`).
2. **Löb--Wainer fast-growing hierarchy $F_\alpha$ and primitive recursive majorization**:
   - Level monotonicity and composition bounds for `Computability.fastGrowingHierarchy`.
   - Eventual strict domination $\beta < \alpha < \varepsilon_0 \implies \exists N$,
     $\forall n \ge N,\, F_\beta(n) < F_\alpha(n)$ (`fastGrowingHierarchy_eventually_lt`).
   - Majorization of all `Nat.Primrec g` by finite levels $F_k$ and eventual domination by
     $F_\omega$ (`fastGrowingHierarchy_primrec_bound`,
     `wainerFastGrowing_strictMonotone_majorizesPR`).
3. **Kirby--Paris hydra game and $\varepsilon_0$-termination**:
   - Finite rooted tree representation `HydraTree` with Hessenberg ordinal assignment
     `HydraTree.toOrdinal` strictly below $\varepsilon_0$, chopping relation `HydraChopStep`,
     well-foundedness `hydraStep_wellFounded`, and universal termination
     (`kirbyParisHydra_allStrategies_terminateEps0`), plus a 3-level witness.

## Main declarations

- `Logic.WainerVeltmanAssemblies.fundamentalSeq_epsilon0_bachmannProperty`
- `Logic.WainerVeltmanAssemblies.wainerFastGrowing_strictMonotone_majorizesPR`
- `Logic.WainerVeltmanAssemblies.kirbyParisHydra_allStrategies_terminateEps0`
-/

public section

namespace Logic.WainerVeltmanAssemblies

open Ordinal Computability Order

/-! ### Section 1: Fundamental Sequences below $\varepsilon_0$ and the Bachmann Property -/

section FundamentalSequences

private lemma not_isSuccLimit_add_one_ord (a : Ordinal.{0}) : ¬ Order.IsSuccLimit (a + 1) := by
  rw [← Order.succ_eq_add_one]
  exact Order.not_isSuccLimit_succ (a := a)

private lemma pred_add_one_of_not_isSuccLimit_ord {o : Ordinal.{0}} (ho : o ≠ 0)
    (hlim : ¬ Order.IsSuccLimit o) : Ordinal.pred o + 1 = o := by
  rcases mem_range_succ_or_isSuccPrelimit o with ⟨a, rfl⟩ | hpre
  · change Ordinal.pred (a + 1) + 1 = a + 1
    rw [Ordinal.pred_add_one]
  · exact False.elim (hlim (Ordinal.isSuccLimit_iff.mpr ⟨ho, hpre⟩))

private lemma mod_omega0_opow_eq_zero_of_cnfSeparated {β γ : Ordinal.{0}}
    (hsep : Ordinal.CNFSeparated β (Ordinal.omega0 ^ γ)) :
    β % Ordinal.omega0 ^ γ = 0 := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hβ0
    · simp
    · rcases Ordinal.cnfSeparated_opow_right_iff.mp hsep with hb0 | hb
      · rw [hb0]; simp
      · set δ := Ordinal.shortCNFExp β
        set β₀ := Ordinal.shortCNFBase β
        have hγ_le_δ : γ ≤ δ := hb δ (Ordinal.shortCNFExp_mem_support hβ0)
        have hsep₀ : Ordinal.CNFSeparated β₀ (Ordinal.omega0 ^ γ) := by
          rw [Ordinal.cnfSeparated_opow_right_iff]
          rcases eq_or_ne β₀ 0 with hb₀0 | _
          · exact Or.inl hb₀0
          · right
            intro e he
            rw [Ordinal.cnfCoeff_shortCNFBase, Finsupp.mem_support_iff,
              Ordinal.cnfDecAt_apply] at he
            have he' : e ∈ (Ordinal.cnfCoeff β).support := by
              rw [Finsupp.mem_support_iff]; split_ifs at he <;> omega
            exact hb e he'
        have hdiv₀ := Ordinal.div_add_mod β₀ (Ordinal.omega0 ^ γ)
        rw [ih β₀ (Ordinal.shortCNFBase_lt hβ0) hsep₀, add_zero] at hdiv₀
        obtain ⟨u, hu⟩ := exists_add_of_le hγ_le_δ
        have hshort := Ordinal.shortCNF_eq hβ0
        change β = β₀ + Ordinal.omega0 ^ δ at hshort
        rw [hshort, ← hdiv₀, hu, Ordinal.opow_add, ← mul_add]
        exact Ordinal.mod_eq_zero_of_dvd (dvd_mul_right _ _)

/-- Evaluating Schmitz's fundamental sequence at $\omega^{a+1}$ yields $\omega^a \cdot (n + 1)$. -/
theorem schmitzFundSeq_omega0_opow_succ (a : Ordinal.{0}) (n : ℕ) :
    Computability.schmitzFundSeq (Ordinal.omega0 ^ (a + 1)) n =
      Ordinal.omega0 ^ a * ((n + 1 : ℕ) : Ordinal.{0}) :=
  Computability.schmitzFundSeq_omega0_opow_succ a n

/-- Evaluating Schmitz's fundamental sequence at $\omega^a$ for a limit ordinal $a < \varepsilon_0$
yields $\omega^{\lambda_n(a)}$. -/
theorem schmitzFundSeq_omega0_opow_limit {a : Ordinal.{0}} (ha : Order.IsSuccLimit a)
    (heps : a < Ordinal.epsilon 0) (n : ℕ) :
    Computability.schmitzFundSeq (Ordinal.omega0 ^ a) n =
      Ordinal.omega0 ^ Computability.schmitzFundSeq a n :=
  Computability.schmitzFundSeq_omega0_opow_limit ha heps n

/-- For every limit ordinal $\alpha < \varepsilon_0$ and every $n \in \mathbb{N}$,
Ketonen--Solovay's fundamental sequence at index $n + 1$ coincides with Schmitz--Schnoebelen's
fundamental sequence at index $n$. -/
theorem ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit {α : Ordinal.{0}}
    (hα : α < Ordinal.epsilon 0) (hlim : Order.IsSuccLimit α) (n : ℕ) :
    Ordinal.ksFundSeq α (n + 1) = Computability.schmitzFundSeq α n := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    have hα0 : 0 < α := pos_iff_ne_zero.mpr (Ordinal.isSuccLimit_iff.mp hlim).1
    set β := Ordinal.shortCNFBase α
    set γ := Ordinal.shortCNFExp α
    have hshort : α = β + Ordinal.omega0 ^ γ := Ordinal.shortCNF_eq hα0
    have hsep := Ordinal.cnfSeparated_shortCNF α
    have hβ_eps : β < Ordinal.epsilon 0 := (Ordinal.shortCNFBase_lt hα0).trans hα
    have hγ_lt : γ < α := Ordinal.shortCNFExp_lt_of_lt_epsilon0 hα0 hα
    have hγ_eps : γ < Ordinal.epsilon 0 := hγ_lt.trans hα
    have hpow_eps : (Ordinal.omega0 : Ordinal.{0}) ^ γ < Ordinal.epsilon 0 :=
      Ordinal.omega0_opow_lt_epsilon0 hγ_eps
    have hpow_pos : (0 : Ordinal.{0}) < Ordinal.omega0 ^ γ :=
      Ordinal.opow_pos _ Ordinal.omega0_pos
    have hks :
        Ordinal.ksFundSeq α (n + 1) = β + Ordinal.ksFundSeq (Ordinal.omega0 ^ γ) (n + 1) := by
      conv_lhs => rw [hshort]
      exact Ordinal.ksFundSeq_of_cnfSeparated hβ_eps hpow_eps hsep hpow_pos (n + 1)
    have hsch : Computability.schmitzFundSeq α n =
        β + Computability.schmitzFundSeq (Ordinal.omega0 ^ γ) n := by
      conv_lhs => rw [hshort]
      exact Computability.schmitzFundSeq_add hpow_pos.ne' le_rfl
        (mod_omega0_opow_eq_zero_of_cnfSeparated hsep) hβ_eps hpow_eps n
    rw [hks, hsch]
    congr 1
    have hγ0 : γ ≠ 0 := fun h0 ↦
      not_isSuccLimit_add_one_ord β (by rwa [hshort, h0, opow_zero] at hlim)
    by_cases hγlim : Order.IsSuccLimit γ
    · rw [Ordinal.ksFundSeq_opow_limit hγ_eps hγlim (n + 1),
        schmitzFundSeq_omega0_opow_limit hγlim hγ_eps n, ih γ hγ_lt hγ_eps hγlim]
    · have hpred : Ordinal.pred γ + 1 = γ := pred_add_one_of_not_isSuccLimit_ord hγ0 hγlim
      have hpred_lt : Ordinal.pred γ < γ := by
        conv_rhs => rw [← hpred]
        exact Order.lt_succ (Ordinal.pred γ)
      rw [← hpred, Ordinal.ksFundSeq_opow_succ (hpred_lt.trans hγ_eps) (n + 1),
        schmitzFundSeq_omega0_opow_succ]

private lemma pointwiseOrdLt_ksFundSeq {b : Ordinal.{0}} (hb0 : 0 < b)
    (hb : b < Ordinal.epsilon 0) (n : ℕ) :
    Computability.PointwiseOrdLt n (Ordinal.ksFundSeq b (n + 1)) b := by
  by_cases hlim : Order.IsSuccLimit b
  · rw [ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit hb hlim n]
    exact Computability.PointwiseOrdLt.limit hlim
  · have hpred : Ordinal.pred b + 1 = b := pred_add_one_of_not_isSuccLimit_ord hb0.ne' hlim
    have hpred_lt : Ordinal.pred b < b := by
      conv_rhs => rw [← hpred]
      exact Order.lt_succ (Ordinal.pred b)
    have hfs : Ordinal.ksFundSeq b (n + 1) = Ordinal.pred b := by
      conv_lhs => rw [← hpred]
      rw [Ordinal.ksFundSeq_add_one (hpred_lt.trans hb)]
    rw [hfs]
    conv_rhs => rw [← hpred]
    exact Computability.PointwiseOrdLt.succ (Ordinal.pred b)

private lemma ksStep_succ_aux {a b : Ordinal.{0}} {x : ℕ} (h : Ordinal.KSStep b x a) :
    ∀ {n : ℕ}, x = n + 1 → b < Ordinal.epsilon 0 →
      a = b ∨ Computability.PointwiseOrdLt n a b := by
  induction h with
  | refl => intro _ _ _; exact Or.inl rfl
  | @step β α' x' hstep ih =>
    intro n hx hb
    subst hx
    rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hβ0
    · rw [Ordinal.ksFundSeq_zero] at hstep ih
      exact ih rfl (Ordinal.epsilon_pos 0)
    · have hks_lt := Ordinal.ksFundSeq_lt hβ0 hb (n + 1)
      have hpt_β := pointwiseOrdLt_ksFundSeq hβ0 hb n
      rcases ih rfl (hks_lt.trans hb) with heq | hpt
      · right; rwa [heq]
      · right; exact hpt.trans hpt_β

/-- Below $\varepsilon_0$, Ketonen--Solovay stepping `KSStep b (n + 1) a` is equivalent to
`a = b ∨ PointwiseOrdLt n a b`. -/
theorem ksStep_succ_iff_eq_or_pointwiseOrdLt {a b : Ordinal.{0}}
    (hb : b < Ordinal.epsilon 0) (n : ℕ) :
    Ordinal.KSStep b (n + 1) a ↔ a = b ∨ Computability.PointwiseOrdLt n a b := by
  constructor
  · exact fun h ↦ ksStep_succ_aux h rfl hb
  · rintro (rfl | hpt)
    · exact Ordinal.KSStep.refl a (n + 1)
    · induction hpt with
      | succ o => exact Ordinal.KSStep.add_one_right ((Order.lt_succ o).trans hb) (n + 1)
      | @limit o ho =>
        rw [← ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit hb ho n]
        exact Ordinal.KSStep.step (Ordinal.KSStep.refl _ _)
      | @trans _ m y _ hmy ih₁ ih₂ =>
        exact (ih₂ hb).trans (ih₁ ((hmy.lt hb).trans hb))

/-- For strictly ordered ordinals $a < b < \varepsilon_0$, `KSStep b (n + 1) a` is equivalent to
the pointwise ordering `PointwiseOrdLt n a b`. -/
theorem ksStep_succ_iff_pointwiseOrdLt {a b : Ordinal.{0}}
    (hab : a < b) (hb : b < Ordinal.epsilon 0) (n : ℕ) :
    Ordinal.KSStep b (n + 1) a ↔ Computability.PointwiseOrdLt n a b := by
  rw [ksStep_succ_iff_eq_or_pointwiseOrdLt hb n]
  exact ⟨fun h ↦ h.resolve_left hab.ne, Or.inr⟩

/-- For every limit ordinal $\alpha < \varepsilon_0$, the Schmitz fundamental sequence
$n \mapsto \alpha[n]$ is strictly monotone. -/
theorem schmitzFundSeq_strictMono_of_isSuccLimit {α : Ordinal.{0}}
    (hα : α < Ordinal.epsilon 0) (hlim : Order.IsSuccLimit α) :
    StrictMono (Computability.schmitzFundSeq α) := by
  intro x y hxy
  rw [← ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit hα hlim x,
    ← ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit hα hlim y]
  exact Ordinal.ksFundSeq_strictMono_of_isSuccLimit hα hlim (Nat.succ_lt_succ hxy)

private lemma shortCNFBase_le_ksFundSeq {β : Ordinal.{0}} (hβ : β < Ordinal.epsilon 0) (m : ℕ) :
    Ordinal.shortCNFBase β ≤ Ordinal.ksFundSeq β m := by
  rcases eq_or_lt_of_le (zero_le (a := β)) with rfl | hβ0
  · simp
  · by_cases hγ0 : Ordinal.shortCNFExp β = 0
    · rw [Ordinal.ksFundSeq_of_shortCNFExp_eq_zero hβ0 hβ hγ0 m]
    · by_cases hlim : Order.IsSuccLimit (Ordinal.shortCNFExp β)
      · rw [Ordinal.ksFundSeq_of_isSuccLimit_shortCNFExp hβ0 hβ hlim m]; exact le_self_add
      · rw [Ordinal.ksFundSeq_of_succ_shortCNFExp hβ0 hβ hγ0 hlim m]; exact le_self_add

private lemma omega0_opow_log_le_shortCNFBase_of_lt {β : Ordinal.{0}}
    (hβ0 : 0 < β) (hlt : Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 β < β) :
    Ordinal.omega0 ^ Ordinal.log Ordinal.omega0 β ≤ Ordinal.shortCNFBase β := by
  set η := Ordinal.log Ordinal.omega0 β
  set γ := Ordinal.shortCNFExp β
  have hη_ge : (1 : ℕ) ≤ Ordinal.cnfCoeff β η := by
    have hη_le_β : Ordinal.omega0 ^ η ≤ β := Ordinal.opow_log_le_self Ordinal.omega0 hβ0.ne'
    have hβ_lt_succ := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 β
    by_contra! h0
    have hc0 : Ordinal.cnfCoeff β η = 0 := Nat.lt_one_iff.mp h0
    have hlt_pow : β < Ordinal.omega0 ^ η := by
      rw [← Ordinal.cnfEval_cnfCoeff β]
      refine Ordinal.cnfEval_lt_opow fun e he ↦ ?_
      have he_le : e ≤ η := Order.lt_succ_iff.mp
        (by simpa [Order.succ_eq_add_one] using
          Ordinal.mem_support_cnfCoeff_lt_of_lt_opow hβ_lt_succ he)
      rcases he_le.lt_or_eq with hlt' | rfl
      · exact hlt'
      · exact False.elim (Finsupp.mem_support_iff.mp he hc0)
    exact hlt_pow.not_ge hη_le_β
  have hle_single : Ordinal.cnfEval (Finsupp.single η 1) ≤ Ordinal.shortCNFBase β := by
    by_contra! hgt
    obtain ⟨e₀, he₀, _⟩ := Ordinal.lt_iff_exists_cnfCoeff_lt.mp hgt
    rw [Ordinal.cnfCoeff_cnfEval, Ordinal.cnfCoeff_shortCNFBase, Ordinal.cnfDecAt_apply] at he₀
    by_cases he : e₀ = η
    · subst he
      rw [Finsupp.single_eq_same] at he₀
      change (if η = γ then Ordinal.cnfCoeff β η - 1 else Ordinal.cnfCoeff β η) < 1 at he₀
      split_ifs at he₀ with heγ
      · have hcoeff_ge2 : 2 ≤ Ordinal.cnfCoeff β η := by
          by_contra! hle1
          have h1 : Ordinal.cnfCoeff β η = 1 := by omega
          have hβ_lt_succ := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 β
          have hsupp_eq : (Ordinal.cnfCoeff β).support = {η} := by
            ext e; constructor
            · intro he'
              have he_le : e ≤ η := Order.lt_succ_iff.mp
                (by simpa [Order.succ_eq_add_one] using
                  Ordinal.mem_support_cnfCoeff_lt_of_lt_opow hβ_lt_succ he')
              exact Finset.mem_singleton.mpr
                (le_antisymm he_le (by rw [heγ]; exact Ordinal.shortCNFExp_le_of_mem_support he'))
            · intro he'; rw [Finset.mem_singleton] at he'; subst he'
              rw [Finsupp.mem_support_iff]; omega
          have hβ_eq : β = Ordinal.omega0 ^ η := by
            conv_lhs => rw [← Ordinal.cnfEval_cnfCoeff β]
            have hf : Ordinal.cnfCoeff β = Finsupp.single η 1 := by
              ext e
              by_cases hee : e = η
              · subst hee; simp [h1]
              · have hnot : e ∉ (Ordinal.cnfCoeff β).support := by
                  rw [hsupp_eq, Finset.mem_singleton]; exact hee
                rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_eq_of_ne hee]
            rw [hf, Ordinal.cnfEval_single, Nat.cast_one, mul_one]
          exact hlt.ne hβ_eq.symm
        omega
      · omega
    · rw [Finsupp.single_eq_of_ne he] at he₀; omega
  rw [Ordinal.cnfEval_single, Nat.cast_one, mul_one] at hle_single
  exact hle_single

private lemma ksFundSeq_bachmannProperty {α β : Ordinal.{0}} (hα : α < Ordinal.epsilon 0)
    {m : ℕ} (hm : 1 ≤ m) (h1 : Ordinal.ksFundSeq α m < β) (h2 : β < α) :
    Ordinal.ksFundSeq α m ≤ Ordinal.ksFundSeq β 1 := by
  induction α using WellFoundedLT.induction generalizing β with
  | ind α ih =>
    have hα0 : 0 < α := lt_of_le_of_lt (zero_le : (0 : Ordinal.{0}) ≤ _) (h1.trans h2)
    have hβ_eps : β < Ordinal.epsilon 0 := h2.trans hα
    by_cases hlim : Order.IsSuccLimit α
    · set α₀ := Ordinal.shortCNFBase α
      set γ := Ordinal.shortCNFExp α
      have hshort : α = α₀ + Ordinal.omega0 ^ γ := Ordinal.shortCNF_eq hα0
      have hsep := Ordinal.cnfSeparated_shortCNF α
      have hα₀_eps : α₀ < Ordinal.epsilon 0 := (Ordinal.shortCNFBase_lt hα0).trans hα
      have hγ_lt : γ < α := Ordinal.shortCNFExp_lt_of_lt_epsilon0 hα0 hα
      have hγ_eps : γ < Ordinal.epsilon 0 := hγ_lt.trans hα
      have hpow_eps := Ordinal.omega0_opow_lt_epsilon0 hγ_eps
      have hpow_pos : (0 : Ordinal.{0}) < Ordinal.omega0 ^ γ :=
        Ordinal.opow_pos _ Ordinal.omega0_pos
      have hγ0 : γ ≠ 0 := fun h0 ↦
        not_isSuccLimit_add_one_ord α₀ (by rwa [hshort, h0, opow_zero] at hlim)
      have hks_α : Ordinal.ksFundSeq α m = α₀ + Ordinal.ksFundSeq (Ordinal.omega0 ^ γ) m := by
        conv_lhs => rw [hshort]
        exact Ordinal.ksFundSeq_of_cnfSeparated hα₀_eps hpow_eps hsep hpow_pos m
      obtain ⟨β', hβ_eq⟩ := exists_add_of_le (le_trans le_self_add (hks_α ▸ h1.le))
      have h1' : Ordinal.ksFundSeq (Ordinal.omega0 ^ γ) m < β' := by
        rw [hks_α, hβ_eq] at h1; exact (isNormal_add_right α₀).strictMono.lt_iff_lt.mp h1
      have h2' : β' < Ordinal.omega0 ^ γ := by
        rw [hβ_eq, hshort] at h2; exact (isNormal_add_right α₀).strictMono.lt_iff_lt.mp h2
      have hβ'_pos : 0 < β' := lt_of_le_of_lt (zero_le : (0 : Ordinal.{0}) ≤ _) h1'
      have hβ'_eps : β' < Ordinal.epsilon 0 := h2'.trans hpow_eps
      have hsep_β : Ordinal.CNFSeparated α₀ β' := by
        change Ordinal.CNFSeparated α₀ (Ordinal.omega0 ^ γ) at hsep
        rcases Ordinal.cnfSeparated_opow_right_iff.mp hsep with h0 | hsup
        · rw [h0]; exact Ordinal.cnfSeparated_zero_left β'
        · right; right; intro e₁ he₁ e₂ he₂
          exact (Ordinal.mem_support_cnfCoeff_lt_of_lt_opow h2' he₂).le.trans (hsup e₁ he₁)
      have hks_β : Ordinal.ksFundSeq β 1 = α₀ + Ordinal.ksFundSeq β' 1 := by
        rw [hβ_eq]; exact Ordinal.ksFundSeq_of_cnfSeparated hα₀_eps hβ'_eps hsep_β hβ'_pos 1
      rw [hks_α, hks_β]
      refine (isNormal_add_right α₀).monotone ?_
      by_cases hγlim : Order.IsSuccLimit γ
      · rw [Ordinal.ksFundSeq_opow_limit hγ_eps hγlim m] at h1' ⊢
        set γ₀ := Ordinal.ksFundSeq γ m
        set η := Ordinal.log Ordinal.omega0 β'
        have hγ₀_le_η : γ₀ ≤ η := Order.lt_succ_iff.mp <| by
          have hlt := h1'.trans (Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 β')
          rwa [Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0] at hlt
        have hη_lt_γ : η < γ := by
          have hle := (Ordinal.opow_log_le_self Ordinal.omega0 hβ'_pos.ne').trans_lt h2'
          rwa [Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0] at hle
        rcases eq_or_lt_of_le (Ordinal.opow_log_le_self Ordinal.omega0 hβ'_pos.ne') with
            hpow_eq | hpow_lt
        · have hγ₀_lt_η : γ₀ < η := by
            rw [← hpow_eq] at h1'
            exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp h1'
          rw [← hpow_eq]
          by_cases hηlim : Order.IsSuccLimit η
          · rw [Ordinal.ksFundSeq_opow_limit (hη_lt_γ.trans hγ_eps) hηlim 1]
            exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
              (ih γ hγ_lt hγ_eps hγ₀_lt_η hη_lt_γ)
          · have hη0 : η ≠ 0 := (lt_of_le_of_lt (zero_le : (0 : Ordinal.{0}) ≤ _) hγ₀_lt_η).ne'
            have hη_pred := pred_add_one_of_not_isSuccLimit_ord hη0 hηlim
            have hη_pred_lt : Ordinal.pred η < η :=
              (lt_add_of_pos_right (Ordinal.pred η) zero_lt_one).trans_eq hη_pred
            have hγ₀_le_pred : γ₀ ≤ Ordinal.pred η := by
              rw [← hη_pred, ← Order.succ_eq_add_one] at hγ₀_lt_η
              exact Order.lt_succ_iff.mp hγ₀_lt_η
            change Ordinal.omega0 ^ γ₀ ≤ Ordinal.ksFundSeq (Ordinal.omega0 ^ η) 1
            rw [← hη_pred,
              Ordinal.ksFundSeq_opow_succ ((hη_pred_lt.trans hη_lt_γ).trans hγ_eps) 1,
              Nat.cast_one, mul_one]
            exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hγ₀_le_pred
        · calc Ordinal.omega0 ^ γ₀ ≤ Ordinal.omega0 ^ η :=
              (Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone hγ₀_le_η
            _ ≤ Ordinal.shortCNFBase β' := omega0_opow_log_le_shortCNFBase_of_lt hβ'_pos hpow_lt
            _ ≤ Ordinal.ksFundSeq β' 1 := shortCNFBase_le_ksFundSeq hβ'_eps 1
      · have hγ_pred := pred_add_one_of_not_isSuccLimit_ord hγ0 hγlim
        set δ := Ordinal.pred γ
        have hδ_lt : δ < γ := (lt_add_of_pos_right δ zero_lt_one).trans_eq hγ_pred
        have hδ_eps : δ < Ordinal.epsilon 0 := hδ_lt.trans hγ_eps
        have hpow_δ_eps := Ordinal.omega0_opow_lt_epsilon0 hδ_eps
        rw [← hγ_pred, Ordinal.ksFundSeq_opow_succ hδ_eps m] at h1' ⊢
        set q := β' / Ordinal.omega0 ^ δ
        set r := β' % Ordinal.omega0 ^ δ
        have hdiv_mod := Ordinal.div_add_mod β' (Ordinal.omega0 ^ δ)
        have hr_lt := Ordinal.mod_lt β' (Ordinal.opow_ne_zero δ Ordinal.omega0_ne_zero)
        have hq_lt_ω : q < Ordinal.omega0 := by
          by_contra! hle
          have hpow_le : (Ordinal.omega0 : Ordinal.{0}) ^ γ ≤ Ordinal.omega0 ^ δ * q := by
            calc Ordinal.omega0 ^ γ = Ordinal.omega0 ^ (δ + 1) := by rw [hγ_pred]
              _ = Ordinal.omega0 ^ δ * Ordinal.omega0 := Ordinal.opow_add_one _ _
              _ ≤ Ordinal.omega0 ^ δ * q :=
                  (Ordinal.isNormal_mul_right (Ordinal.opow_pos δ Ordinal.omega0_pos)).monotone hle
          exact h2'.not_ge (hpow_le.trans (le_self_add.trans hdiv_mod.le))
        obtain ⟨c, hc⟩ := Ordinal.lt_omega0.mp hq_lt_ω
        have hβ'_decomp : Ordinal.omega0 ^ δ * (Nat.cast c : Ordinal.{0}) + r = β' := by
          rwa [← hc]
        have hm_le_c : m ≤ c := by
          by_contra! hcm
          have hc_le : (Nat.cast c : Ordinal.{0}) + 1 ≤ (Nat.cast m : Ordinal.{0}) := by
            exact_mod_cast Nat.succ_le_of_lt hcm
          have hβ'_le : β' < Ordinal.omega0 ^ δ * (Nat.cast m : Ordinal.{0}) := by
            calc β' = Ordinal.omega0 ^ δ * (Nat.cast c : Ordinal.{0}) + r := hβ'_decomp.symm
              _ < Ordinal.omega0 ^ δ * (Nat.cast c : Ordinal.{0}) + Ordinal.omega0 ^ δ :=
                  (isNormal_add_right _).strictMono hr_lt
              _ = Ordinal.omega0 ^ δ * ((Nat.cast c : Ordinal.{0}) + 1) := (mul_add_one _ _).symm
              _ ≤ Ordinal.omega0 ^ δ * (Nat.cast m : Ordinal.{0}) :=
                  (Ordinal.isNormal_mul_right (Ordinal.opow_pos δ Ordinal.omega0_pos)).monotone
                    hc_le
          exact h1'.not_ge hβ'_le.le
        rcases eq_or_ne r 0 with hr0 | hr0
        · rw [hr0, add_zero] at hβ'_decomp
          have hm_lt_c : m < c := by
            by_contra! hcm
            have hβ'_le : β' ≤ Ordinal.omega0 ^ δ * (Nat.cast m : Ordinal.{0}) := by
              rw [← hβ'_decomp]
              exact (Ordinal.isNormal_mul_right (Ordinal.opow_pos δ Ordinal.omega0_pos)).monotone
                (Nat.cast_le.mpr hcm)
            exact h1'.not_ge hβ'_le
          have hβ'_split : β' =
              Ordinal.omega0 ^ δ * (Nat.cast (c - 1) : Ordinal.{0}) + Ordinal.omega0 ^ δ := by
            rw [← hβ'_decomp, ← mul_add_one, ← Nat.cast_succ, Nat.succ_eq_add_one,
              Nat.sub_add_cancel (hm.trans hm_lt_c.le)]
          have hsep_c : Ordinal.CNFSeparated
              (Ordinal.omega0 ^ δ * (Nat.cast (c - 1) : Ordinal.{0})) (Ordinal.omega0 ^ δ) := by
            rw [Ordinal.cnfSeparated_opow_right_iff]
            rcases eq_or_ne (c - 1) 0 with hc1 | hc1
            · left; simp [hc1]
            · right; intro e he
              rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hc1,
                Finset.mem_singleton] at he
              exact he.ge
          rw [hβ'_split, Ordinal.ksFundSeq_of_cnfSeparated
            (le_self_add.trans_lt (hβ'_split ▸ hβ'_eps)) hpow_δ_eps hsep_c
            (Ordinal.opow_pos δ Ordinal.omega0_pos) 1]
          exact ((Ordinal.isNormal_mul_right (Ordinal.opow_pos δ Ordinal.omega0_pos)).monotone
            (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hm_lt_c))).trans le_self_add
        · have hsep_r : Ordinal.CNFSeparated
              (Ordinal.omega0 ^ δ * (Nat.cast c : Ordinal.{0})) r := by
            rcases eq_or_ne c 0 with rfl | hc0
            · simp
            · right; right; intro e₁ he₁ e₂ he₂
              rw [Ordinal.cnfCoeff_omega0_opow_mul_natCast, Finsupp.support_single _ hc0,
                Finset.mem_singleton] at he₁
              subst he₁; exact (Ordinal.mem_support_cnfCoeff_lt_of_lt_opow hr_lt he₂).le
          rw [← hβ'_decomp, Ordinal.ksFundSeq_of_cnfSeparated
            (le_self_add.trans_lt (hβ'_decomp.symm ▸ hβ'_eps)) (hr_lt.trans hpow_δ_eps)
            hsep_r (pos_iff_ne_zero.mpr hr0) 1]
          exact ((Ordinal.isNormal_mul_right (Ordinal.opow_pos δ Ordinal.omega0_pos)).monotone
            (Nat.cast_le.mpr hm_le_c)).trans le_self_add
    · have hα_pred := pred_add_one_of_not_isSuccLimit_ord hα0.ne' hlim
      have hα_pred_lt : Ordinal.pred α < α :=
        (lt_add_of_pos_right (Ordinal.pred α) zero_lt_one).trans_eq hα_pred
      have hks_eq : Ordinal.ksFundSeq α m = Ordinal.pred α := by
        conv_lhs => rw [← hα_pred]; exact Ordinal.ksFundSeq_add_one (hα_pred_lt.trans hα) m
      rw [hks_eq] at h1; rw [← hα_pred, ← Order.succ_eq_add_one] at h2
      exact False.elim ((Order.lt_succ_iff.mp h2).not_gt h1)

private lemma le_schmitzFundSeq_add_one {o : Ordinal.{0}} (ho : o < Ordinal.epsilon 0) (k : ℕ) :
    o ≤ Computability.schmitzFundSeq (o + 1) k := by
  have h1 : (1 : Ordinal.{0}) ≠ 0 := one_ne_zero
  have hle : (1 : Ordinal.{0}) ≤ Ordinal.omega0 ^ (0 : Ordinal.{0}) := by rw [opow_zero]
  have hmod : o % Ordinal.omega0 ^ (0 : Ordinal.{0}) = 0 := by rw [opow_zero, Ordinal.mod_one]
  have h1_eps : (1 : Ordinal.{0}) < Ordinal.epsilon 0 :=
    Ordinal.one_lt_omega0.trans (Ordinal.omega0_lt_epsilon 0)
  rw [Computability.schmitzFundSeq_add h1 hle hmod ho h1_eps k]
  exact le_self_add

/-- **Bachmann property below $\varepsilon_0$**: for every ordinal $\alpha < \varepsilon_0$ and
every $n \in \mathbb{N}$, if $\alpha[n] < \beta < \alpha$, then $\alpha[n] \le \beta[0]$. -/
theorem fundamentalSeq_epsilon0_bachmannProperty {α β : Ordinal.{0}} {n : ℕ}
    (hα : α < Ordinal.epsilon 0) (h1 : Computability.schmitzFundSeq α n < β) (h2 : β < α) :
    Computability.schmitzFundSeq α n ≤ Computability.schmitzFundSeq β 0 := by
  have hβ : β < Ordinal.epsilon 0 := h2.trans hα
  by_cases hαlim : Order.IsSuccLimit α
  · have h1' : Ordinal.ksFundSeq α (n + 1) < β := by
      rwa [ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit hα hαlim n]
    rw [← ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit hα hαlim n]
    by_cases hβlim : Order.IsSuccLimit β
    · rw [← ksFundSeq_succ_eq_schmitzFundSeq_of_isSuccLimit hβ hβlim 0]
      exact ksFundSeq_bachmannProperty hα (Nat.succ_pos n) h1' h2
    · have hβ0 : β ≠ 0 := (lt_of_le_of_lt (zero_le (a := _)) h1').ne'
      have hβ_pred := pred_add_one_of_not_isSuccLimit_ord hβ0 hβlim
      have hβ_pred_lt : Ordinal.pred β < β :=
        (lt_add_of_pos_right (Ordinal.pred β) zero_lt_one).trans_eq hβ_pred
      have hle_pred : Ordinal.ksFundSeq α (n + 1) ≤ Ordinal.pred β := by
        rw [← hβ_pred, ← Order.succ_eq_add_one] at h1'
        exact Order.lt_succ_iff.mp h1'
      refine hle_pred.trans ?_
      conv_rhs => rw [← hβ_pred]
      exact le_schmitzFundSeq_add_one (hβ_pred_lt.trans hβ) 0
  · have hα0 : α ≠ 0 := (lt_of_le_of_lt (zero_le (a := _)) (h1.trans h2)).ne'
    have hα_pred := pred_add_one_of_not_isSuccLimit_ord hα0 hαlim
    have hα_pred_lt : Ordinal.pred α < α :=
      (lt_add_of_pos_right (Ordinal.pred α) zero_lt_one).trans_eq hα_pred
    have hle_sch : Ordinal.pred α ≤ Computability.schmitzFundSeq α n := by
      conv_rhs => rw [← hα_pred]
      exact le_schmitzFundSeq_add_one (hα_pred_lt.trans hα) n
    have hlt_β : Ordinal.pred α < β := hle_sch.trans_lt h1
    rw [← hα_pred, ← Order.succ_eq_add_one] at h2
    exact False.elim ((Order.lt_succ_iff.mp h2).not_gt hlt_β)

end FundamentalSequences

/-! ### Section 2: Löb--Wainer Fast-Growing Hierarchy and Primitive Recursive Majorization -/

section FastGrowingDomination

private lemma le_iterate_of_lt {f : ℕ → ℕ} (hlt : ∀ x, x < f x) (k x : ℕ) : x ≤ f^[k] x := by
  induction k with
  | zero => exact le_rfl
  | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans (hlt _).le

private lemma iterate_mono_steps {f : ℕ → ℕ} (hsm : StrictMono f) (hlt : ∀ x, x < f x)
    {a b : ℕ} (hab : a ≤ b) (x : ℕ) : f^[a] x ≤ f^[b] x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Function.iterate_add_apply]
  exact (hsm.iterate a).monotone (le_iterate_of_lt hlt d x)

private lemma fastGrowingHierarchy_iterate_mono_steps {α : Ordinal.{0}}
    (hα : α < Ordinal.epsilon 0) {a b : ℕ} (hab : a ≤ b) (x : ℕ) :
    (Computability.fastGrowingHierarchy α)^[a] x ≤
      (Computability.fastGrowingHierarchy α)^[b] x :=
  iterate_mono_steps (Computability.strictMono_fastGrowingHierarchy hα)
    (Computability.lt_fastGrowingHierarchy hα) hab x

/-- Stepwise level monotonicity: $F_k(n) \le F_{k+1}(n)$ for all $k, n \in \mathbb{N}$. -/
theorem fastGrowingHierarchy_le_succ_level (k n : ℕ) :
    Computability.fastGrowingHierarchy (k : Ordinal.{0}) n ≤
      Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}) n := by
  have hk1 : ((k + 1 : ℕ) : Ordinal.{0}) < Ordinal.epsilon 0 :=
    (Ordinal.natCast_lt_omega0 (k + 1)).trans (Ordinal.omega0_lt_epsilon 0)
  have hpt : Computability.PointwiseOrdLt n (k : Ordinal.{0}) ((k + 1 : ℕ) : Ordinal.{0}) := by
    rw [Nat.cast_succ]; exact Computability.PointwiseOrdLt.succ (k : Ordinal.{0})
  exact hpt.fastGrowingHierarchy_le hk1

/-- Level monotonicity of finite fast-growing levels: $m \le k \implies F_m(n) \le F_k(n)$. -/
theorem fastGrowingHierarchy_le_of_le_level {m k : ℕ} (hmk : m ≤ k) (n : ℕ) :
    Computability.fastGrowingHierarchy (m : Ordinal.{0}) n ≤
      Computability.fastGrowingHierarchy (k : Ordinal.{0}) n := by
  induction hmk with
  | refl => exact le_rfl
  | @step r _ ih => exact ih.trans (fastGrowingHierarchy_le_succ_level r n)

/-- Strict level growth at every positive argument: $F_k(n) < F_{k+1}(n)$ for $n \ge 1$. -/
theorem fastGrowingHierarchy_lt_succ_level {k n : ℕ} (hn : 1 ≤ n) :
    Computability.fastGrowingHierarchy (k : Ordinal.{0}) n <
      Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}) n := by
  have hk : (k : Ordinal.{0}) < Ordinal.epsilon 0 :=
    (Ordinal.natCast_lt_omega0 k).trans (Ordinal.omega0_lt_epsilon 0)
  have h1 : Computability.fastGrowingHierarchy (k : Ordinal.{0}) n <
      (Computability.fastGrowingHierarchy (k : Ordinal.{0}))^[2] n := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact Computability.strictMono_fastGrowingHierarchy hk
      (Computability.lt_fastGrowingHierarchy hk n)
  have h2 : (Computability.fastGrowingHierarchy (k : Ordinal.{0}))^[2] n ≤
      Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}) n := by
    rw [Nat.cast_succ, Computability.fastGrowingHierarchy_add_one]
    exact fastGrowingHierarchy_iterate_mono_steps hk (by omega) n
  exact h1.trans_le h2

/-- Self-composition bound $F_k(F_k(n)) \le F_{k+1}(n)$ for $n \ge 1$. -/
theorem fastGrowingHierarchy_comp_le_succ {k n : ℕ} (hn : 1 ≤ n) :
    Computability.fastGrowingHierarchy (k : Ordinal.{0})
        (Computability.fastGrowingHierarchy (k : Ordinal.{0}) n) ≤
      Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}) n := by
  have hk : (k : Ordinal.{0}) < Ordinal.epsilon 0 :=
    (Ordinal.natCast_lt_omega0 k).trans (Ordinal.omega0_lt_epsilon 0)
  rw [Nat.cast_succ, Computability.fastGrowingHierarchy_add_one]
  calc Computability.fastGrowingHierarchy (k : Ordinal.{0})
          (Computability.fastGrowingHierarchy (k : Ordinal.{0}) n)
      = (Computability.fastGrowingHierarchy (k : Ordinal.{0}))^[2] n := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
    _ ≤ (Computability.fastGrowingHierarchy (k : Ordinal.{0}))^[n + 1] n :=
          fastGrowingHierarchy_iterate_mono_steps hk (by omega) n

/-- Eventual strict domination along the fast-growing hierarchy below $\varepsilon_0$: if
$\beta < \alpha < \varepsilon_0$, then $\exists N \in \mathbb{N},\, \forall n \ge N,\,
F_\beta(n) < F_\alpha(n)$. -/
theorem fastGrowingHierarchy_eventually_lt {β α : Ordinal.{0}}
    (hβα : β < α) (hα : α < Ordinal.epsilon 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Computability.fastGrowingHierarchy β n < Computability.fastGrowingHierarchy α n := by
  have hβ_eps : β < Ordinal.epsilon 0 := hβα.trans hα
  refine ⟨max (Ordinal.ksPsn (β + 1)) 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hstep := Ordinal.ksStep_of_le_of_ksPsn_lt (Order.add_one_le_iff.mpr hβα) hα
    (Nat.lt_succ_of_le ((le_max_left _ _).trans hn))
  have hβ1_le_α : Computability.fastGrowingHierarchy (β + 1) n ≤
      Computability.fastGrowingHierarchy α n := by
    rcases (ksStep_succ_iff_eq_or_pointwiseOrdLt hα n).mp hstep with rfl | hpt
    · exact le_rfl
    · exact hpt.fastGrowingHierarchy_le hα
  have hβ_lt_β1 : Computability.fastGrowingHierarchy β n <
      Computability.fastGrowingHierarchy (β + 1) n := by
    rw [Computability.fastGrowingHierarchy_add_one]
    calc Computability.fastGrowingHierarchy β n
        < Computability.fastGrowingHierarchy β (Computability.fastGrowingHierarchy β n) :=
          Computability.strictMono_fastGrowingHierarchy hβ_eps
            (Computability.lt_fastGrowingHierarchy hβ_eps n)
      _ = (Computability.fastGrowingHierarchy β)^[2] n := by
          rw [Function.iterate_succ_apply', Function.iterate_one]
      _ ≤ (Computability.fastGrowingHierarchy β)^[n + 1] n :=
          fastGrowingHierarchy_iterate_mono_steps hβ_eps (by omega) n
  exact hβ_lt_β1.trans_le hβ1_le_α

private lemma nat_pair_le_sq_succ (a b : ℕ) : Nat.pair a b ≤ (max a b + 1) ^ 2 := by
  have ha := le_max_left a b
  have hb := le_max_right a b
  rw [Nat.pair]
  split_ifs <;> nlinarith

private lemma sq_add_one_le_fastGrowing_two (u : ℕ) :
    u ^ 2 + 1 ≤ Computability.fastGrowingHierarchy 2 u := by
  rw [Computability.fastGrowingHierarchy_two]
  have hpow : u + 2 ≤ 2 ^ (u + 1) := by
    induction u with
    | zero => decide
    | succ m ih => rw [pow_succ']; omega
  have hmul : (u + 1) * (u + 2) ≤ (u + 1) * 2 ^ (u + 1) := Nat.mul_le_mul_left (u + 1) hpow
  have hsq : u ^ 2 + 2 ≤ (u + 1) * (u + 2) := by nlinarith
  have hfin : u ^ 2 + 2 ≤ 2 ^ (u + 1) * (u + 1) :=
    (hsq.trans hmul).trans (Nat.mul_comm _ _).le
  omega

private lemma six_le_fastGrowing_two_succ (x : ℕ) :
    6 ≤ Computability.fastGrowingHierarchy 2 (x + 1) := by
  rw [Computability.fastGrowingHierarchy_two]
  have hpow : 4 ≤ 2 ^ (x + 1 + 1) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  have hmul : 4 * 2 ≤ 2 ^ (x + 1 + 1) * (x + 1 + 1) := Nat.mul_le_mul hpow (by omega)
  omega

private lemma le_fastGrowing_of_le_two {k u : ℕ} (hk : 2 ≤ k) :
    Computability.fastGrowingHierarchy 2 u ≤
      Computability.fastGrowingHierarchy (k : Ordinal.{0}) u := by
  rw [← show ((2 : ℕ) : Ordinal.{0}) = (2 : Ordinal.{0}) from by norm_num]
  exact fastGrowingHierarchy_le_of_le_level hk u

/-- Every primitive recursive function $g : \mathbb{N} \to \mathbb{N}$ is strictly bounded on all
$x \in \mathbb{N}$ by $F_k(x + 1)$ for some finite index $k \in \mathbb{N}$. -/
theorem fastGrowingHierarchy_primrec_bound {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    ∃ k : ℕ, ∀ x : ℕ, g x < Computability.fastGrowingHierarchy (k : Ordinal.{0}) (x + 1) := by
  induction hg with
  | zero =>
    exact ⟨0, fun x ↦ by
      rw [Nat.cast_zero, Computability.fastGrowingHierarchy_zero]; dsimp only; omega⟩
  | succ =>
    exact ⟨0, fun x ↦ by rw [Nat.cast_zero, Computability.fastGrowingHierarchy_zero]; omega⟩
  | left =>
    exact ⟨0, fun x ↦ by
      rw [Nat.cast_zero, Computability.fastGrowingHierarchy_zero]
      exact (Nat.unpair_left_le x).trans_lt (by omega)⟩
  | right =>
    exact ⟨0, fun x ↦ by
      rw [Nat.cast_zero, Computability.fastGrowingHierarchy_zero]
      exact (Nat.unpair_right_le x).trans_lt (by omega)⟩
  | @pair f h _ _ ihf ihh =>
    obtain ⟨k₁, hk₁⟩ := ihf
    obtain ⟨k₂, hk₂⟩ := ihh
    let k := max (max k₁ k₂) 2
    refine ⟨k + 2, fun x ↦ ?_⟩
    have hf := (hk₁ x).trans_le
      (fastGrowingHierarchy_le_of_le_level ((le_max_left k₁ k₂).trans (le_max_left _ 2)) (x + 1))
    have hh := (hk₂ x).trans_le
      (fastGrowingHierarchy_le_of_le_level ((le_max_right k₁ k₂).trans (le_max_left _ 2)) (x + 1))
    let y := Computability.fastGrowingHierarchy (k : Ordinal.{0}) (x + 1)
    have hpair_lt : Nat.pair (f x) (h x) < Computability.fastGrowingHierarchy (k : Ordinal.{0}) y :=
      calc Nat.pair (f x) (h x) ≤ (max (f x) (h x) + 1) ^ 2 := nat_pair_le_sq_succ _ _
        _ ≤ y ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_of_lt (max_lt hf hh)) 2
        _ < y ^ 2 + 1 := Nat.lt_succ_self _
        _ ≤ Computability.fastGrowingHierarchy 2 y := sq_add_one_le_fastGrowing_two y
        _ ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0}) y :=
            le_fastGrowing_of_le_two (le_max_right _ 2)
    exact lt_trans hpair_lt
      ((fastGrowingHierarchy_comp_le_succ (by omega : 1 ≤ x + 1)).trans_lt
        (fastGrowingHierarchy_lt_succ_level (by omega : 1 ≤ x + 1)))
  | @comp f h _ _ ihf ihh =>
    obtain ⟨k₁, hk₁⟩ := ihf
    obtain ⟨k₂, hk₂⟩ := ihh
    let k := max k₁ k₂
    refine ⟨k + 1, fun x ↦ ?_⟩
    have hk_eps : (k : Ordinal.{0}) < Ordinal.epsilon 0 :=
      (Ordinal.natCast_lt_omega0 k).trans (Ordinal.omega0_lt_epsilon 0)
    have hh_le : h x + 1 ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0}) (x + 1) :=
      Nat.succ_le_of_lt
        ((hk₂ x).trans_le (fastGrowingHierarchy_le_of_le_level (le_max_right k₁ k₂) (x + 1)))
    calc f (h x) < Computability.fastGrowingHierarchy (k₁ : Ordinal.{0}) (h x + 1) := hk₁ (h x)
      _ ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0}) (h x + 1) :=
          fastGrowingHierarchy_le_of_le_level (le_max_left _ _) _
      _ ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0})
            (Computability.fastGrowingHierarchy (k : Ordinal.{0}) (x + 1)) :=
          (Computability.strictMono_fastGrowingHierarchy hk_eps).monotone hh_le
      _ ≤ Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}) (x + 1) :=
          fastGrowingHierarchy_comp_le_succ (by omega : 1 ≤ x + 1)
  | @prec f h _ _ ihf ihh =>
    obtain ⟨k₁, hk₁⟩ := ihf
    obtain ⟨k₂, hk₂⟩ := ihh
    let k := max (max k₁ k₂) 2
    refine ⟨k + 2, fun x ↦ ?_⟩
    have hk_eps : (k : Ordinal.{0}) < Ordinal.epsilon 0 :=
      (Ordinal.natCast_lt_omega0 k).trans (Ordinal.omega0_lt_epsilon 0)
    have hk1_eps : ((k + 1 : ℕ) : Ordinal.{0}) < Ordinal.epsilon 0 :=
      (Ordinal.natCast_lt_omega0 (k + 1)).trans (Ordinal.omega0_lt_epsilon 0)
    set z := x.unpair.1
    set m := x.unpair.2
    have hz_le := Nat.unpair_left_le x
    have hm_le := Nat.unpair_right_le x
    let a : ℕ → ℕ := fun r ↦ r.rec (f z) fun q IH ↦ h (Nat.pair z (Nat.pair q IH))
    have ha_bound : ∀ r : ℕ, r ≤ x →
        a r < (Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}))^[r + 1] (x + 1) := by
      intro r hr
      induction r with
      | zero =>
        simp only [a, Nat.rec_zero, Nat.zero_add, Function.iterate_one]
        have hf_lt : f z < Computability.fastGrowingHierarchy (k : Ordinal.{0}) (z + 1) :=
          (hk₁ z).trans_le (fastGrowingHierarchy_le_of_le_level
            ((le_max_left k₁ k₂).trans (le_max_left (max k₁ k₂) 2)) (z + 1))
        have hmono_z :=
          (Computability.strictMono_fastGrowingHierarchy hk_eps).monotone (Nat.succ_le_succ hz_le)
        exact (hf_lt.trans_le hmono_z).trans
          (fastGrowingHierarchy_lt_succ_level (by omega : 1 ≤ x + 1))
      | succ q ihq =>
        set B := (Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}))^[q + 1] (x + 1)
        have hB6 : 6 ≤ B := (six_le_fastGrowing_two_succ x).trans
          ((le_fastGrowing_of_le_two ((le_max_right _ 2).trans (Nat.le_succ k))).trans
            (fastGrowingHierarchy_iterate_mono_steps hk1_eps (by omega : 1 ≤ q + 1) (x + 1)))
        have hx1_le_B : x + 1 ≤ B :=
          le_iterate_of_lt (Computability.lt_fastGrowingHierarchy hk1_eps) (q + 1) (x + 1)
        have haq_lt_B := ihq (by omega)
        have hpair1 : Nat.pair q (a q) ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0}) B :=
          calc Nat.pair q (a q) ≤ (max q (a q) + 1) ^ 2 := nat_pair_le_sq_succ _ _
            _ ≤ B ^ 2 := Nat.pow_le_pow_left (by omega) 2
            _ ≤ B ^ 2 + 1 := Nat.le_succ _
            _ ≤ Computability.fastGrowingHierarchy 2 B := sq_add_one_le_fastGrowing_two B
            _ ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0}) B :=
                le_fastGrowing_of_le_two (le_max_right _ 2)
        set FkB := Computability.fastGrowingHierarchy (k : Ordinal.{0}) B
        have hB_lt_FkB := Computability.lt_fastGrowingHierarchy hk_eps B
        have hFkB_lt_FFkB := Computability.lt_fastGrowingHierarchy hk_eps FkB
        have hpair2 : Nat.pair z (Nat.pair q (a q)) + 1 ≤
            Computability.fastGrowingHierarchy (k : Ordinal.{0})
              (Computability.fastGrowingHierarchy (k : Ordinal.{0}) FkB) := by
          set u := Computability.fastGrowingHierarchy (k : Ordinal.{0}) FkB
          have hmax_le : max z (Nat.pair q (a q)) + 1 ≤ u :=
            (Nat.succ_le_succ (max_le (by omega) hpair1)).trans hFkB_lt_FFkB
          calc Nat.pair z (Nat.pair q (a q)) + 1
              ≤ (max z (Nat.pair q (a q)) + 1) ^ 2 + 1 := Nat.succ_le_succ (nat_pair_le_sq_succ _ _)
            _ ≤ u ^ 2 + 1 := Nat.succ_le_succ (Nat.pow_le_pow_left hmax_le 2)
            _ ≤ Computability.fastGrowingHierarchy 2 u := sq_add_one_le_fastGrowing_two u
            _ ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0}) u :=
                le_fastGrowing_of_le_two (le_max_right _ 2)
        have ha_succ : a (q + 1) < (Computability.fastGrowingHierarchy (k : Ordinal.{0}))^[4] B :=
          calc a (q + 1) = h (Nat.pair z (Nat.pair q (a q))) := rfl
            _ < Computability.fastGrowingHierarchy (k₂ : Ordinal.{0})
                  (Nat.pair z (Nat.pair q (a q)) + 1) := hk₂ _
            _ ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0})
                  (Nat.pair z (Nat.pair q (a q)) + 1) :=
                fastGrowingHierarchy_le_of_le_level ((le_max_right _ _).trans (le_max_left _ _)) _
            _ ≤ (Computability.fastGrowingHierarchy (k : Ordinal.{0}))^[4] B := by
                have h4 := (Computability.strictMono_fastGrowingHierarchy hk_eps).monotone hpair2
                rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                  Function.iterate_succ_apply', Function.iterate_one]
                exact h4
        have h4_le_B1 : (Computability.fastGrowingHierarchy (k : Ordinal.{0}))^[4] B ≤
            Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}) B := by
          rw [Nat.cast_succ, Computability.fastGrowingHierarchy_add_one]
          exact fastGrowingHierarchy_iterate_mono_steps hk_eps (by omega : 4 ≤ B + 1) B
        exact ha_succ.trans_le
          (h4_le_B1.trans_eq (Function.iterate_succ_apply' _ (q + 1) (x + 1)).symm)
    calc Nat.unpaired (fun z n ↦ n.rec (f z) fun r IH ↦ h (Nat.pair z (Nat.pair r IH))) x
        = a m := rfl
      _ < (Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}))^[m + 1] (x + 1) :=
          ha_bound m hm_le
      _ ≤ (Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}))^[x + 1] (x + 1) :=
          fastGrowingHierarchy_iterate_mono_steps hk1_eps (Nat.succ_le_succ hm_le) (x + 1)
      _ < (Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}))^[x + 2] (x + 1) := by
          conv_rhs => rw [show x + 2 = (x + 1) + 1 from rfl, Function.iterate_succ_apply']
          exact Computability.lt_fastGrowingHierarchy hk1_eps _
      _ = Computability.fastGrowingHierarchy ((k + 2 : ℕ) : Ordinal.{0}) (x + 1) := by
          rw [show ((k + 2 : ℕ) : Ordinal.{0}) = ((k + 1 : ℕ) : Ordinal.{0}) + 1 from by
              exact_mod_cast rfl, Computability.fastGrowingHierarchy_add_one]

/-- Evaluating $F_\omega(n) = F_{n+1}(n)$. -/
@[simp]
theorem fastGrowingHierarchy_omega0 (n : ℕ) :
    Computability.fastGrowingHierarchy Ordinal.omega0 n =
      Computability.fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}) n := by
  rw [Computability.fastGrowingHierarchy_limit Ordinal.isSuccLimit_omega0
    (Ordinal.omega0_lt_epsilon 0) n, Computability.schmitzFundSeq_omega]

/-- Every primitive recursive function $g : \mathbb{N} \to \mathbb{N}$ is eventually strictly
dominated by $F_\omega$. -/
theorem fastGrowingHierarchy_omega0_majorizes_primrec {g : ℕ → ℕ} (hg : Nat.Primrec g) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n < Computability.fastGrowingHierarchy Ordinal.omega0 n := by
  obtain ⟨k, hk⟩ := fastGrowingHierarchy_primrec_bound hg
  refine ⟨max k 1, fun n hn ↦ ?_⟩
  have hk_le_n : k ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hk_eps : (k : Ordinal.{0}) < Ordinal.epsilon 0 :=
    (Ordinal.natCast_lt_omega0 k).trans (Ordinal.omega0_lt_epsilon 0)
  calc g n < Computability.fastGrowingHierarchy (k : Ordinal.{0}) (n + 1) := hk n
    _ ≤ Computability.fastGrowingHierarchy (k : Ordinal.{0})
          (Computability.fastGrowingHierarchy (k : Ordinal.{0}) n) :=
        (Computability.strictMono_fastGrowingHierarchy hk_eps).monotone
          (Nat.succ_le_of_lt (Computability.lt_fastGrowingHierarchy hk_eps n))
    _ ≤ Computability.fastGrowingHierarchy ((k + 1 : ℕ) : Ordinal.{0}) n :=
        fastGrowingHierarchy_comp_le_succ hn1
    _ ≤ Computability.fastGrowingHierarchy ((n + 1 : ℕ) : Ordinal.{0}) n :=
        fastGrowingHierarchy_le_of_le_level (Nat.succ_le_succ hk_le_n) n
    _ = Computability.fastGrowingHierarchy Ordinal.omega0 n :=
        (fastGrowingHierarchy_omega0 n).symm

/-- **Löb--Wainer fast-growing hierarchy theorem**: for all $\alpha < \varepsilon_0$, $F_\alpha$ is
strictly monotone; for $\beta < \alpha < \varepsilon_0$, $F_\alpha$ eventually strictly dominates
$F_\beta$; and $F_\omega$ eventually strictly dominates every primitive recursive function. -/
theorem wainerFastGrowing_strictMonotone_majorizesPR :
    (∀ α : Ordinal.{0}, α < Ordinal.epsilon 0 →
      StrictMono (Computability.fastGrowingHierarchy α)) ∧
    (∀ β α : Ordinal.{0}, β < α → α < Ordinal.epsilon 0 →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        Computability.fastGrowingHierarchy β n < Computability.fastGrowingHierarchy α n) ∧
    (∀ g : ℕ → ℕ, Nat.Primrec g →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n < Computability.fastGrowingHierarchy Ordinal.omega0 n) :=
  ⟨fun _ hα ↦ Computability.strictMono_fastGrowingHierarchy hα,
   fun _ _ hβα hα ↦ fastGrowingHierarchy_eventually_lt hβα hα,
   fun _ hg ↦ fastGrowingHierarchy_omega0_majorizes_primrec hg⟩

/-- Non-vacuity witness for concrete fast-growing hierarchy values at levels $0, 1, 2, \omega$. -/
theorem fastGrowingHierarchy_concrete_witness :
    Computability.fastGrowingHierarchy 0 3 = 4 ∧
      Computability.fastGrowingHierarchy 1 3 = 7 ∧
      Computability.fastGrowingHierarchy 2 3 = 63 ∧
      Computability.fastGrowingHierarchy Ordinal.omega0 0 = 1 ∧
      Computability.fastGrowingHierarchy Ordinal.omega0 1 = 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [Computability.fastGrowingHierarchy_one]
  · rw [Computability.fastGrowingHierarchy_two]; norm_num
  · simp [Computability.fastGrowingHierarchy_one]
  · simp [Computability.fastGrowingHierarchy_two]

end FastGrowingDomination

/-! ### Section 3: Kirby--Paris Hydra Game and $\varepsilon_0$-Termination -/

section KirbyParisHydra

/-- Finite rooted unordered tree modeling a Kirby--Paris hydra: `.node cs` has child sub-hydras
`cs : List HydraTree`, and `.node []` is the bare stump (or a leaf head when non-root). -/
inductive HydraTree : Type where
  | node (children : List HydraTree) : HydraTree
  deriving Inhabited

/-- Extensionality for `HydraTree`. -/
@[ext]
theorem HydraTree.ext {H₁ H₂ : HydraTree} :
    (match H₁ with | .node cs => cs) = (match H₂ with | .node cs => cs) → H₁ = H₂ := by
  cases H₁; cases H₂
  intro h; simp only at h; subst h; rfl

private def hydraTreeDecEq : (a b : HydraTree) → Decidable (a = b)
  | .node cs₁, .node cs₂ =>
    let rec listDecEq : (l₁ l₂ : List HydraTree) → Decidable (l₁ = l₂)
      | [], [] => isTrue rfl
      | [], _ :: _ => isFalse (by intro h; cases h)
      | _ :: _, [] => isFalse (by intro h; cases h)
      | a :: as, b :: bs =>
        match hydraTreeDecEq a b, listDecEq as bs with
        | isTrue ha, isTrue has => isTrue (by rw [ha, has])
        | isFalse ha, _ => isFalse (by intro h; cases h; exact ha rfl)
        | _, isFalse has => isFalse (by intro h; cases h; exact has rfl)
    match listDecEq cs₁ cs₂ with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (by intro heq; cases heq; exact h rfl)

/-- Decidable equality on `HydraTree`. -/
def HydraTree.decEq : (a b : HydraTree) → Decidable (a = b) := hydraTreeDecEq

instance : DecidableEq HydraTree := HydraTree.decEq

/-- The children list of a hydra node. -/
@[expose]
def HydraTree.children : HydraTree → List HydraTree
  | .node cs => cs

@[simp]
theorem HydraTree.children_node (cs : List HydraTree) : (HydraTree.node cs).children = cs := rfl

/-- The defeated stump `.node []` (having zero heads). -/
@[expose]
def HydraTree.stump : HydraTree := .node []

theorem HydraTree.stump_def : HydraTree.stump = HydraTree.node [] := rfl

/-- Predicate characterizing the stump (defeated hydra). -/
@[expose]
def HydraTree.IsStump (H : HydraTree) : Prop := H = HydraTree.stump

theorem HydraTree.isStump_def (H : HydraTree) : H.IsStump ↔ H = HydraTree.stump := Iff.rfl

theorem HydraTree.isStump_stump : HydraTree.stump.IsStump := rfl

@[simp]
theorem HydraTree.isStump_node_iff (cs : List HydraTree) :
    (HydraTree.node cs).IsStump ↔ cs = [] := by
  simp [HydraTree.IsStump, HydraTree.stump]

instance (H : HydraTree) : Decidable H.IsStump :=
  decidable_of_iff (H = HydraTree.stump) Iff.rfl

/-- Total leaf count of a list of child sub-hydras. -/
@[expose]
def hydraSubtreeLeaves : List HydraTree → ℕ
  | [] => 0
  | .node [] :: cs => 1 + hydraSubtreeLeaves cs
  | .node (d :: ds) :: cs => hydraSubtreeLeaves (d :: ds) + hydraSubtreeLeaves cs

@[simp]
theorem hydraSubtreeLeaves_nil : hydraSubtreeLeaves [] = 0 := by rw [hydraSubtreeLeaves]

@[simp]
theorem hydraSubtreeLeaves_cons_leaf (cs : List HydraTree) :
    hydraSubtreeLeaves (HydraTree.node [] :: cs) = 1 + hydraSubtreeLeaves cs := by
  rw [hydraSubtreeLeaves]

@[simp]
theorem hydraSubtreeLeaves_cons_node (d : HydraTree) (ds cs : List HydraTree) :
    hydraSubtreeLeaves (HydraTree.node (d :: ds) :: cs) =
      hydraSubtreeLeaves (d :: ds) + hydraSubtreeLeaves cs := by
  rw [hydraSubtreeLeaves]

/-- Number of heads (leaves strictly below the root) in a hydra tree. -/
@[expose]
def HydraTree.headCount : HydraTree → ℕ
  | .node cs => hydraSubtreeLeaves cs

theorem HydraTree.headCount_def (H : HydraTree) :
    H.headCount = match H with | .node cs => hydraSubtreeLeaves cs := rfl

@[simp]
theorem HydraTree.headCount_node (cs : List HydraTree) :
    (HydraTree.node cs).headCount = hydraSubtreeLeaves cs := rfl

private lemma hydraSubtreeLeaves_pos_of_nonempty :
    ∀ {cs : List HydraTree}, cs ≠ [] → 0 < hydraSubtreeLeaves cs
  | [], h => (h rfl).elim
  | .node [] :: _, _ => by rw [hydraSubtreeLeaves_cons_leaf]; omega
  | .node (d :: ds') :: _, _ => by
    rw [hydraSubtreeLeaves_cons_node]
    have hds := hydraSubtreeLeaves_pos_of_nonempty (List.cons_ne_nil d ds')
    omega

@[simp]
theorem HydraTree.headCount_stump : HydraTree.stump.headCount = 0 := by
  simp [HydraTree.stump_def]

@[simp]
theorem HydraTree.headCount_eq_zero_iff {H : HydraTree} : H.headCount = 0 ↔ H.IsStump := by
  rcases H with ⟨_ | ⟨c, cs'⟩⟩
  · simp [HydraTree.isStump_node_iff, HydraTree.headCount_node]
  · rw [HydraTree.isStump_node_iff, HydraTree.headCount_node]
    have hpos := hydraSubtreeLeaves_pos_of_nonempty (List.cons_ne_nil c cs')
    simp only [List.cons_ne_nil, iff_false]; omega

/-- Maximum height over a list of child sub-hydras. -/
@[expose]
def listMaxDepth : List HydraTree → ℕ
  | [] => 0
  | .node ds :: cs => max (listMaxDepth ds + 1) (listMaxDepth cs)

/-- Height (maximum root-to-leaf distance) of a hydra tree. -/
@[expose]
def HydraTree.depth : HydraTree → ℕ
  | .node cs => listMaxDepth cs

theorem HydraTree.depth_def (H : HydraTree) :
    H.depth = match H with | .node cs => listMaxDepth cs := rfl

@[simp]
theorem HydraTree.depth_node (cs : List HydraTree) :
    (HydraTree.node cs).depth = listMaxDepth cs := rfl

@[simp]
theorem listMaxDepth_nil : listMaxDepth [] = 0 := by rw [listMaxDepth]

@[simp]
theorem listMaxDepth_cons (c : HydraTree) (cs : List HydraTree) :
    listMaxDepth (c :: cs) = max (c.depth + 1) (listMaxDepth cs) := by
  cases c with
  | node ds => rw [listMaxDepth, HydraTree.depth_node]

@[simp]
theorem HydraTree.depth_stump : HydraTree.stump.depth = 0 := by simp [HydraTree.stump_def]

/-- Structural induction principle for `HydraTree`. -/
theorem HydraTree.induction {P : HydraTree → Prop}
    (h : ∀ cs : List HydraTree, (∀ c ∈ cs, P c) → P (.node cs)) (H : HydraTree) : P H := by
  cases H with
  | node cs =>
    exact h cs fun c hc ↦
      have : sizeOf c < sizeOf (HydraTree.node cs) := by
        have hlt := List.sizeOf_lt_of_mem hc
        simp only [HydraTree.node.sizeOf_spec]; omega
      HydraTree.induction h c
termination_by sizeOf H

/-- Canonical ordinal assignment $o(H) < \varepsilon_0$ mapping `.node cs` to the Hessenberg
natural sum $\bigoplus_{c \in \mathrm{cs}} \omega^{o(c)}$. -/
noncomputable def HydraTree.toOrdinal : HydraTree → Ordinal.{0}
  | .node [] => 0
  | .node (c :: cs) =>
    Ordinal.nadd ((Ordinal.omega0 : Ordinal.{0}) ^ c.toOrdinal) (HydraTree.node cs).toOrdinal
termination_by H => sizeOf H

@[simp]
theorem HydraTree.toOrdinal_stump : HydraTree.stump.toOrdinal = 0 := by
  rw [HydraTree.stump_def, HydraTree.toOrdinal]

@[simp]
theorem HydraTree.toOrdinal_node (cs : List HydraTree) :
    (HydraTree.node cs).toOrdinal =
      Ordinal.naddList (cs.map fun c ↦ (Ordinal.omega0 : Ordinal.{0}) ^ c.toOrdinal) := by
  induction cs with
  | nil => simp [HydraTree.toOrdinal]
  | cons c cs ih => rw [HydraTree.toOrdinal, List.map_cons, Ordinal.naddList_cons, ih]

theorem HydraTree.toOrdinal_eq_zero_iff {H : HydraTree} : H.toOrdinal = 0 ↔ H.IsStump := by
  rcases H with ⟨_ | ⟨c, cs⟩⟩
  · simp [HydraTree.toOrdinal_node, HydraTree.isStump_node_iff]
  · simp only [HydraTree.toOrdinal_node, Ordinal.naddList_eq_zero_iff, HydraTree.isStump_node_iff,
      List.cons_ne_nil, iff_false]
    intro h
    exact (Ordinal.opow_ne_zero _ Ordinal.omega0_ne_zero)
      (h _ (List.mem_map.mpr ⟨c, List.mem_cons_self, rfl⟩))

private lemma naddList_lt_epsilon0_of_forall {ys : List Ordinal.{0}}
    (hy : ∀ α ∈ ys, α < Ordinal.epsilon 0) :
    Ordinal.naddList ys < Ordinal.epsilon 0 := by
  induction ys with
  | nil => simp [Ordinal.epsilon_pos 0]
  | cons a as ih =>
    rw [Ordinal.naddList_cons, ← Ordinal.omega0_opow_epsilon 0]
    exact Ordinal.nadd_lt_omega0_opow
      (by simpa [Ordinal.omega0_opow_epsilon] using hy a List.mem_cons_self)
      (by simpa [Ordinal.omega0_opow_epsilon] using ih fun x hx ↦ hy x (List.mem_cons_of_mem a hx))

/-- Every hydra tree has ordinal strictly below $\varepsilon_0$. -/
theorem HydraTree.toOrdinal_lt_epsilon0 (H : HydraTree) : H.toOrdinal < Ordinal.epsilon 0 := by
  induction H using HydraTree.induction with
  | h cs ih =>
    rw [HydraTree.toOrdinal_node]
    refine naddList_lt_epsilon0_of_forall fun α hα ↦ ?_
    rcases List.mem_map.mp hα with ⟨c, hc, rfl⟩
    exact Ordinal.omega0_opow_lt_epsilon0 (ih c hc)

/-- Deep-leaf chopping step inside a subtree (at depth $\ge 2$, so the chopped leaf's grandparent
already lies in or at the root of the given hydra), with `k` additional copies (i.e., `k + 1`
copies total) spawned at the grandparent. -/
inductive HydraSubChopStep (k : ℕ) : HydraTree → HydraTree → Prop where
  | here (pfx cp cs sfx : List HydraTree) :
      HydraSubChopStep k
        (.node (pfx ++ .node (cp ++ .node [] :: cs) :: sfx))
        (.node (pfx ++ List.replicate (k + 1) (.node (cp ++ cs)) ++ sfx))
  | there (pfx sfx : List HydraTree) {c c' : HydraTree} :
      HydraSubChopStep k c c' →
      HydraSubChopStep k (.node (pfx ++ c :: sfx)) (.node (pfx ++ c' :: sfx))

/-- Kirby--Paris single-head chopping step at growth parameter `k : ℕ`: chopping a depth-1 leaf
removes it, and chopping a deeper leaf removes it from its parent `p'` while replicating `p'`
into `k + 1` copies at `p`'s parent. -/
inductive HydraChopStep (k : ℕ) : HydraTree → HydraTree → Prop where
  | chopRootLeaf (pfx sfx : List HydraTree) :
      HydraChopStep k (.node (pfx ++ .node [] :: sfx)) (.node (pfx ++ sfx))
  | chopSubtree {H H' : HydraTree} :
      HydraSubChopStep k H H' → HydraChopStep k H H'

theorem HydraSubChopStep.not_isStump {k : ℕ} {H H' : HydraTree} (h : HydraSubChopStep k H H') :
    ¬ H.IsStump := by
  cases h <;> simp [HydraTree.isStump_node_iff]

theorem HydraChopStep.not_isStump {k : ℕ} {H H' : HydraTree} (h : HydraChopStep k H H') :
    ¬ H.IsStump := by
  cases h with
  | chopRootLeaf pfx sfx => simp [HydraTree.isStump_node_iff]
  | chopSubtree hsub => exact hsub.not_isStump

private lemma naddList_map_replicate_opow (m : ℕ) (γ : Ordinal.{0}) :
    Ordinal.naddList (List.replicate m ((Ordinal.omega0 : Ordinal.{0}) ^ γ)) =
      (Ordinal.omega0 : Ordinal.{0}) ^ γ * (Nat.cast m : Ordinal.{0}) := by
  induction m with
  | zero => simp
  | succ r ih =>
    have h1 : (Ordinal.omega0 : Ordinal.{0}) ^ γ =
        (Ordinal.omega0 : Ordinal.{0}) ^ γ * (Nat.cast 1 : Ordinal.{0}) := by simp
    rw [List.replicate_succ, Ordinal.naddList_cons, ih, Ordinal.nadd_comm]
    conv_lhs => arg 2; rw [h1]
    rw [Ordinal.nadd_omega0_opow_mul_natCast]

private lemma naddList_splice_lt {αs₁ αs₂ pfx sfx : List Ordinal.{0}}
    (hlt : Ordinal.naddList αs₁ < Ordinal.naddList αs₂) :
    Ordinal.naddList (pfx ++ αs₁ ++ sfx) < Ordinal.naddList (pfx ++ αs₂ ++ sfx) := by
  simp only [Ordinal.naddList_append]
  exact (Ordinal.nadd_lt_nadd_iff_right _).mpr ((Ordinal.nadd_lt_nadd_iff_left _).mpr hlt)

private lemma HydraSubChopStep.toOrdinal_lt {k : ℕ} {H H' : HydraTree}
    (h : HydraSubChopStep k H H') : H'.toOrdinal < H.toOrdinal := by
  induction h with
  | here pfx cp cs sfx =>
    simp only [HydraTree.toOrdinal_node]
    let f : HydraTree → Ordinal.{0} := fun c ↦ (Ordinal.omega0 : Ordinal.{0}) ^ c.toOrdinal
    change Ordinal.naddList
        ((pfx ++ List.replicate (k + 1) (HydraTree.node (cp ++ cs)) ++ sfx).map f) <
      Ordinal.naddList ((pfx ++ HydraTree.node (cp ++ HydraTree.node [] :: cs) :: sfx).map f)
    rw [show (pfx ++ List.replicate (k + 1) (HydraTree.node (cp ++ cs)) ++ sfx).map f =
          pfx.map f ++ List.replicate (k + 1) (f (HydraTree.node (cp ++ cs))) ++ sfx.map f from by
        simp [List.map_append, List.map_replicate],
      show (pfx ++ HydraTree.node (cp ++ HydraTree.node [] :: cs) :: sfx).map f =
          pfx.map f ++ [f (HydraTree.node (cp ++ HydraTree.node [] :: cs))] ++ sfx.map f from by
        simp [List.map_append]]
    refine naddList_splice_lt ?_
    rw [Ordinal.naddList_singleton,
      naddList_map_replicate_opow (k + 1) (HydraTree.node (cp ++ cs)).toOrdinal]
    have hexp : (HydraTree.node (cp ++ HydraTree.node [] :: cs)).toOrdinal =
        (HydraTree.node (cp ++ cs)).toOrdinal + 1 := by
      rw [show (HydraTree.node (cp ++ HydraTree.node [] :: cs)).toOrdinal =
          Ordinal.naddList (cp.map f ++ [1] ++ cs.map f) from by simp [HydraTree.toOrdinal_node, f],
        show (HydraTree.node (cp ++ cs)).toOrdinal =
          Ordinal.naddList (cp.map f ++ [] ++ cs.map f) from by simp [HydraTree.toOrdinal_node, f]]
      simp only [Ordinal.naddList_append, Ordinal.naddList_singleton, Ordinal.naddList_nil,
        Ordinal.nadd_zero]
      rw [Ordinal.nadd_assoc, Ordinal.nadd_comm (1 : Ordinal.{0}) _, ← Ordinal.nadd_assoc,
        Ordinal.nadd_one]
    dsimp only [f]; rw [hexp]
    exact Ordinal.opow_mul_lt_opow (Ordinal.natCast_lt_omega0 (k + 1)) (Order.lt_succ _)
  | there pfx sfx _ ih =>
    simp only [HydraTree.toOrdinal_node, List.map_append, List.map_cons]
    have hcons : ∀ (p s : List Ordinal.{0}) (a : Ordinal.{0}), p ++ a :: s = p ++ [a] ++ s :=
      fun p s a ↦ by simp
    conv_lhs => rw [hcons]
    conv_rhs => rw [hcons]
    refine naddList_splice_lt ?_
    simpa only [Ordinal.naddList_singleton] using
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono ih

/-- Every Kirby--Paris hydra chop step strictly decreases the hydra ordinal below
$\varepsilon_0$. -/
theorem HydraChopStep.toOrdinal_lt {k : ℕ} {H H' : HydraTree}
    (h : HydraChopStep k H H') : H'.toOrdinal < H.toOrdinal := by
  cases h with
  | chopRootLeaf pfx sfx =>
    simp only [HydraTree.toOrdinal_node]
    let f : HydraTree → Ordinal.{0} := fun c ↦ (Ordinal.omega0 : Ordinal.{0}) ^ c.toOrdinal
    change Ordinal.naddList ((pfx ++ sfx).map f) <
      Ordinal.naddList ((pfx ++ HydraTree.node [] :: sfx).map f)
    rw [show (pfx ++ sfx).map f = pfx.map f ++ [] ++ sfx.map f from by simp [List.map_append],
      show (pfx ++ HydraTree.node [] :: sfx).map f = pfx.map f ++ [1] ++ sfx.map f from by
        simp [List.map_append, f]]
    exact naddList_splice_lt (by simp)
  | chopSubtree hsub => exact hsub.toOrdinal_lt

/-- Well-foundedness of the single-step Kirby--Paris hydra chopping relation. -/
theorem hydraStep_wellFounded :
    WellFounded (fun H' H ↦ ∃ k : ℕ, HydraChopStep k H H') := by
  refine Subrelation.wf (r := InvImage (· < ·) HydraTree.toOrdinal) ?_
    (InvImage.wf HydraTree.toOrdinal _root_.wellFounded_lt)
  rintro H' H ⟨k, hk⟩
  exact hk.toOrdinal_lt

/-- Iterative hydra battle following strategy `strat : ℕ → HydraTree → HydraTree` from initial
hydra `H₀`, halting once the stump is reached. -/
@[expose]
def hydraBattle (strat : ℕ → HydraTree → HydraTree) (H₀ : HydraTree) : ℕ → HydraTree
  | 0 => H₀
  | n + 1 =>
    let H := hydraBattle strat H₀ n
    if H.IsStump then H else strat n H

@[simp]
theorem hydraBattle_zero (strat : ℕ → HydraTree → HydraTree) (H₀ : HydraTree) :
    hydraBattle strat H₀ 0 = H₀ := rfl

@[simp]
theorem hydraBattle_succ (strat : ℕ → HydraTree → HydraTree) (H₀ : HydraTree) (n : ℕ) :
    hydraBattle strat H₀ (n + 1) =
      if (hydraBattle strat H₀ n).IsStump then hydraBattle strat H₀ n
      else strat n (hydraBattle strat H₀ n) := rfl

private lemma hydraBattle_succ_shift (strat : ℕ → HydraTree → HydraTree) (H₀ : HydraTree)
    (hne : ¬ H₀.IsStump) (m : ℕ) :
    hydraBattle strat H₀ (m + 1) = hydraBattle (fun k ↦ strat (k + 1)) (strat 0 H₀) m := by
  induction m with
  | zero => simp [hne]
  | succ r ih => rw [hydraBattle_succ, ih, hydraBattle_succ]

private theorem hydraBattle_terminates_of_anyStep {strat : ℕ → HydraTree → HydraTree}
    (hstrat : ∀ n : ℕ, ∀ H : HydraTree, ¬ H.IsStump →
      ∃ k : ℕ, HydraChopStep k H (strat n H))
    (H₀ : HydraTree) :
    ∃ N : ℕ, (hydraBattle strat H₀ N).IsStump := by
  induction H₀ using hydraStep_wellFounded.induction generalizing strat with
  | h H₀ ih =>
    by_cases hst : H₀.IsStump
    · exact ⟨0, hst⟩
    · obtain ⟨N, hN⟩ := ih (strat 0 H₀) (hstrat 0 H₀ hst) (fun n H hH ↦ hstrat (n + 1) H hH)
      refine ⟨N + 1, ?_⟩
      rwa [hydraBattle_succ_shift strat H₀ hst N]

/-- **Kirby--Paris Hydra termination theorem**: every legal strategy battle starting from any
finite hydra tree `H₀` reaches the defeated stump in finitely many steps, proved via ordinal
well-foundedness below $\varepsilon_0$. -/
theorem kirbyParisHydra_allStrategies_terminateEps0
    (strat : ℕ → HydraTree → HydraTree)
    (hlegal : ∀ n : ℕ, ∀ H : HydraTree, ¬ H.IsStump → HydraChopStep (n + 1) H (strat n H))
    (H₀ : HydraTree) :
    ∃ N : ℕ, (hydraBattle strat H₀ N).IsStump :=
  hydraBattle_terminates_of_anyStep (fun n H hH ↦ ⟨n + 1, hlegal n H hH⟩) H₀

/-- Computable leftmost-leaf chopping step for a hydra tree at replication parameter `k`. -/
@[expose]
def hydraLeftmostStep (k : ℕ) : HydraTree → HydraTree
  | .node [] => .node []
  | .node (.node [] :: cs) => .node cs
  | .node (.node (.node [] :: ds) :: cs) =>
      .node (List.replicate (k + 1) (.node ds) ++ cs)
  | .node (c :: cs) => .node (hydraLeftmostStep k c :: cs)

@[simp]
theorem hydraLeftmostStep_cons_leaf (k : ℕ) (cs : List HydraTree) :
    hydraLeftmostStep k (.node (.node [] :: cs)) = .node cs := by
  rw [hydraLeftmostStep]

@[simp]
theorem hydraLeftmostStep_cons_leafChild (k : ℕ) (ds cs : List HydraTree) :
    hydraLeftmostStep k (.node (.node (.node [] :: ds) :: cs)) =
      .node (List.replicate (k + 1) (.node ds) ++ cs) := by
  rw [hydraLeftmostStep]

@[simp]
theorem hydraLeftmostStep_cons_deep (k : ℕ) (e : HydraTree) (es ds cs : List HydraTree) :
    hydraLeftmostStep k (.node (.node (.node (e :: es) :: ds) :: cs)) =
      .node (hydraLeftmostStep k (.node (.node (e :: es) :: ds)) :: cs) := by
  rw [hydraLeftmostStep] <;> simp

private def HasDeepLeaf : HydraTree → Prop
  | .node [] => False
  | .node (.node [] :: _) => False
  | .node (.node (_ :: _) :: _) => True

private lemma hydraLeftmostStep_subChop_of_hasDeepLeaf (k : ℕ) :
    ∀ H : HydraTree, HasDeepLeaf H → HydraSubChopStep k H (hydraLeftmostStep k H)
  | .node [], h => False.elim h
  | .node (.node [] :: _), h => False.elim h
  | .node (.node (.node [] :: ds) :: cs), _ => by
    rw [hydraLeftmostStep_cons_leafChild]
    exact HydraSubChopStep.here [] [] ds cs
  | .node (.node (.node (e :: es) :: ds) :: cs), _ => by
    have hdeep : HasDeepLeaf (.node (.node (e :: es) :: ds)) := trivial
    have hsub := hydraLeftmostStep_subChop_of_hasDeepLeaf k (.node (.node (e :: es) :: ds)) hdeep
    rw [hydraLeftmostStep_cons_deep]
    exact HydraSubChopStep.there [] cs hsub
termination_by H => sizeOf H

/-- Leftmost chopping always executes a legal `HydraChopStep k` on any non-stump hydra. -/
theorem hydraLeftmostStep_legal (k : ℕ) {H : HydraTree} (hH : ¬ H.IsStump) :
    HydraChopStep k H (hydraLeftmostStep k H) := by
  rcases H with ⟨_ | ⟨⟨_ | ⟨d, ds'⟩⟩, cs'⟩⟩
  · simp at hH
  · rw [hydraLeftmostStep_cons_leaf]; exact HydraChopStep.chopRootLeaf [] cs'
  · exact HydraChopStep.chopSubtree
      (hydraLeftmostStep_subChop_of_hasDeepLeaf k (.node (.node (d :: ds') :: cs')) trivial)

private lemma hydraBattle_add (strat : ℕ → HydraTree → HydraTree) (H₀ : HydraTree) (a b : ℕ) :
    hydraBattle strat H₀ (a + b) =
      hydraBattle (fun j ↦ strat (a + j)) (hydraBattle strat H₀ a) b := by
  induction b with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, hydraBattle_succ, ih, hydraBattle_succ]

private lemma hydraBattle_dropLeaves (strat : ℕ → HydraTree → HydraTree)
    (hchop : ∀ (n : ℕ) (cs : List HydraTree), strat n (.node (.node [] :: cs)) = .node cs) :
    ∀ (m n : ℕ) (cs : List HydraTree),
      hydraBattle (fun j ↦ strat (n + j)) (.node (List.replicate m (.node []) ++ cs)) m =
        .node cs
  | 0, _, cs => by simp
  | m + 1, n, cs => by
    have hne : ¬ (HydraTree.node (HydraTree.node [] ::
        (List.replicate m (HydraTree.node []) ++ cs))).IsStump := by
      simp [HydraTree.isStump_node_iff]
    rw [show List.replicate (m + 1) (HydraTree.node []) ++ cs =
        HydraTree.node [] :: (List.replicate m (HydraTree.node []) ++ cs) from by
      rw [List.replicate_succ, List.cons_append]]
    rw [hydraBattle_succ_shift _ _ hne m, show n + 0 = n from Nat.add_zero n, hchop n]
    have hfn : (fun j ↦ strat (n + (j + 1))) = (fun j ↦ strat (n + 1 + j)) :=
      funext fun j ↦ by congr 1; omega
    rw [hfn]
    exact hydraBattle_dropLeaves strat hchop m (n + 1) cs

/-- Non-vacuity witness: a genuine 3-level hydra battle starting from a depth-3 hydra of ordinal
$\omega^\omega$, growing through stages with 2, 3, and 6 heads under the leftmost strategy
`(fun n H ↦ hydraLeftmostStep (n + 1) H)` and terminating at step `37`. -/
theorem kirbyParisHydra_threeLevel_witness :
    let H₀ : HydraTree := .node [.node [.node [.node []]]]
    let strat : ℕ → HydraTree → HydraTree := fun n H ↦ hydraLeftmostStep (n + 1) H
    H₀.depth = 3 ∧
      H₀.toOrdinal = (Ordinal.omega0 : Ordinal.{0}) ^ (Ordinal.omega0 : Ordinal.{0}) ∧
      (∀ n H, ¬ H.IsStump → HydraChopStep (n + 1) H (strat n H)) ∧
      (hydraBattle strat H₀ 1).headCount = 2 ∧
      (hydraBattle strat H₀ 2).headCount = 3 ∧
      (hydraBattle strat H₀ 3).headCount = 6 ∧
      (hydraBattle strat H₀ 37).IsStump := by
  let H₀ : HydraTree := .node [.node [.node [.node []]]]
  let strat : ℕ → HydraTree → HydraTree := fun n H ↦ hydraLeftmostStep (n + 1) H
  have h1 : hydraBattle strat H₀ 1 = .node [.node [.node [], .node []]] := by
    simp [H₀, strat, List.replicate]
  have h2 : hydraBattle strat H₀ 2 =
      .node [.node [.node []], .node [.node []], .node [.node []]] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hydraBattle_succ, h1]; simp [strat, List.replicate]
  have h3 : hydraBattle strat H₀ 3 =
      .node (List.replicate 4 (.node []) ++ [.node [.node []], .node [.node []]]) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, hydraBattle_succ, h2]; simp [strat]
  have h7 : hydraBattle strat H₀ 7 = .node [.node [.node []], .node [.node []]] := by
    rw [show (7 : ℕ) = 3 + 4 from rfl, hydraBattle_add, h3]
    exact hydraBattle_dropLeaves strat (fun n cs ↦ hydraLeftmostStep_cons_leaf (n + 1) cs) 4 3 _
  have h8 : hydraBattle strat H₀ 8 =
      .node (List.replicate 9 (.node []) ++ [.node [.node []]]) := by
    rw [show (8 : ℕ) = 7 + 1 from rfl, hydraBattle_succ, h7]; simp [strat]
  have h17 : hydraBattle strat H₀ 17 = .node [.node [.node []]] := by
    rw [show (17 : ℕ) = 8 + 9 from rfl, hydraBattle_add, h8]
    exact hydraBattle_dropLeaves strat (fun n cs ↦ hydraLeftmostStep_cons_leaf (n + 1) cs) 9 8 _
  have h18 : hydraBattle strat H₀ 18 = .node (List.replicate 19 (.node []) ++ []) := by
    rw [show (18 : ℕ) = 17 + 1 from rfl, hydraBattle_succ, h17]; simp [strat]
  have h37 : hydraBattle strat H₀ 37 = .node [] := by
    rw [show (37 : ℕ) = 18 + 19 from rfl, hydraBattle_add, h18]
    exact hydraBattle_dropLeaves strat (fun n cs ↦ hydraLeftmostStep_cons_leaf (n + 1) cs) 19 18 []
  refine ⟨by simp, by simp [HydraTree.toOrdinal_node],
    fun n _ hH ↦ hydraLeftmostStep_legal (n + 1) hH,
    by rw [h1]; simp, by rw [h2]; simp, by rw [h3]; simp [List.replicate], by rw [h37]; simp⟩

end KirbyParisHydra

end Logic.WainerVeltmanAssemblies
