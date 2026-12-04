/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Ambient-Net Generic Chaining (`γ₂`) and Closure Invariance

Ambient-net formulation of Talagrand's $\gamma_2$ functional on pseudo-metric spaces:
$|S_0| = 1$ and $1 \le |S_n| \le N_n$ ($N_0 = 1$, $N_n = 2^{2^n}$ for $n \ge 1$) with centers in the
ambient space $X$, together with total boundedness under finite chaining cost, closure invariance
$\gamma_2^{\mathrm{net}}(\overline{T}) = \gamma_2^{\mathrm{net}}(T)$, translation invariance on
normed groups, comparison with partition-based `ProbabilityTheory.ennrealGamma2`, and exact
witnesses on $\ell^2(\mathbb{N})$.

## Main declarations

* `PaperLib.ProbabilityTheory.IsAdmissibleNetSeq`, `isAdmissibleNetSeq_def`,
  `isAdmissibleNetSeq_iff`, `IsAdmissibleNetSeq.nonempty`, `isAdmissibleNetSeq_const_singleton`.
* `PaperLib.ProbabilityTheory.ennrealGamma2Net`, `ennrealGamma2Net_def`, `gamma2Net`,
  `gamma2Net_def`, `ennrealGamma2Net_empty`, `gamma2Net_empty`, `gamma2Net_nonneg`,
  `ennrealGamma2Net_singleton`, `gamma2Net_singleton`, `ennrealGamma2Net_mono`, `gamma2Net_mono`.
* `PaperLib.ProbabilityTheory.totallyBounded_of_ennrealGamma2Net_ne_top`,
  `PaperLib.ProbabilityTheory.ennrealGamma2Net_closure_eq`,
  `PaperLib.ProbabilityTheory.gamma2Net_closure_eq`,
  `PaperLib.ProbabilityTheory.ennrealGamma2Net_le_ennrealGamma2`,
  `PaperLib.ProbabilityTheory.ennrealGamma2Net_image_add`,
  `PaperLib.ProbabilityTheory.gamma2Net_image_add`.
* `PaperLib.ProbabilityTheory.ennrealGamma2Net_pair_single`,
  `PaperLib.ProbabilityTheory.not_isAdmissibleNetSeq_two_zero`.
-/

public section

open Filter Metric Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Admissible Net Sequences and Net-Based `γ₂` -/

section Gamma2Net

variable {X : Type*}

/-- A sequence `S : ℕ → Finset X` is an admissible net sequence in the ambient space `X` if
`(S 0).card = 1` and `1 ≤ (S n).card ≤ admissibleCard n` for all `n : ℕ`. -/
def IsAdmissibleNetSeq (S : ℕ → Finset X) : Prop :=
  (S 0).card = 1 ∧ ∀ n : ℕ, 1 ≤ (S n).card ∧ (S n).card ≤ admissibleCard n

/-- Definitional unfolding of `IsAdmissibleNetSeq`. -/
theorem isAdmissibleNetSeq_def (S : ℕ → Finset X) :
    IsAdmissibleNetSeq S ↔
      (S 0).card = 1 ∧ ∀ n : ℕ, 1 ≤ (S n).card ∧ (S n).card ≤ admissibleCard n := Iff.rfl

@[grind =]
theorem isAdmissibleNetSeq_iff {S : ℕ → Finset X} :
    IsAdmissibleNetSeq S ↔
      (S 0).card = 1 ∧ ∀ n : ℕ, 1 ≤ (S n).card ∧ (S n).card ≤ admissibleCard n := Iff.rfl

theorem IsAdmissibleNetSeq.nonempty {S : ℕ → Finset X} (hS : IsAdmissibleNetSeq S) (n : ℕ) :
    (S n).Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hS.2 n).1)

theorem isAdmissibleNetSeq_const_singleton (x : X) :
    IsAdmissibleNetSeq (fun _ : ℕ ↦ {x}) :=
  ⟨Finset.card_singleton x, fun n ↦ ⟨by simp, by simpa using one_le_admissibleCard n⟩⟩

section PseudoMetric

variable [PseudoMetricSpace X]

/-- Extended-real net-based generic chaining functional `γ₂(T)` (`0` if `T = ∅`). -/
noncomputable def ennrealGamma2Net (T : Set X) : ℝ≥0∞ :=
  if T = ∅ then 0
  else ⨅ (S : ℕ → Finset X) (_ : IsAdmissibleNetSeq S),
    ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist t a

/-- Real-valued net-based generic chaining functional `(ennrealGamma2Net T).toReal` (`0` if `⊤`). -/
noncomputable def gamma2Net (T : Set X) : ℝ :=
  (ennrealGamma2Net T).toReal

/-- Definitional unfolding of `ennrealGamma2Net`. -/
theorem ennrealGamma2Net_def (T : Set X) :
    ennrealGamma2Net T =
      if T = ∅ then 0
      else ⨅ (S : ℕ → Finset X) (_ : IsAdmissibleNetSeq S),
        ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist t a := by
  rfl

/-- Definitional unfolding of `gamma2Net`. -/
theorem gamma2Net_def (T : Set X) :
    gamma2Net T = (ennrealGamma2Net T).toReal := by
  rfl

@[simp, grind =]
theorem ennrealGamma2Net_empty : ennrealGamma2Net (∅ : Set X) = 0 := by
  simp [ennrealGamma2Net_def]

@[simp, grind =]
theorem gamma2Net_empty : gamma2Net (∅ : Set X) = 0 := by
  simp [gamma2Net_def]

theorem gamma2Net_nonneg (T : Set X) : 0 ≤ gamma2Net T :=
  ENNReal.toReal_nonneg

theorem ennrealGamma2Net_le_of_isAdmissibleNetSeq {T : Set X} {S : ℕ → Finset X}
    (hS : IsAdmissibleNetSeq S) :
    ennrealGamma2Net T ≤
      ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist t a := by
  rw [ennrealGamma2Net_def]
  split_ifs
  · exact zero_le
  · exact iInf₂_le S hS

theorem ennrealGamma2Net_le_of_forall {T : Set X} {S : ℕ → Finset X}
    (hS : IsAdmissibleNetSeq S) {c : ℝ≥0∞}
    (hc : ∀ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist t a ≤ c) :
    ennrealGamma2Net T ≤ c :=
  (ennrealGamma2Net_le_of_isAdmissibleNetSeq hS).trans (iSup₂_le hc)

@[simp, grind =]
theorem ennrealGamma2Net_singleton (x : X) : ennrealGamma2Net ({x} : Set X) = 0 := by
  refine le_antisymm (ennrealGamma2Net_le_of_forall (isAdmissibleNetSeq_const_singleton x)
    fun t ht ↦ ?_) bot_le
  rw [Set.mem_singleton_iff.mp ht]
  simp

@[simp, grind =]
theorem gamma2Net_singleton (x : X) : gamma2Net ({x} : Set X) = 0 := by
  simp [gamma2Net_def]

theorem ennrealGamma2Net_mono {S T : Set X} (hST : S ⊆ T) :
    ennrealGamma2Net S ≤ ennrealGamma2Net T := by
  by_cases hS : S = ∅
  · simp [hS]
  have hT : T ≠ ∅ := fun h ↦ hS (Set.subset_empty_iff.mp (h ▸ hST))
  rw [ennrealGamma2Net_def, ite_eq_right fun h ↦ absurd h hS,
    ennrealGamma2Net_def, ite_eq_right fun h ↦ absurd h hT]
  exact le_iInf₂ fun U hU ↦ (iInf₂_le U hU).trans
    (iSup₂_le fun t ht ↦ le_iSup₂_of_le t (hST ht) le_rfl)

theorem gamma2Net_mono {S T : Set X} (hST : S ⊆ T) (hfin : ennrealGamma2Net T ≠ ⊤) :
    gamma2Net S ≤ gamma2Net T :=
  ENNReal.toReal_mono hfin (ennrealGamma2Net_mono hST)

/-- Finiteness of `ennrealGamma2Net T` implies total boundedness of `T`. -/
theorem totallyBounded_of_ennrealGamma2Net_ne_top {T : Set X}
    (hfin : ennrealGamma2Net T ≠ ⊤) : TotallyBounded T := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact totallyBounded_empty
  have hTne : T ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨t₀, ht₀⟩
  have hlt : ennrealGamma2Net T < ⊤ := hfin.lt_top
  rw [ennrealGamma2Net_def, ite_eq_right fun h ↦ absurd h hTne] at hlt
  simp only [iInf_lt_iff, exists_prop] at hlt
  obtain ⟨S, _, hS_lt⟩ := hlt
  obtain ⟨L, _, hS_le⟩ : ∃ L : ℝ, 0 ≤ L ∧
      (⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist t a) ≤
        ENNReal.ofReal L := by
    have hne : (⨆ t ∈ T, ∑' n : ℕ,
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist t a) ≠ ⊤ := hS_lt.ne
    exact ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hne).ge⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  have hpow_unbdd : ∃ n : ℕ, L / ε < (2 : ℝ) ^ ((n : ℝ) / 2) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (L / ε)
    refine ⟨2 * m, lt_of_lt_of_le hm ?_⟩
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
  obtain ⟨n, hn⟩ := hpow_unbdd
  refine ⟨S n, (S n).finite_toSet, fun t ht ↦ ?_⟩
  have hterm : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * (⨅ a ∈ S n, edist t a) ≤
      ENNReal.ofReal L :=
    (le_tsum (fun k : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / 2)) *
      ⨅ a ∈ S k, edist t a) n).trans
      ((le_iSup₂_of_le t ht le_rfl).trans hS_le)
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos zero_lt_two _
  have h_inf_lt : (⨅ a ∈ S n, edist t a) < ENNReal.ofReal ε := by
    have hmul : ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * (⨅ a ∈ S n, edist t a) <
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ENNReal.ofReal ε := by
      refine lt_of_le_of_lt hterm ?_
      rw [← ENNReal.ofReal_mul hpos2.le]
      exact ENNReal.ofReal_lt_ofReal_iff (mul_pos hpos2 hε) |>.mpr ((div_lt_iff₀ hε).mp hn)
    exact lt_of_mul_lt_mul_left hmul (by simp)
  simp only [iInf_lt_iff, exists_prop] at h_inf_lt
  obtain ⟨a, ha, had⟩ := h_inf_lt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at had
  exact Set.mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball.mpr had⟩

/-- Closure invariance (`\ref{prop:bp-net-closure}`(ii)):
`ennrealGamma2Net (closure T) = ennrealGamma2Net T`. -/
theorem ennrealGamma2Net_closure_eq (T : Set X) :
    ennrealGamma2Net (closure T) = ennrealGamma2Net T := by
  refine le_antisymm ?_ (ennrealGamma2Net_mono subset_closure)
  rcases eq_or_ne (ennrealGamma2Net T) ⊤ with htop | hfin
  · simp [htop]
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  have hT_ne_empty : T ≠ ∅ := Set.nonempty_iff_ne_empty.mp hTne
  have hcT_ne_empty : closure T ≠ ∅ := Set.nonempty_iff_ne_empty.mp (hTne.mono subset_closure)
  rw [ennrealGamma2Net_def, ite_eq_right fun h ↦ absurd h hcT_ne_empty,
    ennrealGamma2Net_def, ite_eq_right fun h ↦ absurd h hT_ne_empty]
  refine iInf₂_mono fun S hS ↦ ?_
  by_cases hS_top :
      (⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist t a) = ⊤
  · simp [hS_top]
  set B : ℝ≥0∞ :=
    ⨆ t ∈ T, ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist t a
  refine iSup₂_le fun t ht ↦ ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  let F : X → ℝ := fun x ↦
    ∑ n ∈ Finset.range N, (2 : ℝ) ^ ((n : ℝ) / 2) *
      (S n).inf' (hS.nonempty n) (fun a ↦ dist x a)
  have hF_cont : Continuous F := by
    refine continuous_finsetSum _ fun n _ ↦ continuous_const.mul ?_
    refine Continuous.finset_inf'_apply (hS.nonempty n) fun a _ ↦ ?_
    exact continuous_id.dist continuous_const
  have hF_eval : ∀ x : X, ENNReal.ofReal (F x) =
      ∑ n ∈ Finset.range N, ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) * ⨅ a ∈ S n, edist x a :=
    fun x ↦ by
      have hterm_nn : ∀ n : ℕ, 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) *
          (S n).inf' (hS.nonempty n) (fun a ↦ dist x a) := fun n ↦
        mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le
          (Finset.le_inf' (hS.nonempty n) _ fun _ _ ↦ dist_nonneg)
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hterm_nn n]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos zero_lt_two _).le]
      congr 1
      refine le_antisymm (le_iInf₂ fun a ha ↦ ?_) ?_
      · rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal (Finset.inf'_le (fun a ↦ dist x a) ha)
      · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_mem_eq_inf' (hS.nonempty n) fun a ↦ dist x a
        rw [hmin, ← edist_dist]
        exact iInf₂_le a₀ ha₀
  have hF_le_T : ∀ x ∈ T, F x ≤ B.toReal := fun x hx ↦ by
    have h1 : ENNReal.ofReal (F x) ≤ B := by
      rw [hF_eval x]
      exact (sum_le_tsum (Finset.range N)).trans (le_iSup₂_of_le x hx le_rfl)
    exact (ENNReal.ofReal_le_iff_le_toReal hS_top).mp h1
  have hclosed : IsClosed {x : X | F x ≤ B.toReal} := isClosed_le hF_cont continuous_const
  have hFt : F t ≤ B.toReal := hclosed.closure_subset_iff.mpr hF_le_T ht
  rw [← hF_eval t, ← ENNReal.ofReal_toReal hS_top]
  exact ENNReal.ofReal_le_ofReal hFt

/-- Real-valued closure invariance: `gamma2Net (closure T) = gamma2Net T`. -/
theorem gamma2Net_closure_eq (T : Set X) :
    gamma2Net (closure T) = gamma2Net T := by
  simp [gamma2Net_def, ennrealGamma2Net_closure_eq]

/-- Comparison between net-based `ennrealGamma2Net` and partition-based `ennrealGamma2`. -/
theorem ennrealGamma2Net_le_ennrealGamma2 (T : Set X) :
    ennrealGamma2Net T ≤ ennrealGamma2 T dist := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  have hT_ne_empty : T ≠ ∅ := Set.nonempty_iff_ne_empty.mp hTne
  rw [ennrealGamma2Net_def, ite_eq_right fun h ↦ absurd h hT_ne_empty, ennrealGamma2_def]
  refine le_iInf₂ fun A hA ↦ ?_
  let A' : ℕ → Finset (Set X) := fun n ↦ (A n).filter (fun C ↦ C.Nonempty)
  have hA'_ne : ∀ n, (A' n).Nonempty := fun n ↦ by
    obtain ⟨x, hx⟩ := hTne
    exact ⟨cellOf A n x, Finset.mem_filter.mpr ⟨hA.cellOf_mem n hx, ⟨x, hA.mem_cellOf_self n hx⟩⟩⟩
  let rep : Set X → X := fun C ↦ if h : C.Nonempty then h.some else hTne.some
  have hrep_mem : ∀ {C : Set X}, C.Nonempty → rep C ∈ C := fun h ↦ by
    simp only [rep, h, ↓reduceDIte]; exact h.some_mem
  let S : ℕ → Finset X := fun n ↦ (A' n).image rep
  have hS0 : (S 0).card = 1 := by
    have hcard0 : (A' 0).card ≤ 1 := (Finset.card_filter_le _ _).trans (hA.card_le 0)
    have hS0_le : (S 0).card ≤ 1 := Finset.card_image_le.trans hcard0
    have hS0_pos : 1 ≤ (S 0).card := Finset.card_pos.mpr ((hA'_ne 0).image rep)
    omega
  have hS : IsAdmissibleNetSeq S :=
    ⟨hS0, fun n ↦ ⟨Finset.card_pos.mpr ((hA'_ne n).image rep),
      Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (hA.card_le n))⟩⟩
  refine (iInf₂_le S hS).trans (iSup₂_mono fun t ht ↦ tsum_le_tsum fun n ↦ ?_)
  refine mul_le_mul_right ?_ _
  let C := cellOf A n t
  have hC_mem : C ∈ A' n := Finset.mem_filter.mpr ⟨hA.cellOf_mem n ht, ⟨t, hA.mem_cellOf_self n ht⟩⟩
  have htC : t ∈ C := hA.mem_cellOf_self n ht
  have hrC : rep C ∈ C := hrep_mem ⟨t, htC⟩
  refine (iInf₂_le (rep C) (Finset.mem_image_of_mem rep hC_mem)).trans ?_
  rw [edist_dist, quasiEDiam_def]
  exact le_iSup₂_of_le t htC (le_iSup₂_of_le (rep C) hrC le_rfl)

end PseudoMetric

section NormedGroup

/-- Translation invariance of `ennrealGamma2Net` on a normed additive commutative group. -/
theorem ennrealGamma2Net_image_add {E : Type*} [NormedAddCommGroup E] (T : Set E) (c : E) :
    ennrealGamma2Net ((· + c) '' T) = ennrealGamma2Net T := by
  classical
  have h_le : ∀ (U : Set E) (v : E), ennrealGamma2Net ((· + v) '' U) ≤ ennrealGamma2Net U := by
    intro U v
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    have hU_ne : U ≠ ∅ := Set.nonempty_iff_ne_empty.mp hUne
    have hUv_ne : (· + v) '' U ≠ ∅ := Set.nonempty_iff_ne_empty.mp (hUne.image _)
    rw [ennrealGamma2Net_def, ite_eq_right fun h ↦ absurd h hUv_ne,
      ennrealGamma2Net_def, ite_eq_right fun h ↦ absurd h hU_ne]
    refine le_iInf₂ fun S hS ↦ ?_
    let Sv : ℕ → Finset E := fun n ↦ (S n).image (· + v)
    have hSv0 : (Sv 0).card = 1 := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS.1
      simp [Sv, ha]
    have hSv : IsAdmissibleNetSeq Sv :=
      ⟨hSv0, fun n ↦ ⟨Finset.card_pos.mpr ((hS.nonempty n).image _),
        Finset.card_image_le.trans (hS.2 n).2⟩⟩
    refine (iInf₂_le Sv hSv).trans <| iSup₂_le ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_trans ?_ (le_iSup₂_of_le t ht le_rfl)
    refine tsum_le_tsum fun n ↦ mul_le_mul_right (le_iInf₂ fun a ha ↦ ?_) _
    refine (iInf₂_le (a + v) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)).trans_eq ?_
    simp [edist_dist]
  refine le_antisymm (h_le T c) ?_
  have hback : T = (· + -c) '' ((· + c) '' T) := by
    ext x
    simp only [Set.mem_image, exists_exists_and_eq_and, add_neg_cancel_right, exists_eq_right]
  conv_lhs => rw [hback]
  exact h_le _ (-c)

/-- Translation invariance of `gamma2Net` on a normed additive commutative group. -/
theorem gamma2Net_image_add {E : Type*} [NormedAddCommGroup E] (T : Set E) (c : E) :
    gamma2Net ((· + c) '' T) = gamma2Net T := by
  rw [gamma2Net_def, gamma2Net_def, ennrealGamma2Net_image_add]

end NormedGroup

end Gamma2Net

/-! ### 2. Non-Vacuity and Sharpness Witnesses on `ℓ²(ℕ)` -/

section Witnesses

/-- Exact calculation on `ℓ²(ℕ)`: ambient-net chaining gives `ennrealGamma2Net {0, e₀} = 1 / 2`. -/
theorem ennrealGamma2Net_pair_single :
    ennrealGamma2Net ({0, lp.single 2 (0 : ℕ) (1 : ℝ)} : Set (lp (fun _ : ℕ ↦ ℝ) 2)) =
      (1 / 2 : ℝ≥0∞) := by
  classical
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀]
    rw [lp.norm_single (E := fun _ : ℕ ↦ ℝ) (by norm_num) 0 (1 : ℝ)]
    simp
  have hdist : edist (0 : lp (fun _ : ℕ ↦ ℝ) 2) e₀ = 1 := by
    rw [edist_dist, dist_zero_left, he₀_norm, ENNReal.ofReal_one]
  have hne : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ≠ e₀ := fun h ↦ by
    have h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) 0 = e₀ 0 := congrArg (fun f ↦ f 0) h
    simp [e₀] at h0
  refine le_antisymm ?_ ?_
  · let mid : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • e₀
    let S : ℕ → Finset (lp (fun _ : ℕ ↦ ℝ) 2) := fun n ↦ if n = 0 then {mid} else {0, e₀}
    have hS : IsAdmissibleNetSeq S := by
      refine ⟨by simp [S], fun n ↦ ?_⟩
      cases n with
      | zero => simp [S, admissibleCard_zero]
      | succ k =>
        simp only [S, Nat.succ_ne_zero, ↓reduceIte, Finset.card_pair hne]
        refine ⟨by norm_num, ?_⟩
        rw [admissibleCard_succ]
        have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (Nat.succ_ne_zero k) 2
        exact le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) this)
    refine ennrealGamma2Net_le_of_forall hS fun t ht ↦ ?_
    rw [tsum_eq_single 0]
    · simp only [Nat.cast_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one, one_mul, S,
        ↓reduceIte, Finset.mem_singleton, iInf_iInf_eq_left]
      have hed0 : edist (0 : lp (fun _ : ℕ ↦ ℝ) 2) mid = 1 / 2 := by
        rw [edist_dist, dist_zero_left, norm_smul, he₀_norm]
        norm_num [ENNReal.ofReal_div_of_pos]
      have hede : edist e₀ mid = 1 / 2 := by
        rw [edist_dist, dist_eq_norm, show e₀ - mid = (1 / 2 : ℝ) • e₀ by
          ext i; dsimp only [mid]
          simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring,
          norm_smul, he₀_norm]
        norm_num [ENNReal.ofReal_div_of_pos]
      rcases ht with rfl | rfl
      · exact hed0.le
      · exact hede.le
    · intro n hn
      have hS_t : t ∈ S n := by
        simp only [S, ite_eq_right fun h ↦ absurd h hn, Finset.mem_insert, Finset.mem_singleton]
        exact ht
      have hinf0 : (⨅ a ∈ S n, edist t a) = 0 :=
        le_antisymm ((iInf₂_le t hS_t).trans_eq (edist_self t)) bot_le
      simp [hinf0]
  · rw [ennrealGamma2Net_def,
      ite_eq_right fun h ↦ (Set.insert_nonempty (0 : lp (fun _ : ℕ ↦ ℝ) 2) _).ne_empty h]
    refine le_iInf₂ fun S hS ↦ ?_
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hS.1
    have htri : edist (0 : lp (fun _ : ℕ ↦ ℝ) 2) e₀ ≤ edist 0 c + edist e₀ c := by
      simpa only [edist_comm e₀ c] using edist_triangle (0 : lp (fun _ : ℕ ↦ ℝ) 2) c e₀
    have hmax : (1 : ℝ≥0∞) / 2 ≤ edist (0 : lp (fun _ : ℕ ↦ ℝ) 2) c ∨
        (1 : ℝ≥0∞) / 2 ≤ edist e₀ c := by
      by_contra hlt; push Not at hlt
      have hsum : edist (0 : lp (fun _ : ℕ ↦ ℝ) 2) c + edist e₀ c <
          (1 : ℝ≥0∞) / 2 + 1 / 2 := ENNReal.add_lt_add hlt.1 hlt.2
      rw [ENNReal.add_halves] at hsum
      exact not_le_of_gt (lt_of_le_of_lt htri hsum) hdist.ge
    rcases hmax with h0 | he
    · refine h0.trans (le_trans ?_ (le_iSup₂_of_le (0 : lp (fun _ : ℕ ↦ ℝ) 2)
        (Set.mem_insert _ _) le_rfl))
      simpa [hc] using le_tsum (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        ⨅ a ∈ S n, edist (0 : lp (fun _ : ℕ ↦ ℝ) 2) a) 0
    · refine he.trans (le_trans ?_ (le_iSup₂_of_le e₀
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)) le_rfl))
      simpa [hc] using le_tsum (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) / 2)) *
        ⨅ a ∈ S n, edist e₀ a) 0

/-- Negative witness for `IsAdmissibleNetSeq`: a net whose `S 0` contains both `0` and
`lp.single 2 0 1` cannot satisfy `|(S 0)| = 1`. -/
theorem not_isAdmissibleNetSeq_two_zero (S : ℕ → Finset (lp (fun _ : ℕ ↦ ℝ) 2))
    (h0 : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ S 0)
    (he : lp.single 2 (0 : ℕ) (1 : ℝ) ∈ S 0) :
    ¬ IsAdmissibleNetSeq S := fun h ↦ by
  have hne : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ≠ lp.single 2 (0 : ℕ) (1 : ℝ) := fun heq ↦ by
    have hv := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) heq
    simp at hv
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h.1
  rw [hc, Finset.mem_singleton] at h0 he
  exact hne (h0.trans he.symm)

end Witnesses

end PaperLib.ProbabilityTheory
