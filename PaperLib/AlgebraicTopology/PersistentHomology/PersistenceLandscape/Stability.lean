module

public import PaperLib.AlgebraicTopology.PersistentHomology.PersistenceLandscape.Embedding

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Data.Multiset.Sort

/-!
# $2$-Wasserstein Stability of Persistence Landscapes

This module proves the $L^2$-rearrangement contraction for descending order statistics, the sharp
single-tent $L^2$-perturbation bound, Bubenik's $2$-Wasserstein stability bound for persistence
landscapes, and global continuity (with explicit local Lipschitz constants) of
`PaperLib.AlgebraicTopology.PersistenceDiagram.landscape` from `(PersistenceDiagram, W_2)` to
`PersistenceLandscapeSpace`.

## Main declarations

- `PaperLib.AlgebraicTopology.sum_descOrderStat_sub_sq_le`: $L^2$-contraction of descending order
  statistics for finite real families `Fin m → ℝ`.
- `PaperLib.AlgebraicTopology.integral_tentFun_sub_sq_le`: sharp single-tent $L^2$-perturbation
  bound for `tentFun (b, d)` (`b ≤ d`) and `tentFun (b', d')`.
- `PaperLib.AlgebraicTopology.PersistenceDiagram.norm_landscape_sub_sq_le_of_wassersteinDist_le_one`
  (Bubenik's $2$-Wasserstein stability bound when `wassersteinDist 2 D D' ≤ 1`).
- `PaperLib.AlgebraicTopology.PersistenceDiagram.norm_landscape_sub_le_of_wassersteinDist_le_one`,
  `PaperLib.AlgebraicTopology.PersistenceDiagram.continuous_landscape`: quantitative local
  Lipschitz bound and global continuity of `PersistenceDiagram.landscape`.
-/

public section

open MeasureTheory
open scoped CompactlySupported Interval

namespace PaperLib.AlgebraicTopology

/-! ### $L^2$-rearrangement contraction for descending order statistics -/

section L2Rearrangement

private def sortRel {m : ℕ} (f : Fin m → ℝ) (i j : Fin m) : Prop :=
  f j < f i ∨ (f i = f j ∧ i ≤ j)

private lemma isTrans_sortRel {m : ℕ} (f : Fin m → ℝ) : IsTrans (Fin m) (sortRel f) where
  trans _ _ _ hab hbc := by
    rcases hab with h₁ | ⟨h₁, h₂⟩ <;> rcases hbc with h₃ | ⟨h₃, h₄⟩
    · exact Or.inl (h₃.trans h₁)
    · exact Or.inl (h₃ ▸ h₁)
    · exact Or.inl (h₁ ▸ h₃)
    · exact Or.inr ⟨h₁.trans h₃, h₂.trans h₄⟩

private lemma antisymm_sortRel {m : ℕ} (f : Fin m → ℝ) : Std.Antisymm (sortRel f) where
  antisymm _ _ hab hba := by
    rcases hab with h₁ | ⟨h₁, h₂⟩ <;> rcases hba with h₃ | ⟨h₃, h₄⟩
    · exact absurd (h₁.trans h₃) (lt_irrefl _)
    · exact absurd (h₃ ▸ h₁) (lt_irrefl _)
    · exact absurd (h₁ ▸ h₃) (lt_irrefl _)
    · exact le_antisymm h₂ h₄

private lemma total_sortRel {m : ℕ} (f : Fin m → ℝ) : Std.Total (sortRel f) where
  total i j := by
    rcases lt_trichotomy (f j) (f i) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨heq.symm, hij⟩)
      · exact Or.inr (Or.inr ⟨heq, hji⟩)
    · exact Or.inr (Or.inl hgt)

private lemma exists_perm_antitone_descOrderStat {m : ℕ} (f : Fin m → ℝ) :
    ∃ σ : Equiv.Perm (Fin m), Antitone (f ∘ σ) ∧
      ∀ k : Fin m, descOrderStat (Finset.univ.val.map f) ⟨k.1 + 1, Nat.succ_pos _⟩ = f (σ k) := by
  classical
  have instTrans : IsTrans (Fin m) (sortRel f) := isTrans_sortRel f
  have instAnti : Std.Antisymm (sortRel f) := antisymm_sortRel f
  have instTotal : Std.Total (sortRel f) := total_sortRel f
  let l : List (Fin m) := Finset.univ.val.sort (sortRel f)
  have hl_coe : (l : Multiset (Fin m)) = Finset.univ.val := Multiset.sort_eq _ _
  have hl_len : l.length = m := by
    change (Finset.univ.val.sort (sortRel f)).length = m
    rw [Multiset.length_sort, Finset.card_val, Finset.card_fin]
  have hl_nodup : l.Nodup :=
    Multiset.coe_nodup.mp (hl_coe ▸ (Finset.univ : Finset (Fin m)).nodup)
  have hl_pair : l.Pairwise (sortRel f) := Multiset.pairwise_sort _ _
  let toFun : Fin m → Fin m := fun k ↦ l[k.1]'(by rw [hl_len]; exact k.isLt)
  have hinj : Function.Injective toFun := fun k₁ k₂ h ↦
    Fin.ext ((hl_nodup.getElem_inj_iff).mp h)
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)
  have hσ_apply : ∀ k : Fin m, σ k = l[k.1]'(by rw [hl_len]; exact k.isLt) := fun _ ↦ rfl
  have hanti : Antitone (f ∘ σ) := by
    intro k₁ k₂ hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · have hrel := (List.pairwise_iff_getElem.mp hl_pair) k₁.1 k₂.1
        (by rw [hl_len]; exact k₁.isLt) (by rw [hl_len]; exact k₂.isLt) hlt
      rw [← hσ_apply k₁, ← hσ_apply k₂] at hrel
      rcases hrel with hlt' | ⟨heq', _⟩
      · exact hlt'.le
      · exact heq'.ge
  have hsort_eq : l.map f = (Finset.univ.val.map f).sort (· ≥ ·) := by
    rw [Multiset.eq_sort_iff]
    refine ⟨?_, ?_⟩
    · exact List.pairwise_map.mpr (hl_pair.imp fun {a b} h ↦ by
        rcases h with hlt | ⟨heq, _⟩
        · exact hlt.le
        · exact heq.ge)
    · rw [← Multiset.map_coe, hl_coe]
  refine ⟨σ, hanti, fun k ↦ ?_⟩
  change descOrderStat (Finset.univ.val.map f) (Nat.succPNat k.1) = f (σ k)
  have hk_lt : k.1 < (l.map f).length := by rw [List.length_map, hl_len]; exact k.isLt
  have hval : ((Nat.succPNat k.1 : ℕ+) : ℕ) - 1 = k.1 := rfl
  rw [descOrderStat_def, ← hsort_eq, hval, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk_lt, Option.getD_some, List.getElem_map, hσ_apply]

/-- **$L^2$-rearrangement contraction for descending sortings**: for any `a b : Fin m → ℝ`, the
sum of squared differences between corresponding descending order statistics of `a` and `b` is at
most $\sum_{i=0}^{m-1} (a_i - b_i)^2$. -/
theorem sum_descOrderStat_sub_sq_le (m : ℕ) (a b : Fin m → ℝ) :
    ∑ k : Fin m, (descOrderStat (Finset.univ.val.map a) ⟨k.1 + 1, Nat.succ_pos _⟩ -
      descOrderStat (Finset.univ.val.map b) ⟨k.1 + 1, Nat.succ_pos _⟩) ^ 2 ≤
      ∑ i : Fin m, (a i - b i) ^ 2 := by
  obtain ⟨σ, ha_anti, ha_eq⟩ := exists_perm_antitone_descOrderStat a
  obtain ⟨τ, hb_anti, hb_eq⟩ := exists_perm_antitone_descOrderStat b
  have hmono : Monovary (a ∘ σ) (b ∘ τ) := ha_anti.monovary hb_anti
  let π : Equiv.Perm (Fin m) := σ.trans τ.symm
  have hrearr : ∑ i : Fin m, a i * b i ≤ ∑ k : Fin m, a (σ k) * b (τ k) := by
    calc ∑ i : Fin m, a i * b i
        = ∑ k : Fin m, a (σ k) * b (σ k) := (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
      _ = ∑ k : Fin m, (a ∘ σ) k * (b ∘ τ) (π k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [π]
      _ ≤ ∑ k : Fin m, (a ∘ σ) k * (b ∘ τ) k := hmono.sum_mul_comp_perm_le_sum_mul
      _ = ∑ k : Fin m, a (σ k) * b (τ k) := rfl
  have hsq_a : ∑ k : Fin m, a (σ k) ^ 2 = ∑ i : Fin m, a i ^ 2 :=
    Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  have hsq_b : ∑ k : Fin m, b (τ k) ^ 2 = ∑ i : Fin m, b i ^ 2 :=
    Fintype.sum_equiv τ _ _ fun _ ↦ rfl
  have hlhs : ∑ k : Fin m, (descOrderStat (Finset.univ.val.map a) ⟨k.1 + 1, Nat.succ_pos _⟩ -
      descOrderStat (Finset.univ.val.map b) ⟨k.1 + 1, Nat.succ_pos _⟩) ^ 2 =
      ∑ k : Fin m, a (σ k) ^ 2 + ∑ k : Fin m, b (τ k) ^ 2 -
        2 * ∑ k : Fin m, a (σ k) * b (τ k) := by
    have hcongr : ∑ k : Fin m, (descOrderStat (Finset.univ.val.map a) ⟨k.1 + 1, Nat.succ_pos _⟩ -
        descOrderStat (Finset.univ.val.map b) ⟨k.1 + 1, Nat.succ_pos _⟩) ^ 2 =
        ∑ k : Fin m, (a (σ k) ^ 2 + b (τ k) ^ 2 - 2 * (a (σ k) * b (τ k))) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [ha_eq k, hb_eq k]; ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs : ∑ i : Fin m, (a i - b i) ^ 2 =
      ∑ i : Fin m, a i ^ 2 + ∑ i : Fin m, b i ^ 2 - 2 * ∑ i : Fin m, a i * b i := by
    have hcongr : ∑ i : Fin m, (a i - b i) ^ 2 =
        ∑ i : Fin m, (a i ^ 2 + b i ^ 2 - 2 * (a i * b i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlhs, hrhs, hsq_a, hsq_b]
  linarith

end L2Rearrangement

/-! ### Single-tent $L^2$-perturbation bound -/

section SingleTentPerturbation

/-- **Single-tent $L^2$-perturbation bound**: for any `(b, d), (b', d') : ℝ × ℝ` with `b ≤ d`,
$\int_{\mathbb{R}} (g_{(b, d)}(t) - g_{(b', d')}(t))^2 \, dt \le (d - b)\varepsilon^2 +
\frac{2}{3}\varepsilon^3$, where $\varepsilon = \|(b, d) - (b', d')\|_\infty$. -/
theorem integral_tentFun_sub_sq_le {b d b' d' : ℝ} (hbd : b ≤ d) :
    ∫ t : ℝ, (tentFun (b, d) t - tentFun (b', d') t) ^ 2 ≤
      (d - b) * dist (b, d) (b', d') ^ 2 + (2 / 3) * dist (b, d) (b', d') ^ 3 := by
  set ε : ℝ := dist (b, d) (b', d')
  have hε : 0 ≤ ε := dist_nonneg
  have hmax : max |b - b'| |d - d'| = ε := by
    dsimp [ε]
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hb_diff : |b - b'| ≤ ε := hmax ▸ le_max_left _ _
  have hd_diff : |d - d'| ≤ ε := hmax ▸ le_max_right _ _
  have hb_le : b - ε ≤ b' := by linarith [(abs_sub_le_iff.mp hb_diff).1]
  have hd_le : d' ≤ d + ε := by linarith [(abs_sub_le_iff.mp hd_diff).2]
  let f : ℝ → ℝ := fun t ↦ (tentFun (b, d) t - tentFun (b', d') t) ^ 2
  have hf_cont : Continuous f :=
    ((tentFun (b, d)).continuous.sub (tentFun (b', d')).continuous).pow 2
  have hcompl : ∀ t : ℝ, t ∉ Set.Icc (b - ε) (d + ε) → f t = 0 := fun t ht ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    dsimp only [f]
    rcases ht with hlt | hgt
    · rw [tentFun_eq_zero_of_le_fst (by linarith), tentFun_eq_zero_of_le_fst (by linarith),
        sub_self, zero_pow two_ne_zero]
    · rw [tentFun_eq_zero_of_snd_le (by linarith), tentFun_eq_zero_of_snd_le (by linarith),
        sub_self, zero_pow two_ne_zero]
  have hint_full : (∫ t : ℝ, f t) = ∫ t in (b - ε)..(d + ε), f t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hint_split : (∫ t in (b - ε)..(d + ε), f t) =
      (∫ t in (b - ε)..b, f t) + (∫ t in b..d, f t) + ∫ t in d..(d + ε), f t := by
    have h12 : (∫ t in (b - ε)..d, f t) = (∫ t in (b - ε)..b, f t) + ∫ t in b..d, f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (b - ε) b) (hf_cont.intervalIntegrable b d)).symm
    have h123 : (∫ t in (b - ε)..(d + ε), f t) =
        (∫ t in (b - ε)..d, f t) + ∫ t in d..(d + ε), f t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (b - ε) d) (hf_cont.intervalIntegrable d (d + ε))).symm
    rw [h123, h12]
  have hleft : (∫ t in (b - ε)..b, f t) ≤ ε ^ 3 / 3 := by
    have hmono : (∫ t in (b - ε)..b, f t) ≤ ∫ t in (b - ε)..b, (t - (b - ε)) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hf_cont.intervalIntegrable (b - ε) b)
        (((continuous_id.sub continuous_const).pow 2).intervalIntegrable (b - ε) b)
        fun t ht ↦ ?_
      rw [Set.mem_Icc] at ht
      dsimp only [f]
      rw [tentFun_eq_zero_of_le_fst ht.2, zero_sub, neg_sq]
      have hle : tentFun (b', d') t ≤ t - (b - ε) := by
        rw [tentFun_apply]
        exact max_le (sub_nonneg.mpr ht.1) ((min_le_left _ _).trans (by linarith))
      exact pow_le_pow_left₀ (tentFun_nonneg (b', d') t) hle 2
    have heval : (∫ t in (b - ε)..b, (t - (b - ε)) ^ 2) = ε ^ 3 / 3 := by
      rw [intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (b - ε), sub_self,
        show b - (b - ε) = ε by ring, integral_pow]
      norm_num
    exact hmono.trans_eq heval
  have hmid : (∫ t in b..d, f t) ≤ (d - b) * ε ^ 2 := by
    have hmono : (∫ t in b..d, f t) ≤ ∫ _t in b..d, ε ^ 2 := by
      refine intervalIntegral.integral_mono_on hbd (hf_cont.intervalIntegrable b d)
        (intervalIntegrable_const) fun t _ ↦ ?_
      dsimp only [f]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_tentFun_sub_tentFun_le (b, d) (b', d') t) 2
    have heval : (∫ _t in b..d, ε ^ 2) = (d - b) * ε ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    exact hmono.trans_eq heval
  have hright : (∫ t in d..(d + ε), f t) ≤ ε ^ 3 / 3 := by
    have hmono : (∫ t in d..(d + ε), f t) ≤ ∫ t in d..(d + ε), ((d + ε) - t) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hf_cont.intervalIntegrable d (d + ε))
        (((continuous_const.sub continuous_id).pow 2).intervalIntegrable d (d + ε))
        fun t ht ↦ ?_
      rw [Set.mem_Icc] at ht
      dsimp only [f]
      rw [tentFun_eq_zero_of_snd_le ht.1, zero_sub, neg_sq]
      have hle : tentFun (b', d') t ≤ (d + ε) - t := by
        rw [tentFun_apply]
        exact max_le (sub_nonneg.mpr ht.2) ((min_le_right _ _).trans (by linarith))
      exact pow_le_pow_left₀ (tentFun_nonneg (b', d') t) hle 2
    have heval : (∫ t in d..(d + ε), ((d + ε) - t) ^ 2) = ε ^ 3 / 3 := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) (d + ε), sub_self,
        show (d + ε) - d = ε by ring, integral_pow]
      norm_num
    exact hmono.trans_eq heval
  rw [hint_full, hint_split]
  linarith

end SingleTentPerturbation

/-! ### Bubenik's $2$-Wasserstein stability bound and continuity -/

namespace PersistenceDiagram

section Stability

private lemma descOrderStat_map_padded_eq_landscape_layer {M padCount : ℕ}
    (D : PersistenceDiagram) (pad : Fin padCount → ℝ × ℝ)
    (hpad : ∀ l, pad l ∈ Set.diagonal ℝ) (e : Fin M ≃ Fin D.card ⊕ Fin padCount)
    (j : ℕ+) (t : ℝ) :
    descOrderStat (Finset.univ.val.map fun i : Fin M ↦
      tentFun (Sum.elim D.toFamily pad (e i)) t) j = D.landscape.layer j t := by
  have hequiv : (Finset.univ.val.map fun i : Fin M ↦
      tentFun (Sum.elim D.toFamily pad (e i)) t) =
      Finset.univ.val.map fun x : Fin D.card ⊕ Fin padCount ↦
        tentFun (Sum.elim D.toFamily pad x) t := by
    have hcomp : (fun i : Fin M ↦ tentFun (Sum.elim D.toFamily pad (e i)) t) =
        (fun x : Fin D.card ⊕ Fin padCount ↦ tentFun (Sum.elim D.toFamily pad x) t) ∘ e := rfl
    rw [hcomp, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  have hsum : (Finset.univ.val.map fun x : Fin D.card ⊕ Fin padCount ↦
      tentFun (Sum.elim D.toFamily pad x) t) =
      D.points.map (fun r ↦ tentFun r t) + Multiset.replicate padCount 0 := by
    rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.map_disjSum]
    congr 1
    · change (Finset.univ.val.map ((fun r ↦ tentFun r t) ∘ D.toFamily)) = _
      rw [← Multiset.map_map, D.multiset_map_toFamily]
    · have hzero : (fun l : Fin padCount ↦ tentFun (Sum.elim D.toFamily pad (Sum.inr l)) t) =
          fun _ ↦ 0 := by
        ext l
        simp [tentFun_eq_zero_of_mem_diagonal (hpad l)]
      rw [hzero, Multiset.map_const', Finset.card_val, Finset.card_fin]
  have hnonneg : ∀ x ∈ D.points.map (fun r ↦ tentFun r t), 0 ≤ x := fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩
    exact tentFun_nonneg r t
  rw [hequiv, hsum, descOrderStat_add_replicate_zero hnonneg padCount j, landscape_layer_apply]

private lemma norm_landscape_sub_sq_eq_sum_integral {M : ℕ} {D D' : PersistenceDiagram}
    (hD : D.card ≤ M) (hD' : D'.card ≤ M) :
    ‖D'.landscape - D.landscape‖ ^ 2 =
      ∑ k : Fin M, ∫ t : ℝ,
        (D'.landscape.layer (Nat.succPNat k.1) t -
          D.landscape.layer (Nat.succPNat k.1) t) ^ 2 := by
  let s : Finset ℕ+ := Finset.univ.image fun k : Fin M ↦ Nat.succPNat k.1
  have hlayer_zero : ∀ j : ℕ+, j ∉ s → (D'.landscape - D.landscape).layer j = 0 := by
    intro j hj
    have hjM : M < (j : ℕ) := by
      by_contra hle
      push Not at hle
      have hk_lt : (j : ℕ) - 1 < M := by have := j.pos; omega
      refine hj (Finset.mem_image.mpr ⟨⟨(j : ℕ) - 1, hk_lt⟩, Finset.mem_univ _, ?_⟩)
      exact PNat.eq (by have := j.pos; dsimp; omega)
    rw [PersistenceLandscapeSpace.layer_sub,
      landscape_layer_eq_zero_of_card_lt (lt_of_le_of_lt hD' hjM),
      landscape_layer_eq_zero_of_card_lt (lt_of_le_of_lt hD hjM), sub_zero]
  rw [PersistenceLandscapeSpace.norm_sq_eq_tsum_integral,
    tsum_eq_sum (s := s) (fun j hj ↦ by simp [hlayer_zero j hj])]
  dsimp only [s]
  rw [Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Fin.ext (by
    have hval := congrArg PNat.val heq
    simpa using hval))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [PersistenceLandscapeSpace.layer_sub]

private lemma integrable_landscape_layer_sub_sq (D D' : PersistenceDiagram) (j : ℕ+) :
    Integrable (fun t : ℝ ↦ (D'.landscape.layer j t - D.landscape.layer j t) ^ 2) := by
  let g := (D'.landscape - D.landscape).layer j
  have hsq : (fun t : ℝ ↦ (D'.landscape.layer j t - D.landscape.layer j t) ^ 2) =
      fun t : ℝ ↦ (g * g) t := by
    ext t
    change (D'.landscape.layer j t - D.landscape.layer j t) ^ 2 = g t * g t
    dsimp only [g]
    rw [PersistenceLandscapeSpace.layer_sub]
    change _ = (D'.landscape.layer j t - D.landscape.layer j t) *
      (D'.landscape.layer j t - D.landscape.layer j t)
    ring
  rw [hsq]
  exact (g * g).continuous.integrable_of_hasCompactSupport (g * g).hasCompactSupport

private lemma integrable_tentFun_sub_sq (p q : ℝ × ℝ) :
    Integrable (fun t : ℝ ↦ (tentFun p t - tentFun q t) ^ 2) := by
  let g := tentFun p - tentFun q
  have hsq : (fun t : ℝ ↦ (tentFun p t - tentFun q t) ^ 2) = fun t : ℝ ↦ (g * g) t := by
    ext t
    change (tentFun p t - tentFun q t) ^ 2 = g t * g t
    dsimp only [g]
    change _ = (tentFun p t - tentFun q t) * (tentFun p t - tentFun q t)
    ring
  rw [hsq]
  exact (g * g).continuous.integrable_of_hasCompactSupport (g * g).hasCompactSupport

/-- **Bubenik's $2$-Wasserstein stability bound**: for any finite persistence diagrams `D, D'` with
`wassersteinDist 2 D D' ≤ 1`,
$\|\varphi(D') - \varphi(D)\|_2^2 \le 2 \bigl(W_\infty(D, \emptyset) + \tfrac{1}{3}\bigr)
\, W_2(D, D')^2$. -/
theorem norm_landscape_sub_sq_le_of_wassersteinDist_le_one {D D' : PersistenceDiagram}
    (hW : wassersteinDist 2 D D' ≤ 1) :
    ‖D'.landscape - D.landscape‖ ^ 2 ≤
      2 * (bottleneckDist D ∅ + 1 / 3) * wassersteinDist 2 D D' ^ 2 := by
  obtain ⟨γ, hγ⟩ := exists_isPerfectWassersteinMatching 2 D D'
  rw [isPerfectWassersteinMatching_iff] at hγ
  let M : ℕ := D.card + γ.leftPadCount
  let eL : (Fin D.card ⊕ Fin γ.leftPadCount) ≃ Fin M := finSumFinEquiv
  let eR : Fin M ≃ (Fin D'.card ⊕ Fin γ.rightPadCount) := eL.symm.trans γ.equiv
  have hcard_eq : M = D'.card + γ.rightPadCount := by
    have hfc := Fintype.card_congr eR
    simpa [Fintype.card_sum, Fintype.card_fin] using hfc
  let p : Fin M → ℝ × ℝ := fun i ↦ γ.leftPoint (eL.symm i)
  let q : Fin M → ℝ × ℝ := fun i ↦ γ.rightPoint (eR i)
  have hD_layer : ∀ (j : ℕ+) (t : ℝ),
      D.landscape.layer j t =
        descOrderStat (Finset.univ.val.map fun i : Fin M ↦ tentFun (p i) t) j :=
    fun j t ↦ by
      have hp_eq : (fun i : Fin M ↦ tentFun (p i) t) =
          fun i : Fin M ↦ tentFun (Sum.elim D.toFamily γ.leftPad (eL.symm i)) t := by
        ext i; dsimp only [p]; rw [γ.leftPoint_def]
      rw [hp_eq]
      exact (descOrderStat_map_padded_eq_landscape_layer D γ.leftPad γ.leftPad_mem_diagonal
        eL.symm j t).symm
  have hD'_layer : ∀ (j : ℕ+) (t : ℝ),
      D'.landscape.layer j t =
        descOrderStat (Finset.univ.val.map fun i : Fin M ↦ tentFun (q i) t) j :=
    fun j t ↦ by
      have hq_eq : (fun i : Fin M ↦ tentFun (q i) t) =
          fun i : Fin M ↦ tentFun (Sum.elim D'.toFamily γ.rightPad (eR i)) t := by
        ext i; dsimp only [q]; rw [γ.rightPoint_def]
      rw [hq_eq]
      exact (descOrderStat_map_padded_eq_landscape_layer D' γ.rightPad γ.rightPad_mem_diagonal
        eR j t).symm
  have hnorm_eq := norm_landscape_sub_sq_eq_sum_integral (M := M) (D := D) (D' := D')
    (Nat.le_add_right D.card γ.leftPadCount) (hcard_eq ▸ Nat.le_add_right D'.card γ.rightPadCount)
  have hpoint : ∀ t : ℝ,
      (∑ k : Fin M, (D'.landscape.layer (Nat.succPNat k.1) t -
          D.landscape.layer (Nat.succPNat k.1) t) ^ 2) ≤
        ∑ i : Fin M, (tentFun (p i) t - tentFun (q i) t) ^ 2 := fun t ↦ by
    have hrearr := sum_descOrderStat_sub_sq_le M
      (fun i ↦ tentFun (q i) t) (fun i ↦ tentFun (p i) t)
    have hlhs : (∑ k : Fin M, (D'.landscape.layer (Nat.succPNat k.1) t -
        D.landscape.layer (Nat.succPNat k.1) t) ^ 2) =
        ∑ k : Fin M,
          (descOrderStat (Finset.univ.val.map fun i : Fin M ↦ tentFun (q i) t)
              ⟨k.1 + 1, Nat.succ_pos _⟩ -
            descOrderStat (Finset.univ.val.map fun i : Fin M ↦ tentFun (p i) t)
              ⟨k.1 + 1, Nat.succ_pos _⟩) ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        change (D'.landscape.layer (Nat.succPNat k.1) t -
            D.landscape.layer (Nat.succPNat k.1) t) ^ 2 =
          (descOrderStat (Finset.univ.val.map fun i : Fin M ↦ tentFun (q i) t)
              (Nat.succPNat k.1) -
            descOrderStat (Finset.univ.val.map fun i : Fin M ↦ tentFun (p i) t)
              (Nat.succPNat k.1)) ^ 2
        rw [hD_layer, hD'_layer]
    have hrhs : (∑ i : Fin M, (tentFun (q i) t - tentFun (p i) t) ^ 2) =
        ∑ i : Fin M, (tentFun (p i) t - tentFun (q i) t) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ sub_sq_comm _ _
    rw [hlhs, ← hrhs]
    exact hrearr
  have hW_sq : wassersteinDist 2 D D' ^ 2 = ∑ i : Fin M, dist (p i) (q i) ^ 2 := by
    have hrpow := γ.wassersteinCost_rpow (by norm_num : (0 : ℝ) < 2)
    rw [hγ] at hrpow
    have h2 : wassersteinDist 2 D D' ^ 2 = wassersteinDist 2 D D' ^ (2 : ℝ) := by norm_cast
    rw [h2, hrpow]
    refine (Fintype.sum_equiv eL.symm _ _ fun i ↦ ?_).symm
    have hsq : dist (p i) (q i) ^ 2 = dist (p i) (q i) ^ (2 : ℝ) := by norm_cast
    rw [hsq]
    rfl
  have hp_bd : ∀ i : Fin M, (p i).1 ≤ (p i).2 ∧ (p i).2 - (p i).1 ≤ 2 * bottleneckDist D ∅ := by
    intro i
    dsimp only [p]
    rcases eL.symm i with j | l
    · rw [γ.leftPoint_inl]
      have hmem := D.toFamily_mem j
      exact ⟨(D.toFamily_fst_lt_snd j).le, by linarith [le_bottleneckDist_empty_right_of_mem hmem]⟩
    · rw [γ.leftPoint_inr]
      have hdiag : (γ.leftPad l).1 = (γ.leftPad l).2 := γ.leftPad_mem_diagonal l
      exact ⟨le_of_eq hdiag, by linarith [bottleneckDist_nonneg D ∅]⟩
  have hdist_le_one : ∀ i : Fin M, dist (p i) (q i) ≤ 1 := by
    intro i
    have hsq_le : dist (p i) (q i) ^ 2 ≤ 1 := by
      have hterm : dist (p i) (q i) ^ 2 ≤ ∑ j : Fin M, dist (p j) (q j) ^ 2 :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (dist (p j) (q j))) (Finset.mem_univ i)
      have hW_nonneg : 0 ≤ wassersteinDist 2 D D' := wassersteinDist_nonneg 2 D D'
      have hW_sq_le : wassersteinDist 2 D D' ^ 2 ≤ 1 := by nlinarith
      exact hterm.trans (hW_sq ▸ hW_sq_le)
    nlinarith [dist_nonneg (x := p i) (y := q i)]
  calc ‖D'.landscape - D.landscape‖ ^ 2
      = ∑ k : Fin M, ∫ t : ℝ,
          (D'.landscape.layer (Nat.succPNat k.1) t -
            D.landscape.layer (Nat.succPNat k.1) t) ^ 2 := hnorm_eq
    _ = ∫ t : ℝ, ∑ k : Fin M,
          (D'.landscape.layer (Nat.succPNat k.1) t -
            D.landscape.layer (Nat.succPNat k.1) t) ^ 2 :=
        (integral_finsetSum Finset.univ fun k _ ↦
          integrable_landscape_layer_sub_sq D D' (Nat.succPNat k.1)).symm
    _ ≤ ∫ t : ℝ, ∑ i : Fin M, (tentFun (p i) t - tentFun (q i) t) ^ 2 :=
        integral_mono
          (integrable_finsetSum Finset.univ fun k _ ↦
            integrable_landscape_layer_sub_sq D D' (Nat.succPNat k.1))
          (integrable_finsetSum Finset.univ fun i _ ↦ integrable_tentFun_sub_sq (p i) (q i))
          hpoint
    _ = ∑ i : Fin M, ∫ t : ℝ, (tentFun (p i) t - tentFun (q i) t) ^ 2 :=
        integral_finsetSum Finset.univ fun i _ ↦ integrable_tentFun_sub_sq (p i) (q i)
    _ ≤ ∑ i : Fin M,
          (((p i).2 - (p i).1) * dist (p i) (q i) ^ 2 + (2 / 3) * dist (p i) (q i) ^ 3) :=
        Finset.sum_le_sum fun i _ ↦ integral_tentFun_sub_sq_le (hp_bd i).1
    _ ≤ ∑ i : Fin M, (2 * (bottleneckDist D ∅ + 1 / 3) * dist (p i) (q i) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 : ((p i).2 - (p i).1) * dist (p i) (q i) ^ 2 ≤
            2 * bottleneckDist D ∅ * dist (p i) (q i) ^ 2 :=
          mul_le_mul_of_nonneg_right (hp_bd i).2 (sq_nonneg _)
        have h2 : dist (p i) (q i) ^ 3 ≤ dist (p i) (q i) ^ 2 := by
          have hpow : dist (p i) (q i) ^ 3 = dist (p i) (q i) * dist (p i) (q i) ^ 2 := by ring
          rw [hpow]
          exact mul_le_of_le_one_left (sq_nonneg _) (hdist_le_one i)
        linarith
    _ = 2 * (bottleneckDist D ∅ + 1 / 3) * wassersteinDist 2 D D' ^ 2 := by
        rw [← Finset.mul_sum, ← hW_sq]

/-- Quantitative local $W_2$-Lipschitz stability bound for `PersistenceDiagram.landscape`: whenever
`wassersteinDist 2 D D' ≤ 1`,
$\|\varphi(D') - \varphi(D)\|_2 \le \sqrt{2(W_\infty(D, \emptyset) + 1/3)}\, W_2(D, D')$. -/
theorem norm_landscape_sub_le_of_wassersteinDist_le_one {D D' : PersistenceDiagram}
    (hW : wassersteinDist 2 D D' ≤ 1) :
    ‖D'.landscape - D.landscape‖ ≤
      Real.sqrt (2 * (bottleneckDist D ∅ + 1 / 3)) * wassersteinDist 2 D D' := by
  have hC : 0 ≤ 2 * (bottleneckDist D ∅ + 1 / 3) := by
    linarith [bottleneckDist_nonneg D ∅]
  have hsq := Real.sqrt_le_sqrt (norm_landscape_sub_sq_le_of_wassersteinDist_le_one hW)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hC,
    Real.sqrt_sq (wassersteinDist_nonneg 2 D D')] at hsq
  exact hsq

/-- **Continuity of the persistence landscape map**:
`PersistenceDiagram.landscape : PersistenceDiagram → PersistenceLandscapeSpace` is continuous with
respect to the $2$-Wasserstein metric on `PersistenceDiagram` and the $L^2$-norm on
`PersistenceLandscapeSpace`. -/
theorem continuous_landscape : Continuous PersistenceDiagram.landscape := by
  rw [Metric.continuous_iff]
  intro D ε hε
  let C : ℝ := Real.sqrt (2 * (bottleneckDist D ∅ + 1 / 3))
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (by linarith [bottleneckDist_nonneg D ∅])
  refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC_pos), fun D' hD' ↦ ?_⟩
  have hdist : wassersteinDist 2 D D' < min 1 (ε / C) := by
    rwa [← dist_eq_wassersteinDist_two, dist_comm]
  have hW_le : wassersteinDist 2 D D' ≤ 1 := (hdist.trans_le (min_le_left _ _)).le
  have hbound := norm_landscape_sub_le_of_wassersteinDist_le_one hW_le
  have hlt : C * wassersteinDist 2 D D' < ε := by
    calc C * wassersteinDist 2 D D'
        < C * (ε / C) := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  rw [dist_eq_norm]
  exact hbound.trans_lt hlt

end Stability

end PersistenceDiagram

/-! ### Benchmark witnesses and non-vacuity checks -/

section Benchmarks

open _root_.AlgebraicTopology (diagonalProj dist_diagonalProj)

/-- Concrete strict-contraction witness for `sum_descOrderStat_sub_sq_le`: reversing
`(3, 1)` to `(1, 3)` yields $L^2$-distance `0` after sorting versus `8` before sorting. -/
private theorem sum_descOrderStat_sub_sq_strict_witness :
    let a : Fin 2 → ℝ := ![3, 1]
    let b : Fin 2 → ℝ := ![1, 3]
    (∑ k : Fin 2, (descOrderStat (Finset.univ.val.map a) ⟨k.1 + 1, Nat.succ_pos _⟩ -
        descOrderStat (Finset.univ.val.map b) ⟨k.1 + 1, Nat.succ_pos _⟩) ^ 2 = 0) ∧
      (∑ i : Fin 2, (a i - b i) ^ 2 = 8) := by
  intro a b
  have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have huniv_val : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ {1} := by
    rw [h01, Finset.insert_val_of_notMem (by decide), Finset.singleton_val]
  have ha : Finset.univ.val.map a = {(3 : ℝ), 1} := by
    rw [huniv_val, Multiset.map_cons, Multiset.map_singleton]
    have ha0 : a 0 = 3 := rfl
    have ha1 : a 1 = 1 := rfl
    rw [ha0, ha1]; rfl
  have hb : Finset.univ.val.map b = {(3 : ℝ), 1} := by
    rw [huniv_val, Multiset.map_cons, Multiset.map_singleton]
    have hb0 : b 0 = 1 := rfl
    have hb1 : b 1 = 3 := rfl
    rw [hb0, hb1]
    exact Multiset.pair_comm 1 3
  refine ⟨?_, ?_⟩
  · simp [ha, hb]
  · simp [Fin.sum_univ_two, a, b]; norm_num

private lemma wassersteinDist_singleton_zero_two_five_halves :
    wassersteinDist 2
      (PersistenceDiagram.singleton ((0 : ℝ), 2) (by norm_num))
      (PersistenceDiagram.singleton ((0 : ℝ), 5 / 2) (by norm_num)) = 1 / 2 := by
  let D := PersistenceDiagram.singleton ((0 : ℝ), 2) (by norm_num)
  let D' := PersistenceDiagram.singleton ((0 : ℝ), 5 / 2) (by norm_num)
  change wassersteinDist 2 D D' = 1 / 2
  have hcard : D.card = 1 := PersistenceDiagram.card_singleton _ _
  have hcard' : D'.card = 1 := PersistenceDiagram.card_singleton _ _
  let i₀ : Fin D.card := ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩
  let j₀ : Fin D'.card := ⟨0, by rw [hcard']; exact Nat.zero_lt_one⟩
  have hi_eq : ∀ i : Fin D.card, i = i₀ := fun i ↦
    Fin.ext (by have hi : i.1 < 1 := hcard ▸ i.isLt; omega)
  have hj_eq : ∀ j : Fin D'.card, j = j₀ := fun j ↦
    Fin.ext (by have hj : j.1 < 1 := hcard' ▸ j.isLt; omega)
  have hfam : ∀ i : Fin D.card, D.toFamily i = (0, 2) := fun i ↦ by
    have hmem := (PersistenceDiagram.mem_iff).mp (D.toFamily_mem i)
    rw [PersistenceDiagram.singleton_points] at hmem
    exact Multiset.mem_singleton.mp hmem
  have hfam' : ∀ j : Fin D'.card, D'.toFamily j = (0, 5 / 2) := fun j ↦ by
    have hmem := (PersistenceDiagram.mem_iff).mp (D'.toFamily_mem j)
    rw [PersistenceDiagram.singleton_points] at hmem
    exact Multiset.mem_singleton.mp hmem
  have hdist_pts : dist ((0 : ℝ), (2 : ℝ)) ((0 : ℝ), 5 / 2) = 1 / 2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  apply le_antisymm
  · let e : Fin D.card ≃ Fin D'.card := Fintype.equivOfCardEq (by rw [hcard, hcard'])
    refine (wassersteinDist_le_wassersteinMatchingCost 2 D D' e.toPEquiv).trans ?_
    rw [wassersteinMatchingCost_def]
    have huniv₁ : (Finset.univ : Finset (Fin D.card)) = {i₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i₀, fun i _ ↦ hi_eq i⟩
    have huniv₂ : (Finset.univ : Finset (Fin D'.card)) = {j₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ j₀, fun j _ ↦ hj_eq j⟩
    have hsymm_some : (e.toPEquiv).symm j₀ = some (e.symm j₀) := by
      rw [← Equiv.toPEquiv_symm]; rfl
    rw [huniv₁, huniv₂, Finset.sum_singleton, Finset.sum_singleton, Equiv.toPEquiv_apply,
      hsymm_some]
    dsimp only
    rw [hfam i₀, hfam' (e i₀), hdist_pts]
    norm_num
  · rw [le_wassersteinDist_iff]
    intro m
    rw [wassersteinMatchingCost_def]
    have hle_inner : (1 / 2 : ℝ) ^ (2 : ℝ) ≤
        (∑ i : Fin D.card, match m i with
            | some j => dist (D.toFamily i) (D'.toFamily j) ^ (2 : ℝ)
            | none => dist (D.toFamily i) (diagonalProj (D.toFamily i)) ^ (2 : ℝ)) +
          (∑ j : Fin D'.card, match m.symm j with
            | some _ => 0
            | none => dist (D'.toFamily j) (diagonalProj (D'.toFamily j)) ^ (2 : ℝ)) := by
      have hsum2_nonneg : 0 ≤ ∑ j : Fin D'.card, match m.symm j with
          | some _ => (0 : ℝ)
          | none => dist (D'.toFamily j) (diagonalProj (D'.toFamily j)) ^ (2 : ℝ) :=
        Finset.sum_nonneg fun j _ ↦ by
          rcases m.symm j with _ | _ <;> [exact Real.rpow_nonneg dist_nonneg _; exact le_rfl]
      have hterm1 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ match m i₀ with
          | some j => dist (D.toFamily i₀) (D'.toFamily j) ^ (2 : ℝ)
          | none => dist (D.toFamily i₀) (diagonalProj (D.toFamily i₀)) ^ (2 : ℝ) := by
        rcases m i₀ with _ | j <;> dsimp only
        · rw [hfam i₀, dist_diagonalProj]
          norm_num
        · rw [hfam i₀, hfam' j, hdist_pts]
      have hsum1 : (match m i₀ with
            | some j => dist (D.toFamily i₀) (D'.toFamily j) ^ (2 : ℝ)
            | none => dist (D.toFamily i₀) (diagonalProj (D.toFamily i₀)) ^ (2 : ℝ)) ≤
          ∑ i : Fin D.card, match m i with
            | some j => dist (D.toFamily i) (D'.toFamily j) ^ (2 : ℝ)
            | none => dist (D.toFamily i) (diagonalProj (D.toFamily i)) ^ (2 : ℝ) :=
        Finset.single_le_sum (f := fun i : Fin D.card ↦ match m i with
            | some j => dist (D.toFamily i) (D'.toFamily j) ^ (2 : ℝ)
            | none => dist (D.toFamily i) (diagonalProj (D.toFamily i)) ^ (2 : ℝ))
          (fun i _ ↦ by rcases m i with _ | _ <;> exact Real.rpow_nonneg dist_nonneg _)
          (Finset.mem_univ i₀)
      linarith
    have hpow : (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by norm_num
    exact le_trans (le_of_eq hpow) (Real.rpow_le_rpow (by norm_num) hle_inner (by norm_num))

private lemma norm_landscape_sub_sq_singleton_zero_two_five_halves :
    ‖(PersistenceDiagram.singleton ((0 : ℝ), 5 / 2) (by norm_num)).landscape -
      (PersistenceDiagram.singleton ((0 : ℝ), 2) (by norm_num)).landscape‖ ^ 2 = 1 / 4 := by
  let D := PersistenceDiagram.singleton ((0 : ℝ), 2) (by norm_num)
  let D' := PersistenceDiagram.singleton ((0 : ℝ), 5 / 2) (by norm_num)
  change ‖D'.landscape - D.landscape‖ ^ 2 = 1 / 4
  have hcard : D.card = 1 := PersistenceDiagram.card_singleton _ _
  have hcard' : D'.card = 1 := PersistenceDiagram.card_singleton _ _
  have hlayer_eval : ∀ (p : ℝ × ℝ) (hp : p.1 < p.2) (t : ℝ),
      (PersistenceDiagram.singleton p hp).landscape.layer 1 t = tentFun p t := fun p hp t ↦ by
    classical
    rw [PersistenceDiagram.landscape_layer_apply, PersistenceDiagram.singleton_points,
      Multiset.map_singleton, descOrderStat_def, Multiset.sort_singleton]
    rfl
  rw [PersistenceLandscapeSpace.norm_sq_eq_tsum_integral]
  have hsingle : (∑' j : ℕ+, ∫ t : ℝ, (D'.landscape - D.landscape).layer j t ^ 2) =
      ∫ t : ℝ, (D'.landscape - D.landscape).layer 1 t ^ 2 := by
    refine tsum_eq_single (1 : ℕ+) fun j hj ↦ ?_
    have hj1 : 1 < (j : ℕ) := lt_of_le_of_ne j.pos (fun h ↦ hj (PNat.eq h.symm))
    rw [PersistenceLandscapeSpace.layer_sub,
      PersistenceDiagram.landscape_layer_eq_zero_of_card_lt (hcard' ▸ hj1),
      PersistenceDiagram.landscape_layer_eq_zero_of_card_lt (hcard ▸ hj1)]
    simp
  rw [hsingle]
  have hfun : (fun t : ℝ ↦ (D'.landscape - D.landscape).layer 1 t ^ 2) =
      fun t : ℝ ↦ (tentFun (0, 5 / 2) t - tentFun (0, 2) t) ^ 2 := by
    ext t
    rw [PersistenceLandscapeSpace.layer_sub]
    change (D'.landscape.layer 1 t - D.landscape.layer 1 t) ^ 2 = _
    rw [hlayer_eval _ _, hlayer_eval _ _]
  rw [hfun]
  let g : ℝ → ℝ := fun t ↦ (tentFun (0, 5 / 2) t - tentFun (0, 2) t) ^ 2
  have hg_cont : Continuous g :=
    ((tentFun ((0 : ℝ), 5 / 2)).continuous.sub (tentFun ((0 : ℝ), 2)).continuous).pow 2
  have hcompl : ∀ t : ℝ, t ∉ Set.Icc (0 : ℝ) (5 / 2) → g t = 0 := fun t ht ↦ by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    dsimp only [g]
    rcases ht with hlt | hgt
    · rw [tentFun_eq_zero_of_le_fst hlt.le, tentFun_eq_zero_of_le_fst hlt.le,
        sub_self, zero_pow two_ne_zero]
    · rw [tentFun_eq_zero_of_snd_le hgt.le, tentFun_eq_zero_of_snd_le (by linarith),
        sub_self, zero_pow two_ne_zero]
  have hint_full : (∫ t : ℝ, g t) = ∫ t in (0 : ℝ)..(5 / 2), g t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
  have h01 : (∫ t in (0 : ℝ)..1, g t) = 0 := by
    have hcongr : (∫ t in (0 : ℝ)..1, g t) = ∫ _t in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht
        dsimp only [g]
        rw [tentFun_eq_sub_left ht.1 (by linarith), tentFun_eq_sub_left ht.1 (by linarith),
          sub_self, zero_pow two_ne_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have h1_54 : (∫ t in (1 : ℝ)..(5 / 4), g t) = 1 / 48 := by
    have hcongr : (∫ t in (1 : ℝ)..(5 / 4), g t) =
        ∫ t in (1 : ℝ)..(5 / 4), 4 * (t - 1) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht
        dsimp only [g]
        rw [tentFun_eq_sub_left (by linarith) (by linarith),
          tentFun_eq_sub_right (by linarith) (by linarith)]
        ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) 1, integral_pow]
    norm_num
  have h54_2 : (∫ t in (5 / 4 : ℝ)..2, g t) = 3 / 16 := by
    have hcongr : (∫ t in (5 / 4 : ℝ)..2, g t) = ∫ _t in (5 / 4 : ℝ)..2, (1 / 4 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht
        dsimp only [g]
        rw [tentFun_eq_sub_right (by linarith) (by linarith),
          tentFun_eq_sub_right (by linarith) ht.2]
        norm_num
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have h2_52 : (∫ t in (2 : ℝ)..(5 / 2), g t) = 1 / 24 := by
    have hcongr : (∫ t in (2 : ℝ)..(5 / 2), g t) =
        ∫ t in (2 : ℝ)..(5 / 2), (5 / 2 - t) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num), Set.mem_Icc] at ht
        dsimp only [g]
        rw [tentFun_eq_sub_right (by linarith) ht.2, tentFun_eq_zero_of_snd_le ht.1]
        ring
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ 2) (5 / 2),
      integral_pow]
    norm_num
  have hsplit1 : (∫ t in (0 : ℝ)..(5 / 4), g t) =
      (∫ t in (0 : ℝ)..1, g t) + ∫ t in (1 : ℝ)..(5 / 4), g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 1) (hg_cont.intervalIntegrable 1 (5 / 4))).symm
  have hsplit2 : (∫ t in (0 : ℝ)..2, g t) =
      (∫ t in (0 : ℝ)..(5 / 4), g t) + ∫ t in (5 / 4 : ℝ)..2, g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 (5 / 4)) (hg_cont.intervalIntegrable (5 / 4) 2)).symm
  have hsplit3 : (∫ t in (0 : ℝ)..(5 / 2), g t) =
      (∫ t in (0 : ℝ)..2, g t) + ∫ t in (2 : ℝ)..(5 / 2), g t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable 0 2) (hg_cont.intervalIntegrable 2 (5 / 2))).symm
  rw [hint_full, hsplit3, hsplit2, hsplit1, h01, h1_54, h54_2, h2_52]
  norm_num

/-- Concrete non-vacuity benchmark for `norm_landscape_sub_sq_le_of_wassersteinDist_le_one` and
`integral_tentFun_sub_sq_le` on `D = singleton (0, 2)` and `D' = singleton (0, 5 / 2)`:
$W_2(D, D') = \frac{1}{2} \le 1$, $W_\infty(D, \emptyset) = 1$,
$\|\varphi(D') - \varphi(D)\|_2^2 = \frac{1}{4} \le \frac{2}{3}$. -/
private theorem PersistenceDiagram.stability_singleton_witness :
    let D := PersistenceDiagram.singleton ((0 : ℝ), 2) (by norm_num)
    let D' := PersistenceDiagram.singleton ((0 : ℝ), 5 / 2) (by norm_num)
    wassersteinDist 2 D D' = 1 / 2 ∧ bottleneckDist D ∅ = 1 ∧
      ‖D'.landscape - D.landscape‖ ^ 2 = 1 / 4 ∧
      2 * (bottleneckDist D ∅ + 1 / 3) * wassersteinDist 2 D D' ^ 2 = 2 / 3 ∧
      ‖D'.landscape - D.landscape‖ ^ 2 ≤
        2 * (bottleneckDist D ∅ + 1 / 3) * wassersteinDist 2 D D' ^ 2 := by
  intro D D'
  have hW : wassersteinDist 2 D D' = 1 / 2 :=
    wassersteinDist_singleton_zero_two_five_halves
  have hB : bottleneckDist D ∅ = 1 := by
    have hcard : D.card = 1 := PersistenceDiagram.card_singleton _ _
    let i₀ : Fin D.card := ⟨0, by rw [hcard]; exact Nat.zero_lt_one⟩
    have hfam : ∀ i : Fin D.card, D.toFamily i = (0, 2) := fun i ↦ by
      have hmem := (PersistenceDiagram.mem_iff).mp (D.toFamily_mem i)
      rw [PersistenceDiagram.singleton_points] at hmem
      exact Multiset.mem_singleton.mp hmem
    have hne : (Finset.univ : Finset (Fin D.card)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    rw [bottleneckDist_empty_right, dite_eq_left hne]
    refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ by rw [hfam i]; norm_num) ?_
    have hle := Finset.le_sup' (fun i : Fin D.card ↦ ((D.toFamily i).2 - (D.toFamily i).1) / 2)
      (Finset.mem_univ i₀)
    rw [hfam i₀] at hle
    linarith
  have hnorm_sq : ‖D'.landscape - D.landscape‖ ^ 2 = 1 / 4 :=
    norm_landscape_sub_sq_singleton_zero_two_five_halves
  have hrhs : 2 * (bottleneckDist D ∅ + 1 / 3) * wassersteinDist 2 D D' ^ 2 = 2 / 3 := by
    rw [hB, hW]; norm_num
  exact ⟨hW, hB, hnorm_sq, hrhs,
    PersistenceDiagram.norm_landscape_sub_sq_le_of_wassersteinDist_le_one (by rw [hW]; norm_num)⟩

end Benchmarks

end PaperLib.AlgebraicTopology
