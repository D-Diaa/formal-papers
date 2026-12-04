module

public import PaperLib.Dynamics.ThermodynamicFormalism.ZeroTempGap.IrreducibleReduction

import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleOperator

/-!
# General SFT Zero-Temperature Dichotomy and Super-Exponential Obstruction

Strong induction on alphabet cardinality via closed reachable cuts, establishing the
zero-temperature pressure dichotomy and super-exponential asymptote obstruction for arbitrary
(possibly reducible or periodic) finite-alphabet shifts of finite type, together with concrete
witnesses on `FullRel (Fin 2)` and the reducible identity shift.

## Main declarations
- `Dynamics.sftTopologicalPressure_dichotomy`: general finite-alphabet SFT zero-temperature
  pressure dichotomy.
- `Dynamics.not_superexp_asymptote_sftTopologicalPressure`: impossibility of super-exponential
  strict convergence to a linear asymptote for any SFT and one-sided `ρ`-Hölder potential.
- Concrete witnesses: `Dynamics.witness_fullRel_fin_two_const`,
  `Dynamics.witness_fullRel_fin_two_indicator`, `Dynamics.witness_reducible_identity_fin_two`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped Matrix

namespace Dynamics

section Helpers

private lemma abs_smul_le {α : Type*} {f : α → ℝ} {M : ℝ} (hM : ∀ y, |f y| ≤ M) (c : ℝ) (y : α) :
    |(c • f) y| ≤ |c| * M := by
  simpa [abs_mul] using mul_le_mul_of_nonneg_left (hM y) (abs_nonneg c)

private lemma birkhoffSum_smul_apply {α : Type*} (f : α → α) (c : ℝ) (ψ : α → ℝ) (n : ℕ) (x : α) :
    birkhoffSum f (c • ψ) n x = c * birkhoffSum f ψ n x := by
  simp [birkhoffSum, Finset.mul_sum]

end Helpers

section GeneralSFT

private def embMarkov {A : Type*} {T : A → A → Prop} (S : Set A)
    (x : OneSidedMarkovSpace (fun u v : S ↦ T u.1 v.1)) : OneSidedMarkovSpace T :=
  ⟨fun n ↦ (x.1 n).1, fun n ↦ x.2 n⟩

private lemma embMarkov_shift {A : Type*} {T : A → A → Prop} (S : Set A)
    (x : OneSidedMarkovSpace (fun u v : S ↦ T u.1 v.1)) (k : ℕ) :
    (oneSidedMarkovShift T)^[k] (embMarkov S x) =
      embMarkov S ((oneSidedMarkovShift (fun u v : S ↦ T u.1 v.1))^[k] x) := by
  ext n; simp [embMarkov, oneSidedMarkovShift_iterate_val_apply]

private lemma isOneSidedHolder_comp_embMarkov {A : Type*} {T : A → A → Prop} (S : Set A)
    {ρ : ℝ} {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) :
    IsOneSidedHolder ρ (fun x : OneSidedMarkovSpace (fun u v : S ↦ T u.1 v.1) ↦
      φ (embMarkov S x)) := by
  refine (isOneSidedHolder_of_bounds hφ.1 (oneSidedSupNorm_nonneg φ)
    (oneSidedHolderSeminorm_nonneg hφ.1 φ)
    (fun x ↦ abs_apply_le_oneSidedSupNorm hφ (embMarkov S x)) fun n x y hxy ↦ ?_).1
  exact abs_sub_le_oneSidedHolderSeminorm_mul_pow hφ fun k hk ↦ congrArg Subtype.val (hxy k hk)

private lemma sftTransferOp_restrict_le {ι : Type*} [Fintype ι] {T : ι → ι → Prop} (S : Set ι)
    [Fintype S] (ψ : OneSidedMarkovSpace T → ℝ) (n : ℕ)
    (x : OneSidedMarkovSpace (fun u v : S ↦ T u.1 v.1)) :
    (sftTransferOp (fun u v : S ↦ T u.1 v.1) (fun y ↦ ψ (embMarkov S y)))^[n] (fun _ ↦ 1) x ≤
      (sftTransferOp T ψ)^[n] (fun _ ↦ 1) (embMarkov S x) := by
  classical
  rw [sftTransferOp_iterate_eq_sum_prefixes, sftTransferOp_iterate_eq_sum_prefixes]
  let f : (Fin n → S) → (Fin n → ι) := fun w j ↦ (w j).1
  have hinj : Function.Injective f := fun w₁ w₂ h ↦
    funext fun j ↦ Subtype.ext (congrFun h j)
  calc ∑ w : Fin n → S, (if h : IsOneSidedPrefix (fun u v : S ↦ T u.1 v.1) n x w then
          Real.exp (birkhoffSum (oneSidedMarkovShift _) (fun y ↦ ψ (embMarkov S y)) n
            (oneSidedPrefixCons w x h)) * 1
          else 0)
      = ∑ v ∈ Finset.univ.image f, (if h : IsOneSidedPrefix T n (embMarkov S x) v then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n
            (oneSidedPrefixCons v (embMarkov S x) h)) * 1 else 0) := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hiff : IsOneSidedPrefix (fun u v : S ↦ T u.1 v.1) n x w ↔
            IsOneSidedPrefix T n (embMarkov S x) (f w) := Iff.rfl
        by_cases h : IsOneSidedPrefix (fun u v : S ↦ T u.1 v.1) n x w
        · have h' : IsOneSidedPrefix T n (embMarkov S x) (f w) := hiff.mp h
          simp only [h, h', ↓reduceDIte, mul_one]; congr 1
          rw [birkhoffSum, birkhoffSum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1; rw [← embMarkov_shift]
          congr 1; ext k; by_cases hk : k < n
          · simp [embMarkov, oneSidedPrefixCons_val_of_lt _ _ _ hk, f]
          · simp [embMarkov, oneSidedPrefixCons_val_of_ge _ _ _ (not_lt.mp hk)]
        · have h' : ¬ IsOneSidedPrefix T n (embMarkov S x) (f w) := mt hiff.mpr h
          simp only [h, h', ↓reduceDIte]
    _ ≤ ∑ v : Fin n → ι, (if h : IsOneSidedPrefix T n (embMarkov S x) v then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n
            (oneSidedPrefixCons v (embMarkov S x) h)) * 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
          split_ifs <;> positivity

private lemma sftTopologicalPressure_restrict_le {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    (S : Set ι) [Fintype S] [Nonempty (OneSidedMarkovSpace (fun u v : S ↦ T u.1 v.1))]
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, |ψ y| ≤ M) :
    sftTopologicalPressure (fun u v : S ↦ T u.1 v.1) (fun y ↦ ψ (embMarkov S y)) ≤
      sftTopologicalPressure T ψ := by
  have : Nonempty (OneSidedMarkovSpace T) := ⟨embMarkov S (Classical.arbitrary _)⟩
  refine le_of_tendsto_of_tendsto (tendsto_log_sftPartitionSum_div (fun y ↦ hM (embMarkov S y)))
    (tendsto_log_sftPartitionSum_div hM) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hZ : sftPartitionSum (fun u v : S ↦ T u.1 v.1) (fun y ↦ ψ (embMarkov S y)) n ≤
      sftPartitionSum T ψ n := by
    rw [sftPartitionSum_def, sftPartitionSum_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    exact (sftTransferOp_restrict_le S ψ n x).trans (le_csSup
      (bddAbove_sftTransferOp_iterate_one (fun y ↦ le_trans (le_abs_self _) (hM y)) n)
      ⟨embMarkov S x, rfl⟩)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (sftPartitionSum_pos (fun y ↦ hM (embMarkov S y)) n) hZ) (Nat.cast_nonneg n)

private lemma sftTopologicalPressure_restrict_eq_of_all_mem {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} (S : Set ι) [Fintype S] [Nonempty (OneSidedMarkovSpace T)]
    (hall : ∀ x : OneSidedMarkovSpace T, ∀ n : ℕ, x.1 n ∈ S)
    {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ} (hM : ∀ y, |ψ y| ≤ M) :
    sftTopologicalPressure T ψ =
      sftTopologicalPressure (fun u v : S ↦ T u.1 v.1) (fun y ↦ ψ (embMarkov S y)) := by
  classical
  let lift (x : OneSidedMarkovSpace T) : OneSidedMarkovSpace (fun u v : S ↦ T u.1 v.1) :=
    ⟨fun n ↦ ⟨x.1 n, hall x n⟩, fun n ↦ x.2 n⟩
  have hlift_emb (x : OneSidedMarkovSpace T) : embMarkov S (lift x) = x := by
    ext n; rfl
  have : Nonempty (OneSidedMarkovSpace (fun u v : S ↦ T u.1 v.1)) := ⟨lift (Classical.arbitrary _)⟩
  refine le_antisymm ?_ (sftTopologicalPressure_restrict_le S hM)
  refine le_of_tendsto_of_tendsto (tendsto_log_sftPartitionSum_div hM)
    (tendsto_log_sftPartitionSum_div (fun y ↦ hM (embMarkov S y)))
    (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hZ : sftPartitionSum T ψ n ≤
      sftPartitionSum (fun u v : S ↦ T u.1 v.1) (fun y ↦ ψ (embMarkov S y)) n := by
    rw [sftPartitionSum_def, sftPartitionSum_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    refine le_trans ?_ (le_csSup
      (bddAbove_sftTransferOp_iterate_one
        (fun y ↦ le_trans (le_abs_self _) (hM (embMarkov S y))) n) ⟨lift x, rfl⟩)
    dsimp only; rw [sftTransferOp_iterate_eq_sum_prefixes, sftTransferOp_iterate_eq_sum_prefixes]
    have hallw : ∀ w : Fin n → ι, IsOneSidedPrefix T n x w → ∀ j : Fin n, w j ∈ S :=
      fun w hw j ↦ by
        have := hall (oneSidedPrefixCons w x hw) j.1
        rwa [oneSidedPrefixCons_val_of_lt _ _ _ j.2] at this
    let f : (Fin n → S) → (Fin n → ι) := fun w j ↦ (w j).1
    have hinj : Function.Injective f := fun _ _ h ↦ funext fun j ↦ Subtype.ext (congrFun h j)
    have hfilt : ∑ w : Fin n → ι, (if hw : IsOneSidedPrefix T n x w then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n (oneSidedPrefixCons w x hw)) * 1
          else 0) =
        ∑ w ∈ Finset.univ.filter (IsOneSidedPrefix T n x),
          (if hw : IsOneSidedPrefix T n x w then
            Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ n (oneSidedPrefixCons w x hw)) * 1
            else 0) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_).symm
      have hnp : ¬ IsOneSidedPrefix T n x w := fun hp ↦
        hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      simp only [hnp, ↓reduceDIte]
    rw [hfilt]
    have hsub : (Finset.univ.filter (IsOneSidedPrefix T n x)) ⊆ Finset.univ.image f := fun w hw ↦ by
      have hp := (Finset.mem_filter.mp hw).2
      exact Finset.mem_image.mpr ⟨fun j ↦ ⟨w j, hallw w hp j⟩, Finset.mem_univ _, rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
      split_ifs <;> positivity).trans_eq ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases h : IsOneSidedPrefix (fun u v : S ↦ T u.1 v.1) n (lift x) w
    · have h' : IsOneSidedPrefix T n x (f w) := by
        simpa [isOneSidedPrefix_iff, f, lift] using h
      simp only [h, h', ↓reduceDIte, mul_one]; congr 1
      rw [birkhoffSum, birkhoffSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; rw [← embMarkov_shift]
      congr 1; ext k; by_cases hk : k < n
      · simp [embMarkov, oneSidedPrefixCons_val_of_lt _ _ _ hk, f]
      · simp [embMarkov, oneSidedPrefixCons_val_of_ge _ _ _ (not_lt.mp hk), lift]
    · have h' : ¬ IsOneSidedPrefix T n x (f w) := by
        simpa [isOneSidedPrefix_iff, f, lift] using h
      simp only [h, h', ↓reduceDIte]
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (sftPartitionSum_pos hM n) hZ) (Nat.cast_nonneg n)

/-- Partition-sum exponential envelope `Z_n(ψ) ≤ C₀ * exp (n * (P(ψ) + ε))` for any `ε > 0`. -/
private lemma exists_partitionSum_envelope {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ψ : OneSidedMarkovSpace T → ℝ} {M : ℝ}
    (hM : ∀ y, |ψ y| ≤ M) {P : ℝ} (hP : sftTopologicalPressure T ψ < P) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ n : ℕ, sftPartitionSum T ψ n ≤ C₀ * Real.exp ((n : ℝ) * P) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_log_sftPartitionSum_div hM).eventually (gt_mem_nhds hP))
  let vals : Finset ℝ := (Finset.range (N + 1)).image fun n ↦
    sftPartitionSum T ψ n * Real.exp (-((n : ℝ) * P))
  let C₀ : ℝ := max 1 (Finset.sup' (insert 1 vals) (Finset.insert_nonempty _ _) id)
  refine ⟨C₀, le_max_left _ _, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · cases n with
    | zero =>
      have hmem : sftPartitionSum T ψ 0 * Real.exp (-(((0 : ℕ) : ℝ) * P)) ∈ insert 1 vals :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
      have hle : sftPartitionSum T ψ 0 * Real.exp (-(((0 : ℕ) : ℝ) * P)) ≤ C₀ :=
        (Finset.le_sup' id hmem).trans (le_max_right 1 _)
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (((0 : ℕ) : ℝ) * P)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    | succ m =>
      have hlog : Real.log (sftPartitionSum T ψ (m + 1)) / ((m + 1 : ℕ) : ℝ) < P := hN (m + 1) hn
      have hm_pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have h1 : Real.log (sftPartitionSum T ψ (m + 1)) < ((m + 1 : ℕ) : ℝ) * P := by
        simpa [mul_comm] using (div_lt_iff₀ hm_pos).mp hlog
      have h2 : sftPartitionSum T ψ (m + 1) ≤ Real.exp (((m + 1 : ℕ) : ℝ) * P) := by
        rw [← Real.log_le_iff_le_exp (sftPartitionSum_pos hM (m + 1))]; exact h1.le
      exact h2.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · have hmem : sftPartitionSum T ψ n * Real.exp (-((n : ℝ) * P)) ∈ insert 1 vals :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
    have hle : sftPartitionSum T ψ n * Real.exp (-((n : ℝ) * P)) ≤ C₀ :=
      (Finset.le_sup' id hmem).trans (le_max_right 1 _)
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos ((n : ℝ) * P)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

private abbrev closedCutAinf {ι : Type*} (T : ι → ι → Prop) (B : Set ι) : Set ι :=
  {a : ι | ∃ y : OneSidedMarkovSpace (fun u v : (Bᶜ : Set ι) ↦ T u.1 v.1), (y.1 0).1 = a}

private lemma closedCut_acyclic_le {ι : Type*} [Fintype ι] {T : ι → ι → Prop} (B : Set ι) {L : ℕ}
    (v : Fin L → ι)
    (hv : ∀ j : ℕ, (hj : j + 1 < L) → T (v ⟨j, by omega⟩) (v ⟨j + 1, hj⟩))
    (hA_v : ∀ j : Fin L, v j ∈ (Bᶜ : Set ι)) (hni : ∀ j : Fin L, v j ∉ closedCutAinf T B) :
    L ≤ Fintype.card ι := by
  by_contra hlt
  have hgt : Fintype.card ι < Fintype.card (Fin L) := by simp; omega
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt v hgt
  wlog hlt_ij : i.1 < j.1 generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by have := Fin.val_ne_of_ne hij_ne; omega)
  let per := j.1 - i.1
  have hper : 0 < per := by omega
  let cyc : ℕ → (Bᶜ : Set ι) :=
    fun n ↦ ⟨v ⟨i.1 + n % per, by have := Nat.mod_lt n hper; omega⟩, hA_v _⟩
  have hcyc : ∀ n : ℕ, T (cyc n).1 (cyc (n + 1)).1 := fun n ↦ by
    dsimp only [cyc]
    let s := n % per
    have hs : s < per := Nat.mod_lt n hper
    by_cases h1 : s + 1 < per
    · have hn1 : (n + 1) % per = s + 1 := by
        have := Nat.div_add_mod' n per
        have : n + 1 = n / per * per + (s + 1) := by omega
        rw [this, mul_comm (n / per) per, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      simpa [hn1, Nat.add_assoc] using hv (i.1 + s) (by omega)
    · have hse : s + 1 = per := by omega
      have hn1 : (n + 1) % per = 0 := by
        have := Nat.div_add_mod' n per
        have : n + 1 = (n / per + 1) * per := by rw [add_mul, one_mul]; omega
        rw [this, Nat.mul_mod_left]
      have hlast : v ⟨i.1 + s + 1, by omega⟩ = v ⟨i.1 + (n + 1) % per, by omega⟩ := by
        simp only [hn1, add_zero]; convert hij_eq.symm using 2; exact Fin.ext (by simp; omega)
      rw [← hlast]; exact hv (i.1 + s) (by omega)
  exact hni i ⟨⟨cyc, hcyc⟩, by simp [cyc]⟩

private noncomputable def closedCutK2 {ι : Type*} {n : ℕ} (B : Set ι) (w : Fin n → ι) : ℕ := by
  classical
  exact if h : (Finset.univ.filter fun j : Fin n ↦ w j ∈ B).Nonempty
    then ((Finset.univ.filter fun j : Fin n ↦ w j ∈ B).min' h).1 else n

private noncomputable def closedCutK1 {ι : Type*} (T : ι → ι → Prop) {n : ℕ} (B : Set ι)
    (w : Fin n → ι) : ℕ := by
  classical
  exact if h : (Finset.univ.filter fun j : Fin n ↦
      j.1 < closedCutK2 B w ∧ w j ∉ closedCutAinf T B).Nonempty
    then ((Finset.univ.filter fun j : Fin n ↦
      j.1 < closedCutK2 B w ∧ w j ∉ closedCutAinf T B).min' h).1
    else closedCutK2 B w

private lemma closedCutK_le {ι : Type*} (T : ι → ι → Prop) {n : ℕ} (B : Set ι) (w : Fin n → ι) :
    closedCutK1 T B w ≤ closedCutK2 B w ∧ closedCutK2 B w ≤ n := by
  classical
  constructor
  · dsimp only [closedCutK1]; split_ifs with h
    · exact ((Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1).le
    · exact le_rfl
  · dsimp only [closedCutK2]; split_ifs with h
    · exact ((Finset.univ.filter _).min' h).2.le
    · exact le_rfl

private lemma closedCut_zones {ι : Type*} {T : ι → ι → Prop} {B : Set ι}
    (hB_cl : ∀ a ∈ B, ∀ b, T a b → b ∈ B) {n : ℕ} {x : OneSidedMarkovSpace T} {w : Fin n → ι}
    (hwp : IsOneSidedPrefix T n x w) :
    let k₁ := closedCutK1 T B w
    let k₂ := closedCutK2 B w
    (∀ j : Fin n, j.1 < k₁ → w j ∈ closedCutAinf T B) ∧
    (∀ j : Fin n, j.1 < k₂ → w j ∈ (Bᶜ : Set ι)) ∧
    (∀ j : Fin n, k₁ ≤ j.1 → j.1 < k₂ → w j ∉ closedCutAinf T B) ∧
    (∀ j : Fin n, k₂ ≤ j.1 → w j ∈ B) := by
  classical
  intro k₁ k₂
  have hAinf_back {a b : ι} (ha : a ∈ (Bᶜ : Set ι)) (hb : b ∈ closedCutAinf T B) (hab : T a b) :
      a ∈ closedCutAinf T B := by
    obtain ⟨y, hy⟩ := hb
    exact ⟨oneSidedMarkovCons (T := fun u v : (Bᶜ : Set ι) ↦ T u.1 v.1) ⟨a, ha⟩ y
      (by dsimp; rw [hy]; exact hab), rfl⟩
  have hA_lt : ∀ j : Fin n, j.1 < k₂ → w j ∈ (Bᶜ : Set ι) := fun j hj hjB ↦ by
    have hne : (Finset.univ.filter fun i : Fin n ↦ w i ∈ B).Nonempty :=
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB⟩⟩
    have hle : k₂ ≤ j.1 := by
      dsimp [k₂, closedCutK2]; simp only [hne, ↓reduceDIte]
      exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB⟩)
    omega
  have hB_ge : ∀ j : Fin n, k₂ ≤ j.1 → w j ∈ B := fun j hj ↦ by
    have hne : (Finset.univ.filter fun i : Fin n ↦ w i ∈ B).Nonempty := by
      by_contra hempty; have : k₂ = n := by dsimp [k₂, closedCutK2]; simp [hempty]
      omega
    have hminB : w ((Finset.univ.filter fun i : Fin n ↦ w i ∈ B).min' hne) ∈ B :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hmin_eq : ((Finset.univ.filter fun i : Fin n ↦ w i ∈ B).min' hne).1 = k₂ := by
      simp [k₂, closedCutK2, hne]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj; clear hj
    induction d generalizing j with
    | zero =>
      rw [show j = (Finset.univ.filter fun i : Fin n ↦ w i ∈ B).min' hne from Fin.ext (by omega)]
      exact hminB
    | succ m ih =>
      have hprev := ih ⟨k₂ + m, by have := j.2; omega⟩ rfl
      have hst := (isOneSidedPrefix_iff.mp hwp).1 (k₂ + m) (by have := j.2; omega)
      rw [show j = ⟨k₂ + m + 1, by have := j.2; omega⟩ from Fin.ext (by simp; omega)]
      exact hB_cl _ hprev _ hst
  have hAinf_lt : ∀ j : Fin n, j.1 < k₁ → w j ∈ closedCutAinf T B := fun j hj ↦ by
    by_contra hni
    have hk12 : k₁ ≤ k₂ := (closedCutK_le T B w).1
    have hle : k₁ ≤ j.1 := by
      dsimp only [k₁, closedCutK1]; split_ifs with hne
      · exact Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hni⟩)
      · exact absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hni⟩⟩ hne
    omega
  have hni_mid : ∀ j : Fin n, k₁ ≤ j.1 → j.1 < k₂ → w j ∉ closedCutAinf T B := fun j hj1 hj2 ↦ by
    dsimp only [k₁, closedCutK1] at hj1
    split_ifs at hj1 with hne
    · have hmin_ni := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2.2
      set m₀ := Finset.min' _ hne
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj1; clear hj1
      induction d generalizing j with
      | zero =>
        rw [show j = m₀ from Fin.ext (by omega)]
        exact hmin_ni
      | succ m ih =>
        intro hj_in
        have hprev := ih ⟨m₀.1 + m, by omega⟩ (by simp; omega) rfl
        have hst := (isOneSidedPrefix_iff.mp hwp).1 (m₀.1 + m) (by omega)
        rw [show (⟨m₀.1 + m + 1, by omega⟩ : Fin n) = j from Fin.ext (by simp; omega)] at hst
        exact hprev (hAinf_back (hA_lt ⟨m₀.1 + m, by omega⟩ (by simp; omega)) hj_in hst)
    · omega
  exact ⟨hAinf_lt, hA_lt, hni_mid, hB_ge⟩

private lemma exists_closedCut_rightB_factor {ι : Type*} {T : ι → ι → Prop} (B : Set ι) [Fintype B]
    (hB_cl : ∀ a ∈ B, ∀ b, T a b → b ∈ B) {φ : OneSidedMarkovSpace T → ℝ} {t P C₀ : ℝ}
    (hC₀ : 1 ≤ C₀)
    (hB : ∀ (x : OneSidedMarkovSpace (fun u v : B ↦ T u.1 v.1)) (m : ℕ),
      (sftTransferOp (fun u v : B ↦ T u.1 v.1)
        (t • fun y ↦ φ (embMarkov B y)))^[m] (fun _ ↦ 1) x ≤ C₀ * Real.exp ((m : ℝ) * P))
    {n k₂ : ℕ} (hk2_le : k₂ ≤ n) {x : OneSidedMarkovSpace T} (Fp : Finset (Fin n → ι))
    (hFp : ∀ w ∈ Fp, IsOneSidedPrefix T n x w ∧ ∀ j : Fin n, k₂ ≤ j.1 → w j ∈ B)
    (hFp_ne : Fp.Nonempty) :
    ∃ (gB : (Fin (n - k₂) → B) → ℝ) (rightB : (Fin n → ι) → (Fin (n - k₂) → B)),
      (∀ wb, 0 ≤ gB wb) ∧
      (∑ wb : Fin (n - k₂) → B, gB wb ≤ C₀ * Real.exp (((n - k₂ : ℕ) : ℝ) * P)) ∧
      (∀ w ∈ Fp, ∀ j : Fin (n - k₂), (rightB w j).1 = w ⟨k₂ + j.1, by have := j.2; omega⟩) ∧
      (∀ w (hw : w ∈ Fp),
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) (n - k₂)
          ((oneSidedMarkovShift T)^[k₂] (oneSidedPrefixCons w x (hFp w hw).1))) ≤
        gB (rightB w)) := by
  classical
  let TB : B → B → Prop := fun u v ↦ T u.1 v.1
  obtain ⟨w₀, hw₀Fp⟩ := hFp_ne
  have hB_sum (hBne : k₂ < n) : ∃ xB : OneSidedMarkovSpace TB, embMarkov B xB = x := by
    have hwB : w₀ ⟨n - 1, by omega⟩ ∈ B := (hFp w₀ hw₀Fp).2 _ (by simp; omega)
    have hx0 : x.1 0 ∈ B := hB_cl _ hwB _ ((isOneSidedPrefix_iff.mp (hFp w₀ hw₀Fp).1).2 (by omega))
    have hallB (m : ℕ) : x.1 m ∈ B := by
      induction m with | zero => exact hx0 | succ r ih => exact hB_cl _ ih _ (x.2 r)
    exact ⟨⟨fun m ↦ ⟨x.1 m, hallB m⟩, fun m ↦ x.2 m⟩, by ext m; rfl⟩
  let gB (wb : Fin (n - k₂) → B) : ℝ :=
    if hlt : k₂ < n then
      if hb : IsOneSidedPrefix TB (n - k₂) (hB_sum hlt).choose wb then
        Real.exp (birkhoffSum (oneSidedMarkovShift TB) (t • fun y ↦ φ (embMarkov B y)) (n - k₂)
          (oneSidedPrefixCons wb (hB_sum hlt).choose hb))
      else 0
    else 1
  let rightB₀ : Fin (n - k₂) → B := fun j ↦
    ⟨w₀ ⟨k₂ + j.1, by have := j.2; omega⟩, (hFp w₀ hw₀Fp).2 _ (by simp)⟩
  let rightB (w : Fin n → ι) : Fin (n - k₂) → B := fun j ↦
    if hwB : w ⟨k₂ + j.1, by have := j.2; omega⟩ ∈ B then
      ⟨w ⟨k₂ + j.1, by have := j.2; omega⟩, hwB⟩
    else rightB₀ j
  have hrightB_val : ∀ w ∈ Fp, ∀ j : Fin (n - k₂),
      (rightB w j).1 = w ⟨k₂ + j.1, by have := j.2; omega⟩ := fun w hw j ↦ by
    have hwB : w ⟨k₂ + j.1, by have := j.2; omega⟩ ∈ B := (hFp w hw).2 _ (by simp)
    simp only [rightB, hwB, ↓reduceDIte]
  refine ⟨gB, rightB, fun wb ↦ by dsimp only [gB]; split_ifs <;> positivity, ?_, hrightB_val, ?_⟩
  · by_cases hlt : k₂ < n
    · let xB := (hB_sum hlt).choose
      have hrew : ∑ wb : Fin (n - k₂) → B, gB wb =
          (sftTransferOp TB (t • fun y ↦ φ (embMarkov B y)))^[n - k₂] (fun _ ↦ 1) xB := by
        rw [sftTransferOp_iterate_eq_sum_prefixes]
        refine Finset.sum_congr rfl fun wb _ ↦ ?_
        simp only [gB, hlt, ↓reduceDIte, mul_one]; split_ifs <;> rfl
      rw [hrew]; exact hB xB (n - k₂)
    · have heq : n - k₂ = 0 := by omega
      have hcard : (Finset.univ : Finset (Fin (n - k₂) → B)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, heq, pow_zero]
      have hsum : ∑ wb : Fin (n - k₂) → B, gB wb = 1 := by
        simp only [gB, hlt, ↓reduceDIte, Finset.sum_const, hcard, one_smul]
      rw [hsum, heq, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hC₀
  · intro w hw
    have hwp := (hFp w hw).1
    by_cases hlt : k₂ < n
    · have hxB : embMarkov B (hB_sum hlt).choose = x := (hB_sum hlt).choose_spec
      have hb : IsOneSidedPrefix TB (n - k₂) (hB_sum hlt).choose (rightB w) := by
        rw [isOneSidedPrefix_iff]; refine ⟨fun j hj ↦ ?_, fun _ ↦ ?_⟩
        · dsimp only [TB]; rw [hrightB_val w hw ⟨j, by omega⟩, hrightB_val w hw ⟨j + 1, hj⟩]
          exact (isOneSidedPrefix_iff.mp hwp).1 (k₂ + j) (by omega)
        · have hst := (isOneSidedPrefix_iff.mp hwp).2 (by omega)
          have h0 : ((hB_sum hlt).choose.1 0).1 = x.1 0 := congrFun (congrArg Subtype.val hxB) 0
          dsimp only [TB]; rw [hrightB_val w hw ⟨n - k₂ - 1, by omega⟩, h0]
          simpa [show k₂ + (n - k₂ - 1) = n - 1 by omega] using hst
      simp only [gB, hlt, hb, ↓reduceDIte]; refine le_of_eq (congrArg Real.exp ?_)
      have hsh : (oneSidedMarkovShift T)^[k₂] (oneSidedPrefixCons w x hwp) =
          embMarkov B (oneSidedPrefixCons (rightB w) (hB_sum hlt).choose hb) := by
        ext m
        change ((oneSidedMarkovShift T)^[k₂] (oneSidedPrefixCons w x hwp)).1 m =
          ((oneSidedPrefixCons (rightB w) (hB_sum hlt).choose hb).1 m).1
        rw [oneSidedMarkovShift_iterate_val_apply]
        by_cases hm : m < n - k₂
        · have hR := congrArg Subtype.val
            (oneSidedPrefixCons_val_of_lt (rightB w) (hB_sum hlt).choose hb hm)
          rw [oneSidedPrefixCons_val_of_lt _ _ _ (by omega : m + k₂ < n), hR,
            hrightB_val w hw ⟨m, hm⟩]
          exact congrArg w (Fin.ext (by simp; omega))
        · have hR := congrArg Subtype.val
            (oneSidedPrefixCons_val_of_ge (rightB w) (hB_sum hlt).choose hb (not_lt.mp hm))
          rw [oneSidedPrefixCons_val_of_ge _ _ _ (by omega : n ≤ m + k₂), hR]
          have hx := congrFun (congrArg Subtype.val hxB) (m - (n - k₂))
          change (((hB_sum hlt).choose).1 (m - (n - k₂))).1 = x.1 (m - (n - k₂)) at hx
          rw [hx]; refine congrArg x.1 (Nat.sub_eq_of_eq_add ?_)
          have hge : n - k₂ ≤ m := not_lt.mp hm
          have hnk : (n - k₂) + k₂ = n := Nat.sub_add_cancel hk2_le
          calc m + k₂ = (m - (n - k₂) + (n - k₂)) + k₂ := by rw [Nat.sub_add_cancel hge]
            _ = m - (n - k₂) + ((n - k₂) + k₂) := by rw [Nat.add_assoc]
            _ = m - (n - k₂) + n := by rw [hnk]
      rw [hsh, birkhoffSum, birkhoffSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul]; congr 2; exact embMarkov_shift B _ j
    · have h0 : n - k₂ = 0 := by omega
      simp only [gB, hlt, ↓reduceDIte, h0, birkhoffSum_zero_apply, Real.exp_zero, le_refl]

private lemma closedCut_fiber_zero_le {ι : Type*} [Fintype ι] {T : ι → ι → Prop} (B : Set ι)
    [Fintype B] {φ : OneSidedMarkovSpace T → ℝ} {Mφ D t P C₀ : ℝ}
    (hMφ : ∀ y, |φ y| ≤ Mφ) (hMφ_nn : 0 ≤ Mφ) (hD_nn : 0 ≤ D) (hC₀ : 1 ≤ C₀)
    {n k₂ : ℕ} (hk2_le : k₂ ≤ n) (hk2_card : k₂ ≤ Fintype.card ι) {x : OneSidedMarkovSpace T}
    [DecidablePred (IsOneSidedPrefix T n x)]
    (Fp : Finset (Fin n → ι)) (hFp : ∀ w ∈ Fp, IsOneSidedPrefix T n x w)
    (gB : (Fin (n - k₂) → B) → ℝ) (rightB : (Fin n → ι) → (Fin (n - k₂) → B))
    (hgB_nn : ∀ wb, 0 ≤ gB wb)
    (hgB_sum : ∑ wb : Fin (n - k₂) → B, gB wb ≤ C₀ * Real.exp (((n - k₂ : ℕ) : ℝ) * P))
    (hrightB_val : ∀ w ∈ Fp, ∀ j : Fin (n - k₂),
      (rightB w j).1 = w ⟨k₂ + j.1, by have := j.2; omega⟩)
    (hgB_bound : ∀ w (hw : w ∈ Fp),
      Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) (n - k₂)
        ((oneSidedMarkovShift T)^[k₂] (oneSidedPrefixCons w x (hFp w hw)))) ≤ gB (rightB w)) :
    let cardR : ℝ := Fintype.card ι
    let K₀ : ℝ := max 1 cardR * (max 1 cardR) ^ (Fintype.card ι) *
      Real.exp (|t| * D + ((Fintype.card ι : ℝ) + 1) * (|t| * Mφ + |P|)) * (C₀ * C₀)
    ∑ w ∈ Fp, (if hw : IsOneSidedPrefix T n x w then
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hw))
      else 0) ≤ K₀ * Real.exp ((n : ℝ) * P) := by
  classical
  intro cardR K₀
  have hcard_ge : 1 ≤ max 1 cardR := le_max_left _ _
  have hcard_r : (Fintype.card ι : ℝ) ≤ max 1 cardR := le_max_right _ _
  let f0 (w : Fin n → ι) : (Fin k₂ → ι) × (Fin (n - k₂) → B) :=
    (fun j ↦ w ⟨j.1, by have := j.2; omega⟩, rightB w)
  have hinj0 : Set.InjOn f0 Fp := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have heq1 := (Prod.ext_iff.mp heq).1; have heq2 := (Prod.ext_iff.mp heq).2
    funext i
    by_cases hi : i.1 < k₂
    · exact congrFun heq1 ⟨i.1, hi⟩
    · have h2 := congrArg Subtype.val (congrFun heq2 ⟨i.1 - k₂, by have := i.2; omega⟩)
      dsimp only [f0] at h2; rw [hrightB_val w₁ hw₁, hrightB_val w₂ hw₂] at h2
      simpa [show k₂ + (i.1 - k₂) = i.1 by omega] using h2
  let term0 (p : (Fin k₂ → ι) × (Fin (n - k₂) → B)) : ℝ :=
    Real.exp ((k₂ : ℝ) * (|t| * Mφ)) * gB p.2
  have hterm (w : Fin n → ι) (hw : w ∈ Fp) :
      (if hwp : IsOneSidedPrefix T n x w then
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hwp))
      else 0) ≤ term0 (f0 w) := by
    have hwp := hFp w hw
    simp only [hwp, ↓reduceDIte, term0, f0]
    have hsplit_n : birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hwp) =
        birkhoffSum (oneSidedMarkovShift T) (t • φ) k₂ (oneSidedPrefixCons w x hwp) +
        birkhoffSum (oneSidedMarkovShift T) (t • φ) (n - k₂)
          ((oneSidedMarkovShift T)^[k₂] (oneSidedPrefixCons w x hwp)) := by
      rw [← birkhoffSum_add_right_apply, show k₂ + (n - k₂) = n by omega]
    have hS : birkhoffSum (oneSidedMarkovShift T) (t • φ) k₂ (oneSidedPrefixCons w x hwp) ≤
        (k₂ : ℝ) * (|t| * Mφ) := by
      rw [birkhoffSum]
      exact (Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (abs_smul_le hMφ t _)).trans_eq
        (by simp [nsmul_eq_mul])
    rw [hsplit_n, Real.exp_add]
    exact mul_le_mul (Real.exp_le_exp.mpr hS) (hgB_bound w hw) (Real.exp_pos _).le
      (Real.exp_pos _).le
  have hsum_prod0 : ∑ p : (Fin k₂ → ι) × (Fin (n - k₂) → B), term0 p =
      (Fintype.card ι : ℝ) ^ k₂ * Real.exp ((k₂ : ℝ) * (|t| * Mφ)) *
        (∑ wb : Fin (n - k₂) → B, gB wb) := by
    dsimp only [term0]; rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]; ring
  calc ∑ w ∈ Fp, (if hw : IsOneSidedPrefix T n x w then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hw))
        else 0)
      ≤ ∑ w ∈ Fp, term0 (f0 w) := Finset.sum_le_sum hterm
    _ = ∑ p ∈ Fp.image f0, term0 p :=
        (Finset.sum_image (f := term0) (fun a ha b hb h ↦ hinj0 ha hb h)).symm
    _ ≤ ∑ p : (Fin k₂ → ι) × (Fin (n - k₂) → B), term0 p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦
          mul_nonneg (Real.exp_pos _).le (hgB_nn p.2)
    _ = (Fintype.card ι : ℝ) ^ k₂ * Real.exp ((k₂ : ℝ) * (|t| * Mφ)) *
          (∑ wb : Fin (n - k₂) → B, gB wb) := hsum_prod0
    _ ≤ (max 1 cardR) ^ (Fintype.card ι) * Real.exp ((k₂ : ℝ) * (|t| * Mφ)) *
          (C₀ * Real.exp (((n - k₂ : ℕ) : ℝ) * P)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hgB_sum
          (Finset.sum_nonneg fun wb _ ↦ hgB_nn wb) (by positivity)
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r k₂).trans
          (pow_le_pow_right₀ hcard_ge hk2_card)
    _ ≤ K₀ * Real.exp ((n : ℝ) * P) := by
        have hcard_mul : (max 1 cardR) ^ Fintype.card ι ≤
            max 1 cardR * (max 1 cardR) ^ Fintype.card ι :=
          le_mul_of_one_le_left (by positivity) hcard_ge
        have hC_sq : C₀ ≤ C₀ * C₀ := le_mul_of_one_le_right (by linarith) hC₀
        have hk2_r : (k₂ : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by
          exact_mod_cast (by omega : k₂ ≤ _ + 1)
        have hexp_le : Real.exp ((k₂ : ℝ) * (|t| * Mφ)) * Real.exp (((n - k₂ : ℕ) : ℝ) * P) ≤
            Real.exp (|t| * D + ((Fintype.card ι : ℝ) + 1) * (|t| * Mφ + |P|)) *
              Real.exp ((n : ℝ) * P) := by
          rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          rw [Nat.cast_sub hk2_le]
          have h1 : (k₂ : ℝ) * (|t| * Mφ) ≤ ((Fintype.card ι : ℝ) + 1) * (|t| * Mφ) :=
            mul_le_mul_of_nonneg_right hk2_r (by positivity)
          have hP1 : (k₂ : ℝ) * (-P) ≤ (k₂ : ℝ) * |P| :=
            mul_le_mul_of_nonneg_left (neg_le_abs P) (Nat.cast_nonneg k₂)
          have hP2 : (k₂ : ℝ) * |P| ≤ ((Fintype.card ι : ℝ) + 1) * |P| :=
            mul_le_mul_of_nonneg_right hk2_r (abs_nonneg P)
          have h3 : 0 ≤ |t| * D := mul_nonneg (abs_nonneg t) hD_nn
          linarith
        dsimp only [K₀]
        calc (max 1 cardR) ^ Fintype.card ι * Real.exp ((k₂ : ℝ) * (|t| * Mφ)) *
              (C₀ * Real.exp (((n - k₂ : ℕ) : ℝ) * P))
            = (max 1 cardR) ^ Fintype.card ι * C₀ *
                (Real.exp ((k₂ : ℝ) * (|t| * Mφ)) * Real.exp (((n - k₂ : ℕ) : ℝ) * P)) := by ring
          _ ≤ (max 1 cardR * (max 1 cardR) ^ Fintype.card ι) * (C₀ * C₀) *
                (Real.exp (|t| * D + ((Fintype.card ι : ℝ) + 1) * (|t| * Mφ + |P|)) *
                  Real.exp ((n : ℝ) * P)) :=
              mul_le_mul (mul_le_mul hcard_mul hC_sq (by linarith) (by positivity))
                hexp_le (by positivity) (by positivity)
          _ = _ := by ring

private lemma closedCut_leftA_term_le {ι : Type*} {T : ι → ι → Prop} (B : Set ι) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ)
    (t : ℝ) {n k₁' k₂ : ℕ} (hk12 : k₁' + 1 ≤ k₂) (hk2_le : k₂ ≤ n)
    {x : OneSidedMarkovSpace T} {w : Fin n → ι} (hwp : IsOneSidedPrefix T n x w)
    (ha_inf : w ⟨k₁', by omega⟩ ∈ closedCutAinf T B)
    (za : ι → OneSidedMarkovSpace (fun u v : (Bᶜ : Set ι) ↦ T u.1 v.1))
    (hza : ∀ a, a ∈ closedCutAinf T B → ((za a).1 0).1 = a)
    (leftA : Fin k₁' → (Bᶜ : Set ι))
    (hleftA : ∀ j : Fin k₁', (leftA j).1 = w ⟨j.1, by have := j.2; omega⟩)
    (gB_val : ℝ)
    (hgB_bd : Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) (n - k₂)
      ((oneSidedMarkovShift T)^[k₂] (oneSidedPrefixCons w x hwp))) ≤ gB_val) :
    let TA : (Bᶜ : Set ι) → (Bᶜ : Set ι) → Prop := fun u v ↦ T u.1 v.1
    let D := oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ))
    let mlen := k₂ - (k₁' + 1)
    ∃ hpa : IsOneSidedPrefix TA k₁' (za (w ⟨k₁', by omega⟩)) leftA,
      Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hwp)) ≤
        Real.exp (|t| * D + ((mlen + 1 : ℕ) : ℝ) * (|t| * oneSidedSupNorm φ)) *
          (Real.exp (birkhoffSum (oneSidedMarkovShift TA) (t • fun y ↦ φ (embMarkov Bᶜ y)) k₁'
            (oneSidedPrefixCons leftA (za (w ⟨k₁', by omega⟩)) hpa)) * gB_val) := by
  intro TA D mlen
  let a := w ⟨k₁', by omega⟩
  have hpa : IsOneSidedPrefix TA k₁' (za a) leftA := by
    rw [isOneSidedPrefix_iff]; refine ⟨fun j hj ↦ ?_, fun hpos ↦ ?_⟩
    · dsimp only [TA]; rw [hleftA ⟨j, by omega⟩, hleftA ⟨j + 1, hj⟩]
      exact (isOneSidedPrefix_iff.mp hwp).1 j (by omega)
    · dsimp only [TA]; rw [hleftA ⟨k₁' - 1, by omega⟩, hza a ha_inf]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k₁')] using
        (isOneSidedPrefix_iff.mp hwp).1 (k₁' - 1) (by omega)
  refine ⟨hpa, ?_⟩
  have hdist : birkhoffSum (oneSidedMarkovShift T) (t • φ) k₁' (oneSidedPrefixCons w x hwp) ≤
      birkhoffSum (oneSidedMarkovShift TA) (t • fun y ↦ φ (embMarkov Bᶜ y)) k₁'
        (oneSidedPrefixCons leftA (za a) hpa) + |t| * D := by
    have hagree : OneSidedAgreesUpTo k₁' (oneSidedPrefixCons w x hwp)
        (embMarkov Bᶜ (oneSidedPrefixCons leftA (za a) hpa)) := fun s hs ↦ by
      rw [oneSidedPrefixCons_val_of_lt _ _ _ (by omega : s < n)]
      dsimp only [embMarkov]
      rw [oneSidedPrefixCons_val_of_lt _ _ _ hs, hleftA ⟨s, hs⟩]
    have hSdiff := abs_birkhoffSum_sub_le hρ0 hρ1 hφ hagree
    have hEqA : birkhoffSum (oneSidedMarkovShift TA) (t • fun y ↦ φ (embMarkov Bᶜ y)) k₁'
        (oneSidedPrefixCons leftA (za a) hpa) =
        t * birkhoffSum (oneSidedMarkovShift T) φ k₁'
          (embMarkov Bᶜ (oneSidedPrefixCons leftA (za a) hpa)) := by
      rw [birkhoffSum_smul_apply, birkhoffSum, birkhoffSum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ congrArg φ (embMarkov_shift Bᶜ _ j).symm
    rw [birkhoffSum_smul_apply, hEqA]
    have hmul := mul_le_mul_of_nonneg_left hSdiff (abs_nonneg t)
    rw [← abs_mul, mul_sub] at hmul; dsimp only [D]; linarith [(abs_le.mp hmul).2]
  have hsplit_S : birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hwp) =
      birkhoffSum (oneSidedMarkovShift T) (t • φ) k₁' (oneSidedPrefixCons w x hwp) +
      birkhoffSum (oneSidedMarkovShift T) (t • φ) (mlen + 1)
        ((oneSidedMarkovShift T)^[k₁'] (oneSidedPrefixCons w x hwp)) +
      birkhoffSum (oneSidedMarkovShift T) (t • φ) (n - k₂)
        ((oneSidedMarkovShift T)^[k₂] (oneSidedPrefixCons w x hwp)) := by
    have hsp1 := birkhoffSum_add_right_apply (oneSidedMarkovShift T) (t • φ) k₂ (n - k₂)
      (oneSidedPrefixCons w x hwp)
    have hsp2 := birkhoffSum_add_right_apply (oneSidedMarkovShift T) (t • φ) k₁' (mlen + 1)
      (oneSidedPrefixCons w x hwp)
    rw [show k₂ + (n - k₂) = n by omega] at hsp1
    rw [show k₁' + (mlen + 1) = k₂ by omega] at hsp2
    rw [hsp1, hsp2]
  have hmid_bd : birkhoffSum (oneSidedMarkovShift T) (t • φ) (mlen + 1)
      ((oneSidedMarkovShift T)^[k₁'] (oneSidedPrefixCons w x hwp)) ≤
      ((mlen + 1 : ℕ) : ℝ) * (|t| * oneSidedSupNorm φ) := by
    rw [birkhoffSum]
    exact (Finset.sum_le_sum fun j _ ↦
      (le_abs_self _).trans (abs_smul_le (abs_apply_le_oneSidedSupNorm hφ) t _)).trans_eq
      (by simp [nsmul_eq_mul])
  rw [hsplit_S, Real.exp_add, Real.exp_add]
  calc Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) k₁' (oneSidedPrefixCons w x hwp)) *
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) (mlen + 1) _) *
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) (n - k₂) _)
      ≤ (Real.exp (birkhoffSum (oneSidedMarkovShift TA) (t • fun y ↦ φ (embMarkov Bᶜ y)) k₁'
          (oneSidedPrefixCons leftA (za a) hpa) + |t| * D) *
          Real.exp (((mlen + 1 : ℕ) : ℝ) * (|t| * oneSidedSupNorm φ))) * gB_val :=
        mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hdist)
          (Real.exp_le_exp.mpr hmid_bd) (Real.exp_pos _).le (Real.exp_pos _).le)
          hgB_bd (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

private lemma closedCut_fiber_succ_envelope {card : ℕ} {t D Mφ P C₀ : ℝ}
    (hMφ_nn : 0 ≤ Mφ) (hC₀ : 1 ≤ C₀) {n k₁' k₂ : ℕ} (hk12 : k₁' + 1 ≤ k₂) (hk2_le : k₂ ≤ n)
    (hmid_le : k₂ - (k₁' + 1) ≤ card) :
    let mlen := k₂ - (k₁' + 1)
    let cardR : ℝ := card
    let E : ℝ := Real.exp (|t| * D + ((mlen + 1 : ℕ) : ℝ) * (|t| * Mφ))
    let K₀ : ℝ := max 1 cardR * (max 1 cardR) ^ card *
      Real.exp (|t| * D + ((card : ℝ) + 1) * (|t| * Mφ + |P|)) * (C₀ * C₀)
    E * (max 1 cardR) ^ card * ((card : ℝ) * (C₀ * Real.exp ((k₁' : ℝ) * P))) *
      (C₀ * Real.exp (((n - k₂ : ℕ) : ℝ) * P)) ≤ K₀ * Real.exp ((n : ℝ) * P) := by
  intro mlen cardR E K₀
  have hcard_r : (card : ℝ) ≤ max 1 cardR := le_max_right _ _
  have hexp_le : E * Real.exp ((k₁' : ℝ) * P) * Real.exp (((n - k₂ : ℕ) : ℝ) * P) ≤
      Real.exp (|t| * D + ((card : ℝ) + 1) * (|t| * Mφ + |P|)) * Real.exp ((n : ℝ) * P) := by
    dsimp only [E]; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hml : ((mlen + 1 : ℕ) : ℝ) = (k₂ : ℝ) - (k₁' : ℝ) := by
      have : (k₁' : ℝ) + ((mlen + 1 : ℕ) : ℝ) = (k₂ : ℝ) := by
        exact_mod_cast (show k₁' + (mlen + 1) = k₂ by omega)
      linarith
    have hml_le : ((mlen + 1 : ℕ) : ℝ) ≤ (card : ℝ) + 1 := by
      exact_mod_cast (by omega : mlen + 1 ≤ card + 1)
    rw [Nat.cast_sub hk2_le]
    have h1 : ((mlen + 1 : ℕ) : ℝ) * (|t| * Mφ) ≤ ((card : ℝ) + 1) * (|t| * Mφ) :=
      mul_le_mul_of_nonneg_right hml_le (by positivity)
    have hP1 : ((mlen + 1 : ℕ) : ℝ) * (-P) ≤ ((mlen + 1 : ℕ) : ℝ) * |P| :=
      mul_le_mul_of_nonneg_left (neg_le_abs P) (Nat.cast_nonneg _)
    have hP2 : ((mlen + 1 : ℕ) : ℝ) * |P| ≤ ((card : ℝ) + 1) * |P| :=
      mul_le_mul_of_nonneg_right hml_le (abs_nonneg P)
    linarith [show (k₁' : ℝ) * P + ((n : ℝ) - (k₂ : ℝ)) * P =
      (n : ℝ) * P - ((mlen + 1 : ℕ) : ℝ) * P by rw [hml]; ring]
  dsimp only [K₀]
  calc E * (max 1 cardR) ^ card * ((card : ℝ) * (C₀ * Real.exp ((k₁' : ℝ) * P))) *
        (C₀ * Real.exp (((n - k₂ : ℕ) : ℝ) * P))
      = (card : ℝ) * (max 1 cardR) ^ card * (C₀ * C₀) *
          (E * Real.exp ((k₁' : ℝ) * P) * Real.exp (((n - k₂ : ℕ) : ℝ) * P)) := by ring
    _ ≤ (max 1 cardR) * (max 1 cardR) ^ card * (C₀ * C₀) *
          (Real.exp (|t| * D + ((card : ℝ) + 1) * (|t| * Mφ + |P|)) *
            Real.exp ((n : ℝ) * P)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcard_r (by positivity)) (by positivity))
          hexp_le (by positivity) (by positivity)
    _ = _ := by ring

private lemma closedCut_fiber_succ_le {ι : Type*} [Fintype ι] {T : ι → ι → Prop} (B : Set ι)
    [Fintype B] [Fintype (Bᶜ : Set ι)] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) {t P C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hA : ∀ (x : OneSidedMarkovSpace (fun u v : (Bᶜ : Set ι) ↦ T u.1 v.1)) (m : ℕ),
      (sftTransferOp (fun u v : (Bᶜ : Set ι) ↦ T u.1 v.1)
        (t • fun y ↦ φ (embMarkov Bᶜ y)))^[m] (fun _ ↦ 1) x ≤ C₀ * Real.exp ((m : ℝ) * P))
    {n k₁' k₂ : ℕ} (hk12 : k₁' + 1 ≤ k₂) (hk2_le : k₂ ≤ n)
    (hmid_le : k₂ - (k₁' + 1) ≤ Fintype.card ι) {x : OneSidedMarkovSpace T}
    [DecidablePred (IsOneSidedPrefix T n x)]
    (Fp : Finset (Fin n → ι))
    (hFp : ∀ w ∈ Fp, IsOneSidedPrefix T n x w ∧
      (∀ j : Fin n, j.1 < k₁' + 1 → w j ∈ closedCutAinf T B) ∧
      (∀ j : Fin n, j.1 < k₂ → w j ∈ (Bᶜ : Set ι)))
    (hFp_ne : Fp.Nonempty)
    (gB : (Fin (n - k₂) → B) → ℝ) (rightB : (Fin n → ι) → (Fin (n - k₂) → B))
    (hgB_nn : ∀ wb, 0 ≤ gB wb)
    (hgB_sum : ∑ wb : Fin (n - k₂) → B, gB wb ≤ C₀ * Real.exp (((n - k₂ : ℕ) : ℝ) * P))
    (hrightB_val : ∀ w ∈ Fp, ∀ j : Fin (n - k₂),
      (rightB w j).1 = w ⟨k₂ + j.1, by have := j.2; omega⟩)
    (hgB_bound : ∀ w (hw : w ∈ Fp),
      Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) (n - k₂)
        ((oneSidedMarkovShift T)^[k₂] (oneSidedPrefixCons w x (hFp w hw).1))) ≤ gB (rightB w)) :
    let cardR : ℝ := Fintype.card ι
    let D := oneSidedHolderSeminorm ρ φ * (ρ / (1 - ρ))
    let K₀ : ℝ := max 1 cardR * (max 1 cardR) ^ (Fintype.card ι) *
      Real.exp (|t| * D + ((Fintype.card ι : ℝ) + 1) * (|t| * oneSidedSupNorm φ + |P|)) * (C₀ * C₀)
    ∑ w ∈ Fp, (if hw : IsOneSidedPrefix T n x w then
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hw))
      else 0) ≤ K₀ * Real.exp ((n : ℝ) * P) := by
  classical
  intro cardR D K₀
  let A : Set ι := Bᶜ
  let TA : A → A → Prop := fun u v ↦ T u.1 v.1
  let Mφ := oneSidedSupNorm φ
  have hMφ_nn : 0 ≤ Mφ := oneSidedSupNorm_nonneg φ
  have hcard_ge : 1 ≤ max 1 cardR := le_max_left _ _
  have hcard_r : (Fintype.card ι : ℝ) ≤ max 1 cardR := le_max_right _ _
  obtain ⟨w₀, hw₀Fp⟩ := hFp_ne
  have ha₀_mem : w₀ ⟨k₁', by omega⟩ ∈ closedCutAinf T B := (hFp w₀ hw₀Fp).2.1 _ (by simp)
  let za (a : ι) : OneSidedMarkovSpace TA :=
    if h : a ∈ closedCutAinf T B then h.choose else ha₀_mem.choose
  have hza (a : ι) (ha : a ∈ closedCutAinf T B) : ((za a).1 0).1 = a := by
    simp only [za, ha, ↓reduceDIte]; exact ha.choose_spec
  let gA (a : ι) (wa : Fin k₁' → A) : ℝ :=
    if ha : IsOneSidedPrefix TA k₁' (za a) wa then
      Real.exp (birkhoffSum (oneSidedMarkovShift TA) (t • fun y ↦ φ (embMarkov A y)) k₁'
        (oneSidedPrefixCons wa (za a) ha))
    else 0
  have hgA_nn (a : ι) (wa : Fin k₁' → A) : 0 ≤ gA a wa := by
    dsimp only [gA]; split_ifs <;> positivity
  have hgA_sum (a : ι) : ∑ wa : Fin k₁' → A, gA a wa ≤ C₀ * Real.exp ((k₁' : ℝ) * P) := by
    have hrew : ∑ wa : Fin k₁' → A, gA a wa =
        (sftTransferOp TA (t • fun y ↦ φ (embMarkov A y)))^[k₁'] (fun _ ↦ 1) (za a) := by
      rw [sftTransferOp_iterate_eq_sum_prefixes]
      refine Finset.sum_congr rfl fun wa _ ↦ ?_; dsimp only [gA]; split_ifs <;> simp
    rw [hrew]; exact hA (za a) k₁'
  let mlen := k₂ - (k₁' + 1)
  let leftA₀ : Fin k₁' → A := fun j ↦
    ⟨w₀ ⟨j.1, by have := j.2; omega⟩, (hFp w₀ hw₀Fp).2.2 _ (by have := j.2; simp; omega)⟩
  let leftA (w : Fin n → ι) : Fin k₁' → A := fun j ↦
    if hwA : w ⟨j.1, by have := j.2; omega⟩ ∈ A then ⟨w ⟨j.1, by have := j.2; omega⟩, hwA⟩
    else leftA₀ j
  have hleftA_val {w : Fin n → ι} (hw : w ∈ Fp) (j : Fin k₁') :
      (leftA w j).1 = w ⟨j.1, by have := j.2; omega⟩ := by
    have hwA : w ⟨j.1, by have := j.2; omega⟩ ∈ A := (hFp w hw).2.2 _ (by have := j.2; simp; omega)
    simp only [leftA, hwA, ↓reduceDIte]
  let f1 (w : Fin n → ι) : ι × (Fin k₁' → A) × (Fin mlen → ι) × (Fin (n - k₂) → B) :=
    (w ⟨k₁', by omega⟩, leftA w, fun j ↦ w ⟨k₁' + 1 + j.1, by have := j.2; omega⟩, rightB w)
  have hinj1 : Set.InjOn f1 Fp := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    rcases Prod.ext_iff.mp heq with ⟨ha, hrest⟩
    rcases Prod.ext_iff.mp hrest with ⟨hleft, hrest2⟩
    rcases Prod.ext_iff.mp hrest2 with ⟨hmid, hright⟩
    funext i
    by_cases h1 : i.1 < k₁'
    · have hl := congrArg Subtype.val (congrFun hleft ⟨i.1, h1⟩)
      dsimp only [f1] at hl; rwa [hleftA_val hw₁, hleftA_val hw₂] at hl
    · by_cases h2 : i.1 = k₁'
      · rw [show i = ⟨k₁', by omega⟩ from Fin.ext h2]; exact ha
      · by_cases h3 : i.1 < k₂
        · have := congrFun hmid ⟨i.1 - (k₁' + 1), by omega⟩
          dsimp only [f1] at this
          simpa [show k₁' + 1 + (i.1 - (k₁' + 1)) = i.1 by omega] using this
        · have hr := congrArg Subtype.val (congrFun hright ⟨i.1 - k₂, by have := i.2; omega⟩)
          dsimp only [f1] at hr; rw [hrightB_val w₁ hw₁, hrightB_val w₂ hw₂] at hr
          simpa [show k₂ + (i.1 - k₂) = i.1 by omega] using hr
  let E : ℝ := Real.exp (|t| * D + ((mlen + 1 : ℕ) : ℝ) * (|t| * Mφ))
  let term1 (p : ι × (Fin k₁' → A) × (Fin mlen → ι) × (Fin (n - k₂) → B)) : ℝ :=
    E * (gA p.1 p.2.1 * gB p.2.2.2)
  have hterm (w : Fin n → ι) (hw : w ∈ Fp) :
      (if hwp : IsOneSidedPrefix T n x w then
        Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hwp))
      else 0) ≤ term1 (f1 w) := by
    have hwp := (hFp w hw).1
    simp only [hwp, ↓reduceDIte, term1, f1]
    obtain ⟨hpa, hbd⟩ := closedCut_leftA_term_le B hρ0 hρ1 hφ t hk12 hk2_le hwp
      ((hFp w hw).2.1 _ (by simp)) za hza (leftA w) (hleftA_val hw) (gB (rightB w))
      (hgB_bound w hw)
    simpa only [gA, TA, A, hpa, ↓reduceDIte, E, Mφ, D, mlen] using hbd
  have hsum_prod1 : ∑ p : ι × (Fin k₁' → A) × (Fin mlen → ι) × (Fin (n - k₂) → B), term1 p =
      E * (Fintype.card ι : ℝ) ^ mlen * (∑ a : ι, ∑ wa : Fin k₁' → A, gA a wa) *
        (∑ wb : Fin (n - k₂) → B, gB wb) := by
    dsimp only [term1]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]; ring
  calc ∑ w ∈ Fp, (if hw : IsOneSidedPrefix T n x w then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hw))
        else 0)
      ≤ ∑ w ∈ Fp, term1 (f1 w) := Finset.sum_le_sum hterm
    _ = ∑ p ∈ Fp.image f1, term1 p :=
        (Finset.sum_image (f := term1) (fun a ha b hb h ↦ hinj1 ha hb h)).symm
    _ ≤ ∑ p : ι × (Fin k₁' → A) × (Fin mlen → ι) × (Fin (n - k₂) → B), term1 p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (hgA_nn p.1 p.2.1) (hgB_nn p.2.2.2))
    _ = E * (Fintype.card ι : ℝ) ^ mlen * (∑ a : ι, ∑ wa : Fin k₁' → A, gA a wa) *
          (∑ wb : Fin (n - k₂) → B, gB wb) := hsum_prod1
    _ ≤ E * (max 1 cardR) ^ (Fintype.card ι) *
          ((Fintype.card ι : ℝ) * (C₀ * Real.exp ((k₁' : ℝ) * P))) *
          (C₀ * Real.exp (((n - k₂ : ℕ) : ℝ) * P)) := by
        have hsumA : ∑ a : ι, ∑ wa : Fin k₁' → A, gA a wa ≤
            (Fintype.card ι : ℝ) * (C₀ * Real.exp ((k₁' : ℝ) * P)) :=
          (Finset.sum_le_sum fun a _ ↦ hgA_sum a).trans_eq (by simp [nsmul_eq_mul])
        have hnnA : 0 ≤ ∑ a : ι, ∑ wa : Fin k₁' → A, gA a wa :=
          Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun wa _ ↦ hgA_nn a wa
        have hpow : (Fintype.card ι : ℝ) ^ mlen ≤ (max 1 cardR) ^ Fintype.card ι :=
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_r mlen).trans
            (pow_le_pow_right₀ hcard_ge hmid_le)
        exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity))
          hsumA hnnA (by positivity)) hgB_sum (Finset.sum_nonneg fun wb _ ↦ hgB_nn wb)
          (by positivity)
    _ ≤ K₀ * Real.exp ((n : ℝ) * P) :=
        closedCut_fiber_succ_envelope hMφ_nn hC₀ hk12 hk2_le hmid_le

private lemma closedCut_tendsto_log_envelope {K₀ P : ℝ} (hK₀_pos : 0 < K₀) :
    Tendsto (fun n : ℕ ↦ Real.log (((n + 1 : ℝ) * (n + 1 : ℝ)) * K₀) / (n : ℝ) + P)
      atTop (𝓝 P) := by
  have hlogn : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have h' : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      h0.congr fun n ↦ by simp [Function.comp_apply]
    have hr : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hsum : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine hsum.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp; field_simp [hn0]
    simpa [one_mul] using (hr.mul h').congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [this]⟩)
  have h1 : Tendsto (fun n : ℕ ↦ (Real.log ((n + 1 : ℝ) * (n + 1 : ℝ)) + Real.log K₀) / (n : ℝ))
      atTop (𝓝 0) := by
    have hconst : Tendsto (fun n : ℕ ↦ Real.log K₀ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h20 : Tendsto (fun n : ℕ ↦ 2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) +
        Real.log K₀ / (n : ℝ)) atTop (𝓝 0) := by
      simpa using (hlogn.const_mul 2).add hconst
    refine h20.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    change 2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)) + Real.log K₀ / (n : ℝ) =
      (Real.log (((n : ℝ) + 1) * ((n : ℝ) + 1)) + Real.log K₀) / (n : ℝ)
    rw [Real.log_mul hnp.ne' hnp.ne']; ring
  simpa [zero_add] using (h1.congr' (eventually_atTop.mpr ⟨1, fun n _ ↦ by
    rw [Real.log_mul (by positivity) hK₀_pos.ne']⟩)).add (tendsto_const_nhds (x := P))

/-- Unified binary-cut upper bound: if `B ⊆ ι` is `T`-closed and `A = Bᶜ`, then any exponential
envelope valid on both `T|_A` (vacuously if `OneSidedMarkovSpace (T|_A)` is empty!) and `T|_B`
yields `sftTopologicalPressure T (t • φ) ≤ P`. -/
private lemma sftTopologicalPressure_le_of_closed_cut {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)] (B : Set ι) [Fintype B]
    [Fintype (Bᶜ : Set ι)] (hB_cl : ∀ a ∈ B, ∀ b, T a b → b ∈ B)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {φ : OneSidedMarkovSpace T → ℝ}
    (hφ : IsOneSidedHolder ρ φ) (t P C₀ : ℝ) (hC₀ : 1 ≤ C₀)
    (hA : ∀ (x : OneSidedMarkovSpace (fun u v : (Bᶜ : Set ι) ↦ T u.1 v.1)) (m : ℕ),
      (sftTransferOp (fun u v : (Bᶜ : Set ι) ↦ T u.1 v.1)
        (t • fun y ↦ φ (embMarkov Bᶜ y)))^[m] (fun _ ↦ 1) x ≤ C₀ * Real.exp ((m : ℝ) * P))
    (hB : ∀ (x : OneSidedMarkovSpace (fun u v : B ↦ T u.1 v.1)) (m : ℕ),
      (sftTransferOp (fun u v : B ↦ T u.1 v.1)
        (t • fun y ↦ φ (embMarkov B y)))^[m] (fun _ ↦ 1) x ≤ C₀ * Real.exp ((m : ℝ) * P)) :
    sftTopologicalPressure T (t • φ) ≤ P := by
  classical
  have hMφ : ∀ y, |φ y| ≤ oneSidedSupNorm φ := abs_apply_le_oneSidedSupNorm hφ
  let Mφ := oneSidedSupNorm φ; let Cφ := oneSidedHolderSeminorm ρ φ
  let D := Cφ * (ρ / (1 - ρ))
  have hD_nn : 0 ≤ D := mul_nonneg (oneSidedHolderSeminorm_nonneg hρ0 φ)
    (div_nonneg hρ0.le (sub_pos.mpr hρ1).le)
  have hMφ_nn : 0 ≤ Mφ := oneSidedSupNorm_nonneg φ
  let cardR : ℝ := Fintype.card ι
  let K₀ : ℝ := max 1 cardR * (max 1 cardR) ^ (Fintype.card ι) *
    Real.exp (|t| * D + ((Fintype.card ι : ℝ) + 1) * (|t| * Mφ + |P|)) * (C₀ * C₀)
  have hK₀_pos : 0 < K₀ := by positivity
  have hZ_bound (n : ℕ) : sftPartitionSum T (t • φ) n ≤
      ((n + 1 : ℝ) * (n + 1 : ℝ)) * K₀ * Real.exp ((n : ℝ) * P) := by
    rw [sftPartitionSum_def]; refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
    dsimp only; rw [sftTransferOp_iterate_eq_sum_prefixes]
    let pairs : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
    have hmaps : ∀ w ∈ (Finset.univ : Finset (Fin n → ι)),
        (closedCutK1 T B w, closedCutK2 B w) ∈ pairs := fun w _ ↦ by
      have ⟨h1, h2⟩ := closedCutK_le T B w
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hp_card : (pairs.card : ℝ) * (K₀ * Real.exp ((n : ℝ) * P)) =
        ((n + 1 : ℝ) * (n + 1 : ℝ)) * K₀ * Real.exp ((n : ℝ) * P) := by simp [pairs]; ring
    rw [← hp_card, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ⟨k₁, k₂⟩ hpq ↦ ?_
    let F := Finset.univ.filter fun w : Fin n → ι ↦ (closedCutK1 T B w, closedCutK2 B w) = (k₁, k₂)
    by_cases hvalid : ∃ w ∈ F, IsOneSidedPrefix T n x w
    · obtain ⟨w₀, hw₀F, hw₀p⟩ := hvalid
      have hpair (w : Fin n → ι) (hw : w ∈ F) :
          closedCutK1 T B w = k₁ ∧ closedCutK2 B w = k₂ :=
        Prod.ext_iff.mp (Finset.mem_filter.mp hw).2
      have hk1_le : k₁ ≤ k₂ := by
        rw [← (hpair w₀ hw₀F).1, ← (hpair w₀ hw₀F).2]; exact (closedCutK_le T B w₀).1
      have hk2_le : k₂ ≤ n := by rw [← (hpair w₀ hw₀F).2]; exact (closedCutK_le T B w₀).2
      have hmid_le : k₂ - k₁ ≤ Fintype.card ι := by
        obtain ⟨_, hA0, hni0, _⟩ := closedCut_zones hB_cl hw₀p
        rw [(hpair w₀ hw₀F).2] at hA0
        rw [(hpair w₀ hw₀F).1, (hpair w₀ hw₀F).2] at hni0
        exact closedCut_acyclic_le B (fun j : Fin (k₂ - k₁) ↦ w₀ ⟨k₁ + j.1, by have := j.2; omega⟩)
          (fun j hj ↦ by
            simpa [Nat.add_assoc] using (isOneSidedPrefix_iff.mp hw₀p).1 (k₁ + j) (by omega))
          (fun j ↦ hA0 _ (by have := j.2; simp; omega))
          (fun j ↦ hni0 _ (by simp) (by have := j.2; simp; omega))
      let Fp := F.filter (IsOneSidedPrefix T n x)
      have hFp_eq : ∑ w ∈ F, (if hw : IsOneSidedPrefix T n x w then
            Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hw)) * 1
          else 0) = ∑ w ∈ Fp, (if hw : IsOneSidedPrefix T n x w then
            Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hw))
          else 0) := by
        rw [(Finset.sum_subset (Finset.filter_subset _ _) fun w hwF hni ↦ by
          have hnp : ¬ IsOneSidedPrefix T n x w := fun hp ↦ hni (Finset.mem_filter.mpr ⟨hwF, hp⟩)
          simp only [hnp, ↓reduceDIte]).symm]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        simp only [(Finset.mem_filter.mp hw).2, ↓reduceDIte, mul_one]
      rw [hFp_eq]
      have hFp_spec : ∀ w ∈ Fp, IsOneSidedPrefix T n x w ∧
          (∀ j : Fin n, j.1 < k₁ → w j ∈ closedCutAinf T B) ∧
          (∀ j : Fin n, j.1 < k₂ → w j ∈ (Bᶜ : Set ι)) ∧
          (∀ j : Fin n, k₂ ≤ j.1 → w j ∈ B) := fun w hw ↦ by
        obtain ⟨hwF, hwp⟩ := Finset.mem_filter.mp hw
        obtain ⟨h1, h2, _, h4⟩ := closedCut_zones hB_cl hwp
        rw [(hpair w hwF).1] at h1
        rw [(hpair w hwF).2] at h2 h4
        exact ⟨hwp, h1, h2, h4⟩
      obtain ⟨gB, rightB, hgB_nn, hgB_sum, hrightB_val, hgB_bound⟩ :=
        exists_closedCut_rightB_factor B hB_cl hC₀ hB hk2_le Fp
          (fun w hw ↦ ⟨(hFp_spec w hw).1, (hFp_spec w hw).2.2.2⟩)
          ⟨w₀, Finset.mem_filter.mpr ⟨hw₀F, hw₀p⟩⟩
      cases k₁ with
      | zero =>
        exact closedCut_fiber_zero_le B hMφ hMφ_nn hD_nn hC₀ hk2_le (by omega) Fp
          (fun w hw ↦ (hFp_spec w hw).1) gB rightB hgB_nn hgB_sum hrightB_val hgB_bound
      | succ k₁' =>
        exact closedCut_fiber_succ_le B hρ0 hρ1 hφ hC₀ hA hk1_le hk2_le hmid_le Fp
          (fun w hw ↦ ⟨(hFp_spec w hw).1, (hFp_spec w hw).2.1, (hFp_spec w hw).2.2.1⟩)
          ⟨w₀, Finset.mem_filter.mpr ⟨hw₀F, hw₀p⟩⟩ gB rightB hgB_nn hgB_sum hrightB_val hgB_bound
    · have hzero : ∀ w ∈ F, (if hw : IsOneSidedPrefix T n x w then
          Real.exp (birkhoffSum (oneSidedMarkovShift T) (t • φ) n (oneSidedPrefixCons w x hw)) * 1
          else 0) = 0 := fun w hw ↦ by
        have hnp : ¬ IsOneSidedPrefix T n x w := fun hp ↦ hvalid ⟨w, hw, hp⟩
        simp only [hnp, ↓reduceDIte]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]; positivity
  refine le_of_tendsto_of_tendsto (tendsto_log_sftPartitionSum_div (abs_smul_le hMφ t))
    (closedCut_tendsto_log_envelope hK₀_pos) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hlog := Real.log_le_log (sftPartitionSum_pos (abs_smul_le hMφ t) n) (hZ_bound n)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc Real.log (sftPartitionSum T (t • φ) n) / (n : ℝ)
      ≤ (Real.log (((n + 1 : ℝ) * (n + 1 : ℝ)) * K₀) + (n : ℝ) * P) / (n : ℝ) := hdiv
    _ = Real.log (((n + 1 : ℝ) * (n + 1 : ℝ)) * K₀) / (n : ℝ) + P := by field_simp [hn0]

/-- Strong-induction worker proving `HasZeroTempDichotomy` for arbitrary finite-alphabet SFTs. -/
private lemma dichotomy_by_card (n : ℕ) : ∀ (ι : Type*) [Fintype ι],
    Fintype.card ι ≤ n → ∀ {T : ι → ι → Prop} [Nonempty (OneSidedMarkovSpace T)]
    {ρ : ℝ}, 0 < ρ → ρ < 1 → ∀ {φ : OneSidedMarkovSpace T → ℝ},
    IsOneSidedHolder ρ φ →
    HasZeroTempDichotomy (fun t : ℝ ↦ sftTopologicalPressure T (t • φ)) := by
  induction n with
  | zero =>
    intro ι _ hn T hne _ _ _ _ _
    have : Nonempty ι := ⟨(Classical.arbitrary (OneSidedMarkovSpace T)).1 0⟩
    have := Fintype.card_pos (α := ι); omega
  | succ m ih =>
    intro ι _ hn T hne ρ hρ0 hρ1 φ hφ
    classical
    by_cases hirr : (Matrix.transitionMatrix ℝ T).IsIrreducible
    · exact sftTopologicalPressure_dichotomy_of_isIrreducible hirr hρ0 hρ1 hφ
    · have hMφ : ∀ y, |φ y| ≤ oneSidedSupNorm φ := abs_apply_le_oneSidedSupNorm hφ
      have hnot := mt (Matrix.isIrreducible_iff_exists_pow_pos
        (Matrix.transitionMatrix_nonneg ℝ T)).mpr hirr
      push Not at hnot
      obtain ⟨a₀, b₀, hab⟩ := hnot
      let B : Set ι := {y : ι | ∃ k : ℕ, 0 < k ∧ 0 < (Matrix.transitionMatrix ℝ T ^ k) a₀ y}
      have hb₀ : b₀ ∉ B := fun ⟨k, hk, hpos⟩ ↦ (not_lt.mpr (hab k hk)) hpos
      have hB_cl : ∀ a ∈ B, ∀ b, T a b → b ∈ B := by
        rintro a ⟨k, hk, hpos⟩ b hab'
        exact ⟨k + 1, by omega, pow_transitionMatrix_pos_mul hpos
          (by simp [Matrix.transitionMatrix_apply, hab'])⟩
      by_cases hBne : B.Nonempty
      · let A : Set ι := Bᶜ
        have hsum_AB : Fintype.card A + Fintype.card B = Fintype.card ι := by
          dsimp [A]
          rw [Fintype.card_compl_set]
          exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
        have hA_card : Fintype.card A ≤ m := by
          obtain ⟨yB, hyB⟩ := hBne
          have hpos : 0 < Fintype.card B := Fintype.card_pos_iff.mpr ⟨⟨yB, hyB⟩⟩
          omega
        have hB_card : Fintype.card B ≤ m := by
          have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨⟨b₀, hb₀⟩⟩
          omega
        let TA : A → A → Prop := fun u v ↦ T u.1 v.1
        let TB : B → B → Prop := fun u v ↦ T u.1 v.1
        let φA : OneSidedMarkovSpace TA → ℝ := fun y ↦ φ (embMarkov A y)
        let φB : OneSidedMarkovSpace TB → ℝ := fun y ↦ φ (embMarkov B y)
        by_cases hneB : Nonempty (OneSidedMarkovSpace TB)
        · by_cases hneA : Nonempty (OneSidedMarkovSpace TA)
          · have hPeq (t : ℝ) : sftTopologicalPressure T (t • φ) =
                max (sftTopologicalPressure TA (t • φA)) (sftTopologicalPressure TB (t • φB)) := by
              have hleA : sftTopologicalPressure TA (t • φA) ≤
                  sftTopologicalPressure T (t • φ) :=
                sftTopologicalPressure_restrict_le A (ψ := t • φ) (abs_smul_le hMφ t)
              have hleB : sftTopologicalPressure TB (t • φB) ≤
                  sftTopologicalPressure T (t • φ) :=
                sftTopologicalPressure_restrict_le B (ψ := t • φ) (abs_smul_le hMφ t)
              refine le_antisymm ?_ (max_le hleA hleB)
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              let Pm := max (sftTopologicalPressure TA (t • φA))
                (sftTopologicalPressure TB (t • φB)) + ε
              have hPmA : sftTopologicalPressure TA (t • φA) < Pm :=
                lt_add_of_le_of_pos (le_max_left _ _) hε
              have hPmB : sftTopologicalPressure TB (t • φB) < Pm :=
                lt_add_of_le_of_pos (le_max_right _ _) hε
              obtain ⟨CA, hCA1, hCA⟩ := exists_partitionSum_envelope (T := TA) (ψ := t • φA)
                (abs_smul_le (fun y ↦ hMφ (embMarkov A y)) t) hPmA
              obtain ⟨CB, hCB1, hCB⟩ := exists_partitionSum_envelope (T := TB) (ψ := t • φB)
                (abs_smul_le (fun y ↦ hMφ (embMarkov B y)) t) hPmB
              let C₀ := max CA CB
              refine sftTopologicalPressure_le_of_closed_cut B hB_cl hρ0 hρ1 hφ t Pm C₀
                (hCA1.trans (le_max_left _ _)) (fun x k ↦ ?_) (fun x k ↦ ?_)
              · exact (le_csSup (bddAbove_sftTransferOp_iterate_one
                  (fun y ↦ le_trans (le_abs_self _) (abs_smul_le (fun z ↦ hMφ (embMarkov A z)) t y))
                  k) ⟨x, rfl⟩).trans ((hCA k).trans
                    (mul_le_mul_of_nonneg_right (le_max_left CA CB) (Real.exp_pos _).le))
              · exact (le_csSup (bddAbove_sftTransferOp_iterate_one
                  (fun y ↦ le_trans (le_abs_self _) (abs_smul_le (fun z ↦ hMφ (embMarkov B z)) t y))
                  k) ⟨x, rfl⟩).trans ((hCB k).trans
                    (mul_le_mul_of_nonneg_right (le_max_right CA CB) (Real.exp_pos _).le))
            have hdA := ih A hA_card hρ0 hρ1 (isOneSidedHolder_comp_embMarkov A hφ)
            have hdB := ih B hB_card hρ0 hρ1 (isOneSidedHolder_comp_embMarkov B hφ)
            have heq : (fun t : ℝ ↦ sftTopologicalPressure T (t • φ)) =
                fun t ↦ max (sftTopologicalPressure TA (t • φA))
                  (sftTopologicalPressure TB (t • φB)) := funext hPeq
            rw [heq]; exact hdA.sup hdB
          · have hPeq (t : ℝ) : sftTopologicalPressure T (t • φ) =
                sftTopologicalPressure TB (t • φB) := by
              have hleB : sftTopologicalPressure TB (t • φB) ≤
                  sftTopologicalPressure T (t • φ) :=
                sftTopologicalPressure_restrict_le B (ψ := t • φ) (abs_smul_le hMφ t)
              refine le_antisymm ?_ hleB
              refine le_of_forall_pos_le_add fun ε hε ↦ ?_
              let Pm := sftTopologicalPressure TB (t • φB) + ε
              have hPmB : sftTopologicalPressure TB (t • φB) < Pm := lt_add_of_pos_right _ hε
              obtain ⟨CB, hCB1, hCB⟩ := exists_partitionSum_envelope (T := TB) (ψ := t • φB)
                (abs_smul_le (fun y ↦ hMφ (embMarkov B y)) t) hPmB
              refine sftTopologicalPressure_le_of_closed_cut B hB_cl hρ0 hρ1 hφ t Pm CB hCB1
                (fun x _ ↦ False.elim (hneA ⟨x⟩)) (fun x k ↦ ?_)
              exact (le_csSup (bddAbove_sftTransferOp_iterate_one
                (fun y ↦ le_trans (le_abs_self _) (abs_smul_le (fun z ↦ hMφ (embMarkov B z)) t y))
                k) ⟨x, rfl⟩).trans (hCB k)
            have heq : (fun t : ℝ ↦ sftTopologicalPressure T (t • φ)) =
                fun t ↦ sftTopologicalPressure TB (t • φB) := funext hPeq
            rw [heq]; exact ih B hB_card hρ0 hρ1 (isOneSidedHolder_comp_embMarkov B hφ)
        · have hallA : ∀ x : OneSidedMarkovSpace T, ∀ k : ℕ, x.1 k ∈ A := fun x k hkB ↦ by
            have hallB (j : ℕ) : x.1 (k + j) ∈ B := by
              induction j with
              | zero => simpa using hkB
              | succ r ihj => exact hB_cl _ ihj _ (by simpa [Nat.add_assoc] using x.2 (k + r))
            exact hneB ⟨⟨fun j ↦ ⟨x.1 (k + j), hallB j⟩, fun j ↦ by
              simpa [Nat.add_assoc] using x.2 (k + j)⟩⟩
          have : Nonempty (OneSidedMarkovSpace TA) :=
            ⟨⟨fun k ↦ ⟨(Classical.arbitrary (OneSidedMarkovSpace T)).1 k, hallA _ k⟩,
              fun k ↦ (Classical.arbitrary (OneSidedMarkovSpace T)).2 k⟩⟩
          have heq : (fun t : ℝ ↦ sftTopologicalPressure T (t • φ)) =
              fun t ↦ sftTopologicalPressure TA (t • φA) := funext fun t ↦
            sftTopologicalPressure_restrict_eq_of_all_mem A hallA (abs_smul_le hMφ t)
          rw [heq]; exact ih A hA_card hρ0 hρ1 (isOneSidedHolder_comp_embMarkov A hφ)
      · let S : Set ι := ({a₀} : Set ι)ᶜ
        have hS_card : Fintype.card S ≤ m := by
          have h1 : Fintype.card S + Fintype.card ({a₀} : Set ι) = Fintype.card ι := by
            dsimp [S]
            rw [Fintype.card_compl_set]
            exact Nat.sub_add_cancel (Fintype.card_subtype_le _)
          have h2 : 0 < Fintype.card ({a₀} : Set ι) :=
            Fintype.card_pos_iff.mpr ⟨⟨a₀, Set.mem_singleton a₀⟩⟩
          omega
        have hallS : ∀ x : OneSidedMarkovSpace T, ∀ k : ℕ, x.1 k ∈ S := fun x k hxeq ↦ by
          have hxeq' : x.1 k = a₀ := Set.mem_singleton_iff.mp hxeq
          have hst : T a₀ (x.1 (k + 1)) := hxeq' ▸ x.2 k
          exact hBne ⟨x.1 (k + 1), 1, one_pos, by simp [Matrix.transitionMatrix_apply, hst]⟩
        let TS : S → S → Prop := fun u v ↦ T u.1 v.1
        have : Nonempty (OneSidedMarkovSpace TS) :=
          ⟨⟨fun k ↦ ⟨(Classical.arbitrary (OneSidedMarkovSpace T)).1 k, hallS _ k⟩,
            fun k ↦ (Classical.arbitrary (OneSidedMarkovSpace T)).2 k⟩⟩
        have heq : (fun t : ℝ ↦ sftTopologicalPressure T (t • φ)) =
            fun t ↦ sftTopologicalPressure TS (t • fun y ↦ φ (embMarkov S y)) := funext fun t ↦
          sftTopologicalPressure_restrict_eq_of_all_mem S hallS (abs_smul_le hMφ t)
        rw [heq]; exact ih S hS_card hρ0 hρ1 (isOneSidedHolder_comp_embMarkov S hφ)

/-- **General SFT Zero-Temperature Dichotomy**: for ANY finite-alphabet SFT `T` (possibly reducible
or periodic) with nonempty shift space and ANY one-sided `ρ`-Hölder potential `φ` (`0 < ρ < 1`),
the pressure asymptote `t * maxErgodicAverage T φ + h₀` satisfies a sharp dichotomy: either
`sftTopologicalPressure T (t • φ) = t * β + h₀` eventually, or it exceeds `t * β + h₀` by an
exponential gap `≥ c * exp (-α * t)` eventually. -/
theorem sftTopologicalPressure_dichotomy {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) :
    ∃ h₀ : ℝ,
      (∀ t : ℝ, 0 ≤ t → t * maxErgodicAverage T φ + h₀ ≤ sftTopologicalPressure T (t • φ)) ∧
      Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • φ) - t * maxErgodicAverage T φ)
        atTop (𝓝 h₀) ∧
      ((∀ᶠ t in atTop, sftTopologicalPressure T (t • φ) = t * maxErgodicAverage T φ + h₀) ∨
        ∃ c > 0, ∃ α > 0, ∀ᶠ t in atTop,
          c * Real.exp (-α * t) ≤
            sftTopologicalPressure T (t • φ) - (t * maxErgodicAverage T φ + h₀)) := by
  classical
  obtain ⟨β, h₀, hlo, hlim, hdich⟩ :=
    dichotomy_by_card (Fintype.card ι) ι le_rfl hρ0 hρ1 hφ
  have hβ : maxErgodicAverage T φ = β := by
    refine maxErgodicAverage_eq_of_tendsto (abs_apply_le_oneSidedSupNorm hφ) ?_
    have hdiv : Tendsto (fun t : ℝ ↦ (sftTopologicalPressure T (t • φ) - t * β) / t)
        atTop (𝓝 0) := by simpa using hlim.div_atTop tendsto_id
    have hsum : Tendsto (fun t : ℝ ↦ β + (sftTopologicalPressure T (t • φ) - t * β) / t)
        atTop (𝓝 β) := by simpa [add_zero] using (tendsto_const_nhds (x := β)).add hdiv
    refine hsum.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have ht0 : t ≠ 0 := by linarith
    dsimp; field_simp [ht0]; ring
  rw [hβ]; exact ⟨h₀, hlo, hlim, hdich⟩

/-- **General SFT Super-Exponential Asymptote Obstruction**: no finite-alphabet SFT `T` and
one-sided `ρ`-Hölder potential `φ` (`0 < ρ < 1`) can have topological pressure strictly above a
linear asymptote `a * t + b` for all sufficiently large `t` while converging to `a * t + b` faster
than every exponential `exp (-K * t)`. -/
theorem not_superexp_asymptote_sftTopologicalPressure {ι : Type*} [Fintype ι] {T : ι → ι → Prop}
    [Nonempty (OneSidedMarkovSpace T)] {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    {φ : OneSidedMarkovSpace T → ℝ} (hφ : IsOneSidedHolder ρ φ) :
    ¬ ∃ (α a b : ℝ),
        (∀ t : ℝ, α < t → a * t + b < sftTopologicalPressure T (t • φ)) ∧
        (∀ K : ℝ, 0 < K →
          Tendsto (fun t : ℝ ↦ (sftTopologicalPressure T (t • φ) - (a * t + b)) *
            Real.exp (K * t)) atTop (𝓝 0)) := by
  rintro ⟨α₀, a, b, hgt, hsuper⟩
  obtain ⟨h₀, _, hlim, hdich⟩ := sftTopologicalPressure_dichotomy hρ0 hρ1 hφ
  let β := maxErgodicAverage T φ
  have hdiff0 : Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • φ) - (a * t + b))
      atTop (𝓝 0) := by
    have h1 := hsuper 1 one_pos
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hmul : Tendsto (fun t : ℝ ↦
        (sftTopologicalPressure T (t • φ) - (a * t + b)) * Real.exp (1 * t) * Real.exp (-t))
        atTop (𝓝 0) := by simpa using h1.mul hexp
    refine hmul.congr fun t ↦ ?_
    rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have haβ : a = β := by
    have h1 : Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • φ) / t) atTop (𝓝 a) := by
      have hd : Tendsto (fun t : ℝ ↦ (sftTopologicalPressure T (t • φ) - (a * t + b)) / t)
          atTop (𝓝 0) := hdiff0.div_atTop tendsto_id
      have hb : Tendsto (fun t : ℝ ↦ b / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsum : Tendsto (fun t : ℝ ↦
          a + ((sftTopologicalPressure T (t • φ) - (a * t + b)) / t + b / t))
          atTop (𝓝 a) := by
        simpa [add_zero] using (tendsto_const_nhds (x := a)).add (hd.add hb)
      refine hsum.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
      have ht0 : t ≠ 0 := by linarith
      dsimp; field_simp [ht0]; ring
    exact tendsto_nhds_unique h1 (tendsto_sftTopologicalPressure_div_atTop
      (abs_apply_le_oneSidedSupNorm hφ))
  have hbh : b = h₀ := by
    have h1 : Tendsto (fun t : ℝ ↦ sftTopologicalPressure T (t • φ) - t * β) atTop (𝓝 b) := by
      have hsum : Tendsto (fun t : ℝ ↦ b + (sftTopologicalPressure T (t • φ) - (a * t + b)))
          atTop (𝓝 b) := by simpa [add_zero] using (tendsto_const_nhds (x := b)).add hdiff0
      refine hsum.congr fun t ↦ ?_
      rw [haβ]; ring
    exact tendsto_nhds_unique h1 hlim
  rcases hdich with haff | ⟨c, hc, γ, hγ, hgap⟩
  · obtain ⟨t, ht1, ht2⟩ := (haff.and (eventually_gt_atTop α₀)).exists
    have hstrict := hgt t ht2
    rw [ht1, haβ, hbh] at hstrict; linarith
  · have hlim0 := hsuper γ hγ
    have hge : ∀ᶠ t : ℝ in atTop,
        c ≤ (sftTopologicalPressure T (t • φ) - (a * t + b)) * Real.exp (γ * t) :=
      hgap.mono fun t ht ↦ by
        have hmul := mul_le_mul_of_nonneg_right ht (Real.exp_pos (γ * t)).le
        rw [mul_assoc, ← Real.exp_add, show -γ * t + γ * t = 0 by ring,
          Real.exp_zero, mul_one] at hmul
        rw [haβ, hbh]; linarith
    have hc_le : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 hge
    linarith

end GeneralSFT

/-! ### Concrete Witnesses -/

section Witnesses

/-- Positive witness 1 (constant potential on full 2-shift): `β(c) = c`, `groundStateSet = univ`,
`groundStateEntropy = log 2`, and `P(t • c) = t * c + log 2` identically (gap `= 0`). -/
theorem witness_fullRel_fin_two_const (c t : ℝ) :
    maxErgodicAverage (FullRel (Fin 2)) (fun _ ↦ c) = c ∧
    sftTopologicalPressure (FullRel (Fin 2)) (t • fun _ ↦ c) = t * c + Real.log 2 := by
  have : Nonempty (OneSidedMarkovSpace (FullRel (Fin 2))) :=
    ⟨⟨fun _ ↦ 0, fun _ ↦ trivial⟩⟩
  refine ⟨maxErgodicAverage_const (FullRel (Fin 2)) c, ?_⟩
  have hrew : (t • fun _ : OneSidedMarkovSpace (FullRel (Fin 2)) ↦ c) =
      fun x ↦ (0 : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ) x + t * c := by
    ext x; simp
  rw [hrew, sftTopologicalPressure_add_const_of_abs_le (M := 0) (fun _ ↦ by simp),
    sftTopologicalPressure_fullRel_fin_two_zero]; ring

/-- Non-constant witness on `FullRel (Fin 2)`: `φ x = if x_0 = 0 then 0 else 1` has
`IsOneSidedHolder (1/2) φ`, exact pressure `log (1 + exp t)`, maximal ergodic average `1`,
and positive exponential gap `log (1 + exp (-t)) > 0`. -/
theorem witness_fullRel_fin_two_indicator :
    let φ : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ := fun x ↦ if x.1 0 = 0 then 0 else 1
    IsOneSidedHolder (1 / 2) φ ∧
    maxErgodicAverage (FullRel (Fin 2)) φ = 1 ∧
    (∀ t : ℝ, sftTopologicalPressure (FullRel (Fin 2)) (t • φ) = Real.log (1 + Real.exp t)) ∧
    (∀ t : ℝ, sftTopologicalPressure (FullRel (Fin 2)) (t • φ) - t =
      Real.log (1 + Real.exp (-t)) ∧ 0 < Real.log (1 + Real.exp (-t))) := by
  classical
  have : Nonempty (OneSidedMarkovSpace (FullRel (Fin 2))) := ⟨⟨fun _ ↦ 0, fun _ ↦ trivial⟩⟩
  let φ : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ := fun x ↦ if x.1 0 = 0 then 0 else 1
  have hM : ∀ x, |φ x| ≤ 1 := fun x ↦ by dsimp [φ]; split_ifs <;> norm_num
  have hhol : IsOneSidedHolder (1 / 2) φ := by
    refine (isOneSidedHolder_of_bounds (S := 1) (H := 1) (by norm_num) (by norm_num) (by norm_num)
      hM fun n x y hxy ↦ ?_).1
    cases n with
    | zero => dsimp [φ]; split_ifs <;> norm_num
    | succ m =>
      have h0 : x.1 0 = y.1 0 := hxy 0 (Nat.succ_pos m)
      dsimp [φ]; rw [h0, sub_self, abs_zero]; positivity
  have hP (t : ℝ) : sftTopologicalPressure (FullRel (Fin 2)) (t • φ) =
      Real.log (1 + Real.exp t) := by
    have hL (n : ℕ) (x : OneSidedMarkovSpace (FullRel (Fin 2))) :
        (sftTransferOp (FullRel (Fin 2)) (t • φ))^[n] (fun _ ↦ 1) x = (1 + Real.exp t) ^ n := by
      induction n generalizing x with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', sftTransferOp_def]
        rw [Fin.sum_univ_two]
        have h0 : FullRel (Fin 2) 0 (x.1 0) := trivial
        have h1 : FullRel (Fin 2) 1 (x.1 0) := trivial
        simp only [h0, h1, ↓reduceDIte, ih, Pi.smul_apply, smul_eq_mul, φ,
          oneSidedMarkovCons_val_zero, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, mul_zero,
          Real.exp_zero, mul_one, one_mul]
        ring
    have hZ (n : ℕ) : sftPartitionSum (FullRel (Fin 2)) (t • φ) n = (1 + Real.exp t) ^ n := by
      rw [sftPartitionSum_def]
      have hrange : Set.range (fun x ↦ (sftTransferOp (FullRel (Fin 2)) (t • φ))^[n] (fun _ ↦ 1) x)
          = {(1 + Real.exp t) ^ n} := by
        ext y; simp [hL n]
      rw [hrange, csSup_singleton]
    have htend : Tendsto (fun n : ℕ ↦
        Real.log (sftPartitionSum (FullRel (Fin 2)) (t • φ) n) / (n : ℝ)) atTop
        (𝓝 (Real.log (1 + Real.exp t))) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp; rw [hZ n, Real.log_pow]; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    exact tendsto_nhds_unique (tendsto_log_sftPartitionSum_div (abs_smul_le hM t)) htend
  have hsub (t : ℝ) : sftTopologicalPressure (FullRel (Fin 2)) (t • φ) - t =
      Real.log (1 + Real.exp (-t)) := by
    rw [hP t]
    have : 1 + Real.exp t = Real.exp t * (1 + Real.exp (-t)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
    rw [this, Real.log_mul (Real.exp_pos t).ne' (by positivity), Real.log_exp]; ring
  have hβ : maxErgodicAverage (FullRel (Fin 2)) φ = 1 := by
    refine maxErgodicAverage_eq_of_tendsto hM ?_
    have hlim0 : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have harg : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-t)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hexp
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
      rw [Real.log_one] at hcomp
      exact hcomp
    have hdiv : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)) / t) atTop (𝓝 0) :=
      hlim0.div_atTop tendsto_id
    have hsum : Tendsto (fun t : ℝ ↦ (1 : ℝ) + Real.log (1 + Real.exp (-t)) / t)
        atTop (𝓝 1) := by simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
    refine hsum.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    dsimp; rw [show sftTopologicalPressure (FullRel (Fin 2)) (t • φ) =
      t + Real.log (1 + Real.exp (-t)) by linarith [hsub t]]
    have ht0 : t ≠ 0 := by linarith
    field_simp [ht0]
  refine ⟨hhol, hβ, hP, fun t ↦ ⟨hsub t, Real.log_pos (by linarith [Real.exp_pos (-t)])⟩⟩

/-- Reducible witness: the identity shift `T i j := i = j` on `Fin 2` is NOT irreducible, and
for `φ x = if x_0 = 0 then 0 else 1`, its pressure is `max 0 t` (exact affine eventually,
`β = 1`, `h₀ = 0`). -/
theorem witness_reducible_identity_fin_two :
    let T : Fin 2 → Fin 2 → Prop := fun i j ↦ i = j
    let φ : OneSidedMarkovSpace T → ℝ := fun x ↦ if x.1 0 = 0 then 0 else 1
    ¬ (Matrix.transitionMatrix ℝ T).IsIrreducible ∧
    (∀ t : ℝ, sftTopologicalPressure T (t • φ) = max 0 t) ∧
    maxErgodicAverage T φ = 1 := by
  classical
  let T : Fin 2 → Fin 2 → Prop := fun i j ↦ i = j
  let φ : OneSidedMarkovSpace T → ℝ := fun x ↦ if x.1 0 = 0 then 0 else 1
  have : Nonempty (OneSidedMarkovSpace T) := ⟨⟨fun _ ↦ 0, fun _ ↦ rfl⟩⟩
  have hM : ∀ x, |φ x| ≤ 1 := fun x ↦ by dsimp [φ]; split_ifs <;> norm_num
  have hnot_irr : ¬ (Matrix.transitionMatrix ℝ T).IsIrreducible := by
    intro hirr
    obtain ⟨n, _, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos
      (Matrix.transitionMatrix_nonneg ℝ T)).mp hirr 0 1
    have hM1 : Matrix.transitionMatrix ℝ T = 1 := by
      ext i j; by_cases h : i = j <;> simp [T, Matrix.transitionMatrix_apply, Matrix.one_apply, h]
    rw [hM1, one_pow, Matrix.one_apply] at hpos
    simp at hpos
  have hP (t : ℝ) : sftTopologicalPressure T (t • φ) = max 0 t := by
    have hL (n : ℕ) (x : OneSidedMarkovSpace T) :
        (sftTransferOp T (t • φ))^[n] (fun _ ↦ 1) x =
          if x.1 0 = 0 then 1 else Real.exp ((n : ℝ) * t) := by
      induction n generalizing x with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', sftTransferOp_def, Fin.sum_univ_two]
        by_cases hx : x.1 0 = 0
        · have h0 : T 0 (x.1 0) := hx.symm
          have h1 : ¬ T 1 (x.1 0) := by rw [hx]; decide
          simp only [h0, h1, ↓reduceDIte, add_zero, ih, oneSidedMarkovCons_val_zero,
            ↓reduceIte, Pi.smul_apply, smul_eq_mul, φ, mul_zero, Real.exp_zero, mul_one]
          simp [hx]
        · have hx1 : x.1 0 = 1 := by
            rcases Fin.eq_zero_or_eq_succ (x.1 0) with h | ⟨j, hj⟩
            · exact False.elim (hx h)
            · fin_cases j; exact hj
          have h0 : ¬ T 0 (x.1 0) := by rw [hx1]; decide
          have h1 : T 1 (x.1 0) := hx1.symm
          simp only [h0, h1, ↓reduceDIte, zero_add, ih, oneSidedMarkovCons_val_zero,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Pi.smul_apply, smul_eq_mul, φ, mul_one]
          simp only [hx, ↓reduceIte]
          rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring
    have hZ (n : ℕ) : sftPartitionSum T (t • φ) n = Real.exp ((n : ℝ) * max 0 t) := by
      rw [sftPartitionSum_def]
      refine le_antisymm ?_ ?_
      · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩; dsimp only; rw [hL n x]
        split_ifs
        · rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (mul_nonneg (Nat.cast_nonneg n)
            (le_max_left 0 t))
        · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right 0 t)
            (Nat.cast_nonneg n))
      · rcases le_total 0 t with ht | ht
        · rw [max_eq_right ht]
          let x1 : OneSidedMarkovSpace T := ⟨fun _ ↦ 1, fun _ ↦ rfl⟩
          have hval : Real.exp ((n : ℝ) * t) = (sftTransferOp T (t • φ))^[n] (fun _ ↦ 1) x1 := by
            rw [hL n x1]; simp [x1]
          exact hval.trans_le (le_csSup (bddAbove_sftTransferOp_iterate_one
            (fun y ↦ le_trans (le_abs_self _) (abs_smul_le hM t y)) n) ⟨x1, rfl⟩)
        · rw [max_eq_left ht, mul_zero, Real.exp_zero]
          let x0 : OneSidedMarkovSpace T := ⟨fun _ ↦ 0, fun _ ↦ rfl⟩
          have hval : (1 : ℝ) = (sftTransferOp T (t • φ))^[n] (fun _ ↦ 1) x0 := by
            rw [hL n x0]; simp [x0]
          exact hval.trans_le (le_csSup (bddAbove_sftTransferOp_iterate_one
            (fun y ↦ le_trans (le_abs_self _) (abs_smul_le hM t y)) n) ⟨x0, rfl⟩)
    have htend : Tendsto (fun n : ℕ ↦ Real.log (sftPartitionSum T (t • φ) n) / (n : ℝ)) atTop
        (𝓝 (max 0 t)) := by
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      dsimp; rw [hZ n, Real.log_exp]; have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn0]
    exact tendsto_nhds_unique (tendsto_log_sftPartitionSum_div (abs_smul_le hM t)) htend
  have hβ : maxErgodicAverage T φ = 1 := by
    refine maxErgodicAverage_eq_of_tendsto hM ?_
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    dsimp; rw [hP t, max_eq_right (by linarith : (0 : ℝ) ≤ t), div_self (by linarith : t ≠ 0)]
  exact ⟨hnot_irr, hP, hβ⟩

end Witnesses

end Dynamics
