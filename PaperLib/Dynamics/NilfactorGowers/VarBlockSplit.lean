module

public import PaperLib.Dynamics.NilfactorGowers.DyadicVariation
public import PaperLib.Dynamics.NilfactorGowers.ShortStepBounds
public import PaperLib.Dynamics.NilfactorGowers.VariationalTransfer

import Mathlib.Data.Nat.Log

/-!
# Deterministic Variational Block Splitting, Tail Cutoff, and Countable-Sum Lemmas

Purely deterministic inequalities for `rVariationSeminorm`, `oscillationOperator`, and
`jumpCountingFunction` used in the dyadic and short-variation lattice bounds:

1. **Multi-block `V²` concatenation** (`rVariationSeminorm_two_Icc_partition_le`): bounds
   `V²([a 0, a T])` by `3 * ∑ t : Fin T, V²([a t, a (t+1)])` with constant `3` independent of `T`.
2. **Clamped Rademacher–Menshov reduction** (`exists_rVariationSeminorm_two_Icc_strictMono_levels`):
   bounds `V²([a, b])` by `2` times a sum of `L + 1` (`b - a ≤ 2 ^ L`) strictly monotone
   difference square sums inside `[a, b]`.
3. **Finite-prefix / tail cutoff splitting** for `oscillationOperator` and `jumpCountingFunction`
   on `{k | k₀ ≤ k}` at any threshold `K₁ ≥ k₀`.
4. **Weighted countable-sum inequalities** for `oscillationOperator` and `λ * N_λ^{1/2}`
   (`oscillationOperator_tsum_le`, `jump_sqrt_tsum_le`, `eLpNorm_oscillation_tsum_geom_le`,
   `eLpNorm_jump_sqrt_tsum_geom_le`), enabling geometrically convergent summation over infinitely
   many Ionescu–Wainger frequency shells.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory
open MeasureTheory.VariationalTransfer MeasureTheory.ShortStepBounds

namespace MeasureTheory.VarBlockSplit

/-! ### 0. Shared `ℝ≥0∞` and Counting-Measure `eLpNorm` Helpers -/

private lemma iSup_rpow_eq_aux {ι : Type*} (f : ι → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    (⨆ i, f i) ^ s = ⨆ i, f i ^ s :=
  OrderIso.map_iSup ⟨⟨fun z : ℝ≥0∞ ↦ z ^ s, fun z ↦ z ^ (1 / s),
    fun z ↦ by dsimp only; rw [← ENNReal.rpow_mul, mul_one_div_cancel hs.ne', ENNReal.rpow_one],
    fun z ↦ by dsimp only; rw [← ENNReal.rpow_mul, one_div_mul_cancel hs.ne', ENNReal.rpow_one]⟩,
    fun {a b} ↦ ⟨fun h ↦ by
      change a ^ s ≤ b ^ s at h
      have h2 := ENNReal.rpow_le_rpow h (one_div_nonneg.mpr hs.le)
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne',
        ENNReal.rpow_one, ENNReal.rpow_one] at h2,
    fun h ↦ ENNReal.rpow_le_rpow h hs.le⟩⟩ f

private lemma ennreal_sqrt_add_le (x y : ℝ≥0∞) :
    (x + y) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) := by
  have hsq : x + y ≤ (x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, add_sq', ← ENNReal.rpow_two, ← ENNReal.rpow_two,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    simp only [show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]
    calc x + y = x + y + 0 := (add_zero _).symm
      _ ≤ x + y + 2 * x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := add_le_add le_rfl bot_le
      _ = x + y + 2 * x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ) := rfl
  calc (x + y) ^ (1 / 2 : ℝ)
      ≤ ((x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsq (by norm_num)
    _ = x ^ (1 / 2 : ℝ) + y ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num

private lemma ennreal_sqrt_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∑ i ∈ s, f i) ^ (1 / 2 : ℝ) ≤ ∑ i ∈ s, f i ^ (1 / 2 : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ennreal_sqrt_add_le _ _).trans (add_le_add le_rfl ih)

private lemma ennreal_sqrt_tsum_le (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) ^ (1 / 2 : ℝ) ≤ ∑' n : ℕ, f n ^ (1 / 2 : ℝ) := by
  rw [ENNReal.tsum_eq_iSup_nat, iSup_rpow_eq_aux _ (by norm_num : (0 : ℝ) < 1 / 2)]
  refine iSup_le fun N ↦ (ennreal_sqrt_finset_sum_le _ _).trans ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  exact le_iSup (fun M ↦ ∑ n ∈ Finset.range M, f n ^ (1 / 2 : ℝ)) N

private lemma finset_sum_biUnion_ennreal_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ≥0∞) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by simp
    rw [hunion, Finset.sum_union Finset.disjoint_sdiff]
    exact add_le_add le_rfl ((Finset.sum_le_sum_of_subset Finset.sdiff_subset).trans ih)

private lemma fin_telescope (T : ℕ) (g : Fin (T + 1) → ℂ) :
    g (Fin.last T) - g 0 = ∑ t : Fin T, (g t.succ - g t.castSucc) := by
  induction T with
  | zero => simp
  | succ T' ih =>
    rw [Fin.sum_univ_castSucc]
    have hsub := ih (fun k ↦ g k.castSucc)
    change g (Fin.last (T' + 1)) - g 0 =
      (∑ x : Fin T', (g x.castSucc.succ - g x.castSucc.castSucc)) +
        (g (Fin.last T').succ - g (Fin.last T').castSucc)
    have h0 : (0 : Fin (T' + 1)).castSucc = (0 : Fin (T' + 2)) := rfl
    have hlast : (Fin.last T').succ = Fin.last (T' + 1) := rfl
    have hsum : ∑ x : Fin T', (g x.castSucc.succ - g x.castSucc.castSucc) =
        ∑ x : Fin T', (g x.succ.castSucc - g x.castSucc.castSucc) := rfl
    rw [hsum, ← hsub, h0, hlast]
    ring

private lemma eLpNorm_const_mul_ennreal_count {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤)
    (c : ℝ≥0∞) (F : α → ℝ≥0∞) :
    eLpNorm (fun x ↦ c * F x) p Measure.count = c * eLpNorm F p Measure.count := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      (measurable_of_countable _).aestronglyMeasurable]
  simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
  rw [lintegral_const_mul _ (measurable_of_countable _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hpr.ne', ENNReal.rpow_one]

private lemma eLpNorm_add_ennreal_count {α : Type*} [MeasurableSpace α]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f g : α → ℝ≥0∞) :
    eLpNorm (fun x ↦ f x + g x) p Measure.count ≤
      eLpNorm f p Measure.count + eLpNorm g p Measure.count :=
  eLpNorm_add_le (f := f) (g := g) hp

private lemma eLpNorm_prefix_sum_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {k₀ K₁ : ℕ} (hk₀ : k₀ ≤ K₁) (A : ℕ → α → ℂ) {C₀ E : ℝ≥0∞}
    (hlow : ∀ k ∈ Set.Icc k₀ K₁, eLpNorm (A k) p Measure.count ≤ C₀ * E) :
    eLpNorm (fun x : α ↦ ∑ k ∈ Finset.Ico k₀ K₁,
        (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) p Measure.count ≤
      2 * (K₁ : ℝ≥0∞) * C₀ * E := by
  have _ := hpt
  have hnorm_eq : ∀ k : ℕ, eLpNorm (fun x : α ↦ ENNReal.ofReal ‖A k x‖) p Measure.count =
      eLpNorm (A k) p Measure.count := fun k ↦ by
    simp_rw [ofReal_norm]
    exact eLpNorm_eNorm _ (measurable_of_countable _).aestronglyMeasurable
  have hcard : ((Finset.Ico k₀ K₁).card : ℝ≥0∞) ≤ (K₁ : ℝ≥0∞) := by
    exact_mod_cast (show (Finset.Ico k₀ K₁).card ≤ K₁ by simp)
  calc eLpNorm (fun x : α ↦ ∑ k ∈ Finset.Ico k₀ K₁,
          (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) p Measure.count
      ≤ ∑ k ∈ Finset.Ico k₀ K₁,
          eLpNorm (fun x : α ↦ ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)
            p Measure.count := eLpNorm_finset_sum_ennreal_le_count hp _ _
    _ ≤ ∑ k ∈ Finset.Ico k₀ K₁,
          (eLpNorm (A k) p Measure.count + eLpNorm (A K₁) p Measure.count) :=
        Finset.sum_le_sum fun k _ ↦ by
          refine (eLpNorm_add_ennreal_count hp _ _).trans_eq ?_
          rw [hnorm_eq k, hnorm_eq K₁]
    _ ≤ ∑ _k ∈ Finset.Ico k₀ K₁, (C₀ * E + C₀ * E) :=
        Finset.sum_le_sum fun k hk ↦ add_le_add
          (hlow k ⟨(Finset.mem_Ico.mp hk).1, (Finset.mem_Ico.mp hk).2.le⟩)
          (hlow K₁ ⟨hk₀, le_rfl⟩)
    _ = ((Finset.Ico k₀ K₁).card : ℝ≥0∞) * (2 * (C₀ * E)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; congr 1; ring
    _ ≤ (K₁ : ℝ≥0∞) * (2 * (C₀ * E)) := by gcongr
    _ = 2 * (K₁ : ℝ≥0∞) * C₀ * E := by ring

/-! ### 1. Multi-Block `V²` Concatenation -/

private lemma enorm_diff_le_rVariationSeminorm_two {Idx : Set ℕ} {m n : ℕ}
    (hm : m ∈ Idx) (hn : n ∈ Idx) (hmn : m ≤ n) (f : ℕ → ℂ) :
    ENNReal.ofReal ‖f n - f m‖ ≤ rVariationSeminorm Idx 2 f := by
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp
  · let s : Fin 2 → ℕ := ![m, n]
    have hs : StrictMono s := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [s]
    have hmem : ∀ i : Fin 2, s i ∈ Idx := fun i ↦ by fin_cases i <;> simpa [s]
    rw [rVariationSeminorm_def]
    refine le_iSup_of_le 1 <| le_iSup_of_le le_rfl <| le_iSup_of_le s <|
      le_iSup_of_le hs <| le_iSup_of_le hmem ?_
    simp only [Fin.sum_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, s,
      Matrix.cons_val_zero, Matrix.cons_val_one, ← ENNReal.rpow_mul]
    norm_num

/-- Multi-block `V²` concatenation: for any monotone partition `a 0 ≤ a 1 ≤ ... ≤ a T`,
`V²([a 0, a T]) ≤ 3 * ∑ t : Fin T, V²([a t, a (t+1)])` with constant `3` independent of `T`. -/
theorem rVariationSeminorm_two_Icc_partition_le {T : ℕ} (a : Fin (T + 1) → ℕ)
    (ha : Monotone a) (f : ℕ → ℂ) :
    rVariationSeminorm (Set.Icc (a 0) (a (Fin.last T))) 2 f ≤
      3 * ∑ t : Fin T, rVariationSeminorm (Set.Icc (a t.castSucc) (a t.succ)) 2 f := by
  classical
  let V : Fin T → ℝ≥0∞ := fun t ↦ rVariationSeminorm (Set.Icc (a t.castSucc) (a t.succ)) 2 f
  rw [rVariationSeminorm_def]
  refine iSup_le fun K ↦ iSup_le fun _ ↦ iSup_le fun s ↦ iSup_le fun hs ↦ iSup_le fun hmem ↦ ?_
  let isInt (j : Fin K) : Prop :=
    ∃ t : Fin T, a t.castSucc ≤ s j.castSucc ∧ s j.succ ≤ a t.succ
  let Jint : Finset (Fin K) := Finset.univ.filter isInt
  let Jstr : Finset (Fin K) := Finset.univ.filter fun j ↦ ¬ isInt j
  have hsplit : ∑ j : Fin K, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ) =
      (∑ j ∈ Jint, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) +
      (∑ j ∈ Jstr, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isInt]
  have hint_bd :
      (∑ j ∈ Jint, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ∑ t : Fin T, V t := by
    have hcov : Jint ⊆ Finset.univ.biUnion fun t : Fin T ↦
        Finset.univ.filter fun j : Fin K ↦ a t.castSucc ≤ s j.castSucc ∧ s j.succ ≤ a t.succ := by
      intro j hj
      obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
      exact Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht⟩⟩
    have hsum_le : ∑ j ∈ Jint, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ) ≤
        ∑ t : Fin T, ∑ j ∈ Finset.univ.filter
            (fun j : Fin K ↦ a t.castSucc ≤ s j.castSucc ∧ s j.succ ≤ a t.succ),
          ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ) :=
      (Finset.sum_le_sum_of_subset hcov).trans (finset_sum_biUnion_ennreal_le _ _ _)
    have hblock_sq : ∀ t : Fin T,
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin K ↦ a t.castSucc ≤ s j.castSucc ∧ s j.succ ≤ a t.succ),
          ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ) ≤ V t ^ (2 : ℝ) := by
      intro t
      set Ft : Finset (Fin K) :=
        Finset.univ.filter fun j : Fin K ↦ a t.castSucc ≤ s j.castSucc ∧ s j.succ ≤ a t.succ
      rcases Ft.eq_empty_or_nonempty with hemp | hne
      · simp [hemp]
      · obtain ⟨jmin, hjmin_mem, hjmin_le⟩ : ∃ j ∈ Ft, ∀ x ∈ Ft, j ≤ x :=
          ⟨Ft.min' hne, Finset.min'_mem Ft hne, fun x hx ↦ Ft.min'_le x hx⟩
        obtain ⟨jmax, hjmax_mem, hjmax_ge⟩ : ∃ j ∈ Ft, ∀ x ∈ Ft, x ≤ j :=
          ⟨Ft.max' hne, Finset.max'_mem Ft hne, fun x hx ↦ Ft.le_max' x hx⟩
        have hjmin_le_max : jmin.1 ≤ jmax.1 :=
          Fin.le_iff_val_le_val.mp (hjmin_le jmax hjmax_mem)
        have hlen : 1 ≤ jmax.1 - jmin.1 + 1 := by omega
        let L : ℕ := jmax.1 - jmin.1 + 1
        let s' : Fin (L + 1) → ℕ := fun i ↦ s ⟨jmin.1 + i.1, by omega⟩
        have hs' : StrictMono s' := fun i₁ i₂ h ↦ hs (Fin.mk_lt_mk.mpr (by omega))
        have hmem' : ∀ i : Fin (L + 1), s' i ∈ Set.Icc (a t.castSucc) (a t.succ) := fun i ↦ by
          have hlo : a t.castSucc ≤ s jmin.castSucc := (Finset.mem_filter.mp hjmin_mem).2.1
          have hhi : s jmax.succ ≤ a t.succ := (Finset.mem_filter.mp hjmax_mem).2.2
          have hi_le : i.1 ≤ jmax.1 - jmin.1 + 1 := Nat.le_of_lt_succ i.2
          have h1 : jmin.castSucc ≤ (⟨jmin.1 + i.1, by omega⟩ : Fin (K + 1)) :=
            Fin.mk_le_mk.mpr (by omega)
          have h2 : (⟨jmin.1 + i.1, by omega⟩ : Fin (K + 1)) ≤ jmax.succ :=
            Fin.mk_le_mk.mpr (by omega)
          exact ⟨hlo.trans (hs.monotone h1), (hs.monotone h2).trans hhi⟩
        have hVt : (∑ i : Fin L, ENNReal.ofReal ‖f (s' i.succ) - f (s' i.castSucc)‖ ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) ≤ V t := by
          dsimp only [V]; rw [rVariationSeminorm_def]
          exact le_iSup_of_le L <| le_iSup_of_le hlen <| le_iSup_of_le s' <|
            le_iSup_of_le hs' <| le_iSup_of_le hmem' le_rfl
        have hsq_le : ∑ i : Fin L, ENNReal.ofReal ‖f (s' i.succ) - f (s' i.castSucc)‖ ^ (2 : ℝ) ≤
            V t ^ (2 : ℝ) := by
          have h2 := ENNReal.rpow_le_rpow hVt (by norm_num : (0 : ℝ) ≤ 2)
          rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h2
        refine le_trans ?_ hsq_le
        let φ : Fin K → Fin L := fun j ↦
          if h : j ∈ Ft then ⟨j.1 - jmin.1, by
            have h1 : jmin.1 ≤ j.1 := Fin.le_iff_val_le_val.mp (hjmin_le j h)
            have h2 : j.1 ≤ jmax.1 := Fin.le_iff_val_le_val.mp (hjmax_ge j h)
            omega⟩
          else ⟨0, by omega⟩
        have hinj : Set.InjOn φ (Ft : Set (Fin K)) := fun j₁ hj₁ j₂ hj₂ hEq ↦ by
          have hj₁' : j₁ ∈ Ft := hj₁
          have hj₂' : j₂ ∈ Ft := hj₂
          have h1 : jmin.1 ≤ j₁.1 := Fin.le_iff_val_le_val.mp (hjmin_le j₁ hj₁')
          have h2 : jmin.1 ≤ j₂.1 := Fin.le_iff_val_le_val.mp (hjmin_le j₂ hj₂')
          have hEq' : (φ j₁).1 = (φ j₂).1 := congrArg Fin.val hEq
          simp only [φ, hj₁', hj₂', ↓reduceDIte] at hEq'
          exact Fin.ext (by omega)
        calc ∑ j ∈ Ft, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)
            = ∑ i ∈ Ft.image φ, ENNReal.ofReal ‖f (s' i.succ) - f (s' i.castSucc)‖ ^ (2 : ℝ) := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have h1 : jmin.1 ≤ j.1 := Fin.le_iff_val_le_val.mp (hjmin_le j hj)
              have h2 : j.1 ≤ jmax.1 := Fin.le_iff_val_le_val.mp (hjmax_ge j hj)
              have hsucc : s' (φ j).succ = s j.succ := by
                simp only [φ, hj, ↓reduceDIte, s', Fin.succ_mk]
                exact congrArg s (Fin.ext (by dsimp; omega))
              have hcast : s' (φ j).castSucc = s j.castSucc := by
                simp only [φ, hj, ↓reduceDIte, s', Fin.castSucc_mk]
                exact congrArg s (Fin.ext (by dsimp; omega))
              rw [hsucc, hcast]
          _ ≤ ∑ i : Fin L, ENNReal.ofReal ‖f (s' i.succ) - f (s' i.castSucc)‖ ^ (2 : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
    calc (∑ j ∈ Jint, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (∑ t : Fin T, V t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow
            (hsum_le.trans (Finset.sum_le_sum fun t _ ↦ hblock_sq t)) (by norm_num)
      _ ≤ ∑ t : Fin T, (V t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := ennreal_sqrt_finset_sum_le _ _
      _ = ∑ t : Fin T, V t := Finset.sum_congr rfl fun t _ ↦ by rw [← ENNReal.rpow_mul]; norm_num
  have hstr_bd :
      (∑ j ∈ Jstr, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        2 * ∑ t : Fin T, V t := by
    have hstep_le : ∀ j ∈ Jstr,
        ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ≤
          ∑ t : Fin T, if s j.castSucc < a t.succ ∧ a t.castSucc < s j.succ then V t else 0 := by
      intro j _
      let c : Fin (T + 1) → ℕ := fun k ↦ min (max (a k) (s j.castSucc)) (s j.succ)
      have hsj_lt : s j.castSucc < s j.succ := hs Fin.castSucc_lt_succ
      have hc0 : c 0 = s j.castSucc := by
        have h1 : a 0 ≤ s j.castSucc := (hmem j.castSucc).1
        dsimp only [c]; omega
      have hcT : c (Fin.last T) = s j.succ := by
        have h1 : s j.succ ≤ a (Fin.last T) := (hmem j.succ).2
        dsimp only [c]; omega
      have htele : f (s j.succ) - f (s j.castSucc) =
          ∑ t : Fin T, (f (c t.succ) - f (c t.castSucc)) := by
        rw [← hc0, ← hcT]
        exact fin_telescope T (fun k ↦ f (c k))
      rw [htele]
      have htri : ENNReal.ofReal ‖∑ t : Fin T, (f (c t.succ) - f (c t.castSucc))‖ ≤
          ∑ t : Fin T, ENNReal.ofReal ‖f (c t.succ) - f (c t.castSucc)‖ := by
        calc _ ≤ ENNReal.ofReal (∑ t : Fin T, ‖f (c t.succ) - f (c t.castSucc)‖) :=
              ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
          _ = _ := ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
      refine htri.trans (Finset.sum_le_sum fun t _ ↦ ?_)
      have hat_le : a t.castSucc ≤ a t.succ := ha (Fin.castSucc_le_succ t)
      split_ifs with hov
      · have hc1 : c t.castSucc ∈ Set.Icc (a t.castSucc) (a t.succ) := by
          dsimp only [c]; constructor <;> omega
        have hc2 : c t.succ ∈ Set.Icc (a t.castSucc) (a t.succ) := by
          dsimp only [c]; constructor <;> omega
        have hcle : c t.castSucc ≤ c t.succ := by dsimp only [c]; omega
        exact enorm_diff_le_rVariationSeminorm_two hc1 hc2 hcle f
      · have hceq : c t.succ = c t.castSucc := by dsimp only [c]; omega
        rw [hceq, sub_self, norm_zero, ENNReal.ofReal_zero]
    have hcount : ∀ t : Fin T,
        (Jstr.filter fun j ↦ s j.castSucc < a t.succ ∧ a t.castSucc < s j.succ).card ≤ 2 := by
      intro t
      let F1 : Finset (Fin K) := Finset.univ.filter fun j ↦
        s j.castSucc < a t.castSucc ∧ a t.castSucc < s j.succ
      let F2 : Finset (Fin K) := Finset.univ.filter fun j ↦
        s j.castSucc < a t.succ ∧ a t.succ < s j.succ
      have hsub : (Jstr.filter fun j ↦ s j.castSucc < a t.succ ∧ a t.castSucc < s j.succ) ⊆
          F1 ∪ F2 := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have hnot : ¬ (a t.castSucc ≤ s j.castSucc ∧ s j.succ ≤ a t.succ) := fun h ↦
          (Finset.mem_filter.mp hj.1).2 ⟨t, h⟩
        rw [Finset.mem_union]
        by_cases hlt1 : s j.castSucc < a t.castSucc
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt1, hj.2.2⟩)
        · have hlt2 : a t.succ < s j.succ := by omega
          exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.2.1, hlt2⟩)
      have hcard1 : ∀ x : ℕ, (Finset.univ.filter fun j : Fin K ↦
          s j.castSucc < x ∧ x < s j.succ).card ≤ 1 := by
        intro x
        refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
        have h₁ := (Finset.mem_filter.mp hj₁).2
        have h₂ := (Finset.mem_filter.mp hj₂).2
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : s j₁.succ ≤ s j₂.castSucc :=
            hs.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))
          omega
        · have hle : s j₂.succ ≤ s j₁.castSucc :=
            hs.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)))
          omega
      calc (Jstr.filter fun j ↦ s j.castSucc < a t.succ ∧ a t.castSucc < s j.succ).card
          ≤ (F1 ∪ F2).card := Finset.card_le_card hsub
        _ ≤ F1.card + F2.card := Finset.card_union_le F1 F2
        _ ≤ 1 + 1 := Nat.add_le_add (hcard1 (a t.castSucc)) (hcard1 (a t.succ))
        _ = 2 := rfl
    calc (∑ j ∈ Jstr, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ∑ j ∈ Jstr, (ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ennreal_sqrt_finset_sum_le _ _
      _ = ∑ j ∈ Jstr, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [← ENNReal.rpow_mul]; norm_num
      _ ≤ ∑ j ∈ Jstr, ∑ t : Fin T,
            if s j.castSucc < a t.succ ∧ a t.castSucc < s j.succ then V t else 0 :=
          Finset.sum_le_sum hstep_le
      _ = ∑ t : Fin T, ∑ j ∈ Jstr,
            if s j.castSucc < a t.succ ∧ a t.castSucc < s j.succ then V t else 0 :=
          Finset.sum_comm
      _ = ∑ t : Fin T,
            ((Jstr.filter fun j ↦ s j.castSucc < a t.succ ∧ a t.castSucc < s j.succ).card : ℝ≥0∞) *
              V t := Finset.sum_congr rfl fun t _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t : Fin T, (2 : ℝ≥0∞) * V t := Finset.sum_le_sum fun t _ ↦ by
          have hc : ((Jstr.filter fun j ↦
              s j.castSucc < a t.succ ∧ a t.castSucc < s j.succ).card : ℝ≥0∞) ≤ (2 : ℝ≥0∞) := by
            exact_mod_cast hcount t
          gcongr
      _ = 2 * ∑ t : Fin T, V t := (Finset.mul_sum _ _ _).symm
  rw [hsplit]
  calc ((∑ j ∈ Jint, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) +
          ∑ j ∈ Jstr, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∑ j ∈ Jint, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
        (∑ j ∈ Jstr, ENNReal.ofReal ‖f (s j.succ) - f (s j.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ennreal_sqrt_add_le _ _
    _ ≤ (∑ t : Fin T, V t) + 2 * ∑ t : Fin T, V t := add_le_add hint_bd hstr_bd
    _ = 3 * ∑ t : Fin T, V t := by ring

/-! ### 2. Clamped Rademacher–Menshov Reduction to Strictly Monotone Chains -/

/-- For any interval `[a, b]` and `L` with `b - a ≤ 2 ^ L`, `V²([a, b])` is bounded by `2` times
the sum over `l ≤ L` of `ℓ²`-norms along explicit strictly monotone chains inside `[a, b]`. -/
theorem exists_rVariationSeminorm_two_Icc_strictMono_levels {a b L : ℕ} (hab : a ≤ b)
    (hL : b - a ≤ 2 ^ L) :
    ∃ (M : Fin (L + 1) → ℕ) (ks : ∀ l : Fin (L + 1), Fin (M l + 1) → ℕ),
      (∀ l, StrictMono (ks l)) ∧
      (∀ l i, a ≤ ks l i ∧ ks l i ≤ b) ∧
      ∀ f : ℕ → ℂ,
        rVariationSeminorm (Set.Icc a b) 2 f ≤
          2 * ∑ l : Fin (L + 1),
            (∑ m : Fin (M l),
              ENNReal.ofReal ‖f (ks l m.succ) - f (ks l m.castSucc)‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  let step (l : Fin (L + 1)) : ℕ := 2 ^ (L - l.1)
  have hstep_pos : ∀ l : Fin (L + 1), 0 < step l := fun _ ↦ pow_pos (by decide) _
  let M : Fin (L + 1) → ℕ := fun l ↦
    if a = b then 0 else ((b - a - 1) / step l) + 1
  let ks : ∀ l : Fin (L + 1), Fin (M l + 1) → ℕ := fun l i ↦
    min (a + i.1 * step l) b
  refine ⟨M, ks, ?_, ?_, ?_⟩
  · intro l i j hij
    dsimp only [ks]
    by_cases heq : a = b
    · have hM0 : M l = 0 := by simp [M, heq]
      have hi0 : i.1 < 1 := by omega
      have hj0 : j.1 < 1 := by omega
      omega
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hM_eq : M l = ((b - a - 1) / step l) + 1 := by simp [M, heq]
      have hi_lt : i.1 < M l := Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.2)
      have hi_le : i.1 ≤ (b - a - 1) / step l := by omega
      have hmul_le : i.1 * step l ≤ b - a - 1 := by
        calc i.1 * step l ≤ ((b - a - 1) / step l) * step l := Nat.mul_le_mul_right _ hi_le
          _ ≤ b - a - 1 := Nat.div_mul_le_self _ _
      have hi_b : a + i.1 * step l < b := by omega
      have hmul_lt : i.1 * step l < j.1 * step l := Nat.mul_lt_mul_of_pos_right hij (hstep_pos l)
      omega
  · intro l i
    dsimp only [ks]
    constructor <;> omega
  · intro f
    let f' : ℕ → ℂ := fun n ↦ f (min n b)
    have hf'_eq : rVariationSeminorm (Set.Icc a b) 2 f ≤
        rVariationSeminorm (Set.Icc a (a + 2 ^ L)) 2 f' := by
      rw [rVariationSeminorm_def, rVariationSeminorm_def]
      refine iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun s ↦ iSup_le fun hs ↦
        iSup_le fun hmem ↦ ?_
      have hmem' : ∀ i, s i ∈ Set.Icc a (a + 2 ^ L) := fun i ↦
        ⟨(hmem i).1, (hmem i).2.trans (by omega)⟩
      refine le_iSup_of_le K <| le_iSup_of_le hK <| le_iSup_of_le s <|
        le_iSup_of_le hs <| le_iSup_of_le hmem' (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : f' (s j.succ) = f (s j.succ) := by simp [f', min_eq_left (hmem j.succ).2]
      have h2 : f' (s j.castSucc) = f (s j.castSucc) := by
        simp [f', min_eq_left (hmem j.castSucc).2]
      rw [h1, h2]
    refine hf'_eq.trans ((rVariationSeminorm_two_Icc_dyadic_le a L f').trans ?_)
    gcongr
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_le_sum fun lf _ ↦ ?_
    gcongr
    have hM_le : M lf ≤ 2 ^ lf.1 := by
      dsimp only [M, step]
      split_ifs with heq
      · exact Nat.zero_le _
      · have hprod : 2 ^ lf.1 * 2 ^ (L - lf.1) = 2 ^ L := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ lf.2)]
        have hlt_div : (b - a - 1) / 2 ^ (L - lf.1) < 2 ^ lf.1 := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)]
          omega
        omega
    have hzero : ∀ m ∈ Finset.range (2 ^ lf.1), M lf ≤ m →
        ENNReal.ofReal ‖f' (a + (m + 1) * 2 ^ (L - lf.1)) -
          f' (a + m * 2 ^ (L - lf.1))‖ ^ (2 : ℝ) = 0 := by
      intro m _ hm
      have hge : b ≤ a + m * 2 ^ (L - lf.1) := by
        dsimp only [M, step] at hm
        split_ifs at hm with heq
        · omega
        · have hgt : (b - a - 1) / 2 ^ (L - lf.1) < m := by omega
          have hmul := (Nat.div_lt_iff_lt_mul (pow_pos (by decide) _)).mp hgt
          omega
      have hge1 : b ≤ a + (m + 1) * 2 ^ (L - lf.1) :=
        hge.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ m)) a)
      simp [f', min_eq_right hge, min_eq_right hge1]
    have hcut : ∑ m ∈ Finset.range (2 ^ lf.1),
          ENNReal.ofReal ‖f' (a + (m + 1) * 2 ^ (L - lf.1)) -
            f' (a + m * 2 ^ (L - lf.1))‖ ^ (2 : ℝ) =
        ∑ m ∈ Finset.range (M lf),
          ENNReal.ofReal ‖f' (a + (m + 1) * 2 ^ (L - lf.1)) -
            f' (a + m * 2 ^ (L - lf.1))‖ ^ (2 : ℝ) := by
      rw [← Finset.sum_subset (Finset.range_mono hM_le)]
      intro m hm hnot
      exact hzero m hm (Nat.le_of_not_lt (Finset.mem_range.not.mp hnot))
    rw [hcut, ← Fin.sum_univ_eq_sum_range]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ ↦ rfl)

/-! ### 3. Finite-Prefix / Tail Cutoff Splitting for Oscillation & Jumps -/

/-- Shifting the index threshold of `jumpCountingFunction` from `k₀` to `K₁` on a sequence
clamped at `K₁`, for any nonnegative threshold `lam ≥ 0`. -/
theorem jumpCountingFunction_max_le {k₀ K₁ : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (f : ℕ → ℂ) :
    jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ f (max k K₁)) ≤
      jumpCountingFunction {k : ℕ | K₁ ≤ k} lam f := by
  rw [jumpCountingFunction_def, jumpCountingFunction_def]
  refine iSup_le fun J ↦ iSup_le fun hJ ↦ iSup_le fun s ↦ iSup_le fun t ↦ iSup_le fun hc ↦ ?_
  let s' : Fin J → ℕ := fun j ↦ max (s j) K₁
  let t' : Fin J → ℕ := fun j ↦ max (t j) K₁
  have hc' : IsJumpChain {k : ℕ | K₁ ≤ k} lam f J s' t' := by
    refine ⟨fun j ↦ ⟨show K₁ ≤ s' j from le_max_right _ _,
        show K₁ ≤ t' j from le_max_right _ _⟩,
      fun j ↦ ?_, fun i j hij ↦ max_le_max_right K₁ (hc.2.2.1 i j hij), fun j ↦ hc.2.2.2 j⟩
    have hle : s' j ≤ t' j := max_le_max_right K₁ (hc.2.1 j).le
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hgt := hc.2.2.2 j
    change lam < ‖f (t' j) - f (s' j)‖ at hgt
    rw [heq, sub_self, norm_zero] at hgt
    linarith
  exact le_iSup_of_le J <| le_iSup_of_le hJ <| le_iSup_of_le s' <|
    le_iSup_of_le t' <| le_iSup_of_le hc' le_rfl

/-- Shifting the index threshold of `oscillationOperator` from `k₀` to `K₁` on a sequence clamped
at `K₁`: produces a strictly monotone sequence `seq'` of length `J' ≥ 1` inside `{k | K₁ ≤ k}`
whose oscillation dominates that of `fun k ↦ f (max k K₁)`. -/
theorem exists_oscillationOperator_max_le {k₀ K₁ : ℕ} (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (hseq : StrictMono seq) :
    ∃ (J' : ℕ) (seq' : Fin (J' + 1) → ℕ),
      1 ≤ J' ∧ StrictMono seq' ∧ (∀ j, K₁ ≤ seq' j) ∧
      ∀ f : ℕ → ℂ,
        oscillationOperator {k : ℕ | k₀ ≤ k} J seq (fun k ↦ f (max k K₁)) ≤
          oscillationOperator {k : ℕ | K₁ ≤ k} J' seq' f := by
  classical
  set S : Finset (Fin (J + 1)) := Finset.univ.filter fun i ↦ K₁ < seq i
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ : ∃ i ∈ S, ∀ x ∈ S, i ≤ x :=
      ⟨S.min' hS, Finset.min'_mem S hS, fun x hx ↦ S.min'_le x hx⟩
    have hi₀_gt : K₁ < seq i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hlt_i₀ : ∀ i : Fin (J + 1), i < i₀ → seq i ≤ K₁ := fun i hi ↦ by
      by_contra hgt
      push Not at hgt
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      exact not_le_of_gt hi (hi₀_min i hiS)
    by_cases hJ0 : J = 0
    · refine ⟨1, ![K₁, K₁ + 1], le_rfl, ?_, ?_, fun f ↦ ?_⟩
      · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
      · intro j; fin_cases j <;> simp
      · subst hJ0; rw [oscillationOperator_def]; simp
    · by_cases hi₀0 : i₀.1 = 0
      · refine ⟨J, seq, by omega, hseq, fun j ↦ ?_, fun f ↦ ?_⟩
        · have h0 : seq 0 = seq i₀ := congrArg seq (Fin.ext hi₀0.symm)
          have hle : seq 0 ≤ seq j := hseq.monotone (Fin.zero_le j)
          omega
        · rw [oscillationOperator_def, oscillationOperator_def]
          refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ iSup_le fun N ↦
            iSup_le fun hN ↦ ?_) (by norm_num)
          have h0 : seq 0 = seq i₀ := congrArg seq (Fin.ext hi₀0.symm)
          have hge1 : K₁ ≤ seq j.castSucc := by
            have := hseq.monotone (Fin.zero_le j.castSucc); omega
          have hge2 : K₁ ≤ N := hge1.trans hN.1
          rw [max_eq_left hge2, max_eq_left hge1]
          exact le_iSup_of_le N <| le_iSup_of_le ⟨hN.1, hN.2.1, hge2⟩ le_rfl
      · let J' : ℕ := J + 1 - i₀.1
        have hJ' : 1 ≤ J' := by omega
        let seq' : Fin (J' + 1) → ℕ := fun m ↦
          if hm : m.1 = 0 then K₁ else seq ⟨i₀.1 + m.1 - 1, by omega⟩
        have hseq' : StrictMono seq' := fun a b hab ↦ by
          dsimp only [seq']
          have hab_val : a.1 < b.1 := hab
          split_ifs with ha hb hb
          · omega
          · have hge : i₀ ≤ ⟨i₀.1 + b.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
            exact lt_of_lt_of_le hi₀_gt (hseq.monotone hge)
          · omega
          · exact hseq (Fin.mk_lt_mk.mpr (by omega))
        have hge' : ∀ m : Fin (J' + 1), K₁ ≤ seq' m := fun m ↦ by
          dsimp only [seq']
          split_ifs with hm
          · exact le_rfl
          · have hge : i₀ ≤ ⟨i₀.1 + m.1 - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
            exact (lt_of_lt_of_le hi₀_gt (hseq.monotone hge)).le
        refine ⟨J', seq', hJ', hseq', hge', fun f ↦ ?_⟩
        rw [oscillationOperator_def, oscillationOperator_def]
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        let A : Finset (Fin J) := Finset.univ.filter fun j ↦ i₀.1 ≤ j.1 + 1
        have hzero : ∀ j : Fin J, j ∉ A →
            (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ {k : ℕ | k₀ ≤ k}),
              ENNReal.ofReal ‖f (max N K₁) - f (max (seq j.castSucc) K₁)‖ ^ (2 : ℝ)) = 0 := by
          intro j hj
          have hjlt : j.1 + 1 < i₀.1 := by
            have := Finset.mem_filter.not.mp hj; simp only [Finset.mem_univ, true_and] at this
            omega
          have hsucc_le : seq j.succ ≤ K₁ := hlt_i₀ j.succ (Fin.mk_lt_mk.mpr hjlt)
          have hcast_le : seq j.castSucc ≤ K₁ := (hseq Fin.castSucc_lt_succ).le.trans hsucc_le
          refine le_antisymm (iSup_le fun N ↦ iSup_le fun hN ↦ ?_) bot_le
          have hN_le : N ≤ K₁ := hN.2.1.le.trans hsucc_le
          rw [max_eq_right hN_le, max_eq_right hcast_le, sub_self, norm_zero,
            ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
        have hcut : ∑ j : Fin J,
              (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ {k : ℕ | k₀ ≤ k}),
                ENNReal.ofReal ‖f (max N K₁) - f (max (seq j.castSucc) K₁)‖ ^ (2 : ℝ)) =
            ∑ j ∈ A,
              (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ {k : ℕ | k₀ ≤ k}),
                ENNReal.ofReal ‖f (max N K₁) - f (max (seq j.castSucc) K₁)‖ ^ (2 : ℝ)) :=
          (Finset.sum_subset (Finset.subset_univ A) fun j _ hj ↦ hzero j hj).symm
        rw [hcut]
        let φ : Fin J → Fin J' := fun j ↦
          if h : j ∈ A then ⟨j.1 + 1 - i₀.1, by
            have := (Finset.mem_filter.mp h).2; omega⟩
          else ⟨0, by omega⟩
        have hinj : Set.InjOn φ (A : Set (Fin J)) := fun j₁ hj₁ j₂ hj₂ hEq ↦ by
          have hj₁' : j₁ ∈ A := hj₁
          have hj₂' : j₂ ∈ A := hj₂
          have h1 := (Finset.mem_filter.mp hj₁').2
          have h2 := (Finset.mem_filter.mp hj₂').2
          have hEq' : (φ j₁).1 = (φ j₂).1 := congrArg Fin.val hEq
          simp only [φ, hj₁', hj₂', ↓reduceDIte] at hEq'
          exact Fin.ext (by omega)
        have hterm : ∀ j ∈ A,
            (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ {k : ℕ | k₀ ≤ k}),
              ENNReal.ofReal ‖f (max N K₁) - f (max (seq j.castSucc) K₁)‖ ^ (2 : ℝ)) ≤
            (⨆ (N : ℕ) (_ : seq' (φ j).castSucc ≤ N ∧ N < seq' (φ j).succ ∧ N ∈ {k : ℕ | K₁ ≤ k}),
              ENNReal.ofReal ‖f N - f (seq' (φ j).castSucc)‖ ^ (2 : ℝ)) := by
          intro j hj
          have hjA : i₀.1 ≤ j.1 + 1 := (Finset.mem_filter.mp hj).2
          have hsucc_eq : seq' (φ j).succ = seq j.succ := by
            have hne : j.1 + 1 - i₀.1 + 1 ≠ 0 := by omega
            simp only [φ, hj, ↓reduceDIte, seq', Fin.succ_mk, hne]
            exact congrArg seq (Fin.ext (by dsimp; omega))
          rcases eq_or_lt_of_le hjA with hEq | hGt
          · have hcast_eq : seq' (φ j).castSucc = K₁ := by
              have hz : j.1 + 1 - i₀.1 = 0 := by omega
              simp only [φ, hj, ↓reduceDIte, seq', Fin.castSucc_mk, hz]
            have hcast_le : seq j.castSucc ≤ K₁ := hlt_i₀ j.castSucc (Fin.mk_lt_mk.mpr (by omega))
            refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
            by_cases hNK : N ≤ K₁
            · rw [max_eq_right hNK, max_eq_right hcast_le, sub_self, norm_zero,
                ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
              exact bot_le
            · push Not at hNK
              rw [max_eq_left hNK.le, max_eq_right hcast_le]
              have hN1 : seq' (φ j).castSucc ≤ N := by omega
              have hN2 : N < seq' (φ j).succ := by omega
              rw [show f N - f K₁ = f N - f (seq' (φ j).castSucc) by rw [hcast_eq]]
              exact le_iSup_of_le N <| le_iSup_of_le ⟨hN1, hN2, hNK.le⟩ le_rfl
          · have hcast_eq : seq' (φ j).castSucc = seq j.castSucc := by
              have hne : j.1 + 1 - i₀.1 ≠ 0 := by omega
              simp only [φ, hj, ↓reduceDIte, seq', Fin.castSucc_mk, hne]
              exact congrArg seq (Fin.ext (by dsimp; omega))
            have hcast_ge : K₁ ≤ seq j.castSucc :=
              (lt_of_lt_of_le hi₀_gt (hseq.monotone (Fin.mk_le_mk.mpr (by omega)))).le
            refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
            have hNK : K₁ ≤ N := hcast_ge.trans hN.1
            rw [max_eq_left hNK, max_eq_left hcast_ge, ← hcast_eq]
            have hN1 : seq' (φ j).castSucc ≤ N := by omega
            have hN2 : N < seq' (φ j).succ := by omega
            exact le_iSup_of_le N <| le_iSup_of_le ⟨hN1, hN2, hNK⟩ le_rfl
        let G : Fin J' → ℝ≥0∞ := fun m ↦
          ⨆ (N : ℕ) (_ : seq' m.castSucc ≤ N ∧ N < seq' m.succ ∧ N ∈ {k : ℕ | K₁ ≤ k}),
            ENNReal.ofReal ‖f N - f (seq' m.castSucc)‖ ^ (2 : ℝ)
        calc ∑ j ∈ A,
              (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ {k : ℕ | k₀ ≤ k}),
                ENNReal.ofReal ‖f (max N K₁) - f (max (seq j.castSucc) K₁)‖ ^ (2 : ℝ))
            ≤ ∑ j ∈ A, G (φ j) := Finset.sum_le_sum hterm
          _ = ∑ m ∈ A.image φ, G m := (Finset.sum_image hinj).symm
          _ ≤ ∑ m : Fin J', G m := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le
  · refine ⟨1, ![K₁, K₁ + 1], le_rfl, ?_, ?_, fun f ↦ ?_⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
    · intro j; fin_cases j <;> simp
    · have hall : ∀ i : Fin (J + 1), seq i ≤ K₁ := fun i ↦ by
        by_contra hgt
        push Not at hgt
        exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩⟩
      rw [oscillationOperator_def]
      have hz : ∑ j : Fin J,
          (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ {k : ℕ | k₀ ≤ k}),
            ENNReal.ofReal ‖f (max N K₁) - f (max (seq j.castSucc) K₁)‖ ^ (2 : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ le_antisymm (iSup_le fun N ↦ iSup_le fun hN ↦ ?_) bot_le
        have hN_le : N ≤ K₁ := hN.2.1.le.trans (hall j.succ)
        have hcast_le : seq j.castSucc ≤ K₁ := hall j.castSucc
        rw [max_eq_right hN_le, max_eq_right hcast_le, sub_self, norm_zero,
          ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      rw [hz, ENNReal.zero_rpow_of_pos (by norm_num)]
      exact bot_le

/-- Pointwise `2`-variation bound for the finite prefix `if k < K₁ then f k - f K₁ else 0`. -/
theorem rVariationSeminorm_two_prefix_le (k₀ K₁ : ℕ) (f : ℕ → ℂ) :
    rVariationSeminorm {k : ℕ | k₀ ≤ k} 2 (fun k ↦ if k < K₁ then f k - f K₁ else 0) ≤
      2 * ∑ k ∈ Finset.Ico k₀ K₁, (ENNReal.ofReal ‖f k‖ + ENNReal.ofReal ‖f K₁‖) := by
  let fLow : ℕ → ℂ := fun k ↦ if k < K₁ then f k - f K₁ else 0
  calc rVariationSeminorm {k : ℕ | k₀ ≤ k} 2 fLow
      ≤ rVariationSeminorm {k : ℕ | k₀ ≤ k} 1 fLow :=
        rVariationSeminorm_mono_exp _ zero_lt_one one_le_two fLow
    _ ≤ 2 * (∑' k : ℕ, @ite ℝ≥0∞ (k ∈ {k : ℕ | k₀ ≤ k}) (Classical.propDecidable _)
          (ENNReal.ofReal ‖fLow k‖ ^ (1 : ℝ)) 0) ^ (1 / 1 : ℝ) :=
        rVariationSeminorm_le_two_mul_lr _ le_rfl fLow
    _ = 2 * ∑' k : ℕ, if k₀ ≤ k then ENNReal.ofReal ‖fLow k‖ else 0 := by
        simp only [div_one, ENNReal.rpow_one]
        congr 2
    _ = 2 * ∑ k ∈ Finset.Ico k₀ K₁, ENNReal.ofReal ‖f k - f K₁‖ := by
        congr 1
        rw [tsum_eq_sum (s := Finset.Ico k₀ K₁)]
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
          simp [fLow, hlo, hhi]
        · intro k hk
          rw [Finset.mem_Ico, not_and_or] at hk
          rcases hk with hlt | hge
          · simp [hlt]
          · simp [fLow, hge]
    _ ≤ 2 * ∑ k ∈ Finset.Ico k₀ K₁, (ENNReal.ofReal ‖f k‖ + ENNReal.ofReal ‖f K₁‖) := by
        gcongr with k _
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)

/-- Reduction of `eLpNorm` oscillation on `{k | k₀ ≤ k}` to `{k | K₁ ≤ k}` (`k₀ ≤ K₁`) given a
uniform `eLpNorm` bound on the finite prefix `k ∈ [k₀, K₁]`. -/
theorem eLpNorm_oscillation_cutoff_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {k₀ K₁ : ℕ} (hk₀ : k₀ ≤ K₁) (A : ℕ → α → ℂ) {E C₀ C_hi : ℝ≥0∞}
    (hlow : ∀ k ∈ Set.Icc k₀ K₁, eLpNorm (A k) p Measure.count ≤ C₀ * E)
    (hhi : ∀ (J' : ℕ), 1 ≤ J' → ∀ (seq' : Fin (J' + 1) → ℕ),
      StrictMono seq' → (∀ j, K₁ ≤ seq' j) →
      eLpNorm (oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' A) p Measure.count ≤ C_hi * E)
    (J : ℕ) (seq : Fin (J + 1) → ℕ) (hseq : StrictMono seq) (hge : ∀ j, k₀ ≤ seq j) :
    eLpNorm (oscillationFunctional {k : ℕ | k₀ ≤ k} J seq A) p Measure.count ≤
      (4 * (K₁ : ℝ≥0∞) * C₀ + C_hi) * E := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  obtain ⟨J', seq', hJ', hseq', hge', hmax⟩ :=
    exists_oscillationOperator_max_le (k₀ := k₀) (K₁ := K₁) J seq hseq
  let A_low : ℕ → α → ℂ := fun k x ↦ if k < K₁ then A k x - A K₁ x else 0
  let A_hi : ℕ → α → ℂ := fun k x ↦ A (max k K₁) x
  have hptw : ∀ x : α, oscillationFunctional {k : ℕ | k₀ ≤ k} J seq A x ≤
      2 * (∑ k ∈ Finset.Ico k₀ K₁, (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) +
      oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' A x := fun x ↦ by
    have hsplit : (fun k ↦ A k x) = (fun k ↦ A_low k x) + (fun k ↦ A_hi k x) := by
      ext k; simp only [Pi.add_apply, A_low, A_hi]
      split_ifs with h
      · rw [max_eq_right h.le]; ring
      · rw [max_eq_left (Nat.le_of_not_lt h), zero_add]
    rw [oscillationFunctional_apply, hsplit]
    calc oscillationOperator {k : ℕ | k₀ ≤ k} J seq ((fun k ↦ A_low k x) + (fun k ↦ A_hi k x))
        ≤ oscillationOperator {k : ℕ | k₀ ≤ k} J seq (fun k ↦ A_low k x) +
          oscillationOperator {k : ℕ | k₀ ≤ k} J seq (fun k ↦ A_hi k x) :=
          oscillationOperator_add_le _ J seq _ _
      _ ≤ rVariationSeminorm {k : ℕ | k₀ ≤ k} 2 (fun k ↦ A_low k x) +
          oscillationOperator {k : ℕ | K₁ ≤ k} J' seq' (fun k ↦ A k x) :=
          add_le_add (oscillationOperator_le_rVariationSeminorm_two _ J hseq hge _)
            (hmax (fun k ↦ A k x))
      _ ≤ 2 * (∑ k ∈ Finset.Ico k₀ K₁, (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) +
          oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' A x := by
          rw [oscillationFunctional_apply]
          exact add_le_add (rVariationSeminorm_two_prefix_le k₀ K₁ (fun k ↦ A k x)) le_rfl
  have hlow_sum : eLpNorm (fun x : α ↦ 2 * ∑ k ∈ Finset.Ico k₀ K₁,
        (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) p Measure.count ≤
      4 * (K₁ : ℝ≥0∞) * C₀ * E := by
    rw [eLpNorm_const_mul_ennreal_count hp0 hpt]
    calc 2 * eLpNorm (fun x : α ↦ ∑ k ∈ Finset.Ico k₀ K₁,
            (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) p Measure.count
        ≤ 2 * (2 * (K₁ : ℝ≥0∞) * C₀ * E) := by
          have := eLpNorm_prefix_sum_le hp hpt hk₀ A hlow; gcongr
      _ = 4 * (K₁ : ℝ≥0∞) * C₀ * E := by ring
  calc eLpNorm (oscillationFunctional {k : ℕ | k₀ ≤ k} J seq A) p Measure.count
      ≤ eLpNorm (fun x : α ↦
          2 * (∑ k ∈ Finset.Ico k₀ K₁, (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) +
          oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' A x) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using hptw x
    _ ≤ eLpNorm (fun x : α ↦ 2 * ∑ k ∈ Finset.Ico k₀ K₁,
            (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) p Measure.count +
        eLpNorm (oscillationFunctional {k : ℕ | K₁ ≤ k} J' seq' A) p Measure.count :=
        eLpNorm_add_ennreal_count hp _ _
    _ ≤ 4 * (K₁ : ℝ≥0∞) * C₀ * E + C_hi * E :=
        add_le_add hlow_sum (hhi J' hJ' seq' hseq' hge')
    _ = (4 * (K₁ : ℝ≥0∞) * C₀ + C_hi) * E := by ring

/-- Reduction of `eLpNorm` jump-counting functional on `{k | k₀ ≤ k}` to `{k | K₁ ≤ k}`
(`k₀ ≤ K₁`) given a uniform `eLpNorm` bound on the finite prefix `k ∈ [k₀, K₁]`. -/
theorem eLpNorm_jump_sqrt_cutoff_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {k₀ K₁ : ℕ} (hk₀ : k₀ ≤ K₁) (A : ℕ → α → ℂ) {E C₀ C_hi : ℝ≥0∞}
    (hlow : ∀ k ∈ Set.Icc k₀ K₁, eLpNorm (A k) p Measure.count ≤ C₀ * E)
    (hhi : ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun x : α ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional {k : ℕ | K₁ ≤ k} lam A x).toENNReal ^ (1 / 2 : ℝ))
        p Measure.count ≤ C_hi * E)
    {lam : ℝ} (hlam : 0 < lam) :
    eLpNorm (fun x : α ↦ ENNReal.ofReal lam *
      (jumpCountingFunctional {k : ℕ | k₀ ≤ k} lam A x).toENNReal ^ (1 / 2 : ℝ))
      p Measure.count ≤ (8 * (K₁ : ℝ≥0∞) * C₀ + 2 * C_hi) * E := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hlam2 : 0 < lam / 2 := half_pos hlam
  let A_low : ℕ → α → ℂ := fun k x ↦ if k < K₁ then A k x - A K₁ x else 0
  let A_hi : ℕ → α → ℂ := fun k x ↦ A (max k K₁) x
  have htoENN : ∀ a b : ℕ∞, a ≤ b → a.toENNReal ≤ b.toENNReal := fun a b h ↦ by
    cases b with
    | top => simp
    | coe m =>
      cases a with
      | top => exact absurd h (by simp)
      | coe n =>
        rw [ENat.toENNReal_coe, ENat.toENNReal_coe]
        exact Nat.cast_le.mpr (Nat.cast_le.mp h)
  have hptw : ∀ x : α, ENNReal.ofReal lam *
      (jumpCountingFunctional {k : ℕ | k₀ ≤ k} lam A x).toENNReal ^ (1 / 2 : ℝ) ≤
      4 * (∑ k ∈ Finset.Ico k₀ K₁, (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) +
      2 * (ENNReal.ofReal (lam / 2) *
        (jumpCountingFunctional {k : ℕ | K₁ ≤ k} (lam / 2) A x).toENNReal ^ (1 / 2 : ℝ)) := by
    intro x
    have hsplit : (fun k ↦ A k x) = (fun k ↦ A_low k x) + (fun k ↦ A_hi k x) := by
      ext k; simp only [Pi.add_apply, A_low, A_hi]
      split_ifs with h
      · rw [max_eq_right h.le]; ring
      · rw [max_eq_left (Nat.le_of_not_lt h), zero_add]
    have hadd : jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ A k x) ≤
        jumpCountingFunction {k : ℕ | k₀ ≤ k} (lam / 2) (fun k ↦ A_low k x) +
        jumpCountingFunction {k : ℕ | k₀ ≤ k} (lam / 2) (fun k ↦ A_hi k x) := by
      have h := jumpCountingFunction_add_le {k : ℕ | k₀ ≤ k} hlam2
        (fun k ↦ A_low k x) (fun k ↦ A_hi k x)
      rwa [show 2 * (lam / 2) = lam by ring, ← hsplit] at h
    have h2 : ENNReal.ofReal lam = 2 * ENNReal.ofReal (lam / 2) := by
      conv_lhs => rw [show lam = 2 * (lam / 2) by ring]
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [jumpCountingFunctional_apply, jumpCountingFunctional_apply, h2]
    have h1 := htoENN _ _ hadd
    rw [ENat.toENNReal_add] at h1
    let Nlow := (jumpCountingFunction {k : ℕ | k₀ ≤ k} (lam / 2) (fun k ↦ A_low k x)).toENNReal
    let Nhi := (jumpCountingFunction {k : ℕ | k₀ ≤ k} (lam / 2) (fun k ↦ A_hi k x)).toENNReal
    let Ntail := (jumpCountingFunction {k : ℕ | K₁ ≤ k} (lam / 2) (fun k ↦ A k x)).toENNReal
    calc 2 * ENNReal.ofReal (lam / 2) *
          (jumpCountingFunction {k : ℕ | k₀ ≤ k} lam (fun k ↦ A k x)).toENNReal ^ (1 / 2 : ℝ)
        ≤ 2 * ENNReal.ofReal (lam / 2) * (Nlow ^ (1 / 2 : ℝ) + Nhi ^ (1 / 2 : ℝ)) := by
          gcongr
          exact (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (ennreal_sqrt_add_le _ _)
      _ = 2 * (ENNReal.ofReal (lam / 2) * Nlow ^ (1 / 2 : ℝ)) +
          2 * (ENNReal.ofReal (lam / 2) * Nhi ^ (1 / 2 : ℝ)) := by ring
      _ ≤ 2 * rVariationSeminorm {k : ℕ | k₀ ≤ k} 2 (fun k ↦ A_low k x) +
          2 * (ENNReal.ofReal (lam / 2) * Ntail ^ (1 / 2 : ℝ)) := by
          gcongr
          · exact jump_sqrt_le_rVariationSeminorm_two _ hlam2 _
          · exact htoENN _ _ (jumpCountingFunction_max_le hlam2.le (fun k ↦ A k x))
      _ ≤ 2 * (2 * ∑ k ∈ Finset.Ico k₀ K₁, (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) +
          2 * (ENNReal.ofReal (lam / 2) * Ntail ^ (1 / 2 : ℝ)) := by
          gcongr
          exact rVariationSeminorm_two_prefix_le k₀ K₁ (fun k ↦ A k x)
      _ = _ := by dsimp only [Ntail]; rw [← mul_assoc]; norm_num
  have hlow_sum : eLpNorm (fun x : α ↦ 4 * ∑ k ∈ Finset.Ico k₀ K₁,
        (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) p Measure.count ≤
      8 * (K₁ : ℝ≥0∞) * C₀ * E := by
    rw [eLpNorm_const_mul_ennreal_count hp0 hpt]
    calc 4 * eLpNorm (fun x : α ↦ ∑ k ∈ Finset.Ico k₀ K₁,
            (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) p Measure.count
        ≤ 4 * (2 * (K₁ : ℝ≥0∞) * C₀ * E) := by
          have := eLpNorm_prefix_sum_le hp hpt hk₀ A hlow; gcongr
      _ = 8 * (K₁ : ℝ≥0∞) * C₀ * E := by ring
  calc eLpNorm (fun x : α ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional {k : ℕ | k₀ ≤ k} lam A x).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count
      ≤ eLpNorm (fun x : α ↦
          4 * (∑ k ∈ Finset.Ico k₀ K₁, (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) +
          2 * (ENNReal.ofReal (lam / 2) *
            (jumpCountingFunctional {k : ℕ | K₁ ≤ k} (lam / 2) A x).toENNReal ^ (1 / 2 : ℝ)))
          p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self] using hptw x
    _ ≤ eLpNorm (fun x : α ↦ 4 * ∑ k ∈ Finset.Ico k₀ K₁,
            (ENNReal.ofReal ‖A k x‖ + ENNReal.ofReal ‖A K₁ x‖)) p Measure.count +
        2 * eLpNorm (fun x : α ↦ ENNReal.ofReal (lam / 2) *
            (jumpCountingFunctional {k : ℕ | K₁ ≤ k} (lam / 2) A x).toENNReal ^ (1 / 2 : ℝ))
            p Measure.count := by
        rw [← eLpNorm_const_mul_ennreal_count hp0 hpt]
        exact eLpNorm_add_ennreal_count hp _ _
    _ ≤ 8 * (K₁ : ℝ≥0∞) * C₀ * E + 2 * (C_hi * E) := by
        have := hhi (lam / 2) hlam2; gcongr
    _ = (8 * (K₁ : ℝ≥0∞) * C₀ + 2 * C_hi) * E := by ring

/-! ### 4. Countable-Sum Inequalities for Oscillation and Jumps -/

private lemma ofReal_norm_le_tsum_of_hasSum {z : ℕ → ℂ} {L : ℂ} (h : HasSum z L) :
    ENNReal.ofReal ‖L‖ ≤ ∑' s : ℕ, ENNReal.ofReal ‖z s‖ := by
  have htend : Filter.Tendsto (fun N : ℕ ↦ ENNReal.ofReal ‖∑ s ∈ Finset.range N, z s‖)
      Filter.atTop (nhds (ENNReal.ofReal ‖L‖)) :=
    (ENNReal.continuous_ofReal.comp continuous_norm).continuousAt.tendsto.comp h.tendsto_sum_nat
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun N ↦ ?_)
  calc ENNReal.ofReal ‖∑ s ∈ Finset.range N, z s‖
      ≤ ENNReal.ofReal (∑ s ∈ Finset.range N, ‖z s‖) :=
        ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
    _ = ∑ s ∈ Finset.range N, ENNReal.ofReal ‖z s‖ :=
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _
    _ ≤ ∑' s : ℕ, ENNReal.ofReal ‖z s‖ := sum_le_tsum _

private lemma l2_tsum_le_tsum_l2 {J : ℕ} (v : ℕ → Fin J → ℝ≥0∞) :
    (∑ j : Fin J, (∑' s : ℕ, v s j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ∑' s : ℕ, (∑ j : Fin J, v s j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hfin : ∀ M : ℕ,
      (∑ j : Fin J, (∑ s ∈ Finset.range M, v s j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ∑ s ∈ Finset.range M, (∑ j : Fin J, v s j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      simp_rw [Finset.sum_range_succ]
      exact (ENNReal.Lp_add_le Finset.univ (fun j ↦ ∑ s ∈ Finset.range M, v s j) (v M)
        one_le_two).trans (add_le_add ih le_rfl)
  have hterm : ∀ j : Fin J, (∑' s : ℕ, v s j) ^ (2 : ℝ) =
      ⨆ M : ℕ, (∑ s ∈ Finset.range M, v s j) ^ (2 : ℝ) := fun j ↦ by
    rw [ENNReal.tsum_eq_iSup_nat, iSup_rpow_eq_aux _ (by norm_num : (0 : ℝ) < 2)]
  simp_rw [hterm]
  have hmono : ∀ j : Fin J, Monotone fun M : ℕ ↦ (∑ s ∈ Finset.range M, v s j) ^ (2 : ℝ) :=
    fun j a b hab ↦ ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hab)) (by norm_num)
  have hsum_iSup : ∀ (S : Finset (Fin J)),
      ∑ j ∈ S, ⨆ M : ℕ, (∑ s ∈ Finset.range M, v s j) ^ (2 : ℝ) =
        ⨆ M : ℕ, ∑ j ∈ S, (∑ s ∈ Finset.range M, v s j) ^ (2 : ℝ) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha, ih]
      refine le_antisymm ?_ (iSup_le fun M ↦ add_le_add
        (le_iSup (fun M ↦ (∑ k ∈ Finset.range M, v k a) ^ (2 : ℝ)) M)
        (le_iSup (fun M ↦ ∑ j ∈ s, (∑ k ∈ Finset.range M, v k j) ^ (2 : ℝ)) M))
      rw [ENNReal.iSup_add]
      simp_rw [ENNReal.add_iSup]
      refine iSup_le fun M₁ ↦ iSup_le fun M₂ ↦ ?_
      refine le_iSup_of_le (max M₁ M₂) (add_le_add (hmono a (le_max_left M₁ M₂)) ?_)
      exact Finset.sum_le_sum fun j _ ↦ hmono j (le_max_right M₁ M₂)
  rw [hsum_iSup Finset.univ, iSup_rpow_eq_aux _ (by norm_num : (0 : ℝ) < 1 / 2)]
  refine iSup_le fun M ↦ (hfin M).trans (sum_le_tsum _)

/-- Countable-sum triangle inequality for `oscillationOperator`. -/
theorem oscillationOperator_tsum_le {Idx : Set ℕ} (J : ℕ) (seq : Fin (J + 1) → ℕ)
    (hseq_mem : ∀ j, seq j ∈ Idx) {a : ℕ → ℂ} {b : ℕ → ℕ → ℂ}
    (hsum : ∀ k ∈ Idx, HasSum (fun s ↦ b s k) (a k)) :
    oscillationOperator Idx J seq a ≤ ∑' s : ℕ, oscillationOperator Idx J seq (b s) := by
  let v : ℕ → Fin J → ℝ≥0∞ := fun s j ↦
    ⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
      ENNReal.ofReal ‖b s N - b s (seq j.castSucc)‖
  have hsq : ∀ (c : ℕ → ℂ) (j : Fin J),
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖c N - c (seq j.castSucc)‖ ^ (2 : ℝ)) =
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖c N - c (seq j.castSucc)‖) ^ (2 : ℝ) := fun c j ↦ by
    rw [iSup_rpow_eq_aux _ (by norm_num : (0 : ℝ) < 2)]
    refine iSup_congr fun N ↦ ?_
    by_cases hN : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx
    · simp [hN]
    · simp [hN, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hptw : ∀ j : Fin J,
      (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
        ENNReal.ofReal ‖a N - a (seq j.castSucc)‖) ≤ ∑' s : ℕ, v s j := fun j ↦ by
    refine iSup_le fun N ↦ iSup_le fun hN ↦ ?_
    have hdiff := (hsum N hN.2.2).sub (hsum (seq j.castSucc) (hseq_mem j.castSucc))
    calc ENNReal.ofReal ‖a N - a (seq j.castSucc)‖
        ≤ ∑' s : ℕ, ENNReal.ofReal ‖b s N - b s (seq j.castSucc)‖ :=
          ofReal_norm_le_tsum_of_hasSum hdiff
      _ ≤ ∑' s : ℕ, v s j := tsum_le_tsum fun s ↦
          le_iSup_of_le N <| le_iSup_of_le hN le_rfl
  rw [oscillationOperator_def]
  simp_rw [hsq a]
  calc (∑ j : Fin J, (⨆ (N : ℕ) (_ : seq j.castSucc ≤ N ∧ N < seq j.succ ∧ N ∈ Idx),
          ENNReal.ofReal ‖a N - a (seq j.castSucc)‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∑ j : Fin J, (∑' s : ℕ, v s j) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦
          ENNReal.rpow_le_rpow (hptw j) (by norm_num)) (by norm_num)
    _ ≤ ∑' s : ℕ, (∑ j : Fin J, v s j ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := l2_tsum_le_tsum_l2 v
    _ = ∑' s : ℕ, oscillationOperator Idx J seq (b s) := tsum_congr fun s ↦ by
        rw [oscillationOperator_def]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ (hsq (b s) j).symm

/-- Weighted countable-sum inequality for `jumpCountingFunction`: for positive weights summing to
`1`, `N_λ(∑' s, b s) ≤ ∑' s, N_{w s * λ}(b s)`. -/
theorem jumpCountingFunction_tsum_le {Idx : Set ℕ} {w : ℕ → ℝ} (hw_pos : ∀ s, 0 < w s)
    (hw_sum : HasSum w 1) {lam : ℝ} (_hlam : 0 < lam) {a : ℕ → ℂ} {b : ℕ → ℕ → ℂ}
    (hsum : ∀ k ∈ Idx, HasSum (fun s ↦ b s k) (a k)) :
    (jumpCountingFunction Idx lam a).toENNReal ≤
      ∑' s : ℕ, (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal := by
  classical
  have _ := hw_pos
  have hnat : ∀ n : ℕ, (n : ℕ∞) ≤ jumpCountingFunction Idx lam a →
      (n : ℝ≥0∞) ≤ ∑' s : ℕ, (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have hlt : ((n - 1 : ℕ) : ℕ∞) < jumpCountingFunction Idx lam a :=
        lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.sub_lt hn0 zero_lt_one)) hn
      rw [jumpCountingFunction_def] at hlt
      simp only [lt_iSup_iff] at hlt
      obtain ⟨J, _hJ1, sIdx, tIdx, hc, hltJ⟩ := hlt
      have hnJ : n ≤ J := by have := Nat.cast_lt.mp hltJ; omega
      have hex : ∀ j : Fin J, ∃ s : ℕ, w s * lam < ‖b s (tIdx j) - b s (sIdx j)‖ := fun j ↦ by
        by_contra hall
        push Not at hall
        have hdiff := (hsum (tIdx j) (hc.1 j).2).sub (hsum (sIdx j) (hc.1 j).1)
        have hsum_wlam : HasSum (fun s ↦ w s * lam) lam := by
          simpa only [one_mul] using hw_sum.mul_right lam
        have hsumm_norm : Summable (fun s ↦ ‖b s (tIdx j) - b s (sIdx j)‖) :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hall hsum_wlam.summable
        have hle1 : ‖a (tIdx j) - a (sIdx j)‖ ≤ ∑' s : ℕ, ‖b s (tIdx j) - b s (sIdx j)‖ := by
          rw [← hdiff.tsum_eq]
          exact norm_tsum_le_tsum_norm hsumm_norm
        have hle2 : ∑' s : ℕ, ‖b s (tIdx j) - b s (sIdx j)‖ ≤ lam := by
          calc ∑' s : ℕ, ‖b s (tIdx j) - b s (sIdx j)‖
              ≤ ∑' s : ℕ, w s * lam := hsumm_norm.tsum_le_tsum hall hsum_wlam.summable
            _ = lam := hsum_wlam.tsum_eq
        linarith [hc.2.2.2 j]
      choose σ hσ using hex
      let Sset : Finset ℕ := Finset.univ.image σ
      have hcard_sum : J = ∑ s ∈ Sset, (Finset.univ.filter fun j : Fin J ↦ σ j = s).card := by
        calc J = (Finset.univ : Finset (Fin J)).card := by simp
          _ = ∑ s ∈ Sset, (Finset.univ.filter fun j : Fin J ↦ σ j = s).card :=
              Finset.card_eq_sum_card_fiberwise fun j _ ↦
                Finset.mem_image_of_mem σ (Finset.mem_univ j)
      have hfib : ∀ s ∈ Sset,
          ((Finset.univ.filter fun j : Fin J ↦ σ j = s).card : ℝ≥0∞) ≤
            (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal := fun s _ ↦ by
        let F : Finset (Fin J) := Finset.univ.filter fun j ↦ σ j = s
        change (F.card : ℝ≥0∞) ≤ _
        rcases Nat.eq_zero_or_pos F.card with h0 | hpos
        · simp [h0]
        · let e : Fin F.card ≃o F := F.orderIsoOfFin rfl
          let s' : Fin F.card → ℕ := fun i ↦ sIdx (e i).1
          let t' : Fin F.card → ℕ := fun i ↦ tIdx (e i).1
          have hc' : IsJumpChain Idx (w s * lam) (b s) F.card s' t' := by
            refine ⟨fun i ↦ hc.1 (e i).1, fun i ↦ hc.2.1 (e i).1,
              fun i j hij ↦ hc.2.2.1 (e i).1 (e j).1 (e.strictMono hij), fun i ↦ ?_⟩
            have heq : σ (e i).1 = s := (Finset.mem_filter.mp (e i).2).2
            simpa only [heq] using hσ (e i).1
          have hle_enat : (F.card : ℕ∞) ≤ jumpCountingFunction Idx (w s * lam) (b s) := by
            rw [jumpCountingFunction_def]
            exact le_iSup_of_le F.card <| le_iSup_of_le hpos <| le_iSup_of_le s' <|
              le_iSup_of_le t' <| le_iSup_of_le hc' le_rfl
          cases hJval : jumpCountingFunction Idx (w s * lam) (b s) with
          | top => simp
          | coe m =>
            rw [hJval] at hle_enat
            rw [ENat.toENNReal_coe]
            exact Nat.cast_le.mpr (Nat.cast_le.mp hle_enat)
      calc (n : ℝ≥0∞) ≤ (J : ℝ≥0∞) := Nat.cast_le.mpr hnJ
        _ = ∑ s ∈ Sset, ((Finset.univ.filter fun j : Fin J ↦ σ j = s).card : ℝ≥0∞) := by
            conv_lhs => rw [hcard_sum]
            rw [Nat.cast_sum]
        _ ≤ ∑ s ∈ Sset, (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal :=
            Finset.sum_le_sum hfib
        _ ≤ ∑' s : ℕ, (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal :=
            sum_le_tsum _
  rcases eq_or_ne (jumpCountingFunction Idx lam a) ⊤ with htop | hne
  · rw [htop, ENat.toENNReal_top]
    set R := ∑' s : ℕ, (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal
    by_contra hlt
    have hfin : R ≠ ⊤ := fun h ↦ hlt (by simp [h])
    obtain ⟨N, hN⟩ := exists_nat_gt R.toReal
    have h1 := ENNReal.toReal_mono hfin (hnat N (htop ▸ le_top))
    rw [ENNReal.toReal_natCast] at h1
    linarith
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn, ENat.toENNReal_coe]
    exact hnat n (hn ▸ le_rfl)

/-- Weighted countable-sum inequality for `λ * N_λ^{1/2}`. -/
theorem jump_sqrt_tsum_le {Idx : Set ℕ} {w : ℕ → ℝ} (hw_pos : ∀ s, 0 < w s)
    (hw_sum : HasSum w 1) {lam : ℝ} (hlam : 0 < lam) {a : ℕ → ℂ} {b : ℕ → ℕ → ℂ}
    (hsum : ∀ k ∈ Idx, HasSum (fun s ↦ b s k) (a k)) :
    ENNReal.ofReal lam * (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ) ≤
      ∑' s : ℕ, ENNReal.ofReal (w s)⁻¹ *
        (ENNReal.ofReal (w s * lam) *
          (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal ^ (1 / 2 : ℝ)) := by
  calc ENNReal.ofReal lam * (jumpCountingFunction Idx lam a).toENNReal ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal lam *
          (∑' s : ℕ, (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal) ^ (1 / 2 : ℝ) := by
        gcongr
        exact jumpCountingFunction_tsum_le hw_pos hw_sum hlam hsum
    _ ≤ ENNReal.ofReal lam *
          ∑' s : ℕ, (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal ^ (1 / 2 : ℝ) := by
        gcongr
        exact ennreal_sqrt_tsum_le _
    _ = ∑' s : ℕ, ENNReal.ofReal lam *
          (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal ^ (1 / 2 : ℝ) :=
        ENNReal.tsum_mul_left.symm
    _ = ∑' s : ℕ, ENNReal.ofReal (w s)⁻¹ *
          (ENNReal.ofReal (w s * lam) *
            (jumpCountingFunction Idx (w s * lam) (b s)).toENNReal ^ (1 / 2 : ℝ)) := by
        refine tsum_congr fun s ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (hw_pos s).le),
          ← mul_assoc, inv_mul_cancel₀ (hw_pos s).ne', one_mul]

/-- `eLpNorm` countable-sum inequality for `oscillationFunctional` with geometric decay. -/
theorem eLpNorm_oscillation_tsum_geom_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {Idx : Set ℕ} (J : ℕ) (seq : Fin (J + 1) → ℕ) (hseq_mem : ∀ j, seq j ∈ Idx)
    (A : ℕ → α → ℂ) (B : ℕ → ℕ → α → ℂ)
    (hsum : ∀ x : α, ∀ k ∈ Idx, HasSum (fun s ↦ B s k x) (A k x))
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {E : ℝ≥0∞}
    (hB : ∀ s : ℕ, eLpNorm (oscillationFunctional Idx J seq (B s)) p Measure.count ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E) :
    eLpNorm (oscillationFunctional Idx J seq A) p Measure.count ≤
      ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-c))) * E := by
  let r : ℝ := (2 : ℝ) ^ (-c)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hc)
  have hgeom : ∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) =
      ENNReal.ofReal (C / (1 - r)) := by
    have hpow : ∀ s : ℕ, C * (2 : ℝ) ^ (-c * (s : ℝ)) = C * r ^ s := fun s ↦ by
      congr 1
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    simp_rw [hpow]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ by positivity)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left C),
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]
  calc eLpNorm (oscillationFunctional Idx J seq A) p Measure.count
      ≤ eLpNorm (fun x ↦ ∑' s : ℕ, oscillationFunctional Idx J seq (B s) x) p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self, oscillationFunctional_apply] using
            oscillationOperator_tsum_le J seq hseq_mem (hsum x)
    _ ≤ ∑' s : ℕ, eLpNorm (oscillationFunctional Idx J seq (B s)) p Measure.count :=
        eLpNorm_tsum_le_count hp hpt _
    _ ≤ ∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E := tsum_le_tsum hB
    _ = (∑' s : ℕ, ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ)))) * E := ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-c))) * E := by rw [hgeom]

/-- `eLpNorm` countable-sum inequality for `λ * N_λ^{1/2}` with geometric decay across shells. -/
theorem eLpNorm_jump_sqrt_tsum_geom_le {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    {Idx : Set ℕ} (A : ℕ → α → ℂ) (B : ℕ → ℕ → α → ℂ)
    (hsum : ∀ x : α, ∀ k ∈ Idx, HasSum (fun s ↦ B s k x) (A k x))
    {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {E : ℝ≥0∞}
    (hB : ∀ s : ℕ, ∀ lam : ℝ, 0 < lam →
      eLpNorm (fun x ↦ ENNReal.ofReal lam *
        (jumpCountingFunctional Idx lam (B s) x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E)
    {lam : ℝ} (hlam : 0 < lam) :
    eLpNorm (fun x ↦ ENNReal.ofReal lam *
      (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count ≤
      ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-(c / 2))) ^ 2) * E := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  let γ : ℝ := (2 : ℝ) ^ (-(c / 2))
  have hγ_pos : 0 < γ := by positivity
  have hγ1 : γ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  let w : ℕ → ℝ := fun s ↦ (1 - γ) * γ ^ s
  have hw_pos : ∀ s : ℕ, 0 < w s := fun s ↦ mul_pos h1γ (pow_pos hγ_pos s)
  have hw_sum : HasSum w 1 := by
    have h1 := (hasSum_geometric_of_lt_one hγ_pos.le hγ1).mul_left (1 - γ)
    rwa [mul_inv_cancel₀ h1γ.ne'] at h1
  have hterm_eq : ∀ s : ℕ,
      (w s)⁻¹ * (C * (2 : ℝ) ^ (-c * (s : ℝ))) = (C / (1 - γ)) * γ ^ s := fun s ↦ by
    have hpow : (2 : ℝ) ^ (-c * (s : ℝ)) = γ ^ s * γ ^ s := by
      dsimp only [γ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]
      congr 1; ring
    dsimp only [w]
    rw [hpow]
    have hγs : γ ^ s ≠ 0 := (pow_pos hγ_pos s).ne'
    field_simp [h1γ.ne', hγs]
  have hgeom : ∑' s : ℕ, ENNReal.ofReal (w s)⁻¹ * ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) =
      ENNReal.ofReal (C / (1 - γ) ^ 2) := by
    have hrew : ∀ s : ℕ,
        ENNReal.ofReal (w s)⁻¹ * ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) =
          ENNReal.ofReal ((C / (1 - γ)) * γ ^ s) := fun s ↦ by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hw_pos s).le), hterm_eq s]
    simp_rw [hrew]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun s ↦ by positivity)
        ((summable_geometric_of_lt_one hγ_pos.le hγ1).mul_left (C / (1 - γ))),
      tsum_mul_left, tsum_geometric_of_lt_one hγ_pos.le hγ1]
    congr 1; field_simp [h1γ.ne']
  calc eLpNorm (fun x ↦ ENNReal.ofReal lam *
          (jumpCountingFunctional Idx lam A x).toENNReal ^ (1 / 2 : ℝ)) p Measure.count
      ≤ eLpNorm (fun x ↦ ∑' s : ℕ, ENNReal.ofReal (w s)⁻¹ *
          (ENNReal.ofReal (w s * lam) *
            (jumpCountingFunctional Idx (w s * lam) (B s) x).toENNReal ^ (1 / 2 : ℝ)))
          p Measure.count :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun x ↦ by
          simpa only [eNorm_eq_self, jumpCountingFunctional_apply] using
            jump_sqrt_tsum_le hw_pos hw_sum hlam (hsum x)
    _ ≤ ∑' s : ℕ, eLpNorm (fun x ↦ ENNReal.ofReal (w s)⁻¹ *
          (ENNReal.ofReal (w s * lam) *
            (jumpCountingFunctional Idx (w s * lam) (B s) x).toENNReal ^ (1 / 2 : ℝ)))
          p Measure.count := eLpNorm_tsum_le_count hp hpt _
    _ = ∑' s : ℕ, ENNReal.ofReal (w s)⁻¹ *
          eLpNorm (fun x ↦ ENNReal.ofReal (w s * lam) *
            (jumpCountingFunctional Idx (w s * lam) (B s) x).toENNReal ^ (1 / 2 : ℝ))
          p Measure.count := tsum_congr fun s ↦ eLpNorm_const_mul_ennreal_count hp0 hpt _ _
    _ ≤ ∑' s : ℕ, ENNReal.ofReal (w s)⁻¹ * (ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ))) * E) :=
        tsum_le_tsum fun s ↦ by
          gcongr
          exact hB s (w s * lam) (mul_pos (hw_pos s) hlam)
    _ = (∑' s : ℕ, ENNReal.ofReal (w s)⁻¹ * ENNReal.ofReal (C * (2 : ℝ) ^ (-c * (s : ℝ)))) * E := by
        simp_rw [← mul_assoc]; exact ENNReal.tsum_mul_right
    _ = ENNReal.ofReal (C / (1 - (2 : ℝ) ^ (-(c / 2))) ^ 2) * E := by rw [hgeom]

end MeasureTheory.VarBlockSplit
