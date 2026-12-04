module

public import PaperLib.Dynamics.IteratedFunctionSystem.GeometricGraphDirected.Dimension

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Minimal Ratio Cuts and Stopping Martingale Balance for Directed Paths

This module develops finite minimal $\delta$-stopping cuts (`Dynamics.IsMinRatioCut`), path-ratio
bounds, prefix-freeness and first-divergence lemmas, finite cut sets `Dynamics.minRatioCutFinset`,
and the stopping martingale balance inequality (`Dynamics.minRatioCut_martingale_balance`) for
positive Perron eigenvectors on finite directed graphs.

## Main declarations

- `Dynamics.IsMinRatioCut`, `Dynamics.isMinRatioCut_def`, `Dynamics.isMinRatioCut_iff`: minimal
  $\delta$-stopping directed paths and their API lemmas.
- `Dynamics.exists_prefix_isMinRatioCut`, `Dynamics.minRatioCut_length_gt`,
  `Dynamics.minRatioCut_length_bound`, `Dynamics.exists_first_diff_of_isMinRatioCut`: prefix
  existence, two-sided length bounds, prefix-freeness, and first-divergence index.
- `Dynamics.minRatioCutFinset`, `Dynamics.mem_minRatioCutFinset_iff`,
  `Dynamics.ggdcLastVal`, `Dynamics.minRatioCut_martingale_balance`: finite cut sets and the
  weighted eigenvector stopping balance inequality.

## Source correspondence

- R. D. Mauldin and S. C. Williams, *Hausdorff dimension in graph directed constructions*,
  Trans. Amer. Math. Soc. 309 (1988), no. 2, 811–829, Theorem 3 (lower bound stopping cut).
-/

public section

namespace Dynamics

open Set Filter
open scoped BigOperators Topology

section RatioCutDefs

variable {V : Type*}

/-- Subtype path embedding into the ambient graph preserves `IsDirectedPath`. -/
lemma isDirectedPath_map_subtype {P : V → Prop} {adj : V → V → Prop}
    {q : List {i : V // P i}} (hq : IsDirectedPath (fun a b ↦ adj a.1 b.1) q) :
    IsDirectedPath adj (q.map Subtype.val) :=
  ⟨mt List.map_eq_nil_iff.mp hq.ne_nil,
    List.isChain_map_of_isChain Subtype.val (fun _ _ h ↦ h) hq.isChain⟩

/-- Path ratio is invariant under lifting a subtype path to the ambient vertex type. -/
lemma ggdcPathRatio_map_subtype {P : V → Prop} (t : V → V → ℝ) :
    ∀ q : List {i : V // P i},
      ggdcPathRatio t (q.map Subtype.val) = ggdcPathRatio (fun a b ↦ t a.1 b.1) q
  | [] => rfl
  | [_] => rfl
  | a :: b :: r => by
    change ggdcPathRatio t (a.1 :: (b :: r).map Subtype.val) =
      t a.1 b.1 * ggdcPathRatio (fun x y ↦ t x.1 y.1) (b :: r)
    rw [← ggdcPathRatio_map_subtype t (b :: r)]
    rfl

/-- Splitting a nonempty list at its `head?` witness. -/
lemma cons_tail_eq_of_head? {α : Type*} {p : List α} {i : α}
    (hp_ne : p ≠ []) (hp_head : p.head? = some i) : p = i :: p.tail := by
  cases p with
  | nil => exact absurd rfl hp_ne
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hp_head
    subst hp_head
    rfl

/-- Concatenating a directed path `σ` with tail `u` such that `σ.getLast :: u` is directed
yields a directed path `σ ++ u`. -/
lemma isDirectedPath_append_tail {adj : V → V → Prop} {σ : List V}
    (hσ : IsDirectedPath adj σ) {u : List V}
    (hu : IsDirectedPath adj (σ.getLast hσ.ne_nil :: u)) :
    IsDirectedPath adj (σ ++ u) := by
  refine ⟨List.append_ne_nil_of_left_ne_nil hσ.ne_nil u, ?_⟩
  cases u with
  | nil => simpa using hσ.isChain
  | cons v r =>
    refine List.IsChain.append hσ.isChain hu.tail.isChain fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hσ.ne_nil, Option.mem_some_iff] at hx
    rw [List.head?_cons, Option.mem_some_iff] at hy
    exact hx ▸ hy ▸ hu.head_adj

/-- Any prefix of length at least `1` of a directed path is a directed path. -/
lemma isDirectedPath_prefix_of_ge_one {adj : V → V → Prop} {σ : List V}
    (hσ : IsDirectedPath adj σ) {k : ℕ} (hk : 1 ≤ k) :
    IsDirectedPath adj (σ.take k) := by
  refine ⟨?_, hσ.isChain.take k⟩
  intro hnil
  have hlen := congrArg List.length hnil
  rw [List.length_take, List.length_nil] at hlen
  have hpos := List.length_pos_of_ne_nil hσ.ne_nil
  omega

/-- A list `p : List V` is a minimal `δ`-stopping directed path if it has at least two vertices,
satisfies `ggdcPathRatio t p ≤ δ`, and every proper prefix of length at least `1` has ratio
strictly exceeding `δ`. -/
@[expose] def IsMinRatioCut (adj : V → V → Prop) (t : V → V → ℝ) (δ : ℝ) (p : List V) : Prop :=
  2 ≤ p.length ∧ IsDirectedPath adj p ∧ ggdcPathRatio t p ≤ δ ∧
    ∀ k : ℕ, 1 ≤ k → k < p.length → δ < ggdcPathRatio t (p.take k)

/-- Definitional equality for `Dynamics.IsMinRatioCut`. -/
lemma isMinRatioCut_def (adj : V → V → Prop) (t : V → V → ℝ) (δ : ℝ) (p : List V) :
    IsMinRatioCut adj t δ p =
      (2 ≤ p.length ∧ IsDirectedPath adj p ∧ ggdcPathRatio t p ≤ δ ∧
        ∀ k : ℕ, 1 ≤ k → k < p.length → δ < ggdcPathRatio t (p.take k)) := rfl

/-- Characterization of `Dynamics.IsMinRatioCut`. -/
@[simp, grind =]
lemma isMinRatioCut_iff {adj : V → V → Prop} {t : V → V → ℝ} {δ : ℝ} {p : List V} :
    IsMinRatioCut adj t δ p ↔
      2 ≤ p.length ∧ IsDirectedPath adj p ∧ ggdcPathRatio t p ≤ δ ∧
        ∀ k : ℕ, 1 ≤ k → k < p.length → δ < ggdcPathRatio t (p.take k) := Iff.rfl

/-- The `dropLast` prefix of a minimal `δ`-stopping path has ratio strictly exceeding `δ`. -/
lemma ggdcPathRatio_dropLast_gt_of_isMinRatioCut {adj : V → V → Prop} {t : V → V → ℝ}
    {δ : ℝ} {p : List V} (hp : IsMinRatioCut adj t δ p) :
    δ < ggdcPathRatio t p.dropLast := by
  have hlt : p.length - 1 < p.length := by have := hp.1; omega
  have h1 : 1 ≤ p.length - 1 := by have := hp.1; omega
  rw [List.dropLast_eq_take]
  exact hp.2.2.2 (p.length - 1) h1 hlt

/-- Every directed path whose ratio is at most `δ < 1` has a prefix in `IsMinRatioCut adj t δ`. -/
theorem exists_prefix_isMinRatioCut {adj : V → V → Prop} {t : V → V → ℝ} {δ : ℝ}
    (hδ : δ < 1) {p : List V} (hp : IsDirectedPath adj p) (hr : ggdcPathRatio t p ≤ δ) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ p.length ∧ IsMinRatioCut adj t δ (p.take k) := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 p.length).filter fun k ↦ ggdcPathRatio t (p.take k) ≤ δ
  have hplen : p.length ∈ S := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hp.ne_nil, le_rfl⟩, ?_⟩
    simpa [List.take_length] using hr
  let k := S.min' ⟨p.length, hplen⟩
  have hk_mem : k ∈ S := Finset.min'_mem S ⟨p.length, hplen⟩
  have hk_bounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1
  have hk_ratio : ggdcPathRatio t (p.take k) ≤ δ := (Finset.mem_filter.mp hk_mem).2
  have hk_ne_one : k ≠ 1 := by
    intro h1
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons a _ =>
      simp [h1] at hk_ratio
      linarith
  have hk2 : 2 ≤ k := by omega
  refine ⟨k, hk2, hk_bounds.2, ?_⟩
  have htake_len : (p.take k).length = k := List.length_take_of_le hk_bounds.2
  refine ⟨by rw [htake_len]; exact hk2, isDirectedPath_prefix_of_ge_one hp (by omega), hk_ratio, ?_⟩
  intro m hm1 hm_lt
  rw [htake_len] at hm_lt
  rw [List.take_take, Nat.min_eq_left hm_lt.le]
  by_contra! hm_le
  have hm_mem : m ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_lt.le.trans hk_bounds.2⟩, hm_le⟩
  exact absurd (Finset.min'_le S m hm_mem) (not_le_of_gt hm_lt)

/-- Lower length bound for minimal `δ`-stopping paths when edge ratios are bounded below by
`0 < t_min ≤ 1` and `δ < t_min ^ m₀`. -/
theorem minRatioCut_length_gt {adj : V → V → Prop} {t : V → V → ℝ}
    {t_min δ : ℝ} (ht_min : 0 < t_min) (ht_le1 : t_min ≤ 1)
    (ht : ∀ i j : V, adj i j → t_min ≤ t i j) {m₀ : ℕ} (hδ : δ < t_min ^ m₀)
    {p : List V} (hp : IsMinRatioCut adj t δ p) :
    m₀ + 2 ≤ p.length := by
  have hpow : ∀ q : List V, IsDirectedPath adj q → t_min ^ (q.length - 1) ≤ ggdcPathRatio t q := by
    intro q hq
    induction q with
    | nil => exact absurd rfl hq.ne_nil
    | cons a s ih =>
      cases s with
      | nil => simp
      | cons b s' =>
        rw [List.length_cons, Nat.add_sub_cancel, ggdcPathRatio_cons_cons,
          show (b :: s').length = ((b :: s').length - 1) + 1 by simp, pow_succ']
        exact mul_le_mul (ht a b hq.head_adj) (ih hq.tail) (pow_nonneg ht_min.le _)
          (ht_min.le.trans (ht a b hq.head_adj))
  have hle := (hpow p hp.2.1).trans hp.2.2.1
  have hlt : t_min ^ (p.length - 1) < t_min ^ m₀ := hle.trans_lt hδ
  have hm_lt : m₀ < p.length - 1 := by
    by_contra! hle_m
    have hpow_le : t_min ^ m₀ ≤ t_min ^ (p.length - 1) :=
      pow_le_pow_of_le_one ht_min.le ht_le1 hle_m
    exact absurd hlt (not_lt_of_ge hpow_le)
  omega

/-- Geometric path-ratio decay passes to any subgraph embedding `f : V₀ → V`. -/
lemma exists_pathRatio_decay_of_sub {V₀ : Type*}
    {adj : V → V → Prop} {t : V → V → ℝ} {f : V₀ → V}
    {adj₀ : V₀ → V₀ → Prop} (hadj₀ : ∀ a b, adj₀ a b → adj (f a) (f b))
    (hdecay : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {σ : List V}, IsDirectedPath adj σ → ggdcPathRatio t σ ≤ C * r ^ (σ.length - 1)) :
    ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {σ : List V₀}, IsDirectedPath adj₀ σ →
        ggdcPathRatio (fun a b ↦ t (f a) (f b)) σ ≤ C * r ^ (σ.length - 1) := by
  obtain ⟨C, hC, r, hr, hdec⟩ := hdecay
  refine ⟨C, hC, r, hr, fun {σ} hσ ↦ ?_⟩
  have hmap : IsDirectedPath adj (σ.map f) :=
    ⟨by simpa using hσ.ne_nil, List.isChain_map_of_isChain f hadj₀ hσ.isChain⟩
  have hrat : ggdcPathRatio (fun a b ↦ t (f a) (f b)) σ = ggdcPathRatio t (σ.map f) := by
    clear hdec hC hr
    induction σ with
    | nil => simp
    | cons a s ih =>
      cases s with
      | nil => simp
      | cons b s' =>
        simp only [List.map_cons, ggdcPathRatio_cons_cons] at ih ⊢
        rw [ih hσ.tail ⟨List.cons_ne_nil _ _, (List.isChain_cons_cons.mp hmap.isChain).2⟩]
  rw [hrat]
  simpa using hdec hmap

/-- Upper length bound for minimal `δ`-stopping paths under uniform geometric ratio decay. -/
theorem minRatioCut_length_bound {V₀ : Type*}
    {adj₀ : V₀ → V₀ → Prop} {t₀ : V₀ → V₀ → ℝ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hdec : ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {σ : List V₀}, IsDirectedPath adj₀ σ → ggdcPathRatio t₀ σ ≤ C * r ^ (σ.length - 1)) :
    ∃ L : ℕ, ∀ p : List V₀, IsMinRatioCut adj₀ t₀ δ p → p.length ≤ L := by
  obtain ⟨C, hC_pos, r, hr_mem, hdec_p⟩ := hdec
  have htend : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr_mem.1.le hr_mem.2)
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
  refine ⟨N + 2, fun p hp ↦ ?_⟩
  by_contra! hgt
  have hdrop_path : IsDirectedPath adj₀ p.dropLast := by
    rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
    · have := hp.1; simp at this
    · have := hp.1; simp at this
    · exact hp.2.1.dropLast
  have hpow_le : r ^ (p.dropLast.length - 1) ≤ r ^ N := by
    apply pow_le_pow_of_le_one hr_mem.1.le hr_mem.2.le
    rw [List.length_dropLast]
    omega
  have hdrop_le : ggdcPathRatio t₀ p.dropLast ≤ δ := by
    calc ggdcPathRatio t₀ p.dropLast
        ≤ C * r ^ (p.dropLast.length - 1) := hdec_p hdrop_path
      _ ≤ C * r ^ N := mul_le_mul_of_nonneg_left hpow_le hC_pos.le
      _ ≤ δ := hN.le
  exact absurd (ggdcPathRatio_dropLast_gt_of_isMinRatioCut hp) (not_lt_of_ge hdrop_le)

/-- Distinct minimal `δ`-stopping paths cannot have one as a prefix of the other. -/
theorem isMinRatioCut_no_prefix {adj₀ : V → V → Prop} {t₀ : V → V → ℝ} {δ : ℝ}
    {q₁ q₂ : List V} (hq₁ : IsMinRatioCut adj₀ t₀ δ q₁) (hq₂ : IsMinRatioCut adj₀ t₀ δ q₂)
    (hne : q₁ ≠ q₂) : ¬ q₁ <+: q₂ := by
  intro ⟨r, hr⟩
  have hr_ne : r ≠ [] := fun h ↦ hne (by simp [← hr, h])
  have hlt : q₁.length < q₂.length := by
    rw [← hr, List.length_append]
    have := List.length_pos_of_ne_nil hr_ne
    omega
  have hgt := hq₂.2.2.2 q₁.length (by have := hq₁.1; omega) hlt
  rw [← hr, List.take_left] at hgt
  exact absurd hq₁.2.2.1 (not_le_of_gt hgt)

/-- Two distinct minimal `δ`-stopping paths sharing the same head vertex admit a first divergence
index `1 ≤ k < min q₁.length q₂.length` where their `k`-prefixes agree and `q₁[k] ≠ q₂[k]`. -/
theorem exists_first_diff_of_isMinRatioCut {adj₀ : V → V → Prop} {t₀ : V → V → ℝ} {δ : ℝ}
    {q₁ q₂ : List V} (hq₁ : IsMinRatioCut adj₀ t₀ δ q₁) (hq₂ : IsMinRatioCut adj₀ t₀ δ q₂)
    (hh₁ : q₁.head? = q₂.head?) (hne : q₁ ≠ q₂) :
    ∃ (k : ℕ) (h₁ : k < q₁.length) (h₂ : k < q₂.length), 1 ≤ k ∧
      q₁.take k = q₂.take k ∧ q₁[k] ≠ q₂[k] := by
  classical
  let Sdiff : Finset ℕ := (Finset.range (min q₁.length q₂.length)).filter fun k ↦
    ∃ (h₁ : k < q₁.length) (h₂ : k < q₂.length), q₁[k] ≠ q₂[k]
  have hSne : Sdiff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hagree : ∀ k (h₁ : k < q₁.length) (h₂ : k < q₂.length), q₁[k] = q₂[k] := by
      intro k h₁ h₂
      by_contra hne_k
      have hk_mem : k ∈ Sdiff := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_min h₁ h₂), h₁, h₂, hne_k⟩
      rw [hemp] at hk_mem
      exact Finset.notMem_empty k hk_mem
    rcases le_total q₁.length q₂.length with hlen | hlen
    · refine isMinRatioCut_no_prefix hq₁ hq₂ hne (List.prefix_iff_getElem?.mpr fun k hk ↦ ?_)
      have hk₂ : k < q₂.length := hk.trans_le hlen
      simp [hk₂, hagree k hk hk₂]
    · refine isMinRatioCut_no_prefix hq₂ hq₁ hne.symm (List.prefix_iff_getElem?.mpr fun k hk ↦ ?_)
      have hk₁ : k < q₁.length := hk.trans_le hlen
      simp [hk₁, hagree k hk₁ hk]
  let k := Sdiff.min' hSne
  have hk_mem := Finset.min'_mem Sdiff hSne
  obtain ⟨_, h₁, h₂, hne_k⟩ := Finset.mem_filter.mp hk_mem
  have hk_ge1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hpos
    · have h1pos : 0 < q₁.length := List.length_pos_of_ne_nil hq₁.2.1.ne_nil
      have h2pos : 0 < q₂.length := List.length_pos_of_ne_nil hq₂.2.1.ne_nil
      have hq0 : q₁[0]'h1pos = q₂[0]'h2pos := by
        have e1 : some (q₁[0]'h1pos) = q₁.head? := by simp [List.head?_eq_getElem?]
        have e2 : some (q₂[0]'h2pos) = q₂.head? := by simp [List.head?_eq_getElem?]
        exact Option.some.inj (e1.trans (hh₁.trans e2.symm))
      have hk0' : Sdiff.min' hSne = 0 := hk0
      simp only [hk0'] at hne_k
      exact absurd hq0 hne_k
    · exact hpos
  refine ⟨k, h₁, h₂, hk_ge1, ?_, hne_k⟩
  refine List.ext_getElem
    (by rw [List.length_take, List.length_take, min_eq_left h₁.le, min_eq_left h₂.le])
    fun m hm₁ hm₂ ↦ ?_
  have hm_lt : m < k := by rw [List.length_take, min_eq_left h₁.le] at hm₁; exact hm₁
  have hm_le1 : m < q₁.length := hm_lt.trans h₁
  have hm_le2 : m < q₂.length := hm_lt.trans h₂
  simp only [List.getElem_take]
  by_contra hm_ne
  have hm_mem : m ∈ Sdiff := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (lt_min hm_le1 hm_le2), hm_le1, hm_le2, hm_ne⟩
  exact absurd (Finset.min'_le Sdiff m hm_mem) (not_le_of_gt hm_lt)

/-- Finite set of all minimal `δ`-stopping directed paths starting at `i`, bounded by `L`. -/
noncomputable def minRatioCutFinset [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (t : V → V → ℝ) (δ : ℝ) (L : ℕ) (i : V) :
    Finset (List V) := by
  classical
  exact ((Finset.range (L + 1)).biUnion fun n ↦
    (Finset.univ : Finset (Fin n → V)).image List.ofFn).filter
      fun p ↦ p.head? = some i ∧ IsMinRatioCut adj t δ p

/-- Membership characterization for `Dynamics.minRatioCutFinset` under length bound `hL`. -/
lemma mem_minRatioCutFinset_iff [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} {t : V → V → ℝ} {δ : ℝ} {L : ℕ}
    (hL : ∀ p : List V, IsMinRatioCut adj t δ p → p.length ≤ L) (i : V) (p : List V) :
    p ∈ minRatioCutFinset adj t δ L i ↔ p.head? = some i ∧ IsMinRatioCut adj t δ p := by
  classical
  simp only [minRatioCutFinset, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    Finset.mem_image, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  rintro ⟨_, hcut⟩
  exact ⟨p.length, Nat.lt_succ_of_le (hL p hcut), fun k : Fin p.length ↦ p[k.1], List.ofFn_getElem⟩

/-- Terminal vertex evaluation `u₀ (q.getLast)` extended by `0` on the empty list. -/
def ggdcLastVal {V₀ : Type*} (u₀ : V₀ → ℝ) : List V₀ → ℝ
  | [] => 0
  | [x] => u₀ x
  | _ :: a :: l => ggdcLastVal u₀ (a :: l)

/-- On any nonempty list `q`, `ggdcLastVal u₀ q = u₀ (q.getLast hq)`. -/
lemma ggdcLastVal_eq {V₀ : Type*} (u₀ : V₀ → ℝ) :
    ∀ {q : List V₀} (hq : q ≠ []), ggdcLastVal u₀ q = u₀ (q.getLast hq)
  | [], hq => absurd rfl hq
  | [_], _ => rfl
  | _ :: a :: l, _ => ggdcLastVal_eq u₀ (List.cons_ne_nil a l)

end RatioCutDefs

section MartingaleBalance

private lemma isActive_dropLast_of_length_eq {V₀ : Type*} {adj₀ : V₀ → V₀ → Prop}
    {t₀ : V₀ → V₀ → ℝ} {δ : ℝ} {i : V₀} {p : List V₀} (hp2 : 2 ≤ p.length)
    (hp_head : p.head? = some i) (hp_path : IsDirectedPath adj₀ p)
    (hp_gt : ∀ k : ℕ, 1 ≤ k → k < p.length → δ < ggdcPathRatio t₀ (p.take k)) :
    IsDirectedPath adj₀ p.dropLast ∧ adj₀ (p.dropLast.getLast (by
      cases p with
      | nil => simp at hp2
      | cons _ t => cases t with
        | nil => simp at hp2
        | cons _ _ => exact IsDirectedPath.ne_nil hp_path.dropLast)) (p.getLast hp_path.ne_nil) ∧
      p.dropLast.head? = some i ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ p.dropLast.length → δ < ggdcPathRatio t₀ (p.dropLast.take k)) := by
  rcases p with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp at hp2
  · simp at hp2
  · have hq_path := hp_path.dropLast
    have hadj := hp_path.getLast_dropLast_adj
    have hq_head : (a :: b :: l).dropLast.head? = some i := by simpa using hp_head
    have hqj := List.dropLast_append_getLast (List.cons_ne_nil a (b :: l))
    refine ⟨hq_path, hadj, hq_head, fun k hk1 hk_le ↦ ?_⟩
    have htake : (a :: b :: l).dropLast.take k = (a :: b :: l).take k := by
      conv_rhs => rw [← hqj]
      exact (List.take_append_of_le_length hk_le).symm
    rw [htake]
    have hlt : k < (a :: b :: l).length := by simp at hk_le ⊢; omega
    exact hp_gt k hk1 hlt

/-- **Martingale stopping balance inequality** (`Mauldin & Williams 1988, Theorem 3`):
if `u₀ > 0` satisfies `(A_{G, s}|_{V₀} u₀)_i = r * u₀ i` with `r > 1`, `δ ∈ (0, 1)`, and every
minimal `δ`-stopping cut has length in `[m₀ + 2, L]`, then `minRatioCutFinset` is nonempty and
`r ^ m₀ * u₀ i ≤ ∑ p ∈ minRatioCutFinset adj₀ t₀ δ L i,`
`(ggdcPathRatio t₀ p) ^ s * ggdcLastVal u₀ p`. -/
theorem minRatioCut_martingale_balance {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    (adj₀ : V₀ → V₀ → Prop) [DecidableRel adj₀] (t₀ : V₀ → V₀ → ℝ)
    (ht₀ : ∀ i j : V₀, adj₀ i j → 0 < t₀ i j)
    (hdec : ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {σ : List V₀}, IsDirectedPath adj₀ σ → ggdcPathRatio t₀ σ ≤ C * ρ ^ (σ.length - 1))
    {s r : ℝ} (hr1 : 1 < r) {u₀ : V₀ → ℝ} (hu₀ : ∀ i : V₀, 0 < u₀ i)
    (heig : ∀ i : V₀, (∑ j : V₀, if adj₀ i j then (t₀ i j) ^ s * u₀ j else 0) = r * u₀ i)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt1 : δ < 1)
    {L : ℕ} (hL : ∀ p : List V₀, IsMinRatioCut adj₀ t₀ δ p → p.length ≤ L)
    (hL2 : 2 ≤ L)
    {m₀ : ℕ} (hm₀_len : ∀ p : List V₀, IsMinRatioCut adj₀ t₀ δ p → m₀ + 2 ≤ p.length)
    (i : V₀) :
    (r ^ m₀ * u₀ i ≤ ∑ p ∈ minRatioCutFinset adj₀ t₀ δ L i,
      (ggdcPathRatio t₀ p) ^ s * ggdcLastVal u₀ p) ∧
      (minRatioCutFinset adj₀ t₀ δ L i).Nonempty := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  let isActive : List V₀ → Prop := fun q ↦
    1 ≤ q.length ∧ q.head? = some i ∧ IsDirectedPath adj₀ q ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ q.length → δ < ggdcPathRatio t₀ (q.take k)
  let F_all : Finset (List V₀) :=
    (Finset.range (L + 1)).biUnion fun n ↦
      (Finset.univ : Finset (Fin n → V₀)).image List.ofFn
  let W : List V₀ → ℝ := fun q ↦
    (r⁻¹) ^ (q.length - 1) * (ggdcPathRatio t₀ q) ^ s * ggdcLastVal u₀ q
  have hmem_Fall : ∀ p : List V₀, p.length ≤ L → p ∈ F_all := fun p hp ↦
    Finset.mem_biUnion.mpr ⟨p.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hp),
      Finset.mem_image.mpr ⟨fun k : Fin p.length ↦ p[k.1], Finset.mem_univ _, List.ofFn_getElem⟩⟩
  let stepSet : ℕ → Finset (List V₀) := fun n ↦
    F_all.filter fun q ↦ q.length = n + 1 ∧ isActive q
  let doneSet : ℕ → Finset (List V₀) := fun n ↦
    F_all.filter fun p ↦ p.length ≤ n + 1 ∧ p.head? = some i ∧ IsMinRatioCut adj₀ t₀ δ p
  have hW_split : ∀ (q : List V₀) (hq : isActive q),
      W q = ∑ j : V₀, if adj₀ (q.getLast hq.2.2.1.ne_nil) j then W (q ++ [j]) else 0 := by
    intro q hq
    have hq_ne := hq.2.2.1.ne_nil
    let v := q.getLast hq_ne
    have hq_pos : 0 < ggdcPathRatio t₀ q := ggdcPathRatio_pos ht₀ hq.2.2.1
    calc W q
        = (r⁻¹) ^ (q.length - 1) * (ggdcPathRatio t₀ q) ^ s * (r⁻¹ * (r * u₀ v)) := by
          simp only [W, ggdcLastVal_eq u₀ hq_ne]
          rw [inv_mul_cancel_left₀ hr_pos.ne']
      _ = (r⁻¹) ^ q.length * (ggdcPathRatio t₀ q) ^ s *
            (∑ j : V₀, if adj₀ v j then (t₀ v j) ^ s * u₀ j else 0) := by
          rw [heig v]
          have hpow : (r⁻¹) ^ q.length = (r⁻¹) ^ (q.length - 1) * r⁻¹ := by
            conv_lhs => rw [← Nat.sub_add_cancel hq.1, pow_succ]
          rw [hpow]
          ring
      _ = ∑ j : V₀, if adj₀ v j then W (q ++ [j]) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with hvj
          · have happ_ne : q ++ [j] ≠ [] := List.append_ne_nil_of_left_ne_nil hq_ne [j]
            simp only [W, ggdcLastVal_eq u₀ happ_ne, List.length_append, List.length_singleton,
              Nat.add_sub_cancel, List.getLast_append_singleton,
              ggdcPathRatio_append_singleton t₀ q j hq_ne]
            rw [Real.mul_rpow hq_pos.le (ht₀ v j hvj).le]
            ring
          · rw [mul_zero]
  have hactive_lt_L : ∀ q : List V₀, isActive q → q.length < L := by
    intro q hq
    by_contra! hge
    obtain ⟨C, hC_pos, ρ, hρ_mem, hdec_p⟩ := hdec
    have hex_step : ∀ v : V₀, ∃ w : V₀, adj₀ v w := fun v ↦ by
      by_contra! hno
      have h0 : (∑ w : V₀, if adj₀ v w then (t₀ v w) ^ s * u₀ w else 0) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hno w)
      rw [heig v] at h0
      linarith [mul_pos hr_pos (hu₀ v)]
    have hgrow : ∀ m : ℕ, ∃ p : List V₀,
        p.length = q.length + m ∧ IsDirectedPath adj₀ p ∧ q <+: p := fun m ↦ by
      induction m with
      | zero => exact ⟨q, rfl, hq.2.2.1, List.prefix_rfl⟩
      | succ m ihm =>
        obtain ⟨p, hplen, hppath, hqpref⟩ := ihm
        obtain ⟨w, hw⟩ := hex_step (p.getLast hppath.ne_nil)
        refine ⟨p ++ [w], ?_, hppath.append_singleton hw, hqpref.trans ⟨[w], rfl⟩⟩
        rw [List.length_append, List.length_singleton, hplen]
        omega
    have htend : Tendsto (fun m : ℕ ↦ C * ρ ^ (q.length - 1 + m)) atTop (𝓝 0) := by
      have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).comp
        (tendsto_add_atTop_nat (q.length - 1))
      simpa only [mul_zero, Function.comp_def, add_comm] using tendsto_const_nhds.mul hpow
    obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hδ_pos)).exists
    obtain ⟨p, hplen, hppath, hqpref⟩ := hgrow m
    have hp_ratio : ggdcPathRatio t₀ p ≤ δ := by
      calc ggdcPathRatio t₀ p
          ≤ C * ρ ^ (p.length - 1) := hdec_p hppath
        _ = C * ρ ^ (q.length - 1 + m) := by congr 2; omega
        _ ≤ δ := hm.le
    obtain ⟨k, _, hk_le, hcut⟩ := exists_prefix_isMinRatioCut hδ_lt1 hppath hp_ratio
    have hcut_len : (p.take k).length ≤ L := hL (p.take k) hcut
    rw [List.length_take_of_le hk_le] at hcut_len
    have hk_gt : q.length < k := by
      by_contra! hk_le_q
      have hqt : p.take k = q.take k := by
        obtain ⟨r, rfl⟩ := hqpref
        exact List.take_append_of_le_length hk_le_q
      rw [hqt] at hcut
      have hk1 : 1 ≤ k := by
        have hlen_c := hcut.1
        rw [List.length_take_of_le hk_le_q] at hlen_c
        omega
      exact absurd hcut.2.2.1 (not_le_of_gt (hq.2.2.2 k hk1 hk_le_q))
    omega
  have hbal : ∀ n : ℕ, (∑ p ∈ doneSet n, W p) + (∑ q ∈ stepSet n, W q) = u₀ i := by
    intro n
    induction n with
    | zero =>
      have hd0 : doneSet 0 = ∅ := by
        ext p
        simp only [doneSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hlen _ hp
        have := hp.1
        omega
      have hs0 : stepSet 0 = {[i]} := by
        ext q
        simp only [stepSet, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hlen, _, hhead, _, _⟩
          rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
          simp only [List.head?_cons, Option.some.injEq] at hhead
          rw [hhead]
        · rintro rfl
          refine ⟨hmem_Fall [i] (by simp; omega), rfl, le_rfl, rfl,
            isDirectedPath_singleton adj₀ i, ?_⟩
          intro k hk1 hk_le
          have hk_eq : k = 1 := by simp at hk_le; omega
          subst hk_eq
          simpa using hδ_lt1
      rw [hd0, hs0, Finset.sum_empty, zero_add, Finset.sum_singleton]
      simp [W, ggdcLastVal]
    | succ n ih =>
      let S_next := stepSet n ×ˢ (Finset.univ : Finset V₀)
      have hexpand : ∑ q ∈ stepSet n, W q =
          ∑ x ∈ S_next.filter (fun x ↦
            if hq : x.1 ≠ [] then adj₀ (x.1.getLast hq) x.2 else False),
            W (x.1 ++ [x.2]) := by
        conv_rhs =>
          rw [Finset.sum_filter]
          dsimp only [S_next]
          rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hact := (Finset.mem_filter.mp hq).2.2
        have hq_ne : q ≠ [] := hact.2.2.1.ne_nil
        rw [hW_split q hact]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp_all
      let tgt := (stepSet (n + 1)) ∪ (doneSet (n + 1) \ doneSet n)
      have hdisj : Disjoint (stepSet (n + 1)) (doneSet (n + 1) \ doneSet n) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_filter.mp hp1 with ⟨_, _, hact⟩
        rcases Finset.mem_filter.mp (Finset.mem_sdiff.mp hp2).1 with ⟨_, _, _, hcut⟩
        have hgt := hact.2.2.2 p.length hact.1 le_rfl
        rw [List.take_length] at hgt
        exact absurd hcut.2.2.1 (not_le_of_gt hgt)
      have hbij : ∑ x ∈ S_next.filter (fun x : List V₀ × V₀ ↦
            if hq : x.1 ≠ [] then adj₀ (x.1.getLast hq) x.2 else False),
            W (x.1 ++ [x.2]) =
          ∑ p ∈ tgt, W p := by
        refine Finset.sum_bij (fun x _ ↦ x.1 ++ [x.2]) (fun x hx ↦ ?_)
          (fun x₁ _ x₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun _ _ ↦ rfl)
        · rcases Finset.mem_filter.mp hx with ⟨hxprod, hadj_x⟩
          rcases Finset.mem_filter.mp (Finset.mem_product.mp hxprod).1 with ⟨_, hlen_q, hact_q⟩
          have hq_ne : x.1 ≠ [] := hact_q.2.2.1.ne_nil
          have hadj_x' : adj₀ (x.1.getLast hq_ne) x.2 := by
            by_cases hq' : x.1 ≠ []
            · rwa [dite_eq_left_of_eq_true (eq_true hq')] at hadj_x
            · exact absurd hq_ne hq'
          have hlen_app : (x.1 ++ [x.2]).length = n + 2 := by simp [hlen_q]
          have hq_lt_L : x.1.length < L := hactive_lt_L x.1 hact_q
          have hmem_app : x.1 ++ [x.2] ∈ F_all := hmem_Fall _ (by simp; omega)
          have hpath_app : IsDirectedPath adj₀ (x.1 ++ [x.2]) :=
            hact_q.2.2.1.append_singleton hadj_x'
          have hhead_app : (x.1 ++ [x.2]).head? = some i := by
            rw [cons_tail_eq_of_head? hq_ne hact_q.2.1]
            rfl
          have hpref_gt : ∀ k : ℕ, 1 ≤ k → k < (x.1 ++ [x.2]).length →
              δ < ggdcPathRatio t₀ ((x.1 ++ [x.2]).take k) := fun k hk1 hk_lt ↦ by
            have hk_le_q : k ≤ x.1.length := by simp at hk_lt; omega
            rw [List.take_append_of_le_length hk_le_q]
            exact hact_q.2.2.2 k hk1 hk_le_q
          by_cases hcut : ggdcPathRatio t₀ (x.1 ++ [x.2]) ≤ δ
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
              ⟨hmem_app, by omega, hhead_app, ⟨by omega, hpath_app, hcut, hpref_gt⟩⟩, ?_⟩)
            intro hmem_n
            have hle_n := (Finset.mem_filter.mp hmem_n).2.1
            omega
          · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨hmem_app, hlen_app, by omega, hhead_app, hpath_app, ?_⟩)
            intro k hk1 hk_le
            rcases Nat.eq_or_lt_of_le hk_le with rfl | hk_lt
            · rw [List.take_length]
              exact not_le.mp hcut
            · exact hpref_gt k hk1 hk_lt
        · have heq_drop := congrArg List.dropLast heq
          simp only [List.dropLast_concat] at heq_drop
          have hlast1 : x₁.2 = x₂.2 := by
            have := congrArg List.reverse heq
            simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.cons.injEq] at this
            exact this.1
          exact Prod.ext heq_drop hlast1
        · have hp_info : 2 ≤ p.length ∧ p.length = n + 2 ∧ p.head? = some i ∧
              IsDirectedPath adj₀ p ∧
              (∀ k : ℕ, 1 ≤ k → k < p.length → δ < ggdcPathRatio t₀ (p.take k)) ∧
              p.dropLast.length ≤ L := by
            rcases Finset.mem_union.mp hp with hp_s | hp_d
            · rcases Finset.mem_filter.mp hp_s with ⟨hp_mem, hlen_p, hact_p⟩
              have hpL : p.length ≤ L := by
                rcases Finset.mem_biUnion.mp hp_mem with ⟨m, hm, hm_img⟩
                rcases Finset.mem_image.mp hm_img with ⟨f, _, rfl⟩
                simp only [List.length_ofFn, Finset.mem_range] at *
                omega
              exact ⟨by omega, hlen_p, hact_p.2.1, hact_p.2.2.1,
                fun k hk1 hk_lt ↦ hact_p.2.2.2 k hk1 hk_lt.le,
                by rw [List.length_dropLast]; omega⟩
            · rcases Finset.mem_sdiff.mp hp_d with ⟨hp_d1, hp_nd⟩
              rcases Finset.mem_filter.mp hp_d1 with ⟨_, hle_p, hhead_p, hcut_p⟩
              have hgt_n : ¬ p.length ≤ n + 1 := fun h ↦
                hp_nd (Finset.mem_filter.mpr ⟨hmem_Fall p (hL p hcut_p), h, hhead_p, hcut_p⟩)
              exact ⟨hcut_p.1, by omega, hhead_p, hcut_p.2.1, hcut_p.2.2.2,
                by have := hL p hcut_p; rw [List.length_dropLast]; omega⟩
          rcases hp_info with ⟨hp2, hp_len, hp_head, hp_path, hp_gt, hdropL⟩
          obtain ⟨hq_path, hadj_qj, hq_head, hq_gt⟩ :=
            isActive_dropLast_of_length_eq hp2 hp_head hp_path hp_gt
          let q := p.dropLast
          let j := p.getLast hp_path.ne_nil
          have hq_len : q.length = n + 1 := by simp [q, hp_len]
          have hq_ne : q ≠ [] := hq_path.ne_nil
          have hqj_eq : q ++ [j] = p := List.dropLast_append_getLast hp_path.ne_nil
          have hq_mem : q ∈ stepSet n :=
            Finset.mem_filter.mpr ⟨hmem_Fall q hdropL, hq_len, by omega, hq_head, hq_path, hq_gt⟩
          refine ⟨(q, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq_mem, Finset.mem_univ j⟩,
            ?_⟩, hqj_eq⟩
          split_ifs with hqx
          · exact hadj_qj
          · exact absurd hq_ne hqx
      have hdone_sub : doneSet n ⊆ doneSet (n + 1) := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨h1, h2, h3⟩
        exact Finset.mem_filter.mpr ⟨h1, by omega, h3⟩
      rw [← Finset.sum_sdiff hdone_sub, add_comm (∑ p ∈ doneSet (n + 1) \ doneSet n, W p),
        add_assoc, ← ih]
      congr 1
      dsimp only [tgt] at hbij
      rw [add_comm, hexpand, hbij, Finset.sum_union hdisj, add_comm]
  have hsL : stepSet L = ∅ := by
    ext q
    simp only [stepSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hlen hact
    have hlt := hactive_lt_L q hact
    omega
  have hdoneL : doneSet L = minRatioCutFinset adj₀ t₀ δ L i := by
    ext p
    simp only [doneSet, minRatioCutFinset, F_all, Finset.mem_filter]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩,
      fun ⟨h1, h3⟩ ↦ ⟨h1, (hL p h3.2).trans (Nat.le_succ L), h3⟩⟩
  have hbal_L := hbal L
  rw [hsL, Finset.sum_empty, add_zero, hdoneL] at hbal_L
  have hterm_le : ∀ p ∈ minRatioCutFinset adj₀ t₀ δ L i,
      W p ≤ (r⁻¹) ^ m₀ * ((ggdcPathRatio t₀ p) ^ s * ggdcLastVal u₀ p) := by
    intro p hp
    have hp_cut := ((mem_minRatioCutFinset_iff hL i p).mp hp).2
    have hp_ne := hp_cut.2.1.ne_nil
    simp only [W, ggdcLastVal_eq u₀ hp_ne]
    have hm_le : m₀ ≤ p.length - 1 := by have := hm₀_len p hp_cut; omega
    have hpow_le : (r⁻¹) ^ (p.length - 1) ≤ (r⁻¹) ^ m₀ :=
      pow_le_pow_of_le_one (inv_nonneg.mpr hr_pos.le) (inv_le_one_of_one_le₀ hr1.le) hm_le
    have hprod_nn : 0 ≤ (ggdcPathRatio t₀ p) ^ s * u₀ (p.getLast hp_ne) :=
      mul_nonneg (Real.rpow_nonneg (ggdcPathRatio_pos ht₀ hp_cut.2.1).le s)
        (hu₀ (p.getLast hp_ne)).le
    calc (r⁻¹) ^ (p.length - 1) * (ggdcPathRatio t₀ p) ^ s * u₀ (p.getLast hp_ne)
        = (r⁻¹) ^ (p.length - 1) * ((ggdcPathRatio t₀ p) ^ s * u₀ (p.getLast hp_ne)) := by ring
      _ ≤ (r⁻¹) ^ m₀ * ((ggdcPathRatio t₀ p) ^ s * u₀ (p.getLast hp_ne)) :=
          mul_le_mul_of_nonneg_right hpow_le hprod_nn
  have hsum_le : u₀ i ≤ (r⁻¹) ^ m₀ *
      ∑ p ∈ minRatioCutFinset adj₀ t₀ δ L i, (ggdcPathRatio t₀ p) ^ s * ggdcLastVal u₀ p := by
    calc u₀ i
        = ∑ p ∈ minRatioCutFinset adj₀ t₀ δ L i, W p := hbal_L.symm
      _ ≤ ∑ p ∈ minRatioCutFinset adj₀ t₀ δ L i,
            (r⁻¹) ^ m₀ * ((ggdcPathRatio t₀ p) ^ s * ggdcLastVal u₀ p) :=
          Finset.sum_le_sum hterm_le
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hrm_pos : 0 < r ^ m₀ := pow_pos hr_pos m₀
  have hmul_back : r ^ m₀ * u₀ i ≤
      ∑ p ∈ minRatioCutFinset adj₀ t₀ δ L i, (ggdcPathRatio t₀ p) ^ s * ggdcLastVal u₀ p := by
    have h1 := mul_le_mul_of_nonneg_left hsum_le hrm_pos.le
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr_pos.ne', one_pow, one_mul] at h1
    exact h1
  have hne_F : (minRatioCutFinset adj₀ t₀ δ L i).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hmul_back
    linarith [mul_pos hrm_pos (hu₀ i)]
  exact ⟨hmul_back, hne_F⟩

end MartingaleBalance

end Dynamics
