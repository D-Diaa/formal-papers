module

public import PaperLib.Combinatorics.SimpleGraph.BalancedSet

import PaperLib.Combinatorics.SimpleGraph.LeonardRecurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Lewis's Girth Bound and Peak/Plateau Short-Bypass Dichotomies

Under standard Lean axioms, this module applies Terwilliger's balanced-set identity
(`PaperLib.Combinatorics.SimpleGraph.BalancedSet`) to establish the two local combinatorial
ingredients of Lewis's homotopy theorem (Lewis 2000, *Discrete Math.* **223**(1–3), 189–206):
1. Lewis's girth-$\le 6$ bound (`SimpleGraph.IsQSequence.exists_cycle_length_le_six`): every finite
   $Q$-polynomial distance-regular graph with diameter $d \ge 3$ and valency $k \ge 3$ contains a
   simple cycle of length at most $6$.
2. The peak and plateau short-bypass dichotomies
   (`SimpleGraph.IsQSequence.peak_walk_le_four_or_leonard_two_mul` and
   `SimpleGraph.IsQSequence.plateau_walk_le_three_or_leonard_two_mul_add_one`), proving that an
   unbypassable peak or plateau at height $l$ relative to a basepoint forces $l = d$ and the
   corresponding palindromic Leonard extension equation.

## Main declarations

- `SimpleGraph.IsQSequence.exists_cycle_length_le_six`
- `SimpleGraph.IsQSequence.peak_walk_le_four_or_leonard_two_mul`
- `SimpleGraph.IsQSequence.plateau_walk_le_three_or_leonard_two_mul_add_one`
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Distance Helpers and Simple-Cycle Extraction -/

section WalkHelpers

private lemma isQSequence_injective_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d : ℕ} {θ : Fin (d + 1) → ℝ} (hd : 0 < d) (hθ : IsQSequence G d θ) :
    Function.Injective θ := by
  have hdef := hθ; rw [isQSequence_def] at hdef
  rcases hdef with ⟨hconn, hdiam, E, Q, hord, hE1⟩
  rw [qPolynomialOrdering_def] at hord
  rcases hord with ⟨hne, htr, horth, hsum, hE0, hExp, hpoly⟩
  obtain ⟨P, hBM⟩ := IsBoseMesnerBasis.exists_of_idemp hconn hdiam E Q hne htr horth hsum hE0 hExp
  have _ : Nonempty V := hconn.nonempty
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hE1' : E ⟨1, Nat.succ_lt_succ hd⟩ = ∑ i : Fin (d + 1), θ i • G.distMatrix i.val := by
    have hidx : (⟨min 1 d, Nat.lt_succ_of_le (Nat.min_le_right 1 d)⟩ : Fin (d + 1)) =
        ⟨1, Nat.succ_lt_succ hd⟩ := Fin.ext (Nat.min_eq_left (by omega))
    rwa [hidx] at hE1
  intro i₁ i₂ heq
  have hq1 : Q i₁ ⟨1, Nat.succ_lt_succ hd⟩ = Q i₂ ⟨1, Nat.succ_lt_succ hd⟩ := by
    have h1 := eq_div_card_of_distMatrix hconn hdiam hE1' (hExp ⟨1, Nat.succ_lt_succ hd⟩) i₁
    have h2 := eq_div_card_of_distMatrix hconn hdiam hE1' (hExp ⟨1, Nat.succ_lt_succ hd⟩) i₂
    exact (div_left_inj₀ hcard_ne).mp (by rw [← h1, ← h2, heq])
  have hrow : ∀ j : Fin (d + 1), Q i₁ j = Q i₂ j := fun j ↦ by
    obtain ⟨q, _, hq⟩ := hpoly hd j
    rw [hq i₁, hq i₂, hq1]
  have hm1 := hBM.Q_mul_P i₁ i₁
  have hm2 := hBM.Q_mul_P i₂ i₁
  rw [ite_eq_left rfl] at hm1
  simp_rw [← hrow] at hm2
  rw [hm1] at hm2
  by_contra hne_i
  rw [ite_eq_right (Ne.symm hne_i)] at hm2
  exact hcard_ne hm2

private lemma exists_adj_dist_sub_one {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {u a : V} {m : ℕ} (hm : 1 ≤ m) (ha : G.dist u a = m) :
    ∃ a' : V, G.Adj a' a ∧ G.dist u a' = m - 1 := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u a
  have hrev : p.reverse.length = m := (Walk.length_reverse p).trans (hp.trans ha)
  cases hpr : p.reverse with
  | nil => rw [hpr, Walk.length_nil] at hrev; omega
  | @cons _ a' _ hadj q =>
    refine ⟨a', hadj.symm, ?_⟩
    have hq_len : q.length = m - 1 := by
      rw [hpr, Walk.length_cons] at hrev; omega
    have hle : G.dist u a' ≤ m - 1 := by
      have := dist_le q.reverse
      rwa [Walk.length_reverse, hq_len] at this
    have htri : G.dist u a ≤ G.dist u a' + G.dist a' a := hconn.dist_triangle
    have h1 : G.dist a' a = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    omega

private lemma exists_mid_dist_two {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {x y : V} (hxy : G.dist x y = 2) : ∃ m : V, G.Adj x m ∧ G.Adj m y := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  rw [hxy] at hp
  rcases p with _ | ⟨hxm, p1⟩; · simp at hp
  rcases p1 with _ | ⟨hmy, p2⟩; · simp at hp
  rcases p2 with _ | ⟨_, _⟩
  · exact ⟨_, hxm, hmy⟩
  · simp at hp

private lemma isPath_loop_eq_nil {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsPath) : p = .nil := by
  cases p with
  | nil => rfl
  | @cons _ _ _ _ q =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact (hnd.1 q.end_mem_support).elim

private lemma not_mem_edges_of_isPath_ge_two {V : Type*} {G : SimpleGraph V} {u₁ u₂ : V}
    {p : G.Walk u₁ u₂} (hp : p.IsPath) (hlen : 2 ≤ p.length) : s(u₁, u₂) ∉ p.edges := by
  cases p with
  | nil => simp at hlen
  | @cons _ x _ hadj p' =>
    intro hmem
    rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff] at hmem
    rcases hmem with (⟨_, hxv⟩ | ⟨hxu, _⟩) | hmem'
    · subst hxv
      cases p' with
      | nil => simp at hlen
      | cons _ _ =>
        have hnil := isPath_loop_eq_nil _ hp.of_cons
        simp at hnil
    · exact hadj.ne hxu
    · have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (Walk.fst_mem_support_of_mem_edges p' hmem')

private lemma isCycle_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u₁ u₂ : V}
    {r : G.Walk u₁ u₂} {s : G.Walk u₂ u₁} (hr : r.IsPath) (hs : s.IsPath)
    (hr1 : 1 ≤ r.length) (hs1 : 1 ≤ s.length) (h3 : 3 ≤ r.length + s.length)
    (hdisj : ∀ w ∈ r.support, w ∈ s.support → w = u₁ ∨ w = u₂) : (r.append s).IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
    refine ⟨hr.isTrail.edges_nodup, hs.isTrail.edges_nodup, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    subst heq
    rcases Quot.exists_rep e₁ with ⟨⟨a, b⟩, hab_rep⟩
    change s(a, b) = e₁ at hab_rep
    subst hab_rep
    have hadj : G.Adj a b := r.adj_of_mem_edges he₁
    have ha : a = u₁ ∨ a = u₂ :=
      hdisj a (Walk.fst_mem_support_of_mem_edges r he₁) (Walk.fst_mem_support_of_mem_edges s he₂)
    have hb : b = u₁ ∨ b = u₂ :=
      hdisj b (Walk.snd_mem_support_of_mem_edges r he₁) (Walk.snd_mem_support_of_mem_edges s he₂)
    have he : s(a, b) = s(u₁, u₂) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hadj.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hadj.ne rfl).elim
    have hr2 : r.length < 2 := by
      by_contra hge
      exact not_mem_edges_of_isPath_ge_two hr (Nat.not_lt.mp hge) (he ▸ he₁)
    have hs2 : s.length < 2 := by
      by_contra hge
      exact not_mem_edges_of_isPath_ge_two hs (Nat.not_lt.mp hge) ((he.trans Sym2.eq_swap) ▸ he₂)
    omega
  · intro hnil
    have hlen : (r.append s).length = r.length + s.length := Walk.length_append r s
    rw [hnil, Walk.length_nil] at hlen
    omega
  · cases hr_eq : r with
    | nil => simp [hr_eq] at hr1
    | @cons _ x _ hadj r' =>
      cases hs_eq : s with
      | nil => simp [hs_eq] at hs1
      | @cons _ y _ hadj2 s' =>
        have hrnd : (u₁ :: r'.support).Nodup := by
          have := hr.support_nodup; rwa [hr_eq, Walk.support_cons] at this
        have hsnd : (u₂ :: s'.support).Nodup := by
          have := hs.support_nodup; rwa [hs_eq, Walk.support_cons] at this
        rw [List.nodup_cons] at hrnd hsnd
        rw [Walk.cons_append, Walk.support_cons, List.tail_cons, Walk.support_append,
          Walk.support_cons, List.tail_cons, List.nodup_append]
        refine ⟨hrnd.2, hsnd.2, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_⟩
        subst heq
        have hwr' : w₁ ∈ r.support := by
          rw [hr_eq, Walk.support_cons]; exact List.mem_cons_of_mem u₁ hw₁
        have hws' : w₁ ∈ s.support := by
          rw [hs_eq, Walk.support_cons]; exact List.mem_cons_of_mem u₂ hw₂
        rcases hdisj w₁ hwr' hws' with rfl | rfl
        · exact hrnd.1 hw₁
        · exact hsnd.1 hw₂

private lemma exists_cycle_of_prefix {V : Type*} {G : SimpleGraph V} :
    ∀ {u₁ v : V} (q : G.Walk u₁ v) {u₂ : V} (r : G.Walk u₁ u₂) (p : G.Walk u₂ v),
      r.IsPath → q.IsPath → p.IsPath → 2 ≤ r.length →
      (∀ w ∈ r.support, w ∈ q.support → w = u₁) →
      (∀ w ∈ r.support, w ∈ p.support → w = u₂) →
      ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ c.length ≤ r.length + q.length + p.length := by
  intro u₁ v q
  induction q with
  | nil =>
    rename_i u
    intro u₂ r p hr _ hp hr2 _ hrp
    have hne : u ≠ u₂ := fun h ↦ by
      subst h; have hnil := isPath_loop_eq_nil r hr; rw [hnil, Walk.length_nil] at hr2; omega
    have hs1 : 1 ≤ p.length := Nat.pos_of_ne_zero fun h0 ↦ by
      cases p with | nil => exact hne rfl | cons _ _ => simp at h0
    refine ⟨u, r.append p, isCycle_append_of_disjoint hr hp (by omega) hs1 (by omega)
      (fun w hwr hwp ↦ Or.inr (hrp w hwr hwp)), ?_⟩
    rw [Walk.length_append, Walk.length_nil]; omega
  | @cons u₁ x v hqx q' ih =>
    intro u₂ r p hr hq hp hr2 hrq hrp
    classical
    have hne : u₁ ≠ u₂ := fun h ↦ by
      subst h; have hnil := isPath_loop_eq_nil r hr; rw [hnil, Walk.length_nil] at hr2; omega
    by_cases hu : u₁ ∈ p.support
    · let s := p.takeUntil u₁ hu
      have hs : s.IsPath := hp.takeUntil hu
      have hs1 : 1 ≤ s.length := Nat.pos_of_ne_zero fun h0 ↦ by
        have hlen0 : (p.takeUntil u₁ hu).length = 0 := h0
        cases hsp : p.takeUntil u₁ hu with
        | nil => exact hne rfl
        | cons _ _ => rw [hsp] at hlen0; simp at hlen0
      refine ⟨u₁, r.append s, isCycle_append_of_disjoint hr hs (by omega) hs1 (by omega)
        (fun w hwr hws ↦ Or.inr (hrp w hwr (Walk.support_takeUntil_subset_support p hu hws))),
        ?_⟩
      rw [Walk.length_append]
      have hle := Walk.length_takeUntil_le_length p hu
      dsimp only [s]
      omega
    · have hqnd := hq.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hqnd
      have hx_r : x ∉ r.support := fun hxr ↦ by
        have hxq : x ∈ (Walk.cons hqx q').support := by simp
        exact hqx.ne (hrq x hxr hxq).symm
      let r' : G.Walk x u₂ := Walk.cons hqx.symm r
      have hr' : r'.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        exact ⟨hx_r, hr.support_nodup⟩
      have hr'q' : ∀ w ∈ r'.support, w ∈ q'.support → w = x := fun w hwr hwq ↦ by
        rw [Walk.support_cons, List.mem_cons] at hwr
        rcases hwr with rfl | hwr
        · rfl
        · have hwq' : w ∈ (Walk.cons hqx q').support := Walk.support_subset_support_cons _ _ hwq
          exact (hqnd.1 ((hrq w hwr hwq') ▸ hwq)).elim
      by_cases hxp : x ∈ p.support
      · let s := p.takeUntil x hxp
        have hs : s.IsPath := hp.takeUntil hxp
        have hxu2 : x ≠ u₂ := fun h ↦ hx_r (h ▸ r.end_mem_support)
        have hs1 : 1 ≤ s.length := Nat.pos_of_ne_zero fun h0 ↦ by
          have hlen0 : (p.takeUntil x hxp).length = 0 := h0
          cases hsp : p.takeUntil x hxp with
          | nil => exact hxu2 rfl
          | cons _ _ => rw [hsp] at hlen0; simp at hlen0
        have hr's : ∀ w ∈ r'.support, w ∈ s.support → w = x ∨ w = u₂ := fun w hwr hws ↦ by
          rw [Walk.support_cons, List.mem_cons] at hwr
          rcases hwr with rfl | hwr
          · exact Or.inl rfl
          · exact Or.inr (hrp w hwr (Walk.support_takeUntil_subset_support p hxp hws))
        refine ⟨x, r'.append s, isCycle_append_of_disjoint hr' hs (by simp [r']) hs1
          (by simp [r']; omega) hr's, ?_⟩
        rw [Walk.length_append, Walk.length_cons, Walk.length_cons]
        have hle := Walk.length_takeUntil_le_length p hxp
        dsimp only [r', s]
        omega
      · have hr'p : ∀ w ∈ r'.support, w ∈ p.support → w = u₂ := fun w hwr hwp ↦ by
          rw [Walk.support_cons, List.mem_cons] at hwr
          rcases hwr with rfl | hwr
          · exact (hxp hwp).elim
          · exact hrp w hwr hwp
        obtain ⟨y, c, hc, hlen⟩ := ih r' p hr' hq.of_cons hp
          (by simp [r']; omega) hr'q' hr'p
        refine ⟨y, c, hc, ?_⟩
        rw [Walk.length_cons] at hlen ⊢
        omega

private lemma exists_cycle_of_isPath_ne {V : Type*} {G : SimpleGraph V}
    {a b : V} (p₁ : G.Walk a b) :
    ∀ (p₂ : G.Walk a b), p₁.IsPath → p₂.IsPath → p₁ ≠ p₂ →
      ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ c.length ≤ p₁.length + p₂.length := by
  induction p₁ with
  | nil =>
    intro p₂ _ hp₂ hne
    exact (hne (isPath_loop_eq_nil p₂ hp₂).symm).elim
  | @cons a v₁ b h₁ q₁ ih =>
    intro p₂ hp₁ hp₂ hne
    classical
    cases p₂ with
    | nil =>
      have hnil := isPath_loop_eq_nil (Walk.cons h₁ q₁) hp₁
      simp at hnil
    | @cons _ v₂ _ h₂ q₂ =>
      by_cases hv : v₁ = v₂
      · subst hv
        have hqne : q₁ ≠ q₂ := fun hq ↦ hne (by subst hq; rfl)
        obtain ⟨y, c, hc, hlen⟩ := ih q₂ hp₁.of_cons hp₂.of_cons hqne
        refine ⟨y, c, hc, ?_⟩
        rw [Walk.length_cons, Walk.length_cons]; omega
      · let r : G.Walk v₁ v₂ := Walk.cons h₁.symm (.cons h₂ .nil)
        have hr : r.IsPath := by
          rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil]
          simp [h₁.ne.symm, hv, h₂.ne]
        have hp1nd := hp₁.support_nodup
        have hp2nd := hp₂.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hp1nd hp2nd
        by_cases hv2 : v₂ ∈ q₁.support
        · let s := (q₁.takeUntil v₂ hv2).reverse
          have hs : s.IsPath := (hp₁.of_cons.takeUntil hv2).reverse
          have hs1 : 1 ≤ s.length := Nat.pos_of_ne_zero fun h0 ↦ by
            have hlen0 : (q₁.takeUntil v₂ hv2).length = 0 := by
              simpa [s, Walk.length_reverse] using h0
            cases hsp : q₁.takeUntil v₂ hv2 with
            | nil => exact hv rfl
            | cons _ _ => rw [hsp] at hlen0; simp at hlen0
          have hr_disj : ∀ w ∈ r.support, w ∈ s.support → w = v₁ ∨ w = v₂ := fun w hwr hws ↦ by
            have hwq1 : w ∈ q₁.support := by
              rw [Walk.support_reverse, List.mem_reverse] at hws
              exact Walk.support_takeUntil_subset_support q₁ hv2 hws
            simp only [r, Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hwr
            rcases hwr with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact (hp1nd.1 hwq1).elim
            · exact Or.inr rfl
          refine ⟨v₁, r.append s, isCycle_append_of_disjoint hr hs (by simp [r]) hs1
            (by simp [r]; omega) hr_disj, ?_⟩
          have hle := Walk.length_takeUntil_le_length q₁ hv2
          have hs_len : s.length = (q₁.takeUntil v₂ hv2).length := Walk.length_reverse _
          simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, r]
          omega
        · by_cases hv1 : v₁ ∈ q₂.support
          · let s := q₂.takeUntil v₁ hv1
            have hs : s.IsPath := hp₂.of_cons.takeUntil hv1
            have hs1 : 1 ≤ s.length := Nat.pos_of_ne_zero fun h0 ↦ by
              have hlen0 : (q₂.takeUntil v₁ hv1).length = 0 := h0
              cases hsp : q₂.takeUntil v₁ hv1 with
              | nil => exact hv rfl
              | cons _ _ => rw [hsp] at hlen0; simp at hlen0
            have hr_disj : ∀ w ∈ r.support, w ∈ s.support → w = v₁ ∨ w = v₂ := fun w hwr hws ↦ by
              have hwq2 : w ∈ q₂.support := Walk.support_takeUntil_subset_support q₂ hv1 hws
              simp only [r, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hwr
              rcases hwr with rfl | rfl | rfl
              · exact Or.inl rfl
              · exact (hp2nd.1 hwq2).elim
              · exact Or.inr rfl
            refine ⟨v₁, r.append s, isCycle_append_of_disjoint hr hs (by simp [r]) hs1
              (by simp [r]; omega) hr_disj, ?_⟩
            have hle := Walk.length_takeUntil_le_length q₂ hv1
            simp only [Walk.length_append, Walk.length_cons, Walk.length_nil, r, s]
            omega
          · have hrq1 : ∀ w ∈ r.support, w ∈ q₁.support → w = v₁ := fun w hwr hwq ↦ by
              simp only [r, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hwr
              rcases hwr with rfl | rfl | rfl
              · rfl
              · exact (hp1nd.1 hwq).elim
              · exact (hv2 hwq).elim
            have hrq2 : ∀ w ∈ r.support, w ∈ q₂.support → w = v₂ := fun w hwr hwq ↦ by
              simp only [r, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at hwr
              rcases hwr with rfl | rfl | rfl
              · exact (hv1 hwq).elim
              · exact (hp2nd.1 hwq).elim
              · rfl
            obtain ⟨y, c, hc, hlen⟩ := exists_cycle_of_prefix q₁ r q₂ hr hp₁.of_cons hp₂.of_cons
              (by simp [r]) hrq1 hrq2
            refine ⟨y, c, hc, ?_⟩
            simp only [r, Walk.length_cons, Walk.length_nil] at hlen ⊢
            omega

end WalkHelpers

/-! ### 2. Lewis's Girth Bound ($\le 6$) -/

section GirthBound

/-- **Lewis's Girth Bound** for $Q$-polynomial distance-regular graphs: every finite $Q$-polynomial
distance-regular graph of diameter `d ≥ 3` and valency `k ≥ 3` contains a simple cycle of length
at most `6`. -/
theorem IsQSequence.exists_cycle_length_le_six {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ} {lam : ℝ}
    (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hk : 3 ≤ k) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) :
    ∃ (y : V) (c : G.Walk y y), c.IsCycle ∧ c.length ≤ 6 := by
  classical
  by_contra! hno
  have hnocyc : ∀ {a b : V} (p₁ p₂ : G.Walk a b),
      p₁.IsPath → p₂.IsPath → p₁.length + p₂.length ≤ 6 → p₁ = p₂ := by
    intro a b p₁ p₂ hp₁ hp₂ hsum
    by_contra hne
    obtain ⟨y, c, hc, hlen⟩ := exists_cycle_of_isPath_ne p₁ p₂ hp₁ hp₂ hne
    exact absurd (hlen.trans hsum) (not_le_of_gt (hno y c hc))
  obtain ⟨u⟩ := hDR.connected.nonempty
  obtain ⟨v, hv⟩ := Finset.card_pos.mp
    (hDR.card_distSphereFinset_pos_of_le_diam u (by omega : 3 ≤ d))
  have huv : G.dist u v = 3 := hDR.connected.mem_distSphereFinset_iff.mp hv
  obtain ⟨p0, hp0_len⟩ := hDR.connected.exists_walk_length_eq_dist u v
  have hp0_path : p0.IsPath := Walk.isPath_of_length_eq_dist p0 hp0_len
  rw [huv] at hp0_len
  rcases p0 with _ | ⟨huy, p1⟩; · simp at hp0_len
  rcases p1 with _ | ⟨hyz, p2⟩; · simp at hp0_len
  rcases p2 with _ | ⟨hzv, p3⟩; · simp at hp0_len
  rcases p3 with _ | ⟨_, _⟩; swap; · simp at hp0_len
  rename_i y z
  let p0 : G.Walk u v := Walk.cons huy (.cons hyz (.cons hzv .nil))
  have hp0 : p0.IsPath := hp0_path
  have huy_dist : G.dist u y = 1 := dist_eq_one_iff_adj.mpr huy
  have hyz_dist : G.dist y z = 1 := dist_eq_one_iff_adj.mpr hyz
  have hzv_dist : G.dist z v = 1 := dist_eq_one_iff_adj.mpr hzv
  have hyv_dist : G.dist y v = 2 := by
    have hle : G.dist y v ≤ 2 := dist_le (Walk.cons hyz (.cons hzv .nil))
    have htri : G.dist u v ≤ G.dist u y + G.dist y v := hDR.connected.dist_triangle
    omega
  have huz_dist : G.dist u z = 2 := by
    have hle : G.dist u z ≤ 2 := dist_le (Walk.cons huy (.cons hyz .nil))
    have htri : G.dist u v ≤ G.dist u z + G.dist z v := hDR.connected.dist_triangle
    omega
  have hD12 : G.distSphereFinset u 1 ∩ G.distSphereFinset v 2 = {y} := by
    ext y'
    simp only [Finset.mem_inter, hDR.connected.mem_distSphereFinset_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hu', hv'⟩
      have huy' : G.Adj u y' := dist_eq_one_iff_adj.mp hu'
      rw [SimpleGraph.dist_comm] at hv'
      obtain ⟨q, hq_len⟩ := hDR.connected.exists_walk_length_eq_dist y' v
      rw [hv'] at hq_len
      let p' : G.Walk u v := Walk.cons huy' q
      have hp' : p'.IsPath := Walk.isPath_of_length_eq_dist p' (by simp [p', hq_len, huv])
      have heq := hnocyc p' p0 hp' hp0 (by simp [p', p0, hq_len])
      have hvert := congrArg (fun w ↦ w.getVert 1) heq
      simpa [p', p0, Walk.getVert_cons, Walk.getVert_zero] using hvert
    · rintro rfl
      exact ⟨huy_dist, SimpleGraph.dist_comm.trans hyv_dist⟩
  have hD21 : G.distSphereFinset u 2 ∩ G.distSphereFinset v 1 = {z} := by
    ext z'
    simp only [Finset.mem_inter, hDR.connected.mem_distSphereFinset_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hu', hv'⟩
      have hz'v : G.Adj z' v := dist_eq_one_iff_adj.mp (SimpleGraph.dist_comm.trans hv')
      obtain ⟨q, hq_len⟩ := hDR.connected.exists_walk_length_eq_dist u z'
      rw [hu'] at hq_len
      let p' : G.Walk u v := q.append (.cons hz'v .nil)
      have hp' : p'.IsPath :=
        Walk.isPath_of_length_eq_dist p' (by simp [p', hq_len, huv])
      have heq := hnocyc p' p0 hp' hp0 (by simp [p', p0, hq_len])
      have hvert := congrArg (fun w ↦ w.getVert 2) heq
      rw [Walk.getVert_append] at hvert
      simpa [p', p0, hq_len, Walk.getVert_cons, Walk.getVert_zero] using hvert
    · rintro rfl
      exact ⟨huz_dist, SimpleGraph.dist_comm.trans hzv_dist⟩
  have hc3 : arr.cVal 3 = 1 := by
    have h := hDR.card_distSphereFinset_inter_one_two huv
    rw [hD12, Finset.card_singleton] at h
    exact h.symm
  have hdeg : (G.neighborFinset y).card = k := by
    rw [← Set.ncard_coe_finset, coe_neighborFinset]
    exact hDR.regular y
  have huz_sub : ({u, z} : Finset V) ⊆ G.neighborFinset y := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [mem_neighborFinset]
    rcases ht with rfl | rfl
    · exact huy.symm
    · exact hyz
  have huz_lt : ({u, z} : Finset V).card < (G.neighborFinset y).card := by
    have h2 := Finset.card_le_two (a := u) (b := z)
    omega
  obtain ⟨w, hw_nb, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card huz_lt
  have hyw : G.Adj y w := (mem_neighborFinset G y w).mp hw_nb
  have hwu_ne : w ≠ u := fun h ↦ hw_not (by simp [h])
  have hwz_ne : w ≠ z := fun h ↦ hw_not (by simp [h])
  have hwy_ne : w ≠ y := hyw.ne.symm
  have hwv_ne : w ≠ v := fun h ↦ by
    subst h; have : G.dist y w = 1 := dist_eq_one_iff_adj.mpr hyw; omega
  have huy_ne : u ≠ y := huy.ne
  have hyz_ne : y ≠ z := hyz.ne
  have hzv_ne : z ≠ v := hzv.ne
  have hwy_dist : G.dist w y = 1 := dist_eq_one_iff_adj.mpr hyw.symm
  have hwu_dist : G.dist w u = 2 := by
    have hle : G.dist w u ≤ 2 := dist_le (Walk.cons hyw.symm (.cons huy.symm .nil))
    have hne0 : G.dist w u ≠ 0 := fun h ↦ hwu_ne ((hDR.connected w u).dist_eq_zero_iff.mp h)
    have hne1 : G.dist w u ≠ 1 := fun h ↦ by
      have hwu : G.Adj w u := dist_eq_one_iff_adj.mp h
      let p1 : G.Walk w u := Walk.cons hwu .nil
      let p2 : G.Walk w u := Walk.cons hyw.symm (.cons huy.symm .nil)
      have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hwu_ne]
      have hp2 : p2.IsPath := by rw [Walk.isPath_def]; simp [p2, hwy_ne, hwu_ne, huy_ne.symm]
      have hlen := congrArg Walk.length (hnocyc p1 p2 hp1 hp2 (by simp [p1, p2]))
      simp [p1, p2] at hlen
    omega
  have hwz_dist : G.dist w z = 2 := by
    have hle : G.dist w z ≤ 2 := dist_le (Walk.cons hyw.symm (.cons hyz .nil))
    have hne0 : G.dist w z ≠ 0 := fun h ↦ hwz_ne ((hDR.connected w z).dist_eq_zero_iff.mp h)
    have hne1 : G.dist w z ≠ 1 := fun h ↦ by
      have hwz : G.Adj w z := dist_eq_one_iff_adj.mp h
      let p1 : G.Walk w z := Walk.cons hwz .nil
      let p2 : G.Walk w z := Walk.cons hyw.symm (.cons hyz .nil)
      have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hwz_ne]
      have hp2 : p2.IsPath := by rw [Walk.isPath_def]; simp [p2, hwy_ne, hwz_ne, hyz_ne]
      have hlen := congrArg Walk.length (hnocyc p1 p2 hp1 hp2 (by simp [p1, p2]))
      simp [p1, p2] at hlen
    omega
  have hwv_dist : G.dist w v = 3 := by
    let p2 : G.Walk w v := Walk.cons hyw.symm (.cons hyz (.cons hzv .nil))
    have hle : G.dist w v ≤ 3 := dist_le p2
    have hyw_v_ne : y ≠ v := fun h ↦ by subst h; simp at hyv_dist
    have hp2 : p2.IsPath := by
      rw [Walk.isPath_def]
      simp [p2, hwy_ne, hwz_ne, hwv_ne, hyz_ne, hyw_v_ne, hzv_ne]
    have hne0 : G.dist w v ≠ 0 := fun h ↦ hwv_ne ((hDR.connected w v).dist_eq_zero_iff.mp h)
    have hne1 : G.dist w v ≠ 1 := fun h ↦ by
      have hwv : G.Adj w v := dist_eq_one_iff_adj.mp h
      let p1 : G.Walk w v := Walk.cons hwv .nil
      have hp1 : p1.IsPath := by rw [Walk.isPath_def]; simp [p1, hwv_ne]
      have hlen := congrArg Walk.length (hnocyc p1 p2 hp1 hp2 (by simp [p1, p2]))
      simp [p1, p2] at hlen
    have hne2 : G.dist w v ≠ 2 := fun h ↦ by
      obtain ⟨p1, hp1_len⟩ := hDR.connected.exists_walk_length_eq_dist w v
      have hp1 : p1.IsPath := Walk.isPath_of_length_eq_dist p1 hp1_len
      rw [h] at hp1_len
      have hlen := congrArg Walk.length (hnocyc p1 p2 hp1 hp2 (by simp [p2, hp1_len]))
      simp [p2, hp1_len] at hlen
    omega
  have hbal := IsQSequence.terwilliger_balanced_one_two hDR hd hθ hrec huv w
  rw [hD12, hD21, Finset.sum_singleton, Finset.sum_singleton, hc3] at hbal
  have f1 : (⟨G.dist w y, Nat.lt_succ_of_le (hDR.diam_eq ▸
      hDR.connected.dist_le_diam_of_finite w y)⟩ : Fin (d + 1)) = ⟨1, by omega⟩ := Fin.ext hwy_dist
  have f2u : (⟨G.dist w u, Nat.lt_succ_of_le (hDR.diam_eq ▸
      hDR.connected.dist_le_diam_of_finite w u)⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := Fin.ext hwu_dist
  have f2z : (⟨G.dist w z, Nat.lt_succ_of_le (hDR.diam_eq ▸
      hDR.connected.dist_le_diam_of_finite w z)⟩ : Fin (d + 1)) = ⟨2, by omega⟩ := Fin.ext hwz_dist
  have f3 : (⟨G.dist w v, Nat.lt_succ_of_le (hDR.diam_eq ▸
      hDR.connected.dist_le_diam_of_finite w v)⟩ : Fin (d + 1)) = ⟨3, by omega⟩ := Fin.ext hwv_dist
  rw [f1, f2z, f2u, f3] at hbal
  have h12 : θ ⟨1, by omega⟩ - θ ⟨2, by omega⟩ = lam * (θ 0 - θ ⟨3, by omega⟩) := by
    simpa using hrec.2 3 le_rfl hd
  have heq_sub : lam * (θ ⟨2, by omega⟩ - θ ⟨3, by omega⟩) =
      lam * (θ 0 - θ ⟨3, by omega⟩) := by linear_combination -hbal + h12
  have h02 : θ ⟨2, by omega⟩ = θ 0 := by
    have := mul_left_cancel₀ hrec.ne_zero heq_sub
    linarith
  have hfin := congrArg Fin.val (isQSequence_injective_aux (by omega) hθ h02)
  simp only [Fin.val_zero] at hfin
  omega

end GirthBound

/-! ### 3. Peak and Plateau Short-Bypass Dichotomies -/

section WalkDichotomies

private lemma balanced_one_two_eval_const {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ}
    {lam : ℝ} (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) (u : V) {l : ℕ} (hl2 : 2 ≤ l) (hld : l ≤ d)
    {a' c : V} (ha'c : G.dist a' c = 3) (ha' : G.dist u a' = l - 2)
    (hD12 : ∀ w ∈ G.distSphereFinset a' 1 ∩ G.distSphereFinset c 2, G.dist u w = l - 1)
    (hD21 : ∀ w ∈ G.distSphereFinset a' 2 ∩ G.distSphereFinset c 1, G.dist u w = l) :
    θ ⟨l - 1, by omega⟩ - θ ⟨l, by omega⟩ =
      lam * (θ ⟨l - 2, by omega⟩ -
        θ ⟨G.dist u c, Nat.lt_succ_of_le (hDR.diam_eq ▸
          hDR.connected.dist_le_diam_of_finite u c)⟩) := by
  have hbal := IsQSequence.terwilliger_balanced_one_two hDR hd hθ hrec ha'c u
  have hsum1 : (∑ w ∈ G.distSphereFinset a' 1 ∩ G.distSphereFinset c 2,
      θ ⟨G.dist u w, Nat.lt_succ_of_le (hDR.diam_eq ▸
        hDR.connected.dist_le_diam_of_finite u w)⟩) =
      (arr.cVal 3 : ℝ) * θ ⟨l - 1, by omega⟩ := by
    have hconst : ∀ w ∈ G.distSphereFinset a' 1 ∩ G.distSphereFinset c 2,
        θ ⟨G.dist u w, Nat.lt_succ_of_le (hDR.diam_eq ▸
          hDR.connected.dist_le_diam_of_finite u w)⟩ = θ ⟨l - 1, by omega⟩ :=
      fun w hw ↦ congrArg θ (Fin.ext (hD12 w hw))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      hDR.card_distSphereFinset_inter_one_two ha'c]
  have hsum2 : (∑ w ∈ G.distSphereFinset a' 2 ∩ G.distSphereFinset c 1,
      θ ⟨G.dist u w, Nat.lt_succ_of_le (hDR.diam_eq ▸
        hDR.connected.dist_le_diam_of_finite u w)⟩) =
      (arr.cVal 3 : ℝ) * θ ⟨l, by omega⟩ := by
    have hconst : ∀ w ∈ G.distSphereFinset a' 2 ∩ G.distSphereFinset c 1,
        θ ⟨G.dist u w, Nat.lt_succ_of_le (hDR.diam_eq ▸
          hDR.connected.dist_le_diam_of_finite u w)⟩ = θ ⟨l, by omega⟩ :=
      fun w hw ↦ congrArg θ (Fin.ext (hD21 w hw))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      hDR.card_distSphereFinset_inter_two_one ha'c]
  have fa' : (⟨G.dist u a', Nat.lt_succ_of_le (hDR.diam_eq ▸
      hDR.connected.dist_le_diam_of_finite u a')⟩ : Fin (d + 1)) = ⟨l - 2, by omega⟩ :=
    Fin.ext ha'
  rw [hsum1, hsum2, fa'] at hbal
  have hc3_ne : (arr.cVal 3 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (hDR.cVal_pos_of_pos_le (by omega) hd).ne'
  exact mul_left_cancel₀ hc3_ne (by linear_combination hbal)

/-- **Peak Short-Bypass Dichotomy**: for `3 ≤ d`, `2 ≤ l ≤ d`, and a 2-step peak `a - b - c`
with `dist u a = dist u c = l - 1`, either there exists a walk `q : G.Walk a c` of length at most
`4` remaining in `{v | dist u v ≤ l - 1}`, or else `l = d` and the `2 * d` palindromic Leonard
equation holds. -/
theorem IsQSequence.peak_walk_le_four_or_leonard_two_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ}
    {lam : ℝ} (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) (u : V) {l : ℕ} (hl2 : 2 ≤ l) (hld : l ≤ d)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (ha : G.dist u a = l - 1) (hc : G.dist u c = l - 1) :
    (∃ q : G.Walk a c, q.length ≤ 4 ∧ ∀ v ∈ q.support, G.dist u v ≤ l - 1) ∨
      (l = d ∧
        θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ =
          lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d - 1, by omega⟩)) := by
  classical
  by_cases hwalk : ∃ q : G.Walk a c, q.length ≤ 4 ∧ ∀ v ∈ q.support, G.dist u v ≤ l - 1
  · exact Or.inl hwalk
  · right
    obtain ⟨a', ha'a, ha'_dist⟩ := exists_adj_dist_sub_one hDR.connected (by omega : 1 ≤ l - 1) ha
    rw [show l - 1 - 1 = l - 2 by omega] at ha'_dist
    have ha'c_le : G.dist a' c ≤ 3 :=
      dist_le (Walk.cons ha'a (.cons hab (.cons hbc .nil)))
    have ha'c_ge : 1 ≤ G.dist a' c := by
      have htri : G.dist u c ≤ G.dist u a' + G.dist a' c := hDR.connected.dist_triangle
      omega
    have ha'c_ne1 : G.dist a' c ≠ 1 := fun h1 ↦ hwalk ⟨
      Walk.cons ha'a.symm (.cons (dist_eq_one_iff_adj.mp h1) .nil), by simp,
      fun v hv ↦ by
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl <;> omega⟩
    have ha'c_ne2 : G.dist a' c ≠ 2 := fun h2 ↦ by
      obtain ⟨m, ha'm, hmc⟩ := exists_mid_dist_two hDR.connected h2
      have hm_dist : G.dist u m ≤ l - 1 := by
        have htri : G.dist u m ≤ G.dist u a' + G.dist a' m := hDR.connected.dist_triangle
        have h1 : G.dist a' m = 1 := dist_eq_one_iff_adj.mpr ha'm
        omega
      exact hwalk ⟨Walk.cons ha'a.symm (.cons ha'm (.cons hmc .nil)), by simp,
        fun v hv ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> omega⟩
    have ha'c : G.dist a' c = 3 := by omega
    have hD12_dist : ∀ w ∈ G.distSphereFinset a' 1 ∩ G.distSphereFinset c 2,
        G.dist u w = l - 1 := fun w hw ↦ by
      rw [Finset.mem_inter, hDR.connected.mem_distSphereFinset_iff,
        hDR.connected.mem_distSphereFinset_iff] at hw
      have ha'w : G.Adj a' w := dist_eq_one_iff_adj.mp hw.1
      have hle : G.dist u w ≤ l - 1 := by
        have htri : G.dist u w ≤ G.dist u a' + G.dist a' w := hDR.connected.dist_triangle
        omega
      by_contra hne
      have hw_le2 : G.dist u w ≤ l - 2 := by omega
      obtain ⟨m, hwm, hmc⟩ := exists_mid_dist_two hDR.connected (SimpleGraph.dist_comm.trans hw.2)
      have hm_dist : G.dist u m ≤ l - 1 := by
        have htri : G.dist u m ≤ G.dist u w + G.dist w m := hDR.connected.dist_triangle
        have h1 : G.dist w m = 1 := dist_eq_one_iff_adj.mpr hwm
        omega
      exact hwalk ⟨Walk.cons ha'a.symm (.cons ha'w (.cons hwm (.cons hmc .nil))), by simp,
        fun v hv ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega⟩
    have hD21_dist : ∀ w ∈ G.distSphereFinset a' 2 ∩ G.distSphereFinset c 1,
        G.dist u w = l := fun w hw ↦ by
      rw [Finset.mem_inter, hDR.connected.mem_distSphereFinset_iff,
        hDR.connected.mem_distSphereFinset_iff] at hw
      have hwc : G.Adj w c := dist_eq_one_iff_adj.mp (SimpleGraph.dist_comm.trans hw.2)
      have hle : G.dist u w ≤ l := by
        have htri : G.dist u w ≤ G.dist u c + G.dist c w := hDR.connected.dist_triangle
        omega
      by_contra hne
      have hw_le1 : G.dist u w ≤ l - 1 := by omega
      obtain ⟨m, ha'm, hmw⟩ := exists_mid_dist_two hDR.connected hw.1
      have hm_dist : G.dist u m ≤ l - 1 := by
        have htri : G.dist u m ≤ G.dist u a' + G.dist a' m := hDR.connected.dist_triangle
        have h1 : G.dist a' m = 1 := dist_eq_one_iff_adj.mpr ha'm
        omega
      exact hwalk ⟨Walk.cons ha'a.symm (.cons ha'm (.cons hmw (.cons hwc .nil))), by simp,
        fun v hv ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega⟩
    have heq_l := balanced_one_two_eval_const hDR hd hθ hrec u hl2 hld ha'c ha'_dist
      hD12_dist hD21_dist
    have fc : (⟨G.dist u c, Nat.lt_succ_of_le (hDR.diam_eq ▸
        hDR.connected.dist_le_diam_of_finite u c)⟩ : Fin (d + 1)) = ⟨l - 1, by omega⟩ :=
      Fin.ext hc
    rw [fc] at heq_l
    have hld_eq : l = d := by
      by_contra hlt
      have hl1 : l + 1 ≤ d := by omega
      have hrec_l := hrec.2 (l + 1) (by omega) hl1
      have h1 : (⟨l + 1 - 2, by omega⟩ : Fin (d + 1)) = ⟨l - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (⟨l + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨l, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h3 : (⟨l + 1 - 3, by omega⟩ : Fin (d + 1)) = ⟨l - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1, h2, h3] at hrec_l
      have hsame := mul_left_cancel₀ hrec.ne_zero (heq_l.symm.trans hrec_l)
      have hfin := congrArg Fin.val (isQSequence_injective_aux (by omega) hθ (by linarith :
        θ ⟨l - 1, by omega⟩ = θ ⟨l + 1, by omega⟩))
      dsimp only at hfin
      omega
    refine ⟨hld_eq, ?_⟩
    subst hld_eq
    exact heq_l

/-- **Plateau Short-Bypass Dichotomy**: for `3 ≤ d`, `2 ≤ l ≤ d`, and an edge `b₁ - b₂` at equal
distance `l` from `u`, either there exist `a ~ b₁`, `c ~ b₂` at distance `l - 1` from `u` joined
by a walk of length at most `3` remaining in `{v | dist u v ≤ l - 1}`, or else `l = d` and the
`2 * d + 1` palindromic Leonard equation holds. -/
theorem IsQSequence.plateau_walk_le_three_or_leonard_two_mul_add_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k d : ℕ} {arr : IntersectionArray d} {θ : Fin (d + 1) → ℝ}
    {lam : ℝ} (hDR : G.IsDistanceRegular k d arr) (hd : 3 ≤ d) (hθ : IsQSequence G d θ)
    (hrec : SatisfiesLeonardRecurrence d θ lam) (u : V) {l : ℕ} (hl2 : 2 ≤ l) (hld : l ≤ d)
    {b₁ b₂ : V} (hb : G.Adj b₁ b₂) (hb₁ : G.dist u b₁ = l) (hb₂ : G.dist u b₂ = l) :
    (∃ (a c : V), G.Adj a b₁ ∧ G.Adj c b₂ ∧ G.dist u a = l - 1 ∧ G.dist u c = l - 1 ∧
        ∃ q : G.Walk a c, q.length ≤ 3 ∧ ∀ v ∈ q.support, G.dist u v ≤ l - 1) ∨
      (l = d ∧
        θ ⟨d - 1, by omega⟩ - θ ⟨d, by omega⟩ =
          lam * (θ ⟨d - 2, by omega⟩ - θ ⟨d, by omega⟩)) := by
  classical
  by_cases hwalk : ∃ (a c : V), G.Adj a b₁ ∧ G.Adj c b₂ ∧ G.dist u a = l - 1 ∧
      G.dist u c = l - 1 ∧ ∃ q : G.Walk a c, q.length ≤ 3 ∧ ∀ v ∈ q.support, G.dist u v ≤ l - 1
  · exact Or.inl hwalk
  · right
    obtain ⟨a, hab1, ha_dist⟩ := exists_adj_dist_sub_one hDR.connected (by omega) hb₁
    obtain ⟨a', ha'a, ha'_dist⟩ :=
      exists_adj_dist_sub_one hDR.connected (by omega : 1 ≤ l - 1) ha_dist
    rw [show l - 1 - 1 = l - 2 by omega] at ha'_dist
    have ha'b2_le : G.dist a' b₂ ≤ 3 :=
      dist_le (Walk.cons ha'a (.cons hab1 (.cons hb .nil)))
    have ha'b2_ge : 2 ≤ G.dist a' b₂ := by
      have htri : G.dist u b₂ ≤ G.dist u a' + G.dist a' b₂ := hDR.connected.dist_triangle
      omega
    have ha'b2_ne2 : G.dist a' b₂ ≠ 2 := fun h2 ↦ by
      obtain ⟨m, ha'm, hmb⟩ := exists_mid_dist_two hDR.connected h2
      have hm_dist : G.dist u m = l - 1 := by
        have h1 : G.dist u m ≤ G.dist u a' + G.dist a' m := hDR.connected.dist_triangle
        have h2' : G.dist u b₂ ≤ G.dist u m + G.dist m b₂ := hDR.connected.dist_triangle
        have ha'm_d : G.dist a' m = 1 := dist_eq_one_iff_adj.mpr ha'm
        have hmb_d : G.dist m b₂ = 1 := dist_eq_one_iff_adj.mpr hmb
        omega
      exact hwalk ⟨a, m, hab1, hmb, ha_dist, hm_dist,
        Walk.cons ha'a.symm (.cons ha'm .nil), by simp, fun v hv ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> omega⟩
    have ha'b2 : G.dist a' b₂ = 3 := by omega
    have hD12_dist : ∀ w ∈ G.distSphereFinset a' 1 ∩ G.distSphereFinset b₂ 2,
        G.dist u w = l - 1 := fun w hw ↦ by
      rw [Finset.mem_inter, hDR.connected.mem_distSphereFinset_iff,
        hDR.connected.mem_distSphereFinset_iff] at hw
      have ha'w : G.Adj a' w := dist_eq_one_iff_adj.mp hw.1
      have hle : G.dist u w ≤ l - 1 := by
        have htri : G.dist u w ≤ G.dist u a' + G.dist a' w := hDR.connected.dist_triangle
        omega
      by_contra hne
      have hw_le2 : G.dist u w ≤ l - 2 := by omega
      obtain ⟨m, hwm, hmb⟩ := exists_mid_dist_two hDR.connected (SimpleGraph.dist_comm.trans hw.2)
      have hm_dist : G.dist u m = l - 1 := by
        have h1 : G.dist u m ≤ G.dist u w + G.dist w m := hDR.connected.dist_triangle
        have h2' : G.dist u b₂ ≤ G.dist u m + G.dist m b₂ := hDR.connected.dist_triangle
        have hwm_d : G.dist w m = 1 := dist_eq_one_iff_adj.mpr hwm
        have hmb_d : G.dist m b₂ = 1 := dist_eq_one_iff_adj.mpr hmb
        omega
      exact hwalk ⟨a, m, hab1, hmb, ha_dist, hm_dist,
        Walk.cons ha'a.symm (.cons ha'w (.cons hwm .nil)), by simp, fun v hv ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> omega⟩
    have hD21_dist : ∀ w ∈ G.distSphereFinset a' 2 ∩ G.distSphereFinset b₂ 1,
        G.dist u w = l := fun w hw ↦ by
      rw [Finset.mem_inter, hDR.connected.mem_distSphereFinset_iff,
        hDR.connected.mem_distSphereFinset_iff] at hw
      have hwb : G.Adj w b₂ := dist_eq_one_iff_adj.mp (SimpleGraph.dist_comm.trans hw.2)
      have hwb_d : G.dist w b₂ = 1 := dist_eq_one_iff_adj.mpr hwb
      have hle : G.dist u w ≤ l := by
        have htri : G.dist u w ≤ G.dist u a' + G.dist a' w := hDR.connected.dist_triangle
        omega
      have hge : l - 1 ≤ G.dist u w := by
        have htri : G.dist u b₂ ≤ G.dist u w + G.dist w b₂ := hDR.connected.dist_triangle
        omega
      by_contra hne
      have hw_dist : G.dist u w = l - 1 := by omega
      obtain ⟨m, ha'm, hmw⟩ := exists_mid_dist_two hDR.connected hw.1
      have hm_dist : G.dist u m ≤ l - 1 := by
        have htri : G.dist u m ≤ G.dist u a' + G.dist a' m := hDR.connected.dist_triangle
        have h1 : G.dist a' m = 1 := dist_eq_one_iff_adj.mpr ha'm
        omega
      exact hwalk ⟨a, w, hab1, hwb, ha_dist, hw_dist,
        Walk.cons ha'a.symm (.cons ha'm (.cons hmw .nil)), by simp, fun v hv ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> omega⟩
    have heq_l := balanced_one_two_eval_const hDR hd hθ hrec u hl2 hld ha'b2 ha'_dist
      hD12_dist hD21_dist
    have fb2 : (⟨G.dist u b₂, Nat.lt_succ_of_le (hDR.diam_eq ▸
        hDR.connected.dist_le_diam_of_finite u b₂)⟩ : Fin (d + 1)) = ⟨l, by omega⟩ :=
      Fin.ext hb₂
    rw [fb2] at heq_l
    have hld_eq : l = d := by
      by_contra hlt
      have hl1 : l + 1 ≤ d := by omega
      have hrec_l := hrec.2 (l + 1) (by omega) hl1
      have h1 : (⟨l + 1 - 2, by omega⟩ : Fin (d + 1)) = ⟨l - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h2 : (⟨l + 1 - 1, by omega⟩ : Fin (d + 1)) = ⟨l, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h3 : (⟨l + 1 - 3, by omega⟩ : Fin (d + 1)) = ⟨l - 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [h1, h2, h3] at hrec_l
      have hsame := mul_left_cancel₀ hrec.ne_zero (heq_l.symm.trans hrec_l)
      have hfin := congrArg Fin.val (isQSequence_injective_aux (by omega) hθ (by linarith :
        θ ⟨l, by omega⟩ = θ ⟨l + 1, by omega⟩))
      dsimp only at hfin
      omega
    refine ⟨hld_eq, ?_⟩
    subst hld_eq
    exact heq_l

end WalkDichotomies

end SimpleGraph

end
